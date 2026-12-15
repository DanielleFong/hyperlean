"""Separate launches. No imported environments, precomputed tables or result reuse."""

import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

from build import BIN, ROOT, WORK

HERE = Path(__file__).resolve().parent
DATA = Path(os.environ.get("HYPERLEAN_INPUTS", ROOT / ".build/inputs")).resolve()
CASES = json.loads((ROOT / "site/data/matched.json").read_text())["cases"]
CASES.update(json.loads((HERE / "stress.json").read_text()))
SLICES = json.loads((ROOT / "device/inputs.json").read_text())
CASES.update(
    {label: SLICES[label] for label in ("abc", "four-sphere", "anthropic-sphere")}
)
INPUTS = {key: DATA / (key + ".ndjson") for key in CASES}
PROGS = {
    "release": BIN / "hyperlean-worker",
    "rebuilt": WORK / "recheck/.lake/build/bin/hyperlean-worker",
}
for label, variable in [
    ("slean", "SLEAN_BIN"),
    ("slean-pgo", "SLEAN_PGO_BIN"),
    ("nano", "NANO_BIN"),
]:
    if variable in os.environ:
        PROGS[label] = Path(os.environ[variable]).resolve(strict=True)


def sha(f):
    with f.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def test(p, case, threads):
    f = INPUTS[case]
    prog = PROGS.get(p, WORK / p / "worker")
    env = {**os.environ, "LEAN_NUM_THREADS": str(threads), "LEAN_ABORT_ON_PANIC": "1"}
    cmd = [prog, f, str(threads), "check"]
    if p.startswith("slean"):
        cmd = [prog, "check", f, "-j", str(threads), "--stats"]
        if p == "slean-pgo":
            env["SLEAN_NBE_SESSION"] = "19"
    if p == "nano":
        cmd = [prog, "--no-cache", "-j", str(threads), "-q", f]
    load = os.getloadavg()
    start = time.monotonic_ns()
    result = subprocess.run(
        ["/usr/bin/time", "-l", *cmd],
        env=env,
        cwd=WORK,
        check=False,
        capture_output=True,
        text=True,
        timeout=600,
    )
    end = time.monotonic_ns()
    msg = result.stdout + result.stderr
    if result.returncode:
        raise ValueError((p, case, result.returncode, msg[:240]))
    row = {
        "case": case,
        "arm": p,
        "threads": threads,
        "wallNs": end - start,
        "peakRSS": int(re.search(r"(\d+)\s+maximum resident set size", msg)[1]),
        "load": load,
    }
    if p == "nano":
        if (
            f"ok {CASES[case]['declarations']} declarations, 0 cached, 0 failed"
            not in msg
        ):
            raise ValueError(msg[:190])
    elif p.startswith("slean"):
        if f"accepted {CASES[case]['records']} declarations" not in msg:
            raise ValueError(msg[:190])
    else:
        output = json.loads(result.stdout)
        if (
            not output.get("ok")
            or output["status"] != "ready"
            or output["records"] != CASES[case].get("records", output["records"])
        ):
            raise ValueError(output)
        row.update(output)
    print(
        case,
        p,
        round(row["wallNs"] / 1e9, 4),
        round(row.get("verifyNs", 0) / 1e9, 4),
        round(row["peakRSS"] / 1e9, 3),
        flush=True,
    )
    return row


def main(out, threads, rounds, cases, names):
    threads = int(threads)
    names = names.split(",")
    cases = cases.split(",")
    if (
        not re.fullmatch("[a-zA-Z0-9_-]+", out)
        or not 1 <= threads <= 64
        or int(rounds) < 1
    ):
        raise ValueError("invalid run configuration")
    WORK.mkdir(exist_ok=True, parents=True)
    bins = {n: PROGS.get(n, WORK / n / "worker") for n in names}
    report = {
        "binary": {k: sha(p) for k, p in bins.items()},
        "inputs": {},
        "trials": [],
    }
    for case in cases:
        path = INPUTS[case]
        pin = sha(path)
        if pin != CASES[case]["sha256"]:
            raise ValueError("unexpected input")
        report["inputs"][case] = pin
        for idx in range(int(rounds)):
            for n in names if idx % 2 == 0 else names[::-1]:
                row = test(n, case, threads)
                report["trials"].append(row)
                (WORK / (out + ".json")).write_text(json.dumps(report, indent=2) + "\n")
        if sha(path) != pin:
            raise ValueError("source changed")
    if report["binary"] != {k: sha(p) for k, p in bins.items()}:
        raise ValueError("changed binary")


if __name__ == "__main__":
    main(*sys.argv[1:])
