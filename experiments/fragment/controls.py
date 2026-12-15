"""Compare the release, quick link, native pre-scan and rebuilt proof package."""

import json
import os
import subprocess
import tempfile
from pathlib import Path

from build import BIN, ROOT, WORK
from screen import sha


def examples():
    src = ROOT / "examples"
    for label in ["base-zero", "base-one", "Bare", "fresh", "fresh-wrong"]:
        yield label, (src / f"{label}.ndjson").read_bytes()
    good = (src / "base-zero.ndjson").read_bytes().splitlines(keepends=True)
    tail = json.loads(good[-1])
    tail["thm"]["value"] = tail["thm"]["type"]
    yield (
        "wrong-body",
        b"".join(good[:-1]) + json.dumps(tail, separators=(",", ":")).encode() + b"\n",
    )
    yield "duplicate", b"".join(good + [good[-1]])
    yield "broken-json", b"".join(good[:-1]) + b'{"thm":\n'
    yield "empty", b""


def run(worker, path):
    env = {**os.environ, "LEAN_NUM_THREADS": "2", "LEAN_ABORT_ON_PANIC": "1"}
    r = subprocess.run(
        [worker, path, "2", "check"],
        text=True,
        capture_output=True,
        check=False,
        timeout=60,
        env=env,
    )
    msg = json.loads(r.stdout)
    if r.returncode != int(not msg["ok"]):
        raise RuntimeError((worker, r.returncode, msg))
    return [r.returncode, msg["status"], msg.get("records")]


def main():
    arms = {
        "release": BIN / "hyperlean-worker",
        "page": WORK / "p64-6/worker",
        "rebuild": WORK / "recheck/.lake/build/bin/hyperlean-worker",
    }
    for variant in ["p1-3", "p8-3", "p16-4"]:
        candidate = WORK / variant / "worker"
        if candidate.exists():
            arms[variant] = candidate
    asm = WORK / "asm-p64-6/worker"
    if asm.exists():
        arms["assembly"] = asm
    report = {"binary": {k: sha(f) for k, f in arms.items()}, "controls": {}}
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "test.ndjson"
        for label, data in examples():
            path.write_bytes(data)
            replies = {k: run(f, path) for k, f in arms.items()}
            ok = label in ("base-zero", "base-one", "Bare")
            if any(
                r != replies["release"] or r[0] != int(not ok) for r in replies.values()
            ):
                raise RuntimeError((label, replies))
            report["controls"][label] = {"sha256": sha(path), "all": replies["release"]}
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
