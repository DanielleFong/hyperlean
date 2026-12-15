"""Matched Lean runs. The release process is the only authority on proof validity."""

import argparse
import os
import json
import re
import subprocess
from pathlib import Path

import numpy as np
from corpora import CACHE, CORPORA, PROJECT, ROOT, digest, run
from dataset import read
from fit import binary, decide

HERE = Path(__file__).resolve().parent
PROBE = PROJECT / ".build/learn/router"
RULES = CACHE / "frozen.rules"
WIDE = CACHE / "wide.rules"
COMBINED = PROJECT / ".build/learn-flat/router"
FULL = ("openai", "alpoge", "anthropic")
# Counted directly on the pinned exports, not derived from the trace.
THEOREMS = {
    "openai": 104525,
    "alpoge": 107609,
    "anthropic": 158393,
    "implication": 40537,
}
STOCK = PROJECT / ".build/check"
VARIANTS = {
    "release": STOCK,
    "matched": PROJECT / ".build/4.36.0/stock",
    "empty": PROBE,
    "learned": PROBE,
}
SLICES = Path(os.environ.get("HYPERLEAN_SLICES", PROJECT / "slices"))


def pilot():
    model = json.loads((HERE / "policy.json").read_text())
    rules = model["chosen"]["policy"]
    if digest(RULES) != model["policySha"] or binary(rules) != RULES.read_bytes():
        raise ValueError("frozen model differs from recorded model")
    return rules


def ablation():
    """Balance initial and final positions. Time only the ordered replay and final audit."""
    pilot()
    pins = json.loads((HERE / "inputs.json").read_text())
    sources = [SLICES / f"{name}.ndjson" for name in pins]
    for source in sources:
        if digest(source) != pins[source.stem]["sha256"]:
            raise ValueError("wrong slice")
    # Each variant occupies every position and follows each other variant once.
    variants = list(VARIANTS)
    for block in range(4):
        for i in (0, 1, 3, 2):
            name = variants[(block + i) % 4]
            exe = VARIANTS[name]
            env = {
                "HOME": str(Path.home()),
                "PATH": "/usr/bin:/bin",
                "LEAN_NUM_THREADS": "1",
            }
            if name == "learned":
                env["MC_POLICY"] = str(RULES)
            order = sources if block % 2 == 0 else sources[::-1]
            p = subprocess.run(
                [exe, ROOT, "hybrid", *order],
                capture_output=True,
                env=env,
                timeout=120,
                check=True,
            )
            rows = [json.loads(line) for line in p.stdout.splitlines()]
            if len(rows) != len(order):
                raise ValueError("incomplete batch")
            measurements = {}
            for source, row in zip(order, rows, strict=True):
                if (
                    row["file"] != str(source)
                    or not row["accepted"]
                    or row["declarations"] != pins[source.stem]["declarations"]
                ):
                    raise ValueError("wrong input or verdict")
                (check,) = row["checks"]
                if check["route"] != "ordered":
                    raise ValueError("unexpected fallback")
                measurements[source.stem] = check["replayNs"]
            print(
                json.dumps(
                    {
                        "block": block,
                        "variant": name,
                        "binary": digest(exe),
                        "timesNs": measurements,
                        "totalNs": sum(measurements.values()),
                    }
                ),
                flush=True,
            )


def resources(text):
    first = re.search(r"([.0-9]+) real\s+([.0-9]+) user\s+([.0-9]+) sys", text)
    size = re.search(r"(\d+)\s+maximum resident set size", text)
    instructions = re.search(r"(\d+)\s+instructions retired", text)
    return {
        "cpuSeconds": round(float(first[2]) + float(first[3]), 3),
        "rssBytes": int(size[1]),
        "instructions": int(instructions[1]) if instructions else None,
    }


def outcome(label, tag):
    row = json.loads((CACHE / f"{label}-{tag}.json").read_text())
    if (
        row["inputSHA256"] != CORPORA[label][1]
        or row["file"] != label
        or row["engine"] != tag
    ):
        raise ValueError("unmatched data")
    if (
        row["exit"] != 0
        or row["accepted"] is not True
        or len(row["checks"]) != 1
        or row["checks"][0]["route"] != "ordered"
    ):
        raise ValueError("require successful ordered replay")
    row.update(resources((CACHE / f"{label}-{tag}.log").read_text()))
    return row


def wide():
    model = json.loads((HERE / "wide.json").read_text())
    rules = model["rules"]
    if digest(WIDE) != model["sha256"] or binary(rules) != WIDE.read_bytes():
        raise ValueError("wide model differs from recorded model")
    return rules


def compare(label, variant="learned"):
    if variant not in ("learned", "wide-flat"):
        raise ValueError(variant)
    rules = pilot() if variant == "learned" else wide()
    authority = outcome(label, "stock")
    shadow = outcome(label, variant)
    for key in ("declarations", "bytes", "lean", "inputSHA256"):
        if authority[key] != shadow[key]:
            raise ValueError(key + " mismatch")
    path = CACHE / f"{label}-{variant}.csv"
    rows = read(path)
    if len(rows) != THEOREMS[label]:
        raise ValueError("missing theorem rows")
    eligible = rows[:, 3] >= 64
    selected = rows[:, 4]
    expected = np.where(eligible, decide(rows[:, 5:13], rules), 0)
    if not np.array_equal(selected, expected):
        raise ValueError("native action mismatch")
    failures = rows[:, 15::3].sum(axis=1)
    if not np.array_equal(selected, rows[:, 14::3].argmax(axis=1)):
        raise ValueError("timing attached to the wrong route")
    if (failures == 3).any():
        raise ValueError("experimental theorem rejection")
    return {
        "authority": authority,
        "shadow": shadow,
        "policySHA256": digest(RULES if variant == "learned" else WIDE),
        "traceSHA256": digest(path),
        "theorems": len(rows),
        "routed": int(eligible.sum()),
        "actions": np.bincount(selected[eligible], minlength=4).tolist(),
        "cleanRetries": int(np.count_nonzero(failures)),
        "discardedNs": int(rows[failures != 0, 14::3].sum()),
        "retriesByAction": np.bincount(selected[failures != 0], minlength=4).tolist(),
    }


def replay(label, tag):
    if tag == "stock":
        return run(label)
    if tag == "flat":
        return run(label, PROJECT / ".build/fast436/check", tag)
    if tag == "learned":
        pilot()
        return run(
            label,
            PROBE,
            tag,
            {"MC_POLICY": str(RULES), "MC_TRACE": str(CACHE / f"{label}-learned.csv")},
        )
    if tag == "wide-flat":
        wide()
        return run(
            label,
            COMBINED,
            tag,
            {
                "MC_POLICY": str(WIDE),
                "MC_CAP_ALTERNATIVES_ONLY": "1",
                "MC_TRACE": str(CACHE / f"{label}-wide-flat.csv"),
            },
        )
    if tag == "prefix":
        return run(
            label,
            PROBE,
            tag,
            {
                "MC_COLLECT": "1",
                "MC_SAMPLE": "1",
                "MC_PREFIX_60000": "1",
                "MC_TRACE": str(CACHE / f"{label}-first60000.csv"),
            },
        )
    if tag == "sample":
        return run(
            label,
            PROBE,
            tag,
            {
                "MC_COLLECT": "1",
                "MC_SAMPLE": "1",
                "MC_TRACE": str(CACHE / f"{label}-sample.csv"),
            },
        )
    if tag == "train":
        return run(
            label,
            PROBE,
            tag,
            {"MC_COLLECT": "1", "MC_TRACE": str(CACHE / f"{label}.csv")},
        )
    raise ValueError(tag)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "action",
        choices=[
            "ablation",
            "report",
            "stock",
            "flat",
            "learned",
            "sample",
            "prefix",
            "train",
            "wide-flat",
            "report-wide",
        ],
    )
    parser.add_argument("labels", nargs="*")
    args = parser.parse_args()
    if args.action == "ablation":
        ablation()
    elif args.action in ("report", "report-wide"):
        variant = "learned" if args.action == "report" else "wide-flat"
        print(
            json.dumps(
                [compare(label, variant) for label in args.labels or FULL], indent=2
            )
        )
    else:
        for label in args.labels or FULL:
            replay(label, args.action)
