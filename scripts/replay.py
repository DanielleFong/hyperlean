"""Verify one published workload in a new process. No acceptance cache."""

import argparse
import hashlib
import json
import os
import subprocess
import time
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "site/data"
SOURCES = json.loads((DATA / "sources.json").read_text())
CASES = json.loads((DATA / "matched.json").read_text())["cases"]


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def matches(path, case):
    return path.stat().st_size == case["bytes"] and digest(path) == case["sha256"]


def materialize(label, case):
    folder = ROOT / ".build/inputs"
    folder.mkdir(exist_ok=True, parents=True)
    path = folder / (label + ".ndjson")
    if path.is_file():
        return path
    with TemporaryDirectory(dir=folder) as tmp:
        compressed = Path(tmp) / "input.zst"
        staged = Path(tmp) / "export"
        subprocess.run(
            [
                "curl",
                "-qfsSL",
                "--proto",
                "=https",
                "--retry",
                "2",
                "--max-filesize",
                str(1024**3),
                SOURCES[label],
                "-o",
                compressed,
            ],
            check=True,
        )
        with staged.open("wb") as f:
            subprocess.run(["zstd", "-dc", compressed], stdout=f, check=True)
        if not matches(staged, case):
            raise SystemExit(
                "Export changed. The benchmark pins require the original bytes."
            )
        staged.replace(path)
    return path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("label", choices=sorted(SOURCES))
    parser.add_argument("--file", type=Path, help="existing uncompressed export")
    parser.add_argument(
        "--worker", type=Path, default=ROOT / ".lake/build/bin/hyperlean-worker"
    )
    parser.add_argument("--jobs", type=int, default=14, choices=range(1, 65))
    args = parser.parse_args()
    worker = args.worker.resolve(strict=True)
    case = CASES[args.label]
    path = args.file or materialize(args.label, case)
    if not matches(path, case):
        raise SystemExit("Wrong size or SHA-256")
    before = digest(worker)
    start = time.monotonic_ns()
    run = subprocess.run(
        [worker, path, str(args.jobs), "check"],
        check=True,
        capture_output=True,
        text=True,
        env={**os.environ, "LEAN_NUM_THREADS": str(args.jobs)},
    )
    duration = time.monotonic_ns() - start
    answer = json.loads(run.stdout)
    if answer.get("ok") is not True or answer.get("status") != "ready":
        raise SystemExit("Incomplete verification")
    if (
        answer.get("records") != case["records"]
        or not matches(path, case)
        or digest(worker) != before
    ):
        raise SystemExit("Changed file, binary or record count")
    print(
        json.dumps(
            {
                "label": args.label,
                "sha256": case["sha256"],
                "workers": args.jobs,
                "binary": before,
                "wallNs": duration,
                "result": answer,
            }
        )
    )


if __name__ == "__main__":
    main()
