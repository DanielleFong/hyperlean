"""Pin each benchmark input and record the executable used on its original bytes."""

import hashlib
import json
import os
import signal
import subprocess
import sys
import time
from pathlib import Path

PROJECT = Path(__file__).resolve().parents[1]
CACHE = Path(os.environ.get("HYPERLEAN_TRACES", PROJECT / "traces"))
ROOT = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0"
DATA = Path(os.environ.get("HYPERLEAN_EXPORTS", PROJECT / "inputs"))
CORPORA = {
    "openai": (
        "frontier/my/four-sphere.ndjson",
        "f4094fdd0b9a04986b198dfec1e21563ac89af87b775c646f7ad4091180081a5",
    ),
    "alpoge": (
        "abc-roth/abc.ndjson",
        "ff171433d3f76546656ddf368168fb4e3dfb924f64850b4b9a9d4ae53bb7b24d",
    ),
    "anthropic": (
        "giants/anthropic-sphere.ndjson",
        "939371adb401facd04b5d09ccd6ca50f7f87574c43236ca641c7edd2d1284597",
    ),
    "roth": (
        "abc-roth/roth.ndjson",
        "8f6457b4618b5fa0e899dff3e7f6b7525306bca991c72dc5439ab1883a782f82",
    ),
    "implication": (
        "frontier/my/implication.ndjson",
        "15722a2b7bec9c408bf906833aaf44c5f4e782e2d5a066c371b73fc9cb740683",
    ),
}


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def run(label, executable=None, tag="stock", extra=None):
    CACHE.mkdir(exist_ok=True, parents=True)
    filename, sha = CORPORA[label]
    source = DATA / filename
    if digest(source) != sha:
        raise ValueError("wrong input " + label)
    checker = executable or PROJECT / ".build/check"
    executable_sha = digest(checker)
    print("verified bytes", label, source.stat().st_size, flush=True)
    env = dict(
        PATH="/usr/bin:/bin",
        HOME=str(Path.home()),
        LEAN_NUM_THREADS="1",
        **(extra or {}),
    )
    receipt = CACHE / f"{label}-{tag}.json"
    receipt.unlink(missing_ok=True)
    start = time.monotonic()
    with (
        (CACHE / f"{label}-{tag}.log").open("wb") as log,
        subprocess.Popen(
            ["/usr/bin/time", "-l", checker, ROOT, "hybrid", source],
            cwd=CACHE,
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=log,
            start_new_session=True,
        ) as p,
    ):
        try:
            output, _ = p.communicate(timeout=3200)
        except subprocess.TimeoutExpired:
            # Kill our timer and its child, never an unrelated checker.
            os.killpg(p.pid, signal.SIGKILL)
            p.wait()
            raise
    wall = time.monotonic() - start
    row = json.loads(output)
    if row["file"] != str(source):
        raise ValueError("wrong input reported")
    row.update(
        file=label,
        bytes=source.stat().st_size,
        inputSHA256=sha,
        binarySHA256=executable_sha,
        engine=tag,
        exit=p.returncode,
        wall=round(wall, 3),
    )
    if digest(source) != sha or digest(checker) != executable_sha:
        raise ValueError("changed input or executable")
    receipt.write_text(json.dumps(row, indent=2) + "\n")
    print(row, flush=True)
    if p.returncode or not row["accepted"]:
        raise ValueError("no acceptance")
    return row


if __name__ == "__main__":
    run(sys.argv[1])
