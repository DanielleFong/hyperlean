"""Materialize and verify a pinned upstream proof tree without changing elan."""

import hashlib
import json
import subprocess
import tarfile
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / "upstream.json").read_text())
BASE = HERE.parent / ".build/kernel-proof"
SOURCE = BASE / ("con-leche-" + PINS["commit"])
ARCHIVE = BASE / "leche.tar.gz"


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def prepare():
    BASE.mkdir(exist_ok=True, parents=True)
    if not ARCHIVE.exists():
        url = (
            "https://codeload.github.com/leanprover/con-leche/tar.gz/" + PINS["commit"]
        )
        with tempfile.TemporaryDirectory(dir=BASE) as folder:
            candidate = Path(folder) / "archive"
            subprocess.run(
                [
                    "curl",
                    "-qfsSL",
                    "--retry",
                    "2",
                    "--max-time",
                    "180",
                    url,
                    "-o",
                    candidate,
                ],
                check=True,
            )
            if digest(candidate) != PINS["sha256"]:
                raise ValueError("archive digest changed")
            candidate.replace(ARCHIVE)
    if digest(ARCHIVE) != PINS["sha256"]:
        raise ValueError("archive digest changed")
    with tarfile.open(ARCHIVE) as archive:
        if not SOURCE.exists():
            with tempfile.TemporaryDirectory(dir=BASE) as folder:
                archive.extractall(folder, filter="data")
                (Path(folder) / SOURCE.name).rename(SOURCE)
        listed = set()
        for item in archive:
            if not item.isfile():
                continue
            path = BASE / item.name
            if path.is_symlink() or not path.is_file():
                raise ValueError(item.name)
            with archive.extractfile(item) as raw:
                expected = hashlib.file_digest(raw, "sha256").hexdigest()
            if digest(path) != expected:
                raise ValueError("modified upstream file " + item.name)
            listed.add(path)
        for path in SOURCE.rglob("*.lean"):
            if ".lake" not in path.parts and path not in listed:
                raise ValueError("untracked Lean input " + str(path))
    print("Verified", len(listed), "upstream files", PINS["commit"])


if __name__ == "__main__":
    prepare()
