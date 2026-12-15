# /// script
# requires-python = ">=3.11"
# dependencies = ["orjson==3.13.0"]
# ///
"""Extract dense, self-contained subsets of pinned lean4export 3.1 files."""

import argparse
import hashlib
import mmap
import os
import subprocess
import tempfile
from pathlib import Path

import orjson as json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
INPUTS = Path(os.environ.get("HYPERLEAN_INPUTS", ROOT / ".build/inputs")).resolve()


def mapped(path):
    with path.open("rb") as f:
        return mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ)


class Export:
    def __init__(self, source, index):
        self.data = mapped(source)
        tables = memoryview(mapped(index)).cast("Q")
        self.offsets = {}
        for kind in ("decl", "in", "il", "ie"):
            count = tables[0]
            self.offsets[kind] = tables[1 : 1 + count]
            tables = tables[1 + count :]
        assert not tables
        self.by_id = {}
        self.quotients = []
        for offset in self.offsets["decl"]:
            row = self.row(offset)
            if "inductive" in row:
                for members in row["inductive"].values():
                    for item in members:
                        self.by_id[item["name"]] = offset
                continue
            kind, item = next(iter(row.items()))
            name = item["name"]
            self.by_id[name] = offset
            if kind == "quot":
                self.quotients.append(offset)

    def row(self, offset):
        return json.loads(self.data[offset : self.data.find(b"\n", offset)])

    def name(self, n):
        if not n:
            return ""
        row = self.row(self.offsets["in"][n])
        assert row["in"] == n
        if "str" in row:
            part = row["str"]
            tail = (
                part["str"].replace("%", "%25").replace(".", "%2E").replace("#", "%23")
            )
        else:
            part = row["num"]
            tail = "#" + str(part["i"])
        prefix = self.name(part["pre"])
        return prefix + "." + tail if prefix else tail


# Only these fields encode interned IDs. In particular bvar, idx and i
# are literal numbers. Each list uses its enclosing key's ID namespace.
FIELDS = {
    "in": {
        "in",
        "pre",
        "param",
        "name",
        "typeName",
        "levelParams",
        "all",
        "ctors",
        "induct",
        "ctor",
    },
    "il": {"il", "sort", "us", "succ", "max", "imax"},
    "ie": {"ie", "type", "value", "rhs", "body", "struct", "arg", "fn"},
}
KIND = {field: kind for kind, fields in FIELDS.items() for field in fields}


def rewrite(row, translate):
    for key, value in row.items():
        if isinstance(value, dict):
            rewrite(value, translate)
        elif isinstance(value, list):
            for i, item in enumerate(value):
                if isinstance(item, dict):
                    rewrite(item, translate)
                else:
                    value[i] = translate(KIND[key], item)
        elif key in KIND:
            row[key] = translate(KIND[key], value)


def extract(ex, roots, path):
    keep = set()
    ids = {"in": {0}, "il": {0}, "ie": set()}
    # Quotients are installed together by Lean.
    work = ex.quotients.copy()
    for name, n in roots.items():
        offset = ex.by_id[n]
        if ex.name(n) != name or "thm" not in ex.row(offset):
            raise ValueError(f"wrong theorem at {n}, expected {name}")
        work.append(offset)

    def include(kind, n):
        if n not in ids[kind]:
            offset = ex.offsets[kind][n]
            if ex.row(offset)[kind] != n:
                raise ValueError(f"bad offset for {kind} {n}")
            ids[kind].add(n)
            work.append(offset)
        return n

    while work:
        offset = work.pop()
        if offset in keep:
            continue
        keep.add(offset)
        row = ex.row(offset)
        if "const" in row:
            work.append(ex.by_id[row["const"]["name"]])
        if "proj" in row:
            work.append(ex.by_id[row["proj"]["typeName"]])
        for item in row.values():
            if isinstance(item, dict) and "all" in item:
                work.extend(ex.by_id[n] for n in item["all"])
        rewrite(row, include)
        if len(keep) > 1600000:
            raise ValueError("over budget")

    maps = {k: {n: i for i, n in enumerate(sorted(s))} for k, s in ids.items()}
    with path.open("wb") as f:
        f.write(ex.data[: ex.data.find(b"\n") + 1])
        for offset in sorted(keep):
            row = ex.row(offset)
            rewrite(row, lambda k, n: maps[k][n])
            f.write(json.dumps(row) + b"\n")

    # Invert the ID change after serialization, including every proof body.
    original = {k: sorted(s) for k, s in ids.items()}
    with path.open("rb") as f:
        if json.loads(next(f)) != ex.row(0):
            raise ValueError("header changed")
        for offset, line in zip(sorted(keep), f, strict=True):
            row = json.loads(line)
            rewrite(row, lambda k, n: original[k][n])
            if row != ex.row(offset):
                raise ValueError(f"round trip mismatch at {offset}")


def verify_hash(path, expected):
    with path.open("rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    if digest != expected:
        raise ValueError(f"unexpected SHA-256 for {path}: {digest}")


def main():
    full = json.loads((ROOT / "site/data/matched.json").read_bytes())["cases"]
    sources = {case["sha256"]: label for label, case in full.items()}
    slices = json.loads((ROOT / "device/inputs.json").read_bytes())
    pins = {k: slices[k] for k in ("abc", "four-sphere", "anthropic-sphere")}
    pins.update(json.loads((HERE / "stress.json").read_bytes()))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("keys", nargs="*", help="subset of " + ", ".join(pins))
    args = parser.parse_args()
    keys = args.keys or list(pins)
    if set(keys) - pins.keys():
        parser.error("unsupported slice")
    INPUTS.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=INPUTS) as tmp:
        directory = Path(tmp)
        indexer = directory / "index"
        subprocess.run(
            [
                os.getenv("CXX", "c++"),
                "-std=c++17",
                "-O3",
                HERE / "index.cpp",
                "-o",
                indexer,
            ],
            check=True,
        )
        for expected, label in sources.items():
            targets = [k for k in keys if pins[k]["sourceSha256"] == expected]
            if not targets:
                continue
            source = INPUTS / (label + ".ndjson")
            verify_hash(source, expected)
            index = directory / (label + ".index")
            subprocess.run([indexer, source, index], check=True)
            ex = Export(source, index)
            for key in targets:
                pin = pins[key]
                result = directory / (key + ".ndjson")
                extract(ex, pin["roots"], result)
                verify_hash(result, pin["sha256"])
                result.replace(INPUTS / result.name)
                print(key, pin["sha256"], flush=True)
            del ex
            index.unlink()


if __name__ == "__main__":
    main()
