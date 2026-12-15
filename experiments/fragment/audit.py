"""Run offline checks across the published proof, machine and timing records."""

import hashlib
import json
from pathlib import Path
from statistics import median

from build import ROOT
from vectors import vectors

HERE = Path(__file__).resolve().parent
RESULTS = HERE / "results"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def data(name):
    path = RESULTS / name
    if path.suffix == ".jsonl":
        return [json.loads(x) for x in path.read_text().splitlines()]
    return json.loads(path.read_text())


def check_selection():
    reference = data("xla.json")
    require(all(r["backend"] == "cpu" for r in reference), "wrong XLA hardware")
    require(sum(r["rows"] for r in reference) == 722754, "traffic count")
    require(sum(r["hits"] for r in reference) == 306292, "hit count")
    for name in ("metal", "cuda1", "cuda2", "compact1", "compact2", "xla"):
        for ref, row in zip(reference, data(name + ".json"), strict=True):
            fields = ["case", "rows", "hits", "rejected"]
            if name != "metal":
                fields.append("sha256")
            require(all(ref[k] == row[k] for k in fields), name)
            require(row["rejected"] == 128, "missing negative control")
            key = {"metal": "asmNs", "xla": "residentNs"}.get(name, "trials")
            require(len(row[key]) == 21, "trial count")
    control = data("vectors.json")
    require(
        hashlib.sha256(b"".join(vectors())).hexdigest() == control["sha256"],
        "synthetic packet",
    )
    for r in control["results"].values():
        require(
            (r["rows"], r["hits"], r["rejected"]) == (384, 321, 128), "mask coverage"
        )


def check_tree():
    rows = data("branches.jsonl")
    require(len(rows) == 90, "branch count")
    for n in [0, 1, 8, 32, 128]:
        orders = set()
        for trial in range(6):
            group = [r for r in rows if r["length"] == n and r["round"] == trial]
            order = tuple(r["strategy"] for r in group)
            require(sorted(order) == ["handle", "replay", "tree"], "bad order")
            orders.add(order)
            for r in group:
                require(r["leafChecks"] == 32 and r["refused"] == 2, "fresh proposals")
                checks = n if r["strategy"] != "replay" else 32 * n
                require(
                    r["prefixChecks"] == checks and r["hits"] == 32 * n - checks,
                    "prefix accounting",
                )
        require(len(orders) == 6, "unbalanced trials")


def check_replays():
    matched = json.loads((ROOT / "site/data/matched.json").read_text())["cases"]
    slices = json.loads((ROOT / "device/inputs.json").read_text())
    pins = {**matched, **slices, **json.loads((HERE / "stress.json").read_text())}
    controls = data("controls.json")
    require(
        len(controls["controls"]) == 9 and len(controls["binary"]) == 7,
        "control matrix",
    )
    for label, item in controls["controls"].items():
        positive = label in {"base-zero", "base-one", "Bare"}
        require(item["all"][0] == int(not positive), label)
    binaries = controls["binary"]
    aliases = {"p64-6": "page", "asm-p64-6": "assembly"}
    for label in ["slean", "nano-lean"]:
        binary = {
            r["binary"]
            for d in matched.values()
            for r in d["rows"]
            if r["label"] == label
        }
        require(len(binary) == 1, label)
        binaries["nano" if label == "nano-lean" else label] = binary.pop()
    for name, times, threads in [("flat", 2, 14), ("short", 4, 1), ("high", 4, 8)]:
        report = data(name + ".json")
        for arm, digest in report["binary"].items():
            require(digest == binaries[aliases.get(arm, arm)], arm)
        for label, digest in report["inputs"].items():
            require(digest == pins[label]["sha256"], label)
            rows = [r for r in report["trials"] if r["case"] == label]
            order = list(report["binary"])
            require(
                [r["arm"] for r in rows] == (order + order[::-1]) * (times // 2), label
            )
            for r in rows:
                require(
                    r["threads"] == threads and r["wallNs"] > 0 and r["peakRSS"] > 0,
                    label,
                )
                if r["arm"] in ("nano", "slean"):
                    continue
                require(r["status"] == "ready" and r["ok"], label)
                if label in matched:
                    require(r["records"] == matched[label]["records"], label)
            seconds = [
                median(r["wallNs"] for r in rows if r["arm"] == a) / 1e9 for a in order
            ]
            print(name, label, " ".join(f"{x:.3f}" for x in seconds))
    full = data("full-intern.jsonl")
    require(
        len(full) == 3 and {Path(r["file"]).stem for r in full} == set(matched),
        "full census coverage",
    )
    require(len(data("intern.jsonl")) == 5, "slice census coverage")
    for r in data("intern.jsonl") + full:
        require(
            Path(r["file"]).stem in pins and 0 < r["priorHits"] <= r["hits"], "census"
        )


def check_proofs():
    proofs = data("proofs.json")
    require(
        proofs["leanToolchain"] == (ROOT / "lean-toolchain").read_text().strip(),
        "version",
    )
    require(len(proofs["axioms"]) == 16, "missing theorem")
    for k, v in proofs["axioms"].items():
        require(set(v) <= {"propext", "Classical.choice", "Quot.sound"}, k)


if __name__ == "__main__":
    check_proofs()
    check_tree()
    check_selection()
    check_replays()
    print("All receipt checks passed.")
