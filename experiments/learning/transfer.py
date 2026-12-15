"""Fit a cost-based schedule on fixed initial segments of the giant traces.
Use an advisory history of repeated terms as a separate comparator.
"""

import argparse
import hashlib
import json

import numpy as np
from corpora import CACHE
from experiment import FULL, HERE, THEOREMS, outcome, pilot, wide
from fit import binary, decide
from refit import distinct, groups, hill_climb, partitions, retry_cost, validate

SOURCES = ("openai", "alpoge")
LIMIT = 50000


def take(label, count=None):
    path = CACHE / f"{label}-sample.csv"
    if count and count <= 60000:
        bounded = CACHE / f"{label}-first60000.csv"
        if bounded.exists():
            path = bounded
    data = np.loadtxt(path, delimiter=",", dtype=np.int64, max_rows=count)
    if data.shape != (count or THEOREMS[label], 25):
        raise ValueError("incomplete trace")
    mask = (data[:, 3] >= 64) & ((data[:, 2] % 64 == 0) | (data[:, 13] >= 300000))
    if not np.array_equal(mask, data[:, 17] > 0):
        raise ValueError("missing or extra label")
    return data, mask


def history_fit():
    seen = set()
    samples = []
    for label in SOURCES:
        outcome(label, "stock")
        data, mask = take(label, LIMIT)
        samples.append(distinct(data[mask], seen))
    return validate(np.vstack(samples))


def split(rows):
    held = np.array(
        [
            hashlib.sha256(b"giant split 1" + key).digest()[0] % 5 == 0
            for key in groups(rows)
        ]
    )
    return rows[~held], rows[held]


def weights(rows):
    # A prevalence proxy. The hash is deterministic and is not a proof
    # of random sampling. Avoid counting expensive sampled proofs twice.
    return np.where(rows[:, 13] >= 300000, 1, 64)


def measure(rows, actions):
    scores = retry_cost(rows)
    took = scores[np.arange(len(rows)), actions]
    saved = scores[:, 0] - took
    return {
        "rows": len(rows),
        "counts": np.bincount(actions, minlength=4).tolist(),
        "stock": int(scores[:, 0].sum()),
        "saved": int(saved.sum()),
        "weightedSaved": int(saved @ weights(rows)),
        "bestOfFour": int((scores[:, 0] - scores.min(axis=1)).sum()),
        "retries": int((rows[np.arange(len(rows)), 15 + 3 * actions] != 0).sum()),
    }


def schedule(rows, model):
    return measure(rows, decide(rows[:, 5:13], model))


def train():
    pool = history_fit()
    fit, validation = split(pool)
    models = {binary([]): []}
    for minimum in (16, 64, 128):
        for loss in (0, 1, 3):
            for w in (None, weights(fit)):
                for model in hill_climb(fit, minimum, loss, w):
                    models[binary(model)] = model
    # Require a nonnegative result both before and after adjusting for the
    # oversampling of expensive proofs. Stock wins any zero tie.
    survivors = []
    for model in models.values():
        a, b = schedule(fit, model), schedule(validation, model)
        if min(a["saved"], b["saved"], a["weightedSaved"], b["weightedSaved"]) < 0:
            continue
        survivors.append((-b["weightedSaved"], len(model), model))
    model = min(survivors)[2]
    counts = pool.copy()
    counts[:, 14::3] = 0
    return {
        "sources": SOURCES,
        "prefixTheorems": LIMIT,
        "labelSHA256": hashlib.sha256(counts.astype("<i8").tobytes()).hexdigest(),
        "candidates": len(models),
        "survivors": len(survivors),
        "policy": model,
        "policySHA256": hashlib.sha256(binary(model)).hexdigest(),
        "train": schedule(fit, model),
        "validation": schedule(validation, model),
        "validationWide": schedule(validation, wide()),
    }


def evaluate(label, cut=None):
    training = history_fit()
    model = json.loads((HERE / "giant.json").read_text())
    if json.loads(json.dumps(train())) != model:
        raise ValueError("retrained model differs from frozen schedule")
    outcome(label, "stock")
    if cut is None:
        outcome(label, "sample")
    data, mask = take(label, cut)
    if label in SOURCES:
        mask[:LIMIT] = False
    rows = validate(distinct(data[mask], set()))
    # A history hit is a hint about the cheapest previous order. In a live
    # checker even a collision must always go through all theorem checks.
    history = dict(
        zip(groups(training), retry_cost(training).argmin(axis=1), strict=True)
    )
    keys = groups(rows)
    hit = np.array([k in history for k in keys])
    advice = np.array([history.get(k, 0) for k in keys], dtype=np.int64)
    # All pilot training/validation inputs are also in the wide pool.
    # Exclude the union for fair cross-model comparisons.
    _, _, prior = partitions()
    other_seen = np.array([k in prior for k in keys])
    novel = rows[~(hit | other_seen)]
    methods = {
        "giant": model["policy"],
        "wide": wide(),
        "pilot": pilot(),
        "fields": [[0, 0, 1, 1]],
        "unfold": [[0, 0, 2, 2]],
        "both": [[0, 0, 3, 3]],
    }
    splits = {
        "regularSample": novel[novel[:, 13] < 300000],
        "expensive": novel[novel[:, 13] >= 300000],
    }
    return {
        "source": label,
        "throughRow": len(data),
        "uniqueEligibleSampled": len(rows),
        "historyHits": int(hit.sum()),
        "otherFitOrValidationExcluded": int((~hit & other_seen).sum()),
        "historyElseStock": measure(rows, advice),
        "novel": {
            key: {name: schedule(part, policy) for name, policy in methods.items()}
            for key, part in splits.items()
        },
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["train", "evaluate"])
    parser.add_argument("labels", nargs="*")
    depth = parser.add_mutually_exclusive_group()
    depth.add_argument("--cut", type=int, default=60000)
    depth.add_argument("--full", action="store_true")
    args = parser.parse_args()
    report = (
        train()
        if args.action == "train"
        else [
            evaluate(key, None if args.full else args.cut)
            for key in args.labels or FULL
        ]
    )
    print(json.dumps(report, indent=2))
