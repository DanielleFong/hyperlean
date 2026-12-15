"""Train on a wider corpus, charging failed alternatives for the full retry.

No clipped costs, names, corpus identifiers or future counters enter a rule.
The full export tests are opened only after the chosen model is frozen.
"""

import argparse
import hashlib
import json
from pathlib import Path

import numpy as np
from corpora import CACHE, digest
from dataset import ACTIONS, CONTINUE, read
from experiment import FULL, THEOREMS, outcome
from fit import binary, decide, thresholds

HERE = Path(__file__).resolve().parent
TRAIN = ("implication", "four-sphere", "abc")
SPLIT_SEED = b"megacook.reduction.2"
MIN_LEAVES = (32, 128, 512)
MAX_STEPS = 12


def training_digest(source):
    # Wall times vary on replay and never enter a policy or this checksum.
    rows = read(CACHE / f"{source}.csv")
    rows[:, 14::3] = 0
    return hashlib.sha256(rows.astype("<i8").tobytes()).hexdigest()


def groups(rows):
    return [row.tobytes() for row in rows[:, 1:3].astype("<u4")]


def distinct(rows, seen):
    ids = []
    for i, key in enumerate(groups(rows)):
        if key in seen:
            continue
        ids.append(i)
        seen.add(key)
    return rows[ids]


def bucket(key):
    return hashlib.sha256(SPLIT_SEED + key).digest()[0] % 5


def validate(rows):
    if len(rows) == 0 or (rows[:, 3] < 64).any():
        raise ValueError("missing eligible rows")
    if (rows[:, 15::3] > 2).any() or (rows[:, 15] != 0).any():
        raise ValueError("logical mismatch")
    if (rows[:, 14::3] <= 0).any():
        raise ValueError("missing counterfactual")
    return rows


def retry_cost(rows):
    # Every candidate gets its measured allocation count. Add the whole original
    # when that attempt would need to be discarded after exhaustion.
    return rows[:, 13::3] + np.where(rows[:, 15::3] != 0, rows[:, 13, None], 0)


def partitions():
    outcome("implication", "train")
    datasets = [read(CACHE / f"{s}.csv") for s in TRAIN]
    if len(datasets[0]) != THEOREMS["implication"]:
        raise ValueError("incomplete implication trace")
    rows = np.vstack(datasets)
    seen = set()
    data = validate(distinct(rows[rows[:, 3] >= 64], seen))
    folds = np.array([bucket(key) for key in groups(data)])
    return data[folds != 0], data[folds == 0], seen


def summarize(rows, policy):
    actions = decide(rows[:, 5:13], policy)
    costs = retry_cost(rows)
    delta = costs[:, 0] - costs[np.arange(len(rows)), actions]
    return {
        "rows": len(rows),
        "counts": np.bincount(actions, minlength=4).tolist(),
        "stockTicks": int(costs[:, 0].sum()),
        "savedTicks": int(delta.sum()),
        "bestPerRowSavings": int((costs[:, 0] - costs.min(axis=1)).sum()),
        "maxRegression": int(-delta.min(initial=0)),
        "wins": int((delta > 0).sum()),
        "losses": int((delta < 0).sum()),
        "retries": int((rows[np.arange(len(rows)), 15 + 3 * actions] != 0).sum()),
    }


def hill_climb(rows, minimum, penalty, weights=None):
    x = rows[:, 5:13]
    scores = retry_cost(rows)
    scores += penalty * np.maximum(scores - scores[:, :1], 0)
    if weights is not None:
        scores *= weights[:, None]
    splits = list(thresholds(x, minimum))
    policy = []
    for _ in range(MAX_STEPS):
        choices = decide(x, policy)
        gain = scores[np.arange(len(rows)), choices, None] - scores
        best = None
        for f, order, values, cuts in splits:
            if not len(cuts):
                continue
            prefix = gain[order].cumsum(axis=0)
            left = prefix[cuts - 1]
            for side, benefit in enumerate((left, prefix[-1] - left)):
                cut, action = np.unravel_index(benefit.argmax(), benefit.shape)
                rule = [f, int(values[cuts[cut] - 1]), CONTINUE, CONTINUE]
                rule[side + 2] = int(action)
                proposal = (-int(benefit[cut, action]), rule)
                if best is None or proposal < best:
                    best = proposal
        if best is None or best[0] >= 0:
            return
        policy = [best[1], *policy]
        yield policy


def fit():
    train, valid, _ = partitions()
    paths = []
    candidates = {}
    for minimum in MIN_LEAVES:
        for penalty in (0, 1, 3):
            steps = []
            for policy in hill_climb(train, minimum, penalty):
                training = summarize(train, policy)
                validation = summarize(valid, policy)
                steps.append([training["savedTicks"], validation["savedTicks"]])
                if training["savedTicks"] > 0:
                    candidates[binary(policy)] = (validation["savedTicks"], policy)
            paths.append(
                {
                    "minLeaf": minimum,
                    "extraLossPenalty": penalty,
                    "trainingAndValidationSavedTicks": steps,
                }
            )
    candidates[binary([])] = (0, [])
    _, policy = min(
        candidates.values(), key=lambda pair: (-pair[0], len(pair[1]), pair[1])
    )
    encoded = binary(policy)
    (CACHE / "wide.rules").write_bytes(encoded)
    return {
        "sources": {s: training_digest(s) for s in TRAIN},
        "actions": ACTIONS,
        "uniqueCandidates": len(candidates),
        "rules": policy,
        "sha256": hashlib.sha256(encoded).hexdigest(),
        "train": summarize(train, policy),
        "validation": summarize(valid, policy),
        "alwaysFieldFirstValidation": summarize(valid, [[0, 0, 1, 1]]),
        "search": paths,
    }


def evaluation(label):
    # Include each sampled theorem only once. Exclude all fit and validation IDs.
    _, _, seen = partitions()
    model = json.loads((HERE / "wide.json").read_text())
    policy = model["rules"]
    if hashlib.sha256(binary(policy)).hexdigest() != model["sha256"]:
        raise ValueError("bad policy")
    if any(training_digest(s) != sha for s, sha in model["sources"].items()):
        raise ValueError("training traces changed, refit first")
    result = outcome(label, "sample")
    source = CACHE / f"{label}-sample.csv"
    data = read(source)
    if len(data) != THEOREMS[label]:
        raise ValueError("missing theorem rows")
    mask = (data[:, 3] >= 64) & ((data[:, 2] % 64 == 0) | (data[:, 13] >= 300000))
    if not np.array_equal(mask, data[:, 17] > 0):
        raise ValueError("incomplete sample")
    eligible = validate(distinct(data[mask], seen))
    pilot = json.loads((HERE / "policy.json").read_text())["chosen"]["policy"]
    methods = {
        "pilot": pilot,
        "wide": policy,
        "fields": [[0, 0, 1, 1]],
        "unfold": [[0, 0, 2, 2]],
        "both": [[0, 0, 3, 3]],
    }
    # The tail stratum overlaps the systematic sample. Do not add the two.
    subsets = {
        "systematic": eligible[eligible[:, 2] % 64 == 0],
        "expensive": eligible[eligible[:, 13] >= 300000],
    }
    reports = {
        key: {name: summarize(rows, rules) for name, rules in methods.items()}
        for key, rows in subsets.items()
    }
    return {
        "replay": result,
        "sha256": digest(source),
        "theorems": len(data),
        "sampled": int(mask.sum()),
        "novel": len(eligible),
        "byStratum": reports,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["fit", "test"])
    parser.add_argument("labels", nargs="*")
    args = parser.parse_args()
    data = (
        fit()
        if args.action == "fit"
        else [evaluation(label) for label in args.labels or FULL]
    )
    print(json.dumps(data, indent=2))
