"""Greedy, cost-sensitive decision-list search, fully offline from a training trace."""

import json
from hashlib import sha256

import numpy as np
from dataset import (
    ACTIONS,
    CACHE,
    CONTINUE,
    FEATURES,
    TEST_SOURCES,
    TRAIN_SOURCES,
    costs,
    read,
    save_training,
    training_rows,
)


def decide(features, policy):
    out = np.zeros(len(features), dtype=np.uint32)
    for f, t, le, gt in reversed(policy):
        vote = np.where(features[:, f] <= t, le, gt)
        out = np.where(vote == CONTINUE, out, vote)
    return out.astype("<u4")


def report(rows, policy):
    actions = decide(rows[:, 5:13], policy)
    values = costs(rows)
    picked = values[np.arange(len(rows)), actions]
    return {
        "rows": len(rows),
        "stock": int(values[:, 0].sum()),
        "selected": int(picked.sum()),
        "estimate": int(values[:, 0].sum() - picked.sum()),
        "counts": np.bincount(actions, minlength=4).tolist(),
    }


def thresholds(x, minimum):
    for f in range(8):
        order = np.argsort(x[:, f], kind="stable")
        vals = x[order, f]
        cuts = np.flatnonzero(vals[:-1] != vals[1:]) + 1
        cuts = cuts[(cuts >= minimum) & (cuts <= len(x) - minimum)]
        yield f, order, vals, cuts


def stump(rows):
    x = rows[:, 5:13]
    scores = costs(rows)
    best = None
    for f, order, values, cuts in thresholds(x, 16):
        sums = scores[order].cumsum(axis=0)
        for n in cuts:
            left = sums[n - 1]
            right = sums[-1] - left
            option = (
                int(left.min() + right.min()),
                f,
                int(values[n - 1]),
                int(left.argmin()),
                int(right.argmin()),
            )
            if best is None or option < best:
                best = option
    return best


def step(rows, policy):
    # Prepend the single exception to the current policy that saves most ticks.
    # Either half may override an earlier decision. Do not reward tiny partitions.
    x = rows[:, 5:13]
    actions = decide(x, policy)
    scores = costs(rows)
    improvements = scores[np.arange(len(rows)), actions, None] - scores
    best = None
    for f, order, values, cuts in thresholds(x, 16):
        sums = improvements[order].cumsum(axis=0)
        for n in cuts:
            left = sums[n - 1]
            for side, score in enumerate((left, sums[-1] - left)):
                a = int(score.argmax())
                rule = [f, int(values[n - 1]), CONTINUE, CONTINUE]
                rule[2 + side] = a
                option = (-int(score[a]), rule)
                if best is None or option < best:
                    best = option
    if not best or best[0] >= 0:
        return None
    return [best[1]] + policy


def binary(policy):
    return len(policy).to_bytes(4, "little") + np.array(policy, dtype="<u4").tobytes()


def pack(rows, policy, dest):
    x = rows[:, 5:13].astype("<u4")
    actions = decide(x, policy)
    encoded = binary(policy)
    dest.write_bytes(
        encoded[:4]
        + len(x).to_bytes(4, "little")
        + encoded[4:]
        + x.tobytes()
        + actions.tobytes()
    )


def fit():
    train, valid = training_rows()
    fingerprint = save_training(train)
    winner = stump(train)
    policy = []
    trials = []
    for i in range(17):
        trials.append(
            {
                "policy": policy,
                "train": report(train, policy),
                "valid": report(valid, policy),
            }
        )
        policy = step(train, policy)
        if policy is None:
            break
    # Retain the best nonempty proposal as an experiment even if stock wins.
    # No external test rows can affect policy selection.
    chosen = min(
        trials[1:] or trials,
        key=lambda row: (row["valid"]["selected"], len(row["policy"])),
    )
    policy = chosen["policy"]
    output = binary(policy)
    (CACHE / "frozen.rules").write_bytes(output)
    merged = np.vstack(
        [read(CACHE / (s + ".csv")) for s in (*TRAIN_SOURCES, *TEST_SOURCES)]
    )
    pack(merged[merged[:, 3] >= 64], policy, CACHE / "policy.bin")
    keys = {tuple(r[1:3]) for r in np.vstack([train, valid])}
    evaluated = {}
    for label in TEST_SOURCES:
        data = read(CACHE / (label + ".csv"))
        filtered = np.array(
            [row for row in data if row[3] >= 64 and tuple(row[1:3]) not in keys]
        )
        evaluated[label] = report(filtered, policy)
    print(
        json.dumps(
            {
                "features": FEATURES,
                "actions": ACTIONS,
                "fitOn": TRAIN_SOURCES,
                "heldOut": TEST_SOURCES,
                "trainingSha": fingerprint,
                "policySha": sha256(output).hexdigest(),
                "stump": winner,
                "chosen": chosen,
                "externalNovel": evaluated,
                "steps": trials,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    fit()
