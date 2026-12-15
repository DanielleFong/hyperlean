"""Training samples from actual Lean exports. Group duplicate terms before splitting."""

from hashlib import sha256

import numpy as np
from corpora import CACHE

TRAIN_SOURCES = ("four-sphere", "abc")
TEST_SOURCES = ("anthropic-sphere", "roth")
FEATURES = (
    "whnf_core",
    "infer_type",
    "reduce_projection",
    "delta",
    "compare_args",
    "binding",
    "unfold",
    "allocations",
)
ACTIONS = ("stock", "fields", "unfold", "both")
CONTINUE = 4
PENALTY = 1000000


def read(path):
    data = np.loadtxt(path, dtype=np.int64, delimiter=",", ndmin=2)
    if data.shape[1] != 25:
        raise ValueError("schema mismatch")
    return data


def training_rows():
    seen = set()
    train, validation = [], []
    for label in TRAIN_SOURCES:
        for row in read(CACHE / (label + ".csv")):
            if row[3] < 64:
                continue
            key = tuple(row[1:3].tolist())
            if key in seen:
                continue
            seen.add(key)
            part = (
                int.from_bytes(
                    sha256(row[1:3].astype("<u4").tobytes()).digest()[:4], "little"
                )
                % 5
            )
            (train if part else validation).append(row)
    return np.array(train), np.array(validation)


def costs(rows):
    # A capped attempt has cost AND a required stock recheck. Reject logical
    # disagreements separately, rather than trading accuracy for throughput.
    ticks = rows[:, 13::3]
    failures = rows[:, 15::3]
    if (failures == 3).any() or failures[:, 0].any():
        raise ValueError("verdict disagreement")
    return np.where(failures, PENALTY, np.minimum(ticks, PENALTY))


def save_training(rows):
    packed = np.hstack([rows[:, 5:13], costs(rows)]).astype("<u4")
    path = CACHE / "training.bin"
    path.write_bytes(len(rows).to_bytes(4, "little") + packed.tobytes())
    return sha256(path.read_bytes()).hexdigest()


if __name__ == "__main__":
    train, valid = training_rows()
    print(len(train), len(valid), save_training(train))
