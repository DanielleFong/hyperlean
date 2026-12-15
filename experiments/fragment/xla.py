"""Lower ordered lookup to XLA. Require the selected backend, never relabel fallback."""

import argparse
import hashlib
import json
from pathlib import Path
from time import perf_counter_ns

import jax
import jax.numpy as jnp
import numpy as np


def first(rows):
    # Only the 15 input words are transferred. No oracle in device memory.
    candidates = rows[:, 2:14].reshape((-1, 6, 2))
    equal = jnp.all(candidates == rows[:, None, :2], axis=2)
    slots = jnp.arange(6, dtype=jnp.uint32)
    active = slots[None, :] < rows[:, 14:15]
    return jnp.min(jnp.where(equal & active, slots, jnp.uint32(6)), axis=1)


def run(path, device):
    data = path.read_bytes()
    if not data or len(data) % 64:
        raise ValueError("invalid packet length")
    rows = np.frombuffer(data, dtype="<u4").reshape(-1, 16)
    if np.any(rows[:, 14] > 6):
        raise ValueError("invalid bucket")
    oracle = rows[:, 15]
    words = rows[:, :15].copy()
    begin = perf_counter_ns()
    tensor = jax.device_put(words, device).block_until_ready()
    uploaded = perf_counter_ns()
    compiled = jax.jit(first).lower(tensor).compile()
    ready = perf_counter_ns()
    resident, readback = [], []
    for trial in range(23):
        start = perf_counter_ns()
        out = compiled(tensor).block_until_ready()
        end = perf_counter_ns()
        got = np.array(out, copy=True)
        copied = perf_counter_ns()
        if not np.array_equal(oracle, got):
            raise ValueError("wrong slot")
        if trial >= 2:
            resident.append(end - start)
            readback.append(copied - start)
    poisoned = min(128, len(got))
    got[:poisoned] = (got[:poisoned] + 1) % 7
    if np.count_nonzero(got != oracle) != poisoned:
        raise ValueError("fault injection failed")
    return {
        "case": path.stem,
        "device": device.device_kind,
        "backend": device.platform,
        "jax": jax.__version__,
        "sha256": hashlib.sha256(data).hexdigest(),
        "rows": len(got),
        "hits": int((oracle < 6).sum()),
        "rejected": poisoned,
        "uploadNs": uploaded - begin,
        "compileNs": ready - uploaded,
        "residentNs": resident,
        "readbackTotalNs": readback,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", choices=["cpu", "gpu", "tpu"])
    parser.add_argument("files", type=Path, nargs="+")
    args = parser.parse_args()
    target = jax.devices(args.backend)[0]
    if target.platform != args.backend:
        raise SystemExit("wrong backend")
    print(json.dumps([run(path, target) for path in args.files], indent=2))
