"""Compile only the changed module for isolated screening. No edits to released artifacts."""

import argparse
import hashlib
import json
import os
import shlex
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PIN = json.loads((ROOT / "scripts/upstream.json").read_text())
CL = ROOT / ".build/kernel-proof" / ("con-leche-" + PIN["commit"])
BIN = ROOT / ".lake/build/bin"
IR = CL / ".lake/build/ir/ConLeche/Cached"
WORK = ROOT / ".build/next"


def source(width, depth):
    src = (CL / "ConLeche/Cached/ExprOpsC.lean").read_text()
    if (
        hashlib.sha256(src.encode()).hexdigest()
        != "412504f66e84950f9556e6d0f8ce4f007a664811086db0dce6d39a6b9721a610"
    ):
        raise ValueError("unexpected upstream")
    if width == 0:
        return src
    branch = "_"
    for _ in range(depth):
        branch = f"(.branch _ _ _ _ _ {branch})"
    new = (
        (HERE / "Page.lean.in")
        .read_text()
        .replace("@SHIFT@", str(64 - (width.bit_length() - 1)))
        .replace("@PATTERN@", branch)
    )
    insert = f"some (putPage (memo.getD (Array.replicate {width} .empty)) key p)"
    if width == 1:
        # No directory on short walks. Migrate the single bucket after depth inserts.
        new = (
            new[: new.index("abbrev HTab")]
            + """abbrev HTab (s : Expr → Nat → Expr) := Page s
@[inline] def findPage (p : HTab s) (key : Nat) : Option (PEnt s) := p.lookup key
"""
        )
        insert = "some ((memo.getD .empty).put key p)"
    a = src.index("/-- The hash-map table:")
    b = src.index("/-- The pointer-keyed memo:", a)
    src = src[:a] + new + "\n" + src[b:]
    start = src.index("  match memo with", src.index("def MemoXP.insert"))
    end = src.index("/-- The shared-node step", start)
    src = src[:start] + f"  {insert}\n\n" + src[end:]
    return src.replace("match m[(⟨key⟩ : PKey)]? with", "match findPage m key with", 1)


def build(width, depth):
    if width < 0 or width > 65536 or width & (width - 1) or not (1 <= depth <= 16):
        raise ValueError("invalid page size")
    out = WORK / f"p{width}-{depth}"
    out.mkdir(exist_ok=True, parents=True)
    lean = out / "ExprOpsC.lean"
    lean.write_text(source(width, depth))
    tc = Path(
        subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()
    )
    env = {**os.environ, "MACOSX_DEPLOYMENT_TARGET": "99.0", "LEAN_NUM_THREADS": "3"}

    def run(*args):
        subprocess.run(args, cwd=ROOT, check=True, env=env)

    run(
        "lake",
        "env",
        "lean",
        "--setup",
        IR / "ExprOpsC.setup.json",
        "-c",
        out / "ops.c",
        "-o",
        out / "ExprOpsC.olean",
        lean,
    )
    run(
        tc / "bin/leanc",
        "-O3",
        "-DNDEBUG",
        "-DLEAN_EXPORTING",
        "-c",
        out / "ops.c",
        "-o",
        out / "ops.o",
    )
    rsp = shlex.split((BIN / "hyperlean-worker.rsp").read_text())
    idx = rsp.index(str(IR / "ExprOpsC.c.o.export"))
    rsp[idx] = str(out / "ops.o")
    run(tc / "bin/clang", "-o", out / "worker", *rsp)
    run(out / "worker", ROOT / "examples/base-zero.ndjson", "2", "check")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("width", type=int)
    parser.add_argument("depth", type=int)
    args = parser.parse_args()
    build(args.width, args.depth)
