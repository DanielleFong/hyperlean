"""Re-elaborate the complete worker dependency tree from a verified pristine archive."""

import os
import shutil
import subprocess
import sys

from build import CL, ROOT, WORK, source


def rebuild():
    path = WORK / "recheck"
    path.mkdir(parents=True, exist_ok=True)
    for item in ("HyperLean", "LeanSquared", "ProofGate", "scripts"):
        shutil.copytree(ROOT / item, path / item, dirs_exist_ok=True)
    for name in (
        "lakefile.toml",
        "lean-toolchain",
        "Bridge.lean",
        "Main.lean",
        "ModuleWorker.lean",
        "TreeBench.lean",
        "InternBench.lean",
    ):
        shutil.copy2(ROOT / name, path / name)
    dst = path / CL.relative_to(ROOT)
    dst.parent.mkdir(exist_ok=True, parents=True)
    if not dst.exists():
        shutil.copyfile(CL.parent / "leche.tar.gz", dst.parent / "leche.tar.gz")
        subprocess.run([sys.executable, "scripts/fetch.py"], cwd=path, check=True)
    target = dst / "ConLeche/Cached/ExprOpsC.lean"
    target.write_text(source(64, 6))
    env = {**os.environ, "LEAN_NUM_THREADS": "3"}
    subprocess.run(["lake", "build"], cwd=path, check=True, env=env)
    subprocess.run(
        ["lake", "env", "lean", ROOT / "experiments/fragment/Correct.lean"],
        cwd=path,
        check=True,
        env=env,
    )


if __name__ == "__main__":
    rebuild()
