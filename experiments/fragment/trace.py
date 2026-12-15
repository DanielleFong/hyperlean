"""Generate private packed traffic for the CPU and Metal kernels, outside timed comparisons."""

import os
import shlex
import subprocess
from pathlib import Path

from build import BIN, HERE, IR, ROOT, WORK
from screen import CASES, INPUTS, sha

source = WORK / "asm-p64-6"
out = WORK / "trace"
out.mkdir(exist_ok=True)
tc = Path(
    subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()
)
text = (source / "probe.c").read_text()
needle = "    return hl_seek(key, page,"
if text.count(needle) != 1:
    raise ValueError("probe site changed")
(out / "trace.c").write_text(
    text.replace(needle, "    record_query(key,page);\n" + needle).replace(
        "#include <lean/lean.h>", '#include <lean/lean.h>\n#include "capture.h"'
    )
)
env = {
    **os.environ,
    "MACOSX_DEPLOYMENT_TARGET": "27.0",
    "LEAN_NUM_THREADS": "2",
    "LEAN_ABORT_ON_PANIC": "1",
}
subprocess.run(
    [
        "/usr/bin/clang",
        "-I",
        tc / "include",
        "-O3",
        "-DNDEBUG",
        "-DLEAN_EXPORTING",
        "-I",
        HERE,
        "-c",
        out / "trace.c",
        "-o",
        out / "ops.o",
    ],
    env=env,
    check=True,
)
rsp = shlex.split((BIN / "hyperlean-worker.rsp").read_text())
i = rsp.index(str(IR / "ExprOpsC.c.o.export"))
rsp[i : i + 1] = [str(out / "ops.o"), str(source / "seek.o")]
subprocess.run([tc / "bin/clang", "-o", out / "worker", *rsp], env=env, check=True)
for case in ("abc", "four-sphere", "anthropic-sphere"):
    if sha(INPUTS[case]) != CASES[case]["sha256"]:
        raise ValueError("input drift")
    subprocess.run(
        [out / "worker", INPUTS[case], "2", "check"],
        cwd=out,
        env={**env, "HYPERLEAN_CAPTURE": str(out / (case + ".bin"))},
        check=True,
    )
