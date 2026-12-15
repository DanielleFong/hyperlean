"""Experimental AArch64 pre-scan. No authorization, mutation or allocation in assembly."""

import os
import platform
import re
import shlex
import subprocess
import sys
from pathlib import Path

from build import BIN, HERE, IR, ROOT, WORK


def built(base):
    if platform.system() != "Darwin" or platform.machine() != "arm64":
        raise ValueError("requires Apple arm64")
    src = WORK / base
    dest = WORK / ("asm-" + base)
    dest.mkdir(exist_ok=True, parents=True)
    text = (src / "ops.c").read_text()
    fn = "lp_con_x2dleche_ConLeche_Expr_Page_lookup___redArg"
    mark = "LEAN_EXPORT lean_object* " + fn + "(lean_object* v_key_"
    if text.count(mark) != 1:
        raise ValueError("unexpected generated code")
    start = text.index(mark)
    end = text.index("\nLEAN_EXPORT", start + len(mark))
    body = text[start:end]
    fields = re.findall(
        r"v_(key|node|value|depth|tail)_\d+_ = lean_ctor_get\(v_x_\d+_, (\d)\);", body
    )
    if (
        fields != list(zip(["key", "node", "value", "depth", "tail"], "01234"))
        or "case 1:" not in body
    ):
        raise ValueError("unexpected branch layout")
    if "lean_dec" in body or "lean_free" in body:
        raise ValueError("non-borrowing lookup")
    wrapped = body.replace(fn, fn + "_checked", 1)
    wrapped += """
_Static_assert(sizeof(lean_object) == 8 && sizeof(void*) == 8, "unsupported word size");
extern lean_object* hl_seek(lean_object*,lean_object*,lean_object*(*)(lean_object*,lean_object*));
LEAN_EXPORT lean_object* LOOKUP(lean_object* key, lean_object* page) {
    return hl_seek(key, page, LOOKUP_checked);
}
""".replace("LOOKUP", fn)
    (dest / "probe.c").write_text(text[:start] + wrapped + text[end:])
    tc = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())

    def run(*args):
        subprocess.run(
            args, env={**os.environ, "MACOSX_DEPLOYMENT_TARGET": "99.0"}, check=True
        )

    run(
        tc / "bin/leanc",
        "-O3",
        "-DNDEBUG",
        "-DLEAN_EXPORTING",
        "-c",
        dest / "probe.c",
        "-o",
        dest / "ops.o",
    )
    run(tc / "bin/clang", "-c", HERE / "Probe.S", "-o", dest / "seek.o")
    rsp = shlex.split((BIN / "hyperlean-worker.rsp").read_text())
    i = rsp.index(str(IR / "ExprOpsC.c.o.export"))
    rsp[i : i + 1] = [str(dest / "ops.o"), str(dest / "seek.o")]
    run(tc / "bin/clang", "-o", dest / "worker", *rsp)
    run(dest / "worker", ROOT / "examples/base-zero.ndjson", "2", "check")


if __name__ == "__main__":
    built(sys.argv[1])
