#!/usr/bin/env python3
"""Transparent `lean` wrapper that records the cost of every module Lake compiles.

Each `lean <Module>.lean …` invocation is forwarded to the real compiler unchanged, and
appends one line to `$BENCH_LOG`:

    <path/to/Module.lean>\t<wall s>\t<user s>\t<sys s>\t<maxrss kB>\t<exit code>

Getting Lake to call it is the non-obvious part (TechDebt.md Part II §17): `LEAN=…` and
`LEAN_SYSROOT=…` do not work, Lake runs `<sysroot>/bin/lean` of the sysroot its own binary
lives in. `bench.py shadow DIR` therefore builds a *shadow sysroot* — everything symlinked to
the real toolchain except `bin/lean` (a script exec'ing this file with `LEAN_REAL` set) and
`bin/lake` (a copy) — and `BENCH_LOG=… DIR/bin/lake build` is the instrumented build.

The real compiler is `$LEAN_REAL` if set, else `$LEAN_SYSROOT/bin/lean`, else the elan proxy
`~/.elan/bin/lean`, else `elan which lean`. Invocations without a `.lean` argument
(`--print-prefix`, `--githash`, `--version`) are simply forwarded. Nothing is written when
`BENCH_LOG` is unset. `bench.py collect` turns the log into a per-module cost table.
"""

import os
import resource
import subprocess
import sys
import time
from pathlib import Path


def real_lean() -> str:
    for cand in (os.environ.get("LEAN_REAL"),
                 os.path.join(os.environ.get("LEAN_SYSROOT", ""), "bin", "lean")
                 if os.environ.get("LEAN_SYSROOT") else None,
                 os.path.expanduser("~/.elan/bin/lean")):
        if cand and os.access(cand, os.X_OK) and Path(cand).resolve() != Path(__file__).resolve():
            return cand
    out = subprocess.run(["elan", "which", "lean"], capture_output=True, text=True)
    if out.returncode == 0 and out.stdout.strip():
        return out.stdout.strip()
    sys.exit("lean-timed: cannot find the real lean (set LEAN_REAL)")


def main() -> int:
    args = sys.argv[1:]
    lean = real_lean()
    env = dict(os.environ)
    env.pop("LEAN", None)  # never let a child Lake re-enter the wrapper
    module = next((a for a in args if a.endswith(".lean") and not a.startswith("-")), None)
    log = os.environ.get("BENCH_LOG")
    if not (module and log):
        return subprocess.call([lean, *args], env=env)
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    t0 = time.monotonic()
    rc = subprocess.call([lean, *args], env=env)
    wall = time.monotonic() - t0
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    user = after.ru_utime - before.ru_utime
    system = after.ru_stime - before.ru_stime
    maxrss = after.ru_maxrss  # kB on Linux; the max over children, i.e. this lean
    try:
        with open(log, "a", encoding="utf-8") as fh:
            fh.write(f"{module}\t{wall:.3f}\t{user:.3f}\t{system:.3f}\t{maxrss}\t{rc}\n")
    except OSError as exc:
        print(f"lean-timed: could not append to {log}: {exc}", file=sys.stderr)
    return rc


if __name__ == "__main__":
    sys.exit(main())
