#!/usr/bin/env python3
"""Self-test for the gate's "a timeout is not a pass" rule (no Lean, no build).

Run:  python3 scripts/test_port_gate_unmeasured.py

Regression case (task port-profinitecohomology-contcochain-api-2-1-1, measured 2026-09-30):
`dashboard/tools/seamcheck.py` emits its rows only when the Lean `run_cmd` finishes, so on
`CFT.ProfiniteCohomology.Deflation` (6829 lines, ~45 min of checking) the gate's 1500 s run
produced zero rows; `port_gate_check.py seams` then read `hidden ours 0` off an empty measurement
and printed GATE PASS.  Two fixes are tested here:

  * a module with `timed_out: true` (or a `script_errors` entry) makes `cmd_seams` fail, naming the
    module and the way to re-run it;
  * `PORT_GATE_ALLOW_UNMEASURED=1` downgrades it to a loud WARNING (for a machine that genuinely
    cannot measure a 45-minute module), so accepting it is an explicit, reportable act.

A fully measured module with no seams still passes.
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
MODULE = "CFT.ProfiniteCohomology.Deflation"
FILE = MODULE.replace(".", "/") + ".lean"


def seams_json(**over):
    m = {"module": MODULE, "lines": 6829, "timed_out": False, "script_errors": [], "partial": False,
         "timeout_s": 1500, "checked": 0, "ok": 0, "fail": 0, "hb_timeout": 0, "fails": []}
    m.update(over)
    return {"summary": {}, "modules": [m]}


def run(payload, env_extra=None):
    env = dict(os.environ)
    env.pop("PORT_GATE_BASE", None)          # compare against nothing: only the timeout logic is under test
    env.pop("PORT_GATE_ALLOW_UNMEASURED", None)
    env.update(env_extra or {})
    (REPO / ".lake").mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, dir=REPO / ".lake") as f:
        json.dump(payload, f)
        path = f.name
    try:
        r = subprocess.run([sys.executable, str(REPO / "scripts/port_gate_check.py"), "seams", path, FILE],
                           cwd=REPO, capture_output=True, text=True, env=env)
        return r.returncode, r.stdout + r.stderr
    finally:
        Path(path).unlink(missing_ok=True)


def main() -> int:
    bad = []

    code, out = run(seams_json(checked=160, ok=70, fail=0))
    if code != 0:
        bad.append(f"measured module with no seams should pass, got exit {code}:\n{out}")

    code, out = run(seams_json(timed_out=True, timeout_s=1500))
    if code == 0:
        bad.append(f"timed-out module must fail the gate, got exit 0:\n{out}")
    elif "timed out" not in out or MODULE not in out:
        bad.append(f"timeout failure must name the module and the reason:\n{out}")
    elif "PORT_GATE_SEAM_TIMEOUT=3000" not in out:
        bad.append(f"timeout failure must suggest a doubled per-module budget:\n{out}")

    code, out = run(seams_json(timed_out=True, timeout_s=1500, checked=21, partial=True, fail=12))
    if code == 0:
        bad.append(f"partially measured module must fail the gate, got exit 0:\n{out}")
    elif "21 declaration(s) measured" not in out:
        bad.append(f"partial failure must report how far the run got:\n{out}")

    code, out = run(seams_json(script_errors=["Deflation.lean:1:0: error: unknown identifier"]))
    if code == 0:
        bad.append(f"module with a script error must fail the gate, got exit 0:\n{out}")

    code, out = run(seams_json(timed_out=True, timeout_s=1500), {"PORT_GATE_ALLOW_UNMEASURED": "1"})
    if code != 0:
        bad.append(f"PORT_GATE_ALLOW_UNMEASURED=1 should downgrade to a warning, got exit {code}:\n{out}")
    elif "WARNING" not in out:
        bad.append(f"the accepted-unmeasured path must warn loudly:\n{out}")

    if bad:
        print("FAIL:\n  " + "\n  ".join(bad))
        return 1
    print("OK: 5 unmeasured-module cases")
    return 0


if __name__ == "__main__":
    sys.exit(main())
