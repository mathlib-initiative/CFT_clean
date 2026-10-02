#!/usr/bin/env python3
"""Self-test for the gate's handling of seamcheck `HB-TIMEOUT` rows (no Lean, no build).

Run:  python3 scripts/test_port_gate_hbtimeout.py

Regression case (task port-slab-11-finalize-1, measured by port-slab-11-finalize): seamcheck kept only the
COUNT of the rows whose strict `.implicit` check ran out of its 400000-unit budget, and `port_gate_check.py
seams` printed `hb-timeout N` without a name. 2 of slab 11's 8 such rows were hidden `ours` seams. The
module JSON is built here by seamcheck's own `parse_row` / `summarise_module` from synthetic rows and fed to
`cmd_seams`:

  * an `HB-TIMEOUT` row does not fail the gate, but the gate prints its module and name (and budget);
  * a row re-checked at `--hb-recheck-units` that FAILS is an ordinary hidden `ours` seam: the gate fails;
  * a re-checked row that passes is counted (`hb-recheck OK 1`) and not listed;
  * JSON written before the names were recorded still reports the count, saying the names are missing.
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "dashboard/tools"))
import seamcheck as sc  # noqa: E402

MODULE = "CFT.Foundations.DualStandardComplex"
FILE = MODULE.replace(".", "/") + ".lean"
P = "CFT.Test."   # theorem names that are in no source and no baseline
HB = f"SEAMCHECK\t{P}hb_row_selftest\tthm\tHB-TIMEOUT\t18734"
OK_RE = f"SEAMCHECK\t{P}hb_ok_selftest\tthm\tOK\t66757\thb-recheck=40000000"
FAIL_RE = (f"SEAMCHECK\t{P}hb_fail_selftest\tthm\tFAIL\t120000\t[CFT.X.w, Foo.bar]\tdefault-ok\thb-superset\tARG ...\t[CFT.X.w]"
           "\t[CFT.X, Mathlib.Foo]\t345\t7\t9\thb-recheck=40000000")


def module_json(lines, drop_names=False):
    rows = [sc.parse_row(l) for l in lines]
    m = sc.summarise_module(MODULE, rows, True, False, [], Path("/nonexistent") / FILE, 1500)
    if drop_names:   # JSON of a seamcheck that predates `hb_timeout_rows`
        m.pop("hb_timeout_rows"); m.pop("hb_rechecked"); m.pop("hb_recheck_units")
    return {"summary": {}, "modules": [m]}


def run(payload):
    env = dict(os.environ)
    env.pop("PORT_GATE_BASE", None)
    env.pop("PORT_GATE_ALLOW_UNMEASURED", None)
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

    code, out = run(module_json([HB, OK_RE]))
    if code != 0:
        bad.append(f"an hb-timeout row alone must not fail the gate, got exit {code}:\n{out}")
    if f"{MODULE}::{P}hb_row_selftest" not in out or "budget 400000" not in out:
        bad.append(f"the gate must name the hb-timeout row, its module and budget:\n{out}")
    if "hb-recheck OK 1" not in out or "hb_ok_selftest" in out:
        bad.append(f"a re-checked row that passed is counted, not listed:\n{out}")

    code, out = run(module_json([HB, FAIL_RE]))
    if code == 0:
        bad.append(f"a re-checked row that FAILS with an `ours` need is a hidden seam: the gate must fail:\n{out}")
    elif "hb_fail_selftest" not in out or "CFT.X.w" not in out:
        bad.append(f"the hidden-seam failure must name the theorem and the definition it needs:\n{out}")

    code, out = run(module_json([HB], drop_names=True))
    if code != 0 or "hb-timeout 1" not in out or "names not recorded" not in out:
        bad.append(f"old JSON (count only) must still report the count and say the names are missing (exit {code}):\n{out}")

    if bad:
        print("FAIL:\n  " + "\n  ".join(bad))
        return 1
    print("OK: 3 hb-timeout cases")
    return 0


if __name__ == "__main__":
    sys.exit(main())
