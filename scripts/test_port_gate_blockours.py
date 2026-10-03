#!/usr/bin/env python3
"""Self-test for the gate's handling of UNCAPTURED seamcheck rows (no Lean, no build).

Run:  python3 scripts/test_port_gate_blockours.py

Regression case (task port-slab-12-finalize-1, measured by port-slab-12-finalize): `port_gate_check.py seams` read
`needs_ours` only for captured rows, so a FAIL row whose `.default` recording or minimisation did not converge
(`captured: false`) passed rule 2 whatever it unfolded; 2 of slab 12's 9 uncaptured hidden rows naming `ours`
constants were seams (`CFT.Cup.FunctorialTate`). seamcheck now runs the ours-blocked `.default` check on such rows
(`--uncaptured-ours-check-units`, columns `blockours=OK|FAIL|HB-TIMEOUT`). The module JSON is built here by
seamcheck's own `parse_row` / `summarise_module` from synthetic rows and fed to `cmd_seams`:

  * `blockours=FAIL` on an uncaptured hidden row is a hidden `ours` seam: the gate fails and names the theorem;
  * `blockours=OK` passes and is counted;
  * `blockours=HB-TIMEOUT` passes, but the gate names the row (undecided);
  * an uncaptured hidden row naming `ours` constants without the field: the gate says whether the JSON predates the
    check or the check was off, by name, and does not fail;
  * an uncaptured row without `ours` constants is not listed;
  * a heartbeat-`DEFAULT-FAIL` row (`default-hb=1`, task port-slab-13-finalize-1: its trace is a prefix) with an EMPTY
    `needs_ours`: `blockours=FAIL` fails the gate and names the row; `blockours=OK` passes; without a verdict (check
    off) it is listed as unjudged.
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


def notcap(name: str, trailing: str = "", ours: str = "CFT.X.w") -> str:
    needs = f"[{ours}, Foo.bar]" if ours else "[Foo.bar]"
    mods = "[CFT.X, Mathlib.Foo]" if ours else "[Mathlib.Foo]"
    return (f"SEAMCHECK\t{P}{name}\tthm\tFAIL\t120\t{needs}\tDEFAULT-FAIL\tNOT-CAPTURED\tARG ...\t[{ours}]"
            f"\t{mods}\t345\t1\t2{trailing}")


BO_FAIL = notcap("bo_fail_selftest", "\tblockours=FAIL\tblockours-ms=2009\tblockours-err=ARG Eq.trans (x = y) ≠ z")
BO_OK = notcap("bo_ok_selftest", "\tblockours=OK\tblockours-ms=59000")
BO_TO = notcap("bo_to_selftest", "\tblockours=HB-TIMEOUT\tblockours-ms=105000")
BO_NONE = notcap("bo_none_selftest")
UP_NONE = notcap("bo_upstream_selftest", ours="")
# slab 13's `TateLES.tateProfiniteLES_exact₁` shape: heartbeat DEFAULT-FAIL, trace all Mathlib, an `ours` seam
HB_FAIL = notcap("hb_fail_selftest", "\tdefault-hb=1\tblockours=FAIL\tblockours-ms=648000\tblockours-err=ARG Eq.trans ≠ f",
                 ours="")
HB_OK = notcap("hb_ok_selftest", "\tdefault-hb=1\tblockours=OK\tblockours-ms=649000", ours="")
HB_NONE = notcap("hb_none_selftest", "\tdefault-hb=1", ours="")


def module_json(lines, units=1000000, drop_field=False):
    rows = [sc.parse_row(l) for l in lines]
    old = sc.BLOCKOURS
    sc.BLOCKOURS = units
    try:
        m = sc.summarise_module(MODULE, rows, True, False, [], Path("/nonexistent") / FILE, 1500)
    finally:
        sc.BLOCKOURS = old
    if drop_field:   # JSON of a seamcheck that predates the ours-blocked check
        m.pop("blockours_units"); m.pop("blockours_rows"); m.pop("blockours")
        for f in m["fails"]:
            f.pop("blockours"); f.pop("blockours_ms"); f.pop("blockours_err")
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

    code, out = run(module_json([BO_FAIL, BO_OK]))
    if code == 0:
        bad.append(f"an uncaptured hidden row with blockours=FAIL is a hidden `ours` seam: the gate must fail:\n{out}")
    elif "bo_fail_selftest" not in out or "CFT.X.w" not in out or "ours-blocked" not in out:
        bad.append(f"the failure must name the theorem, the `ours` constant and the ours-blocked check:\n{out}")

    code, out = run(module_json([BO_OK, BO_TO, UP_NONE]))
    if code != 0:
        bad.append(f"blockours OK / HB-TIMEOUT rows must not fail the gate, got exit {code}:\n{out}")
    if "uncaptured ours-blocked OK 1, HB-TIMEOUT 1" not in out:
        bad.append(f"the gate must count the ours-blocked outcomes:\n{out}")
    if f"{MODULE}::{P}bo_to_selftest" not in out or "bo_ok_selftest" in out:
        bad.append(f"an HB-TIMEOUT row is named, an OK row is not:\n{out}")
    if "bo_upstream_selftest" in out:
        bad.append(f"an uncaptured row without `ours` constants is not listed:\n{out}")

    code, out = run(module_json([BO_NONE, UP_NONE], drop_field=True))
    if code != 0 or "bo_none_selftest" not in out or "predates" not in out or "uncaptured unjudged 1" not in out:
        bad.append(f"old JSON: the unjudged uncaptured `ours` row is named and the JSON said to predate the check "
                   f"(exit {code}):\n{out}")

    code, out = run(module_json([BO_NONE], units=0))
    if code != 0 or "bo_none_selftest" not in out or "check off" not in out:
        bad.append(f"check off: the unjudged row is named and the check said to be off (exit {code}):\n{out}")

    code, out = run(module_json([HB_FAIL, HB_OK]))
    if code == 0:
        bad.append(f"a heartbeat-DEFAULT-FAIL row with empty needs_ours and blockours=FAIL is a hidden seam:\n{out}")
    elif "hb_fail_selftest" not in out or "ran out of heartbeats" not in out or "hb_ok_selftest" in out:
        bad.append(f"the failure must name the heartbeat row (and not the OK one):\n{out}")

    code, out = run(module_json([HB_OK]))
    if code != 0 or "uncaptured ours-blocked OK 1" not in out:
        bad.append(f"a heartbeat row with blockours=OK passes and is counted (exit {code}):\n{out}")

    code, out = run(module_json([HB_NONE], units=0))
    if code != 0 or "hb_none_selftest" not in out or "check off" not in out:
        bad.append(f"check off: the unjudged heartbeat row is named (exit {code}):\n{out}")

    if bad:
        print("FAIL:\n  " + "\n  ".join(bad))
        return 1
    print("OK: 7 uncaptured-row (ours-blocked check) cases")
    return 0


if __name__ == "__main__":
    sys.exit(main())
