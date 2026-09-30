#!/usr/bin/env python3
"""Self-test for the `ours` / `upstream` classifier (no Lean, no build).

Run:  python3 scripts/test_port_gate_classifier.py

Regression case (task port-slab-02-fix-3-1, found by review of port-slab-02-fix-3): the checker and the
gate decided `ours` by the constant's NAME (`CFT.` prefix). Definitions declared in CFT modules under
Mathlib namespaces -- `Rep.ofMulActionDualIso` (CFT.Foundations.DualStandardComplex),
`HomologicalComplex.reshape`, `ChainComplex.ConnectData.*`, `TopRep.*` in CFT.ForMathlib -- were
therefore `upstream`: a hidden seam on them passed rule 2 as `hidden_needs_upstream_only`, and a
declared one needed no verdict. The classifier now reads the DECLARING MODULE (seamcheck column 9,
`needs_ours`, computed in Lean via `env.getModuleIdxFor?`); the name prefix is only the fallback for
rows/JSON written before the field existed.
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
sys.path.insert(0, str(REPO / "scripts"))
from seamcheck import classify_needs  # noqa: E402
from port_gate_check import ours_needs  # noqa: E402

MODULE = "CFT.Foundations.DualStandardComplex"
FILE = MODULE.replace(".", "/") + ".lean"
THM = "CFT.Test.fake_seam_theorem_for_classifier_selftest"   # not in the source, not in the baseline


def row(needs, ours=None, mods=None):
    f = ["SEAMCHECK", THM, "thm", "FAIL", "3", "[" + ", ".join(needs) + "]", "default-ok", "min", "ARG … ≠ …"]
    if ours is not None:
        f += ["[" + ", ".join(ours) + "]", "[" + ", ".join(mods or []) + "]"]
    return f


def seams_json(fail):
    m = {"module": MODULE, "lines": 200, "timed_out": False, "completed": True, "script_errors": [],
         "partial": False, "timeout_s": 1500, "checked": 1, "ok": 0, "fail": 1, "hb_timeout": 0,
         "fails": [dict({"name": THM, "declared": False, "weak_markers": [], "line": None, "captured": True,
                         "default": "default-ok", "err": ""}, **fail)]}
    return {"summary": {}, "modules": [m]}


def run(payload):
    env = dict(os.environ)
    env.pop("PORT_GATE_BASE", None)
    env.pop("PORT_GATE_ALLOW_UNMEASURED", None)
    (REPO / ".lake").mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, dir=REPO / ".lake") as fh:
        json.dump(payload, fh)
        path = fh.name
    try:
        r = subprocess.run([sys.executable, str(REPO / "scripts/port_gate_check.py"), "seams", path, FILE],
                           cwd=REPO, capture_output=True, text=True, env=env)
        return r.returncode, r.stdout + r.stderr
    finally:
        Path(path).unlink(missing_ok=True)


def main() -> int:
    bad = []

    # seamcheck row parsing: the Lean-side module classification wins over the name.
    needs = ["Rep.ofMulActionDualIso", "CategoryTheory.ShortComplex.mk", "_private.CFT.Foundations.X.0.CFT.y"]
    mods = ["CFT.Foundations.DualStandardComplex", "Mathlib.Algebra.Homology.ShortComplex.Basic", "CFT.Foundations.X"]
    ours, nm = classify_needs(needs, row(needs, [needs[0], needs[2]], mods))
    if ours != [needs[0], needs[2]]:
        bad.append(f"module-classified ours = {ours}, expected Rep.ofMulActionDualIso and the private CFT constant")
    if nm != dict(zip(needs, mods)):
        bad.append(f"needs_modules = {nm}, expected the need -> module map")
    # old rows (no columns 9/10): the prefix fallback, which now also knows `_private.CFT.`
    ours, nm = classify_needs(needs, row(needs))
    if ours != [needs[2]] or nm is not None:
        bad.append(f"old-row fallback gave {ours}/{nm}, expected the `_private.CFT.` constant only and no module map")
    # a need with an empty ours list stays upstream, whatever its name
    ours, _ = classify_needs(["CFT.looks_ours"], row(["CFT.looks_ours"], [], ["Mathlib.Foo"]))
    if ours:
        bad.append(f"a need declared in Mathlib must not be ours because of its name, got {ours}")

    # the gate: rule 2 on a hidden seam whose only need is a non-`CFT.`-named definition of a CFT module
    code, out = run(seams_json({"needs": ["Rep.ofMulActionDualIso"], "needs_ours": ["Rep.ofMulActionDualIso"],
                                "needs_modules": {"Rep.ofMulActionDualIso": MODULE}}))
    if code == 0 or "hidden `ours` seams" not in out or "Rep.ofMulActionDualIso" not in out:
        bad.append(f"hidden seam on Rep.ofMulActionDualIso (declared in {MODULE}) must fail rule 2, got exit {code}:\n{out}")
    code, out = run(seams_json({"needs": ["Rep.ofMulAction"], "needs_ours": [],
                                "needs_modules": {"Rep.ofMulAction": "Mathlib.RepresentationTheory.Rep.Basic"}}))
    if code != 0:
        bad.append(f"hidden seam needing only a Mathlib definition is not rule 2's business, got exit {code}:\n{out}")
    # JSON without `needs_ours` (written by an older checker): prefix fallback, both ways
    code, out = run(seams_json({"needs": ["CFT.Foundations.someDef"]}))
    if code == 0:
        bad.append(f"old JSON: a `CFT.`-named need must still fail rule 2 when hidden, got exit 0:\n{out}")
    code, out = run(seams_json({"needs": ["Rep.ofMulActionDualIso"]}))
    if code != 0:
        bad.append(f"old JSON: without the field the gate cannot know the module and falls back to the prefix, got exit {code}:\n{out}")

    if bad:
        print("FAIL:\n  " + "\n  ".join(bad))
        return 1
    print("OK: 8 ours/upstream classifier cases")
    return 0


if __name__ == "__main__":
    sys.exit(main())
