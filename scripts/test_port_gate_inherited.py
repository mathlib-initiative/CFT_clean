#!/usr/bin/env python3
"""Self-test for `port_gate_check.inherited_theorem` / `decl_block` (no Lean, no build).

Run:  python3 scripts/test_port_gate_inherited.py

Rule 2 exempts a declaration whose source text is byte-identical (modulo whitespace) to the
merge base: it cannot have gained a seam from the PR.  The exemption is computed from the source
block, so the set of keywords `decl_block` recognises decides which inherited seams are exempt.

Regression case (task port-profinitecohomology-contcochain-api-2-1-1, measured 2026-09-30 on
`CFT/ProfiniteCohomology/Deflation.lean`): 2 of the module's 26 inherited hidden `ours` seams are
*named instances* (`coinflationHomology_bot_isIso`, `modifiedHomologyZeroToHomologyZero_mono`).
`decl_block` only matched `theorem|lemma`, so those two were charged to any PR that touched the
file, however unrelated the change.  An anonymous instance has no source block at all and can only
be exempted by `dashboard/seam-baseline.json`.
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from port_gate_check import decl_block, inherited_theorem  # noqa: E402

BASE = """\
import CFT.Foundations.Basic

namespace CFT.Test

/-- A theorem. -/
theorem thm_unchanged (n : Nat) : n = n := rfl

/-- A named instance carrying a seam. -/
instance inst_unchanged (n : Nat) : Subsingleton (Fin 1) := by
  infer_instance

/-- An instance with no name: not findable in the source. -/
instance : Subsingleton (Fin 1) := by infer_instance

noncomputable def prop_def (n : Nat) : n = n := rfl

theorem thm_edited (n : Nat) : n + 0 = n := by
  simp

theorem primed' (n : Nat) : n = n := rfl

theorem Sub.dotted (n : Nat) : n = n := rfl

theorem pair (n : Nat) : n = n := rfl

theorem pair' (n : Nat) : n + 0 = n := by
  simp

end CFT.Test
"""

CUR = BASE.replace("theorem thm_edited (n : Nat) : n + 0 = n := by\n  simp",
                   "theorem thm_edited (n : Nat) : n + 0 = n := by\n  omega").replace(
                   "theorem pair' (n : Nat) : n + 0 = n := by\n  simp", "theorem pair' (n : Nat) : n + 0 = n := by\n  omega")


def main() -> int:
    bad = []

    def expect(short, want, src=CUR):
        got = inherited_theorem(BASE, src, short)
        if got != want:
            bad.append(f"inherited_theorem({short}) = {got}, expected {want}")

    expect("thm_unchanged", True)
    expect("inst_unchanged", True)            # the regression: a named instance is a source block too
    expect("prop_def", True)                  # a Prop-typed `def` is checked by seamcheck as well
    expect("thm_edited", False)               # the PR rewrote the proof: charged, as before
    expect("no_such_decl", False)
    # regression (port-slab-02-finalize-1): `\b` after a trailing `'` never matched, and a dotted
    # declaration name `theorem Sub.dotted` was not found by its short name -- both were charged.
    expect("primed'", True)
    expect("dotted", True)
    expect("pair", True)                      # `pair` must not be read off the block of `pair'`
    expect("pair'", False)                    # ... and `pair'` is the edited one
    if inherited_theorem(None, CUR, "thm_unchanged"):
        bad.append("a module absent from the merge base must never be treated as inherited")

    # whitespace-only reindentation is not a change of the declaration
    reflowed = CUR.replace("theorem thm_unchanged (n : Nat) : n = n := rfl",
                           "theorem thm_unchanged (n : Nat) :\n    n = n :=\n  rfl")
    expect("thm_unchanged", True, reflowed)

    if decl_block(BASE, "thm_unchanged") is None:
        bad.append("decl_block failed on a plain theorem")
    if decl_block(BASE, "inst_unchanged") is None:
        bad.append("decl_block failed on a named instance")

    if bad:
        print("FAIL:\n  " + "\n  ".join(bad))
        return 1
    print("OK: 13 inherited-declaration cases")
    return 0


if __name__ == "__main__":
    sys.exit(main())
