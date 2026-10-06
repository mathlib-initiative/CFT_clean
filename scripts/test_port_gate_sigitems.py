#!/usr/bin/env python3
"""Self-test for `port_gate_check.sig_items` / `declares` (rule 5; no Lean, no build).

Run:  python3 scripts/test_port_gate_sigitems.py

Rule 5 compares the declaration signatures of a module against its specification (`port-source`
or the merge base), so whatever `sig_items` mistakes for a declaration becomes a "statement".
Regression case (task port-gate-sigitems-docstring, 2026-10-01): the declaration regex was anchored
at line start on the raw text, so a wrapped module-docstring line beginning `lemma. -/` (or any
comment line beginning with a keyword) was harvested as a signature, and rewording the prose
failed the gate with a phantom "signature removed" (sorry-compact-bounded-exponent,
sorry-profinite-surjection-section).  `sig_items` now reads comment-stripped text
(`sorry_check.strip_comments`): comments never yield a declaration, and comment text inside a
real statement is not part of it -- but string and char literals inside a statement still are.
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from port_gate_check import declares, declares_public, sig_items  # noqa: E402

SRC = '''\
import Mathlib

/-!
# A module docstring

The main result is the first-isomorphism
theorem foo for the surjection; it rests on one
lemma. -/

/-- A docstring whose wrapped line starts with a keyword: the proof is the
lemma. -/
-- def commented_out : Nat := 1
/- nested /- block -/
theorem nested_prose : True := trivial -/
theorem real (n : Nat) /- an inline remark -/ :
    n = n := rfl  -- trailing remark

def strLit : String := "/- not a comment opener"

theorem strStmt : strLit = "/- not a comment opener" ∧ 'a' = 'a' := ⟨rfl, rfl⟩

@[simp] private lemma attributed (n : Nat) : n + 0 = n := rfl
'''


def main() -> int:
    bad = []
    items = sig_items(SRC)
    names = [n for n, _ in items]
    sigs = dict(items)

    for prose in ("foo", "lemma.", "commented_out", "nested_prose"):
        if any(n == prose or n.startswith(prose) for n in names):
            bad.append(f"comment prose `{prose}` read as a declaration: {items}")
    if any(s.startswith(("lemma.", "theorem foo", "def commented_out")) for _, s in items):
        bad.append(f"a comment line yielded a signature: {items}")
    if names != ["real", "strLit", "strStmt", "attributed"]:
        bad.append(f"declarations found: {names}, expected [real, strLit, strStmt, attributed]")
    if sigs.get("real") != "theorem real (n : Nat) : n = n":
        bad.append(f"signature of `real` (inline comment must not count): {sigs.get('real')!r}")
    # a literal inside a statement is part of it, and its `/-` does not hide the rest of the file
    if sigs.get("strStmt") != "theorem strStmt : strLit = \"/- not a comment opener\" ∧ 'a' = 'a'":
        bad.append(f"signature of `strStmt` (literals must be kept): {sigs.get('strStmt')!r}")
    if sigs.get("attributed") != "private lemma attributed (n : Nat) : n + 0 = n":
        bad.append(f"signature of `attributed` (attributes normalised away): {sigs.get('attributed')!r}")

    # rewording the prose must not move the signature set (the phantom "signature removed")
    reworded = SRC.replace("theorem foo for the surjection; it rests on one\nlemma. -/",
                           "theorem for the surjection. -/")
    if sig_items(reworded) != items:
        bad.append("rewording a docstring changed the signatures")

    # `declares` decides the retired-name / reshaped-drop exemptions: prose is not a declaration
    if declares(SRC, "foo") or declares(SRC, "commented_out") or declares(SRC, "nested_prose"):
        bad.append("`declares` accepted a comment line as a declaration")
    if not (declares(SRC, "real") and declares(SRC, "X.attributed") and declares_public(SRC, "strStmt")):
        bad.append("`declares`/`declares_public` missed a real declaration")
    if declares_public(SRC, "attributed"):
        bad.append("`declares_public` accepted a private declaration")

    # a declaration with an explicit namespace prefix is a public declaration of its last component
    # (needed by the verbatim-move exemption: the dotted token is part of the moved signature)
    rooted = "namespace CFT.X\n\ntheorem _root_.CFT.X.rooted (n : Nat) : n = n := rfl\n"
    if not declares_public(rooted, "_root_.CFT.X.rooted") or declares_public(rooted, "ooted"):
        bad.append("`declares_public` mishandled a `_root_.`-prefixed declaration")

    if bad:
        print("FAIL:\n  " + "\n  ".join(bad))
        return 1
    print("OK: sig_items/declares ignore comment prose (docstring, `/-! -/`, nested `/- -/`, `--`)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
