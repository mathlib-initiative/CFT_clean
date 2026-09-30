#!/usr/bin/env python3
"""Self-test for seamcheck's `internalName` filter (which constants the driver SKIPS as compiler-generated).

Run:  python3 dashboard/tools/test_seamcheck_names.py      (the port gate runs it)

Needs Lean but no build: the script imports only `Lean` and elaborates the filter exactly as
`seamcheck.INTERNAL_NAME_LEAN` spells it, next to a few real declarations, so a change to the filter
is tested against the names Lean actually generates (a few seconds).

Regression (task port-slab-02-finalize-1): the old filter matched SUBSTRINGS of the full name, so
user theorems such as `primaryComponent_eq_bot_of_killedBy` (contains `_eq_`) and every
`private theorem` (compiled as `_private.<Module>.0.<decl>`) were never checked -- 75 of 557
theorems of slab 2.  Expected:
  checked: `foo_eq_bar`, `x.eq_iff`, `match_up`, `proof_of_x`, `S.inj` (S a structure, not a
           constructor), `f.induct_lemma`, a `private theorem`, a private `_eq_` theorem;
  skipped: `f.eq_1`, `f.eq_def`, `f.match_1`, `foo._proof_1`, `foo.proof_1`, `f._sunfold`,
           `S.mk.inj`, `S.mk.injEq`, `S.mk.sizeOf_spec`, `S.noConfusion`, `_auxLemma.3`, and the
           private versions of equation / auxiliary-proof names.
"""
from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from seamcheck import INTERNAL_NAME_LEAN  # noqa: E402

REPO = Path(__file__).resolve().parent.parent.parent

# (name expression, expected `internalName` value).  `priv x` = the private name of `x` in this file.
CASES = [
    ("`T.foo_eq_bar", False),
    ("`T.x.eq_iff", False),
    ("`T.match_up", False),
    ("`T.proof_of_x", False),
    ("`T.S.inj", False),
    ("`T.f.induct_lemma", False),
    ("priv `T.privThm", False),
    ("priv `T.priv_eq_thm", False),
    ("`T.f.eq_1", True),
    ("`T.f.eq_def", True),
    ("`T.f.match_1", True),
    ("`T.foo_eq_bar._proof_1", True),
    ("`T.foo_eq_bar.proof_1", True),
    ("`T.f._sunfold", True),
    ("`T.S.mk.inj", True),
    ("`T.S.mk.injEq", True),
    ("`T.S.mk.sizeOf_spec", True),
    ("`T.S.noConfusion", True),
    ("Name.mkNum `T._auxLemma 3", True),
    ("priv `T.privThm._proof_1", True),
    ("priv `T.privDef.eq_1", True),
    ("priv `T.privDef.eq_def", True),
]

# Declarations the cases refer to: each must EXIST where the case is a real constant, so that the
# test sees what Lean generates (a name that silently changes shape would make a case vacuous).
EXIST = ["`T.foo_eq_bar", "`T.x.eq_iff", "`T.match_up", "`T.proof_of_x", "`T.S.inj", "`T.f.induct_lemma",
         "priv `T.privThm", "priv `T.priv_eq_thm", "`T.f.eq_1", "`T.f.eq_def", "`T.S.mk.inj", "`T.S.mk.injEq",
         "`T.S.mk.sizeOf_spec", "`T.S.noConfusion", "priv `T.privDef.eq_1"]

SRC = f"""import Lean
open Lean Meta Elab Command

namespace SeamCheck
{INTERNAL_NAME_LEAN}
end SeamCheck

namespace T
def x : Nat := 0
theorem foo_eq_bar : x = 0 := rfl
theorem x.eq_iff : x = 0 ↔ x = 0 := Iff.rfl
theorem match_up : True := trivial
theorem proof_of_x : x = x := rfl
structure S where
  a : Nat
theorem S.inj (s t : S) (h : s.a = t.a) : s = t := by cases s; cases t; simp_all
def f : Nat → Nat
  | 0 => 0
  | n + 1 => f n
theorem f.induct_lemma : f 0 = 0 := rfl
private theorem privThm : x = 0 := rfl
private theorem priv_eq_thm : x = 0 := rfl
private def privDef : Nat → Nat
  | 0 => 1
  | n + 1 => privDef n
end T

-- realize the reserved equation lemmas so that they exist as constants
theorem T.useEqns : True := let _h1 := @T.f.eq_1; let _h2 := @T.f.eq_def; let _h3 := @T.privDef.eq_1; trivial

run_cmd liftTermElabM do
  let env ← getEnv
  let priv (n : Name) : Name := mkPrivateName env n
  let _ := priv
  let exist : List Name := [{", ".join(EXIST)}]
  for n in exist do
    unless (env.find? n).isSome do throwError "MISSING {{n}}: Lean no longer generates this name; update the test"
  let cases : List (Name × Bool) := [{", ".join(f"({e}, {'true' if v else 'false'})" for e, v in CASES)}]
  let mut bad : Array String := #[]
  for (n, want) in cases do
    let got := SeamCheck.internalName env n
    if got != want then bad := bad.push s!"{{n}}: internalName = {{got}}, expected {{want}}"
  if bad.isEmpty then IO.println s!"NAMES-OK {{cases.length}}"
  else throwError ("\\n".intercalate bad.toList)
"""


def main() -> int:
    tmp = REPO / ".lake" / "seamcheck-names-test.lean"
    tmp.parent.mkdir(parents=True, exist_ok=True)
    tmp.write_text(SRC, encoding="utf-8")
    env = dict(os.environ)
    env["PATH"] = f"{Path.home()}/.elan/bin:" + env.get("PATH", "")
    r = subprocess.run(["lake", "env", "lean", str(tmp)], cwd=REPO, capture_output=True, text=True, env=env, timeout=600)
    out = r.stdout + r.stderr
    if r.returncode != 0 or "NAMES-OK" not in out:
        print("seamcheck internalName self-test FAILED:\n" + out.strip()[:3000])
        return 1
    print(f"seamcheck internalName self-test: OK ({len(CASES)} cases)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
