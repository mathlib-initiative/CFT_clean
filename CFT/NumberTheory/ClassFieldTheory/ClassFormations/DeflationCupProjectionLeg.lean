/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationCupProjectionNegOne

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationCupProjectionNegSucc


/-!
# Deflation–cup leg: assembly of the three `q ≤ 0` branches

blueprint.tex `eq:finrec-infl-cup` (A-side quotient deflation, general degree).

This module assembles the three already-proved branches of the deflation–cup leg
into the single uniform interface `deflCupAt_leg`, the `DeflCupAt`-shaped
compatibility identity at a generic bidegree `(p, q)` with `p ≥ 2`, `q ≤ 0` and
`p + q ≥ 2`.  The proof is the trivial dispatch glue named by parent
`class-formations-8-3-1-1-1-1-1-4-1-2-1-1-2-1-4-3-2-2`: a three-branch case split
on `q` sending

* `q = 0`   → `deflCupAt_base_gen`   (generic base slot, `p ≥ 2`);
* `q = -1`  → `deflCupAt_negOne`      (`p ≥ 3`);
* `q ≤ -2`  → `deflCupAt_negSucc`     (`q = Int.negSucc m`, `m ≥ 1`, `p ≥ m + 3`).

The uniform side-condition `p + q ≥ 2` reconciles the three branches' individual
degree bounds exactly: at `q = 0` it is `p ≥ 2`; at `q = -1` it is `p ≥ 3`; at
`q = Int.negSucc m` it is `p ≥ m + 3` (since `2 - Int.negSucc m = m + 3`).  Because
the three branch lemmas already carry all the mathematical content, this file only
exposes the uniform interface and reconciles the degree side-conditions — all of
which are proof-irrelevant in `DeflCupAt`.

With the leg available, the right-descent step `deflCupAt_step_right` (whose `sorry`
`-- proof: class-formations-8-3-1-1-1-1-1-4-1-2-1-1-2-1-4-3` used to sit in
`DeflationCupProjection.lean`) becomes trivial — its conclusion `DeflCupAt π hπ p
(q - 1)` is a direct instance of the leg (`q - 1 ≤ 0`, `p + (q - 1) ≥ 2`), so the
inductive hypothesis is not even needed — and the culminating theorem
`deflCupAt_all` follows.  Both are re-homed here (rather than in
`DeflationCupProjection.lean`) because the leg depends on the negative-degree
branch files, which import `DeflationCupProjection.lean`: proving the step there
would create an import cycle.
-/

@[expose] public section

open CategoryTheory MonoidalCategory groupCohomology
open TateCohomology ContinuousCohomology groupCohomology

namespace ClassFieldTheory

-- Route P (p15-finite-refactor-8-2): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- A named private local instance replaces port-source's file-level
-- `attribute [local instance] Fintype.ofFinite` (PORT_STANDARD rule 1).
noncomputable local instance instFintypeOfFiniteDCPLeg (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

universe u

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]
  [DecidableEq Γ'] [DecidableEq Γ]

omit [DecidableEq Γ'] [DecidableEq Γ] in
-- blueprint.tex eq:finrec-infl-cup — assembled deflation–cup leg at generic bidegree (p, q), q ≤ 0
/-- **Deflation–cup leg (assembled, generic `q ≤ 0`).**  The `DeflCupAt`-shaped
deflation–cup compatibility identity at every bidegree `(p, q)` with `p ≥ 2`,
`q ≤ 0` and `p + q ≥ 2`, uniformly over all `Γ`-modules `X Y Z` and pairings
`φ : X ⊗ Y ⟶ Z`.  Proved by a three-branch case split on `q` dispatching to the
already-proved branch lemmas: `q = 0 → deflCupAt_base_gen`,
`q = -1 → deflCupAt_negOne`, `q ≤ -2 → deflCupAt_negSucc` (writing
`q = Int.negSucc m`, `m ≥ 1`).  The uniform bound `p + q ≥ 2` specialises to each
branch's degree side-condition; `DeflCupAt` is proof-irrelevant in its three degree
hypotheses (`deflCupAt_congr_deg`), so the branch conclusions transport verbatim. -/
theorem deflCupAt_leg (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (p q : ℤ) (hp : 2 ≤ p) (hq : q ≤ 0) (hpq : 2 ≤ p + q) :
    DeflCupAt π hπ p q hp hq hpq := by
  rcases eq_or_lt_of_le hq with h0 | hneg
  · -- Branch `q = 0`: generic base slot.
    subst h0
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = p :=
      ⟨p.toNat, Int.toNat_of_nonneg (by omega)⟩
    exact deflCupAt_base_gen π hπ n (by exact_mod_cast hp)
  · -- `q < 0`: split into `q = -1` and `q ≤ -2`.
    rcases eq_or_lt_of_le (show q ≤ -1 by omega) with h1 | h2
    · -- Branch `q = -1`.
      subst h1
      exact deflCupAt_negOne π hπ p (by omega)
    · -- Branch `q ≤ -2`: write `q = Int.negSucc m`, `m ≥ 1`.
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = Int.negSucc m := by
        refine ⟨(-q - 1).toNat, ?_⟩
        have h : ((-q - 1).toNat : ℤ) = -q - 1 := Int.toNat_of_nonneg (by omega)
        rw [Int.negSucc_eq, h]; ring
      exact deflCupAt_negSucc π hπ m (by omega) p (by omega)

omit [DecidableEq Γ'] [DecidableEq Γ] in
-- blueprint.tex eq:finrec-infl-cup — second-slot (Y, deflation) dimension-shift descent step
/-- **Right descent step (`Y`-slot dimension shift `q → q - 1`).**  Given the
deflation–cup projection identity `DeflCupAt` at bidegree `(p, q)` with `p + q ≥ 3`
(so the target `p + (q - 1) ≥ 2` stays in range), deduce it at `(p, q - 1)`.  The
chosen route discharges every `q ≤ 0` bidegree directly via the assembled leg
`deflCupAt_leg`, so the target bidegree `(p, q - 1)` (with `q - 1 ≤ 0` and
`p + (q - 1) ≥ 2`) is an immediate instance — the inductive hypothesis `h` is
subsumed.  This discharges the `sorry -- proof:
class-formations-8-3-1-1-1-1-1-4-1-2-1-1-2-1-4-3` formerly in
`DeflationCupProjection.lean`. -/
theorem deflCupAt_step_right (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (p q : ℤ) (hp : 2 ≤ p) (hq : q ≤ 0) (hpq : 3 ≤ p + q)
    (h : DeflCupAt π hπ p q hp hq (by omega)) :
    DeflCupAt π hπ p (q - 1) hp (by omega) (by omega) := by
  -- `h` is subsumed (see above) but stays in the statement (binder names are statement text).
  have _ := h
  exact deflCupAt_leg π hπ p (q - 1) hp (by omega) (by omega)

omit [DecidableEq Γ'] [DecidableEq Γ] in
-- blueprint.tex eq:finrec-infl-cup — double induction: DeflCupAt at every bidegree (i, 2 - i)
/-- **General-bidegree deflation–cup identity.**  For every `i ≥ 2`, the
deflation–cup projection identity `DeflCupAt π hπ i (2 - i)` holds (uniformly over
all `Γ`-modules `X Y Z` and pairings `φ : X ⊗ Y ⟶ Z`).  Since the assembled leg
`deflCupAt_leg` proves `DeflCupAt` at every bidegree with second slot `≤ 0` and
`p + q ≥ 2`, and `(i, 2 - i)` satisfies `2 - i ≤ 0` (as `i ≥ 2`) and
`i + (2 - i) = 2 ≥ 2`, the identity is a direct instance.  Mirrors
`tateCup_cor_proj_all`. -/
theorem deflCupAt_all (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (i : ℤ) (hi : 2 ≤ i) :
    DeflCupAt π hπ i (2 - i) hi (by omega) (by omega) :=
  deflCupAt_leg π hπ i (2 - i) hi (by omega) (by omega)

end ClassFieldTheory
