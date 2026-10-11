/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual: see gate p15-finite-refactor-1-2-gate (2026-07-25).
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionSeam


/-!
# Foundations: the two-sided complete standard resolution object

blueprint.tex `foundations:tate-def` (Def. 1.11) and `foundations:restr-complete`
(Lemma 1.19).

This module performs the final assembly step of the complete standard resolution
`X_•(H)`: it glues the positive (chain) half `Rep.standardComplex k H` to the
negative (dual cochain) half `TateCohomology.dualStandardComplex k H` across the
norm seam `∂₀ = ε ≫ μ` packaged as `completeStandardComplexConnectData k H`
(built in `CFT/Foundations/CompleteResolutionSeam.lean`), producing the
two-sided `ℤ`-indexed complex

  `... ⟶ X₁ ⟶ X₀ ─∂₀→ X₋₁ ⟶ X₋₂ ⟶ ...`

via the `ChainComplex.ConnectData.chainComplex` construction of
`CFT/Foundations/ChainComplexConnect.lean`.

## Main definitions

* `TateCohomology.completeStandardComplex k H : ChainComplex (Rep k H) ℤ` — the
  glued complete standard resolution object.
* `TateCohomology.completeStandardComplex.augmentation` — the augmentation
  `ε : X₀ ⟶ k`.
* `TateCohomology.completeStandardComplex.coaugmentation` — the coaugmentation
  `μ : k ⟶ X₋₁`.
* `TateCohomology.completeStandardComplex.isoPos` /`isoNeg` — the degreewise
  identifications of the glued complex with the positive resp. negative half.

The structural rewrite lemmas exposed here (`X`, `d`, and the seam identity
`d 0 (-1) = ε ≫ μ`) are consumed by the sibling completeness-proof tasks
`foundations-10-1-3-1-1-1-1-1-1-2`, `-3`, `-4`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace TateCohomology

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [Fintype H]

/-- The **complete standard resolution** `X_•(H)` as a two-sided `ℤ`-indexed
chain complex of representations, obtained by gluing the positive half
`Rep.standardComplex k H` and the negative (dual) half `dualStandardComplex k H`
at the norm seam `∂₀ = ε ≫ μ`.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]` — this is a transparent wrapper
-- (`ChainComplex.ConnectData.chainComplex` of the known `completeStandardComplexConnectData k H`,
-- itself already `@[implicit_reducible]` in `ChainComplexConnect.lean`), and the tag is what turns
-- the `ours` seams on it (32 theorems in `CFT_clean`, plus `groupCohomology.DiagonalBasis`) into
-- Mathlib-grade ones. Verdict: dashboard/definitions/TateCohomology.completeStandardComplex.json.
@[implicit_reducible]
noncomputable def completeStandardComplex : ChainComplex (Rep k H) ℤ :=
  (completeStandardComplexConnectData k H).chainComplex

namespace completeStandardComplex

omit [Fintype H] in
/-- In non-negative degrees the glued complex is the positive half. -/
@[simp] lemma X_ofNat (n : ℕ) :
    (completeStandardComplex k H).X (n : ℤ) = (Rep.standardComplex k H).X n := rfl

omit [Fintype H] in
/-- In strictly-negative degrees `-1-n` the glued complex is the negative half. -/
@[simp] lemma X_negSucc (n : ℕ) :
    (completeStandardComplex k H).X (Int.negSucc n) = (dualStandardComplex k H).X n := rfl

omit [Fintype H] in
@[simp] lemma X_zero :
    (completeStandardComplex k H).X 0 = (Rep.standardComplex k H).X 0 := rfl

omit [Fintype H] in
@[simp] lemma X_negOne :
    (completeStandardComplex k H).X (-1) = (dualStandardComplex k H).X 0 := rfl

-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]` — transparent wrapper, the
-- augmentation is literally `completeAugmentation k H` retyped at
-- `(completeStandardComplex k H).X 0` (sibling of `coaugmentation` below).  Tagged by task
-- port-cup-l06-1 (verdict:
-- dashboard/definitions/TateCohomology.completeStandardComplex.augmentation.json).
/-- The **augmentation** `ε : X₀ ⟶ k` of the complete standard resolution,
transported through `X_zero`. -/
@[implicit_reducible]
noncomputable def augmentation :
    (completeStandardComplex k H).X 0 ⟶ Rep.trivial k H k :=
  completeAugmentation k H

-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]` — transparent wrapper, the
-- coaugmentation is literally `completeCoseam k H` retyped at
-- `(completeStandardComplex k H).X (-1)`.  Tagged by task port-foundations-l04-1 (verdict:
-- dashboard/definitions/TateCohomology.completeStandardComplex.coaugmentation.json).
/-- The **coaugmentation** `μ : k ⟶ X₋₁` (the `H`-norm) of the complete standard
resolution, transported through `X_negOne`. -/
@[implicit_reducible]
noncomputable def coaugmentation :
    Rep.trivial k H k ⟶ (completeStandardComplex k H).X (-1) :=
  completeCoseam k H

omit [Fintype H] in
/-- The **norm seam** differential `∂₀ = ε ≫ μ : X₀ ⟶ X₋₁`. -/
@[simp] lemma d_zero_negOne :
    (completeStandardComplex k H).d 0 (-1) = completeSeam k H := rfl

omit [Fintype H] in
/-- The seam identity `∂₀ = ε ≫ μ` at the level of the assembled complex. -/
lemma d_zero_negOne_eq :
    (completeStandardComplex k H).d 0 (-1) = augmentation k H ≫ coaugmentation k H := rfl

omit [Fintype H] in
/-- The differentials in the positive half agree with `Rep.standardComplex`. -/
@[simp] lemma d_ofNat (n m : ℕ) :
    (completeStandardComplex k H).d (n : ℤ) (m : ℤ) = (Rep.standardComplex k H).d n m := rfl

omit [Fintype H] in
/-- The differentials in the negative half agree with `dualStandardComplex`. -/
@[simp] lemma d_negSucc (n m : ℕ) :
    (completeStandardComplex k H).d (Int.negSucc n) (Int.negSucc m)
      = (dualStandardComplex k H).d n m := rfl

/-- Degreewise identification of the positive part: `X (n : ℕ) ≅ X_n`. -/
noncomputable def isoPos (n : ℕ) :
    (completeStandardComplex k H).X (n : ℤ) ≅ (Rep.standardComplex k H).X n :=
  eqToIso (X_ofNat k H n)

/-- Degreewise identification of the negative part: `X (-1-n) ≅ X_n^*`, the
`k[H]`-dual of `X_n`. -/
noncomputable def isoNeg (n : ℕ) :
    (completeStandardComplex k H).X (-1 - (n : ℤ)) ≅ (dualStandardComplex k H).X n :=
  eqToIso (by
    have : (-1 - (n : ℤ)) = Int.negSucc n := by
      rw [Int.negSucc_eq]; ring
    rw [this]; exact X_negSucc k H n)

end completeStandardComplex

end TateCohomology
