/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual: see gate p15-finite-refactor-1-2-gate (2026-07-25).
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupCohomologyDelta


/-!
# Representative interface for the Tate connecting map `TateCohomology.δ` at the seam (deg 0)

This module records the *representative-level* interface for the Tate connecting
homomorphism `TateCohomology.δ` needed to compute the explicit cochain
formulas of `\label{thm:finrec-explicit}` (blueprint.tex §sec:finrec) for the
connecting map `δ₄ : Ĥ⁰ → Ĥ¹` (Tate degree `0 → 1`).

The positive range (`Ĥⁿ → Ĥⁿ⁺¹`, `n ≥ 1`, covering `δ₅`) is handled by
`TateCohomology.tateδ_comp_isoGroupCohomology`
(`CFT/Foundations/TateGroupCohomologyDelta.lean`); the degree-`0` seam is handled
here, packaging the already-established seam-compatibility lemma
`TateCohomology.tateH0ToTateZero_comp_tateδ` (`CFT/Foundations/Tate.lean`) as a
statement *through the representative isomorphism*
`TateCohomology.tateCohomologyIsoNormQuotient` (`Ĥ⁰(A) ≅ Aᴳ/N_G A`) on the
source and the positive-degree comparison
`TateCohomology.tateCohomologyIsoGroupCohomology (S.X₁) 1` (`Ĥ¹ ≅ H¹`) landing in
`groupCohomology (S.X₁) 1` on the target.

The negative seam (Tate degree `-1 → 0`, covering `δ₃ : Ĥ⁻¹ → Ĥ⁰`) requires a
separate connecting-map-on-representatives construction crossing homology and
cohomology; that is filed as `finrec-3-2-1-3-1-1` and is *not* provided here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits groupCohomology

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

attribute [local instance] Fintype.ofFinite in
/-- **Representative interface for `TateCohomology.δ` at the degree-`0` seam** (`Ĥ⁰ → Ĥ¹`).

The Tate connecting map `TateCohomology.δ hS 0 : Ĥ⁰(S.X₃) → Ĥ¹(S.X₁)`, read through the
degree-`0` representative isomorphism `tateCohomologyIsoNormQuotient`
(`Ĥ⁰ ≅ Aᴳ/N_G A`) on the source — presented as the cokernel projection
`cokernel.π (tateH0Norm S.X₃)` — and transported to ordinary group cohomology on
the target by the positive-degree comparison
`tateCohomologyIsoGroupCohomology (S.X₁) 1`, is Mathlib's ordinary degree-`0`
connecting homomorphism `groupCohomology.δ hS 0 1 rfl : H⁰(S.X₃) → H¹(S.X₁)`.

Concretely: for a class `[b] ∈ (S.X₃)ᴳ/N_G(S.X₃)`, lifting `b` along a
set-theoretic section of `S.g` and applying the coboundary `∂¹`
(`\label{foundations:cochain-complex}`) gives a `1`-cocycle representing
`TateCohomology.δ hS 0 [b]`; the cochain formula is then supplied by
`groupCohomology.δ_apply_one`.

This is the degree-`0` companion of the positive-range interface
`tateδ_comp_isoGroupCohomology`; it is obtained by repackaging the seam lemma
`tateH0ToTateZero_comp_tateδ` (whose factor
`tateH0ToTateZero = cokernel.π ≫ (tateCohomologyIsoNormQuotient).inv`). -/
-- blueprint.tex foundations:tate-les (Thm. 1.12); thm:finrec-explicit (δ₄, deg 0→1)
theorem cokernelπ_comp_tateδ_zero {S : ShortComplex (Rep k G)} (hS : S.ShortExact) :
    cokernel.π (tateH0Norm S.X₃) ≫ (tateCohomologyIsoNormQuotient S.X₃).inv ≫
        TateCohomology.δ hS 0 ≫ (tateCohomologyIsoGroupCohomology S.X₁ 1).hom
      = groupCohomology.δ hS 0 1 rfl := by
  have h := tateH0ToTateZero_comp_tateδ hS
  unfold tateH0ToTateZero at h
  -- `h : cokernel.π ≫ NormQuotient.inv ≫ TateCohomology.δ = δ ≫ iso.inv`.
  -- Compose on the right with `iso.hom` and cancel `iso.inv ≫ iso.hom = 𝟙`.
  simp only [← Category.assoc] at h ⊢
  rw [h]
  simp

end TateCohomology
