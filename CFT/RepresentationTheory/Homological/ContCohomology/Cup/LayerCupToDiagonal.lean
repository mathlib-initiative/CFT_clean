/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Basic

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateCupGeneralRepr


/-!
# Finite-layer cups as `tateCupOfDiagonal D` (element-wise bridges)

This module provides the two **element-wise** identity bridges rewriting the
finite-layer profinite cups
(`ContinuousCohomology.profiniteLayerCupPos` and the Tate-first
`ContinuousCohomology.profiniteLayerCup`, `CFT/ProfiniteCup/Basic.lean`) into the
`groupCohomology.tateCupOfDiagonal D` shape (for an explicit diagonal approximation
`D : DiagonalApprox k (G ⧸ W)` on the finite layer `G ⧸ W`) used by the SES-free
class-level engine `groupCohomology.tateCupOfDiagonal_delta_both_heart_class`
(`CFT/Cup/TateConnectingCochain.lean`).

These are one of the three reusable prerequisites for discharging the sorry in
`CFT/ProfiniteCup/CompatLayerDeltaBothSeamPosCts.lean`
(`profiniteLayerCup_delta_both_seam_pos_cts`, task
`dual-5-3-1-1-6-1-1-2-3-2-route-1-1-1`).  The parent goal is stated with the
finite-layer profinite cups; the engine's conclusion is stated with
`tateCupOfDiagonal D`.  These bridges connect the two shapes so the parent can
`rw` them into the engine conclusion.

## What the bridges say

Fix `A B C : Rep k G`, `φ : A ⊗ B ⟶ C`, an open normal `W`, and a chosen
`D : DiagonalApprox k (G ⧸ (W : Subgroup G))` on the finite layer.  Writing the
layer pairing `φ' := tensorCoeff A B W ≫ fixedRepMap (A ⊗ B) C φ W`:

* `profiniteLayerCupPos_tmul_eq_tateCupOfDiagonal` (`p, q ≥ 1`): rewrites the
  both-positive finite-layer cup on `x ⊗ₜ y` (both factors ordinary cohomology)
  into `tateCupOfDiagonal D … φ' p q` applied to the Tate images
  `(Ĥ ≅ H).inv` of `x`, `y`, followed by the comparison iso `(Ĥ ≅ H).hom` and
  degree cast reconciling `tateCohomology`/`groupCohomology` degrees.
* `profiniteLayerCup_tmul_eq_tateCupOfDiagonal` (`i` arbitrary, `m ≥ 1`,
  `i + m ≥ 1`): the analogous bridge for the Tate-first finite-layer cup on
  `x̂ ⊗ₜ y` with `x̂` already a Tate class at degree `i`.

Both are proved at the morphism level first: unfolding
`profiniteLayerCupPos`/`profiniteLayerCup` (`CFT/ProfiniteCup/Basic.lean`) by their
equation lemmas and applying the uniqueness identity `tateCup_eq_tateCupOfDiagonal D`
(`CFT/Cup/TateCupGeneralRepr.lean`) closes a morphism identity by `rw` alone; the
element-wise form then follows by distributing `.hom` over the composite and the
`tensorHom` legs on `x ⊗ₜ y`.  Purely an identity
bridge (no δ-Leibniz content), so no strengthened hypotheses.

## Reuse

`blueprint.tex cup:tate` (uniqueness) / `prop:profinite-cup-pairing`.  Consumes
`groupCohomology.tateCup_eq_tateCupOfDiagonal`, `ContinuousCohomology.profiniteLayerCupPos`,
`ContinuousCohomology.profiniteLayerCup`; nothing is redefined.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TateCohomology groupCohomology ContinuousCohomology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A B : Rep k G)

omit [TotallyDisconnectedSpace G]

/-- **Both-positive finite-layer cup as `tateCupOfDiagonal D`** (element-wise).
For `p, q ≥ 1`, an open normal `W`, and a chosen diagonal approximation `D` on
the finite layer `G ⧸ W`, the both-positive finite-layer cup
`profiniteLayerCupPos A B C φ p q` on `x ⊗ₜ y` equals the engine cup
`tateCupOfDiagonal D` applied to the Tate images `(Ĥ ≅ H).inv` of `x`, `y`,
postcomposed with the comparison iso `(Ĥ ≅ H).hom` and the degree-cast `eqToHom`
reconciling `tateCohomology C (p + q)` with `groupCohomology C (p + q).toNat`. -/
-- blueprint.tex cup:tate (Prop. 2.13, uniqueness) / profinite-cup:pairing
theorem profiniteLayerCupPos_tmul_eq_tateCupOfDiagonal (C : Rep k G) (φ : A ⊗ B ⟶ C)
    (p q : ℤ) (hp : 1 ≤ p) (hq : 1 ≤ q) (W : OpenNormalSubgroup G)
    [NeZero p.toNat] [NeZero q.toNat] [NeZero (p + q).toNat]
    (D : DiagonalApprox k (G ⧸ (W : Subgroup G)))
    (x : groupCohomology (Rep.quotientToInvariants A (W : Subgroup G)) p.toNat)
    (y : groupCohomology (Rep.quotientToInvariants B (W : Subgroup G)) q.toNat) :
    (profiniteLayerCupPos A B C φ p q hp hq W).hom (x ⊗ₜ[k] y) =
      (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (W : Subgroup G))
          (p + q).toNat).hom.hom
        ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
              (Int.toNat_of_nonneg (show (0 : ℤ) ≤ p + q by omega)).symm)).hom
          ((tateCupOfDiagonal D (Rep.quotientToInvariants A (W : Subgroup G))
                (Rep.quotientToInvariants B (W : Subgroup G))
                (Rep.quotientToInvariants C (W : Subgroup G))
                (tensorCoeff A B (W : Subgroup G) ≫ fixedRepMap (A ⊗ B) C φ (W : Subgroup G))
                p q).hom
            (((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants A (W : Subgroup G)))
                    (Int.toNat_of_nonneg (show (0 : ℤ) ≤ p by omega)))).hom
                ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A (W : Subgroup G))
                    p.toNat).inv.hom x))
              ⊗ₜ[k]
              ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants B (W : Subgroup G)))
                    (Int.toNat_of_nonneg (show (0 : ℤ) ≤ q by omega)))).hom
                ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants B (W : Subgroup G))
                    q.toNat).inv.hom
                  y))))) := by
  have : (W : Subgroup G).Normal := W.isNormal'
  have : NeZero p.toNat := ⟨by omega⟩
  have : NeZero q.toNat := ⟨by omega⟩
  have : NeZero (p + q).toNat := ⟨by omega⟩
  -- Morphism-level bridge first (TechDebt §8: rewrite against a spelling we control),
  -- then distribute `.hom` on `x ⊗ₜ y`.
  have hmor : profiniteLayerCupPos A B C φ p q hp hq W =
      tensorHom
          ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A (W : Subgroup G))
              p.toNat).inv ≫
            eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants A (W : Subgroup G)))
              (Int.toNat_of_nonneg (show (0 : ℤ) ≤ p by omega))))
          (𝟙 (groupCohomology (Rep.quotientToInvariants B (W : Subgroup G)) q.toNat)) ≫
        tensorHom (𝟙 (tateCohomology (Rep.quotientToInvariants A (W : Subgroup G)) p))
          ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants B (W : Subgroup G))
              q.toNat).inv ≫
            eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants B (W : Subgroup G)))
              (Int.toNat_of_nonneg (show (0 : ℤ) ≤ q by omega)))) ≫
          tateCupOfDiagonal D (Rep.quotientToInvariants A (W : Subgroup G))
              (Rep.quotientToInvariants B (W : Subgroup G))
              (Rep.quotientToInvariants C (W : Subgroup G))
              (tensorCoeff A B (W : Subgroup G) ≫ fixedRepMap (A ⊗ B) C φ (W : Subgroup G))
              p q ≫
            eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
                (Int.toNat_of_nonneg (show (0 : ℤ) ≤ p + q by omega)).symm) ≫
              (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                  (p + q).toNat).hom := by
    rw [profiniteLayerCupPos, profiniteLayerCup, tateCup_eq_tateCupOfDiagonal D]
  rw [hmor]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.tensorHom_tmul]
  rfl

/-- **Tate-first finite-layer cup as `tateCupOfDiagonal D`** (element-wise).
For `i` arbitrary, `m ≥ 1`, `i + m ≥ 1`, an open normal `W`, and a chosen diagonal
approximation `D` on the finite layer `G ⧸ W`, the Tate-first finite-layer cup
`profiniteLayerCup A B C φ i m` on `x̂ ⊗ₜ y` (with `x̂` already a Tate class at
degree `i`) equals the engine cup `tateCupOfDiagonal D` applied to `x̂` and the
Tate image `(Ĥ ≅ H).inv` of `y`, postcomposed with the comparison iso
`(Ĥ ≅ H).hom` and the degree-cast `eqToHom`. -/
-- blueprint.tex cup:tate (Prop. 2.13, uniqueness) / profinite-cup:pairing
theorem profiniteLayerCup_tmul_eq_tateCupOfDiagonal (C : Rep k G) (φ : A ⊗ B ⟶ C)
    (i m : ℤ) (hm : 1 ≤ m) (hq : 1 ≤ i + m) (W : OpenNormalSubgroup G)
    [NeZero m.toNat] [NeZero (i + m).toNat]
    (D : DiagonalApprox k (G ⧸ (W : Subgroup G)))
    (x : tateCohomology (Rep.quotientToInvariants A (W : Subgroup G)) i)
    (y : groupCohomology (Rep.quotientToInvariants B (W : Subgroup G)) m.toNat) :
    (profiniteLayerCup A B C φ i m hm hq W).hom (x ⊗ₜ[k] y) =
      (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (W : Subgroup G))
          (i + m).toNat).hom.hom
        ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
              (Int.toNat_of_nonneg (show (0 : ℤ) ≤ i + m by omega)).symm)).hom
          ((tateCupOfDiagonal D (Rep.quotientToInvariants A (W : Subgroup G))
                (Rep.quotientToInvariants B (W : Subgroup G))
                (Rep.quotientToInvariants C (W : Subgroup G))
                (tensorCoeff A B (W : Subgroup G) ≫ fixedRepMap (A ⊗ B) C φ (W : Subgroup G))
                i m).hom
            (x ⊗ₜ[k]
              ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants B (W : Subgroup G)))
                    (Int.toNat_of_nonneg (show (0 : ℤ) ≤ m by omega)))).hom
                ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants B (W : Subgroup G))
                    m.toNat).inv.hom
                  y))))) := by
  have : (W : Subgroup G).Normal := W.isNormal'
  have : NeZero m.toNat := ⟨by omega⟩
  have : NeZero (i + m).toNat := ⟨by omega⟩
  -- Morphism-level bridge first (TechDebt §8: rewrite against a spelling we control),
  -- then distribute `.hom` on `x ⊗ₜ y`.
  have hmor : profiniteLayerCup A B C φ i m hm hq W =
      tensorHom (𝟙 (tateCohomology (Rep.quotientToInvariants A (W : Subgroup G)) i))
          ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants B (W : Subgroup G))
              m.toNat).inv ≫
            eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants B (W : Subgroup G)))
              (Int.toNat_of_nonneg (show (0 : ℤ) ≤ m by omega)))) ≫
        tateCupOfDiagonal D (Rep.quotientToInvariants A (W : Subgroup G))
            (Rep.quotientToInvariants B (W : Subgroup G))
            (Rep.quotientToInvariants C (W : Subgroup G))
            (tensorCoeff A B (W : Subgroup G) ≫ fixedRepMap (A ⊗ B) C φ (W : Subgroup G)) i m ≫
          eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
              (Int.toNat_of_nonneg (show (0 : ℤ) ≤ i + m by omega)).symm) ≫
            (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                (i + m).toNat).hom := by
    rw [profiniteLayerCup, tateCup_eq_tateCupOfDiagonal D]
  rw [hmor]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul]
  rfl

end ContinuousCohomology
