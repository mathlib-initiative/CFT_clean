/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroIndIsoBarPresentationDegOne

public import CFT.RepresentationTheory.Homological.ContCohomology.TateShapiroCompleteStandardPresentationDegOne


/-!
# Degree-1 restricted-resolution comparison: restricted bar vs restricted complete-standard

This module is sub-piece **(a)** of the degree-`1` chain-level Shapiro/duality
coefficient alignment (kernel-assembly child
`profinite-cohom-18-2-4-1-1-1-3-1-2-1-3-1-1-4-1`, task
`profinite-cohom-18-2-4-1-1-1-3-1-2-1-3-1-1-4-1-1`).

The two Shapiro routes present the same `H₁(K, Res A)` class
(`Res A := Rep.res K.subtype A`, for a finite group `G` and a finite subgroup
`K ≤ G`) over two **different** projective resolutions of the trivial
`↥K`-representation `k`:

* the **bar route** consumes `restrictedBarResolution K =
  (Rep.resFunctor K.subtype).mapProjectiveResolution (Rep.barResolution k G)`
  (i.e. `Rep.barResolution k G` restricted to `K`);
* the **Tate route** consumes the positive-part restricted complete standard
  resolution `completeStandardRestrictedPosResolution K`
  (`HomologyRestrictionShapiroStandardResolution.lean`), the chain half of
  `completeStandardResolutionRestricted K`
  (`CFT/Foundations/CompleteResolutionInstancesRestricted.lean`).

Both are honest `ProjectiveResolution (Rep.trivial k ↥K k)`, so they resolve the
SAME `groupHomology (Res A) 1`.  This file exposes the **direct degree-1
chain-level comparison map** between them — the `coinvariantsTensor`-image at
degree `1` of the identity-covering comparison chain map
`restrictedBarResolution K ⟶ completeStandardRestrictedPosResolution K` — and the
class-level "same class" transport it induces, in exactly the presentation the
assembly child `-4-1-3` consumes (transport a class from the restricted-bar
`groupHomologyIso` presentation to the `completeStandardRestrictedPosResolution`
`groupHomologyIso` presentation).

This reuses the general resolution-comparison handle
`TateCohomology.groupHomologyIso_comparison_eq_homologyMap`
(`CFT/Foundations/GroupHomologyIsoComparison.lean`) directly on the two restricted
resolutions, rather than routing through the intrinsic `Rep.barResolution k ↥K` /
`Rep.standardResolution k ↥K` presentations as the landed sibling `-1`
(`restrictedBar_completeStandard_sameClass_deg_one`) does.  The two agree by
resolution-comparison uniqueness; this direct form is what `-4-1-3` needs.

No Tate/Shapiro transport (`tateSh`, `tateNegIsoHomology`,
`tateCohomologyIsoGroupHomology`, `Ĥ⁻²≅H₁`) appears here; only the two restricted
resolutions and their `coinvariantsTensor` homology at degree `1`.

-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:restr-complete (Lemma 1.19)
-/

@[expose] public section

open CategoryTheory

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
    (A : Rep.{u} k G) (K : Subgroup G) [Finite ↥K] [DecidableEq ↥K]

/-- The identity-covering comparison chain map from the restricted bar resolution
`restrictedBarResolution K` to the positive-part restricted complete standard
resolution `completeStandardRestrictedPosResolution K`.

Both are projective resolutions of `Rep.trivial k ↥K k`, so
`ProjectiveResolution.lift` of the identity augmentation gives an identity-covering
chain map between their complexes. -/
noncomputable abbrev restrictedBarCompleteStandardComparison :
    (restrictedBarResolution K (k := k) (G := G)).complex ⟶
      (completeStandardRestrictedPosResolution (k := k) (G := G) K).complex :=
  ProjectiveResolution.lift (𝟙 _) (restrictedBarResolution K (k := k) (G := G))
    (completeStandardRestrictedPosResolution (k := k) (G := G) K)

/-- The degree-`1` `coinvariantsTensor`-image of the comparison chain map
`restrictedBarCompleteStandardComparison`, with coefficient `C := Rep.res K.subtype A`.

This is the direct degree-`1` homology comparison map identifying the
restricted-bar-route and restricted-complete-standard-route homology terms. -/
noncomputable abbrev restrictedBarCompleteStandardComparisonMapDegOne :
    ((restrictedBarResolution K (k := k) (G := G)).complex.coinvariantsTensorObj
        (Rep.res K.subtype A)).homology 1 ⟶
      ((completeStandardRestrictedPosResolution (k := k) (G := G) K).complex.coinvariantsTensorObj
        (Rep.res K.subtype A)).homology 1 :=
  HomologicalComplex.homologyMap
    ((((Rep.coinvariantsTensor k ↥K).obj (Rep.res K.subtype A)).mapHomologicalComplex
        (ComplexShape.down ℕ)).map
      (restrictedBarCompleteStandardComparison K (k := k) (G := G))) 1

omit [DecidableEq ↥K] in
open scoped Classical in
omit [Finite G] [DecidableEq G] [Finite ↥K] in
/-- **Degree-1 restricted-bar vs restricted-complete-standard agreement on
`H₁(K, C)` (categorical form).**

The resolution-independence isomorphism `groupHomologyIso C 1` built on the
restricted bar resolution `restrictedBarResolution K`, inverted, followed by the
one built on the positive-part restricted complete standard resolution
`completeStandardRestrictedPosResolution K`, equals the `coinvariantsTensor`-image
of the identity-covering comparison chain map
`restrictedBarCompleteStandardComparison`.

Here `C := Rep.res K.subtype A`.  This is
`TateCohomology.groupHomologyIso_comparison_eq_homologyMap` specialised to
`P := restrictedBarResolution K`, `Q := completeStandardRestrictedPosResolution K`,
`n := 1`.

-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
theorem groupHomologyIso_restrictedBar_completeStandardPos_eq_homologyMap :
    (groupHomologyIso (Rep.res K.subtype A) 1
          (restrictedBarResolution K (k := k) (G := G))).inv
        ≫ (groupHomologyIso (Rep.res K.subtype A) 1
            (completeStandardRestrictedPosResolution (k := k) (G := G) K)).hom
      = restrictedBarCompleteStandardComparisonMapDegOne A K := by
  refine TateCohomology.groupHomologyIso_comparison_eq_homologyMap
    (Rep.res K.subtype A) (restrictedBarResolution K (k := k) (G := G))
    (completeStandardRestrictedPosResolution (k := k) (G := G) K)
    (restrictedBarCompleteStandardComparison K (k := k) (G := G)) ?_ 1
  -- the comparison lift covers the identity augmentation
  have h := ProjectiveResolution.lift_commutes_zero (𝟙 (Rep.trivial k ↥K k))
    (restrictedBarResolution K (k := k) (G := G))
    (completeStandardRestrictedPosResolution (k := k) (G := G) K)
  -- BUMP (A.1): `simpa using h` now unfolds `(restrictedBarResolution K).π.f 0` on one side only
  -- (`Rep.resMap … ≫ Rep.resMap (𝟙 _)`); the `≫ 𝟙 _` is all that separates `h` from the goal.
  exact h.trans (Category.comp_id _)

omit [DecidableEq ↥K] in
open scoped Classical in
omit [Finite G] [DecidableEq G] [Finite ↥K] in
/-- **Degree-1 restricted-bar vs restricted-complete-standard agreement on
`H₁(K, C)` (class level).**

A homology class `c : groupHomology C 1` presented over the restricted bar
resolution `restrictedBarResolution K` — its image
`(groupHomologyIso C 1 (restrictedBarResolution K)).hom c` — maps, under the
`coinvariantsTensor`-image of the comparison chain map
`restrictedBarCompleteStandardComparison`, to precisely the class
`(groupHomologyIso C 1 (completeStandardRestrictedPosResolution K)).hom c`
presented over the positive-part restricted complete standard resolution.  Hence
the restricted-bar-route 1-cycle and the restricted-complete-standard-route
1-cycle represent the **same** `groupHomology C 1` class.

Here `C := Rep.res K.subtype A`.  This is the direct restricted-resolution
comparison the assembly child `-4-1-3` consumes: it transports a class from the
BAR-side (`restrictedBarResolution K`) `groupHomologyIso` presentation to the
COMPLETE/STANDARD-side (`completeStandardRestrictedPosResolution K`)
`groupHomologyIso` presentation.

-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
theorem restrictedBar_completeStandardPos_sameClass_deg_one
    (c : groupHomology (Rep.res K.subtype A) 1) :
    (restrictedBarCompleteStandardComparisonMapDegOne A K).hom
        ((groupHomologyIso (Rep.res K.subtype A) 1
          (restrictedBarResolution K (k := k) (G := G))).hom.hom c)
      = (groupHomologyIso (Rep.res K.subtype A) 1
          (completeStandardRestrictedPosResolution (k := k) (G := G) K)).hom.hom c := by
  have h := groupHomologyIso_restrictedBar_completeStandardPos_eq_homologyMap A K
  -- Apply both sides to `(groupHomologyIso .. restrictedBar).hom.hom c` and cancel
  -- the leading `inv ≫ hom` against the presented class.
  have h2 := congrArg (fun f => ModuleCat.Hom.hom f
      ((groupHomologyIso (Rep.res K.subtype A) 1
        (restrictedBarResolution K (k := k) (G := G))).hom.hom c)) h.symm
  simpa [ModuleCat.hom_comp] using h2

end ContinuousCohomology
