/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.HomologyRestrictionShapiroStandardResolution

public import CFT.RepresentationTheory.Homological.TateCohomology.GroupHomologyIsoComparison


/-!
# STANDARD-side deg-1 bridge: restricted complete standard vs intrinsic `standardResolution k ↥K`

The STANDARD/complete route in `HomologyRestrictionShapiroStandardResolution.lean`
exposes the positive (chain) half of `completeStandardResolutionRestricted K` as
the projective resolution

    P := completeStandardRestrictedPosResolution K
       = (Rep.resFunctor K.subtype).mapProjectiveResolution (Rep.standardResolution k G)

of the trivial `↥K`-representation `k`, while the intrinsic route uses the
intrinsic `Q := Rep.standardResolution k ↥K`.

Both `P` and `Rep.standardResolution k ↥K` are projective resolutions of
`Rep.trivial k ↥K k` (note `(Rep.resFunctor K.subtype).obj (Rep.trivial k G k)`
is definitionally `Rep.trivial k ↥K k`).  This module produces the degree-`1`
comparison isomorphism on `coinvariantsTensor` homology with coefficient
`C := Rep.res K.subtype A`, and shows it is exactly the `groupHomologyIso`-induced
resolution-independence map via
`TateCohomology.groupHomologyIso_comparison_eq_homologyMap`, using the
identity-covering comparison chain map
`ProjectiveResolution.lift (𝟙 _) P (standardResolution k ↥K)`.

This is the STANDARD-side analogue of the BAR-side bridge in
`HomologyRestrictionShapiroBarBridge.lean`
(`restrictedBar_sameClass_deg_one`) and mirrors
`ContinuousCohomology.standardBarComparison_sameClass_deg_one`.

No Tate/Shapiro transport appears here; only the two resolutions and their
`coinvariantsTensor` homology at degree `1`.

-- blueprint.tex foundations:shapiro (Prop. 1.13)
-/

@[expose] public section

-- Route P (gate p15-finite-refactor-1-2-gate): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary
-- (Fintype.ofFinite; proof-irrelevance defeq).

open CategoryTheory

-- Relocation note (task profinite-cohom-relocate-restricted-std-duality-to-foundations):
-- moved from CFT/ProfiniteCohomology/ into CFT/Foundations/ for in-layer reuse; namespace
-- kept as `ContinuousCohomology` (fallback per task spec) so consumer references are unchanged.
namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
    (A : Rep.{u} k G) (K : Subgroup G) [Finite ↥K] [DecidableEq ↥K]

/-- The identity-covering comparison chain map from the positive-part restricted
complete standard resolution `P := completeStandardRestrictedPosResolution K` to
the intrinsic `Rep.standardResolution k ↥K`. -/
noncomputable abbrev completeStandardRestrictedComparison :
    (completeStandardRestrictedPosResolution (k := k) (G := G) K).complex ⟶
      (Rep.standardResolution k ↥K).complex :=
  ProjectiveResolution.lift (𝟙 _)
    (completeStandardRestrictedPosResolution (k := k) (G := G) K)
    (Rep.standardResolution k ↥K)

/-- The degree-`1` `coinvariantsTensor`-image of the comparison chain map
`completeStandardRestrictedComparison`, with coefficient `C := Rep.res K.subtype A`.
This is the map identifying the complete/standard-route and intrinsic-standard-route
degree-`1` homology terms. -/
noncomputable abbrev completeStandardRestrictedComparisonMapDegOne :
    ((completeStandardRestrictedPosResolution (k := k) (G := G) K).complex.coinvariantsTensorObj
        (Rep.res K.subtype A)).homology 1 ⟶
      ((Rep.standardResolution k ↥K).complex.coinvariantsTensorObj
        (Rep.res K.subtype A)).homology 1 :=
  HomologicalComplex.homologyMap
    ((((Rep.coinvariantsTensor k ↥K).obj (Rep.res K.subtype A)).mapHomologicalComplex
        (ComplexShape.down ℕ)).map (completeStandardRestrictedComparison K)) 1

omit [DecidableEq ↥K] in
open scoped Classical in
attribute [local implicit_reducible] HomologicalComplex.single in
omit [Finite G] [Finite ↥K] in
/-- **Degree-1 restricted-complete-standard vs intrinsic-standard agreement on
`H₁(K, C)` (categorical form).**

The resolution-independence isomorphism `groupHomologyIso C 1` built on the
positive-part restricted complete standard resolution
`P := completeStandardRestrictedPosResolution K`, inverted, followed by the one
built on the intrinsic `Rep.standardResolution k ↥K`, equals the
`coinvariantsTensor`-image of the identity-covering comparison chain map
`completeStandardRestrictedComparison`.

Here `C := Rep.res K.subtype A`.  This is
`TateCohomology.groupHomologyIso_comparison_eq_homologyMap` specialised to
`P := completeStandardRestrictedPosResolution K`,
`Q := Rep.standardResolution k ↥K`, `n := 1`.

-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
theorem groupHomologyIso_completeStandardRestricted_standardResolution_eq_homologyMap :
    (groupHomologyIso (Rep.res K.subtype A) 1
          (completeStandardRestrictedPosResolution (k := k) (G := G) K)).inv
        ≫ (groupHomologyIso (Rep.res K.subtype A) 1 (Rep.standardResolution k ↥K)).hom
      = completeStandardRestrictedComparisonMapDegOne A K := by
  refine TateCohomology.groupHomologyIso_comparison_eq_homologyMap
    (Rep.res K.subtype A)
    (completeStandardRestrictedPosResolution (k := k) (G := G) K)
    (Rep.standardResolution k ↥K)
    (completeStandardRestrictedComparison K) ?_ 1
  -- the comparison lift covers the identity augmentation
  have h := ProjectiveResolution.lift_commutes_zero (𝟙 (Rep.trivial k ↥K k))
    (completeStandardRestrictedPosResolution (k := k) (G := G) K)
    (Rep.standardResolution k ↥K)
  simp

omit [DecidableEq ↥K] in
open scoped Classical in
omit [Finite G] [Finite ↥K] in
/-- **Degree-1 restricted-complete-standard vs intrinsic-standard agreement on
`H₁(K, C)` (class level).**

A homology class `c : groupHomology C 1` presented over the positive-part
restricted complete standard resolution `P := completeStandardRestrictedPosResolution K`
— its image `(groupHomologyIso C 1 P).hom c`, a class of the `coinvariantsTensor`
complex of `P` — maps, under the `coinvariantsTensor`-image of the comparison
chain map `completeStandardRestrictedComparison`, to precisely the class
`(groupHomologyIso C 1 (standardResolution k ↥K)).hom c` presented over the
intrinsic standard resolution.  Hence a class over `P` and its image over
`Rep.standardResolution k ↥K` represent the **same** `groupHomology C 1` class.

Here `C := Rep.res K.subtype A`.  Mirrors
`ContinuousCohomology.standardBarComparison_sameClass_deg_one` and the BAR-side
`restrictedBar_sameClass_deg_one`.

-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
theorem completeStandardRestricted_sameClass_deg_one
    (c : groupHomology (Rep.res K.subtype A) 1) :
    (completeStandardRestrictedComparisonMapDegOne A K).hom
        ((groupHomologyIso (Rep.res K.subtype A) 1
          (completeStandardRestrictedPosResolution (k := k) (G := G) K)).hom.hom c)
      = (groupHomologyIso (Rep.res K.subtype A) 1 (Rep.standardResolution k ↥K)).hom.hom c := by
  have h := groupHomologyIso_completeStandardRestricted_standardResolution_eq_homologyMap A K
  have h2 := congrArg (fun f => ModuleCat.Hom.hom f
      ((groupHomologyIso (Rep.res K.subtype A) 1
        (completeStandardRestrictedPosResolution (k := k) (G := G) K)).hom.hom c)) h.symm
  simpa [ModuleCat.hom_comp] using h2

end ContinuousCohomology
