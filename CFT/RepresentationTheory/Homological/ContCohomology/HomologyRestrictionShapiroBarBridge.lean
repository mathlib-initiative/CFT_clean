/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroDesc

public import CFT.RepresentationTheory.Homological.ContCohomology.RestrictedBarResolution

public import CFT.RepresentationTheory.Homological.TateCohomology.GroupHomologyIsoComparison


/-!
# BAR-side deg-1 bridge: restricted bar resolution vs intrinsic `barResolution k ↥K`

The bar route in `HomologyRestrictionShapiroDesc.lean` computes group homology of
the restricted coefficient `C := Rep.res K.subtype A` through the **restricted**
projective resolution

    P_bar := (Rep.resFunctor K.subtype).mapProjectiveResolution (barResolution k G)

of the trivial `↥K`-representation `k` (via
`groupHomology.coinvariantsTensorResProjectiveResolutionIso` /
`coinvariantsTensorIndNatIso`), while the intrinsic child-lemma
`ContinuousCohomology.standardBarComparison_sameClass_deg_one`
(`HomologyRestrictionShapiroDegreeOne.lean`) uses the intrinsic
`Rep.barResolution k ↥K`.

Both `P_bar` and `Rep.barResolution k ↥K` are projective resolutions of
`Rep.trivial k ↥K k` (note `(Rep.resFunctor K.subtype).obj (Rep.trivial k G k)`
is definitionally `Rep.trivial k ↥K k`).  This module produces the degree-`1`
comparison isomorphism on `coinvariantsTensor` homology with coefficient `C`, and
shows it is exactly the `groupHomologyIso`-induced resolution-independence map via
`TateCohomology.groupHomologyIso_comparison_eq_homologyMap`, using the
identity-covering comparison chain map
`ProjectiveResolution.lift (𝟙 _) P_bar (barResolution k ↥K)`.

-- blueprint.tex foundations:shapiro (Prop. 1.13)
-/

@[expose] public section

open CategoryTheory

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
    (A : Rep.{u} k G) (K : Subgroup G) [Finite ↥K] [DecidableEq ↥K]

-- `restrictedBarResolution K` and the identity-covering `restrictedBarComparison K`
-- now live in the shared low module `ContinuousCohomology.RestrictedBarResolution`
-- (single source of truth: also reused by `IndIsoBaseDegreeCyclesReadoff.lean`).

/-- The degree-`1` `coinvariantsTensor`-image of the comparison chain map
`restrictedBarComparison`, with coefficient `C := Rep.res K.subtype A`.  This is
the map identifying the restricted-bar-route and intrinsic-bar-route degree-`1`
homology terms. -/
noncomputable abbrev restrictedBarComparisonMapDegOne :
    ((restrictedBarResolution K (k := k) (G := G)).complex.coinvariantsTensorObj
        (Rep.res K.subtype A)).homology 1 ⟶
      ((Rep.barResolution k ↥K).complex.coinvariantsTensorObj (Rep.res K.subtype A)).homology 1 :=
  HomologicalComplex.homologyMap
    ((((Rep.coinvariantsTensor k ↥K).obj (Rep.res K.subtype A)).mapHomologicalComplex
        (ComplexShape.down ℕ)).map (restrictedBarComparison K (k := k) (G := G))) 1

omit [DecidableEq ↥K] in
open scoped Classical in
omit [Finite G] [DecidableEq G] [Finite ↥K] in
/-- **Degree-1 restricted-bar vs intrinsic-bar agreement on `H₁(K, C)`
(categorical form).**

The resolution-independence isomorphism `groupHomologyIso C 1` built on the
restricted bar resolution `P_bar`, inverted, followed by the one built on the
intrinsic `Rep.barResolution k ↥K`, equals the `coinvariantsTensor`-image of the
identity-covering comparison chain map `restrictedBarComparison`.

Here `C := Rep.res K.subtype A`.  This is
`TateCohomology.groupHomologyIso_comparison_eq_homologyMap` specialised to
`P := P_bar`, `Q := Rep.barResolution k ↥K`, `n := 1`.

-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
theorem groupHomologyIso_restrictedBar_barResolution_eq_homologyMap :
    (groupHomologyIso (Rep.res K.subtype A) 1
          (restrictedBarResolution K (k := k) (G := G))).inv
        ≫ (groupHomologyIso (Rep.res K.subtype A) 1 (Rep.barResolution k ↥K)).hom
      = restrictedBarComparisonMapDegOne A K := by
  refine TateCohomology.groupHomologyIso_comparison_eq_homologyMap
    (Rep.res K.subtype A) (restrictedBarResolution K (k := k) (G := G))
    (Rep.barResolution k ↥K) (restrictedBarComparison K (k := k) (G := G)) ?_ 1
  -- the comparison lift covers the identity augmentation
  have h := ProjectiveResolution.lift_commutes_zero (𝟙 (Rep.trivial k ↥K k))
    (restrictedBarResolution K (k := k) (G := G)) (Rep.barResolution k ↥K)
  -- BUMP (A.1): the two sides differ only by a trailing `≫ 𝟙 _` and the `restrictedBarComparison`
  -- `def` unfolding, which `simpa` no longer bridges; close by a term.
  exact h.trans (Category.comp_id _)

omit [DecidableEq ↥K] in
open scoped Classical in
omit [Finite G] [DecidableEq G] [Finite ↥K] in
/-- **Degree-1 restricted-bar vs intrinsic-bar agreement on `H₁(K, C)`
(class level).**

A homology class `c : groupHomology C 1` presented over the restricted bar
resolution `P_bar` — its image `(groupHomologyIso C 1 P_bar).hom c`, a class of
the `coinvariantsTensor` complex of `P_bar` — maps, under the
`coinvariantsTensor`-image of the comparison chain map `restrictedBarComparison`,
to precisely the class `(groupHomologyIso C 1 (barResolution k ↥K)).hom c`
presented over the intrinsic bar resolution.  Hence a class over `P_bar` and its
image over `Rep.barResolution k ↥K` represent the **same** `groupHomology C 1`
class.

Here `C := Rep.res K.subtype A`.

-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
theorem restrictedBar_sameClass_deg_one (c : groupHomology (Rep.res K.subtype A) 1) :
    (restrictedBarComparisonMapDegOne A K).hom
        ((groupHomologyIso (Rep.res K.subtype A) 1
          (restrictedBarResolution K (k := k) (G := G))).hom.hom c)
      = (groupHomologyIso (Rep.res K.subtype A) 1 (Rep.barResolution k ↥K)).hom.hom c := by
  have h := groupHomologyIso_restrictedBar_barResolution_eq_homologyMap A K
  have h2 := congrArg (fun f => ModuleCat.Hom.hom f
      ((groupHomologyIso (Rep.res K.subtype A) 1
        (restrictedBarResolution K (k := k) (G := G))).hom.hom c)) h.symm
  simpa [ModuleCat.hom_comp] using h2

end ContinuousCohomology
