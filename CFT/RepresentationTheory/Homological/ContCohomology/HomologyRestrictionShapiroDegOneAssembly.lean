/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroBarBridge

public import CFT.RepresentationTheory.Homological.TateCohomology.HomologyRestrictionShapiroDegreeOne

public import CFT.RepresentationTheory.Homological.TateCohomology.HomologyRestrictionShapiroStandardBridge


/-!
# Parent deg-1 restricted-resolution agreement: BAR route = COMPLETE/STANDARD route

This module is the final assembly for the parent task
`profinite-cohom-18-2-4-1-1-1-3-1-2-1-3-1-1-1-3`.  It composes the three
degree-`1` `coinvariantsTensor`-homology "same class" facts over the coefficient
`C := Rep.res K.subtype A` (for a finite group `G`, a finite subgroup `K ≤ G`):

* **BAR-side bridge** (child `-3-1`,
  `restrictedBar_sameClass_deg_one`): the restricted bar resolution
  `P_bar := (Rep.resFunctor K.subtype).mapProjectiveResolution (barResolution k G)`
  vs the intrinsic `Rep.barResolution k ↥K`, via
  `restrictedBarComparisonMapDegOne`.
* **intrinsic bar-vs-standard** (`standardBarComparison_sameClass_deg_one`,
  `HomologyRestrictionShapiroDegreeOne.lean`): intrinsic `Rep.barResolution k ↥K`
  vs intrinsic `Rep.standardResolution k ↥K`, via `standardBarComparisonMapDegOne`.
* **STANDARD-side bridge** (children `-3-2`/`-3-2-1`/`-3-2-2`,
  `completeStandardRestricted_sameClass_deg_one`,
  `HomologyRestrictionShapiroStandardBridge.lean`): the positive-part restricted
  complete standard resolution `completeStandardRestrictedPosResolution K` vs the
  intrinsic `Rep.standardResolution k ↥K`, via
  `completeStandardRestrictedComparisonMapDegOne`.

All four resolution presentations are projective resolutions of the trivial
`↥K`-representation `k`, hence resolve the SAME `groupHomology C 1`.  The parent
statement identifies the BAR route (restricted bar) and the COMPLETE/STANDARD
route (restricted complete standard) at degree `1`: transporting each to the
intrinsic `standardResolution k ↥K` presentation via the named comparison maps,
they land on the same class.

No Tate/Shapiro transport (`tateSh`, `tateNegIsoHomology`,
`tateCohomologyIsoGroupHomology`, Ĥ⁻²≅H₁) appears; only the resolutions and their
`coinvariantsTensor` homology at degree `1`.

-- blueprint.tex foundations:shapiro (Prop. 1.13)
-/

@[expose] public section

open CategoryTheory

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
    (A : Rep.{u} k G) (K : Subgroup G) [Finite ↥K] [DecidableEq ↥K]

omit [DecidableEq ↥K] in
open scoped Classical in
-- The three same-class facts hold without finiteness of `G`/`K` or `DecidableEq G`; the
-- zero-warning rule forces the `omit` (the source had the two linter warnings).
omit [Finite G] [DecidableEq G] [Finite ↥K] in
/-- **Parent degree-1 restricted-resolution agreement (cycles₁ level):
BAR route = COMPLETE/STANDARD route on `H₁(K, C)`.**

Fix a class `c : groupHomology C 1` with `C := Rep.res K.subtype A`.

* The **BAR route** presents `c` over the restricted bar resolution
  `restrictedBarResolution K` and transports it to the intrinsic
  `Rep.standardResolution k ↥K` presentation in two steps: first through the
  BAR-side comparison `restrictedBarComparisonMapDegOne` (restricted bar →
  intrinsic bar), then through `standardBarComparisonMapDegOne` (intrinsic bar →
  intrinsic standard).
* The **COMPLETE/STANDARD route** presents `c` over the positive-part restricted
  complete standard resolution `completeStandardRestrictedPosResolution K` and
  transports it to the intrinsic `Rep.standardResolution k ↥K` presentation
  through `completeStandardRestrictedComparisonMapDegOne`.

Both land on the SAME class over the intrinsic `standardResolution k ↥K`, namely
`(groupHomologyIso C 1 (standardResolution k ↥K)).hom c`.  Hence the bar-route
1-cycle and the complete/standard-route 1-cycle represent the **same**
`groupHomology C 1` class.

-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
theorem restrictedBar_completeStandard_sameClass_deg_one
    (c : groupHomology (Rep.res K.subtype A) 1) :
    (standardBarComparisonMapDegOne A K).hom
        ((restrictedBarComparisonMapDegOne A K).hom
          ((groupHomologyIso (Rep.res K.subtype A) 1
            (restrictedBarResolution K (k := k) (G := G))).hom.hom c))
      = (completeStandardRestrictedComparisonMapDegOne A K).hom
          ((groupHomologyIso (Rep.res K.subtype A) 1
            (completeStandardRestrictedPosResolution (k := k) (G := G) K)).hom.hom c) := by
  rw [restrictedBar_sameClass_deg_one A K c,
    standardBarComparison_sameClass_deg_one A K c,
    completeStandardRestricted_sameClass_deg_one A K c]

end ContinuousCohomology
