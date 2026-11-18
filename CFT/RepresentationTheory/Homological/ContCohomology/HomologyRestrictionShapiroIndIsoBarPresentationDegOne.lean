/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroDesc

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroDegOneAssembly


/-!
# BAR-side presentation bridge: `indIso` degree-1 = restricted-bar `groupHomologyIso`

The kernel `profinite-cohom-18-2-4-1-1-1-3-1-2-1-3-1-1` compares the
complete/standard-resolution Tate-Shapiro identification with Mathlib's
bar-resolution Shapiro iso `groupHomology.indIso K (Res A) 1` (consumed through
`homologyCoindIso_hom`, `HomologyRestrictionShapiroDesc.lean`).  Its residual
degree-`1` content is the landed resolution comparison
`restrictedBar_completeStandard_sameClass_deg_one`
(`HomologyRestrictionShapiroDegOneAssembly.lean`), which is phrased in the
*restricted-bar-resolution* `groupHomologyIso (Res A) 1 (restrictedBarResolution K)`
presentation together with the BAR-side comparison map
`restrictedBarComparisonMapDegOne A K`.

This file is the bridge between the two presentations.  Mathlib's
`groupHomology.indIso K (Res A) n` is, by definition,

    homologyFunctor.mapIso
      (inhomogeneousChainsIso (ind K.subtype (Res A)) ≪≫
        (coinvariantsTensorResProjectiveResolutionIso K (Res A) (barResolution k G)).symm)
    ≪≫ (groupHomologyIso (Res A) n (restrictedBarResolution K)).symm,

where `restrictedBarResolution K = (resFunctor K.subtype).mapProjectiveResolution
(barResolution k G)` is exactly the projective resolution consumed by the landed
resolution comparison.  Hence pushing an `H₁(G, Ind_K^G(Res A))` class through
`indIso` and then through `groupHomologyIso (Res A) 1 (restrictedBarResolution K)`
is definitionally the chain-level Shapiro map

    homologyMap (inhomogeneousChainsIso .. ≪≫
      coinvariantsTensorResProjectiveResolutionIso ..).hom 1.

Combined with the landed BAR-side comparison `restrictedBar_sameClass_deg_one`,
this lets one read off `indIso` in the intrinsic `Rep.barResolution k ↥K`
presentation via `restrictedBarComparisonMapDegOne A K`, which is precisely the
form the kernel-assembly child `-4` consumes.

-- blueprint.tex foundations:shapiro (Prop. 1.13)
-/

@[expose] public section

open CategoryTheory Rep Representation

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
    (A : Rep.{u} k G) (K : Subgroup G) [Finite ↥K] [DecidableEq ↥K]

open scoped Classical in
/-- **`indIso` degree-1 in chain-level normal form (definitional, general form).**

For any subgroup `S ≤ G` and `S`-representation `C`, Mathlib defines
`groupHomology.indIso S C 1` as
`homologyFunctor.mapIso (inhomogeneousChainsIso (ind S.subtype C) ≪≫
(coinvariantsTensorResProjectiveResolutionIso S C (barResolution k G)).symm)
≪≫ (groupHomologyIso C 1
((resFunctor S.subtype).mapProjectiveResolution (barResolution k G))).symm`.
Hence its `.hom` is, definitionally, the degree-`1` chain-level Shapiro map followed
by the *inverse* of the restricted-bar `groupHomologyIso` presentation.

This is `groupHomology.indIso_naturality`'s `hom_eq` at degree `1`; the
`Rep.ind.{_, _, _, u}` / `Rep.resFunctor.{u}` annotations match Mathlib's own,
keeping the definitional check cheap (avoiding the universe-unification blow-up
flagged in `GroupHomology/Shapiro.lean`).

-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
theorem indIso_hom_eq_chainMap_comp_groupHomologyIso_inv
    {G : Type u} [Group G] (S : Subgroup G) (C : Rep.{u} k S) :
    (groupHomology.indIso S C 1).hom
      = HomologicalComplex.homologyMap
            ((groupHomology.inhomogeneousChainsIso (Rep.ind.{_, _, _, u} S.subtype C)).hom
              ≫ (groupHomology.coinvariantsTensorResProjectiveResolutionIso S C
                  (Rep.barResolution k G)).inv) 1
        ≫ (groupHomologyIso C 1
            ((Rep.resFunctor.{u} S.subtype).mapProjectiveResolution
              (Rep.barResolution k G))).inv :=
  rfl

open Classical in
/-- **`indIso` degree-1 chain-level normal form (classical-instance companion).**

Identical statement to `indIso_hom_eq_chainMap_comp_groupHomologyIso_inv`, but
elaborated under `open Classical` so the `DecidableEq G` baked into the term
matches the `Classical.propDecidable`-derived instance carried by
`homologyCoindIso_hom` (which is itself `open Classical in`).  This lets the
chain-level normal form be `rw`-applied inside proofs that first peel
`homologyCoindIso_hom` without hitting the "synthesized type class instance is
not definitionally equal" instance-mismatch failure.

-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
theorem indIso_hom_eq_chainMap_comp_groupHomologyIso_inv_classical
    {G : Type u} [Group G] (S : Subgroup G) (C : Rep.{u} k S) :
    (groupHomology.indIso S C 1).hom
      = HomologicalComplex.homologyMap
            ((groupHomology.inhomogeneousChainsIso (Rep.ind.{_, _, _, u} S.subtype C)).hom
              ≫ (groupHomology.coinvariantsTensorResProjectiveResolutionIso S C
                  (Rep.barResolution k G)).inv) 1
        ≫ (groupHomologyIso C 1
            ((Rep.resFunctor.{u} S.subtype).mapProjectiveResolution
              (Rep.barResolution k G))).inv :=
  rfl

omit [DecidableEq G] [DecidableEq ↥K] in
omit [Finite G] [Finite ↥K] in
/-- **BAR-side presentation bridge (cycles / class level): `indIso` fed into the
restricted-bar `groupHomologyIso` presentation and `restrictedBarComparisonMapDegOne`.**

Fix a class `w : groupHomology (Ind_K^G (Res A)) 1`, `Res A := Rep.res K.subtype A`.
Push it through Mathlib's bar-resolution Shapiro iso `groupHomology.indIso K (Res A) 1`
to a class `(indIso ..).hom w : groupHomology (Res A) 1`.  Presenting that class over
the restricted bar resolution `restrictedBarResolution K` (`groupHomologyIso .. hom`)
and applying the BAR-side comparison `restrictedBarComparisonMapDegOne A K` (restricted
bar → intrinsic `Rep.barResolution k ↥K`) lands on the *intrinsic-bar* presentation of
the very same class.

This is precisely the form consumed by the kernel-assembly child `-4`: it expresses the
bar branch `groupHomology.indIso K (Res A) 1` (of `homologyCoindIso_hom`) through the
`restrictedBarResolution K` `groupHomologyIso` presentation together with
`restrictedBarComparisonMapDegOne A K`, matching the presentation used by the landed
resolution comparison `restrictedBar_completeStandard_sameClass_deg_one`.

-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
theorem indIso_restrictedBar_comparison_sameClass_deg_one
    (w : groupHomology (Rep.ind K.subtype (Rep.res K.subtype A)) 1) :
    (restrictedBarComparisonMapDegOne A K).hom
        ((groupHomologyIso (Rep.res K.subtype A) 1
            (restrictedBarResolution K (k := k) (G := G))).hom.hom
          ((groupHomology.indIso K (Rep.res K.subtype A) 1).hom w))
      = (groupHomologyIso (Rep.res K.subtype A) 1 (Rep.barResolution k ↥K)).hom.hom
          ((groupHomology.indIso K (Rep.res K.subtype A) 1).hom w) :=
  restrictedBar_sameClass_deg_one A K ((groupHomology.indIso K (Rep.res K.subtype A) 1).hom w)

end ContinuousCohomology
