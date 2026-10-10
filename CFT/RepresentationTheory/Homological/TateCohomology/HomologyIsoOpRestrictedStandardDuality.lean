/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroHomologyIsoOpCancelUp

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardHomologyIsoGroupHomology

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupIso

public import CFT.RepresentationTheory.Homological.TateCohomology.HomologyRestrictionShapiroStandardBridge

public import CFT.RepresentationTheory.Homological.TateCohomology.HomologyIsoOpRestrictedStandardSeam


/-!
# Restricted-resolution duality iso `(op Hom).homology(-2) ≅ (pos coinvariantsTensor).homology(1)`

This module supplies the **greenfield duality core** of the ProfiniteCohomology
leg of the homology-side degree `(-2) ↔ (+1)` seam
(`profinite-cohom-…-1-1-3-p1-1-1-1`): a faithful isomorphism

    restrictedOpHomDualityDegNegTwo A K :
      (((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A)).mapHomologicalComplex _).obj
          ((completeStandardResolutionRestricted K).complex.op)).homology (-2)
        ≅ ((completeStandardRestrictedPosResolution K).complex.coinvariantsTensorObj
            (Rep.res K.subtype A)).homology 1

between the degree `-2` homology of the contravariant `Hom_K(-, Res A)` complex
over the *restricted* complete standard resolution (the LHS endpoint of the peel
lemma `homologyIsoOp_restricted_std_hom_seam_peel`) and the degree `+1`
`coinvariantsTensor` homology over the positive-part restricted resolution
`completeStandardRestrictedPosResolution K` (the endpoint carried by
`groupHomologyIso (Res A) 1 (completeStandardRestrictedPosResolution K)`).

## Independence from the peel composite (no wrapper)

The iso is **not** defined as
`(homologyIsoOp REST STD (-2) ≪≫ completeStandardHomComplexIsoGroupHomology) ≪≫
groupHomologyIso …` (that would be the circular wrapper explicitly rejected by
the task).  Instead it transports the STANDARD-side duality

    completeStandardHomComplexIsoGroupHomology (Res A) ≪≫
      groupHomologyIso (Res A) 1 (Rep.standardResolution k ↥K)

across BOTH:

* the **Hom side** transport `CompleteResolution.homologyIsoOp REST STD (-2)`
  (restricted → intrinsic-standard complete resolution), and
* the **coinvariantsTensor side** transport
  `completeStandardRestrictedComparisonDegOneIso` — the degree-`1`
  `coinvariantsTensor`-image of the identity-covering comparison chain map
  `completeStandardRestrictedComparison` (built from the resolution's own
  structure as `ProjectiveResolution.lift (𝟙 _)`), which is an isomorphism
  because it equals `(groupHomologyIso pos).inv ≫ (groupHomologyIso std).hom`
  (`groupHomologyIso_completeStandardRestricted_standardResolution_eq_homologyMap`).

The composite lands the intrinsic-standard `coinvariantsTensor` homology back on
the positive-part restricted resolution via that comparison iso, so the two
transports are visibly the same resolution-independence map.  Consumer task
`…-p1-1-1-2` then identifies this iso with the peel RHS.

-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13),
-- foundations:tate-def (Def. 1.11)
-/

@[expose] public section

attribute [local instance] Fintype.ofFinite

open CategoryTheory TateCohomology

-- Relocation note (task profinite-cohom-relocate-restricted-std-duality-to-foundations):
-- moved from CFT/ProfiniteCohomology/ into CFT/Foundations/ for in-layer reuse; namespace
-- kept as `ContinuousCohomology` (fallback per task spec) so consumer references are unchanged.
namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
    (A : Rep.{u} k G) (K : Subgroup G) [Finite ↥K] [DecidableEq ↥K]

/-- **The degree-`1` restricted-resolution comparison, packaged as an isomorphism.**

`completeStandardRestrictedComparisonMapDegOne A K` — the `coinvariantsTensor`
(coefficient `Res A`) image at degree `1` of the identity-covering comparison
chain map `completeStandardRestrictedComparison K` from the positive-part
restricted complete-standard resolution to the intrinsic `Rep.standardResolution k ↥K`
— is an isomorphism, since by
`groupHomologyIso_completeStandardRestricted_standardResolution_eq_homologyMap`
it equals `(groupHomologyIso (Res A) 1 pos).inv ≫ (groupHomologyIso (Res A) 1 std).hom`.

This is the **coinvariantsTensor-side** transport used to build the duality iso
independently of the peel composite. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13)
noncomputable def completeStandardRestrictedComparisonDegOneIso :
    ((completeStandardRestrictedPosResolution (k := k) (G := G) K).complex.coinvariantsTensorObj
        (Rep.res K.subtype A)).homology 1
      ≅ ((Rep.standardResolution k ↥K).complex.coinvariantsTensorObj
          (Rep.res K.subtype A)).homology 1 := by
  haveI : IsIso (completeStandardRestrictedComparisonMapDegOne A K) := by
    rw [← groupHomologyIso_completeStandardRestricted_standardResolution_eq_homologyMap]
    infer_instance
  exact asIso (completeStandardRestrictedComparisonMapDegOne A K)

/-- **Restricted-resolution duality iso**
`(op Hom).homology(-2) ≅ (pos coinvariantsTensor).homology(1)`.

Faithful isomorphism between the degree `-2` homology of the `Hom_K(-, Res A)`
complex over the restricted complete standard resolution and the degree `+1`
`coinvariantsTensor` homology over the positive-part restricted resolution.

Built independently of the peel composite by transporting the STANDARD-side
duality across the Hom-side transport `homologyIsoOp` and the coinvariantsTensor
side comparison iso `completeStandardRestrictedComparisonDegOneIso` (see the
module docstring). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11)
noncomputable def restrictedOpHomDualityDegNegTwo :
    ((((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A)).mapHomologicalComplex
            (ComplexShape.down ℤ).symm).obj
          ((completeStandardResolutionRestricted (k := k) K).complex.op)).homology (-2)
      ≅ ((completeStandardRestrictedPosResolution (k := k) (G := G) K).complex.coinvariantsTensorObj
          (Rep.res K.subtype A)).homology 1 :=
  CompleteResolution.homologyIsoOp
      ((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A))
      (completeStandardResolutionRestricted (k := k) K)
      (completeStandardResolution k ↥K) (-2)
    ≪≫ completeStandardHomComplexIsoGroupHomology (Rep.res K.subtype A)
    ≪≫ groupHomologyIso (Rep.res K.subtype A) 1 (Rep.standardResolution k ↥K)
    ≪≫ (completeStandardRestrictedComparisonDegOneIso A K).symm

set_option backward.isDefEq.respectTransparency false in
/-- **Assembly of the restricted crux (deliverable of `…-p1-1-1-2`).**

The peel RHS composite `homologyIsoOp REST STD (-2) ≫ completeStandardHomComplexIsoGroupHomology`
(with `REST = completeStandardResolutionRestricted K`,
`STD = completeStandardResolution k ↥K`) equals the independently-built duality
iso `restrictedOpHomDualityDegNegTwo` post-composed with the inverse of the
positive-part restricted-resolution `groupHomologyIso` presentation of
`H₁(K, Res A)`.

Proof: `restrictedOpHomDualityDegNegTwo` is by construction
`homologyIsoOp ≪≫ csHomIso ≪≫ groupHomologyIso std ≪≫
completeStandardRestrictedComparisonDegOneIso.symm`, so the RHS of the claim is
the LHS with the tail
`(groupHomologyIso std).hom ≫ comparisonDegOneIso.inv ≫ (groupHomologyIso pos).inv`
appended.  By
`groupHomologyIso_completeStandardRestricted_standardResolution_eq_homologyMap`
the comparison iso is `(groupHomologyIso pos).inv ≫ (groupHomologyIso std).hom`,
so its inverse is `(groupHomologyIso std).inv ≫ (groupHomologyIso pos).hom` and
the tail collapses to the identity. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13), foundations:restr-complete (Lemma 1.19)
theorem restrictedOpHomDualityDegNegTwo_hom_eq_peel_composite :
    (CompleteResolution.homologyIsoOp
        ((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A))
        (completeStandardResolutionRestricted (k := k) K)
        (completeStandardResolution k ↥K) (-2)).hom
      ≫ (completeStandardHomComplexIsoGroupHomology (Rep.res K.subtype A)).hom
    = (restrictedOpHomDualityDegNegTwo A K).hom
      ≫ (groupHomologyIso (Rep.res K.subtype A) 1
          (completeStandardRestrictedPosResolution (k := k) (G := G) K)).inv := by
  set stdIso := groupHomologyIso (Rep.res K.subtype A) 1 (Rep.standardResolution k ↥K)
    with hstd
  set posIso := groupHomologyIso (Rep.res K.subtype A) 1
      (completeStandardRestrictedPosResolution (k := k) (G := G) K) with hpos
  have hcmp : (completeStandardRestrictedComparisonDegOneIso A K).hom
      = posIso.inv ≫ stdIso.hom := by
    rw [hstd, hpos, groupHomologyIso_completeStandardRestricted_standardResolution_eq_homologyMap]
    rfl
  have hinv : (completeStandardRestrictedComparisonDegOneIso A K).inv
      = stdIso.inv ≫ posIso.hom := by
    rw [← cancel_epi (completeStandardRestrictedComparisonDegOneIso A K).hom,
      Iso.hom_inv_id, hcmp]
    simp
  rw [restrictedOpHomDualityDegNegTwo]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hinv]
  simp

/-- **Full assembly of the homology `(-2) ↔ (+1)` seam std/complete leg
(deliverable of `…-p1-1`).**

Chaining the Tate-bridge peel `homologyIsoOp_restricted_std_hom_seam_peel` with the
restricted crux `restrictedOpHomDualityDegNegTwo_hom_eq_peel_composite`, the two
middle factors of `tateCohomologyCoindIso_hom_factors` on the standard leg,
post-composed with the Tate→group-homology comparison, equal the greenfield
restricted duality iso `restrictedOpHomDualityDegNegTwo` post-composed with the
inverse of the positive-part (deg `+1`) `completeStandardRestrictedPosResolution K`
`groupHomologyIso` presentation of `H₁(K, Res A)`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11)
theorem homologyIsoOp_restricted_std_hom_seam_eq_posResolution :
    (CompleteResolution.homologyIsoOp
          ((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A))
          (completeStandardResolutionRestricted (k := k) K)
          (completeStandardResolution k ↥K) (-2)).hom
        ≫ HomologicalComplex.homologyMap
            (tateComplexStandardHomIso (Rep.res K.subtype A)).inv (-2)
        ≫ (tateCohomologyIsoGroupHomology (Rep.res K.subtype A) (-2) 1 (by norm_num)).hom
      = (restrictedOpHomDualityDegNegTwo A K).hom
        ≫ (groupHomologyIso (Rep.res K.subtype A) 1
            (completeStandardRestrictedPosResolution (k := k) (G := G) K)).inv := by
  rw [homologyIsoOp_restricted_std_hom_seam_peel,
    restrictedOpHomDualityDegNegTwo_hom_eq_peel_composite]

end ContinuousCohomology
