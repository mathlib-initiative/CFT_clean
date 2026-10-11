/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroDegOneKernel

public import CFT.RepresentationTheory.Homological.ContCohomology.TateShapiroNegDesc


/-!
# Base degree (`n = 1`, `i = -2`) of the group-changing Shapiro/duality compatibility

This file discharges the seeding base case of the group-changing Shapiro/duality
compatibility square

    (tateNegIsoHomology (Coind_K^G (Res A)) i n hmn).hom ≫ (homologyCoindIso A K n).hom
      = (tateSh K (Res A) i).hom ≫ (tateNegIsoHomology (Res A) i n hmn).hom

at `n = 1`, `i = -2`.  Here:

* `tateSh K (Res A) (-2) = tateCohomologyCoindIso (Res A) (-2)` is the
  *complete/standard-resolution* Tate-Shapiro iso
  (`CFT/Foundations/Shapiro.lean`, `TateChangeOfGroup.lean`);
* `homologyCoindIso A K 1` is the *bar-resolution* homology Shapiro iso
  (`HomologyRestriction.lean`);
* `tateNegIsoHomology · (-2) 1` is the `Ĥ⁻²≅H₁` transport
  (`Homology.lean`, `= TateCohomology.isoGroupHomology`, hence definitionally the
  wrapper `tateCohomologyIsoGroupHomology`).

The whole mathematical content is the degree-1 resolution-independence kernel
`homologyCoindIso_eq_tateShapiro_completeStandard_deg_one`
(`HomologyRestrictionShapiroDegOneKernel.lean`); this file is the pure
morphism-level glue that repackages that pointwise `Ĥ⁻²≅H₁`-transported identity
into the composite-of-isos equation, via `ModuleCat` extensionality.  Both
`tateNegIsoHomology = tateCohomologyIsoGroupHomology` and
`tateSh K (Res A) = tateCohomologyCoindIso (Res A)` hold definitionally, so no
rewriting is needed beyond applying the kernel.

-- blueprint.tex foundations:shapiro (Prop. 1.13), foundations:tate-def (Def. 1.11)
-/

@[expose] public section

open CategoryTheory TateCohomology

namespace ContinuousCohomology

-- Named replacement for `attribute [local instance] Fintype.ofFinite` (port standard rule 1):
-- `tateSh` and `tateNegIsoHomology` bind `[Fintype G]`, the statement only `[Finite G]`.
noncomputable local instance instFintypeOfFiniteTateShapiroNegBaseDegOne (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
    (A : Rep.{u} k G) (K : Subgroup G) [Finite ↥K]

open Classical in
/-- **Base degree (`n = 1`, `i = -2`) of the group-changing Shapiro/duality
compatibility square.**

The negative-degree Tate/homology duality composed with the *bar-resolution*
homology Shapiro iso agrees with the *complete/standard-resolution* Tate-Shapiro
iso composed with the same duality:

    (tateNegIsoHomology (Coind_K^G (Res A)) (-2) 1 hmn).hom ≫ (homologyCoindIso A K 1).hom
      = (tateSh K (Res A) (-2)).hom ≫ (tateNegIsoHomology (Res A) (-2) 1 hmn).hom.

This is the seeding base case (item (b)) of the uniqueness route for the crux
gluing task `profinite-cohom-18-2-4-1-1-1-3-1-2-1-3`.  The proof is pure glue:
`ModuleCat` extensionality reduces both composites to their pointwise action on a
class `w'`, which is exactly the degree-1 resolution-independence kernel
`homologyCoindIso_eq_tateShapiro_completeStandard_deg_one` (after unfolding the
definitional equalities `tateNegIsoHomology = tateCohomologyIsoGroupHomology` and
`tateSh K (Res A) = tateCohomologyCoindIso (Res A)`). -/
-- blueprint.tex foundations:shapiro (Prop. 1.13), foundations:tate-def (Def. 1.11)
theorem tateSh_comp_homologyCoindIso_base_deg_one :
    (tateNegIsoHomology (Rep.coind K.subtype (Rep.res K.subtype A)) (-2) 1
          (by norm_num)).hom
        ≫ (homologyCoindIso A K 1).hom
      = (tateSh K (Rep.res K.subtype A) (-2)).hom
        ≫ (tateNegIsoHomology (Rep.res K.subtype A) (-2) 1 (by norm_num)).hom := by
  ext w'
  exact homologyCoindIso_eq_tateShapiro_completeStandard_deg_one A K w'

end ContinuousCohomology
