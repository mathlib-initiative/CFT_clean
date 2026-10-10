/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroChainIdentityDegOne

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroIndIsoBarPresentationDegOne

public import CFT.RepresentationTheory.Homological.ContCohomology.TateShapiroCompleteStandardPresentationDegOne

public import CFT.RepresentationTheory.Homological.ContCohomology.TateShapiroNegDesc


/-!
# Degree-1 Shapiro resolution-independence kernel (final assembly)

This file states and proves the **kernel identity** of the degree-1 Shapiro
resolution-independence programme: the *complete/standard-resolution*
Tate-Shapiro identification of `Ĥ⁻²(G, Coind_K^G(Res A))` with `H₁(K, Res A)`
and Mathlib's *bar-resolution* Shapiro iso `groupHomology.indIso` induce the
**same** map `groupHomology _ 1 → groupHomology _ 1` after the `Ĥ⁻²≅H₁`
transport `tateCohomologyIsoGroupHomology`.

* Bar side: the homology Shapiro iso `homologyCoindIso A K 1`
  (`HomologyRestriction.lean`), read through `homologyCoindIso_hom`
  (`HomologyRestrictionShapiroDesc.lean`) as
  `groupHomology.map (id G) (indCoindIso).inv 1 ≫ (indIso K (Res A) 1).hom`.
* Complete/standard side: `tateCohomologyCoindIso (Res A) (-2)` followed by the
  `Ĥ⁻²≅H₁` transport `tateCohomologyIsoGroupHomology (Res A) (-2) 1`.

The proof is pure glue: `homologyCoindIso_hom` rewrites the bar side into the
`indIso`/`groupHomology.map` normal form used by the landed two-class
coincidence `tateShapiro_indIso_twoClass_coincidence_deg_one`
(`HomologyRestrictionShapiroChainIdentityDegOne.lean`), which then closes the
goal.  No residual chain computation remains here.

-- blueprint.tex foundations:shapiro (Prop. 1.13), foundations:tate-def (Def. 1.11)
-/

@[expose] public section

open CategoryTheory TateCohomology

namespace ContinuousCohomology

-- Named replacement for `attribute [local instance] Fintype.ofFinite` (port standard rule 1).
noncomputable local instance instFintypeOfFiniteLocal_RepresentationTheory_Homological_ContCohomology_HomologyRestrictionShapiroDegOneKernel (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
    (A : Rep.{u} k G) (K : Subgroup G) [Finite ↥K]

-- As in `HomologyRestrictionShapiroChainIdentityDegOne.lean`, the identity is
-- assembled through `homologyCoindIso` (defined under `classical`); stating the
-- theorem under `open Classical in` (rather than carrying `[DecidableEq …]`
-- binders) pins every `groupHomology.indIso` / `groupHomology.map` /
-- `homologyCoindIso` / `tateCohomologyCoindIso_hom_factors` occurrence to the SAME
-- `Classical.propDecidable`-derived instances baked into `homologyCoindIso`.

open Classical in
/-- **Degree-1 Shapiro resolution-independence kernel.**

Fix `w' : Ĥ⁻²(G, Coind_K^G(Res A))` (`Res A := Rep.res K.subtype A`).  The
*bar-resolution* homology Shapiro iso `homologyCoindIso A K 1` and the
*complete/standard-resolution* Tate-Shapiro identification (`tateCohomologyCoindIso`
followed by the `Ĥ⁻²≅H₁` transport `tateCohomologyIsoGroupHomology`) send the
same `Ĥ⁻²≅H₁`-transported class to the same class in `H₁(K, Res A)`:

    (homologyCoindIso A K 1).hom.hom
        ((Ĥ⁻²≅H₁ (Coind_K^G(Res A))).hom.hom w')
      = (Ĥ⁻²≅H₁ (Res A)).hom.hom
          ((tateCohomologyCoindIso (Res A) (-2)).hom.hom w').

Proof: `homologyCoindIso_hom` rewrites the bar side into the
`indIso`/`groupHomology.map` normal form of the landed two-class coincidence
`tateShapiro_indIso_twoClass_coincidence_deg_one`, which closes the goal. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13), foundations:tate-def (Def. 1.11)
theorem homologyCoindIso_eq_tateShapiro_completeStandard_deg_one
    (w' : _root_.tateCohomology (Rep.coind K.subtype (Rep.res K.subtype A)) (-2)) :
    (homologyCoindIso A K 1).hom.hom
        ((tateCohomologyIsoGroupHomology
            (Rep.coind K.subtype (Rep.res K.subtype A)) (-2) 1 (by norm_num)).hom.hom w')
      = (tateCohomologyIsoGroupHomology (Rep.res K.subtype A) (-2) 1 (by norm_num)).hom.hom
          ((tateCohomologyCoindIso (Rep.res K.subtype A) (-2)).hom.hom w') := by
  -- `homologyCoindIso_hom` unfolds `(homologyCoindIso A K 1).hom` into
  -- `groupHomology.map (id G) (indCoindIso).inv 1 ≫ (indIso K (Res A) 1).hom`,
  -- so the bar side of the goal becomes exactly the LHS of the two-class
  -- coincidence.  The reshape from the composite `.hom.hom` application to the
  -- `(indIso).hom (map … (…))` form of the coincidence is a `rfl`.
  have hbar :
      (homologyCoindIso A K 1).hom.hom
          ((tateCohomologyIsoGroupHomology
              (Rep.coind K.subtype (Rep.res K.subtype A)) (-2) 1 (by norm_num)).hom.hom w')
        = (groupHomology.indIso K (Rep.res K.subtype A) 1).hom
            (groupHomology.map (MonoidHom.id G)
              (Rep.indCoindIso (Rep.res K.subtype A)).inv 1
              ((tateCohomologyIsoGroupHomology
                  (Rep.coind K.subtype (Rep.res K.subtype A)) (-2) 1
                    (by norm_num)).hom.hom w')) := by
    rw [homologyCoindIso_hom]
    rfl
  rw [hbar]
  exact tateShapiro_indIso_twoClass_coincidence_deg_one A K w'

end ContinuousCohomology
