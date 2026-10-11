/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroCoeffAlignmentDegOne

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroDesc

public import CFT.RepresentationTheory.Homological.TateCohomology.TateChangeOfGroup


/-!
# Assembly: degree-1 primary schematic chain identity + two-class coincidence

This module is sub-piece **(c)** — the assembly glue — of the degree-`1`
chain-level Shapiro/duality coefficient alignment (parent
`profinite-cohom-18-2-4-1-1-1-3-1-2-1-3-1-1-4-1`, task
`profinite-cohom-18-2-4-1-1-1-3-1-2-1-3-1-1-4-1-3`).

It composes the two substantive, independently-landed sub-lemmas into the
parent's deliverable; it does **not** re-derive their content:

* sub-piece **(a)**
  `restrictedBar_completeStandardPos_sameClass_deg_one`
  (`HomologyRestrictionShapiroRestrictedResolutionComparisonDegOne.lean`) — the
  degree-`1` restricted-resolution comparison transport (`restrictedBarResolution K`
  presentation → `completeStandardRestrictedPosResolution K` presentation);
* sub-piece **(b)**
  `indCoind_tateComplexCoindHom_coeff_alignment_deg_one`
  (`HomologyRestrictionShapiroCoeffAlignmentDegOne.lean`) — the degree-`1`
  coefficient-iso alignment (bar `indCoindIso`/`groupHomology.indIso` term pushed
  through (a)'s comparison equals the raw Tate coefficient transport
  `tateComplexCoindHomIso ≫ restrictedOpHomDualityDegNegTwo`).

The **primary schematic chain identity**
`primary_schematic_chain_identity_deg_one` couples (a) and (b): the bar-route
class `(groupHomology.indIso K (Res A) 1).hom w` presented over the positive-part
restricted complete standard resolution equals the Tate restricted-duality chain
image `homologyMap (tateComplexCoindHomIso (Res A)).hom (-2) ≫ restrictedOpHomDualityDegNegTwo A K`
applied to `w'`.

The **two-class coincidence** `tateShapiro_indIso_twoClass_coincidence_deg_one`
is its corollary: closing against sibling `-3`
(`tateShapiro_completeStandard_presentation_deg_one_hom`, via
`tateCohomologyCoindIso_hom_factors`) and injectivity of the positive-part
restricted `groupHomologyIso` presentation (`gH_pos`), it shows the two
Shapiro-produced `H₁(K, Res A)` classes agree — the genuine chain-level heart of
the degree-`1` Shapiro resolution-independence kernel.

-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:restr-complete (Lemma 1.19);
-- foundations:tate-def (Def. 1.11)
-/

@[expose] public section

open CategoryTheory TateCohomology

namespace ContinuousCohomology

universe u

-- The statements below enumerate `G` through `Fintype.ofFinite` (the `[Finite G]`-parameterized
-- upstream, e.g. `tateCohomologyIsoGroupHomology`). A named module-local instance replaces
-- `port-source`'s file-level `attribute [local instance] Fintype.ofFinite` (PORT_STANDARD.md
-- rule 1), as in `HomologyRestrictionShapiroCoeffAlignmentDegOne.lean`.
noncomputable local instance instFintypeOfFiniteHRShapiroChainIdDegOne (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
    (A : Rep.{u} k G) (K : Subgroup G) [Finite ↥K]

-- The two Shapiro routes are assembled through `homologyCoindIso`
-- (`HomologyRestriction.lean`), which is defined under `classical`; every
-- `groupHomology.indIso` / `groupHomology.map` / `groupHomologyIso` /
-- `tateCohomologyCoindIso_hom_factors` occurrence below must synthesise the SAME
-- `Classical`-derived `DecidableEq G` / `DecidableEq ↥K` / `DecidableRel (rightRel K)`
-- instances, or the residual defeq checks force a kernel `whnf` of the enormous
-- induced modules and time out.  Stating each theorem under `open Classical in`
-- (rather than carrying `[DecidableEq …]` binders, which would clash with the
-- `classical` instances baked into `homologyCoindIso`/`tateCohomologyCoindIso`)
-- pins every occurrence to the `Classical.propDecidable`-derived instances.
-- (Same device as `homologyRes_eq_map_unit_indIso`, `homologyCoindIso_hom`.)

open Classical in
/-- **Degree-1 primary schematic chain identity (assembly of (a) + (b)).**

Fix `w' : Ĥ⁻²(G, Coind_K^G(Res A))` (`Res A := Rep.res K.subtype A`).  Let

    w := groupHomology.map (MonoidHom.id G) (Rep.indCoindIso (Res A)).inv 1
          ((tateCohomologyIsoGroupHomology (Coind_K^G(Res A)) (-2) 1 _).hom.hom w')

be the bar-side input class in `groupHomology (Rep.ind K.subtype (Res A)) 1`
extracted by `homologyCoindIso_hom`.  Then the bar-resolution `indIso`
chain-Shapiro image, presented over the positive-part restricted complete
standard resolution `completeStandardRestrictedPosResolution K`, coincides with
the Tate restricted-duality chain image
`homologyMap (tateComplexCoindHomIso (Res A)).hom (-2) ≫ restrictedOpHomDualityDegNegTwo A K`
applied to `w'`.

Proof: rewrite `(indIso).hom w` as `(homologyCoindIso A K 1).hom.hom (T w')`
via `homologyCoindIso_hom`; transport that class through the restricted-resolution
comparison of (a) (`restrictedBar_completeStandardPos_sameClass_deg_one`); then close
with the coefficient-iso alignment of (b)
(`indCoind_tateComplexCoindHom_coeff_alignment_deg_one`). -/
-- blueprint.tex foundations:shapiro (Prop. 1.13), foundations:restr-complete (Lemma 1.19)
theorem primary_schematic_chain_identity_deg_one
    (w' : _root_.tateCohomology (Rep.coind K.subtype (Rep.res K.subtype A)) (-2)) :
    (groupHomologyIso (Rep.res K.subtype A) 1
        (completeStandardRestrictedPosResolution (k := k) (G := G) K)).hom.hom
        ((groupHomology.indIso K (Rep.res K.subtype A) 1).hom
          (groupHomology.map (MonoidHom.id G)
            (Rep.indCoindIso (Rep.res K.subtype A)).inv 1
            ((tateCohomologyIsoGroupHomology
                (Rep.coind K.subtype (Rep.res K.subtype A)) (-2) 1 (by norm_num)).hom.hom w')))
      = (restrictedOpHomDualityDegNegTwo A K).hom.hom
          ((HomologicalComplex.homologyMap
              (tateComplexCoindHomIso (Rep.res K.subtype A)).hom (-2)).hom w') := by
  -- The bar `indIso` image of `w` is exactly `(homologyCoindIso A K 1).hom.hom (T w')`.
  have hw :
      (groupHomology.indIso K (Rep.res K.subtype A) 1).hom
          (groupHomology.map (MonoidHom.id G)
            (Rep.indCoindIso (Rep.res K.subtype A)).inv 1
            ((tateCohomologyIsoGroupHomology
                (Rep.coind K.subtype (Rep.res K.subtype A)) (-2) 1 (by norm_num)).hom.hom w'))
        = (homologyCoindIso A K 1).hom.hom
            ((tateCohomologyIsoGroupHomology
                (Rep.coind K.subtype (Rep.res K.subtype A)) (-2) 1 (by norm_num)).hom.hom w') := by
    rw [homologyCoindIso_hom]
    rfl
  rw [hw]
  -- Consume the two landed sub-lemmas as pre-elaborated `have`s (ELABORATION.md
  -- technique 11) so the huge `homologyCoindIso` / coinduced-module terms are
  -- elaborated once each rather than re-unified in a single term-mode chain.
  have ha := restrictedBar_completeStandardPos_sameClass_deg_one A K
      ((homologyCoindIso A K 1).hom.hom
        ((tateCohomologyIsoGroupHomology
            (Rep.coind K.subtype (Rep.res K.subtype A)) (-2) 1 (by norm_num)).hom.hom w'))
  have hb := indCoind_tateComplexCoindHom_coeff_alignment_deg_one A K w'
  -- transport the class from restricted-bar to restricted-complete-standard (a),
  -- then close with the coefficient-iso alignment (b).
  rw [← ha]
  exact hb

open Classical in
-- `Iso.inv_hom_id`/`comp_id` do not fire across the `homologyIsoOp` reshape seam at
-- `instances` transparency for types: the sibling statement's `homologyIsoOp` factor is only
-- well-typed after unfolding `ComplexShape.symm` (`(down ℤ).symm` vs `up ℤ`, Mathlib's).
set_option backward.isDefEq.respectTransparency.types false in
/-- **Degree-1 two-class coincidence (corollary of the primary identity).**

The two `H₁(K, Res A)` classes produced by the two Shapiro routes agree: with
`w` as in `primary_schematic_chain_identity_deg_one`, the bar-resolution
`groupHomology.indIso` image of `w` equals the complete/standard-resolution
Tate-Shapiro identification of `w'`
(`tateCohomologyCoindIso (Res A) (-2)` followed by
`tateCohomologyIsoGroupHomology (Res A) (-2) 1`).

Proof: sibling `-3` `tateShapiro_completeStandard_presentation_deg_one_hom`,
re-expressed through `tateCohomologyCoindIso_hom_factors`, identifies the Tate-Shapiro
composite with `homologyMap (tateComplexCoindHomIso).hom (-2) ≫ restrictedOpHomDualityDegNegTwo
≫ gH_pos.inv`;
the primary identity then cancels `gH_pos.hom` against `gH_pos.inv` via
`ModuleCat.inv_hom_apply`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13), foundations:tate-def (Def. 1.11)
theorem tateShapiro_indIso_twoClass_coincidence_deg_one
    (w' : _root_.tateCohomology (Rep.coind K.subtype (Rep.res K.subtype A)) (-2)) :
    (groupHomology.indIso K (Rep.res K.subtype A) 1).hom
        (groupHomology.map (MonoidHom.id G)
          (Rep.indCoindIso (Rep.res K.subtype A)).inv 1
          ((tateCohomologyIsoGroupHomology
              (Rep.coind K.subtype (Rep.res K.subtype A)) (-2) 1 (by norm_num)).hom.hom w'))
      = (tateCohomologyIsoGroupHomology (Rep.res K.subtype A) (-2) 1 (by norm_num)).hom.hom
          ((tateCohomologyCoindIso (Rep.res K.subtype A) (-2)).hom.hom w') := by
  -- Post-compose sibling -3 with `gH_pos.hom` to cancel the trailing `gH_pos.inv`.
  -- (`gH_pos := groupHomologyIso (Res A) 1 (completeStandardRestrictedPosResolution K)`.)
  -- `hkey` stays a single composed morphism identity; the only associativity used
  -- is the harmless post-composition of `gH_pos.hom` (no reassociation is ever
  -- pushed ACROSS the `homologyIsoOp` `(down ℤ).symm`/`up ℤ` reshape seam, which
  -- `rw`/`simp` cannot cross while keeping the motive type-correct).
  have hkey := congrArg
    (fun m => m ≫ (groupHomologyIso (Rep.res K.subtype A) 1
        (completeStandardRestrictedPosResolution (k := k) (G := G) K)).hom)
    (tateShapiro_completeStandard_presentation_deg_one_hom A K)
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hkey
  -- `hkey` : (homologyMap_coind ≫ homologyIsoOp ≫ homologyMap_std⁻¹ ≫ Ĥ⁻²≅H₁ ≫ gH_pos.hom)
  --          = homologyMap_coind ≫ restrictedOpHomDualityDegNegTwo.
  -- `gH_pos.hom` is injective (it is an iso); it suffices to compare images.
  have hinj : Function.Injective ⇑(groupHomologyIso (Rep.res K.subtype A) 1
      (completeStandardRestrictedPosResolution (k := k) (G := G) K)).hom.hom := by
    intro x y hxy
    have := congrArg ⇑(groupHomologyIso (Rep.res K.subtype A) 1
        (completeStandardRestrictedPosResolution (k := k) (G := G) K)).inv.hom hxy
    simpa only [ModuleCat.inv_hom_apply] using this
  apply hinj
  rw [primary_schematic_chain_identity_deg_one A K w']
  -- Both sides of the goal are `ModuleCat`-defeq to the two sides of `hkey`
  -- applied to `w'`: the RHS uses `tateCohomologyCoindIso.hom = homologyMap_coind
  -- ≫ homologyIsoOp ≫ homologyMap_std⁻¹` (`tateCohomologyCoindIso_hom_factors`, an
  -- `rfl`), so no seam-crossing rewrite is needed — the kernel discharges it by
  -- defeq.
  exact (congrArg (fun m => ModuleCat.Hom.hom m w') hkey).symm

end ContinuousCohomology
