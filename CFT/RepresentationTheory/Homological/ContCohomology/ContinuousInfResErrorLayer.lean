/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResDiagram


/-!
# The error-term layer functor `V ↦ Hⁿ(U/V, A^V)` as a residual `G/U`-representation

For an open normal `U ⊴ G` and a `G`-representation `A`, the finite-layer
inflation–restriction diagram of `foundations:inf-res` (Prop. 1.29) has a right
term `Hⁿ(U/V, A^V)` carrying the residual `(G/V)/(U/V)`-conjugation action
(`TateCohomology.conjQuotientRepresentation`).  The existing `layerInfResRight`
functor (`ContinuousInfResDiagram.lean`) records only the *invariants* of that
action (the `p = 0` term of the outer `Hᵖ(G/U, −)`); this module records the
**full residual representation**, transported along Noether's third isomorphism
`(G/V)/(U/V) ≅ G/U` (`QuotientGroup.quotientQuotientEquivQuotient`, valid for
`V ≤ U`) into a genuine `Rep k (G ⧸ U)`.

This is the object against which the finite-error colimit-vanishing lemma
`triviality-2-3-1-1-1-3-1-1-1-3-1-1-2-1-3`
(`IsZero (colim_V Hᵖ(G/U, Hⁿ(U/V, A^V)))`) is to be stated.

## Main definitions

* `ContinuousCohomology.errorLayerObj A U n V` — the residual `G/U`-rep on the
  layer value `Hⁿ(U/V, A^V)` at a layer `V ≤ U`.
* `ContinuousCohomology.errorLayer A U n : LayerInfResIndexCat U ⥤ Rep k (G ⧸ U)`
  — the layer functor, with the abstract layer inflations `layerInfResRawInfl`
  (now `G/U`-equivariant) as transition maps.
* `ContinuousCohomology.errorH1Layer A U := errorLayer A U 1` — the degree-1
  error-term functor requested by the parent task.

The equivariance of the transition maps is the change-of-group naturality
`layerInfResRawInfl_conjEndo_naturality` already proved in
`ContinuousInfResDiagram.lean`.

The filtered-colimit identification of `colim_V errorLayer A U 1` with the
residual-`G/U` representation `uSideColimConjRepresentation A U 1` on
`colim_V Hⁿ(U/V, A^V) ≅ H¹_cont(↥U, res A)` is the follow-up (part 2 of the
parent task) and is *not* carried out here.
-/

@[expose] public section

open CategoryTheory

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
variable (A : Rep.{u, u, u} k G) (U : OpenNormalSubgroup G) (n : ℕ)

/-- **The residual `G/U`-representation on the layer value `Hⁿ(U/V, A^V)`.**  The
`(G/V)/(U/V)`-conjugation representation `conjQuotientRepresentation (Rep.quotientToInvariants A V)
(U/V) n` (`foundations:conj`, Prop. 1.18) transported along Noether's third
isomorphism `(G/V)/(U/V) ≅ G/U` (`QuotientGroup.quotientQuotientEquivQuotient`,
valid because `V ≤ U`) — i.e. its precomposition with the inverse group iso.
This is the full residual representation whose invariants are the value of
`layerInfResRight`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) / foundations:conj (Prop. 1.18)
@[implicit_reducible]
noncomputable def errorLayerObj (V : LayerInfResIndexCat U) :
    Rep.{u, u, u} k (G ⧸ (U : Subgroup G)) :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  Rep.of
    ((TateCohomology.conjQuotientRepresentation
        (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
        (layerImgQuot U (V.obj.unop : Subgroup G)) n).comp
      (QuotientGroup.quotientQuotientEquivQuotient (V.obj.unop : Subgroup G)
        (U : Subgroup G)
        (show (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) from V.property)).symm.toMonoidHom)

/-- Underlying representation of `errorLayerObj` at a coset `⟦σ⟧ ∈ G/U`: it is the
`(G/V)/(U/V)`-conjugation endomorphism `σ_*` at the doubly-projected coset
`⟦⟦σ⟧⟧`, i.e. `conjEndo (Rep.quotientToInvariants A V) (U/V) ⟦σ⟧ n`.  This unfolds the transport
along Noether's iso using `quotientQuotientEquivQuotientAux_mk_mk`. -/
theorem errorLayerObj_ρ_apply (V : LayerInfResIndexCat U) (σ : G)
    (x : (errorLayerObj A U n V)) :
    (errorLayerObj A U n V).ρ (σ : G ⧸ (U : Subgroup G)) x
      = haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
        (TateCohomology.conjEndo (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
          (layerImgQuot U (V.obj.unop : Subgroup G)) (σ : G ⧸ (V.obj.unop : Subgroup G)) n).hom
          x := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  set h : (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) := V.property with hh
  -- `(errorLayerObj …).ρ ⟦σ⟧ x = conjQuotientRepresentation … (e.symm ⟦σ⟧) x`
  change (TateCohomology.conjQuotientRepresentation
      (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
        (layerImgQuot U (V.obj.unop : Subgroup G)) n)
      ((QuotientGroup.quotientQuotientEquivQuotient (V.obj.unop : Subgroup G)
        (U : Subgroup G) h).symm (σ : G ⧸ (U : Subgroup G))) x = _
  have hsymm : (QuotientGroup.quotientQuotientEquivQuotient (V.obj.unop : Subgroup G)
        (U : Subgroup G) h).symm (σ : G ⧸ (U : Subgroup G))
      = (((σ : G ⧸ (V.obj.unop : Subgroup G)) :
          (G ⧸ (V.obj.unop : Subgroup G)) ⧸ layerImgQuot U (V.obj.unop : Subgroup G))) := by
    rw [MulEquiv.symm_apply_eq]
    exact (QuotientGroup.quotientQuotientEquivQuotientAux_mk_mk (V.obj.unop : Subgroup G)
      (U : Subgroup G) h σ).symm
  rw [hsymm, TateCohomology.conjQuotientRepresentation_mk]

/-- The abstract layer inflation `layerInfResRawInfl` **intertwines** the residual
`G/U`-conjugation actions of `errorLayerObj`, i.e. it is a morphism of
`G/U`-representations.  This is the change-of-group naturality
`layerInfResRawInfl_conjEndo_naturality` read off at the coset level. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — inflation is G/U-equivariant
theorem errorLayer_isIntertwining {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (g : G ⧸ (U : Subgroup G)) (v : (errorLayerObj A U n V)) :
    (layerInfResRawInfl A U h n).hom ((errorLayerObj A U n V).ρ g v)
      = (errorLayerObj A U n V').ρ g ((layerInfResRawInfl A U h n).hom v) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  induction g using QuotientGroup.induction_on with
  | _ σ =>
    rw [errorLayerObj_ρ_apply, errorLayerObj_ρ_apply]
    -- reduce to the change-of-group naturality of the raw inflation
    have hmap : QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
        (MonoidHom.id G) (by simpa using h) (σ : G ⧸ (V'.obj.unop : Subgroup G))
        = (σ : G ⧸ (V.obj.unop : Subgroup G)) := by
      simp
    have hnat := congrArg (fun m => (ModuleCat.Hom.hom m) v)
      (layerInfResRawInfl_conjEndo_naturality A U h (σ : G ⧸ (V'.obj.unop : Subgroup G)) n)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hmap] at hnat
    exact hnat.symm

/-- **The transition morphism of the error-term functor**:
`Hⁿ(U/V, A^V) ⟶ Hⁿ(U/V', A^{V'})` for `V' ≤ V ≤ U`, the abstract layer inflation
`layerInfResRawInfl A U h n` promoted to a morphism of residual `G/U`-representations
via `errorLayer_isIntertwining`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — error-term transition map
@[implicit_reducible]
noncomputable def errorLayerMap {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    errorLayerObj A U n V ⟶ errorLayerObj A U n V' :=
  Rep.ofHom
    (LinearMap.intertwiningMap_of_isIntertwiningMap
      _ _ (layerInfResRawInfl A U h n).hom
      (errorLayer_isIntertwining A U n h))

@[simp]
theorem errorLayerMap_hom {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) (x : (errorLayerObj A U n V)) :
    (errorLayerMap A U n h).hom x = (layerInfResRawInfl A U h n).hom x :=
  rfl

/-- Identity law for the error-term transition map. -/
theorem errorLayerMap_refl {V : LayerInfResIndexCat U} :
    errorLayerMap A U n (le_refl (V.obj.unop : Subgroup G)) = 𝟙 _ := by
  refine Rep.hom_ext ?_
  ext x
  change (layerInfResRawInfl A U (le_refl (V.obj.unop : Subgroup G)) n).hom x = x
  rw [layerInfResRawInfl_refl]
  rfl

/-- Composition law for the error-term transition map (transitivity for
`W ≤ V' ≤ V`). -/
theorem errorLayerMap_comp {V V' W : LayerInfResIndexCat U}
    (h₁ : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (h₂ : (W.obj.unop : Subgroup G) ≤ (V'.obj.unop : Subgroup G)) :
    errorLayerMap A U n h₁ ≫ errorLayerMap A U n h₂
      = errorLayerMap A U n (h₂.trans h₁) := by
  refine Rep.hom_ext ?_
  ext x
  change (layerInfResRawInfl A U h₂ n).hom ((layerInfResRawInfl A U h₁ n).hom x)
      = (layerInfResRawInfl A U (h₂.trans h₁) n).hom x
  have hraw := congrArg (fun m => (ModuleCat.Hom.hom m) x)
    (layerInfResRawInfl_comp A U h₁ h₂ n)
  exact hraw

/-- **The error-term layer functor** `V ↦ Hⁿ(U/V, A^V)` valued in residual
`G/U`-representations, with the `G/U`-equivariant abstract layer inflations
`errorLayerMap` as transition maps.  This is the full-representation analogue of
`layerInfResRight` (which records only the invariants term).

`@[implicit_reducible]`: a transparent wrapper — a `Functor.mk` of the known `errorLayerObj` /
`errorLayerMap`, the functor laws being `Prop` fields. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — error-term layer functor
@[implicit_reducible]
noncomputable def errorLayer :
    LayerInfResIndexCat U ⥤ Rep.{u, u, u} k (G ⧸ (U : Subgroup G)) where
  obj V := errorLayerObj A U n V
  map {P Q} f := errorLayerMap A U n
    (show (Q.obj.unop : Subgroup G) ≤ P.obj.unop from
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)
  map_id _ := errorLayerMap_refl A U n
  map_comp _ _ := (errorLayerMap_comp A U n _ _).symm

@[simp]
theorem errorLayer_obj (V : LayerInfResIndexCat U) :
    (errorLayer A U n).obj V = errorLayerObj A U n V :=
  rfl

/-- **The degree-1 error-term functor** requested by the parent task:
`V ↦ H¹(U/V, A^V)` as a residual `G/U`-representation. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — degree-1 error term functor
noncomputable abbrev errorH1Layer :
    LayerInfResIndexCat U ⥤ Rep.{u, u, u} k (G ⧸ (U : Subgroup G)) :=
  errorLayer A U 1

end ContinuousCohomology
