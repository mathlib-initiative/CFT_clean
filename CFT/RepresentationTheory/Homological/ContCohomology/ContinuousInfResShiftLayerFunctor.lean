/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResDimShiftSES


/-!
# The finite-shift layer coefficient/cohomology functor `V ↦ Hⁿ(G ⧸ V, shiftUp (A^V))`

This module builds, over the finite-layer index category `LayerInfResIndexCat U`,
the **finite-shift layer cohomology functor**

  `V ↦ Hⁿ(G ⧸ V, shiftUp (A^V)) = groupCohomology (TateCohomology.shiftUp
     (Rep.quotientToInvariants A V)) n`.

It is the RHS functor of the target natural isomorphism of task
`triviality-…-4-3-2` (step 1): the object value is *exactly* the object that
appears on the RHS of `contShiftUpFiniteLayerMatchIso`
(`ContinuousInfResContShiftLayerDelta.lean`), namely the whole-quotient
cohomology `Hⁿ(G ⧸ V, shiftUp (A^V))` (see `layerInfResShiftMidObj_eq`).

The transition maps are the **finite-shift analog of the inflation**: for open
normal `V' ≤ V ≤ U`, the change-of-group `groupCohomology.map` along the
whole-quotient projection `p : G ⧸ V' ↠ G ⧸ V`
(`QuotientGroup.map V' V (MonoidHom.id G)`) of the *descended shifted coefficient
morphism* `shiftUp (A^V) → Rep.res p (shiftUp (A^{V'}))`.  This mirrors, at the
whole-quotient `G ⧸ V` level, the double-quotient SES-(b) coefficient morphism
`layerInfResSESbShiftCoeffIncl` (`ContinuousInfResDimShiftSES.lean`), and the
plain finite-layer inflation `inflationMap` / `finiteLayerSystem`
(`FiniteLayers.lean`).

## Main definitions

* `ContinuousCohomology.layerInfResShiftCoeffIncl` — the whole-quotient
  descended shifted coefficient `Rep`-morphism
  `Rep.res (QuotientGroup.map V' V id) (shiftUp (A^V)) ⟶ shiftUp (A^{V'})`, built
  from the raw shifted change-of-group map `layerInfResSESbX2RawFull` (its
  equivariance the whole-quotient descent `layerInfResSESbX2RawFull_equivariant`).
* `ContinuousCohomology.layerInfResShiftInflMap` — the finite-shift inflation
  `Hⁿ(G ⧸ V, shiftUp (A^V)) ⟶ Hⁿ(G ⧸ V', shiftUp (A^{V'}))`
  (`groupCohomology.map` of the above), with functoriality laws
  `layerInfResShiftInflMap_refl` / `layerInfResShiftInflMap_comp`.
* `ContinuousCohomology.layerInfResShiftMid` — the assembled functor
  `LayerInfResIndexCat U ⥤ ModuleCat k`, `V ↦ Hⁿ(G ⧸ V, shiftUp (A^V))`.

## Faithfulness

No new hypotheses on `A`; the object value is verbatim `groupCohomology (shiftUp
(Rep.quotientToInvariants A V)) n` (`layerInfResShiftMidObj_eq`), the same object threaded by
`contShiftUpFiniteLayerMatchIso`.  The universe-pinned reducible abbreviation
`layerInfResShiftFixed A V` is definitionally `TateCohomology.shiftUp (fixedRep
A V)`; it exists only to force the shifted-cokernel module universe to `u`
(matching the `Rep.{u}` convention of `contShiftUpFiniteLayerMatchIso`), so that
`groupCohomology.map` — a genuine *change-of-group* map — elaborates without a
stuck `max ?u ?u =?= u` universe metavariable.
-/

@[expose] public section

open CategoryTheory
open TateCohomology (ind ind_ρ_apply)

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
variable (A : Rep.{u} k G) (n : ℕ) (U : OpenNormalSubgroup G)

/-- **Universe-pinned shifted layer coefficient** `shiftUp (A^V)` as a
`Rep.{u} k (G ⧸ V)`.  A `@[reducible]` abbreviation, definitionally equal to
`TateCohomology.shiftUp (Rep.quotientToInvariants A V)`; its sole purpose is to pin the
shifted-cokernel module universe to `u` (the `Rep.{u}` convention used by
`contShiftUpFiniteLayerMatchIso`), which is what lets the change-of-group
`groupCohomology.map` below elaborate. -/
-- blueprint.tex foundations:dim-shift — shifted layer coefficient A₁^V = shiftUp (A^V)
noncomputable abbrev layerInfResShiftFixed (V : Subgroup G) [V.Normal] : Rep.{u} k (G ⧸ V) :=
  TateCohomology.shiftUp (Rep.quotientToInvariants A V)

/-! ## The whole-quotient descent of the shifted change-of-group map -/

omit [TopologicalSpace G] in
/-- **Whole-quotient equivariance of the raw shifted change-of-group map**: for
`V' ≤ V` (normal) and every `g : G ⧸ V'`, the raw shifted change-of-group map
`layerInfResSESbX2RawFull` intertwines the two `shiftUp`-actions along the
quotient projection `p = QuotientGroup.map V' V id : G ⧸ V' → G ⧸ V`.  This is
the descent (through the module-level cokernel projections `proj_V` / `proj_{V'}`,
via the characterising square `layerInfResSESbX2RawFull_fac` and the projection
equivariance `layerInfResShiftUpProj_comm`) of the whole-quotient coinduced
equivariance `layerInfResSESaX2Raw_equivariant`.  Unlike the tower version
`layerInfResSESbX2RawFull_intertwine` (stated for `u' ∈ U/V'` in the double
quotient), this is the *whole-group* `G ⧸ V'` equivariance consumed by
`groupCohomology.map` along the projection. -/
-- blueprint.tex foundations:dim-shift; foundations:inf-res (Prop. 1.29)
theorem layerInfResSESbX2RawFull_equivariant {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) (g : G ⧸ V') (y : (layerInfResShiftFixed A V).V) :
    layerInfResSESbX2RawFull A h
        ((layerInfResShiftFixed A V).ρ
          (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h) g) y)
      = (layerInfResShiftFixed A V').ρ g
          (layerInfResSESbX2RawFull A h y) := by
  obtain ⟨p, rfl⟩ := layerInfResShiftUpProj_surjective A V y
  rw [← layerInfResShiftUpProj_comm, layerInfResSESbX2RawFull_fac,
    layerInfResSESaX2Raw_equivariant, layerInfResShiftUpProj_comm,
    layerInfResSESbX2RawFull_fac]

/-- **The whole-quotient descended shifted coefficient morphism** `φ`
`shiftUp (A^V) ⟶ Rep.res p (shiftUp (A^{V'}))` for `V' ≤ V` (normal), where
`p = QuotientGroup.map V' V id : G ⧸ V' → G ⧸ V`: the raw shifted change-of-group
map `layerInfResSESbX2RawFull` as a `Rep`-morphism over `p`, its equivariance the
whole-quotient descent `layerInfResSESbX2RawFull_equivariant`.  This is the
whole-quotient analog of the double-quotient SES-(b) coefficient morphism
`layerInfResSESbShiftCoeffIncl`, and the shifted analog of the finite-layer
coefficient inclusion `fixedIncl` (`FiniteLayers.lean`); it is the honest
coefficient consumed by `groupCohomology.map`. -/
-- blueprint.tex foundations:dim-shift; foundations:inf-res (Prop. 1.29)
-- shifted coefficient morphism (whole quotient)
noncomputable def layerInfResShiftCoeffIncl {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) :
    Rep.res (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))
        (layerInfResShiftFixed A V) ⟶
      layerInfResShiftFixed A V' :=
  Rep.ofHom ⟨layerInfResSESbX2RawFull A h, fun g => by
    ext y
    exact layerInfResSESbX2RawFull_equivariant A h g y⟩

omit [TopologicalSpace G] in
@[simp]
theorem layerInfResShiftCoeffIncl_hom_toLinearMap {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) :
    (layerInfResShiftCoeffIncl A h).hom.toLinearMap = layerInfResSESbX2RawFull A h :=
  rfl

/-! ## The finite-shift inflation on cohomology -/

/-- **The finite-shift inflation** `Hⁿ(G ⧸ V, shiftUp (A^V)) ⟶
Hⁿ(G ⧸ V', shiftUp (A^{V'}))` for `V' ≤ V` (both normal): the shifted analog of
`inflationMap`, i.e. the `groupCohomology` functoriality map along the compatible
pair `(p, φ)` with `p = QuotientGroup.map V' V id : G ⧸ V' → G ⧸ V` the quotient
projection and `φ = layerInfResShiftCoeffIncl A h` the descended shifted
coefficient morphism.  These are the transition maps of the finite-shift layer
cohomology functor `layerInfResShiftMid`. -/
-- blueprint.tex foundations:dim-shift; foundations:inf-res (Prop. 1.29) — finite-shift inflation
noncomputable def layerInfResShiftInflMap {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) (n : ℕ) :
    groupCohomology (layerInfResShiftFixed A V) n ⟶
      groupCohomology (layerInfResShiftFixed A V') n :=
  groupCohomology.map (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))
    (layerInfResShiftCoeffIncl A h) n

omit [TopologicalSpace G] in
/-- Identity law of the finite-shift inflation: for `V' = V` the projection is
`MonoidHom.id` and the coefficient morphism reduces to `𝟙`
(`layerInfResSESbX2RawFull_refl`), so `groupCohomology.map_id` applies via
`groupCohomology.map_congr`.  Mirrors `inflationMap_refl`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResShiftInflMap_refl {V : Subgroup G} [V.Normal] (n : ℕ) :
    layerInfResShiftInflMap A (le_refl V) n = 𝟙 _ := by
  have hf : QuotientGroup.map V V (MonoidHom.id G) (by simp) = MonoidHom.id (G ⧸ V) := by
    ext g; rfl
  rw [layerInfResShiftInflMap]
  refine Eq.trans (groupCohomology.map_congr
      (f := QuotientGroup.map V V (MonoidHom.id G) (by simp)) (g := MonoidHom.id (G ⧸ V))
      (φ := layerInfResShiftCoeffIncl A (le_refl V))
      (ψ := 𝟙 (layerInfResShiftFixed A V)) hf ?_ n)
    (groupCohomology.map_id (B := layerInfResShiftFixed A V) n)
  rw [layerInfResShiftCoeffIncl_hom_toLinearMap, layerInfResSESbX2RawFull_refl]
  rfl

omit [TopologicalSpace G] in
/-- Composition law of the finite-shift inflation (transitivity for `W ≤ V' ≤ V`):
`groupCohomology.map_comp` collapses the composite along the composed compatible
pair, whose group hom composition is the projection-tower identity and whose
coefficient composition is `layerInfResSESbX2RawFull_comp`, bridged by
`groupCohomology.map_congr`.  Mirrors `inflationMap_comp`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResShiftInflMap_comp {W V' V : Subgroup G} [W.Normal] [V'.Normal] [V.Normal]
    (h₁ : V' ≤ V) (h₂ : W ≤ V') (n : ℕ) :
    layerInfResShiftInflMap A h₁ n ≫ layerInfResShiftInflMap A h₂ n
      = layerInfResShiftInflMap A (h₂.trans h₁) n := by
  have hf : (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h₁)).comp
      (QuotientGroup.map W V' (MonoidHom.id G) (by simpa using h₂))
      = QuotientGroup.map W V (MonoidHom.id G) (by simpa using h₂.trans h₁) := by
    ext g; rfl
  have hcomp := groupCohomology.map_comp
    (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h₁))
    (QuotientGroup.map W V' (MonoidHom.id G) (by simpa using h₂))
    (layerInfResShiftCoeffIncl A h₁) (layerInfResShiftCoeffIncl A h₂) n
  rw [layerInfResShiftInflMap, layerInfResShiftInflMap, layerInfResShiftInflMap]
  refine hcomp.symm.trans ?_
  refine groupCohomology.map_congr hf ?_ n
  rw [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap,
    layerInfResShiftCoeffIncl_hom_toLinearMap, layerInfResShiftCoeffIncl_hom_toLinearMap,
    layerInfResShiftCoeffIncl_hom_toLinearMap, layerInfResSESbX2RawFull_comp A h₁ h₂]

/-! ## The finite-shift layer cohomology functor over `LayerInfResIndexCat U` -/

/-- The **object value** of the finite-shift layer cohomology functor at a layer
`V ≤ U`: `Hⁿ(G ⧸ V, shiftUp (A^V)) = groupCohomology (shiftUp (Rep.quotientToInvariants A V)) n`,
the whole-quotient cohomology of the shifted coefficient — verbatim the object on
the RHS of `contShiftUpFiniteLayerMatchIso` (see `layerInfResShiftMidObj_eq`). -/
-- blueprint.tex foundations:dim-shift; foundations:inf-res (Prop. 1.29) — finite-shift layer object
@[implicit_reducible]
noncomputable def layerInfResShiftMidObj (V : LayerInfResIndexCat U) : ModuleCat.{u} k :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  groupCohomology (layerInfResShiftFixed A (V.obj.unop : Subgroup G)) n

/-- Faithfulness of the finite-shift layer object value: it is *definitionally*
the whole-quotient cohomology `Hⁿ(G ⧸ V, shiftUp (A^V))` of the shifted
coefficient — the same object appearing on the RHS of
`contShiftUpFiniteLayerMatchIso`. -/
-- blueprint.tex foundations:dim-shift — object value is exactly Hⁿ(G ⧸ V, shiftUp (A^V))
theorem layerInfResShiftMidObj_eq (V : LayerInfResIndexCat U) :
    layerInfResShiftMidObj A n U V
      = haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
        groupCohomology
          (TateCohomology.shiftUp (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)) :
            Rep.{u} k (G ⧸ (V.obj.unop : Subgroup G))) n :=
  rfl

/-- The **transition map** of the finite-shift layer cohomology functor for
`V' ≤ V ≤ U`: the finite-shift inflation `layerInfResShiftInflMap`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — finite-shift layer transition
noncomputable def layerInfResShiftMidMap {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    layerInfResShiftMidObj A n U V ⟶ layerInfResShiftMidObj A n U V' :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  layerInfResShiftInflMap A h n

theorem layerInfResShiftMidMap_refl {V : LayerInfResIndexCat U} :
    layerInfResShiftMidMap A n U (le_refl (V.obj.unop : Subgroup G)) = 𝟙 _ := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  exact layerInfResShiftInflMap_refl A n

theorem layerInfResShiftMidMap_comp {V V' W : LayerInfResIndexCat U}
    (h₁ : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (h₂ : (W.obj.unop : Subgroup G) ≤ (V'.obj.unop : Subgroup G)) :
    layerInfResShiftMidMap A n U h₁ ≫ layerInfResShiftMidMap A n U h₂
      = layerInfResShiftMidMap A n U (h₂.trans h₁) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  have : (W.obj.unop : Subgroup G).Normal := W.obj.unop.isNormal'
  exact layerInfResShiftInflMap_comp A h₁ h₂ n

/-- The **finite-shift layer cohomology functor** `V ↦ Hⁿ(G ⧸ V, shiftUp (A^V))`
over `LayerInfResIndexCat U`, with the finite-shift inflations as transition
maps.  This is the RHS functor of the parent's target natural isomorphism (step
1 of `triviality-…-4-3-2`): the object value is *exactly* the object appearing on
the RHS of `contShiftUpFiniteLayerMatchIso`
(`ContinuousInfResContShiftLayerDelta.lean`, see `layerInfResShiftMidObj_eq`).
Mirrors `layerInfResMid` (`V ↦ Hⁿ(G ⧸ V, A^V)`, `ContinuousInfResDiagram.lean`)
and `layerInfResSESaX3Coh` (`ContinuousInfResDimShiftSES.lean`). -/
-- blueprint.tex foundations:dim-shift; foundations:inf-res (Prop. 1.29)
-- finite-shift layer cohomology functor
@[implicit_reducible]
noncomputable def layerInfResShiftMid : LayerInfResIndexCat U ⥤ ModuleCat.{u} k where
  obj V := layerInfResShiftMidObj A n U V
  map {P Q} f := layerInfResShiftMidMap A n U
    (show (Q.obj.unop : Subgroup G) ≤ P.obj.unop from
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)
  map_id _ := layerInfResShiftMidMap_refl A n U
  map_comp _ _ := (layerInfResShiftMidMap_comp A n U _ _).symm

@[simp]
theorem layerInfResShiftMid_obj (V : LayerInfResIndexCat U) :
    (layerInfResShiftMid A n U).obj V = layerInfResShiftMidObj A n U V :=
  rfl

end ContinuousCohomology
