/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResRecSESGeneric

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResErrorLayer

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResUSideColimitConj

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResErrorLayerColim


/-!
# Coefficient-generic error-term layer functor `V ↦ Hⁿ(U/V, Φ V)`

For an open normal `U ⊴ G` and a per-layer coefficient system
`sys : LayerKerInfCoeffSystem U` (`ContinuousInfResRecSESGeneric.lean`), this
module builds the **coefficient-generic** analogue of the error-term layer
functor `errorLayer`/`errorH1Layer` from `ContinuousInfResErrorLayer.lean`.

The `A`-hard-wired assembly there uses `fixedRep A V` at each layer `V ≤ U` and
the concrete fixed-submodule inclusion `fixedIncl h : A^V ↪ A^{V'}` as the
coefficient-change map.  Here we replace `fixedRep A V` by `sys.Φ V` and
`fixedIncl h` by the abstract change morphism `sys.ι h`, obtaining a residual
`G/U`-representation error-term functor generic in the coefficient system.  The
recursion step `isZero_colimit_layerKerInfRight_succ` iterates the layer SES at
the shifted coefficient `shiftUp (A^V)`, which is *not* of the ambient form
`B^V`; the generic error-layer functor is the object against which the
finite-error colimit-vanishing lemma is to be stated for such per-layer
coefficients.

## Main definitions

* `layerInfResRawInflΦ sys h n` — the generic raw layer inflation
  `Hⁿ(U/V, Φ V) ⟶ Hⁿ(U/V', Φ V')`, built from the layer-group tower map
  `layerInfResRangeMap U h` and the generic coefficient inclusion `coeffInclΦ`.
* `errorLayerObjΦ sys U n V` — the residual `G/U`-rep on `Hⁿ(U/V, Φ V)`.
* `errorLayerΦ sys U n : LayerInfResIndexCat U ⥤ Rep k (G ⧸ U)`
  and `errorH1LayerΦ sys U := errorLayerΦ sys U 1`.

## Faithfulness

Reuses `conjEndo`/`conjQuotientRepresentation`, `layerInfResRangeMap`,
`layerImgQuot`, `layerInfResRawInfl_conjEndo_naturality` skeleton and the
abstract raw-inflation machinery; the only new coefficient input is `sys.ι h`,
whose equivariance (`sys.ι h` being a `Rep k (G⧸V')`-morphism) supplies the
coefficient part of the conjugation-naturality that was `rfl` (a submodule
inclusion) in the `A`-hard-wired case.
-/

@[expose] public section

open CategoryTheory

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
variable (U : OpenNormalSubgroup G) (n : ℕ)

/-- **The generic coefficient inclusion** `Rep.res (U/V' →* U/V) (Φ V|_{U/V}) ⟶ Φ V'|_{U/V'}`
for `V' ≤ V ≤ U`, the analogue of `layerInfResCoeffIncl` for the coefficient
system `sys`.  Built from `sys.ι h` by restricting along the subtype inclusion
`(layerImgQuot U V').subtype : U/V' →* G/V'`; the domain reconciliation
`subtype_V ∘ layerInfResRangeMap U h = (QuotientGroup.map V' V id) ∘ subtype_V'`
holds definitionally (from `MonoidHom.codRestrict`), so the two `Rep.res`
objects agree and no transport is needed.

`@[implicit_reducible]`: a transparent wrapper — the `Rep.resFunctor` image of the known
change morphism `sys.ι h`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — generic coefficient inclusion
@[implicit_reducible]
noncomputable def coeffInclΦ (sys : LayerKerInfCoeffSystem (k := k) U)
    {V' V : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    Rep.res (layerInfResRangeMap U h)
        (Rep.res (layerImgQuot U (V.obj.unop : Subgroup G)).subtype (sys.Φ V)) ⟶
      Rep.res (layerImgQuot U (V'.obj.unop : Subgroup G)).subtype (sys.Φ V') :=
  haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  (Rep.resFunctor (layerImgQuot U (V'.obj.unop : Subgroup G)).subtype).map (sys.ι h)

@[simp]
theorem coeffInclΦ_hom_toLinearMap (sys : LayerKerInfCoeffSystem (k := k) U)
    {V' V : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    (coeffInclΦ U sys h).hom.toLinearMap = (sys.ι h).hom.toLinearMap :=
  rfl

/-- **The generic raw (non-restricted) layer inflation**
`Hⁿ(U/V, Φ V) ⟶ Hⁿ(U/V', Φ V')` for `V' ≤ V`, via `groupCohomology.map` applied
to `layerInfResRangeMap U h` and the generic coefficient inclusion `coeffInclΦ`.
Analogue of `layerInfResRawInfl`.

`@[implicit_reducible]`: a transparent wrapper — `groupCohomology.map` of the known tower map
`layerInfResRangeMap U h` and coefficient inclusion `coeffInclΦ U sys h`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — generic raw layer inflation
@[implicit_reducible]
noncomputable def layerInfResRawInflΦ (sys : LayerKerInfCoeffSystem (k := k) U)
    {V' V : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) (n : ℕ) :
    haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    groupCohomology (Rep.res (layerImgQuot U (V.obj.unop : Subgroup G)).subtype (sys.Φ V)) n ⟶
      groupCohomology (Rep.res (layerImgQuot U (V'.obj.unop : Subgroup G)).subtype (sys.Φ V')) n :=
  haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  groupCohomology.map (layerInfResRangeMap U h) (coeffInclΦ U sys h) n

/-- Identity law for the generic raw layer inflation. -/
theorem layerInfResRawInflΦ_refl (sys : LayerKerInfCoeffSystem (k := k) U)
    {V : LayerInfResIndexCat U} (n : ℕ) :
    layerInfResRawInflΦ U sys (le_refl (V.obj.unop : Subgroup G)) n = 𝟙 _ := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  rw [layerInfResRawInflΦ]
  refine Eq.trans (groupCohomology.map_congr (layerInfResRangeMap_refl U) ?_ n)
    (groupCohomology.map_id
      (B := Rep.res (layerImgQuot U (V.obj.unop : Subgroup G)).subtype (sys.Φ V)) (n := n))
  rw [coeffInclΦ_hom_toLinearMap, sys.ι_id V]
  rfl

/-- Composition law for the generic raw layer inflation (transitivity for
`W ≤ V' ≤ V`). -/
theorem layerInfResRawInflΦ_comp (sys : LayerKerInfCoeffSystem (k := k) U)
    {W V' V : LayerInfResIndexCat U}
    (h₁ : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (h₂ : (W.obj.unop : Subgroup G) ≤ (V'.obj.unop : Subgroup G)) (n : ℕ) :
    layerInfResRawInflΦ U sys h₁ n ≫ layerInfResRawInflΦ U sys h₂ n
      = layerInfResRawInflΦ U sys (h₂.trans h₁) n := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  have : (W.obj.unop : Subgroup G).Normal := W.obj.unop.isNormal'
  have hcomp := groupCohomology.map_comp
    (A := Rep.res (layerImgQuot U (V.obj.unop : Subgroup G)).subtype (sys.Φ V))
    (B := Rep.res (layerImgQuot U (V'.obj.unop : Subgroup G)).subtype (sys.Φ V'))
    (C := Rep.res (layerImgQuot U (W.obj.unop : Subgroup G)).subtype (sys.Φ W))
    (layerInfResRangeMap U h₁) (layerInfResRangeMap U h₂)
    (coeffInclΦ U sys h₁) (coeffInclΦ U sys h₂) n
  rw [layerInfResRawInflΦ, layerInfResRawInflΦ, layerInfResRawInflΦ]
  refine hcomp.symm.trans ?_
  refine groupCohomology.map_congr (layerInfResRangeMap_comp U h₁ h₂) ?_ n
  -- underlying linear map: `(resFunctor _).map (ι h₁) ≫ ι h₂` equals `ι (h₂.trans h₁)`
  rw [coeffInclΦ_hom_toLinearMap]
  have := sys.ι_comp h₁ h₂
  -- LHS underlying map of the composite `(resFunctor …).map (coeffInclΦ h₁) ≫ coeffInclΦ h₂`
  simpa using this

-- Long proof (44 lines with signature; ≈28 tactic lines). Three questions (PORT_STANDARD rule 7):
-- the length is necessary and mirrors `layerInfResRawInfl_conjEndo_naturality`
-- (`ContinuousInfResDiagram.lean`, which answers the same questions): turn the two `eqToHom`
-- transports inside `conjEndo` into `groupCohomology.map`s, merge four composites, discharge one
-- group-hom and one coefficient comparison. No lemma to extract (the group-hom side is
-- `layerInfResRangeMap_coe`, the coefficient side is `sys.ι h`'s intertwining), no construction at
-- fault; not circular (only `groupCohomology.map_comp` / `map_congr`).
/-- **Conjugation-naturality of the generic raw layer inflation** (the
mathematical content: inflation is `G/U`-equivariant), mirroring
`layerInfResRawInfl_conjEndo_naturality`.  The group-hom part is identical; the
coefficient part, which was `rfl` (submodule inclusion) in the `A`-hard-wired
case, is here supplied by `sys.ι h` being a `Rep k (G⧸V')`-morphism. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — generic conj-naturality of inflation
theorem layerInfResRawInflΦ_conjEndo_naturality (sys : LayerKerInfCoeffSystem (k := k) U)
    {V' V : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (σ' : G ⧸ (V'.obj.unop : Subgroup G)) (n : ℕ) :
    haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    layerInfResRawInflΦ U sys h n ≫
        TateCohomology.conjEndo (sys.Φ V') (layerImgQuot U (V'.obj.unop : Subgroup G)) σ' n
      = TateCohomology.conjEndo (sys.Φ V) (layerImgQuot U (V.obj.unop : Subgroup G))
            (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
              (MonoidHom.id G) (by simpa using h) σ') n
          ≫ layerInfResRawInflΦ U sys h n := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  induction σ' using QuotientGroup.induction_on with
  | _ g =>
  rw [TateCohomology.conjEndo, TateCohomology.conjEndo, layerInfResRawInflΦ,
    ← TateCohomology.map_inclusion_eqToHom
        (TateCohomology.conjSubgroup_eq_self (layerImgQuot U (V'.obj.unop : Subgroup G))
          (g : G ⧸ (V'.obj.unop : Subgroup G))).symm
        (sys.Φ V') n,
    ← TateCohomology.map_inclusion_eqToHom
        (TateCohomology.conjSubgroup_eq_self (layerImgQuot U (V.obj.unop : Subgroup G))
          (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
            (MonoidHom.id G) (by simpa using h) (g : G ⧸ (V'.obj.unop : Subgroup G)))).symm
        (sys.Φ V) n]
  change groupCohomology.map _ _ n ≫ groupCohomology.map _ _ n ≫ groupCohomology.map _ _ n
      = (groupCohomology.map _ _ n ≫ groupCohomology.map _ _ n) ≫ groupCohomology.map _ _ n
  rw [← groupCohomology.map_comp, ← groupCohomology.map_comp,
    ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ n
  · -- group-hom equality (identical to the `A`-hard-wired case)
    ext τ
    simp only [MonoidHom.comp_apply, layerInfResRangeMap_coe,
      TateCohomology.coe_conjHom_apply, Subgroup.coe_inclusion]
    simp only [map_mul, map_inv]
  · -- coefficient equality: `sys.ι h`'s equivariance (the only non-`rfl` input,
    -- replacing the `A`-hard-wired submodule-inclusion `rfl`)
    ext x
    simp only [coeffInclΦ, Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
      LinearMap.coe_comp, Function.comp_apply, Representation.IntertwiningMap.coe_toLinearMap,
      TateCohomology.conjCoeff, LinearMap.intertwiningMap_of_isIntertwiningMap]
    exact (DFunLike.congr_fun
      ((sys.ι h).hom.isIntertwining' (g : G ⧸ (V'.obj.unop : Subgroup G))) x).symm

/-- **The residual `G/U`-representation on the layer value `Hⁿ(U/V, Φ V)`.**
The generic analogue of `errorLayerObj`, with `sys.Φ V` in place of
`fixedRep A V`.

`@[implicit_reducible]`: a transparent wrapper — `Rep.of` of the composite of the known
`conjQuotientRepresentation` with the Noether iso `(quotientQuotientEquivQuotient …).symm`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) / foundations:conj (Prop. 1.18)
@[implicit_reducible]
noncomputable def errorLayerObjΦ (sys : LayerKerInfCoeffSystem (k := k) U)
    (V : LayerInfResIndexCat U) :
    Rep.{u, u, u} k (G ⧸ (U : Subgroup G)) :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  Rep.of
    ((TateCohomology.conjQuotientRepresentation (sys.Φ V)
        (layerImgQuot U (V.obj.unop : Subgroup G)) n).comp
      (QuotientGroup.quotientQuotientEquivQuotient (V.obj.unop : Subgroup G)
        (U : Subgroup G)
        (show (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) from V.property)).symm.toMonoidHom)

/-- Underlying representation of `errorLayerObjΦ` at a coset `⟦σ⟧ ∈ G/U`. -/
theorem errorLayerObjΦ_ρ_apply (sys : LayerKerInfCoeffSystem (k := k) U)
    (V : LayerInfResIndexCat U) (σ : G) (x : (errorLayerObjΦ U n sys V)) :
    (errorLayerObjΦ U n sys V).ρ (σ : G ⧸ (U : Subgroup G)) x
      = haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
        (TateCohomology.conjEndo (sys.Φ V)
          (layerImgQuot U (V.obj.unop : Subgroup G))
          (σ : G ⧸ (V.obj.unop : Subgroup G)) n).hom
          x := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  set h : (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) := V.property with hh
  change (TateCohomology.conjQuotientRepresentation (sys.Φ V)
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

/-- The generic raw layer inflation intertwines the residual `G/U`-conjugation
actions of `errorLayerObjΦ`.  Mirror of `errorLayer_isIntertwining`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — generic inflation is G/U-equivariant
theorem errorLayerΦ_isIntertwining (sys : LayerKerInfCoeffSystem (k := k) U)
    {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (g : G ⧸ (U : Subgroup G)) (v : (errorLayerObjΦ U n sys V)) :
    (layerInfResRawInflΦ U sys h n).hom ((errorLayerObjΦ U n sys V).ρ g v)
      = (errorLayerObjΦ U n sys V').ρ g ((layerInfResRawInflΦ U sys h n).hom v) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  induction g using QuotientGroup.induction_on with
  | _ σ =>
    rw [errorLayerObjΦ_ρ_apply, errorLayerObjΦ_ρ_apply]
    have hmap : QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
        (MonoidHom.id G) (by simpa using h) (σ : G ⧸ (V'.obj.unop : Subgroup G))
        = (σ : G ⧸ (V.obj.unop : Subgroup G)) := by
      simp
    have hnat := congrArg (fun m => (ModuleCat.Hom.hom m) v)
      (layerInfResRawInflΦ_conjEndo_naturality U sys h (σ : G ⧸ (V'.obj.unop : Subgroup G)) n)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hmap] at hnat
    exact hnat.symm

/-- **The transition morphism of the generic error-term functor**:
`Hⁿ(U/V, Φ V) ⟶ Hⁿ(U/V', Φ V')` for `V' ≤ V ≤ U`.

`@[implicit_reducible]`: a transparent wrapper — `Rep.ofHom` of the known linear map
`(layerInfResRawInflΦ U sys h n).hom`, the intertwining being a `Prop` argument. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — generic error-term transition map
@[implicit_reducible]
noncomputable def errorLayerMapΦ (sys : LayerKerInfCoeffSystem (k := k) U)
    {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    errorLayerObjΦ U n sys V ⟶ errorLayerObjΦ U n sys V' :=
  Rep.ofHom
    (LinearMap.intertwiningMap_of_isIntertwiningMap
      _ _ (layerInfResRawInflΦ U sys h n).hom
      (errorLayerΦ_isIntertwining U n sys h))

@[simp]
theorem errorLayerMapΦ_hom (sys : LayerKerInfCoeffSystem (k := k) U)
    {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (x : (errorLayerObjΦ U n sys V)) :
    (errorLayerMapΦ U n sys h).hom x = (layerInfResRawInflΦ U sys h n).hom x :=
  rfl

/-- Identity law for the generic error-term transition map. -/
theorem errorLayerMapΦ_refl (sys : LayerKerInfCoeffSystem (k := k) U)
    {V : LayerInfResIndexCat U} :
    errorLayerMapΦ U n sys (le_refl (V.obj.unop : Subgroup G)) = 𝟙 _ := by
  refine Rep.hom_ext ?_
  ext x
  change (layerInfResRawInflΦ U sys (le_refl (V.obj.unop : Subgroup G)) n).hom x = x
  rw [layerInfResRawInflΦ_refl]
  rfl

/-- Composition law for the generic error-term transition map. -/
theorem errorLayerMapΦ_comp (sys : LayerKerInfCoeffSystem (k := k) U)
    {V V' W : LayerInfResIndexCat U}
    (h₁ : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (h₂ : (W.obj.unop : Subgroup G) ≤ (V'.obj.unop : Subgroup G)) :
    errorLayerMapΦ U n sys h₁ ≫ errorLayerMapΦ U n sys h₂
      = errorLayerMapΦ U n sys (h₂.trans h₁) := by
  refine Rep.hom_ext ?_
  ext x
  change (layerInfResRawInflΦ U sys h₂ n).hom ((layerInfResRawInflΦ U sys h₁ n).hom x)
      = (layerInfResRawInflΦ U sys (h₂.trans h₁) n).hom x
  have hraw := congrArg (fun m => (ModuleCat.Hom.hom m) x)
    (layerInfResRawInflΦ_comp U sys h₁ h₂ n)
  exact hraw

/-- **The generic error-term layer functor** `V ↦ Hⁿ(U/V, Φ V)` valued in
residual `G/U`-representations.  Analogue of `errorLayer`.

`@[implicit_reducible]`: a transparent wrapper — `Functor.mk` of the known `errorLayerObjΦ` /
`errorLayerMapΦ`, the functor laws being `Prop` fields. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — generic error-term layer functor
@[implicit_reducible]
noncomputable def errorLayerΦ (sys : LayerKerInfCoeffSystem (k := k) U) :
    LayerInfResIndexCat U ⥤ Rep.{u, u, u} k (G ⧸ (U : Subgroup G)) where
  obj V := errorLayerObjΦ U n sys V
  map {P Q} f := errorLayerMapΦ U n sys
    (show (Q.obj.unop : Subgroup G) ≤ P.obj.unop from
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)
  map_id _ := errorLayerMapΦ_refl U n sys
  map_comp _ _ := (errorLayerMapΦ_comp U n sys _ _).symm

@[simp]
theorem errorLayerΦ_obj (sys : LayerKerInfCoeffSystem (k := k) U) (V : LayerInfResIndexCat U) :
    (errorLayerΦ U n sys).obj V = errorLayerObjΦ U n sys V :=
  rfl

/-- **The degree-1 generic error-term functor**: `V ↦ H¹(U/V, Φ V)` as a residual
`G/U`-representation.  Analogue of `errorH1Layer`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — degree-1 generic error term functor
noncomputable abbrev errorH1LayerΦ (sys : LayerKerInfCoeffSystem (k := k) U) :
    LayerInfResIndexCat U ⥤ Rep.{u, u, u} k (G ⧸ (U : Subgroup G)) :=
  errorLayerΦ U 1 sys

/-! ## Underlying-module isomorphisms of the generic error-layer colimit

The coefficient-generic analogues of `errorLayerModuleIsoObj` /
`errorLayerModuleDiagramIso` / `errorLayerColimModuleIso`
(`ContinuousInfResErrorLayerColim.lean`).  The termwise iso identifies the
underlying module of `errorLayerΦ`, namely `Hⁿ(U/V, Φ V) = groupCohomology
(Rep.res (layerImgQuot U V).subtype (Φ V)) n`, with the **coefficient-generic
U-side layer value** `uSideLayerValueΦ`: the continuous cohomology
`Hⁿ_cont((layerHom ↑U V).range, res (Φ V))` of the layer group encoded on the
`↥U`-side (`(layerHom ↑U V).range`), through `finiteGroupCohomologyIso` after
reconciling the two encodings of `U/V ⊴ G ⧸ V` (`layerHom_range_eq_layerImgQuot`,
an `eqToIso`).

The RHS diagram `uSideColimDiagramΦ` is a **genuine, independent** coefficient-
generic `↥U`-side layer system: its transition maps are the generic continuous
inflation `uSideInflationMapΦ`, built from the group-side tower map
`layerRangeMap ↑U` and the per-layer change morphism `sys.ι` (via
`domCoeffInclΦ`/`layerRangeInflMapΦ`), replacing the `A`-hard-wired
`domCoeffIncl A ↑U` by `sys.ι h` — exactly the generic analogue of
`uSideInflationMap`/`layerRangeInflMap`.  The termwise iso's naturality then
carries real content: it reduces to the genuine raw commuting square
`layerRangeInflMapΦ_eq_infResRawΦ_sq` (the generic analogue of
`layerRangeInflMap_eq_infResRaw_sq`), which identifies the error-layer inflation
`layerInfResRawInflΦ` with the *independent* `↥U`-side inflation
`layerRangeInflMapΦ` under the subgroup-encoding equality. -/

section GenericUSideColim

open CategoryTheory.Limits Representation groupCohomology Rep

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (U : OpenNormalSubgroup G) (n : ℕ)

/-- **The coefficient-generic `↥U`-side layer value** at `V ≤ U`: the continuous
cohomology `Hⁿ_cont((layerHom ↑U V).range, res (Φ V))` (through
`forgetTopModuleCat`), i.e. the value of the plain `↥U`-side layer system
`uSideLayerSystem` with the ambient fixed submodule `A^V` replaced by the generic
coefficient `sys.Φ V`.  RHS of the generic termwise iso `errorLayerModuleIsoObjΦ`.

`@[implicit_reducible]`: a transparent wrapper — the `forgetTopModuleCat` image of the known
object `continuousCohomology n (discreteModel …)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — generic ↥U-side layer value
@[implicit_reducible]
noncomputable def uSideLayerValueΦ (sys : LayerKerInfCoeffSystem (k := k) U)
    (V : LayerInfResIndexCat U) : ModuleCat.{u} k :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI := layerHom_range_normal U V.obj.unop
  (forgetTopModuleCat k).obj
    (continuousCohomology n
      (discreteModel (Rep.res ((layerHom (↑U : Subgroup G) V.obj.unop).range).subtype
        (sys.Φ V))))

/-- **The termwise underlying-module isomorphism** of the generic error-layer
colimit identification at a layer `V ≤ U`: the generic error value
`Hⁿ(U/V, Φ V) = groupCohomology (Rep.res (layerImgQuot U V).subtype (Φ V)) n`
(underlying `errorLayerObjΦ`) is isomorphic to the generic `↥U`-side layer value
`uSideLayerValueΦ`, by reconciling the two encodings of `U/V ⊴ G ⧸ V`
(`layerHom_range_eq_layerImgQuot`, an `eqToIso`) and transporting through
`finiteGroupCohomologyIso`.  Generic analogue of `errorLayerModuleIsoObj`.

`@[implicit_reducible]`: an iso relabel — `eqToIso` of the subgroup-encoding equality composed
with the inverse of the known `finiteGroupCohomologyIso`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — generic termwise error-layer iso
@[implicit_reducible]
noncomputable def errorLayerModuleIsoObjΦ (sys : LayerKerInfCoeffSystem (k := k) U)
    (V : LayerInfResIndexCat U) :
    (errorLayerΦ U n sys ⋙
        forget₂ (Rep.{u, u, u} k (G ⧸ (↑U : Subgroup G))) (ModuleCat.{u} k)).obj V
      ≅ uSideLayerValueΦ U n sys V :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI := layerHom_range_normal U V.obj.unop
  eqToIso (grpCohRes_of_eq (sys.Φ V)
      (layerHom_range_eq_layerImgQuot U V.obj.unop).symm n)
    ≪≫ (finiteGroupCohomologyIso
        (Rep.res ((layerHom (↑U : Subgroup G) V.obj.unop).range).subtype (sys.Φ V)) n).symm

omit [TotallyDisconnectedSpace G] in
/-- Explicit form of `(errorLayerModuleIsoObjΦ U n sys V).hom` as `eqToHom` of the
subgroup-encoding equality followed by `finiteGroupCohomologyIso⁻¹` — the *explicit*
transport proof `grpCohRes_of_eq …`, so it matches the generic raw commuting square
`layerRangeInflMapΦ_eq_infResRawΦ_sq`.  Mirror of `errorLayerModuleIsoObj_hom`. -/
theorem errorLayerModuleIsoObjΦ_hom (sys : LayerKerInfCoeffSystem (k := k) U)
    (V : LayerInfResIndexCat U) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI := layerHom_range_normal U V.obj.unop
    (errorLayerModuleIsoObjΦ U n sys V).hom
      = eqToHom (grpCohRes_of_eq (sys.Φ V)
          (layerHom_range_eq_layerImgQuot U V.obj.unop).symm n)
        ≫ (finiteGroupCohomologyIso
            (Rep.res ((layerHom (↑U : Subgroup G) V.obj.unop).range).subtype (sys.Φ V)) n).inv :=
  rfl

/-! ### The genuine coefficient-generic `↥U`-side layer system

The `A`-hard-wired `uSideInflationMap`/`layerRangeInflMap`
(`LayerTransportSystems.lean`) build the `↥U`-side transition from the ambient
`domCoeffIncl A ↑U h : A^V ↪ A^{V'}`.  Here we replace `domCoeffIncl` by the
generic per-layer change morphism `sys.ι h` (restricted along the layer subgroup
`(layerHom ↑U V').range.subtype`), obtaining a **genuine, coefficient-generic
`↥U`-side layer system** independent of the error-layer diagram.  The two are then
connected by the genuine raw commuting square `layerRangeInflMapΦ_eq_infResRawΦ_sq`
(the generic analogue of `layerRangeInflMap_eq_infResRaw_sq`), so the naturality of
the termwise iso carries real content. -/

/-- **The generic `↥U`-side coefficient inclusion** for `V' ≤ V ≤ U`, the analogue
of `domCoeffIncl A ↑U h` built from `sys.ι h` restricted along the layer subgroup
inclusion `((layerHom ↑U V').range).subtype`.  The domain reconciliation
`subtypeᵥ ∘ layerRangeMap ↑U h = quotQuotMap h ∘ subtypeᵥ'` holds definitionally
(both `layerRangeMap` and `layerInfResRangeMap` share the underlying
`quotQuotMap ∘ subtype`), so no transport is needed.

`@[implicit_reducible]`: a transparent wrapper — the `Rep.resFunctor` image of the known
change morphism `sys.ι h`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — generic ↥U-side coefficient inclusion
@[implicit_reducible]
noncomputable def domCoeffInclΦ (sys : LayerKerInfCoeffSystem (k := k) U)
    {V' V : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    Rep.res (layerRangeMap (↑U : Subgroup G) h)
        (Rep.res ((layerHom (↑U : Subgroup G) V.obj.unop).range).subtype (sys.Φ V)) ⟶
      Rep.res ((layerHom (↑U : Subgroup G) V'.obj.unop).range).subtype (sys.Φ V') :=
  haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  (Rep.resFunctor ((layerHom (↑U : Subgroup G) V'.obj.unop).range).subtype).map (sys.ι h)

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
@[simp]
theorem domCoeffInclΦ_hom_toLinearMap (sys : LayerKerInfCoeffSystem (k := k) U)
    {V' V : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    (domCoeffInclΦ U sys h).hom.toLinearMap = (sys.ι h).hom.toLinearMap :=
  rfl

/-- **The generic ordinary `↥U`-side layer inflation**
`Hⁿ((layerHom ↑U V).range, Φ V) ⟶ Hⁿ((layerHom ↑U V').range, Φ V')` for `V' ≤ V`,
via `groupCohomology.map` on the layer-group tower map `layerRangeMap ↑U h` and the
generic coefficient inclusion `domCoeffInclΦ`.  Analogue of `layerRangeInflMap`.

`@[implicit_reducible]`: a transparent wrapper — `groupCohomology.map` of the known tower map
`layerRangeMap ↑U h` and coefficient inclusion `domCoeffInclΦ U sys h`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — generic ordinary ↥U-side inflation
@[implicit_reducible]
noncomputable def layerRangeInflMapΦ (sys : LayerKerInfCoeffSystem (k := k) U)
    {V' V : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    groupCohomology
        (Rep.res ((layerHom (↑U : Subgroup G) V.obj.unop).range).subtype (sys.Φ V)) n ⟶
      groupCohomology
        (Rep.res ((layerHom (↑U : Subgroup G) V'.obj.unop).range).subtype (sys.Φ V')) n :=
  haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  groupCohomology.map (layerRangeMap (↑U : Subgroup G) h) (domCoeffInclΦ U sys h) n

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- Identity law for the generic ordinary `↥U`-side inflation. -/
theorem layerRangeInflMapΦ_refl (sys : LayerKerInfCoeffSystem (k := k) U)
    {V : LayerInfResIndexCat U} :
    layerRangeInflMapΦ U n sys (le_refl (V.obj.unop : Subgroup G)) = 𝟙 _ := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  rw [layerRangeInflMapΦ]
  refine Eq.trans (groupCohomology.map_congr (layerRangeMap_refl (↑U : Subgroup G)) ?_ n)
    (groupCohomology.map_id
      (B := Rep.res ((layerHom (↑U : Subgroup G) V.obj.unop).range).subtype (sys.Φ V)) (n := n))
  rw [domCoeffInclΦ_hom_toLinearMap, sys.ι_id V]
  rfl

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- Composition law for the generic ordinary `↥U`-side inflation. -/
theorem layerRangeInflMapΦ_comp (sys : LayerKerInfCoeffSystem (k := k) U)
    {W V' V : LayerInfResIndexCat U}
    (h₁ : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (h₂ : (W.obj.unop : Subgroup G) ≤ (V'.obj.unop : Subgroup G)) :
    layerRangeInflMapΦ U n sys h₁ ≫ layerRangeInflMapΦ U n sys h₂
      = layerRangeInflMapΦ U n sys (h₂.trans h₁) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  have : (W.obj.unop : Subgroup G).Normal := W.obj.unop.isNormal'
  have hcomp := groupCohomology.map_comp
    (A := Rep.res ((layerHom (↑U : Subgroup G) V.obj.unop).range).subtype (sys.Φ V))
    (B := Rep.res ((layerHom (↑U : Subgroup G) V'.obj.unop).range).subtype (sys.Φ V'))
    (C := Rep.res ((layerHom (↑U : Subgroup G) W.obj.unop).range).subtype (sys.Φ W))
    (layerRangeMap (↑U : Subgroup G) h₁) (layerRangeMap (↑U : Subgroup G) h₂)
    (domCoeffInclΦ U sys h₁) (domCoeffInclΦ U sys h₂) n
  rw [layerRangeInflMapΦ, layerRangeInflMapΦ, layerRangeInflMapΦ]
  refine hcomp.symm.trans ?_
  refine groupCohomology.map_congr (layerRangeMap_comp (↑U : Subgroup G) h₁ h₂) ?_ n
  rw [domCoeffInclΦ_hom_toLinearMap]
  have := sys.ι_comp h₁ h₂
  simpa using this

/-- **The generic continuous `↥U`-side inflation** `uSideLayerValueΦ V ⟶
uSideLayerValueΦ V'`, the ordinary inflation `layerRangeInflMapΦ` transported
through `finiteGroupCohomologyIso` (both layer groups being finite).  Genuine
coefficient-generic analogue of `uSideInflationMap`.

`@[implicit_reducible]`: a transparent wrapper — the composite `(finiteGroupCohomologyIso _ n).hom ≫
layerRangeInflMapΦ U n sys h ≫ (finiteGroupCohomologyIso _ n).inv` of known maps. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — generic continuous ↥U-side inflation
@[implicit_reducible]
noncomputable def uSideInflationMapΦ (sys : LayerKerInfCoeffSystem (k := k) U)
    {V' V : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    uSideLayerValueΦ U n sys V ⟶ uSideLayerValueΦ U n sys V' :=
  haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  (finiteGroupCohomologyIso
      (Rep.res ((layerHom (↑U : Subgroup G) V.obj.unop).range).subtype (sys.Φ V)) n).hom ≫
    layerRangeInflMapΦ U n sys h ≫
    (finiteGroupCohomologyIso
      (Rep.res ((layerHom (↑U : Subgroup G) V'.obj.unop).range).subtype (sys.Φ V')) n).inv

omit [TotallyDisconnectedSpace G] in
theorem uSideInflationMapΦ_refl (sys : LayerKerInfCoeffSystem (k := k) U)
    {V : LayerInfResIndexCat U} :
    uSideInflationMapΦ U n sys (le_refl (V.obj.unop : Subgroup G)) = 𝟙 _ := by
  rw [uSideInflationMapΦ, layerRangeInflMapΦ_refl, Category.id_comp, Iso.hom_inv_id]

omit [TotallyDisconnectedSpace G] in
theorem uSideInflationMapΦ_comp (sys : LayerKerInfCoeffSystem (k := k) U)
    {W V' V : LayerInfResIndexCat U}
    (h₁ : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (h₂ : (W.obj.unop : Subgroup G) ≤ (V'.obj.unop : Subgroup G)) :
    uSideInflationMapΦ U n sys h₁ ≫ uSideInflationMapΦ U n sys h₂
      = uSideInflationMapΦ U n sys (h₂.trans h₁) := by
  simp only [uSideInflationMapΦ, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (layerRangeInflMapΦ U n sys h₁), layerRangeInflMapΦ_comp]

/-- **The genuine coefficient-generic `↥U`-side layer diagram** `V ↦
uSideLayerValueΦ`, with transition maps the genuine generic continuous inflation
`uSideInflationMapΦ` (built from `sys.ι` + the group-side inflation, *independent*
of the error-layer diagram).  This is the faithful generic analogue of
`uSideColimDiagram A U n = (layerInfResIndex U).ι ⋙ uSideLayerSystem`.

`@[implicit_reducible]`: a transparent wrapper — `Functor.mk` of the known `uSideLayerValueΦ` /
`uSideInflationMapΦ`, the functor laws being `Prop` fields. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — genuine generic ↥U-side layer diagram
@[implicit_reducible]
noncomputable def uSideColimDiagramΦ (sys : LayerKerInfCoeffSystem (k := k) U) :
    LayerInfResIndexCat U ⥤ ModuleCat.{u} k where
  obj V := uSideLayerValueΦ U n sys V
  map {P Q} f := uSideInflationMapΦ U n sys
    (show (Q.obj.unop : Subgroup G) ≤ P.obj.unop from
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)
  map_id _ := uSideInflationMapΦ_refl U n sys
  map_comp _ _ := (uSideInflationMapΦ_comp U n sys _ _).symm

omit [TopologicalSpace k] [DiscreteTopology k] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Generic transport square for `groupCohomology.map` under subgroup equality.**
Two ordinary group-cohomology maps built from layer subgroups that are equal
(`e : T = S` in `G ⧸ V`, `e' : T' = S'` in `G ⧸ V'`) agree up to the cohomology
transports `eqToHom (grpCohRes_of_eq …)`, provided their underlying quotient-level
maps agree (`hf`) and their coefficient morphisms share an underlying linear map
(`hφ`).  Coefficient-generic analogue of `grpCohMap_subgroup_square` (which is
hard-wired to `fixedRep A`); free subgroup variables make `subst` applicable. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — generic groupCohomology.map subgroup square
theorem grpCohMap_subgroup_squareΦ {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (BV : Rep.{u, u, u} k (G ⧸ V)) (BV' : Rep.{u, u, u} k (G ⧸ V'))
    {S T : Subgroup (G ⧸ V)} (e : T = S)
    {S' T' : Subgroup (G ⧸ V')} (e' : T' = S')
    (fT : T' →* T) (fS : S' →* S)
    (φT : Rep.res fT (Rep.res T.subtype BV) ⟶ Rep.res T'.subtype BV')
    (φS : Rep.res fS (Rep.res S.subtype BV) ⟶ Rep.res S'.subtype BV')
    (hf : ∀ (x : T') (x' : S'), ((x : G ⧸ V') = (x' : G ⧸ V')) →
      ((fT x : T) : G ⧸ V) = ((fS x' : S) : G ⧸ V))
    (hφ : φT.hom.toLinearMap = φS.hom.toLinearMap) (m : ℕ) :
    groupCohomology.map fT φT m ≫
        eqToHom (grpCohRes_of_eq BV' e' m)
      = eqToHom (grpCohRes_of_eq BV e m) ≫
        groupCohomology.map fS φS m := by
  subst e
  subst e'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  have hfeq : fT = fS := by
    ext x
    exact hf x x rfl
  exact groupCohomology.map_congr hfeq hφ m

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **The genuine raw commuting square** connecting the generic error-layer
inflation `layerInfResRawInflΦ` (over `layerImgQuot U V`) and the genuine generic
`↥U`-side inflation `layerRangeInflMapΦ` (over `(layerHom ↑U V).range`), once the
two encodings of `U/V ⊴ G ⧸ V` are identified.  Both are the same ordinary
`groupCohomology.map` (`layerInfResRangeMap`/`layerRangeMap` share the underlying
`quotQuotMap ∘ subtype`, and `coeffInclΦ`/`domCoeffInclΦ` share the underlying
`sys.ι h`).  Genuine coefficient-generic analogue of
`layerRangeInflMap_eq_infResRaw_sq` — this is the real mathematical content of the
termwise-iso naturality. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — generic raw inflation agreement square
theorem layerRangeInflMapΦ_eq_infResRawΦ_sq (sys : LayerKerInfCoeffSystem (k := k) U)
    {V' V : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
    layerInfResRawInflΦ U sys h n ≫
        eqToHom (grpCohRes_of_eq (sys.Φ V')
          (layerHom_range_eq_layerImgQuot U V'.obj.unop).symm n)
      = eqToHom (grpCohRes_of_eq (sys.Φ V)
          (layerHom_range_eq_layerImgQuot U V.obj.unop).symm n) ≫
        layerRangeInflMapΦ U n sys h := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  have := layerHom_range_normal U V.obj.unop
  have := layerHom_range_normal U V'.obj.unop
  rw [layerInfResRawInflΦ, layerRangeInflMapΦ]
  refine grpCohMap_subgroup_squareΦ (sys.Φ V) (sys.Φ V')
    (layerHom_range_eq_layerImgQuot U V.obj.unop).symm
    (layerHom_range_eq_layerImgQuot U V'.obj.unop).symm
    (layerInfResRangeMap U h) (layerRangeMap (↑U : Subgroup G) h)
    (coeffInclΦ U sys h) (domCoeffInclΦ U sys h) ?_ ?_ n
  · exact fun x x' hx => by rw [layerInfResRangeMap_coe, layerRangeMap_coe, ← hx]
  · rw [coeffInclΦ_hom_toLinearMap, domCoeffInclΦ_hom_toLinearMap]

/-- Category-theoretic cancellation used to finish the genuine naturality of the
termwise iso: given the raw commuting square `hsq` and the iso cancellation
`hid : fPinv ≫ fPhom = 𝟙`, the transported square commutes.  Copy of the
`A`-hard-wired `errorLayerNaturalityCancel` (which is `private`). -/
private theorem errorLayerNaturalityCancelΦ {C : Type*} [Category C]
    {O1 O2 O3 O4 O5 O6 : C}
    (raw : O1 ⟶ O2) (eQ : O2 ⟶ O3) (fQinv : O3 ⟶ O4)
    (eP : O1 ⟶ O5) (fPinv : O5 ⟶ O6) (fPhom : O6 ⟶ O5) (g : O5 ⟶ O3)
    (hid : fPinv ≫ fPhom = 𝟙 O5)
    (hsq : raw ≫ eQ = eP ≫ g) :
    raw ≫ eQ ≫ fQinv = (eP ≫ fPinv) ≫ fPhom ≫ g ≫ fQinv := by
  have hR : (eP ≫ fPinv) ≫ fPhom ≫ g ≫ fQinv = eP ≫ g ≫ fQinv := by
    rw [Category.assoc, ← Category.assoc fPinv, hid, Category.id_comp]
  rw [hR, ← Category.assoc, hsq, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
omit [TotallyDisconnectedSpace G] in
/-- **Naturality of the termwise iso** `errorLayerModuleIsoObjΦ`: the generic
error-layer inflation `errorLayerΦ.map` (underlying `layerInfResRawInflΦ`) and the
genuine generic `↥U`-side inflation `uSideColimDiagramΦ.map` (=
`uSideInflationMapΦ`) are intertwined by the termwise isos.  Genuine analogue of
`errorLayerModuleIsoObj_naturality`: reduces to the genuine raw commuting square
`layerRangeInflMapΦ_eq_infResRawΦ_sq` transported through
`finiteGroupCohomologyIso`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — genuine naturality of the generic termwise iso
theorem errorLayerModuleIsoObjΦ_naturality (sys : LayerKerInfCoeffSystem (k := k) U)
    {P Q : LayerInfResIndexCat U} (f : P ⟶ Q) :
    (errorLayerΦ U n sys ⋙
        forget₂ (Rep.{u, u, u} k (G ⧸ (↑U : Subgroup G))) (ModuleCat.{u} k)).map f ≫
        (errorLayerModuleIsoObjΦ U n sys Q).hom
      = (errorLayerModuleIsoObjΦ U n sys P).hom ≫ (uSideColimDiagramΦ U n sys).map f := by
  have h : (Q.obj.unop : Subgroup G) ≤ P.obj.unop :=
    fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx
  have : (P.obj.unop : Subgroup G).Normal := P.obj.unop.isNormal'
  have : (Q.obj.unop : Subgroup G).Normal := Q.obj.unop.isNormal'
  have := layerHom_range_normal U P.obj.unop
  have := layerHom_range_normal U Q.obj.unop
  have hL : (errorLayerΦ U n sys ⋙
      forget₂ (Rep.{u, u, u} k (G ⧸ (↑U : Subgroup G))) (ModuleCat.{u} k)).map f
      = layerInfResRawInflΦ U sys h n := rfl
  have hR : (uSideColimDiagramΦ U n sys).map f = uSideInflationMapΦ U n sys h := rfl
  have hsq := layerRangeInflMapΦ_eq_infResRawΦ_sq U n sys h
  rw [hL, hR, uSideInflationMapΦ, errorLayerModuleIsoObjΦ_hom, errorLayerModuleIsoObjΦ_hom]
  exact errorLayerNaturalityCancelΦ _ _ _ _ _ _ _ (Iso.inv_hom_id _) hsq

/-- **The natural iso of underlying-module diagrams**
`errorLayerΦ U n sys ⋙ forget₂ ≅ uSideColimDiagramΦ U n sys`, assembled from the
termwise isos `errorLayerModuleIsoObjΦ` via `NatIso.ofComponents`.  Generic
analogue of `errorLayerModuleDiagramIso`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — generic natural iso of underlying diagrams
noncomputable def errorLayerModuleDiagramIsoΦ (sys : LayerKerInfCoeffSystem (k := k) U) :
    errorLayerΦ U n sys ⋙
        forget₂ (Rep.{u, u, u} k (G ⧸ (↑U : Subgroup G))) (ModuleCat.{u} k)
      ≅ uSideColimDiagramΦ U n sys :=
  NatIso.ofComponents (fun V => errorLayerModuleIsoObjΦ U n sys V)
    (fun f => errorLayerModuleIsoObjΦ_naturality U n sys f)

/-- **The colimit isomorphism** of the underlying-module diagrams:
`colimit (errorLayerΦ U n sys ⋙ forget₂) ≅ colimit (uSideColimDiagramΦ U n sys)`.
Obtained by `HasColimit.isoOfNatIso` from `errorLayerModuleDiagramIsoΦ`.  Generic
analogue of `errorLayerColimModuleIso`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — generic colimit iso of underlying diagrams
noncomputable def errorLayerColimModuleIsoΦ (sys : LayerKerInfCoeffSystem (k := k) U) :
    colimit (errorLayerΦ U n sys ⋙
        forget₂ (Rep.{u, u, u} k (G ⧸ (↑U : Subgroup G))) (ModuleCat.{u} k))
      ≅ colimit (uSideColimDiagramΦ U n sys) :=
  HasColimit.isoOfNatIso (errorLayerModuleDiagramIsoΦ U n sys)

end GenericUSideColim

/-! ## Identification with the `A`-hard-wired error-term functor -/

/-- **A-instance identification of the error-term layer functor.**  With
`Φ V := fixedRep A V` and `ι h := fixedIncl h` (`fixedRepCoeffSystem U A`), the
generic error-term functor `errorLayerΦ` agrees on the nose with the
`A`-hard-wired `errorLayer A U n`.  Objectwise the residual `G/U`-rep
`errorLayerObjΦ U n (fixedRepCoeffSystem U A) V` reduces definitionally to
`errorLayerObj A U n V` (since `sys.Φ V = fixedRep A V`), and the generic
transition `errorLayerMapΦ` equals `errorLayerMap A U n` (the generic coefficient
inclusion `coeffInclΦ (fixedRepCoeffSystem …) h` reduces to `layerInfResCoeffIncl
A U h`).  This shows `hcoeff` is not a weakening: at the `A`-instance it is exactly
`isZero_colimit_errorH1Layer A U`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) / foundations:conj (Prop. 1.18)
noncomputable def errorLayerΦ_fixedRep_iso (A : Rep.{u, u, u} k G) :
    errorLayerΦ U n (fixedRepCoeffSystem U A) ≅ errorLayer A U n :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro V V' f
    simp only [Iso.refl_hom]
    refine Rep.hom_ext ?_
    ext x
    rfl)

/-- **A-instance identification of the degree-`1` error-term functor.** -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) / foundations:conj (Prop. 1.18)
noncomputable def errorH1LayerΦ_fixedRep_iso (A : Rep.{u, u, u} k G) :
    errorH1LayerΦ U (fixedRepCoeffSystem U A) ≅ errorH1Layer A U :=
  errorLayerΦ_fixedRep_iso U 1 A

/-! ## STEP C+D: source-colimit vanishing from coefficient-level vanishing -/

section SourceColimVanishing

open CategoryTheory.Limits

variable [IsTopologicalGroup G] [CompactSpace G]

/-- **Coefficient-generic source-colimit vanishing** (STEP C+D).  Under the
coefficient-level colimit-vanishing hypothesis `hcoeff : IsZero (colim
errorH1LayerΦ)`, the filtered colimit over the layer index `V ≤ U` of the finite
error terms `Hᵖ(G ⧸ U, H¹(U/V, Φ V))` is a zero object, for every `p`.

Mirror of `errorH1Layer_groupCohomology_colim_isZero`
(`ContinuousInfResErrorLayerColim.lean`), but taking `hcoeff` DIRECTLY as the
hypothesis (no `uSide` identification is available for a generic coefficient
system, and none is needed): `G ⧸ U` is finite, so `Hᵖ(G ⧸ U, −)` commutes with
the filtered colimit (`preservesColimitsOfShape_groupCohomologyFunctor`), whence
the source colimit is `Hᵖ(G/U, colim errorH1LayerΦ)`, a zero object because
`hcoeff` makes `colim errorH1LayerΦ` vanish and `Functor.map_isZero`.

Faithfulness: `hcoeff` is exactly the `A`-hypothesis at the `A`-instance — by
`errorH1LayerΦ_fixedRep_iso`, `colim errorH1LayerΦ (fixedRepCoeffSystem U A) ≅
colim errorH1Layer A U`, so `hcoeff` there is `isZero_colimit_errorH1Layer A U`. -/
-- blueprint.tex triviality:sylow (2) — colim_V Hᵖ(G/U, H¹(U/V, Φ V)) = 0 (generic)
theorem errorH1LayerΦ_groupCohomology_colim_isZero
    (sys : LayerKerInfCoeffSystem (k := k) U) (p : ℕ)
    (hcoeff : IsZero (colimit (errorH1LayerΦ U sys))) :
    IsZero (colimit (errorLayerΦ U 1 sys ⋙
      groupCohomology.functor k (G ⧸ (↑U : Subgroup G)) p)) := by
  have : Finite (G ⧸ (↑U : Subgroup G)) := inferInstance
  have : Fintype (G ⧸ (↑U : Subgroup G)) := Fintype.ofFinite _
  have := preservesColimitsOfShape_groupCohomologyFunctor (k := k)
    (G ⧸ (↑U : Subgroup G)) (J := LayerInfResIndexCat U) p
  refine IsZero.of_iso ?_
    (preservesColimitIso (groupCohomology.functor k (G ⧸ (↑U : Subgroup G)) p)
      (errorLayerΦ U 1 sys)).symm
  exact Functor.map_isZero _ hcoeff

end SourceColimVanishing

end ContinuousCohomology
