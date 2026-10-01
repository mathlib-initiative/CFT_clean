/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.TateLESLimitExactInput
import CFT.ClassFormations.UNSurjectivityColumnBoundaryCone
import CFT.ClassFormations.UNSurjectivityColumnCompositeZero

/-!
# Part 9: the connecting-map (δ) segments of the level-compact Tate LES input

Task `class-formations-6-2-1-1-2`.  This module provides the two **connecting-map
(δ) segments** of the finite-layer input assembly for the cofiltered-limit
exactness engine `CFT.ClassFormations.shortComplex_limit_exact_of_finite`
(`TateLESLimitExact.lean`), completing the **middle-node** segment already
delivered in `TateLESLimitExactInput.lean` (task `class-formations-6-2-1-1`).

Over the cofinal `UNNormImageSurjAt` subcategory
`J := (unNormImageSurjProperty A A'' j).FullSubcategory` and a degree `n` with
`n ≤ -1` and `n + 1 ≤ -1` (i.e. `n ≤ -2` — flexibility requires degree `≤ -1`,
and the δ leg runs from degree `n` to `n + 1`), the two segments are packaged as
cofiltered systems of exact short complexes of `ModuleCat.{u} k`:

* **δ-SEGMENT at the `A'` node** (`unTateResExact`):
  `Θⁿ(G/V, \UN_V(A'')) →ᵟ Θⁿ⁺¹(G/V, A'(V)) →ⁱ Θⁿ⁺¹(G/V, \UN_V(A))`,
  exact by the ordinary Tate LES `TateCohomology.exact₁`.  The `δ` leg is
  the flexibility boundary `unSurjColumnδFlex'`
  (`UNSurjectivityColumnBoundaryCone.lean`); the `ι` leg is the residual layer
  coefficient natural transformation `unTateMiddleι` at degree `n + 1`.

* **δ-SEGMENT at the `A''` node** (`unTateQuotExact`):
  `Θⁿ(G/V, \UN_V(A)) →ʲ Θⁿ(G/V, \UN_V(A'')) →ᵟ Θⁿ⁺¹(G/V, A'(V))`,
  exact by `TateCohomology.exact₃`; note the residual node is at degree
  `n + 1`.  The `j` leg is the source-side coefficient natural transformation
  `unTateMiddlej` at degree `n`; the `δ` leg is again `unSurjColumnδFlex'`.

Both δ legs share the *same* natural transformation `unTateδLeg`
(`ι ⋙ (unUnivNormFamily A'').flexibilityDiagram n → ι ⋙ (unResidualFamily …)
.flexibilityDiagram (n+1)`); its naturality is `unSurjColumnδFlex'_naturality`.

Per-object exactness is transported from the ordinary finite-layer Tate LES of
the faithful residual short exact sequence `unSurjColumn A A'' j V.obj`
(`unSurjColumn_shortExact`, short exact because `V.property : UNNormImageSurjAt`)
across the residual layer iso `unSurjColumnResidualLayerIso`, exactly as for the
middle node.  Together with the middle node (`class-formations-6-2-1-1`) and the
finiteness obligation (`class-formations-6-2-1-1-1`), these complete the reusable
input consumed by the node-exactness tasks `class-formations-6-2-2` / `-6-2-3` /
`-6-2-4`.

-- blueprint.tex cf:tate-les-lc (i) (finite-layer δ-segment input assembly)
-- blueprint.tex foundations:tate-les (Thm. 1.12) (per-layer δ-segment exactness)
-/

open CategoryTheory CategoryTheory.Limits Representation CFT.ProfiniteCohomology
  CFT.Foundations

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## The shared δ-leg natural transformation over the cofinal subcategory -/

/-- **The δ-leg natural transformation** `Θⁿ(\UN_V(A'')) →ᵟ Θⁿ⁺¹(A'(V))`, whiskered
to the cofinal `UNNormImageSurjAt` subcategory.  Its layer at `V` is the faithful
transported boundary leg `unSurjColumnδFlex' A' A A'' i j hij hexact hmono V.obj
V.property n`; naturality is `unSurjColumnδFlex'_naturality`.  Because the layer
leg is only defined where `N_U(j)` is surjective, this natural transformation is
built directly over the cofinal subcategory `J` (there is no ambient-category
`flexibilityLimitCoeffNatTrans` to whisker), mirroring `unSnakeδNatTrans`.

The domain is the `\UN_V(A'')` flexibility diagram at degree `n` (`unTateMiddleF₃`)
and the codomain is the residual `A'(V)` flexibility diagram at degree `n + 1`
(`unTateMiddleF₁` at `n + 1`); the two δ segments below reuse this one map. -/
-- blueprint.tex cf:tate-les-lc (i) (δ leg = boundary flexibility cone leg)
noncomputable def unTateδLeg (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (n : ℤ) (hn : n ≤ -1)
    (hn1 : n + 1 ≤ -1) :
    unTateMiddleF₃ A A'' j n hn ⟶ unTateMiddleF₁ A' A A'' i j hij (n + 1) hn1 where
  app V := unSurjColumnδFlex' A' A A'' i j hij hexact hmono V.obj V.2 n
  naturality X Y f := by
    have h : X.obj ≤ Y.obj := leOfHom ((unNormImageSurjProperty A A'' j).ι.map f)
    exact unSurjColumnδFlex'_naturality A' A A'' i j hij hexact hmono h X.2 Y.2 n hn hn1

omit [TotallyDisconnectedSpace G] in
/-- The leg of `unTateδLeg` at `V` is the transported boundary leg (`rfl`). -/
theorem unTateδLeg_app (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (n : ℤ) (hn : n ≤ -1)
    (hn1 : n + 1 ≤ -1)
    (V : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    (unTateδLeg A' A A'' i j hij hexact hmono n hn hn1).app V
      = unSurjColumnδFlex' A' A A'' i j hij hexact hmono V.obj V.2 n :=
  rfl

/-! ## δ-SEGMENT at the `A'` node (exact by `tate_exact₁`) -/

omit [TotallyDisconnectedSpace G] in
/-- **Layer-level composite is zero** for the `A'`-node segment.  The transported
boundary leg `unSurjColumnδFlex'` followed by the residual layer coefficient map
`unSurjColumnResidualCoeff` at degree `n + 1` is zero: writing `δFlex' = δ ≫ iso.hom`
and `coeff = iso.inv ≫ Θ(f)`, the composite is `δ ≫ Θ(f) = 0`
(`unSurjColumnδ_comp_fmap`). -/
-- blueprint.tex cf:tate-les-lc (i) (layerwise δ ≫ ι = 0: Θ(δ ≫ f) = 0)
theorem unTateRes_leg_zero (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (n : ℤ)
    (U : OpenNormalSubgroup G) (hU : UNNormImageSurjAt A A'' j U) :
    unSurjColumnδFlex' A' A A'' i j hij hexact hmono U hU n
        ≫ unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono U (n + 1) = 0 := by
  have hδf := unSurjColumnδ_comp_fmap A A'' j U hU n
  change (unSurjColumnδ A A'' j U hU n
      ≫ (unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U (n + 1)).hom)
      ≫ ((unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U (n + 1)).inv
        ≫ (tateCohomologyFunctor (n + 1)).map (unSurjColumn A A'' j U).f) = 0
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact hδf

-- BUMP: A.1 — the `(unSurjColumn A A'' j U).X₂ ≡ unLayerRep A U` carrier seam breaks the `calc`
-- `Trans` instance (translation 5; same as `unTateMiddle_leg_exact` in `TateLESLimitExactInput`).
set_option backward.isDefEq.respectTransparency.types false in
omit [TotallyDisconnectedSpace G] in
/-- **Layer-level exactness** for the `A'`-node segment.  Where `N_U(j)` is
surjective, the residual SES `unSurjColumn A A'' j U` is short exact, so the
ordinary Tate LES exactness `TateCohomology.exact₁` at `Θⁿ⁺¹(A'(U))`
transports across the residual layer iso `unSurjColumnResidualLayerIso`
(an iso on the middle term). -/
-- blueprint.tex foundations:tate-les (Thm. 1.12) (layerwise `A'`-node exactness)
theorem unTateRes_leg_exact (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (n : ℤ)
    (U : OpenNormalSubgroup G) (hU : UNNormImageSurjAt A A'' j U) :
    (ShortComplex.mk (unSurjColumnδFlex' A' A A'' i j hij hexact hmono U hU n)
      (unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono U (n + 1))
      (unTateRes_leg_zero A' A A'' i j hij hexact hmono n U hU)).Exact := by
  have hSE : (unSurjColumn A A'' j U).ShortExact :=
    unSurjColumn_shortExact A A'' j U hU
  have h1 := TateCohomology.exact₁ hSE n
  refine ShortComplex.exact_of_iso ?_ h1
  refine ShortComplex.isoMk (Iso.refl _)
    (unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U (n + 1))
    (Iso.refl _) ?_ ?_
  · -- `𝟙 ≫ δFlex' = δ ≫ iso.hom`
    change 𝟙 _ ≫ unSurjColumnδFlex' A' A A'' i j hij hexact hmono U hU n
      = unSurjColumnδ A A'' j U hU n
        ≫ (unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U (n + 1)).hom
    rw [Category.id_comp]
    rfl
  · -- `iso.hom ≫ coeff = Θ(f) ≫ 𝟙`
    change (unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U (n + 1)).hom
        ≫ unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono U (n + 1)
      = (tateCohomologyFunctor (n + 1)).map (unSurjColumn A A'' j U).f ≫ 𝟙 _
    rw [Category.comp_id]
    calc (unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U (n + 1)).hom
          ≫ unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono U (n + 1)
        = (unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U (n + 1)).hom
          ≫ (unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U (n + 1)).inv
          ≫ (tateCohomologyFunctor (n + 1)).map (unSurjColumn A A'' j U).f := rfl
      _ = (tateCohomologyFunctor (n + 1)).map (unSurjColumn A A'' j U).f := by
          rw [Iso.hom_inv_id_assoc]

omit [TotallyDisconnectedSpace G] in
/-- **The composite `δ ≫ ι` is zero** (`A'`-node segment).  Layerwise this is
`unTateRes_leg_zero`. -/
-- blueprint.tex cf:tate-les-lc (i) (`A'`-node δ ≫ ι = 0)
theorem unTateRes_comp_zero (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (n : ℤ) (hn : n ≤ -1)
    (hn1 : n + 1 ≤ -1) :
    unTateδLeg A' A A'' i j hij hexact hmono n hn hn1
        ≫ unTateMiddleι A' A A'' i j hij hexact hmono (n + 1) hn1 = 0 := by
  refine NatTrans.ext (funext fun V => ?_)
  rw [NatTrans.comp_app, Limits.zero_app, unTateδLeg_app, unTateMiddleι_app]
  exact unTateRes_leg_zero A' A A'' i j hij hexact hmono n V.obj V.2

omit [TotallyDisconnectedSpace G] in
/-- **Per-object exactness of the `A'`-node δ segment.**  For every object `V` of
the cofinal `UNNormImageSurjAt` subcategory, the short complex
`Θⁿ(G/V, \UN_V(A'')) →ᵟ Θⁿ⁺¹(G/V, A'(V)) →ⁱ Θⁿ⁺¹(G/V, \UN_V(A))` is exact.  This is
exactly the `hexact` shape `shortComplex_limit_exact_of_finite` consumes for the
`A'` node, from the ordinary Tate LES `tate_exact₁`. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12) (per-object `A'`-node exactness)
theorem unTateResExact (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (n : ℤ) (hn : n ≤ -1)
    (hn1 : n + 1 ≤ -1)
    (V : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    (ShortComplex.mk ((unTateδLeg A' A A'' i j hij hexact hmono n hn hn1).app V)
      ((unTateMiddleι A' A A'' i j hij hexact hmono (n + 1) hn1).app V)
      (by
        have h := unTateRes_comp_zero A' A A'' i j hij hexact hmono n hn hn1
        have hV := NatTrans.congr_app h V
        simpa using hV)).Exact :=
  unTateRes_leg_exact A' A A'' i j hij hexact hmono n V.obj V.2

/-! ## δ-SEGMENT at the `A''` node (exact by `tate_exact₃`) -/

omit [TotallyDisconnectedSpace G] in
/-- **Layer-level composite is zero** for the `A''`-node segment.  The source layer
coefficient map `Θⁿ(N_U(j)) = Θⁿ((unSurjColumn …).g)` followed by the transported
boundary leg `unSurjColumnδFlex'` is zero: writing `δFlex' = δ ≫ iso.hom`, the
composite is `(Θ(g) ≫ δ) ≫ iso.hom = 0` (`unSurjColumn_gmap_comp_unSurjColumnδ`). -/
-- blueprint.tex cf:tate-les-lc (i) (layerwise j ≫ δ = 0: Θ(g) ≫ δ = 0)
theorem unTateQuot_leg_zero (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (n : ℤ)
    (U : OpenNormalSubgroup G) (hU : UNNormImageSurjAt A A'' j U) :
    (tateCohomologyFunctor n).map (unNormImageRepHom A A'' j U)
        ≫ unSurjColumnδFlex' A' A A'' i j hij hexact hmono U hU n = 0 := by
  have hgδ := unSurjColumn_gmap_comp_unSurjColumnδ A A'' j U hU n
  change (tateCohomologyFunctor n).map (unSurjColumn A A'' j U).g
      ≫ (unSurjColumnδ A A'' j U hU n
        ≫ (unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U (n + 1)).hom) = 0
  rw [← Category.assoc, hgδ, Limits.zero_comp]

omit [TotallyDisconnectedSpace G] in
/-- **Layer-level exactness** for the `A''`-node segment.  Where `N_U(j)` is
surjective, the residual SES `unSurjColumn A A'' j U` is short exact, so the
ordinary Tate LES exactness `TateCohomology.exact₃` at `Θⁿ(\UN_U(A''))`
transports across the residual layer iso `unSurjColumnResidualLayerIso`
(an iso on the right term at degree `n + 1`). -/
-- blueprint.tex foundations:tate-les (Thm. 1.12) (layerwise `A''`-node exactness)
theorem unTateQuot_leg_exact (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (n : ℤ)
    (U : OpenNormalSubgroup G) (hU : UNNormImageSurjAt A A'' j U) :
    (ShortComplex.mk
      ((tateCohomologyFunctor n).map (unNormImageRepHom A A'' j U))
      (unSurjColumnδFlex' A' A A'' i j hij hexact hmono U hU n)
      (unTateQuot_leg_zero A' A A'' i j hij hexact hmono n U hU)).Exact := by
  have hSE : (unSurjColumn A A'' j U).ShortExact :=
    unSurjColumn_shortExact A A'' j U hU
  have h3 := TateCohomology.exact₃ hSE n
  refine ShortComplex.exact_of_iso ?_ h3
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U (n + 1)) ?_ ?_
  · -- `𝟙 ≫ Θ(g') = Θ(g) ≫ 𝟙`
    change 𝟙 _
        ≫ (tateCohomologyFunctor n).map (unNormImageRepHom A A'' j U)
      = (tateCohomologyFunctor n).map (unSurjColumn A A'' j U).g ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    rfl
  · -- `𝟙 ≫ δFlex' = δ ≫ iso.hom`
    change 𝟙 _ ≫ unSurjColumnδFlex' A' A A'' i j hij hexact hmono U hU n
      = unSurjColumnδ A A'' j U hU n
        ≫ (unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U (n + 1)).hom
    rw [Category.id_comp]
    rfl

omit [TotallyDisconnectedSpace G] in
/-- **The composite `j ≫ δ` is zero** (`A''`-node segment).  Layerwise this is
`unTateQuot_leg_zero`. -/
-- blueprint.tex cf:tate-les-lc (i) (`A''`-node j ≫ δ = 0)
theorem unTateQuot_comp_zero (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (n : ℤ) (hn : n ≤ -1)
    (hn1 : n + 1 ≤ -1) :
    unTateMiddlej A A'' j n hn
        ≫ unTateδLeg A' A A'' i j hij hexact hmono n hn hn1 = 0 := by
  refine NatTrans.ext (funext fun V => ?_)
  rw [NatTrans.comp_app, Limits.zero_app, unTateMiddlej_app, unTateδLeg_app]
  exact unTateQuot_leg_zero A' A A'' i j hij hexact hmono n V.obj V.2

omit [TotallyDisconnectedSpace G] in
/-- **Per-object exactness of the `A''`-node δ segment.**  For every object `V` of
the cofinal `UNNormImageSurjAt` subcategory, the short complex
`Θⁿ(G/V, \UN_V(A)) →ʲ Θⁿ(G/V, \UN_V(A'')) →ᵟ Θⁿ⁺¹(G/V, A'(V))` is exact.  This is
exactly the `hexact` shape `shortComplex_limit_exact_of_finite` consumes for the
`A''` node, from the ordinary Tate LES `tate_exact₃`. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12) (per-object `A''`-node exactness)
theorem unTateQuotExact (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (n : ℤ) (hn : n ≤ -1)
    (hn1 : n + 1 ≤ -1)
    (V : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    (ShortComplex.mk ((unTateMiddlej A A'' j n hn).app V)
      ((unTateδLeg A' A A'' i j hij hexact hmono n hn hn1).app V)
      (by
        have h := unTateQuot_comp_zero A' A A'' i j hij hexact hmono n hn hn1
        have hV := NatTrans.congr_app h V
        simpa using hV)).Exact :=
  unTateQuot_leg_exact A' A A'' i j hij hexact hmono n V.obj V.2

end CFT.ClassFormations
