/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.TateLESBoundaryZeroSnakeTargetTopology
import CFT.ClassFormations.TateLESBoundaryZeroSnakeSourceTopology
import CFT.ClassFormations.TateLESBoundaryZeroSnakeDeltaContinuity
import CFT.ClassFormations.UNFlexibilityLimitTopology
import CFT.ClassFormations.UNSurjectivityColumnCofinal

/-!
# Leg A: continuity of the FACTORED limit-level connecting map `unSnakeδFactoredLimit`

Task `class-formations-6-5-5-5-3-4-3-2-3-2` (factored-limit-map leg / **Leg A** of the
snake terminal-boundary continuity `tateδZeroSnake_targetLeg_continuous`, blueprint
`\label{cf:tate-les-lc}`(i), terminal segment at `Θ⁰`, blueprint.tex ~7455–7470).

This module proves that the FACTORED limit-level connecting map
`unSnakeδFactoredLimit A' A A'' i j …` (`TateLESBoundaryZeroSnake.lean`) is continuous
from the source flexibility-limit topology
`t1 = unUnivNormFlexibilityLimitTopology hA'' (-1) (le_refl (-1))`
into the snake-target inverse-limit topology `t_tgt =
unSnakeTargetLimitTopology hA'` built by the prerequisite child `…-3-1`
(`TateLESBoundaryZeroSnakeTargetTopology.lean`).

## The reduction

Recall (`unSnakeδFactoredLimit`) that the map is the composite

    Leg 1 : `(Functor.Initial.limitIso ι Dsrc).inv`
    Leg 2 : `limMap (unSnakeδFactoredNatTrans …)`
    Leg 3 : `(Functor.Initial.limitIso ι Dtgt).hom`

with `Dsrc = (univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1))`,
`Dtgt = unSnakeTargetDiagram …`, and `ι = (unNormImageSurjProperty A A'' j).ι` the
cofinal `\UN`-surjectivity full subcategory inclusion (initial by
`unNormImageSurjProperty_ι_initial`).  We fix two intermediate inverse-limit
topologies on the restricted (cofinal) limits:

* `unSnakeSrcRestrLimitTopology` — the coarsest topology on `limit (ι ⋙ Dsrc)`
  making each restricted projection continuous onto the per-object source layer
  `unLayerLayerTopology hA'' U.obj (-1)`;
* `unSnakeTgtRestrLimitTopology` — the analogous restricted topology on
  `limit (ι ⋙ Dtgt)`, into the per-object snake-target layer
  `unSnakeTargetLayerTopology … hA' U.obj`.

Then:

* **Leg 1** (`…_leg1_continuous`) — the cofinality `limitIso.inv` is a
  restricted-projection homeomorphism leg: continuity reduces (via
  `continuous_iInf_rng`/`continuous_induced_rng` + `limit.pre_π`) to the source
  flexibility-limit projection continuity
  `unUnivNormFamily_flexibilityLimitπ_continuous`.  Proved here (sorry-free).
* **Leg 2** (`…_leg2_continuous`) — the `limMap` leg: continuity reduces (via
  `limMap_π`) to the per-`U` component continuity of `δ̄_U = unSnakeδFactored_U`,
  supplied by the datum `unSnakeδFactored_U_continuous` (this task's owned per-`U`
  obligation, deferred to child `…-3-2-1`).  Assembled here.
* **Leg 3** (`…_leg3_continuous`) — the cofinality `limitIso.hom`, the exact
  mirror of `tateδLESNeg_leg3_continuous` (`TateLESBoundaryNegContinuity.lean`);
  proof deferred to child `…-3-2-2`.

The assembled `unSnakeδFactoredLimit_continuous` composes the three legs with
`@Continuous.comp` through the two intermediate topologies.  This reduction is
genuinely **lossy**: the glue performs the composition/topology bookkeeping, Leg 1
is discharged in full, and the remaining obligations (the per-`U` δ̄_U datum and the
cofinality Leg 3) are strictly smaller, self-contained continuity facts.

## Reuse

`unSnakeTargetLayerTopology`, `unSnakeTargetLimitTopology`,
`unSnakeTargetDiagram` (`TateLESBoundaryZeroSnakeTargetTopology.lean`,
`TateLESBoundaryZeroSnake.lean`); `unUnivNormFlexibilityLimitTopology`,
`unUnivNormFamily_flexibilityLimitπ_continuous`, `unLayerLayerTopology`
(`UNFlexibilityLimitTopology.lean`, `UNCarrierHomologyCompact.lean`);
`unSnakeδFactoredLimit`, `unSnakeδFactoredNatTrans`, `unSnakeδFactored_U`,
`unNormImageSurjProperty_ι_initial`; the cofinality leg pattern
`tateδLESNeg_leg3_continuous` (`TateLESBoundaryNegContinuity.lean`).
-/

open CategoryTheory CategoryTheory.Limits Representation CFT.ProfiniteCohomology
  CFT.Foundations

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## The two restricted (cofinal) inverse-limit topologies -/

/-- **The restricted source flexibility-limit topology.**  The coarsest topology on
`limit (ι ⋙ Dsrc)` (`Dsrc = (univNormFamily A'').flexibilityDiagram (-1)`, `ι` the
cofinal `\UN`-surjectivity inclusion) making each restricted-limit projection
`limit.π (ι ⋙ Dsrc) U` continuous onto the per-object source layer topology
`unLayerLayerTopology hA'' U.obj (-1)`. -/
-- blueprint.tex cf:tate-les-lc(i) (restricted source flexibility-limit topology)
@[reducible] noncomputable def unSnakeSrcRestrLimitTopology (A A'' : Rep k G)
    (j : A ⟶ A'') (hA'' : IsLevelCompact A'') :
    TopologicalSpace ((limit ((unNormImageSurjProperty A A'' j).ι ⋙
      (univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1 : ℤ))) : ModuleCat.{u} k)) :=
  ⨅ U : (unNormImageSurjProperty A A'' j).FullSubcategory,
    TopologicalSpace.induced
      ⇑(limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
          (univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1 : ℤ))) U).hom
      (unLayerLayerTopology hA'' U.obj (-1))

/-- **The restricted snake-target inverse-limit topology.**  The coarsest topology on
`limit (ι ⋙ Dtgt)` (`Dtgt = unSnakeTargetDiagram …`) making each restricted-limit
projection continuous onto the per-object snake-target layer topology
`unSnakeTargetLayerTopology … hA' U.obj`. -/
-- blueprint.tex cf:tate-les-lc(i) (restricted snake-target inverse-limit topology)
@[reducible] noncomputable def unSnakeTgtRestrLimitTopology (A' A A'' : Rep k G)
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A') :
    TopologicalSpace ((limit ((unNormImageSurjProperty A A'' j).ι ⋙
      unSnakeTargetDiagram A' A A'' i j hij hexact hmono) : ModuleCat.{u} k)) :=
  ⨅ U : (unNormImageSurjProperty A A'' j).FullSubcategory,
    TopologicalSpace.induced
      ⇑(limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
          unSnakeTargetDiagram A' A A'' i j hij hexact hmono) U).hom
      (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U.obj)

/-! ## The per-`U` δ̄_U continuity datum (owned by this task; proof deferred to `…-3-2-1`) -/

omit [TotallyDisconnectedSpace G] in
/-- **The per-`U` factored connecting map `δ̄_U = unSnakeδFactored_U` is continuous**
from the source layer topology `unLayerLayerTopology hA'' U (-1)` (on
`Θ⁻¹(G/U, \UN_U(A''))`) into the snake-target layer topology
`unSnakeTargetLayerTopology … hA' U` (on `(A')^G/N_{G/U}A'(U)`).

This is the substantive per-`U` continuity datum of Leg A (the analogue of the
neg-branch cone datum `unSurjColumnδCone_π_app_continuous`); the source layer is
compact but *not* discrete, so this is a genuine obligation.

**Machine-checked reduction (route (a), quotient-map descent).**  The honest source
quotient epi `q_U = unSnakeQ A'' U : X(A'',U) ↠ Θ⁻¹(G/U, \UN_U(A''))` is a
topological quotient map: the source layer topology `unLayerLayerTopology hA'' U (-1)`
equals `coinduced ⇑q_U.hom (unSnakeSourceTopology A'' hA'' U)`
(`unLayerLayerTopology_eq_coinduced_unSnakeQ`, child `…-3-2-1-1`).  By
`continuous_coinduced_dom`, continuity of `δ̄_U` from that coinduced topology reduces
to continuity of `δ̄_U ∘ q_U`; and `q_U ≫ δ̄_U = unSnakeδ_U`
(`unSnakeδFactored_q_comp`), so the composite is the *unfactored* connecting map
`unSnakeδ_U` on the honest source `X(A'',U)`.  Its continuity from
`unSnakeSourceTopology` into the snake-target layer is `unSnakeδ_U_continuous`
(deferred to child `class-formations-6-5-5-5-3-4-3-2-3-2-1-2-3`; needs the level
compactness of `A` and continuity of the coefficient maps `i`, `j`, so those are
threaded in here as `hA`, `hi`, `hj`).  This glue discharges the coinduce descent and
the factored/unfactored bridge; the sole remaining obligation is the strictly smaller
unfactored continuity `unSnakeδ_U_continuous`. -/
-- blueprint.tex cf:tate-les-lc(i) (per-U factored connecting map δ̄_U continuous)
theorem unSnakeδFactored_U_continuous (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA'' : IsLevelCompact A'') (hA : IsLevelCompact A)
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (U : OpenNormalSubgroup G) (hsurj : UNNormImageSurjAt A A'' j U) :
    @Continuous _ _ (unLayerLayerTopology hA'' U (-1))
      (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U)
      ⇑(unSnakeδFactored_U A' A A'' i j hij hexact hmono U hsurj).hom := by
  -- The unfactored connecting map `unSnakeδ_U` is continuous from the honest source
  -- `X(A'',U)` (`unSnakeSourceTopology`) into the snake-target layer; deferred to the
  -- final-assembly child `…-3-2-1-2-3`.
  have hδ : @Continuous _ _ (unSnakeSourceTopology A'' hA'' U)
      (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U)
      ⇑(unSnakeδ_U A' A A'' i j hij hexact hmono U hsurj).hom :=
    unSnakeδ_U_continuous A' A A'' i j hij hexact hmono hA' hA hA'' hi hj U hsurj
  -- `q_U ≫ δ̄_U = unSnakeδ_U` (`unSnakeδFactored_q_comp`), as underlying functions.
  have hcomp : ⇑(unSnakeδFactored_U A' A A'' i j hij hexact hmono U hsurj).hom
        ∘ ⇑(unSnakeQ A'' U).hom
      = ⇑(unSnakeδ_U A' A A'' i j hij hexact hmono U hsurj).hom := by
    have h := unSnakeδFactored_q_comp A' A A'' i j hij hexact hmono U hsurj
    rw [← h, ModuleCat.hom_comp, LinearMap.coe_comp]
  -- Descend through the quotient-map coinduce identity, then reduce to `unSnakeδ_U`
  -- (the composite `δ̄_U ∘ q_U` equals `unSnakeδ_U` by `hcomp`; use `Continuous.congr`
  -- which matches up to defeq, sidestepping the `layerUniversalNormsRep` vs
  -- `residualRep` carrier discrepancy on `q_U`'s codomain).
  rw [unLayerLayerTopology_eq_coinduced_unSnakeQ A'' hA'' U]
  refine continuous_coinduced_dom.mpr ?_
  exact @Continuous.congr _ _ (unSnakeSourceTopology A'' hA'' U)
    (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U) _ _ hδ
    (fun x => (congrFun hcomp x).symm)

/-! ## The three legs -/

omit [TotallyDisconnectedSpace G] in
/-- **Leg 1**: the cofinality `Functor.Initial.limitIso.inv` is continuous from the
source flexibility-limit topology `t1` into the restricted source topology. -/
-- blueprint.tex cf:tate-les-lc(i) (Leg 1: cofinality limitIso.inv into restricted src)
theorem unSnakeδFactoredLimit_leg1_continuous (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA'' : IsLevelCompact A'') (h : UNSurjHyp A A'' j) :
    haveI := unNormImageSurjProperty_ι_initial A A'' j h
    @Continuous _ _ (unUnivNormFlexibilityLimitTopology hA'' (-1) (le_refl (-1 : ℤ)))
      (unSnakeSrcRestrLimitTopology A A'' j hA'')
      ⇑(Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
          ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1 : ℤ)))).inv := by
  have _ := hij
  have _ := hexact
  have _ := hmono
  have := unNormImageSurjProperty_ι_initial A A'' j h
  refine continuous_iInf_rng.2 (fun U => continuous_induced_rng.2 ?_)
  -- `limitIso.inv ≫ π (ι ⋙ Dsrc) U = π Dsrc U.obj = (unUnivNormFamily …).flexibilityLimitπ …`
  -- (`limit.pre_π`); its continuity `t1 → source layer` is
  -- `unUnivNormFamily_flexibilityLimitπ_continuous`.
  have hπ : @Continuous _ _ (unUnivNormFlexibilityLimitTopology hA'' (-1) (le_refl (-1 : ℤ)))
      (unLayerLayerTopology hA'' U.obj (-1))
      ⇑(limit.π ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1 : ℤ))) U.obj) :=
    unUnivNormFamily_flexibilityLimitπ_continuous hA'' (-1) (le_refl (-1 : ℤ)) U.obj
  have hpre : (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
          ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1 : ℤ)))).inv
        ≫ limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
            (univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1 : ℤ))) U
      = limit.π ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1 : ℤ))) U.obj :=
    limit.pre_π ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1 : ℤ)))
      (unNormImageSurjProperty A A'' j).ι U
  have key : ⇑(limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
          (univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1 : ℤ))) U).hom
        ∘ ⇑(Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
          ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1 : ℤ)))).inv.hom
      = ⇑(limit.π ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1 : ℤ))) U.obj).hom := by
    have hh := congrArg (fun m => ⇑(ModuleCat.Hom.hom m)) hpre
    rw [ModuleCat.hom_comp, LinearMap.coe_comp] at hh
    exact hh
  exact @Continuous.congr _ _
    (unUnivNormFlexibilityLimitTopology hA'' (-1) (le_refl (-1 : ℤ)))
    (unLayerLayerTopology hA'' U.obj (-1)) _ _ hπ (fun x => (congrFun key x).symm)

omit [TotallyDisconnectedSpace G] in
/-- **Leg 2**: the `limMap (unSnakeδFactoredNatTrans …)` is continuous from the
restricted source topology into the restricted snake-target topology.  Reduces (via
`limMap_π`) to the per-`U` δ̄_U datum `unSnakeδFactored_U_continuous`. -/
-- blueprint.tex cf:tate-les-lc(i) (Leg 2: limMap of δ̄_U, per-U reduction)
theorem unSnakeδFactoredLimit_leg2_continuous (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA'' : IsLevelCompact A'') (hA : IsLevelCompact A)
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) :
    @Continuous _ _ (unSnakeSrcRestrLimitTopology A A'' j hA'')
      (unSnakeTgtRestrLimitTopology A' A A'' i j hij hexact hmono hA')
      ⇑(limMap (unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono)) := by
  have _ := h
  refine continuous_iInf_rng.2 (fun U => continuous_induced_rng.2 ?_)
  -- source restricted projection at `U` is continuous into the source layer.
  have hπsrc : @Continuous _ _ (unSnakeSrcRestrLimitTopology A A'' j hA'')
      (unLayerLayerTopology hA'' U.obj (-1))
      ⇑(limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
          (univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1 : ℤ))) U).hom := by
    refine continuous_iInf_dom (i := U) ?_
    exact continuous_induced_dom
  -- the per-`U` δ̄_U datum.
  have hδ := unSnakeδFactored_U_continuous A' A A'' i j hij hexact hmono hA' hA'' hA hi hj U.obj U.2
  -- compose: `δ̄_U ∘ π^src_U` is continuous.
  have hcomp := @Continuous.comp _ _ _ (unSnakeSrcRestrLimitTopology A A'' j hA'')
    (unLayerLayerTopology hA'' U.obj (-1))
    (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U.obj) _ _ hδ hπsrc
  -- `limMap α ≫ π (ι ⋙ Dtgt) U = π (ι ⋙ Dsrc) U ≫ α.app U` (`limMap_π`), and
  -- `α.app U = δ̄_{U.obj}`, so the goal composite equals `δ̄_U ∘ π^src_U` pointwise.
  have hmp := limMap_π (unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono) U
  have key : ⇑(limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
          unSnakeTargetDiagram A' A A'' i j hij hexact hmono) U).hom
        ∘ ⇑(limMap (unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono)).hom
      = ⇑((unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono).app U).hom
        ∘ ⇑(limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
            (univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1 : ℤ))) U).hom := by
    have hh := congrArg (fun m => ⇑(ModuleCat.Hom.hom m)) hmp
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.coe_comp, LinearMap.coe_comp] at hh
    exact hh
  exact @Continuous.congr _ _ (unSnakeSrcRestrLimitTopology A A'' j hA'')
    (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U.obj) _ _ hcomp
    (fun x => (congrFun key x).symm)

omit [TotallyDisconnectedSpace G] in
/-- **Leg 3**: the cofinality `Functor.Initial.limitIso.hom` is continuous from the
restricted snake-target topology into the full snake-target inverse-limit topology
`t_tgt`.  Exact mirror of `tateδLESNeg_leg3_continuous`
(`TateLESBoundaryNegContinuity.lean`): reduce into `t_tgt` via
`continuous_iInf_rng`/`continuous_induced_rng`, pick a cofinal object `W ≤ U`, and use
the cofinality bridge (`limit.pre_π`) together with the snake-target transition
continuity (`unSnakeTargetTransition_continuous`).  Proved by child
`class-formations-6-5-5-5-3-4-3-2-3-2-2`. -/
-- blueprint.tex cf:tate-les-lc(i) (Leg 3: cofinality limitIso.hom into t_tgt)
-- Proof length (~60 lines): necessary as written — most lines restate the long
-- explicit-topology `@Continuous` types and the cofinality composites; the steps are
-- the generic "continuity into an `iInf` of induced topologies" reduction, one
-- cofinal object, one transition, one `limit.pre_π`/`limit.w` identity.  The general
-- lemma (continuity of `Functor.Initial.limitIso.hom` between inverse-limit topologies
-- built from layer topologies) would serve this and `tateδLESNeg_leg3_continuous`, but
-- the two use different layer-topology families; not extracted here.  Not circular;
-- the `hmor` calc was golfed to one `rw`.
theorem unSnakeδFactoredLimit_leg3_continuous (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (h : UNSurjHyp A A'' j) :
    haveI := unNormImageSurjProperty_ι_initial A A'' j h
    @Continuous _ _ (unSnakeTgtRestrLimitTopology A' A A'' i j hij hexact hmono hA')
      (unSnakeTargetLimitTopology A' A A'' i j hij hexact hmono hA')
      ⇑(Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
          (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)).hom := by
  have := unNormImageSurjProperty_ι_initial A A'' j h
  -- `t_tgt` is the coarsest topology making every full snake-target projection
  -- `limit.π (unSnakeTargetDiagram …) U` continuous, so continuity into `t_tgt`
  -- reduces (via `continuous_iInf_rng`/`continuous_induced_rng`) to: for each `U`,
  -- the composite `limit.π (Dtgt) U ∘ limitIso.hom` is continuous from the
  -- restricted-limit topology.
  refine continuous_iInf_rng.mpr (fun U => continuous_induced_rng.mpr ?_)
  -- Cofinality: pick a subcategory object `W ≤ U`.
  obtain ⟨S, hcof, hsurj⟩ := exists_cofinal_unNormImageSurj A A'' j h
  obtain ⟨V₀, hV₀S, hV₀le⟩ := hcof U
  set W : (unNormImageSurjProperty A A'' j).FullSubcategory :=
    ⟨V₀, hsurj V₀ hV₀S⟩ with hW
  have hWU : W.obj ≤ U := hV₀le
  -- The restricted-limit projection at `W` is continuous into the layer at `W.obj`.
  have hπ : @Continuous _ _
      (unSnakeTgtRestrLimitTopology A' A A'' i j hij hexact hmono hA')
      (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' W.obj)
      ⇑(limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
          unSnakeTargetDiagram A' A A'' i j hij hexact hmono) W).hom := by
    refine continuous_iInf_dom (i := W) ?_
    exact continuous_induced_dom
  -- The snake-target layer transition `W.obj → U` is continuous layer W → layer U.
  have htrans : @Continuous _ _
      (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' W.obj)
      (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U)
      ⇑(unSnakeTargetTransition A' A A'' i j hij hexact hmono hWU).hom :=
    unSnakeTargetTransition_continuous A' A A'' i j hij hexact hmono hA' hWU
  -- Compose: `transition ∘ (restricted projection at W)` is continuous into layer U.
  have hcomp := @Continuous.comp _ _ _
    (unSnakeTgtRestrLimitTopology A' A A'' i j hij hexact hmono hA')
    (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' W.obj)
    (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U)
    _ _ htrans hπ
  -- cofinal cone identity: `limitIso.hom ≫ limit.π Dtgt W.obj = limit.π (ι⋙Dtgt) W`
  -- (the cofinality bridge `limit.pre_π`, read through `limitIso.inv = limit.pre`).
  have hcompat : (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
          (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)).hom
        ≫ limit.π (unSnakeTargetDiagram A' A A'' i j hij hexact hmono) W.obj
      = limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
          unSnakeTargetDiagram A' A A'' i j hij hexact hmono) W :=
    (Iso.eq_inv_comp _).mp (limit.pre_π (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)
      (unNormImageSurjProperty A A'' j).ι W).symm
  -- Turn the cofinal cone identity plus the limit-cone step (`limit.w`) into the
  -- leg-3 morphism identity.
  have hmor : (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
            (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)).hom
        ≫ limit.π (unSnakeTargetDiagram A' A A'' i j hij hexact hmono) U
      = limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
            unSnakeTargetDiagram A' A A'' i j hij hexact hmono) W
        ≫ (unSnakeTargetDiagram A' A A'' i j hij hexact hmono).map (homOfLE hWU) := by
    rw [← limit.w _ (homOfLE hWU), ← Category.assoc, hcompat]
  -- Transfer `hcomp` along `hmor` (as underlying functions).  The topologies are
  -- explicit (not instances), so `Continuous.congr` is applied with `@`.
  refine @Continuous.congr _ _
    (unSnakeTgtRestrLimitTopology A' A A'' i j hij hexact hmono hA')
    (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U)
    _ _ hcomp (fun x => ?_)
  have happ := congrArg ModuleCat.Hom.hom hmor
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at happ
  have happx := DFunLike.congr_fun happ x
  simp only [LinearMap.comp_apply] at happx
  exact happx.symm

/-! ## The assembled Leg A -/

omit [TotallyDisconnectedSpace G] in
/-- **Leg A of `tateδZeroSnake_targetLeg_continuous`.**  The FACTORED limit-level
connecting map `unSnakeδFactoredLimit A' A A'' i j …` is continuous from the source
flexibility-limit topology `t1 = unUnivNormFlexibilityLimitTopology hA'' (-1)
(le_refl (-1))` into the snake-target inverse-limit topology
`t_tgt = unSnakeTargetLimitTopology hA'`.

Proof: `unSnakeδFactoredLimit = limitIso.inv ≫ limMap (natTrans) ≫ limitIso.hom`, so
`⇑unSnakeδFactoredLimit = ⇑limitIso.hom ∘ ⇑limMap ∘ ⇑limitIso.inv` definitionally, and
`@Continuous.comp` through the two restricted intermediate topologies chains Leg 1,
Leg 2, Leg 3. -/
-- blueprint.tex cf:tate-les-lc(i) (Leg A: unSnakeδFactoredLimit continuous t1 → t_tgt)
theorem unSnakeδFactoredLimit_continuous (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA'' : IsLevelCompact A'') (hA : IsLevelCompact A)
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) :
    @Continuous _ _ (unUnivNormFlexibilityLimitTopology hA'' (-1) (le_refl (-1 : ℤ)))
      (unSnakeTargetLimitTopology A' A A'' i j hij hexact hmono hA')
      ⇑(unSnakeδFactoredLimit A' A A'' i j hij hexact hmono h) := by
  have := unNormImageSurjProperty_ι_initial A A'' j h
  -- `unSnakeδFactoredLimit` is the composite of the three legs; expose it.
  change @Continuous _ _ (unUnivNormFlexibilityLimitTopology hA'' (-1) (le_refl (-1 : ℤ)))
      (unSnakeTargetLimitTopology A' A A'' i j hij hexact hmono hA')
      ⇑((Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
            ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1 : ℤ)))).inv
        ≫ limMap (unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono)
        ≫ (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
            (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)).hom)
  exact @Continuous.comp _ _ _
    (unUnivNormFlexibilityLimitTopology hA'' (-1) (le_refl (-1 : ℤ)))
    (unSnakeTgtRestrLimitTopology A' A A'' i j hij hexact hmono hA')
    (unSnakeTargetLimitTopology A' A A'' i j hij hexact hmono hA') _ _
    (unSnakeδFactoredLimit_leg3_continuous A' A A'' i j hij hexact hmono hA' h)
    (@Continuous.comp _ _ _
      (unUnivNormFlexibilityLimitTopology hA'' (-1) (le_refl (-1 : ℤ)))
      (unSnakeSrcRestrLimitTopology A A'' j hA'')
      (unSnakeTgtRestrLimitTopology A' A A'' i j hij hexact hmono hA') _ _
      (unSnakeδFactoredLimit_leg2_continuous A' A A'' i j hij hexact hmono hA' hA'' hA hi hj h)
      (unSnakeδFactoredLimit_leg1_continuous A' A A'' i j hij hexact hmono hA'' h))

end CFT.ClassFormations
