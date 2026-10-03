/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.TateLESBoundary
import CFT.ClassFormations.TateProfiniteTopologyLC
import CFT.ClassFormations.UNFlexibilityLimitTopology
import CFT.ClassFormations.UNResidualFaithfulLayerCompact
import CFT.ClassFormations.UNSurjectivityColumnBoundaryConeContinuity
import CFT.ClassFormations.FlexibilityLayerCompact
import CFT.ClassFormations.FlexibilityProjectionNaturality
import CFT.ClassFormations.WholeLayerCompact

/-!
# Part 9: continuity of the negative-range boundary `tateδLESNeg` (leg reduction)

Task `class-formations-6-5-5-5-3-4-3-3-1` (SCAFFOLD step of
`class-formations-6-5-5-5-3-4-3-3`, blueprint `\label{cf:tate-les-lc}`(i),
blueprint.tex ~7250–7356).

This module owns the machine-checked **reduction** of `Continuous tateδLESNeg`
(the `n ≤ -2` branch of the level-compact Tate connecting map) to four
independent per-leg continuity facts.  Recall (`tateδLESNeg_eq`,
`TateLESBoundary.lean`) that `tateδLESNeg` is the ModuleCat composite

    L1 : (flexibility hA'' (univNormFamily A'') … hn).hom
    L2 : limit.lift _ (unSurjColumnδCone A' A A'' i j … n hn hn1)
    L3 : (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
           ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n+1) hn1)).hom
    L4 : (flexibility hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono) … hn1).inv

from `tateProfinite A'' n` to `tateProfinite A' (n+1)`.  We fix three intermediate
topologies

* `t1` = `unUnivNormFlexibilityLimitTopology hA'' n hn` on the source flexibility
  limit vertex (`UNFlexibilityLimitTopology.lean`);
* `t2` = `restrictedResidualLimitTopology …` on the restricted cofinal limit,
  built as the coarsest topology making each restricted-limit projection
  continuous onto the per-object `unResidualFaithfulLayerTopology hA' hij U.obj
  (n+1)` (mirrors `UNFlexibleFamily.flexibilityLimitInducedTopology`);
* `t3` = `residualFlexLimitTopology …` on the full residual flexibility limit,
  the general-`FlexibleFamily` induced flexibility-limit topology built from the
  per-layer `flexLayerTopology` (`FlexibilityLayerCompact.lean`).

The general-`FlexibleFamily` analogue `FlexibleFamily.flexibilityLimitInducedTopology`
(and its projection continuity) is added here (mirroring the `UNFlexibleFamily`
version).

The four leg-continuity lemmas are stated as top-level theorems with `sorry`
bodies deferred to their proof children (`-3-3-2` … `-3-3-5`), and the assembled
theorem `tateδLESNeg_continuous` is proved by chaining the four legs with
`Continuous.comp` through `t1`, `t2`, `t3` after unfolding via `tateδLESNeg_eq`.
This reduction is genuinely lossy: the glue performs the composition/topology
bookkeeping, and each leg is a strictly smaller, self-contained continuity
obligation.

## Reuse

`unUnivNormFlexibilityLimitTopology`, `unResidualFaithfulLayerTopology`,
`flexLayerTopology`, `flexibility`, `tateProfiniteTopologyLC`, `tateδLESNeg_eq`,
`unNormImageSurjProperty_ι_initial`.
-/

open CategoryTheory CategoryTheory.Limits Representation CFT.ProfiniteCohomology
  CFT.Foundations

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## The general-`FlexibleFamily` induced flexibility-limit topology -/

namespace FlexibleFamily

variable {A : Rep k G} (F : FlexibleFamily A)

/-- **The inverse-limit topology on the flexibility limit vertex** for a general
`FlexibleFamily`.  Given a family `t U` of topologies on the diagram objects
`Θⁱ(G/U, A(U))`, this is the initial (coarsest) topology on the limit
`F.flexibilityLimit i hi` making every projection `F.flexibilityLimitπ i hi U`
continuous — the categorical inverse-limit topology.  Faithful analogue of
`UNFlexibleFamily.flexibilityLimitInducedTopology`. -/
-- blueprint.tex cf:flexibility (inverse-limit topology on the flexibility limit)
@[reducible] noncomputable def flexibilityLimitInducedTopology (i : ℤ) (hi : i ≤ -1)
    (t : ∀ U : OpenNormalSubgroup G,
      TopologicalSpace ((tateCohomologyFunctor i).obj (F.residualRep U))) :
    TopologicalSpace (F.flexibilityLimit i hi) :=
  ⨅ U : OpenNormalSubgroup G,
    TopologicalSpace.induced ⇑(F.flexibilityLimitπ i hi U).hom (t U)

omit [TotallyDisconnectedSpace G] in
/-- **Each flexibility-limit projection is continuous** for the inverse-limit
topology.  Immediate from `continuous_iInf_dom` / `continuous_induced_dom`.
Faithful analogue of `UNFlexibleFamily.flexibilityLimitπ_continuous`. -/
-- blueprint.tex cf:flexibility (flexibility-limit projections continuous)
theorem flexibilityLimitπ_continuous (i : ℤ) (hi : i ≤ -1)
    (t : ∀ U : OpenNormalSubgroup G,
      TopologicalSpace ((tateCohomologyFunctor i).obj (F.residualRep U)))
    (U : OpenNormalSubgroup G) :
    @Continuous _ _ (F.flexibilityLimitInducedTopology i hi t) (t U)
      ⇑(F.flexibilityLimitπ i hi U).hom := by
  refine @continuous_iInf_dom _ _ _ _
    (fun V => TopologicalSpace.induced ⇑(F.flexibilityLimitπ i hi V).hom (t V)) (t U) U ?_
  exact @continuous_induced_dom _ _ ⇑(F.flexibilityLimitπ i hi U).hom (t U)

end FlexibleFamily

/-! ## The three intermediate topologies for `tateδLESNeg` -/

/-- **`t2`: the restricted (cofinal) inverse-limit topology.**  The coarsest
topology on the restricted limit
`limit ((unNormImageSurjProperty A A'' j).ι ⋙ (unResidualFamily …).flexibilityDiagram
(n+1) hn1)` making each restricted-limit projection `limit.π _ U` continuous onto
the per-object residual-flexibility layer topology
`unResidualFaithfulLayerTopology hA' hij U.obj (n+1)`. -/
-- blueprint.tex cf:tate-les-lc(i) (restricted cofinal inverse-limit topology, target of L2)
@[reducible] noncomputable def restrictedResidualLimitTopology
    (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hA' : IsLevelCompact A') (n : ℤ) (hn1 : n + 1 ≤ -1) :
    TopologicalSpace ((limit ((unNormImageSurjProperty A A'' j).ι ⋙
      (unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1) :
      ModuleCat.{u} k)) :=
  ⨅ U : (unNormImageSurjProperty A A'' j).FullSubcategory,
    TopologicalSpace.induced
      ⇑(limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
          (unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1) U).hom
      (unResidualFaithfulLayerTopology hA' hij U.obj (n + 1))

/-- **`t3`: the full residual flexibility-limit topology.**  The general-
`FlexibleFamily` induced flexibility-limit topology on
`(flexibleFamilyResidual …).flexibilityLimit (n+1) hn1`, built from the per-layer
`flexLayerTopology`. -/
-- blueprint.tex cf:tate-les-lc(i) (full residual flexibility-limit topology, target of L3)
@[reducible] noncomputable def residualFlexLimitTopology
    (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (n : ℤ) (hn1 : n + 1 ≤ -1) :
    TopologicalSpace
      ((flexibleFamilyResidual A' A A'' i j hij hexact hmono).flexibilityLimit (n + 1) hn1) :=
  (flexibleFamilyResidual A' A A'' i j hij hexact hmono).flexibilityLimitInducedTopology
    (n + 1) hn1
    (fun U => flexLayerTopology hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
      U (n + 1))

/-! ## The four leg-continuity lemmas (proofs deferred to `-3-3-2` … `-3-3-5`) -/

/-- **Leg 1**: the source flexibility iso `.hom` is continuous from the transported
profinite topology to the source flexibility-limit topology `t1`. -/
-- blueprint.tex cf:tate-les-lc(i) (leg 1 continuity: source flexibility iso)
theorem tateδLESNeg_leg1_continuous (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1) :
    @Continuous _ _ (tateProfiniteTopologyLC A'' hA'' n (hn.trans (by norm_num)))
      (unUnivNormFlexibilityLimitTopology hA'' n hn)
      ⇑(flexibility hA'' (univNormFamily A'')
          (fun V => layerUniversalNorms_isClosed hA'' V) hn).hom := by
  -- `hij`, `hexact`, `hmono`, `hi`, `hj`, `h` are part of port-source's statement but unused here.
  have _ := hij; have _ := hexact; have _ := hmono; have _ := hi; have _ := hj; have _ := h
  classical
  -- Fix the source (transported profinite) topology `tsrc` and the target
  -- flexibility-limit topology `t1`.
  let t1 : TopologicalSpace ((univNormFamily A'').flexibilityLimit n hn) :=
    unUnivNormFlexibilityLimitTopology hA'' n hn
  let tsrc : TopologicalSpace ↥(tateProfinite A'' n) :=
    tateProfiniteTopologyLC A'' hA'' n (hn.trans (by norm_num))
  set I := flexibility hA'' (univNormFamily A'')
    (fun V => layerUniversalNorms_isClosed hA'' V) hn with hIdef
  -- The flexibility limit is compact for `t1`, and `Ĥⁿ(G,A'')` is Hausdorff for
  -- `tsrc`; this is the compact→Hausdorff engine that turns the continuous
  -- comparison bijection into a homeomorphism.
  have hcompact : @CompactSpace _ t1 :=
    unUnivNormFlexibilityLimitTopology_compactSpace hA'' n hn
  have hT2 : @T2Space _ tsrc :=
    t2Space_tateProfiniteLC A'' hA'' n (hn.trans (by norm_num))
  -- `flexibility.hom` is the inverse bijection of the comparison map `I.inv`
  -- (`= (univNormFamily A'').flexibilityComparison n hn`).  Package the ModuleCat
  -- iso as an `Equiv` `e : flexLimit ≃ Ĥⁿ(G,A'')` with `e = I.inv`.
  let e : (univNormFamily A'').flexibilityLimit n hn ≃ ↥(tateProfinite A'' n) :=
    { toFun := ⇑I.inv
      invFun := ⇑I.hom
      left_inv := fun x => by
        rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
      right_inv := fun x => by
        rw [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply] }
  -- The comparison map `e = I.inv` is continuous `t1 → tsrc`, by
  -- `continuous_into_tateProfiniteLC` reduced layerwise: for each `U` the composite
  -- `tateProfiniteπ U ∘ I.inv` equals `(inclusion U) ∘ flexibilityLimitπ U`
  -- (`flexibilityLimitπ_comp_inclusion`), a composition of the continuous
  -- flexibility-limit projection with the continuous layerwise inclusion.
  have hce : @Continuous _ _ t1 tsrc ⇑e := by
    change @Continuous _ _ t1 tsrc ⇑I.inv
    refine continuous_into_tateProfiniteLC A'' hA'' n (hn.trans (by norm_num)) ⇑I.inv ?_
    intro U
    have hπcont : @Continuous _ _ t1 (unLayerLayerTopology hA'' U n)
        ⇑((univNormFamily A'').flexibilityLimitπ n hn U).hom :=
      unUnivNormFamily_flexibilityLimitπ_continuous hA'' n hn U
    have hinclcont : @Continuous _ _ (unLayerLayerTopology hA'' U n)
        (wholeLayerTopology hA'' U n)
        ⇑((tateCohomologyFunctor n).map
            ((univNormFamily A'').inclusion U)).hom :=
      unLayer_continuous_inclusionLayerMap hA'' U n
    -- Continuity of the composite morphism `flexibilityLimitπ U ≫ inclusion U`.
    have hcont : @Continuous _ _ t1 (wholeLayerTopology hA'' U n)
        ⇑((univNormFamily A'').flexibilityLimitπ n hn U
            ≫ (tateCohomologyFunctor n).map
                ((univNormFamily A'').inclusion U)).hom := by
      rw [ModuleCat.hom_comp, LinearMap.coe_comp]
      exact @Continuous.comp _ _ _ t1 (unLayerLayerTopology hA'' U n)
        (wholeLayerTopology hA'' U n) _ _ hinclcont hπcont
    -- Morphism-level identity `I.inv ≫ tateProfiniteπ U = flexibilityLimitπ U ≫ inclusion U`
    -- (`I.inv` is `(univNormFamily A'').flexibilityComparison n hn` by `flexibility_inv`).
    have hmor : I.inv ≫ tateProfiniteπ A'' n (by omega) U
        = (univNormFamily A'').flexibilityLimitπ n hn U
            ≫ (tateCohomologyFunctor n).map
                ((univNormFamily A'').inclusion U) := by
      rw [hIdef, flexibility_inv]
      exact ((univNormFamily A'').flexibilityLimitπ_comp_inclusion n hn U).symm
    refine @Continuous.congr _ _ t1 (wholeLayerTopology hA'' U n) _ _ hcont (fun x => ?_)
    -- `(inclusion U) (flexibilityLimitπ U x) = tateProfiniteπ U (I.inv x)`.
    rw [← hmor, ModuleCat.comp_apply]
  -- A continuous bijection from a compact space to a Hausdorff space is a
  -- homeomorphism; its inverse `e.symm = I.hom` is therefore continuous.
  exact hce.continuous_symm_of_equiv_compact_to_t2

omit [TotallyDisconnectedSpace G] in
/-- **Leg 2**: `limit.lift` of the boundary cone `unSurjColumnδCone` is continuous
from the source flexibility-limit topology `t1` to the restricted-limit topology
`t2`.  Consumes the landed cone-leg datum `unSurjColumnδCone_π_app_continuous`
(`-1-3`) via the limit universal property. -/
-- blueprint.tex cf:tate-les-lc(i) (leg 2 continuity: limit.lift of the boundary cone)
theorem tateδLESNeg_leg2_continuous (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1) :
    @Continuous _ _ (unUnivNormFlexibilityLimitTopology hA'' n hn)
      (restrictedResidualLimitTopology A' A A'' i j hij hA' n hn1)
      ⇑(limit.lift _ (unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1)).hom := by
  -- `h` is part of port-source's statement but unused here.
  have _ := h
  -- `t2 = restrictedResidualLimitTopology = ⨅ U, induced (limit.π _ U).hom (layer U)`,
  -- so by `continuous_iInf_rng`/`continuous_induced_rng` it suffices, for each object
  -- `U` of the cofinal subcategory, that `⇑(limit.π _ U).hom ∘ ⇑(limit.lift _ cone).hom`
  -- is continuous into `unResidualFaithfulLayerTopology hA' hij U.obj (n+1)`.
  refine continuous_iInf_rng.2 (fun U => continuous_induced_rng.2 ?_)
  -- The composite is exactly the cone leg `(cone).π.app U` by `limit.lift_π`
  -- (categorical `lift ≫ π = π-of-cone`), whose continuity is the landed datum
  -- `unSurjColumnδCone_π_app_continuous` (`-1-3`).
  have hcone := unSurjColumnδCone_π_app_continuous A' A A'' i j hij hexact hmono
    hA' hA hA'' hi hj n hn hn1 U
  have key : ⇑(limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
        (unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1) U).hom ∘
        ⇑(limit.lift _ (unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1)).hom
      = ⇑((unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1).π.app U).hom := by
    -- `lift ≫ π = cone.π.app U` (`limit.lift_π`); push it through `⇑(·).hom` and
    -- unfold ModuleCat composition (`hom_comp` : `(f ≫ g).hom = g.hom.comp f.hom`).
    have h := congrArg (fun m : _ ⟶ _ => ⇑(ModuleCat.Hom.hom m))
      (limit.lift_π (unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1) U)
    rw [ModuleCat.hom_comp, LinearMap.coe_comp] at h
    exact h
  -- `rw`ing the goal builds a motive that fails at `instances` transparency (the
  -- induced-topology base carrier and the composite codomain agree only after a
  -- semireducible unfold), so transport `hcone` along `key` pointwise instead.
  -- The topologies are not instances, so `Continuous.congr` is applied with `@`.
  exact @Continuous.congr _ _ (unUnivNormFlexibilityLimitTopology hA'' n hn)
    (unResidualFaithfulLayerTopology hA' hij U.obj (n + 1)) _ _ hcone
    (fun x => (congrFun key x).symm)

omit [TotallyDisconnectedSpace G] in
/-- **Leg 3**: the cofinality `Functor.Initial.limitIso.hom` is continuous from the
restricted-limit topology `t2` to the full residual flexibility-limit topology
`t3`. -/
-- blueprint.tex cf:tate-les-lc(i) (leg 3 continuity: cofinality limitIso)
theorem tateδLESNeg_leg3_continuous (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1) :
    haveI := unNormImageSurjProperty_ι_initial A A'' j h
    @Continuous _ _ (restrictedResidualLimitTopology A' A A'' i j hij hA' n hn1)
      (residualFlexLimitTopology A' A A'' i j hij hexact hmono hA' n hn1)
      ⇑(Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
          ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)).hom := by
  -- `hi`, `hj`, `hn` are part of port-source's statement but unused here.
  have _ := hi; have _ := hj; have _ := hn
  have := unNormImageSurjProperty_ι_initial A A'' j h
  -- The target topology `t3` is the coarsest (initial) topology making every full
  -- residual flexibility-limit projection `FR.flexibilityLimitπ U` continuous, so
  -- continuity into `t3` reduces (via `continuous_iInf_rng`/`continuous_induced_rng`)
  -- to: for each `U`, the composite `FR.flexibilityLimitπ U ∘ limitIso.hom` is
  -- continuous from the restricted-limit topology `t2`.
  refine continuous_iInf_rng.mpr (fun U => continuous_induced_rng.mpr ?_)
  -- Cofinality: pick a subcategory object `W ≤ U`.  For `U` in the image of `ι`
  -- the composite is exactly a restricted projection; for a general `U` it factors
  -- as `transition_{W.obj ≤ U} ∘ (restricted projection at W)`.
  obtain ⟨S, hcof, hsurj⟩ := exists_cofinal_unNormImageSurj A A'' j h
  obtain ⟨V₀, hV₀S, hV₀le⟩ := hcof U
  set W : (unNormImageSurjProperty A A'' j).FullSubcategory :=
    ⟨V₀, hsurj V₀ hV₀S⟩ with hW
  have hWU : W.obj ≤ U := hV₀le
  -- The restricted-limit projection at `W` is continuous `t2 → layer W` (t2 is the
  -- coarsest topology making each restricted projection continuous).
  have hπ : @Continuous _ _
      (restrictedResidualLimitTopology A' A A'' i j hij hA' n hn1)
      (flexLayerTopology hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
        W.obj (n + 1))
      ⇑(limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
          (unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1) W).hom := by
    refine continuous_iInf_dom (i := W) ?_
    exact continuous_induced_dom
  -- The layer transition `W.obj → U` is continuous `layer W → layer U`
  -- (`flexLayer_continuous_transition` for `n+1 ≤ -2`, its `_negOne` complement at
  -- `n+1 = -1`).
  have htrans : @Continuous _ _
      (flexLayerTopology hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
        W.obj (n + 1))
      (flexLayerTopology hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
        U (n + 1))
      ⇑((flexibleFamilyResidual A' A A'' i j hij hexact hmono).transition hWU
          (n + 1) hn1).hom := by
    rcases eq_or_lt_of_le hn1 with heq | hlt
    · exact flexLayer_continuous_transition_negOne hA'
        (flexibleFamilyResidual A' A A'' i j hij hexact hmono) hWU (n + 1) hn1 heq
    · exact flexLayer_continuous_transition hA'
        (flexibleFamilyResidual A' A A'' i j hij hexact hmono) hWU (n + 1) hn1 (by omega)
  -- Compose: `transition ∘ (restricted projection at W)` is continuous `t2 → layer U`.
  have hcomp := @Continuous.comp _ _ _
    (restrictedResidualLimitTopology A' A A'' i j hij hA' n hn1)
    (flexLayerTopology hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
      W.obj (n + 1))
    (flexLayerTopology hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
      U (n + 1))
    _ _ htrans hπ
  -- The cofinality bridge (`unFlexibilityLimitRestrictedIso_hom_π`): composing the
  -- cofinality `limitIso.hom` with the full flexibility projection at `W.obj`
  -- recovers the restricted projection at `W`.  We keep the whole morphism
  -- identity inside the `unResidualFamily` flexibility API (its diagram/limit are
  -- *definitionally* those of `flexibleFamilyResidual`, but staying on one side
  -- keeps the intermediate composites type-correct at `instances` transparency).
  -- Work entirely with the *raw* limit API of the restricted flexibility diagram
  -- `Dun := (unResidualFamily …).flexibilityDiagram (n+1) hn1` (over which the
  -- cofinality `Functor.Initial.limitIso` is taken); its `flexibilityLimitπ`,
  -- `transition`, and layer topologies are definitionally the `flexibleFamilyResidual`
  -- ones, so the final `exact` bridges the two presentations by defeq while every
  -- intermediate composite stays type-correct at `instances` transparency.
  have hpre : (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
          ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)).inv
        ≫ limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
            (unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1) W
      = limit.π ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)
          W.obj :=
    limit.pre_π ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)
      (unNormImageSurjProperty A A'' j).ι W
  -- cofinal cone identity: `limitIso.hom ≫ limit.π Dun W.obj = limit.π (ι⋙Dun) W`.
  have hcompat : (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
          ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)).hom
        ≫ limit.π ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)
            W.obj
      = limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
          (unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1) W :=
    (Iso.eq_inv_comp _).mp hpre.symm
  -- Turn the cofinal cone identity plus the limit-cone step (`limit.w`) into the
  -- leg-3 morphism identity.
  have hmor : (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
            ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)).hom
        ≫ limit.π ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1) U
      = limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
            (unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1) W
        ≫ ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1).map
            (homOfLE hWU) :=
    calc (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
              ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)).hom
            ≫ limit.π ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1) U
        = (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
                ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)).hom
            ≫ (limit.π ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)
                W.obj
              ≫ ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1).map
                  (homOfLE hWU)) := by
            rw [limit.w]
      _ = ((Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
                ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)).hom
            ≫ limit.π ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)
                W.obj)
            ≫ ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1).map
                (homOfLE hWU) := (Category.assoc _ _ _).symm
      _ = limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
              (unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1) W
            ≫ ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1).map
                (homOfLE hWU) :=
        hcompat =≫ ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1).map
          (homOfLE hWU)
  -- Transfer `hcomp` along `hmor` (as underlying functions).  The topologies are
  -- explicit (not instances), so `Continuous.congr` is applied with `@`.
  refine @Continuous.congr _ _
    (restrictedResidualLimitTopology A' A A'' i j hij hA' n hn1)
    (flexLayerTopology hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
      U (n + 1))
    _ _ hcomp (fun x => ?_)
  have happ := congrArg ModuleCat.Hom.hom hmor
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at happ
  have happx := DFunLike.congr_fun happ x
  simp only [LinearMap.comp_apply] at happx
  exact happx.symm

/-- **Leg 4**: the target flexibility iso `.inv` is continuous from the full
residual flexibility-limit topology `t3` to the transported profinite topology on
the target. -/
-- blueprint.tex cf:tate-les-lc(i) (leg 4 continuity: target flexibility iso inverse)
theorem tateδLESNeg_leg4_continuous (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1) :
    @Continuous _ _ (residualFlexLimitTopology A' A A'' i j hij hexact hmono hA' n hn1)
      (tateProfiniteTopologyLC A' hA' (n + 1) (hn1.trans (by norm_num)))
      ⇑(flexibility hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
          (flexibleFamilyResidual_isClosed hij hexact hmono hA' hA hA'' hi hj) hn1).inv := by
  -- `h`, `hn` are part of port-source's statement but unused here.
  have _ := h; have _ := hn
  -- Abbreviate the residual `FlexibleFamily` and its closedness datum.
  set F := flexibleFamilyResidual A' A A'' i j hij hexact hmono with hF
  set hcl := flexibleFamilyResidual_isClosed hij hexact hmono hA' hA hA'' hi hj with hhcl
  -- Fix `t3` (the full residual flexibility-limit topology) as the source instance.
  let t3 : TopologicalSpace (F.flexibilityLimit (n + 1) hn1) :=
    residualFlexLimitTopology A' A A'' i j hij hexact hmono hA' n hn1
  -- The target is a `tateProfinite`, so reduce `Continuous L4` to layerwise continuity
  -- via the transported-topology universal property.
  refine continuous_into_tateProfiniteLC A' hA' (n + 1) (by omega)
    (⇑(flexibility hA' F hcl hn1).inv) (fun U => ?_)
  -- Projection-naturality of the flexibility iso, precomposed with its `.inv`:
  -- `.inv ≫ tateProfiniteπ = flexibilityLimitπ ≫ map (inclusion U)`.
  have hmor : (flexibility hA' F hcl hn1).inv
        ≫ tateProfiniteπ A' (n + 1) (by omega) U
      = F.flexibilityLimitπ (n + 1) hn1 U
        ≫ (tateCohomologyFunctor (n + 1)).map (F.inclusion U) := by
    rw [← flexibility_hom_comp_flexibilityLimitπ_comp_inclusion hA' F hcl hn1 U,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  -- Rewrite the layer projection of `L4` as `(map inclusion) ∘ flexibilityLimitπ`.
  have hfun : (fun x => (tateProfiniteπ A' (n + 1) (by omega) U)
        ((flexibility hA' F hcl hn1).inv x))
      = fun x => ((tateCohomologyFunctor (n + 1)).map (F.inclusion U))
          (F.flexibilityLimitπ (n + 1) hn1 U x) := by
    funext x
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, hmor]
  rw [hfun]
  -- `flexibilityLimitπ` is continuous `t3 → flexLayerTopology` (inverse-limit topology).
  have hπ : @Continuous _ _ t3 (flexLayerTopology hA' F U (n + 1))
      ⇑(F.flexibilityLimitπ (n + 1) hn1 U) :=
    F.flexibilityLimitπ_continuous (n + 1) hn1
      (fun V => flexLayerTopology hA' F V (n + 1)) U
  -- The per-layer inclusion `flexLayer → wholeLayer` is continuous (`i = n+1 ≤ -1`).
  have hincl : @Continuous _ _ (flexLayerTopology hA' F U (n + 1))
      (wholeLayerTopology hA' U (n + 1))
      ⇑((tateCohomologyFunctor (n + 1)).map (F.inclusion U)) :=
    flexLayer_continuous_inclusion hA' F U (n + 1) hn1
  exact @Continuous.comp _ _ _ t3 (flexLayerTopology hA' F U (n + 1))
    (wholeLayerTopology hA' U (n + 1)) _ _ hincl hπ

/-! ## The assembled continuity theorem -/

/-- **Continuity of the negative-range boundary `tateδLESNeg`** (blueprint
`\label{cf:tate-les-lc}`(i), `n ≤ -2` range).  The connecting map `tateδLESNeg` is
continuous from the transported profinite topology on `tateProfinite A'' n` to the
transported profinite topology on `tateProfinite A' (n+1)`.

Proof: unfold `tateδLESNeg` via `tateδLESNeg_eq` into the 4-leg ModuleCat composite
`L1 ≫ L2 ≫ L3 ≫ L4`, whose underlying function is `⇑L4.hom ∘ ⇑L3.hom ∘ ⇑L2.hom ∘
⇑L1.hom`, and chain the four leg-continuity lemmas with `Continuous.comp` through
the intermediate topologies `t1`, `t2`, `t3`. -/
-- blueprint.tex cf:tate-les-lc(i) (tateδLESNeg continuous for the transported topology)
theorem tateδLESNeg_continuous (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1) :
    @Continuous _ _ (tateProfiniteTopologyLC A'' hA'' n (hn.trans (by norm_num)))
      (tateProfiniteTopologyLC A' hA' (n + 1) (hn1.trans (by norm_num)))
      ⇑(tateδLESNeg A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1).hom := by
  have := unNormImageSurjProperty_ι_initial A A'' j h
  have h1 := tateδLESNeg_leg1_continuous A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1
  have h2 := tateδLESNeg_leg2_continuous A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1
  have h3 := tateδLESNeg_leg3_continuous A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1
  have h4 := tateδLESNeg_leg4_continuous A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1
  -- Chain the four legs with explicit intermediate topologies `t1`, `t2`, `t3`
  -- (they are not instances, so `Continuous.comp` is applied with `@`).
  let tsrc := tateProfiniteTopologyLC A'' hA'' n (hn.trans (by norm_num))
  let t1 := unUnivNormFlexibilityLimitTopology hA'' n hn
  let t2 := restrictedResidualLimitTopology A' A A'' i j hij hA' n hn1
  let t3 := residualFlexLimitTopology A' A A'' i j hij hexact hmono hA' n hn1
  let ttgt := tateProfiniteTopologyLC A' hA' (n + 1) (hn1.trans (by norm_num))
  have c21 := @Continuous.comp _ _ _ tsrc t1 t2 _ _ h2 h1
  have c321 := @Continuous.comp _ _ _ tsrc t2 t3 _ _ h3 c21
  have hcomp := @Continuous.comp _ _ _ tsrc t3 ttgt _ _ h4 c321
  rw [tateδLESNeg_eq]
  exact hcomp

end CFT.ClassFormations
