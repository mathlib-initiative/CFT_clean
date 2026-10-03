/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.TateLESBoundaryZeroSnake
import CFT.ClassFormations.InvariantsCompact
import CFT.ClassFormations.TateProfiniteTopologyLC
import CFT.ClassFormations.DeflationTermCompact
import CFT.ClassFormations.LayerTateZeroIso

/-!
# The snake-target inverse-limit topology `t_tgt` and the target-reconciliation leg

Task `class-formations-6-5-5-5-3-4-3-2-3-1` (Leg B of the snake terminal-boundary
continuity `tateδZeroSnake_targetLeg_continuous`, blueprint `\label{cf:tate-les-lc}`(i),
terminal segment at `Θ⁰`, blueprint.tex ~7455–7470).

This module owns the **intermediate-topology design** for the snake target and the
**target-reconciliation-iso continuity leg**:

1. `unSnakeTargetLayerTopology` — the per-`U` layer topology on the snake-target
   level object `unSnakeTarget … U = (A')^G / N_{G/U}A'(U) = coker(unResidualNorm)`.
   It is the quotient (coinduced) topology of the compact Hausdorff invariants
   `(A')^G` (`invariantsTopology`) under the cokernel projection `cokernel.π`.  It
   is compact (quotient of the compact `(A')^G`) and Hausdorff (quotient by the
   **closed** submodule `range(unResidualNorm … U)`, closedness supplied by
   `unResidualNorm_range_isClosed`).

2. `unSnakeTargetLimitTopology` (= `t_tgt`) — the inverse-limit topology on
   `unSnakeTargetLimit … = varprojlim_U ((A')^G/N_{G/U}A'(U))`, the coarsest
   topology making every limit projection `limit.π (unSnakeTargetDiagram …) U`
   continuous onto the per-`U` layer topology of (1).  It is `CompactSpace`
   (closed embedding into the compact product of the layers) and `T2Space`.
   Mirrors `restrictedResidualLimitTopology` /
   `unUnivNormFlexibilityLimitTopology` (`TateLESBoundaryNegContinuity.lean`,
   `UNFlexibilityLimitTopology.lean`).

3. `tateδZeroSnakeTargetIso_hom_continuous` — the Leg-B continuity theorem: the
   degree-`0` target identification `(tateδZeroSnakeTargetIso …).hom` is continuous
   from `t_tgt` into the transported profinite topology
   `tateProfiniteTopologyLC A' hA' 0`.  Statement committed; its proof is the one
   remaining obligation of this task (`sorry -- proof:
   class-formations-6-5-5-5-3-4-3-2-3-1`), building on the infrastructure of (1)–(2).

## Reuse

`invariantsTopology`, `invariants_compactSpace`, `invariants_t2Space`,
`invariants_topologicalAddGroup` (`InvariantsCompact.lean`);
`unResidualNorm_range_isClosed`, `unSnakeTargetTransition_cokernelπ`,
`unSnakeTargetDiagram`, `unSnakeTargetLimit`, `tateδZeroSnakeTargetIso`
(`TateLESBoundaryZeroSnake.lean`); `ModuleCat.cokernelIsoRangeQuotient`;
`tateProfiniteTopologyLC` (`TateProfiniteTopologyLC.lean`).  Compactness/Hausdorff
proofs mirror `unUnivNormFlexibilityLimitTopology_compactSpace` /
`unUnivNormFlexibilityLimitTopology_t2Space`.
-/

open CategoryTheory CategoryTheory.Limits Representation CFT.ProfiniteCohomology
  CFT.Foundations

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## The per-`U` snake-target layer topology -/

/-- **The per-`U` snake-target layer topology** on
`unSnakeTarget … U = (A')^G / N_{G/U}A'(U) = coker(unResidualNorm … U)`
(blueprint `cf:tate-les-lc`(i), ~7455–7470).  It is the quotient (coinduced)
topology of the compact Hausdorff invariants `(A')^G` (`invariantsTopology hA'`)
under the categorical cokernel projection `cokernel.π (ofHom (unResidualNorm …))`.
Mirrors `wholeQuotTopology` / `unResidualFaithfulLayerTopology`. -/
-- blueprint.tex cf:tate-les-lc(i) (compact quotient topology on `(A')^G/N_{G/U}A'(U)`)
@[reducible] noncomputable def unSnakeTargetLayerTopology (A' A A'' : Rep k G)
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    (U : OpenNormalSubgroup G) :
    TopologicalSpace (unSnakeTarget A' A A'' i j hij hexact hmono U) :=
  TopologicalSpace.coinduced
    ⇑(cokernel.π (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono U))).hom
    (invariantsTopology hA')

omit [TotallyDisconnectedSpace G] in
/-- The cokernel projection `(A')^G → (A')^G/N_{G/U}A'(U)` is continuous for the
layer topology (it is the defining coinduced map). -/
-- blueprint.tex cf:tate-les-lc(i) (cokernel projection continuous)
theorem unSnakeTargetLayer_π_continuous (A' A A'' : Rep k G)
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    (U : OpenNormalSubgroup G) :
    @Continuous _ _ (invariantsTopology hA')
      (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U)
      ⇑(cokernel.π (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono U))).hom :=
  continuous_coinduced_rng

omit [TotallyDisconnectedSpace G] in
/-- **The snake-target layer is compact** for the layer topology: it is the
continuous surjective (epi) image of the compact invariants `(A')^G`
(`invariants_compactSpace`). -/
-- blueprint.tex cf:tate-les-lc(i) (snake-target layer compact)
theorem unSnakeTargetLayerTopology_compactSpace (A' A A'' : Rep k G)
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    (U : OpenNormalSubgroup G) :
    @CompactSpace _ (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U) := by
  let tI := invariantsTopology hA'
  let tL := unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U
  have : @CompactSpace _ tI := invariants_compactSpace hA'
  have hsurj : Function.Surjective
      ⇑(cokernel.π (ModuleCat.ofHom
        (unResidualNorm A' A A'' i j hij hexact hmono U))).hom :=
    (ModuleCat.epi_iff_surjective
      (cokernel.π (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono U)))).1
      inferInstance
  exact @Function.Surjective.compactSpace _ _ tI tL _
    (unSnakeTargetLayer_π_continuous A' A A'' i j hij hexact hmono hA' U) _ hsurj

set_option maxHeartbeats 400000 in
-- Budget: the cokernel-iso transport (`cokernelIsoRangeQuotient` is a heavy
-- `colimit.isoColimitCocone`) elaborates above the default heartbeat budget; 400000
-- is under the transport-API policy ceiling and mirrors the flexibility-layer analogues.
omit [TotallyDisconnectedSpace G] in
/-- **The snake-target layer is Hausdorff** for the layer topology: it is the
quotient of the topological additive group `(A')^G` by the **closed** submodule
`range(unResidualNorm … U)` (`unResidualNorm_range_isClosed`, closedness deferred
to `…-2-4-1-3-1`).  Proved by transporting `T2` from the concrete quotient
`(A')^G ⧸ range` across the cokernel iso `ModuleCat.cokernelIsoRangeQuotient`. -/
-- blueprint.tex cf:tate-les-lc(i) (snake-target layer Hausdorff)
theorem unSnakeTargetLayerTopology_t2Space (A' A A'' : Rep k G)
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (U : OpenNormalSubgroup G) :
    @T2Space _ (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U) := by
  let tI := invariantsTopology hA'
  let tL := unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U
  have := invariants_topologicalAddGroup hA'
  -- The residual-norm range is closed in `(A')^G` (blueprint `cf:tate-les-lc`(i):
  -- the level-compact ambient `A` with continuous maps `hi`/`hj` are needed for
  -- `unResidualNorm_range_isClosed`; see task `…-2-4-1-3-1`).
  have hcl : IsClosed (SetLike.coe (LinearMap.range
      (unResidualNorm A' A A'' i j hij hexact hmono U))) :=
    unResidualNorm_range_isClosed A' A A'' i j hij hexact hmono hA' hA hA'' hi hj U
  -- The concrete quotient `QU = (A')^G ⧸ range` and its quotient topology.
  let tQ : TopologicalSpace
      (↥(invariants A'.ρ) ⧸ LinearMap.range (unResidualNorm A' A A'' i j hij hexact hmono U)) :=
    QuotientModule.Quotient.topologicalSpace _
  have hT3 : @T3Space _ tQ :=
    Submodule.t3_quotient_of_isClosed (LinearMap.range
      (unResidualNorm A' A A'' i j hij hexact hmono U))
  have hT2Q : @T2Space _ tQ := inferInstance
  -- The cokernel iso `unSnakeTarget … U ≅ ModuleCat.of k QU`.
  set iso := ModuleCat.cokernelIsoRangeQuotient
    (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono U)) with hiso
  -- `iso.hom` is injective (mono in `ModuleCat`).
  have hinj : Function.Injective ⇑iso.hom.hom :=
    (ModuleCat.mono_iff_injective iso.hom).1 inferInstance
  -- `iso.hom` is continuous `tL → tQ`: through the coinduced universal property it
  -- reduces to `iso.hom ∘ cokernel.π = mkQ` (`cokernel_π_cokernelIsoRangeQuotient_hom`),
  -- and `mkQ` is continuous.
  have hcont : @Continuous _ _ tL tQ ⇑iso.hom.hom := by
    refine continuous_coinduced_dom.mpr ?_
    refine (Submodule.continuous_mkQ (LinearMap.range
      (unResidualNorm A' A A'' i j hij hexact hmono U))).congr (fun x => ?_)
    exact (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom_apply
      (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono U)) x).symm
  exact @T2Space.of_injective_continuous _ _ tL tQ _ _ hinj hcont

/-! ## The snake-target inverse-limit topology `t_tgt` -/

/-- **The snake-target inverse-limit topology `t_tgt`** on
`unSnakeTargetLimit … = varprojlim_U ((A')^G/N_{G/U}A'(U))` (blueprint
`cf:tate-les-lc`(i)).  The coarsest topology making every limit projection
`limit.π (unSnakeTargetDiagram …) U` continuous onto the per-`U` layer topology
`unSnakeTargetLayerTopology … U`.  Mirrors `restrictedResidualLimitTopology`. -/
-- blueprint.tex cf:tate-les-lc(i) (snake-target inverse-limit topology `t_tgt`)
@[reducible] noncomputable def unSnakeTargetLimitTopology (A' A A'' : Rep k G)
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A') :
    TopologicalSpace ↥(unSnakeTargetLimit A' A A'' i j hij hexact hmono) :=
  ⨅ U : OpenNormalSubgroup G,
    TopologicalSpace.induced
      ⇑(limit.π (unSnakeTargetDiagram A' A A'' i j hij hexact hmono) U).hom
      (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U)

omit [TotallyDisconnectedSpace G] in
/-- **Each snake-target limit projection is continuous** for `t_tgt`. -/
-- blueprint.tex cf:tate-les-lc(i) (snake-target limit projections continuous)
theorem unSnakeTargetLimitTopology_π_continuous (A' A A'' : Rep k G)
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    (U : OpenNormalSubgroup G) :
    @Continuous _ _ (unSnakeTargetLimitTopology A' A A'' i j hij hexact hmono hA')
      (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U)
      ⇑(limit.π (unSnakeTargetDiagram A' A A'' i j hij hexact hmono) U).hom := by
  refine @continuous_iInf_dom _ _ _ _
    (fun V => TopologicalSpace.induced
      ⇑(limit.π (unSnakeTargetDiagram A' A A'' i j hij hexact hmono) V).hom
      (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' V))
    (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U) U ?_
  exact @continuous_induced_dom _ _ _
    (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U)

omit [TotallyDisconnectedSpace G] in
/-- **Continuity of the snake-target level transition** `N_{G/·}`-quotient map
`(A')^G/N_{G/V}A'(V) → (A')^G/N_{G/U}A'(U)` (for `V ≤ U`) for the layer
topologies.  Via the coinduced universal property it reduces to
`transition ∘ cokernel.π_V = cokernel.π_U` (`unSnakeTargetTransition_cokernelπ`),
which is continuous. -/
-- blueprint.tex cf:tate-les-lc(i) (snake-target transition continuous)
theorem unSnakeTargetTransition_continuous (A' A A'' : Rep k G)
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    @Continuous _ _ (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' V)
      (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U)
      ⇑(unSnakeTargetTransition A' A A'' i j hij hexact hmono h).hom := by
  let tI := invariantsTopology hA'
  let tU := unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U
  refine continuous_coinduced_dom.mpr ?_
  -- `transition ∘ π_V = π_U` pointwise (`unSnakeTargetTransition_cokernelπ`).
  have hfun : ⇑(unSnakeTargetTransition A' A A'' i j hij hexact hmono h).hom
        ∘ ⇑(cokernel.π (ModuleCat.ofHom
          (unResidualNorm A' A A'' i j hij hexact hmono V))).hom
      = ⇑(cokernel.π (ModuleCat.ofHom
          (unResidualNorm A' A A'' i j hij hexact hmono U))).hom := by
    funext c
    exact unSnakeTargetTransition_cokernelπ A' A A'' i j hij hexact hmono h c
  rw [hfun]
  exact unSnakeTargetLayer_π_continuous A' A A'' i j hij hexact hmono hA' U

omit [TotallyDisconnectedSpace G] in
/-- **The snake-target limit is Hausdorff** for `t_tgt`.  The projection map into
the product of the per-layer Hausdorff spaces is injective (limit extensionality)
and continuous componentwise. -/
-- blueprint.tex cf:tate-les-lc(i) (snake-target limit Hausdorff)
theorem unSnakeTargetLimitTopology_t2Space (A' A A'' : Rep k G)
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j) :
    @T2Space _ (unSnakeTargetLimitTopology A' A A'' i j hij hexact hmono hA') := by
  let tlim := unSnakeTargetLimitTopology A' A A'' i j hij hexact hmono hA'
  let tlay : ∀ U : OpenNormalSubgroup G,
      TopologicalSpace (unSnakeTarget A' A A'' i j hij hexact hmono U) :=
    fun U => unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U
  have hT2 : ∀ U : OpenNormalSubgroup G, @T2Space _ (tlay U) :=
    fun U => unSnakeTargetLayerTopology_t2Space A' A A'' i j hij hexact hmono hA' hA hA'' hi hj U
  let tpi : TopologicalSpace (∀ U : OpenNormalSubgroup G,
      unSnakeTarget A' A A'' i j hij hexact hmono U) := Pi.topologicalSpace
  have : @T2Space _ tpi := Pi.t2Space
  refine @T2Space.of_injective_continuous _ _ tlim tpi _
    (fun x U => (limit.π (unSnakeTargetDiagram A' A A'' i j hij hexact hmono) U).hom x) ?_ ?_
  · intro x y hxy
    apply Concrete.limit_ext (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)
    intro U
    exact congrFun hxy U
  · exact @continuous_pi _ _ _ tlim tlay _
      (fun U => unSnakeTargetLimitTopology_π_continuous A' A A'' i j hij hexact hmono hA' U)

omit [TotallyDisconnectedSpace G] in
/-- **The snake-target limit is compact** for `t_tgt` (blueprint `cf:tate-les-lc`(i)).
Method (mirroring `unUnivNormFlexibilityLimitTopology_compactSpace`): the injective
continuous projection map `e x = fun U => (limit.π (unSnakeTargetDiagram …) U).hom x`
embeds the categorical limit into the product `∏_U ((A')^G/N_{G/U}A'(U))` of the
per-layer *compact* layer topologies (`unSnakeTargetLayerTopology_compactSpace`,
Tychonoff).  Its image is the closed set of compatible families (closed as an
intersection of equalizers of the continuous transitions
`unSnakeTargetTransition_continuous` into the Hausdorff layers), so `e` is a closed
embedding into the compact product, hence the limit is compact. -/
-- blueprint.tex cf:tate-les-lc(i) (snake-target limit compact)
theorem unSnakeTargetLimitTopology_compactSpace (A' A A'' : Rep k G)
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j) :
    @CompactSpace _ (unSnakeTargetLimitTopology A' A A'' i j hij hexact hmono hA') := by
  let tlim := unSnakeTargetLimitTopology A' A A'' i j hij hexact hmono hA'
  let t : ∀ U : OpenNormalSubgroup G,
      TopologicalSpace (unSnakeTarget A' A A'' i j hij hexact hmono U) :=
    fun U => unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U
  let tpi : TopologicalSpace (∀ U : OpenNormalSubgroup G,
      unSnakeTarget A' A A'' i j hij hexact hmono U) := Pi.topologicalSpace
  have hpiCompact : @CompactSpace _ tpi :=
    @Pi.compactSpace (OpenNormalSubgroup G)
      (fun U => unSnakeTarget A' A A'' i j hij hexact hmono U) t
      (fun U => unSnakeTargetLayerTopology_compactSpace A' A A'' i j hij hexact hmono hA' U)
  set D := unSnakeTargetDiagram A' A A'' i j hij hexact hmono with hD
  let e : ↥(unSnakeTargetLimit A' A A'' i j hij hexact hmono) →
      (∀ U : OpenNormalSubgroup G, unSnakeTarget A' A A'' i j hij hexact hmono U) :=
    fun x U => (limit.π D U).hom x
  -- underlying-type limit is the sections of the forgetful diagram
  let tM := isLimitOfPreserves (forget (ModuleCat.{u} k)) (limit.isLimit D)
  let eqv := Types.isLimitEquivSections tM
  have hexv : ∀ x, e x = (eqv x : (D ⋙ forget (ModuleCat.{u} k)).sections).val := by
    intro x
    funext U
    exact (Types.isLimitEquivSections_apply tM U x).symm
  have hrange : Set.range e = {y | y ∈ (D ⋙ forget (ModuleCat.{u} k)).sections} := by
    ext y
    simp only [Set.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      rw [hexv x]
      exact (eqv x).2
    · intro hy
      exact ⟨eqv.symm ⟨y, hy⟩, by rw [hexv (eqv.symm ⟨y, hy⟩), Equiv.apply_symm_apply]⟩
  have hset : {y : (∀ U : OpenNormalSubgroup G,
        unSnakeTarget A' A A'' i j hij hexact hmono U) |
        y ∈ (D ⋙ forget (ModuleCat.{u} k)).sections}
      = ⋂ (V : OpenNormalSubgroup G) (U : OpenNormalSubgroup G) (h : V ≤ U),
          {y | ⇑(unSnakeTargetTransition A' A A'' i j hij hexact hmono h).hom (y V) = y U} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hy V U h
      exact hy (homOfLE h)
    · intro hy V U f
      exact hy V U (leOfHom f)
  have hclosed : IsClosed (Set.range e) := by
    rw [hrange.trans hset]
    refine isClosed_iInter fun V => ?_
    refine isClosed_iInter fun U => ?_
    refine isClosed_iInter fun h => ?_
    have : @T2Space _ (t U) :=
      unSnakeTargetLayerTopology_t2Space A' A A'' i j hij hexact hmono hA' hA hA'' hi hj U
    exact isClosed_eq
      ((unSnakeTargetTransition_continuous A' A A'' i j hij hexact hmono hA' h).comp
        (continuous_apply V))
      (continuous_apply U)
  have hind : tlim = @TopologicalSpace.induced _ _ e tpi := by
    change (⨅ U : OpenNormalSubgroup G,
        TopologicalSpace.induced ⇑(limit.π D U).hom
          (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U))
      = @TopologicalSpace.induced _ _ e
          (⨅ U : OpenNormalSubgroup G, TopologicalSpace.induced (fun y => y U) (t U))
    rw [induced_iInf]
    refine iInf_congr fun U => ?_
    rw [induced_compose]
    rfl
  have hinj : Function.Injective e := by
    intro x y hxy
    apply Concrete.limit_ext D
    intro U
    exact congrFun hxy U
  have hce : @Topology.IsClosedEmbedding _ _ tlim tpi e :=
    { toIsEmbedding := { toIsInducing := ⟨hind⟩, injective := hinj }
      isClosed_range := hclosed }
  exact @Topology.IsClosedEmbedding.compactSpace _ _ tlim tpi hpiCompact e hce

/-! ## Leg B: continuity of the target-reconciliation identification -/

/-- **The comparison quotient `q_U`** of the deg-`0` snake target layer
(blueprint `cf:tate-les-lc`(i), target reconciliation at `Θ⁰`).  The per-`U` snake
target `unSnakeTarget … U = coker(unResidualNorm … U)` is a quotient of `(A')^G`
by the *residual* norm image `range(unResidualNorm … U)`; the `\UN`-layer Tate
quotient `layerTateZero A' U = (A')^G / (normImage A' U ∩ (A')^G)` is the quotient
by the *larger* submodule `(normImage A' U).comap (invariants A'.ρ).subtype`.  Since
`range(unResidualNorm … U) ⊆ (normImage A' U).comap …` (`unResidualNorm_mem_normImage`),
the layer projection `mkQ : (A')^G → layerTateZero A' U` factors through the
cokernel, giving the comparison quotient `q_U`, characterised by
`q_U ∘ cokernel.π = mkQ` (`cokernel.π_desc`). -/
-- blueprint.tex cf:tate-les-lc(i) (comparison quotient `coker(unResidualNorm) → layerTateZero`)
noncomputable def unSnakeTargetLayerToTateZero (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G) :
    unSnakeTarget A' A A'' i j hij hexact hmono U ⟶ ModuleCat.of k (layerTateZero A' U) :=
  cokernel.desc (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono U))
    (ModuleCat.ofHom ((normImage A' U).comap (invariants A'.ρ).subtype).mkQ)
    (by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun x => ?_
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_zero,
        LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      rw [Submodule.mem_comap, Submodule.subtype_apply]
      exact unResidualNorm_mem_normImage A' A A'' i j hij hexact hmono U x)

omit [TotallyDisconnectedSpace G] in
/-- Characterisation `q_U ∘ cokernel.π = mkQ` of the comparison quotient. -/
-- blueprint.tex cf:tate-les-lc(i) (`q_U ∘ cokernel.π = mkQ`)
theorem unSnakeTargetLayerToTateZero_cokernelπ (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (c : invariants A'.ρ) :
    (unSnakeTargetLayerToTateZero A' A A'' i j hij hexact hmono U).hom
        ((cokernel.π (ModuleCat.ofHom
          (unResidualNorm A' A A'' i j hij hexact hmono U))).hom c)
      = ((normImage A' U).comap (invariants A'.ρ).subtype).mkQ c := by
  have h : cokernel.π (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono U))
        ≫ unSnakeTargetLayerToTateZero A' A A'' i j hij hexact hmono U
      = ModuleCat.ofHom ((normImage A' U).comap (invariants A'.ρ).subtype).mkQ :=
    cokernel.π_desc _ _ _
  have h2 := congrArg (fun m => m.hom c) h
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    Submodule.mkQ_apply] at h2
  exact h2

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Continuity of the coefficient identity `(invariantsOfInvariantsEquiv …).symm`
at the profinite base.**  The `Fintype`-free analogue of
`continuous_invariantsInclToFixed` (`DeflationTermCompact.lean`), whose ambient
group is required to be *finite*.  Here the base group `G` is profinite, so
`invariantsInclToFixed` (a finite-group notion needing `[Fintype G]`) is
unavailable; we instead use the `k`-linear identification
`(invariantsOfInvariantsEquiv A' U).symm : (A')^G → ((A')^U)^{G/U}`, which has the
same underlying-vector map.  The proof is identical to the finite case: peel both
`invariantsTopology`s down to their defining induced layers and identify the
underlying map with the action of `1 : G` (`hA'.continuous_sigmaMap`). -/
-- blueprint.tex cf:tate-les-lc(i) (coefficient identity continuity, profinite base)
theorem continuous_invariantsInclToFixed_base (A' : Rep k G) (hA' : IsLevelCompact A')
    (U : OpenNormalSubgroup G) :
    @Continuous _ _ (invariantsTopology hA')
      (invariantsTopology (interLevelCompact A' U hA'))
      ⇑(invariantsOfInvariantsEquiv A' U.toSubgroup).symm := by
  have hcond : ∀ w : G, w ∈ preimSub U (⊤ : OpenSubgroup (G ⧸ U.toSubgroup)) →
      (1 : G)⁻¹ * w * 1 ∈ (⊤ : OpenSubgroup G) := fun w _ => Subgroup.mem_top _
  refine continuous_induced_rng.mpr ?_
  refine continuous_induced_rng.mpr ?_
  have hg : @Continuous _ _ (hA'.topology (⊤ : OpenSubgroup G))
      (hA'.topology (preimSub U (⊤ : OpenSubgroup (G ⧸ U.toSubgroup))))
      ⇑(sigmaMap A' (1 : G) hcond) :=
    hA'.continuous_sigmaMap (⊤ : OpenSubgroup G)
      (preimSub U (⊤ : OpenSubgroup (G ⧸ U.toSubgroup))) (1 : G) hcond
  have he : @Continuous _ _ (invariantsTopology hA')
      (hA'.topology (⊤ : OpenSubgroup G)) ⇑(invariantsEquivTop A') :=
    continuous_induced_dom
  have hcomp : @Continuous _ _ (invariantsTopology hA')
      (hA'.topology (preimSub U (⊤ : OpenSubgroup (G ⧸ U.toSubgroup))))
      (⇑(sigmaMap A' (1 : G) hcond) ∘ ⇑(invariantsEquivTop A')) :=
    @Continuous.comp _ _ _ (invariantsTopology hA') (hA'.topology (⊤ : OpenSubgroup G))
      (hA'.topology (preimSub U (⊤ : OpenSubgroup (G ⧸ U.toSubgroup)))) _ _ hg he
  exact @Continuous.congr _ _ (invariantsTopology hA')
    (hA'.topology (preimSub U (⊤ : OpenSubgroup (G ⧸ U.toSubgroup))))
    _ _ hcomp (fun x => by
      apply Subtype.ext
      change (A'.ρ (1 : G)) (x : A') = (x : A')
      rw [map_one, Module.End.one_apply])

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Layer-morphism continuity (child `…-3-1-1-2`).**  The fixed layer morphism
`q_U` post-composed with `(profiniteLayerTateZeroIso A' U).inv` is continuous from
the per-`U` snake-target layer topology `unSnakeTargetLayerTopology … U` into the
compact-Hausdorff whole-layer topology `wholeLayerTopology hA' U 0`.

Proof route (recorded for the child): `unSnakeTargetLayerTopology … U` is coinduced
from `invariantsTopology hA'` via `cokernel.π`, so by `continuous_coinduced_dom` it
suffices to prove continuity of the composite with `cokernel.π`, which by
`unSnakeTargetLayerToTateZero_cokernelπ` is `c ↦ (profiniteLayerTateZeroIso A' U).inv
(mkQ c)` from `invariantsTopology hA'` (compact) into `wholeLayerTopology` (compact
Hausdorff).  `mkQ` into the `layerTateZero A' U` topology is continuous; the deg-`0`
layer identification `(profiniteLayerTateZeroIso A' U).inv` continuity into
`wholeLayerTopology` is transported across `wholeLayerHomologyEquiv`/
`profiniteLayerTateZeroIso` (both compact Hausdorff, `continuous_symm_of_equiv_compact_to_t2`). -/
-- blueprint.tex cf:tate-les-lc(i) (layer-morphism continuity `q_U ≫ iso.inv`)
theorem unSnakeTargetLayerToTateZero_continuous (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    (U : OpenNormalSubgroup G) :
    @Continuous _ _ (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U)
      (wholeLayerTopology hA' U 0)
      (fun z => (profiniteLayerTateZeroIso A' U).inv
        ((unSnakeTargetLayerToTateZero A' A A'' i j hij hexact hmono U) z)) := by
  -- `B = (A')^U` (the deg-`0` layer coefficient) with its transferred level-compact
  -- structure; `tI`/`tB` are the invariants topologies, `tNorm` the universal-norm
  -- presentation quotient, `twhole` the target compact-Hausdorff whole-layer topology.
  set B := Rep.quotientToInvariants A' U.toSubgroup with hB
  set hlcB := interLevelCompact A' U hA' with hhlcB
  let tI : TopologicalSpace (invariants A'.ρ) := invariantsTopology hA'
  let tB : TopologicalSpace (invariants B.ρ) := invariantsTopology hlcB
  let tNorm : TopologicalSpace (invariants B.ρ ⧸ normSubmodule B) :=
    TopologicalSpace.coinduced ⇑(normSubmodule B).mkQ tB
  let twhole : TopologicalSpace ((_root_.tateCohomologyFunctor 0).obj B) :=
    wholeLayerTopology hA' U 0
  have hcompact : @CompactSpace _ twhole := wholeLayerTopology_compactSpace hA' U 0
  have hAGB : @IsTopologicalAddGroup _ tB _ := invariants_topologicalAddGroup hlcB
  have : U.toSubgroup.Normal := U.isNormal'
  -- `tNorm` is Hausdorff: the quotient of the compact-Hausdorff topological additive
  -- group `(A')^{G/U}`-invariants of `B` by the closed submodule `normSubmodule B`.
  -- Closedness is transported from the closed denominator `N_{G/U}(A')^U ∩ (A')^G`
  -- (`tateZeroDenom_isClosed`) across the `invariantsOfInvariantsEquiv` homeomorphism.
  -- Mirrors `interLayerInvariantsQuot_t2Space` (`DeflationTermCompact.lean`).
  have hT2 : @T2Space _ tNorm := by
    have hcompA' : @CompactSpace _ tI := invariants_compactSpace hA'
    have hT2B : @T2Space _ tB := invariants_t2Space hlcB
    have hincl : @Continuous _ _ tI tB
        ⇑(invariantsOfInvariantsEquiv A' U.toSubgroup).symm :=
      continuous_invariantsInclToFixed_base A' hA' U
    let e : invariants A'.ρ ≃ invariants B.ρ :=
      (invariantsOfInvariantsEquiv A' U.toSubgroup).symm.toEquiv
    have hcont_e : @Continuous _ _ tI tB ⇑e := hincl
    let homeo : @Homeomorph _ _ tI tB := hcont_e.homeoOfEquivCompactToT2
    have hE : @Continuous _ _ tB tI
        ⇑(invariantsOfInvariantsEquiv A' U.toSubgroup) := homeo.symm.continuous
    have hRHSclosed : @IsClosed _ tI
        (SetLike.coe ((normImage A' U).comap (invariants A'.ρ).subtype)) :=
      tateZeroDenom_isClosed hA' U
    have hpre : SetLike.coe (normSubmodule B)
        = ⇑(invariantsOfInvariantsEquiv A' U.toSubgroup) ⁻¹'
            (SetLike.coe ((normImage A' U).comap (invariants A'.ρ).subtype)) := by
      ext x
      simp only [Set.mem_preimage, SetLike.mem_coe]
      constructor
      · intro hx
        have hmap : (invariantsOfInvariantsEquiv A' U.toSubgroup) x
            ∈ (normSubmodule B).map
                (invariantsOfInvariantsEquiv A' U.toSubgroup).toLinearMap :=
          Submodule.mem_map_of_mem hx
        rw [normSubmodule_map_eq] at hmap
        exact hmap
      · intro hx
        have hmem : (invariantsOfInvariantsEquiv A' U.toSubgroup) x
            ∈ (normSubmodule B).map
                (invariantsOfInvariantsEquiv A' U.toSubgroup).toLinearMap := by
          rw [normSubmodule_map_eq]; exact hx
        obtain ⟨y, hy, hyx⟩ := hmem
        have hxy : x = y :=
          (invariantsOfInvariantsEquiv A' U.toSubgroup).injective hyx.symm
        rwa [hxy]
    have hclosed : @IsClosed _ tB (SetLike.coe (normSubmodule B)) := by
      rw [hpre]; exact hRHSclosed.preimage hE
    have h3 := @Submodule.t3_quotient_of_isClosed k (invariants B.ρ) _ _ _ tB
        (normSubmodule B) _ hclosed
    exact @T25Space.t2Space _ _ (@T3Space.t25Space _ _ h3)
  -- The inverse presentation iso `(tateCohomologyZeroIso B).inv` is continuous
  -- `tNorm → twhole` by the compact→T2 homeomorphism inversion of the forward
  -- presentation continuity `continuous_tateCohomologyZeroIso_hom_wholeLayer`.
  have hhom : @Continuous _ _ twhole tNorm ⇑(tateCohomologyZeroIso B).hom :=
    continuous_tateCohomologyZeroIso_hom_wholeLayer (A := A') (V := U) hA' U
  let epres : ((_root_.tateCohomologyFunctor 0).obj B) ≃ (invariants B.ρ ⧸ normSubmodule B) :=
    { toFun := ⇑(tateCohomologyZeroIso B).hom
      invFun := ⇑(tateCohomologyZeroIso B).inv
      left_inv := fun x => by
        rw [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
      right_inv := fun x => by
        rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply] }
  have hinvcont : @Continuous _ _ tNorm twhole ⇑(tateCohomologyZeroIso B).inv :=
    @Continuous.continuous_symm_of_equiv_compact_to_t2 _ _ twhole tNorm hcompact hT2
      epres hhom
  -- The reshaped source map `ψ = inv_pres ∘ mkQ ∘ invariantsInclToFixed`.
  have hψ : @Continuous _ _ tI twhole
      (fun c => ⇑(tateCohomologyZeroIso B).inv
        ((normSubmodule B).mkQ
          ((invariantsOfInvariantsEquiv A' U.toSubgroup).symm c))) := by
    have h1 : @Continuous _ _ tI tB
        ⇑(invariantsOfInvariantsEquiv A' U.toSubgroup).symm :=
      continuous_invariantsInclToFixed_base A' hA' U
    have h2 : @Continuous _ _ tB tNorm ⇑(normSubmodule B).mkQ :=
      continuous_coinduced_rng
    exact hinvcont.comp (h2.comp h1)
  -- The iso-inverse acts through the presentation inverse and the quotient transport.
  have hisoinv : ∀ x, (profiniteLayerTateZeroIso A' U).inv x
      = ⇑(tateCohomologyZeroIso B).inv ((layerTateZeroQuotEquiv A' U).symm x) := by
    intro x
    rw [profiniteLayerTateZeroIso, Iso.trans_inv, ModuleCat.comp_apply,
      LinearEquiv.toModuleIso_inv]
    rfl
  -- `tL` is coinduced from `tI` via `cokernel.π`; reduce to `ψ` and reconcile.
  refine continuous_coinduced_dom.mpr (hψ.congr (fun c => ?_))
  rw [Function.comp_apply, hisoinv]
  congr 1
  -- `(layerTateZeroQuotEquiv).symm (q_U (cokernel.π c)) = mkQ (invariantsInclToFixed c)`.
  rw [show (unSnakeTargetLayerToTateZero A' A A'' i j hij hexact hmono U)
        ((cokernel.π (ModuleCat.ofHom
          (unResidualNorm A' A A'' i j hij hexact hmono U))).hom c)
      = ((normImage A' U).comap (invariants A'.ρ).subtype).mkQ c from
    unSnakeTargetLayerToTateZero_cokernelπ A' A A'' i j hij hexact hmono U c]
  rw [layerTateZeroQuotEquiv, Submodule.Quotient.equiv_symm]
  rfl

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Leg-B target morphism identity (child `…-3-1-1-1`).**  For every element `x`
of the snake-target limit, the deg-`0` layer projection of the target
identification factors through the comparison quotient `q_U` and the deg-`0` layer
iso:
`tateProfiniteπ A' 0 U ∘ (tateδZeroSnakeTargetIso …).hom
  = (profiniteLayerTateZeroIso A' U).inv ∘ q_U ∘ limit.π (unSnakeTargetDiagram …) U`.

This is the algebraic (topology-free) morphism identity of the roadmap: precompose
both sides with the surjection `unSnakeTargetInvLimIso.inv ∘ ofHom
unSnakeTargetDiagLinear` (`unSnakeTargetDiagLinear_surjective`) and check on
invariants `c` via the cone-leg law `limit.isoLimitCone_inv_π` and the diagonal
compatibilities `unSnakeTargetDiagLinear_apply`, `unSnakeTargetLayerToTateZero_cokernelπ`,
`tateZeroDiagLinear`. -/
-- blueprint.tex cf:tate-les-lc(i) (Leg-B target morphism identity)
theorem tateδZeroSnakeTargetIso_hom_layer_eq (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (U : OpenNormalSubgroup G)
    (x : ↥(unSnakeTargetLimit A' A A'' i j hij hexact hmono)) :
    (tateProfiniteπ A' 0 (le_refl (0 : ℤ)) U)
        ((tateδZeroSnakeTargetIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).hom x)
      = (profiniteLayerTateZeroIso A' U).inv
          ((unSnakeTargetLayerToTateZero A' A A'' i j hij hexact hmono U)
            ((limit.π (unSnakeTargetDiagram A' A A'' i j hij hexact hmono) U).hom x)) := by
  -- Unfold `Φ := (tateδZeroSnakeTargetIso …).hom` as the composite of the
  -- reconciling iso with `(tateProfiniteZeroIsoQuot A' hA').symm`.
  have hΦ : (tateδZeroSnakeTargetIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).hom
      = (unSnakeTargetInvLimIso A' A A'' i j hij hexact hmono).hom
        ≫ (unSnakeTargetLinearQuotEquiv A' A A'' i j hij hexact hmono hA'
              hA hA'' hi hj).toModuleIso.hom
        ≫ (tateZeroLinearQuotEquiv A' hA').toModuleIso.inv
        ≫ (tateProfiniteZeroInvLimIso A').inv := by
    simp only [tateδZeroSnakeTargetIso, unSnakeTargetReconcileIso, tateProfiniteZeroIsoQuot,
      Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc]
  -- Cone-leg law for the snake-target inverse-limit iso.
  have hleg : (unSnakeTargetInvLimIso A' A A'' i j hij hexact hmono).inv
        ≫ limit.π (unSnakeTargetDiagram A' A A'' i j hij hexact hmono) U
      = ModuleCat.ofHom (unSnakeTargetLimitSubEval A' A A'' i j hij hexact hmono U) := by
    simp only [unSnakeTargetInvLimIso]
    exact limit.isoLimitCone_inv_π _ U
  -- Cone-leg law for the degree-`0` profinite Tate inverse-limit iso (with the
  -- degree-`0` identification eqToHom cancellation).
  have hleg2 : (tateProfiniteZeroInvLimIso A').inv
        ≫ tateProfiniteπ A' 0 (le_refl (0 : ℤ)) U
      = ModuleCat.ofHom (tateZeroLimitSubEval A' (OrderDual.toDual U))
          ≫ (profiniteLayerTateZeroIso A' U).inv := by
    simp only [tateProfiniteZeroInvLimIso, tateProfiniteπ, Iso.trans_inv, eqToIso.inv,
      Category.assoc]
    exact limit.isoLimitCone_inv_π _ U
  -- Element-form of the two cone-leg laws.
  have hlegE : ∀ z, (limit.π (unSnakeTargetDiagram A' A A'' i j hij hexact hmono) U).hom
        ((unSnakeTargetInvLimIso A' A A'' i j hij hexact hmono).inv.hom z)
      = unSnakeTargetLimitSubEval A' A A'' i j hij hexact hmono U z := by
    intro z
    have h := congrArg (fun m => ModuleCat.Hom.hom m z) hleg
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h
  have hleg2E : ∀ z, (tateProfiniteπ A' 0 (le_refl (0 : ℤ)) U).hom
        ((tateProfiniteZeroInvLimIso A').inv.hom z)
      = (profiniteLayerTateZeroIso A' U).inv.hom
          (tateZeroLimitSubEval A' (OrderDual.toDual U) z) := by
    intro z
    have h := congrArg (fun m => ModuleCat.Hom.hom m z) hleg2
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h
  -- Diagonal compatibility: both quotient equivalences send `c ↦ [c]`.
  have hdiag : ∀ c : invariants A'.ρ,
      (tateZeroLinearQuotEquiv A' hA').symm
        (unSnakeTargetLinearQuotEquiv A' A A'' i j hij hexact hmono hA' hA hA'' hi hj
          (unSnakeTargetDiagLinear A' A A'' i j hij hexact hmono c))
      = tateZeroDiagLinear A' c := by
    intro c
    apply (tateZeroLinearQuotEquiv A' hA').injective
    rw [LinearEquiv.apply_symm_apply]
    simp only [unSnakeTargetLinearQuotEquiv, tateZeroLinearQuotEquiv, LinearEquiv.trans_apply,
      LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.quotEquivOfEq_mk]
  -- The constant diagonal families are constant (definitional).
  have htzd : ∀ (d : invariants A'.ρ) (V : (OpenNormalSubgroup G)ᵒᵈ),
      (tateZeroDiagLinear A' d).1 V = Submodule.Quotient.mk d := fun _ _ => rfl
  -- `q_U` sends the residual cokernel class of `d` to `[d]` (coercion form).
  have hqU : ∀ d : invariants A'.ρ,
      (unSnakeTargetLayerToTateZero A' A A'' i j hij hexact hmono U)
        ((cokernel.π (ModuleCat.ofHom
          (unResidualNorm A' A A'' i j hij hexact hmono U))).hom d)
      = Submodule.Quotient.mk d := fun d =>
    unSnakeTargetLayerToTateZero_cokernelπ A' A A'' i j hij hexact hmono U d
  -- Reduce `x` to the diagonal of an invariant `c` (the diagonal is surjective).
  obtain ⟨c, hc⟩ := unSnakeTargetDiagLinear_surjective A' A A'' i j hij hexact hmono hA'
    hA hA'' hi hj ((unSnakeTargetInvLimIso A' A A'' i j hij hexact hmono).hom x)
  have hx : (unSnakeTargetInvLimIso A' A A'' i j hij hexact hmono).inv
        (unSnakeTargetDiagLinear A' A A'' i j hij hexact hmono c) = x := by
    rw [hc]; exact ModuleCat.inv_hom_apply _ x
  -- Element-form of `Φ.hom x` (breaking the composite by hand to dodge the
  -- `unSnakeTargetLimit`/`limit` transparency gap that stalls `simp`'s `comp_apply`).
  have hΦx : (tateδZeroSnakeTargetIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).hom x
      = (tateProfiniteZeroInvLimIso A').inv (tateZeroDiagLinear A' c) := by
    rw [hΦ, ← hx, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.hom_inv_apply]
    congr 1
    simp only [LinearEquiv.toModuleIso]
    exact hdiag c
  rw [hΦx, ← hx]
  simp only [hleg2E, hlegE, tateZeroLimitSubEval_apply, unSnakeTargetLimitSubEval_apply,
    unSnakeTargetDiagLinear_apply, hqU, htzd]
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Per-`U` layerwise continuity of the Leg-B target identification** (blueprint
`cf:tate-les-lc`(i), target reconciliation at `Θ⁰`).  For each open normal `U`,
the degree-`0` layer projection of the target identification,
`tateProfiniteπ A' 0 U ∘ (tateδZeroSnakeTargetIso …).hom`, is continuous from the
snake-target inverse-limit topology `t_tgt` (`unSnakeTargetLimitTopology`) into the
compact-Hausdorff layer topology `wholeLayerTopology hA' U 0` on
`Θ⁰(G/U, (A')^U) = (tateCohomologyFunctor 0).obj (Rep.quotientToInvariants A' U)`.

This is the layerwise heart of the Leg-B continuity, isolated by the
inverse-limit reduction `continuous_into_tateProfiniteLC` in
`tateδZeroSnakeTargetIso_hom_continuous`.  Proof deferred to the strictly smaller
grand-child `class-formations-6-5-5-5-3-4-3-2-3-1-1`.

### Roadmap for the deferred proof (derived; recorded for the next worker).

Write `Φ := (tateδZeroSnakeTargetIso …).hom
  = unSnakeTargetInvLimIso.hom ≫ (unSnakeTargetLinearQuotEquiv).toModuleIso.hom
    ≫ (tateZeroLinearQuotEquiv A' hA').toModuleIso.inv
    ≫ tateProfiniteZeroInvLimIso.inv`
(unfolding `tateδZeroSnakeTargetIso`, `unSnakeTargetReconcileIso`,
`tateProfiniteZeroIsoQuot`).  The target claim reduces to a **morphism identity**

    `Φ ≫ tateProfiniteπ A' 0 U
      = limit.π (unSnakeTargetDiagram …) U ≫ q_U ≫ (profiniteLayerTateZeroIso A' U).inv`

where `q_U : unSnakeTarget … U = coker(unResidualNorm U) ⟶
  ModuleCat.of k (layerTateZero A' U)` is the comparison quotient induced by
`range(unResidualNorm … U) ⊆ (normImage A' U).comap (invariants A'.ρ).subtype`
(`unResidualNorm_mem_normImage`), characterised by `q_U ∘ cokernel.π = mkQ`.
The two continuous pieces then compose: `limit.π (unSnakeTargetDiagram) U` is
continuous `t_tgt → unSnakeTargetLayerTopology U`
(`unSnakeTargetLimitTopology_π_continuous`), and the fixed layer morphism
`q_U ≫ (profiniteLayerTateZeroIso A' U).inv : unSnakeTarget U → Θ⁰(G/U,(A')^U)` is
continuous `unSnakeTargetLayerTopology U → wholeLayerTopology hA' U 0` (both
compact Hausdorff).

Proof of the morphism identity: both sides are morphisms out of
`unSnakeTargetLimit`; precompose with the surjection
`unSnakeTargetInvLimIso.inv ∘ (ofHom unSnakeTargetDiagLinear)` (surjective by
`unSnakeTargetDiagLinear_surjective`, `unSnakeTargetInvLimIso` an iso), reducing
to: for all `c ∈ invariants A'.ρ`,
`(profiniteLayerTateZeroIso A' U).inv (mk c)` on both sides.  On the LHS this uses
the cone-leg law `tateProfiniteZeroInvLimIso.inv ≫ tateProfiniteπ A' 0 U =
tateZeroLimitSubEval U ≫ (profiniteLayerTateZeroIso A' U).inv`
(`limit.isoLimitCone_inv_π` + `tateProfiniteπ` def) together with the diagonal
compatibility `(tateZeroLinearQuotEquiv A' hA').symm
(unSnakeTargetLinearQuotEquiv (unSnakeTargetDiagLinear c)) = tateZeroDiagLinear A' c`
(both `quotKerEquivOfSurjective` computations sending `c ↦ [c]`); on the RHS it
uses `limit.π (unSnakeTargetDiagram) U ∘ unSnakeTargetInvLimIso.inv =
unSnakeTargetLimitSubEval U` and `(unSnakeTargetDiagLinear c).val U = cokernel.π c`
(`unSnakeTargetDiagLinear_apply`), then `q_U (cokernel.π c) = mk c`.

The layer-morphism continuity has no reusable infra yet: `q_U` continuity is
`continuous_coinduced_dom` (unSnakeTargetLayerTopology is coinduced from
`invariantsTopology` via `cokernel.π`) reduced to continuity of `mkQ` into the
`layerTateZero A' U` topology; and `(profiniteLayerTateZeroIso A' U).inv`
continuity into `wholeLayerTopology` must be transported across
`wholeLayerHomologyEquiv`/`profiniteLayerTateZeroIso` — both compact-Hausdorff, so
the compact→Hausdorff engine (`continuous_symm_of_equiv_compact_to_t2`) is
available for the iso leg. -/
-- blueprint.tex cf:tate-les-lc(i) (Leg B: per-`U` layerwise target continuity, deg 0)
theorem tateδZeroSnakeTargetIso_hom_layer_continuous (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (U : OpenNormalSubgroup G) :
    @Continuous _ _ (unSnakeTargetLimitTopology A' A A'' i j hij hexact hmono hA')
      (wholeLayerTopology hA' U 0)
      (fun x => (tateProfiniteπ A' 0 (le_refl (0 : ℤ)) U)
        ((tateδZeroSnakeTargetIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).hom x)) := by
  -- **Machine-checked reduction glue.**  Factor the layer projection as the
  -- comparison-quotient layer morphism `q_U ≫ (profiniteLayerTateZeroIso A' U).inv`
  -- (`unSnakeTargetLayerToTateZero_continuous`, child `…-1-1-2`) precomposed with the
  -- continuous limit projection `limit.π (unSnakeTargetDiagram …) U`
  -- (`unSnakeTargetLimitTopology_π_continuous`).  The pointwise factorisation is the
  -- Leg-B target morphism identity (`tateδZeroSnakeTargetIso_hom_layer_eq`, child
  -- `…-1-1-1`).
  let tlim := unSnakeTargetLimitTopology A' A A'' i j hij hexact hmono hA'
  let tlay := unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U
  let twhole := wholeLayerTopology hA' U 0
  refine ((unSnakeTargetLayerToTateZero_continuous A' A A'' i j hij hexact hmono hA' U).comp
    (unSnakeTargetLimitTopology_π_continuous A' A A'' i j hij hexact hmono hA' U)).congr
    (fun x => ?_)
  exact (tateδZeroSnakeTargetIso_hom_layer_eq A' A A'' i j hij hexact hmono
    hA' hA hA'' hi hj U x).symm

omit [TotallyDisconnectedSpace G] in
/-- **Leg B of the snake terminal-boundary continuity** (blueprint
`cf:tate-les-lc`(i), target reconciliation at `Θ⁰`).  The degree-`0` target
identification `(tateδZeroSnakeTargetIso A' A A'' i j … hA').hom` is continuous
from the snake-target inverse-limit topology `t_tgt`
(`unSnakeTargetLimitTopology`) into the transported profinite topology
`tateProfiniteTopologyLC A' hA' 0` on `tateProfinite A' 0`.

`tateδZeroSnakeTargetIso = unSnakeTargetReconcileIso ≪≫
(tateProfiniteZeroIsoQuot A' hA').symm`.  Route: reduce into
`tateProfiniteTopologyLC A' hA' 0` via `continuous_into_tateProfiniteLC` to per-`U`
layerwise continuity (`tateδZeroSnakeTargetIso_hom_layer_continuous`, the strictly
smaller grand-child `…-3-1-1`), which discharges the inverse-limit-assembly half
of the argument here and machine-checks it. -/
-- blueprint.tex cf:tate-les-lc(i) (Leg B: target-reconciliation-iso continuity, deg 0)
theorem tateδZeroSnakeTargetIso_hom_continuous (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j) :
    @Continuous _ _ (unSnakeTargetLimitTopology A' A A'' i j hij hexact hmono hA')
      (tateProfiniteTopologyLC A' hA' 0 (le_refl (0 : ℤ)))
      ⇑(tateδZeroSnakeTargetIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).hom := by
  -- **Machine-checked reduction to per-`U` layerwise continuity.**  The map lands
  -- INTO `tateProfinite A' 0`, whose transported topology `tateProfiniteTopologyLC`
  -- is the cofiltered `ProfiniteGrp`-limit (initial) topology.  Its universal
  -- property `continuous_into_tateProfiniteLC` (`TateProfiniteTopologyLC.lean`)
  -- discharges the inverse-limit-assembly half of the argument: continuity of the
  -- whole limit map reduces to continuity of each degree-`0` layer projection
  -- `tateProfiniteπ A' 0 U ∘ hom` from `t_tgt` into the compact-Hausdorff layer
  -- `wholeLayerTopology hA' U 0` (leg-4 pattern of `TateLESBoundaryNegContinuity`).
  -- The remaining per-`U` layerwise obligation is the strictly smaller task
  -- `…-3-2-3-1-1` (see its roadmap).
  let t_tgt := unSnakeTargetLimitTopology A' A A'' i j hij hexact hmono hA'
  refine continuous_into_tateProfiniteLC A' hA' 0 (le_refl (0 : ℤ))
    ⇑(tateδZeroSnakeTargetIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).hom
    (fun U => ?_)
  exact tateδZeroSnakeTargetIso_hom_layer_continuous
    A' A A'' i j hij hexact hmono hA' hA hA'' hi hj U

end CFT.ClassFormations
