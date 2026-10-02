/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.UNFlexibleFamily
import CFT.ClassFormations.UNCarrierHomologyCompact

/-!
# Part 9: the inverse-limit topology on the faithful `\UN` flexibility limit vertex

Task `class-formations-6-5-5-5-3-4-3-1-3-2` (prerequisite for the cone-leg
continuity task `class-formations-6-5-5-5-3-4-3-1-3`).

The δ-cone `unSurjColumnδCone` / `unSurjColumnδConeZero`
(`UNSurjectivityColumnBoundaryCone.lean`) has cone vertex the faithful
**universal-norm flexibility limit** `(unUnivNormFamily A'').flexibilityLimit i hi`
(a `CategoryTheory.Limits.limit` over the flexibility diagram), and each leg is
`flexibilityLimitπ_U ≫ unSurjColumnδFlex'_U`.  To prove leg continuity we need the
vertex equipped with the inverse-limit topology and each projection
`flexibilityLimitπ … U` continuous onto the per-layer layer topology
`unLayerLayerTopology hlc U i` (`UNCarrierHomologyCompact.lean`).

## Construction

For an arbitrary `UNFlexibleFamily A` and an arbitrary family of per-layer
topologies `t U` on the diagram objects
`(tateCohomologyFunctor i).obj (F.residualRep U)`, the **inverse-limit topology**
on the limit vertex `F.flexibilityLimit i hi` is the initial (induced-over-
projections) topology

  `⨅ U, TopologicalSpace.induced ⇑(F.flexibilityLimitπ i hi U).hom (t U)`,

i.e. the coarsest topology making every projection continuous.  With this
topology each `F.flexibilityLimitπ i hi U` is `Continuous` by construction
(`continuous_iInf_dom`/`continuous_induced_dom`), mirroring the product topology
`Pi.topologicalSpace = ⨅ a, induced (eval a) _` on `∏_U (layer_U)`.

## Main definitions

* `UNFlexibleFamily.flexibilityLimitInducedTopology F i hi t` — the inverse-limit
  topology built from a family `t` of per-layer topologies.
  -- blueprint.tex cf:universal-norms-lc (inverse-limit topology on the flex limit)
* `UNFlexibleFamily.flexibilityLimitπ_continuous` — every projection is
  continuous for this topology.
* `unUnivNormFlexibilityLimitTopology hlc i hi` — the concrete instance for the
  universal-norm family `unUnivNormFamily A`, built from the per-layer
  `unLayerLayerTopology`.
  -- blueprint.tex cf:tate-les-lc(i) (the universal-norm flex-limit topology)
* `unUnivNormFamily_flexibilityLimitπ_continuous` — the concrete projection
  continuity, which the cone-leg continuity assembly consumes.

## Reuse

The layer topologies `unLayerLayerTopology` and the fintype instance
`fintypeQuotU (U : OpenNormalSubgroup G) : Fintype (G ⧸ U.toSubgroup)` (available
for open subgroups of a compact group) are reused verbatim from
`UNCarrierHomologyCompact.lean` / `FlexibilityProduct.lean`.  The projection
continuity is `Mathlib`'s `continuous_iInf_dom`/`continuous_induced_dom`.
-/

open CategoryTheory CategoryTheory.Limits Representation CFT.ProfiniteCohomology
  CFT.Foundations

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

namespace UNFlexibleFamily

variable {A : Rep k G} (F : UNFlexibleFamily A)

/-- **The inverse-limit topology on the flexibility limit vertex.**  Given a family
`t U` of topologies on the diagram objects `Θⁱ(G/U, A(U))`, this is the initial
(coarsest) topology on the limit `F.flexibilityLimit i hi` making every projection
`F.flexibilityLimitπ i hi U` continuous — the categorical inverse-limit topology,
mirroring `Pi.topologicalSpace = ⨅ a, induced (eval a) _` on the product of the
per-layer spaces. -/
-- blueprint.tex cf:universal-norms-lc (inverse-limit topology on the flexibility limit)
@[reducible] noncomputable def flexibilityLimitInducedTopology (i : ℤ) (hi : i ≤ -1)
    (t : ∀ U : OpenNormalSubgroup G,
      TopologicalSpace ((tateCohomologyFunctor i).obj (F.residualRep U))) :
    TopologicalSpace (F.flexibilityLimit i hi) :=
  ⨅ U : OpenNormalSubgroup G,
    TopologicalSpace.induced ⇑(F.flexibilityLimitπ i hi U).hom (t U)

/-- **Each flexibility-limit projection is continuous** for the inverse-limit
topology.  Immediate from `continuous_iInf_dom` (pick the index `U`) and
`continuous_induced_dom`: the topology is coarser than `induced (π_U) (t U)`, on
which `π_U` is continuous. -/
-- blueprint.tex cf:universal-norms-lc (flexibility-limit projections continuous)
theorem flexibilityLimitπ_continuous (i : ℤ) (hi : i ≤ -1)
    (t : ∀ U : OpenNormalSubgroup G,
      TopologicalSpace ((tateCohomologyFunctor i).obj (F.residualRep U)))
    (U : OpenNormalSubgroup G) :
    @Continuous _ _ (F.flexibilityLimitInducedTopology i hi t) (t U)
      ⇑(F.flexibilityLimitπ i hi U).hom := by
  refine @continuous_iInf_dom _ _ _ _
    (fun V => TopologicalSpace.induced ⇑(F.flexibilityLimitπ i hi V).hom (t V)) (t U) U ?_
  exact @continuous_induced_dom _ _ ⇑(F.flexibilityLimitπ i hi U).hom (t U)

end UNFlexibleFamily

/-! ## The concrete universal-norm flexibility limit topology -/

variable {A : Rep k G} (hlc : IsLevelCompact A)

/-- **The inverse-limit topology on the faithful universal-norm flexibility limit
vertex** `(unUnivNormFamily A).flexibilityLimit i hi` (the cone vertex of
`unSurjColumnδCone`).  It is `flexibilityLimitInducedTopology` for the family of
per-layer layer topologies `unLayerLayerTopology hlc U i` — legitimate because the
residual object `(unUnivNormFamily A).residualRep U` is defeq to
`layerUniversalNormsRep A U`, so `unLayerLayerTopology hlc U i` is a topology on
exactly the diagram object `Θⁱ(G/U, \UN_U(A))`. -/
-- blueprint.tex cf:tate-les-lc(i) (the universal-norm flexibility-limit topology)
@[reducible] noncomputable def unUnivNormFlexibilityLimitTopology (i : ℤ) (hi : i ≤ -1) :
    TopologicalSpace ((unUnivNormFamily A).flexibilityLimit i hi) :=
  (unUnivNormFamily A).flexibilityLimitInducedTopology i hi
    (fun U => unLayerLayerTopology hlc U i)

/-- **Continuity of the universal-norm flexibility-limit projection**
`(unUnivNormFamily A).flexibilityLimitπ i hi U` onto the per-layer layer topology
`unLayerLayerTopology hlc U i`.  This is the source-projection factor of each cone
leg `flexibilityLimitπ_U ≫ unSurjColumnδFlex'_U`, consumed by the leg-continuity
assembly of `class-formations-6-5-5-5-3-4-3-1-3`. -/
-- blueprint.tex cf:tate-les-lc(i) (universal-norm flexibility-limit projection continuous)
theorem unUnivNormFamily_flexibilityLimitπ_continuous (i : ℤ) (hi : i ≤ -1)
    (U : OpenNormalSubgroup G) :
    @Continuous _ _ (unUnivNormFlexibilityLimitTopology hlc i hi)
      (unLayerLayerTopology hlc U i)
      ⇑((unUnivNormFamily A).flexibilityLimitπ i hi U).hom :=
  (unUnivNormFamily A).flexibilityLimitπ_continuous i hi
    (fun U => unLayerLayerTopology hlc U i) U

/-- **The universal-norm flexibility limit vertex is Hausdorff** for the
inverse-limit topology.  The projection map into the product of the per-layer
Hausdorff spaces is injective (limit extensionality `Concrete.limit_ext`) and
continuous componentwise, so `T2Space.of_injective_continuous` transports
Hausdorffness of the product back to the limit. -/
-- blueprint.tex cf:universal-norms-lc (universal-norm flexibility limit Hausdorff)
theorem unUnivNormFlexibilityLimitTopology_t2Space (i : ℤ) (hi : i ≤ -1) :
    @T2Space _ (unUnivNormFlexibilityLimitTopology hlc i hi) := by
  let tlim := unUnivNormFlexibilityLimitTopology hlc i hi
  let tlay : ∀ U : OpenNormalSubgroup G,
      TopologicalSpace ((tateCohomologyFunctor i).obj
        ((unUnivNormFamily A).residualRep U)) :=
    fun U => unLayerLayerTopology hlc U i
  have hT2 : ∀ U : OpenNormalSubgroup G, @T2Space _ (tlay U) :=
    fun U => unLayerLayerTopology_t2Space hlc U i
  let tpi : TopologicalSpace (∀ U : OpenNormalSubgroup G,
      (tateCohomologyFunctor i).obj ((unUnivNormFamily A).residualRep U)) :=
    Pi.topologicalSpace
  have : @T2Space _ tpi := Pi.t2Space
  refine @T2Space.of_injective_continuous _ _ tlim tpi _
    (fun x U => ((unUnivNormFamily A).flexibilityLimitπ i hi U).hom x) ?_ ?_
  · intro x y hxy
    apply Concrete.limit_ext ((unUnivNormFamily A).flexibilityDiagram i hi)
    intro U
    exact congrFun hxy U
  · exact @continuous_pi _ _ _ tlim tlay _
      (fun U => unUnivNormFamily_flexibilityLimitπ_continuous hlc i hi U)

/-! ## Compactness of the universal-norm flexibility limit vertex -/

/-- **Continuity of the universal-norm modified-deflation transition at `i = -1`.**
The remaining degree-`(-1)` case of the transition-continuity for the compact
`unLayerLayerTopology`; the `i ≤ -2` case is `unLayerLayer_continuous_transition`
(itself `flexLayer_continuous_transition`).  The blueprint's `varprojlim` exactness
for the flexibility limit is stated for `i ≤ -2` (`cf:flexibility`, blueprint.tex
~7358–7395); the `i = -1` layer uses the separate degree-`(-1)` Tate machinery
(`LayerTateNegOneIso.lean`), so this continuity is discharged in its own proof
task.  Once available it feeds the equalizer-closedness step of the compactness
proof below at `i = -1`. -/
-- blueprint.tex cf:flexibility (modified-deflation transition continuous, i = -1)
theorem unUnivNormFamily_transition_continuous_negOne {V U : OpenNormalSubgroup G}
    (h : V ≤ U) :
    @Continuous _ _ (unLayerLayerTopology hlc V (-1)) (unLayerLayerTopology hlc U (-1))
      ⇑((unUnivNormFamily A).transition h (-1) (by norm_num)).hom :=
  -- `(unUnivNormFamily A).transition h (-1) _` is definitionally the
  -- `restrictedDeflationTransition` on `layerUniversalNorms A` (`sub = layerUniversalNorms`
  -- by `le_refl`, proof-irrelevant `le_comap`/`transition_le`); the norm-boundary case
  -- `i = -1` is discharged by `unLayerLayer_continuous_transition_negOne`.
  unLayerLayer_continuous_transition_negOne hlc h (-1) (by norm_num) rfl

/-- **Continuity of the universal-norm modified-deflation transition** for all
`i ≤ -1`.  For `i ≤ -2` this is `unLayerLayer_continuous_transition` (the
transition of `unUnivNormFamily A` is definitionally the
`restrictedDeflationTransition` on `layerUniversalNorms A`, up to proof-irrelevant
`le_comap`/`transition_le` arguments); for `i = -1` it is
`unUnivNormFamily_transition_continuous_negOne`. -/
-- blueprint.tex cf:flexibility (modified-deflation transition continuous, i ≤ -1)
theorem unUnivNormFamily_transition_continuous (i : ℤ) (hi : i ≤ -1)
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    @Continuous _ _ (unLayerLayerTopology hlc V i) (unLayerLayerTopology hlc U i)
      ⇑((unUnivNormFamily A).transition h i hi).hom := by
  rcases eq_or_lt_of_le hi with he | hlt
  · subst he
    exact unUnivNormFamily_transition_continuous_negOne hlc h
  · have hi2 : i ≤ -2 := by omega
    exact unLayerLayer_continuous_transition hlc h i hi hi2

/-- **The universal-norm flexibility limit vertex is compact** for the inverse-limit
topology.  Method: the injective continuous projection map
`e x = fun U => (flexibilityLimitπ … U).hom x` embeds the categorical limit into
the product `∏_U Θⁱ(G/U, \UN_U(A))` of the per-layer *compact* layer topologies
(`unLayerLayerTopology_compactSpace`, Tychonoff via `Pi.compactSpace`).  Its image
is identified — via `Types.isLimitEquivSections` for the limit-preserving
forgetful functor — with the closed set of compatible families
`{ y | ∀ (h : V ≤ U), (transition h) (y V) = y U }`, closed as an intersection of
equalizers of continuous maps into the Hausdorff layers
(`unLayerLayerTopology_t2Space` + `unUnivNormFamily_transition_continuous`).  Then
`e` is a closed embedding into the compact product, so the limit is compact
(`Topology.IsClosedEmbedding.compactSpace`). -/
-- blueprint.tex cf:tate-les-lc(i) (universal-norm flexibility limit compact)
-- blueprint.tex cf:universal-norms-lc (universal-norm flexibility limit compact-Hausdorff)
theorem unUnivNormFlexibilityLimitTopology_compactSpace (i : ℤ) (hi : i ≤ -1) :
    @CompactSpace _ (unUnivNormFlexibilityLimitTopology hlc i hi) := by
  -- Length (~89 lines): the closed-embedding-into-a-compact-product argument (Tychonoff,
  -- image = sections of the forgetful diagram = intersection of equalizers, inducing map).
  -- It uses nothing about `unUnivNormFamily` beyond compact Hausdorff layers with continuous
  -- transitions, so it could be stated for any `UNFlexibleFamily` and
  -- `flexibilityLimitInducedTopology`; with this single consumer the extraction would only move
  -- the text, so it is left until a second family needs it. Strategy standard, not circular.
  let tlim : TopologicalSpace ((unUnivNormFamily A).flexibilityLimit i hi) :=
    unUnivNormFlexibilityLimitTopology hlc i hi
  let t : ∀ U : OpenNormalSubgroup G,
      TopologicalSpace ((tateCohomologyFunctor i).obj
        ((unUnivNormFamily A).residualRep U)) :=
    fun U => unLayerLayerTopology hlc U i
  let tpi : TopologicalSpace (∀ U : OpenNormalSubgroup G,
      (tateCohomologyFunctor i).obj ((unUnivNormFamily A).residualRep U)) :=
    Pi.topologicalSpace
  -- the product is compact (Tychonoff over compact per-layer topologies)
  have hpiCompact : @CompactSpace _ tpi :=
    @Pi.compactSpace (OpenNormalSubgroup G)
      (fun U => (tateCohomologyFunctor i).obj
        ((unUnivNormFamily A).residualRep U)) t
      (fun U => unLayerLayerTopology_compactSpace hlc U i)
  let D := (unUnivNormFamily A).flexibilityDiagram i hi
  -- the projection embedding `e`
  let e : (unUnivNormFamily A).flexibilityLimit i hi →
      (∀ U : OpenNormalSubgroup G,
        (tateCohomologyFunctor i).obj ((unUnivNormFamily A).residualRep U)) :=
    fun x U => ((unUnivNormFamily A).flexibilityLimitπ i hi U).hom x
  -- underlying-type limit is the sections of the forgetful diagram
  let tM := isLimitOfPreserves (forget (ModuleCat.{u} k)) (limit.isLimit D)
  let eqv := Types.isLimitEquivSections tM
  have hexv : ∀ x, e x
      = (eqv x : (D ⋙ forget (ModuleCat.{u} k)).sections).val := by
    intro x
    funext U
    exact (Types.isLimitEquivSections_apply tM U x).symm
  -- `range e` = the sections carrier
  have hrange : Set.range e = {y | y ∈ (D ⋙ forget (ModuleCat.{u} k)).sections} := by
    ext y
    simp only [Set.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      rw [hexv x]
      exact (eqv x).2
    · intro hy
      exact ⟨eqv.symm ⟨y, hy⟩, by rw [hexv (eqv.symm ⟨y, hy⟩), Equiv.apply_symm_apply]⟩
  -- the sections carrier = the closed set of compatible families
  have hset : {y : (∀ U : OpenNormalSubgroup G,
        (tateCohomologyFunctor i).obj ((unUnivNormFamily A).residualRep U)) |
        y ∈ (D ⋙ forget (ModuleCat.{u} k)).sections}
      = ⋂ (V : OpenNormalSubgroup G) (U : OpenNormalSubgroup G) (h : V ≤ U),
          {y | ⇑((unUnivNormFamily A).transition h i hi).hom (y V) = y U} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hy V U h
      exact hy (homOfLE h)
    · intro hy V U f
      exact hy V U (leOfHom f)
  -- `range e` is closed
  have hclosed : IsClosed (Set.range e) := by
    rw [hrange.trans hset]
    refine isClosed_iInter fun V => ?_
    refine isClosed_iInter fun U => ?_
    refine isClosed_iInter fun h => ?_
    let tV : TopologicalSpace ((tateCohomologyFunctor i).obj
        (layerUniversalNormsRep A V)) := unLayerLayerTopology hlc V i
    let tU : TopologicalSpace ((tateCohomologyFunctor i).obj
        (layerUniversalNormsRep A U)) := unLayerLayerTopology hlc U i
    have : @T2Space _ tU := unLayerLayerTopology_t2Space hlc U i
    have : @T2Space _ (t U) := unLayerLayerTopology_t2Space hlc U i
    exact isClosed_eq
      ((unUnivNormFamily_transition_continuous hlc i hi h).comp (continuous_apply V))
      (continuous_apply U)
  -- `e` is inducing for the inverse-limit topology
  have hind : tlim = @TopologicalSpace.induced _ _ e tpi := by
    change (⨅ U : OpenNormalSubgroup G,
        TopologicalSpace.induced ⇑((unUnivNormFamily A).flexibilityLimitπ i hi U).hom
          (unLayerLayerTopology hlc U i))
      = @TopologicalSpace.induced _ _ e
          (⨅ U : OpenNormalSubgroup G, TopologicalSpace.induced (fun y => y U) (t U))
    rw [induced_iInf]
    refine iInf_congr fun U => ?_
    rw [induced_compose (f := e)]
    rfl
  -- `e` is injective (limit extensionality)
  have hinj : Function.Injective e := by
    intro x y hxy
    apply Concrete.limit_ext D
    intro U
    exact congrFun hxy U
  -- assemble the closed embedding and conclude
  have hce : @Topology.IsClosedEmbedding _ _ tlim tpi e :=
    { toIsEmbedding := { toIsInducing := ⟨hind⟩, injective := hinj }
      isClosed_range := hclosed }
  exact @Topology.IsClosedEmbedding.compactSpace _ _ tlim tpi hpiCompact e hce

end CFT.ClassFormations
