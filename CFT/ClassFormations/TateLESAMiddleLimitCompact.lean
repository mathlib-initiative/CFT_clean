/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.TateLESLimitExactInput
import CFT.ClassFormations.FlexibilityLayerCompact
import CFT.ClassFormations.LevelCompactMap
import CFT.ClassFormations.UniversalNormFlexibleFamily
import CFT.ClassFormations.UNSurjectivityColumnCofinal
import CFT.ClassFormations.UNSurjectivityColumnLayerIsoContinuity
import CFT.ProfiniteCohomology.CompactTateLimitExact
import Mathlib.CategoryTheory.Filtered.Final -- BUMP (bump-final-green-16): E.8, no longer re-exported

/-!
# Part 9: compact-engine limit exactness for the middle A-node segment (general `k`)

Task `class-formations-6-2-2-1-1`.  This module discharges the middle-node
cofiltered-limit exactness `tateLESAMiddleLimitExact`
(`TateLESStatement.lean`) for a **general** `k : Type u` `[CommRing k]` and
`n ≤ -1`, by applying the general compact cofiltered-limit exactness engine
`CFT.ProfiniteCohomology.shortComplex_limit_exact_of_compact`
(`CFT/ProfiniteCohomology/CompactTateLimitExact.lean`) to the middle-node input

  `α = unTateMiddleι`, `β = unTateMiddlej`   (`TateLESLimitExactInput.lean`)

over the cofinal index `J := (unNormImageSurjProperty A A'' j).FullSubcategory`.

Since the statement is over general `CommRing k` the *finite* combinator
`shortComplex_limit_exact_of_finite` (needs `[∀ V, Finite (F₁.obj V)]`, only at
`Rep ℤ`) is inapplicable.  Instead the per-layer compact-Hausdorff topology on the
Tate-cohomology layers `Θⁿ(G/V, ·(V))` is the general-`k` flexibility layer
topology `flexLayerTopology` (`FlexibilityLayerCompact.lean`), applied to:

* `F₁` layers via `flexibleFamilyResidual` (the residual `A'(V)` family, packaged
  as a `FlexibleFamily A'`), whose `sub` is closed by `isClosed_unResidualSub`
  (needs the continuity witnesses `hi`, `hj`);
* `F₂` layers via `univNormFamily A` (the `\UN_V(A)` family), whose `sub =
  layerUniversalNorms A` is closed by `layerUniversalNorms_isClosed`.

The two families have `residualRep`/`transition` defeq to the `unResidualFamily` /
`unUnivNormFamily` ones used to build `unTateMiddleF₁`/`F₂`, so their
`flexLayerTopology` / `flexLayer_continuous_transition` transport directly onto the
diagram objects/maps.  Cofilteredness of `J` comes from the initiality of the
cofinal inclusion `unNormImageSurjProperty_ι_initial` (needs `h : UNSurjHyp`).

This module supplies all engine data except the per-layer continuity of the
residual coefficient map `α.app V = unSurjColumnResidualCoeff …`, which is a
self-contained (and genuinely large) continuity fact deferred to the child task
`class-formations-6-2-2-1-1-1`.

-- blueprint.tex cf:tate-les-lc (i) (middle-node compact limit exactness, general k)
-- blueprint.tex cf:flexibility (compact layer topology on the Tate layers)
-/

open CategoryTheory CategoryTheory.Limits CFT.ProfiniteCohomology

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

-- Length (48 lines, ~20 of them comments): necessary — the proof is two continuity factors
-- (`hiso` from `unSurjColumnResidualLayerIso_continuous_inv`, `hf` from the
-- `scLayer_continuous_homologyMap`/`tateTermTopo_continuous_map` engines) and one
-- `Continuous.comp`; the topologies must be named explicitly because they are not instances.
-- No general lemma to extract (each factor is already a one-call application of an existing
-- engine) and no construction to fix; the strategy is direct, not circular.
omit [TotallyDisconnectedSpace G] in
/-- **Per-layer continuity of `α = unTateMiddleι`** for the compact flexibility
layer topologies on `F₁` (residual `A'(V)` layers) and `F₂` (middle `\UN_V(A)`
layers).  `α.app V` is the residual coefficient map `unSurjColumnResidualCoeff …`;
its per-layer continuity for the compact layer topologies is a self-contained
continuity fact deferred to the child task. -/
-- blueprint.tex cf:tate-les-lc (i) (α layer continuity, general k)
theorem unTateMiddleContα (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A)
    (hi : IsContinuousFixedMap hA' hA i)
    (n : ℤ) (hn : n ≤ -1) :
    ∀ V : (unNormImageSurjProperty A A'' j).FullSubcategory,
      @Continuous _ _
        (flexLayerTopology hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono) V.obj n)
        (flexLayerTopology hA (univNormFamily A) V.obj n)
        ((unTateMiddleι A' A A'' i j hij hexact hmono n hn).app V) := by
  intro V
  -- `α.app V` is the residual coefficient map `unSurjColumnResidualCoeff …`
  -- (`unTateMiddleι_app`), which is `iso.inv ≫ Θⁿ(f)` where `f = (unSurjColumn …).f`
  -- is the residual SES inclusion `A'(V) ↪ \UN_V(A)`.
  rw [unTateMiddleι_app, unSurjColumnResidualCoeff, ConcreteCategory.coe_comp]
  -- **Factor 1**: continuity of the residual layer iso `.inv` from the faithful
  -- residual-flexibility layer topology (defeq to the goal source topology via
  -- `flexibleFamilyResidual`/`unResidualFamily.toFlexibleFamily`) to
  -- `unResidualLayerTopology`.  Needs `hi = IsContinuousFixedMap hA' hA i`.
  have hiso : @Continuous _ _
      (unResidualFaithfulLayerTopology hA' hij V.obj n)
      (unResidualLayerTopology hA j V.obj n)
      ⇑(unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono V.obj n).inv.hom :=
    unSurjColumnResidualLayerIso_continuous_inv i j hij hexact hmono V.obj hA' hA hi n
  -- **Factor 2**: continuity of the Tate image `Θⁿ(f)` of the SES inclusion
  -- `(unSurjColumn A A'' j V.obj).f : A'(V) ↪ \UN_V(A)`, from `unResidualLayerTopology`
  -- to `flexLayerTopology hA (univNormFamily A)` (defeq to the goal target topology,
  -- since `(univNormFamily A).residualRep V.obj` is defeq `unLayerRep A V.obj` and
  -- `flexCoeffTopology hA (univNormFamily A)` is defeq `layerUniversalNormsCoeffTopology hA`).
  -- Reduced to term-level continuity of the coefficient inclusion `Subtype.val`
  -- through the `scLayer_continuous_homologyMap` / `tateTermTopo_continuous_map` engines.
  have hincl : @Continuous _ _
      (unResidualCoeffTopology hA j V.obj) (layerUniversalNormsCoeffTopology hA V.obj)
      ⇑(unSurjColumn A A'' j V.obj).f.hom := by
    let tU : TopologicalSpace ↥(layerUniversalNormsRep A V.obj) :=
      layerUniversalNormsCoeffTopology hA V.obj
    exact @continuous_induced_dom _ _
      (Subtype.val : ↥(unResidualRep A A'' j V.obj) → ↥(layerUniversalNormsRep A V.obj)) tU
  have hf : @Continuous _ _
      (unResidualLayerTopology hA j V.obj n)
      (flexLayerTopology hA (univNormFamily A) V.obj n)
      ⇑((tateCohomologyFunctor n).map (unSurjColumn A A'' j V.obj).f).hom :=
    scLayer_continuous_homologyMap
      ((HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℤ) n).map
        (tateComplex.map (unSurjColumn A A'' j V.obj).f))
      (tateTermTopo_continuous_map V.obj (unSurjColumn A A'' j V.obj).f
        (unResidualCoeffTopology hA j V.obj) (layerUniversalNormsCoeffTopology hA V.obj)
        (unResidualCoeffTopology_isTopologicalAddGroup hA j V.obj)
        (layerUniversalNormsCoeffTopology_isTopologicalAddGroup hA V.obj) hincl n)
  -- **Assemble**: `unSurjColumnResidualCoeff = iso.inv ≫ Θⁿ(f)`; on underlying
  -- functions ModuleCat composition is `Θⁿ(f) ∘ iso.inv`, so `Continuous.comp`.
  -- The shared middle topology is `unResidualLayerTopology hA j V.obj n`; the source
  -- topology `unResidualFaithfulLayerTopology` is defeq to the goal's
  -- `flexLayerTopology hA' (flexibleFamilyResidual …)`.
  exact @Continuous.comp _ _ _
    (unResidualFaithfulLayerTopology hA' hij V.obj n)
    (unResidualLayerTopology hA j V.obj n)
    (flexLayerTopology hA (univNormFamily A) V.obj n) _ _ hf hiso

-- Length (40 lines): necessary — one application of `shortComplex_limit_exact_of_compact`,
-- whose eight per-layer topology/continuity arguments are spelled out, plus the cofilteredness
-- of the cofinal index `J` (from `unNormImageSurjProperty_ι_initial`) and the `F₁`-transition
-- continuity split at `n = -1`. Nothing to extract; the strategy is direct.
omit [TotallyDisconnectedSpace G] in
/-- **Middle-node compact limit exactness** (`cf:tate-les-lc`(i), `n ≤ -1`, general
`k`).  The cofiltered-limit middle short complex
`ShortComplex.mk (limMap unTateMiddleι) (limMap unTateMiddlej) …` over the cofinal
index `J := (unNormImageSurjProperty A A'' j).FullSubcategory` is exact, by the
compact engine `shortComplex_limit_exact_of_compact` applied to the middle-node
input, with the per-layer compact-Hausdorff topology / continuity data (the
flexibility layer topology + transition continuity + coefficient continuity) and
the per-object exactness `unTateMiddleExact`. -/
-- blueprint.tex cf:tate-les-lc (i) (middle-node compact limit exactness, general k)
theorem unTateMiddleLimitExact (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) (n : ℤ) (hn : n ≤ -1) :
    (ShortComplex.mk
      (limMap (unTateMiddleι A' A A'' i j hij hexact hmono n hn))
      (limMap (unTateMiddlej A A'' j n hn))
      (CFT.ProfiniteCohomology.limMap_comp_eq_zero' _ _
        (unTateMiddle_comp_zero A' A A'' i j hij hexact hmono n hn))).Exact := by
  -- Cofilteredness of the cofinal index `J` from initiality of `ι`.
  have : Nonempty (OpenNormalSubgroup G) := ⟨topOpenNormal⟩
  have : IsCofiltered (OpenNormalSubgroup G) :=
    { __ := (inferInstance : IsCofilteredOrEmpty (OpenNormalSubgroup G))
      nonempty := ⟨topOpenNormal⟩ }
  have hinit : (unNormImageSurjProperty A A'' j).ι.Initial :=
    unNormImageSurjProperty_ι_initial A A'' j h
  have hex : ∀ d : OpenNormalSubgroup G,
      ∃ c, Nonempty ((unNormImageSurjProperty A A'' j).ι.obj c ⟶ d) := by
    intro d
    obtain ⟨c⟩ := (inferInstance :
      Nonempty (CostructuredArrow (unNormImageSurjProperty A A'' j).ι d))
    exact ⟨c.left, ⟨c.hom⟩⟩
  have : IsCofiltered (unNormImageSurjProperty A A'' j).FullSubcategory :=
    IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful _ hex
  refine CFT.ProfiniteCohomology.shortComplex_limit_exact_of_compact
    (unTateMiddleι A' A A'' i j hij hexact hmono n hn)
    (unTateMiddlej A A'' j n hn)
    (fun V => flexLayerTopology hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono) V.obj n)
    (fun V => flexLayerTopology hA (univNormFamily A) V.obj n)
    (fun V => flexLayerTopology_compactSpace hA'
      (flexibleFamilyResidual A' A A'' i j hij hexact hmono) V.obj n
      (fun W => isClosed_unResidualSub hA' hA hA'' hi hj W))
    (fun V => flexLayerTopology_t2Space hA'
      (flexibleFamilyResidual A' A A'' i j hij hexact hmono) V.obj n
      (fun W => isClosed_unResidualSub hA' hA hA'' hi hj W))
    (fun V => flexLayerTopology_t2Space hA (univNormFamily A) V.obj n
      (fun W => layerUniversalNorms_isClosed hA W))
    ?_
    (unTateMiddleContα A' A A'' i j hij hexact hmono hA' hA hi n hn)
    (unTateMiddle_comp_zero A' A A'' i j hij hexact hmono n hn)
    (unTateMiddleExact A' A A'' i j hij hexact hmono n hn)
  -- Continuity of the `F₁` transition maps `F₁.map f`.
  intro V W f
  have hle : V.obj ≤ W.obj := leOfHom ((unNormImageSurjProperty A A'' j).ι.map f)
  rcases lt_or_eq_of_le hn with hlt | heq
  · exact flexLayer_continuous_transition hA'
      (flexibleFamilyResidual A' A A'' i j hij hexact hmono) hle n hn (by omega)
  · exact flexLayer_continuous_transition_negOne hA'
      (flexibleFamilyResidual A' A A'' i j hij hexact hmono) hle n hn heq

end CFT.ClassFormations
