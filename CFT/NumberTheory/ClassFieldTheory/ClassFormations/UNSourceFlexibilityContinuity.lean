/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteTopologyLC

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityProjectionNaturality

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNFlexibilityLimitTopology

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNCarrierHomologyCompact


/-!
# Part 9: continuity of the source degree-`(-1)` flexibility identification iso

Task `class-formations-6-5-5-5-3-4-3-2-1` (structural prerequisite — leg `L1` —
for `class-formations-6-5-5-5-3-4-3-2`, the `tateδZero` continuity, blueprint
`\label{cf:tate-les-lc}`(i), blueprint.tex ~7316–7333).

`tateδZero` (`TateLESBoundaryZero.lean`) is the terminal connecting map of the
level-compact Tate LES, whose *source* factor is the flexibility identification
isomorphism at degree `-1`

  `(flexibility hA'' (univNormFamily A'')
      (fun V => layerUniversalNorms_isClosed hA'' V) (le_refl (-1))).hom`
    `: tateProfinite A'' (-1) ⟶ (univNormFamily A'').flexibilityLimit (-1) _`.

The continuity target is the inverse-limit flexibility-limit topology
`unUnivNormFlexibilityLimitTopology hA'' (-1) _` on the cone vertex
`(unUnivNormFamily A'').flexibilityLimit (-1) _` (defeq to
`(univNormFamily A'').flexibilityLimit (-1) _`, since the two families share the
submodule system `A(U) := layerUniversalNorms A'' U` verbatim — see
`UNFlexibleFamily.lean` / `UniversalNormFlexibleFamily.lean`).

## The reduction landed here

`unUnivNormFlexibilityLimitTopology` is the categorical inverse-limit
(initial) topology `⨅ U, induced ⇑(flexibilityLimitπ (-1) U).hom
(unLayerLayerTopology hA'' U (-1))` (`UNFlexibilityLimitTopology.lean`).  By the
universal property of `⨅`/`induced` (`continuous_iInf_rng` /
`continuous_induced_rng`), continuity of `flexibility(-1).hom` into it reduces
**layerwise** to: for every open normal `U`, the composite

  `⇑((unUnivNormFamily A'').flexibilityLimitπ (-1) _ U).hom ∘ ⇑flexibility(-1).hom`

is continuous from the transported profinite topology `tateProfiniteTopologyLC`
into the per-layer layer topology `unLayerLayerTopology hA'' U (-1)`.  That
inverse-limit bookkeeping is discharged here (`continuous_iInf_rng` +
`continuous_induced_rng`); the per-layer content
`unUnivNormSourceFlexibilityLayerπ_continuous_negOne` is proved via the
compact→Hausdorff homeomorphism route (see below), so this module is now
complete (no `sorry`).

## Defect fix (task `class-formations-6-5-5-5-3-4-3-2-1-1-2`)

An earlier reduction discharged the per-layer obligation via a
compact→Hausdorff *closed-embedding* of the UN→whole layer inclusion, which
required the per-layer inclusion to be injective on `Ĥ⁻¹`.  That injectivity is a
limit-only phenomenon (false per-layer), so the closed-embedding route was
unsound; the helper `unLayer_inclusionLayerMap_injective_negOne` (and its
`sorry`) has been deleted.  The intrinsic `unLayerLayerTopology` is nonetheless
the correct target (it is what the compactness/Hausdorffness of
`unUnivNormFlexibilityLimitTopology` require), so the faithful route (now landed)
proves continuity of the whole flexibility iso `.inv` layerwise into the coarser
whole layer and inverts it via compactness
(a continuous bijection compact→Hausdorff is a homeomorphism), exactly the
general `tateδLESNeg_leg1_continuous` pattern — no per-layer injectivity needed;
see the docstring of `unUnivNormSourceFlexibilityLayerπ_continuous_negOne`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology Topology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Continuity of the inverse source flexibility identification** (degree `-1`).
`flexibility(-1).inv : flexLimit → Ĥ⁻¹(G,A)` is continuous from the inverse-limit
flexibility-limit topology into `tateProfiniteTopologyLC`, layerwise via
`continuous_into_tateProfiniteLC`: `tateProfiniteπ U ∘ I.inv = map (inclusion U) ∘
flexibilityLimitπ U` (`flexibilityLimitπ_comp_inclusion`, through `flexibility_inv`), a
composite of the continuous flexibility-limit projection (into the *intrinsic*
`unLayerLayerTopology`) with the continuous UN→whole layerwise inclusion
(`unLayer_continuous_inclusionLayerMap`, into the *coarser* whole layer — this direction
needs NO injectivity). -/
-- blueprint.tex cf:tate-les-lc(i) (source flexibility iso inverse continuous, deg -1)
theorem unUnivNormSourceFlexibility_inv_continuous_negOne
    {A : Rep k G} (hlc : IsLevelCompact A) :
    @Continuous _ _
      (unUnivNormFlexibilityLimitTopology hlc (-1) (le_refl (-1)))
      (tateProfiniteTopologyLC A hlc (-1) (by norm_num))
      ⇑(flexibility hlc (univNormFamily A)
          (fun V => layerUniversalNorms_isClosed hlc V) (le_refl (-1))).inv := by
  let t1 : TopologicalSpace ((univNormFamily A).flexibilityLimit (-1) (le_refl (-1))) :=
    unUnivNormFlexibilityLimitTopology hlc (-1) (le_refl (-1))
  set I := flexibility hlc (univNormFamily A)
    (fun V => layerUniversalNorms_isClosed hlc V) (le_refl (-1)) with hIdef
  refine continuous_into_tateProfiniteLC A hlc (-1) (by norm_num) ⇑I.inv ?_
  intro U
  have hπcont : @Continuous _ _ t1 (unLayerLayerTopology hlc U (-1))
      ⇑((unUnivNormFamily A).flexibilityLimitπ (-1) (le_refl (-1)) U).hom :=
    unUnivNormFamily_flexibilityLimitπ_continuous hlc (-1) (le_refl (-1)) U
  have hinclcont : @Continuous _ _ (unLayerLayerTopology hlc U (-1))
      (wholeLayerLayerTopology hlc U (-1))
      ⇑((tateCohomologyFunctor (-1)).map
          ((univNormFamily A).inclusion U)).hom :=
    unLayer_continuous_inclusionLayerMap hlc U (-1)
  have hcont : @Continuous _ _ t1 (wholeLayerLayerTopology hlc U (-1))
      ⇑((univNormFamily A).flexibilityLimitπ (-1) (le_refl (-1)) U
          ≫ (tateCohomologyFunctor (-1)).map
              ((univNormFamily A).inclusion U)).hom := by
    rw [ModuleCat.hom_comp, LinearMap.coe_comp]
    exact @Continuous.comp _ _ _ t1 (unLayerLayerTopology hlc U (-1))
      (wholeLayerLayerTopology hlc U (-1)) _ _ hinclcont hπcont
  have hmor : I.inv ≫ tateProfiniteπ A (-1) (by norm_num) U
      = (univNormFamily A).flexibilityLimitπ (-1) (le_refl (-1)) U
          ≫ (tateCohomologyFunctor (-1)).map
              ((univNormFamily A).inclusion U) := by
    rw [hIdef, flexibility_inv]
    exact ((univNormFamily A).flexibilityLimitπ_comp_inclusion (-1) (le_refl (-1)) U).symm
  refine @Continuous.congr _ _ t1 (wholeLayerLayerTopology hlc U (-1)) _ _ hcont
    (fun x => ?_)
  rw [← hmor, ModuleCat.comp_apply]

/-- **Per-layer continuity of the source flexibility identification** (leg `L1`,
degree `-1`, single layer `U`).  For level-compact `A`, the composite of the
degree-`(-1)` flexibility identification iso `flexibility(-1).hom` with the
`U`-th universal-norm flexibility-limit projection
`(unUnivNormFamily A).flexibilityLimitπ (-1) _ U` is continuous from the
transported profinite topology `tateProfiniteTopologyLC A hlc (-1)` into the
per-layer layer topology `unLayerLayerTopology hlc U (-1)`.

This is the per-layer core of `unUnivNormSourceFlexibility_hom_continuous_negOne`.

**Route (defect fix — no per-layer inclusion injectivity).**  A previous
reduction routed this continuity through a compact→Hausdorff *closed-embedding*
of the UN→whole layer inclusion, which required that inclusion to be **injective**
on `Ĥ⁻¹`; that injectivity is a limit-only phenomenon and is false per-layer
(`FlexibilityNormImage.lean` ~L156, L181).  The correct route avoids injectivity
entirely by proving continuity of the whole flexibility iso `.inv` and inverting
it via compactness, exactly as the general `tateδLESNeg_leg1_continuous`
(`TateLESBoundaryNegContinuity.lean`) does (whose proof uses neither `n ≤ -2` nor
any per-layer injectivity):

* the flex-limit vertex is compact for `unUnivNormFlexibilityLimitTopology`
  (`unUnivNormFlexibilityLimitTopology_compactSpace`) and `Ĥ⁻¹(G,A)` is Hausdorff
  for `tateProfiniteTopologyLC` (`t2Space_tateProfiniteLC`);
* the *inverse* bijection `flexibility(-1).inv : flexLimit → Ĥ⁻¹(G,A)` is continuous
  into `tateProfiniteTopologyLC`, layerwise via `continuous_into_tateProfiniteLC`
  and the projection identity `flexibilityLimitπ_comp_inclusion`:
  `tateProfiniteπ U ∘ flexibility.inv = map (inclusion U) ∘ flexibilityLimitπ U`,
  a composite of the continuous flexibility-limit projection (into the *intrinsic*
  `unLayerLayerTopology`, `unUnivNormFamily_flexibilityLimitπ_continuous`) with the
  continuous UN→whole layerwise inclusion (`unLayer_continuous_inclusionLayerMap`,
  landing in the *coarser* whole layer — a direction needing NO injectivity);
* a continuous bijection from a compact space to a Hausdorff space is a
  homeomorphism (`Continuous.continuous_symm_of_equiv_compact_to_t2`), so its
  inverse `flexibility(-1).hom` is continuous into the intrinsic flexibility-limit
  topology.  Postcomposing with the continuous per-layer projection gives the
  stated per-layer continuity. -/
-- blueprint.tex cf:tate-les-lc(i) (source flexibility iso, per-layer continuity, deg -1)
theorem unUnivNormSourceFlexibilityLayerπ_continuous_negOne
    {A : Rep k G} (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    @Continuous _ _
      (tateProfiniteTopologyLC A hlc (-1) (by norm_num))
      (unLayerLayerTopology hlc U (-1))
      (⇑((unUnivNormFamily A).flexibilityLimitπ (-1) (le_refl (-1)) U).hom ∘
        ⇑(flexibility hlc (univNormFamily A)
            (fun V => layerUniversalNorms_isClosed hlc V) (le_refl (-1))).hom) := by
  classical
  -- Source (transported profinite) topology `tsrc` and target flexibility-limit topology `t1`.
  let t1 : TopologicalSpace ((univNormFamily A).flexibilityLimit (-1) (le_refl (-1))) :=
    unUnivNormFlexibilityLimitTopology hlc (-1) (le_refl (-1))
  let tsrc : TopologicalSpace ↥(tateProfinite A (-1)) :=
    tateProfiniteTopologyLC A hlc (-1) (by norm_num)
  -- **`flexibility(-1).hom` is continuous into the flexibility-limit topology** (the leg-`L1`
  -- content) — established here *directly*, by the SAME compact→Hausdorff homeomorphism route as
  -- the general `tateδLESNeg_leg1_continuous` (`TateLESBoundaryNegContinuity.lean`), whose proof
  -- uses neither `n ≤ -2` nor any per-layer inclusion injectivity.
  have hhom : @Continuous _ _ tsrc t1
      ⇑(flexibility hlc (univNormFamily A)
          (fun V => layerUniversalNorms_isClosed hlc V) (le_refl (-1))).hom := by
    set I := flexibility hlc (univNormFamily A)
      (fun V => layerUniversalNorms_isClosed hlc V) (le_refl (-1)) with hIdef
    -- Compact→Hausdorff engine: the flex-limit is compact for `t1`, `Ĥ⁻¹(G,A)` is Hausdorff
    -- for `tsrc`, so a continuous bijection into `tsrc` is a homeomorphism.
    have hcompact : @CompactSpace _ t1 :=
      unUnivNormFlexibilityLimitTopology_compactSpace hlc (-1) (le_refl (-1))
    have hT2 : @T2Space _ tsrc :=
      t2Space_tateProfiniteLC A hlc (-1) (by norm_num)
    -- Package the ModuleCat iso as an `Equiv` `e = I.inv : flexLimit ≃ Ĥ⁻¹(G,A)`.
    let e : (univNormFamily A).flexibilityLimit (-1) (le_refl (-1)) ≃ ↥(tateProfinite A (-1)) :=
      { toFun := ⇑I.inv
        invFun := ⇑I.hom
        left_inv := fun x => by
          rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
        right_inv := fun x => by
          rw [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply] }
    have hce : @Continuous _ _ t1 tsrc ⇑e := by
      simp only [e, Equiv.coe_fn_mk]
      exact unUnivNormSourceFlexibility_inv_continuous_negOne hlc
    -- A continuous bijection compact → Hausdorff is a homeomorphism; its inverse
    -- `e.symm = I.hom` is therefore continuous.
    exact hce.continuous_symm_of_equiv_compact_to_t2
  -- Compose the flexibility iso with the continuous per-layer projection.
  exact @Continuous.comp _ _ _ tsrc t1 (unLayerLayerTopology hlc U (-1)) _ _
    (unUnivNormFamily_flexibilityLimitπ_continuous hlc (-1) (le_refl (-1)) U) hhom

/-- **Continuity of the source degree-`(-1)` flexibility identification iso**
(leg `L1` of `tateδZero`, blueprint `\label{cf:tate-les-lc}`(i), blueprint.tex
~7316–7333).  For level-compact `A`, the flexibility identification iso `.hom` at
degree `-1`

  `(flexibility hlc (univNormFamily A) … (le_refl (-1))).hom`
    `: tateProfinite A (-1) ⟶ (univNormFamily A).flexibilityLimit (-1) _`

is continuous from the transported profinite topology
`tateProfiniteTopologyLC A hlc (-1)` into the inverse-limit flexibility-limit
topology `unUnivNormFlexibilityLimitTopology hlc (-1) _` (the topology on the
cone vertex `(unUnivNormFamily A).flexibilityLimit (-1) _`, defeq codomain of
`.hom`).

Proof: the target is the initial topology `⨅ U, induced (flexibilityLimitπ U).hom
(unLayerLayerTopology …)`; `continuous_iInf_rng` + `continuous_induced_rng` reduce
continuity into it to the per-layer obligation
`unUnivNormSourceFlexibilityLayerπ_continuous_negOne`. -/
-- blueprint.tex cf:tate-les-lc(i) (source flexibility iso continuous, deg -1, L1 of tateδZero)
theorem unUnivNormSourceFlexibility_hom_continuous_negOne
    {A : Rep k G} (hlc : IsLevelCompact A) :
    @Continuous _ _
      (tateProfiniteTopologyLC A hlc (-1) (by norm_num))
      (unUnivNormFlexibilityLimitTopology hlc (-1) (le_refl (-1)))
      ⇑(flexibility hlc (univNormFamily A)
          (fun V => layerUniversalNorms_isClosed hlc V) (le_refl (-1))).hom := by
  -- Unfold the inverse-limit topology to `⨅ U, induced (flexibilityLimitπ U).hom _`.
  change @Continuous _ _
    (tateProfiniteTopologyLC A hlc (-1) (by norm_num))
    (⨅ U : OpenNormalSubgroup G, TopologicalSpace.induced
      ⇑((unUnivNormFamily A).flexibilityLimitπ (-1) (le_refl (-1)) U).hom
        (unLayerLayerTopology hlc U (-1))) _
  refine continuous_iInf_rng.2 (fun U => ?_)
  refine continuous_induced_rng.2 ?_
  exact unUnivNormSourceFlexibilityLayerπ_continuous_negOne hlc U

end ClassFieldTheory
