/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportColimitInjective

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportColimitSurjective


/-!
# Part 7: the layer transport morphism induces an isomorphism on colimits

This module STATES the mathematical crux of the closed-subgroup finite-layer
colimit description (`triviality:sylow` clause (2), citing `prop:colim-finite`):
the `U`-indexed morphism of direct systems

* `layerTransportNatTrans A H hHc n : uSideLayerSystem A H n ⟶ hSideLayerSystem A H hHc n`
  (`CFT/ProfiniteCohomology/LayerTransportNaturality.lean`)

induces an **isomorphism after passing to the filtered colimit over `U`**, i.e.

> `colim_U Hⁿ_cont(HU/U, A^U) ≅ colim_U Hⁿ_cont(H/(H∩U), (res A)^{H∩U})`.

## Faithfulness — NOT a term-wise iso

The two systems are **not** term-wise isomorphic: the coefficient inclusion
`A^U ↪ (res A)^{H∩U}` (`coeffComparison`, `CFT/.../LayerCoefficients.lean`) is
strict in general.  The transport `layerTransportNatTrans` becomes an isomorphism
**only after** the filtered colimit over `U`.  We do **not** relabel a term-wise
iso — the content is the colimit-level statement `layerTransport_colimMap_isIso`.

## Main statement (proof deferred, see below)

* `ContinuousCohomology.layerTransport_colimMap_isIso` — the colimit-induced
  map `colimMap (layerTransportNatTrans A H hHc n)` is an isomorphism in
  `ModuleCat k`, under the sole hypotheses `IsDiscrete A` and `H` closed.

The substance of the proof is decomposed (filtered-colimit bijectivity criterion
in `ModuleCat`, `AdditiveColimitDescent`) into:

* `triviality-2-3-2-2-4-2-1` — **injectivity** of the colimit map: a class in
  `Hⁿ_cont(HU/U, A^U)` killed by the transport (in the codomain colimit) already
  dies at a deeper layer of the domain system;
* `triviality-2-3-2-2-4-2-2` — **surjectivity** of the colimit map: every class in
  `colim_U Hⁿ_cont(H/(H∩U), (res A)^{H∩U})` is hit, cofinally, from `A^V` — this is
  the coefficient statement `colim_U A^U = res A` (`isColimit_fixedModuleCocone`,
  `ModuleColimit.lean`) transported to cohomology;
* `triviality-2-3-2-2-4-2-3` — **assembly**: bijective ⇒ `IsIso` for the
  `ModuleCat k` colimit map, discharging the `sorry` below.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep

namespace ContinuousCohomology

universe u

section ColimitIso

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G)

/-- **Colimit-iso crux** of the layer transport morphism (`triviality:sylow`
clause (2), citing `prop:colim-finite`).

For a **closed** subgroup `H ⊆ G` of a profinite group and a **discrete**
`G`-module `A`, the morphism of the two `U`-indexed direct systems
`layerTransportNatTrans A H hHc n` induces an **isomorphism on filtered colimits**
over the open normal subgroups `U ⊴ G`:

`colimMap (layerTransportNatTrans A H hHc n) : colim_U Hⁿ_cont(HU/U, A^U)
  ⟶ colim_U Hⁿ_cont(H/(H∩U), (res A)^{H∩U})`

is an isomorphism in `ModuleCat k`.

**NOT a term-wise iso** (module docstring): the coefficient inclusion
`A^U ↪ (res A)^{H∩U}` is strict in general; the iso appears only in the colimit.
The underlying reason (NSW, `prop:colim-finite`) is that `colim_U A^U` recovers the
whole discrete module (`isColimit_fixedModuleCocone`), so the coefficient
comparison becomes an iso after the colimit, and cohomology commutes with the
filtered colimit over `U`. -/
-- blueprint.tex triviality:sylow (2) (transport morphism is an iso after colim over U)
theorem layerTransport_colimMap_isIso (hA : IsDiscrete A)
    (hHc : IsClosed (H : Set G)) (n : ℕ) :
    IsIso (colimMap (layerTransportNatTrans A H hHc n)) := by
  -- bijective ⇒ IsIso for `ModuleCat k`, assembling the two halves
  -- (`triviality-2-3-2-2-4-2-1` injectivity, `triviality-2-3-2-2-4-2-2` surjectivity).
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨layerTransport_colimMap_injective A H hA hHc n,
    layerTransport_colimMap_surjective A H hA hHc n⟩

end ColimitIso

end ContinuousCohomology
