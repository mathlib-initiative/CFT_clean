/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportNaturality

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportColimitHomologyIdentify


/-!
# Part 7: surjectivity of the layer-transport colimit map

This module STATES the **surjectivity** half of the colimit-iso crux
(`triviality:sylow` clause (2), citing `prop:colim-finite`), the substantive
direction (`triviality-2-3-2-2-4-2-2`):

> the colimit-induced map `colimMap (layerTransportNatTrans A H hHc n)` is
> **surjective** on underlying `k`-modules.

Together with the injectivity half (`triviality-2-3-2-2-4-2-1`) this feeds the
`bijective ⇒ IsIso` assembly (`triviality-2-3-2-2-4-2-3`) that discharges
`layerTransport_colimMap_isIso`.

## Why surjectivity is the real content

The two `U`-indexed systems are **not** term-wise isomorphic: the coefficient
inclusion `A^U ↪ (res A)^{H∩U}` (`coeffComparison`) is strict in general.  The
transport becomes surjective only after the filtered colimit over `U`.  The
underlying reason (NSW `prop:colim-finite`) is that the coefficient comparison
becomes an **isomorphism after the colimit** over `U`: `colim_U A^U = res A`
(`isColimit_fixedModuleCocone`, `ModuleColimit.lean`) and likewise
`colim_U (res A)^{H∩U} = res A`, so every coefficient class of `(res A)^{H∩U}` is
represented at a deeper layer `V ≤ U` by one of `A^V`; transporting that
identification through the finite-layer cohomology (which commutes with the
filtered colimit over `U`) hits every class of `colim hSideLayerSystem`.

## Main statement (proof deferred)

* `ContinuousCohomology.layerTransport_colimMap_surjective` — the underlying
  `k`-linear map of `colimMap (layerTransportNatTrans A H hHc n)` is surjective,
  under the sole hypotheses `IsDiscrete A` and `H` closed.

The substance is decomposed into two focused children:

* `triviality-2-3-2-2-4-2-2-1` — the **coefficient colimit-iso**: the
  coefficient-comparison system `A^U ↪ (res A)^{H∩U}` becomes an isomorphism after
  the filtered colimit over `U` (both colimits are `res A`), so every element of
  `(res A)^{H∩U}` is represented cofinally by an element of `A^V`, `V ≤ U`;
* `triviality-2-3-2-2-4-2-2-2` — the **cohomology-transport surjectivity**:
  transport that coefficient identification through the finite-layer continuous
  cohomology (which commutes with the filtered colimit over `U`) to prove the
  surjectivity statement below.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep

namespace ContinuousCohomology

universe u

section Surjective

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G)

/-- **Surjectivity half** of the layer-transport colimit-iso crux
(`triviality:sylow` clause (2), citing `prop:colim-finite`).

For a **closed** subgroup `H ⊆ G` of a profinite group and a **discrete**
`G`-module `A`, the colimit-induced map
`colimMap (layerTransportNatTrans A H hHc n)` is **surjective** on the underlying
`k`-modules.  This is the substantive direction of the colimit iso: the two
`U`-indexed systems are not term-wise isomorphic (the coefficient inclusion
`A^U ↪ (res A)^{H∩U}` is strict), yet the transport becomes surjective after the
filtered colimit over `U` because the coefficient comparison becomes an iso in the
colimit (`colim_U A^U = res A`, `isColimit_fixedModuleCocone`). -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (surjectivity of the colim transport)
theorem layerTransport_colimMap_surjective (hA : IsDiscrete A)
    (hHc : IsClosed (H : Set G)) (n : ℕ) :
    Function.Surjective (colimMap (layerTransportNatTrans A H hHc n)).hom := by
  -- The colimit transport map is an isomorphism (Route-A identification,
  -- `colimMap_layerTransportNatTrans_isIso`), hence its underlying `k`-linear
  -- map is bijective, in particular surjective.
  have := colimMap_layerTransportNatTrans_isIso A H hA hHc n
  exact (ConcreteCategory.bijective_of_isIso _).2

end Surjective

end ContinuousCohomology
