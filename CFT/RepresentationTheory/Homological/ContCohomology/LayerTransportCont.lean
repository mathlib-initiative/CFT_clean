/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransport

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteGroupCohomology

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerIso


/-!
# Part 7: continuous-cohomology lift of the layer transport map

This module lifts the ordinary-group-cohomology **layer transport map**
`layerTransportMap` (`CFT/ProfiniteCohomology/LayerTransport.lean`) to *continuous*
cohomology, for the profinite triviality node
(`triviality:sylow` clause (2), citing `prop:colim-finite`).

Both layer groups
`HU/U = (layerHom H U).range ⊆ G ⧸ U` and `H/(H∩U) = ↥H ⧸ (U.subgroupOf H)` are
**finite and discrete** (`U` open in the profinite `G`), so continuous cohomology
coincides with ordinary group cohomology through the forgetful functor
`forgetTopModuleCat k`, via `finiteGroupCohomologyIso`
(`CFT/ProfiniteCohomology/FiniteGroupCohomology.lean`).  We use those two
identifications to transport `layerTransportMap` into a map of the two continuous
finite-layer objects.

## Faithfulness — a MAP, not a term-wise iso

As recorded for the parent `triviality-2-3-2-2-3-3` and its sibling
`triviality-2-3-2-2-3-3-1`, the coefficient modules `A^U` and `(res A)^{H∩U}` are
**not** isomorphic term-wise (only the strict-in-general mono `A^U ↪ (res A)^{H∩U}`
of `coeffComparison`).  Consequently `continuousLayerTransportMap` is the
coefficient MAP of the two `U`-indexed direct systems; it becomes an isomorphism
only after passing to the colimit over `U` (handled by `triviality-2-3-2-2`).
**Do not** read it as a term-wise iso.

## Main definitions

* `ContinuousCohomology.continuousLayerTransportMap A H U n` — the continuous
  layer transport map, computed through `forgetTopModuleCat`:
  `Hⁿ_cont(HU/U, A^U) ⟶ Hⁿ_cont(H/(H∩U), (res A)^{H∩U})`, obtained as
  `(finiteGroupCohomologyIso _ n).hom ≫ layerTransportMap A H U n ≫
    (finiteGroupCohomologyIso _ n).inv`.

## Reuse

* `finiteGroupCohomologyIso` (`FiniteGroupCohomology.lean`) — continuous cohomology
  of a finite discrete group = ordinary group cohomology (itself a deferred
  `sorry -- proof: profinite-cohom-1-3-4-2-2-1-2-1-2`; reuse its statement).
* `layerTransportMap`, `transportCoeff` (`LayerTransport.lean`) — the ordinary
  group-cohomology transport map and its coefficient morphism.
* The finite/discrete instances for `G ⧸ U` and `↥H ⧸ (U.subgroupOf H)` from the
  `Topological` section of `LayerIso.lean`.

## Naturality in `U` and a general transport lemma

The naturality-in-`U` squares (that these transport maps commute with the
inflation transition maps of the two reindexed `U`-indexed direct systems, so
they assemble into a morphism of direct systems, which is what
`triviality-2-3-2-2` consumes) and the optional reusable
`ContinuousMulEquiv`-congruence transport lemma are split into follow-up tasks
`triviality-2-3-2-2-3-3-2-1` (naturality) and `triviality-2-3-2-2-3-3-2-2`
(general group transport lemma).
-/

@[expose] public section

open CategoryTheory Rep Representation groupCohomology

namespace ContinuousCohomology

universe u

section ContinuousTransport

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G) (U : OpenNormalSubgroup G)

/-- Discrete topology on the layer group `↥H ⧸ (U.subgroupOf H)` (its defining
subgroup is open, as `U` is open). -/
instance : DiscreteTopology (↥H ⧸ (U : Subgroup G).subgroupOf H) :=
  QuotientGroup.discreteTopology_iff.mpr (restrictionONS H U).isOpen'

/-- Discrete topology on `G ⧸ U` (`U` is open). -/
instance : DiscreteTopology (G ⧸ (U : Subgroup G)) :=
  QuotientGroup.discreteTopology_iff.mpr U.isOpen'

/-- The layer subgroup `HU/U = (layerHom H U).range ⊆ G ⧸ U` is finite (a subtype
of the finite `G ⧸ U`). -/
instance : Finite ((layerHom H U).range) := inferInstance

/-- The layer subgroup `HU/U = (layerHom H U).range` is discrete (a subtype of the
discrete `G ⧸ U`). -/
instance : DiscreteTopology ((layerHom H U).range) := inferInstance

/-- **Continuous-cohomology layer transport map** (`triviality:sylow` clause (2),
citing `prop:colim-finite`), computed through the forgetful functor
`forgetTopModuleCat k`:

`Hⁿ_cont(HU/U, A^U) ⟶ Hⁿ_cont(H/(H∩U), (res A)^{H∩U})`.

Both layer groups are finite discrete, so continuous cohomology coincides with
ordinary group cohomology via `finiteGroupCohomologyIso`; the map is the transport
of the ordinary-cohomology `layerTransportMap` across those two identifications.

**This is the coefficient MAP of the two `U`-indexed direct systems, NOT a
term-wise iso** (module docstring): `A^U ⊊ (res A)^{H∩U}` in general, so it becomes
an isomorphism only after the colimit over `U` (`triviality-2-3-2-2`).

`@[implicit_reducible]`: a transparent wrapper — the composite of `layerTransportMap` with the
two known isos `finiteGroupCohomologyIso` (as `uSideInflationMap`). -/
-- blueprint.tex triviality:sylow (2) (continuous lift of the layer transport MAP)
@[implicit_reducible]
noncomputable def continuousLayerTransportMap (n : ℕ) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
    (forgetTopModuleCat k).obj
        (continuousCohomology n
          (discreteModel (Rep.res ((layerHom H U).range).subtype
            (Rep.quotientToInvariants A (U : Subgroup G))))) ⟶
      (forgetTopModuleCat k).obj
        (continuousCohomology n
          (discreteModel (Rep.quotientToInvariants (Rep.res H.subtype A)
            ((U : Subgroup G).subgroupOf H)))) :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
  (finiteGroupCohomologyIso
      (Rep.res ((layerHom H U).range).subtype
        (Rep.quotientToInvariants A (U : Subgroup G))) n).hom ≫
    layerTransportMap A H U n ≫
    (finiteGroupCohomologyIso
      (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H)) n).inv

end ContinuousTransport

end ContinuousCohomology
