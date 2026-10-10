/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HSideColimit

public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Part 7: the second-isomorphism layer iso `H/(H∩U) ≅ HU/U`

For a subgroup `H ⊆ G` and an open normal subgroup `U ⊴ G`, the second
isomorphism theorem identifies the finite layer group `H/(H∩U)` with the image
`HU/U` of `H` in the finite quotient `G ⧸ U`:

> `↥H ⧸ (H ∩ U) ≅ HU/U ⊆ G ⧸ U`,
>
> -- blueprint.tex profinite-cohom:functor-limit clause (b) (the layer groups)

The iso is induced by inclusion: it is `QuotientGroup.quotientKerEquivRange`
applied to the composite `f : ↥H →* G ⧸ U` of `H.subtype` with
`QuotientGroup.mk' U`, whose kernel is exactly `H ∩ U = U.subgroupOf H` and whose
range is the image `HU/U` of `H` in `G ⧸ U`. Since (for `U` open in a profinite
`G`) the quotient `G ⧸ U` is finite discrete, both sides are finite discrete and
the group iso upgrades to a `ContinuousMulEquiv`.

## Main definitions

* `ContinuousCohomology.layerHom H U` — the composite `↥H →* G ⧸ U`.
* `ContinuousCohomology.layerGroupEquiv H U` — the group iso
  `↥H ⧸ (U.subgroupOf H) ≃* (layerHom H U).range`.
* `ContinuousCohomology.layerContinuousMulEquiv H U` — the same iso as a
  `ContinuousMulEquiv` (both sides finite discrete).

## Reuse

The underlying group iso is the Mathlib second-isomorphism-theorem route
`QuotientGroup.quotientKerEquivRange` (`Mathlib/GroupTheory/QuotientGroup/Basic.lean`).
Finiteness of `G ⧸ U` for `U` open in a profinite `G` is
`Subgroup.quotient_finite_of_isOpen`; the discrete topology on `G ⧸ U` is
`QuotientGroup.discreteTopology_iff`.
-/

@[expose] public section

open CategoryTheory Rep

namespace ContinuousCohomology

universe u

section LayerIso

variable {G : Type u} [Group G] [TopologicalSpace G] (H : Subgroup G) (U : OpenNormalSubgroup G)

/-- The composite `↥H →* G ⧸ U` of the inclusion `H.subtype` with the quotient
map `QuotientGroup.mk' U`. Its kernel is `H ∩ U = U.subgroupOf H`
(`layerHom_ker`) and its range is the image `HU/U` of `H` in `G ⧸ U`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (the map `H ↪ G → G/U`)
@[implicit_reducible]
def layerHom : ↥H →* G ⧸ (U : Subgroup G) :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  (QuotientGroup.mk' (U : Subgroup G)).comp H.subtype

@[simp]
theorem layerHom_apply (x : ↥H) :
    layerHom H U x = QuotientGroup.mk' (U : Subgroup G) (x : G) := rfl

/-- The kernel of `layerHom H U` is `H ∩ U = U.subgroupOf H`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (`ker(H → G/U) = H ∩ U`)
theorem layerHom_ker : (layerHom H U).ker = (U : Subgroup G).subgroupOf H := by
  ext x
  simp [MonoidHom.mem_ker, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]

/-- **Second isomorphism theorem, layer form** (`profinite-cohom:functor-limit`
clause (b)). The group iso `↥H ⧸ (H ∩ U) ≅ HU/U`, where `HU/U` is the range of
`layerHom H U`, i.e. the image of `H` in the finite quotient `G ⧸ U`. It is the
genuine inclusion-induced iso `QuotientGroup.quotientKerEquivRange`, transported
along `layerHom_ker` so its domain is written `↥H ⧸ (U.subgroupOf H)`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (`H/(H∩U) ≅ HU/U`)
noncomputable def layerGroupEquiv :
    (↥H ⧸ (U : Subgroup G).subgroupOf H) ≃* (layerHom H U).range :=
  (QuotientGroup.quotientMulEquivOfEq (layerHom_ker H U).symm).trans
    (QuotientGroup.quotientKerEquivRange (layerHom H U))

end LayerIso

section Topological

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (H : Subgroup G) (U : OpenNormalSubgroup G)

/-- The finite layer quotient `G ⧸ U` is finite (`U` open in the compact `G`). -/
instance : Finite (G ⧸ (U : Subgroup G)) :=
  Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.isOpen'

/-- The layer group `↥H ⧸ (H ∩ U)` is finite: it is `MulEquiv` (via
`layerGroupEquiv`) to the range `HU/U`, a subtype of the finite `G ⧸ U`. -/
instance : Finite (↥H ⧸ (U : Subgroup G).subgroupOf H) :=
  Finite.of_equiv _ (layerGroupEquiv H U).symm.toEquiv

/-- **The layer iso as a `ContinuousMulEquiv`** (`profinite-cohom:functor-limit`
clause (b)). For a closed (indeed any) subgroup `H ⊆ G` of a profinite group and
an open normal `U ⊴ G`, the second-isomorphism-theorem iso
`↥H ⧸ (H ∩ U) ≅ HU/U` of `layerGroupEquiv` is a homeomorphism as well: both
sides are finite discrete (`G ⧸ U` is finite discrete because `U` is open in the
compact `G`; the subtype `HU/U` and the layer quotient inherit the discrete
topology), so `layerGroupEquiv` and its inverse are automatically continuous.

`@[implicit_reducible]`: a transparent wrapper — a structure literal extending the known
`layerGroupEquiv H U` by the two continuity `Prop` fields. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (`H/(H∩U) ≅ HU/U` topologically)
@[implicit_reducible]
noncomputable def layerContinuousMulEquiv :
    (↥H ⧸ (U : Subgroup G).subgroupOf H) ≃ₜ* (layerHom H U).range := by
  haveI : DiscreteTopology (↥H ⧸ (U : Subgroup G).subgroupOf H) :=
    QuotientGroup.discreteTopology_iff.mpr (restrictionONS H U).isOpen'
  haveI : DiscreteTopology (G ⧸ (U : Subgroup G)) :=
    QuotientGroup.discreteTopology_iff.mpr U.isOpen'
  exact
    { layerGroupEquiv H U with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

end Topological

end ContinuousCohomology
