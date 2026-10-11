/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransport


/-!
# Part 7: finite ordinary-cohomology transport-vs-restriction square

This module proves the finite, `finiteGroupCohomologyIso`-free change-of-group
identity underlying the per-layer compatibility of the profinite triviality
node (`triviality:sylow` clause (2)): the restriction of ordinary group
cohomology from `HU/U = (layerHom H U).range` to `H/(H∩U)` composed with the
layer transport map `layerTransportMap` equals the direct finite-layer
restriction `layerRes`.

Concretely, for `H : Subgroup G`, `U : OpenNormalSubgroup G`, `n : ℕ`:

`TateCohomology.res (Rep.quotientToInvariants A U) ((layerHom H U).range) n ≫
layerTransportMap A H U n
  = layerRes A H U n`.

Both sides are single `groupCohomology.map`s: the left-hand composite collapses
by `groupCohomology.map_comp` to a map along
`((layerHom H U).range).subtype.comp (layerGroupEquiv H U)`, which is exactly the
finite-layer inclusion `restrictionQuotientMap H U` (both send the coset `[h]`
to `↑h ∈ G ⧸ U`); the coefficient morphisms `transportCoeff` and `fixedInclRes`
are both the fixed-submodule inclusion `A^U ↪ (res A)^{H∩U}`. Bifunctoriality
(`map_comp`, `map_hom_congr`) then closes it, exactly as in
`map_e_fixedInclRes_eq_transport_coeff`.

## Reuse

`layerTransportMap`, `transportCoeff` from
`CFT/ProfiniteCohomology/LayerTransport.lean`; `layerRes`, `fixedInclRes`,
`restrictionQuotientMap` from `CFT/ProfiniteCohomology/RestrictionLimit.lean`;
`layerHom`, `layerGroupEquiv` from `CFT/ProfiniteCohomology/LayerIso.lean`;
`groupCohomology.map`/`map_comp` and the change-of-group helper `map_hom_congr`
from `CFT/Foundations/ChangeOfGroup.lean`.
-/

@[expose] public section

open CategoryTheory Rep Representation groupCohomology

namespace ContinuousCohomology

universe u

section TransportRes

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  (A : Rep k G) (H : Subgroup G) (W₀ : OpenNormalSubgroup G)

/-- **Finite change-of-group square (fgc-free heart of the per-layer
compatibility).** Restriction of ordinary group cohomology from the finite
layer `HU/U = (layerHom H U).range` to `H/(H∩U)`, followed by the layer
transport map `layerTransportMap` (transport along the second-iso group iso
`layerGroupEquiv` with the coefficient inclusion `transportCoeff : A^U ↪
(res A)^{H∩U}`), equals the direct finite-layer restriction `layerRes`. -/
-- blueprint.tex triviality:sylow (2) (finite transport-vs-restriction square)
theorem res_layerTransportMap_eq_layerRes (n : ℕ) :
    haveI : (W₀ : Subgroup G).Normal := W₀.isNormal'
    haveI : ((W₀ : Subgroup G).subgroupOf H).Normal := W₀.isNormal'.subgroupOf H
    TateCohomology.res (Rep.quotientToInvariants A (W₀ : Subgroup G)) ((layerHom H W₀).range) n
        ≫ layerTransportMap A H W₀ n
      = layerRes A H (W₀ : Subgroup G) n := by
  have : (W₀ : Subgroup G).Normal := W₀.isNormal'
  have : ((W₀ : Subgroup G).subgroupOf H).Normal := W₀.isNormal'.subgroupOf H
  rw [TateCohomology.res, layerTransportMap, layerRes, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ n
  · ext x
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, MonoidHom.comp_apply, QuotientGroup.mk'_apply, layerGroupEquiv_mk]
    rfl
  · ext x
    rfl

end TransportRes

end ContinuousCohomology
