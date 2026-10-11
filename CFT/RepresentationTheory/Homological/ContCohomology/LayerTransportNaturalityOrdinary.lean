/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportSystems


/-!
# Part 7: the ORDINARY-cohomology naturality square for the layer transport map

This module proves the arithmetic heart of the naturality-in-`U` square for the
continuous layer transport map (`triviality:sylow` clause (2), citing
`prop:colim-finite`), stated purely in **ordinary** `groupCohomology` — no
`finiteGroupCohomologyIso`, no continuous cohomology — so it has a clean
`#print axioms`.

For `V ≤ U` (both open normal in the profinite `G`, `H` a closed subgroup) the
square relates the three ordinary `groupCohomology.map` maps

* `layerRangeInflMap A H h n` — the domain-side (`HU/U`) ordinary inflation
  `Hⁿ(HU/U, A^U) ⟶ Hⁿ(HV/V, A^V)`;
* `layerTransportMap A H U n` / `layerTransportMap A H V n` — the layer transport
  maps `Hⁿ(HU/U, A^U) ⟶ Hⁿ(H/(H∩U), (res A)^{H∩U})`;
* the H-side ORDINARY discrete inflation
  `inflationMap (A := Rep.res H.subtype A) hsub n`, for the restriction subgroups
  `V.subgroupOf H ≤ U.subgroupOf H`.

## Faithfulness

The square is proved exactly as stated; no hypotheses are added.  All three maps
are `groupCohomology.map` applications, so each composite collapses (via
`groupCohomology.map_comp`) to a single `groupCohomology.map`; equality is then
`TateCohomology.map_hom_congr`, reducing to
* a group-hom square (`layerRangeMap H h ∘ layerGroupEquiv V
    = layerGroupEquiv U ∘ (H/(H∩V) ↠ H/(H∩U))`), checked by
  `QuotientGroup.induction_on`, and
* a coefficient square of `Submodule.inclusion`s, definitional at the element
  level.

## Reuse

`layerRangeInflMap`, `layerRangeMap`, `domCoeffIncl`
(`CFT/ProfiniteCohomology/LayerTransportSystems.lean`); `layerTransportMap`,
`transportCoeff` (`CFT/ProfiniteCohomology/LayerTransport.lean`); the H-side
ordinary `inflationMap`, `fixedIncl` (`CFT/ProfiniteCohomology/FiniteLayers.lean`);
`layerGroupEquiv`, `layerGroupEquiv_mk`
(`CFT/ProfiniteCohomology/LayerIso.lean`, `LayerCoefficients.lean`);
`groupCohomology.map_comp` and `groupCohomology.map_congr` (Mathlib).
-/

@[expose] public section

open CategoryTheory Rep Representation groupCohomology

namespace ContinuousCohomology

universe u

section OrdinaryNaturality

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G)

/-- **Ordinary (discrete) naturality square** underlying the layer transport
naturality (`triviality:sylow` clause (2)).

For `V ≤ U` (both open normal), the domain-side ordinary inflation
`layerRangeInflMap` followed by the level-`V` transport equals the level-`U`
transport followed by the H-side ordinary inflation `inflationMap` for the
restriction subgroups `V.subgroupOf H ≤ U.subgroupOf H`:

`layerRangeInflMap A H h n ≫ layerTransportMap A H V n
  = layerTransportMap A H U n ≫ inflationMap (A := Rep.res H.subtype A) hsub n`.

Stated in ordinary `groupCohomology`; independent of `finiteGroupCohomologyIso`
(clean `#print axioms`). -/
-- blueprint.tex triviality:sylow (2) (ordinary-cohomology naturality square)
theorem layerRangeInflMap_layerTransportMap_naturality {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : (V : Subgroup G).Normal := V.isNormal'
    haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
    haveI : ((V : Subgroup G).subgroupOf H).Normal := V.isNormal'.subgroupOf H
    layerRangeInflMap A H h n ≫ layerTransportMap A H V n
      = layerTransportMap A H U n ≫
          inflationMap (A := Rep.res H.subtype A)
            (Subgroup.subgroupOf_mono H h) n := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (V : Subgroup G).Normal := V.isNormal'
  have : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
  have : ((V : Subgroup G).subgroupOf H).Normal := V.isNormal'.subgroupOf H
  -- The H-side quotient projection `↥H/(H∩V) ↠ ↥H/(H∩U)` used by `inflationMap`.
  set q : ↥H ⧸ (V : Subgroup G).subgroupOf H →* ↥H ⧸ (U : Subgroup G).subgroupOf H :=
    QuotientGroup.map ((V : Subgroup G).subgroupOf H) ((U : Subgroup G).subgroupOf H)
      (MonoidHom.id ↥H) (by simpa using Subgroup.subgroupOf_mono H h) with hq
  -- Collapse each side of the square to a single `groupCohomology.map`.
  rw [layerRangeInflMap, layerTransportMap, layerTransportMap, inflationMap,
    ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  -- Reduce to the group-hom square and the coefficient square.
  refine groupCohomology.map_congr ?_ ?_ n
  · -- Group-hom square: both `↥H/(H∩V) →* HU/U` send `[g] ↦ [↑g] ∈ HU/U`.
    ext g
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, layerRangeMap_coe,
      QuotientGroup.mk'_apply, QuotientGroup.map_mk]
    -- `layerGroupEquiv_mk` is an `rfl`-lemma: `rw` it (a `simp` use is a silent `dsimp` unfold).
    rw [layerGroupEquiv_mk, layerGroupEquiv_mk]
    simp only [layerHom_apply, QuotientGroup.mk'_apply, QuotientGroup.map_mk, MonoidHom.id_apply]
  · -- Coefficient square: all four morphisms are `Submodule.inclusion`s.
    ext x
    rfl

end OrdinaryNaturality

end ContinuousCohomology
