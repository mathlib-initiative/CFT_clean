/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HTwoProfiniteZ

public import CFT.RepresentationTheory.Homological.ContCohomology.Abelianization

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerPontryaginDualNatural

public import Mathlib.Topology.Algebra.PontryaginDual

/-!
# Foundations `foundations:H-2-ab`, profinite clause: `H²(G, ℤ)^∨ ≅ Gᵃᵇ`

This module states the **profinite clause** of the blueprint proposition
`foundations:H-2-ab` (blueprint.tex `\label{foundations:H-2-ab}`): for a profinite
group `G`,
```
  H²(G, ℤ)^∨ ≅ Gᵃᵇ,
```
where

* `Hⁿ` is *continuous* profinite group cohomology, so the consumed object is
  Part 7's `ContinuousCohomology.tateProfinite (Rep.trivial ℤ G ℤ) 2`
  (for `i > 0` this is `Hⁱ(G, A)`, the inflation colimit of the finite-layer
  cohomologies, `profinite-cohom:colim`);
* the degree-`2` group carries the **discrete** topology of
  `profinite-cohom:topology`(i) (`tateProfinitePosTopology`, delivered by
  `profinite-cohom-4-2-2`; it is torsion by `isTorsion_tateProfinite`), which is
  what makes the Pontryagin dual `(-)^∨` well-defined;
* `(-)^∨` is the **Pontryagin dual** `Hom_cts(-, ℝ/ℤ)`, i.e. Mathlib's
  `PontryaginDual`, the continuous characters into `Circle`; and
* `Gᵃᵇ = G/‾[G,G]‾` is the **profinite abelianization** (closure of the
  commutator subgroup), `ContinuousCohomology.profiniteAbelianization G`, a profinite group.

The isomorphism is a **topological group isomorphism** (`ContinuousMulEquiv`,
`≃ₜ*`) onto the profinite `Gᵃᵇ`; stating only an abstract group isomorphism would
weaken the blueprint's conclusion.

## Reuse

This clause *consumes* Part 7:
`ContinuousCohomology.tateProfinite`/`tateProfinitePosTopology`/`isTorsion_tateProfinite`
(the continuous profinite `H²` and its discrete torsion topology) and
`ContinuousCohomology.profiniteAbelianization` (the profinite `Gᵃᵇ` and its finite-layer limit
description `continuousMulEquivAbelianizedLimit`). Nothing of that machinery is
reintroduced here.

## Proof route (`foundations:H-2-ab`, profinite remark) — deferred

The continuous `H²(G, ℤ) = colim_U H²(G/U, ℤ)` is the filtered colimit over the
open normal `U` of the finite-level `H²(G/U, ℤ)`. Pontryagin duality sends this
filtered colimit of finite (discrete torsion) groups to the cofiltered limit of
their duals; the finite-level duality `foundations:H-2-ab`
(`TateCohomology.hTwoZDualIsoAbelianization`, applied per layer `G/U`) identifies
each dual `H²(G/U, ℤ)^∨ ≅ (G/U)ᵃᵇ`, and passing to the limit gives
`lim_U (G/U)ᵃᵇ ≅ Gᵃᵇ` (`continuousMulEquivAbelianizedLimit`). The proof is
deferred to the follow-up task `foundations-14-3-4`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep TateCohomology

namespace ContinuousCohomology

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

open scoped ContinuousCohomology in
/-- **`foundations:H-2-ab`, profinite clause.** For a profinite group `G` the
Pontryagin dual of the continuous cohomology group `H²(G, ℤ)` (a discrete torsion
group, `profinite-cohom:topology`(i)) is topologically isomorphic to the profinite
abelianization `Gᵃᵇ = G/‾[G,G]‾`.

The domain `H²(G, ℤ) = tateProfinite (Rep.trivial ℤ G ℤ) 2` is given the discrete
topology `tateProfinitePosTopology` (positive degree), viewed multiplicatively so
that `PontryaginDual` (continuous characters into `Circle`) applies. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), profinite clause
noncomputable def hTwoZPontryaginDualIsoAbelianization :
    letI : TopologicalSpace ↥(hTwoProfiniteZ G) := hTwoProfiniteZTopology G
    ContinuousMulEquiv
      (PontryaginDual (Multiplicative ↥(hTwoProfiniteZ G)))
      (ContinuousCohomology.profiniteAbelianization G) :=
  -- Compose the three isos of the profinite-remark proof route:
  --  iso 1 (foundations-14-3-4-2): the Pontryagin dual of the colimit `H²(G,ℤ)`
  --    is the limit of the layer duals
  --    (`finiteLayerPontryaginDualEquiv`);
  --  iso 2 (foundations-14-3-4-1 + naturality, foundations-14-3-4-3-1): the
  --    layer-dual limit is the abelianized limit
  --    (`continuousMulEquivLayerPontryaginDualLimit`);
  --  iso 3 (foundations-14-3-1-2-1): `lim_U (G/U)ᵃᵇ ≅ Gᵃᵇ`, used via `symm`
  --    (`continuousMulEquivAbelianizedLimit`).
  (finiteLayerPontryaginDualEquiv G).trans
    ((continuousMulEquivLayerPontryaginDualLimit G).trans
      (ContinuousCohomology.profiniteAbelianization.continuousMulEquivAbelianizedLimit G).symm)

/-- The underlying map of `hTwoZPontryaginDualIsoAbelianization`: the composite of its three
isos — the API at the intended unfolding point of the definition. -/
theorem hTwoZPontryaginDualIsoAbelianization_apply
    (χ : letI : TopologicalSpace ↥(hTwoProfiniteZ G) := hTwoProfiniteZTopology G
      PontryaginDual (Multiplicative ↥(hTwoProfiniteZ G))) :
    letI : TopologicalSpace ↥(hTwoProfiniteZ G) := hTwoProfiniteZTopology G
    hTwoZPontryaginDualIsoAbelianization G χ
      = (ContinuousCohomology.profiniteAbelianization.continuousMulEquivAbelianizedLimit G).symm
          (continuousMulEquivLayerPontryaginDualLimit G
            (finiteLayerPontryaginDualEquiv G χ)) :=
  rfl

open ContinuousCohomology.profiniteAbelianization in
/-- **Cone-leg law for the abelianized-limit iso.** The `U`-projection of the
categorical limit `varprojlim_U (G/U)ᵃᵇ` composed with the topological iso
`continuousMulEquivAbelianizedLimit G : Gᵃᵇ ≃ₜ* varprojlim_U (G/U)ᵃᵇ` is the
finite-layer cone component `abelianizedProj G U`.  (`limit.isoLimitCone_inv_π`
for the explicit `ProfiniteGrp.limitCone`.) -/
-- blueprint.tex foundations:H-2-ab (profinite remark: cone leg of `Gᵃᵇ ≅ varprojlim (G/U)ᵃᵇ`)
theorem limitπ_continuousMulEquivAbelianizedLimit
    (U : OpenNormalSubgroup G) (x : ContinuousCohomology.profiniteAbelianization G) :
    (Limits.limit.π (abelianizedDiagram G) U)
        (continuousMulEquivAbelianizedLimit G x)
      = abelianizedProj G U x := by
  rw [continuousMulEquivAbelianizedLimit_apply]
  exact (ConcreteCategory.congr_hom
    (limit.isoLimitCone_inv_π ⟨_, ProfiniteGrp.limitConeIsLimit (abelianizedDiagram G)⟩ U)
    (toAbelianizedLimit G x)).trans (toAbelianizedLimit_val_apply G x U)

open ContinuousCohomology.profiniteAbelianization in
omit [TotallyDisconnectedSpace G] in
/-- **Cone-leg law for the layer-dual-limit iso.** The `U`-projection of the
categorical limit `varprojlim_U (G/U)ᵃᵇ` composed with the middle iso
`continuousMulEquivLayerPontryaginDualLimit G` reads off the layer-`U` coordinate
`w.val U` transported by the layer duality `finiteLayerPontryaginDualDiagramIso`.
(`HasLimit.isoOfNatIso_hom_π` + `limit.isoLimitCone_inv_π`.) -/
-- blueprint.tex foundations:H-2-ab (profinite remark: cone leg of the layer-dual limit)
theorem limitπ_continuousMulEquivLayerPontryaginDualLimit (U : OpenNormalSubgroup G)
    (w : ProfiniteGrp.limit (finiteLayerPontryaginDualDiagram G)) :
    (Limits.limit.π (abelianizedDiagram G) U)
        (continuousMulEquivLayerPontryaginDualLimit G w)
      = (finiteLayerPontryaginDualDiagramIso G).hom.app U (w.val U) := by
  rw [continuousMulEquivLayerPontryaginDualLimit_apply]
  exact (ConcreteCategory.congr_hom
    (HasLimit.isoOfNatIso_hom_π (finiteLayerPontryaginDualDiagramIso G) U)
    ((limit.isoLimitCone
      ⟨_, ProfiniteGrp.limitConeIsLimit (finiteLayerPontryaginDualDiagram G)⟩).inv w)).trans
    (congrArg (ConcreteCategory.hom ((finiteLayerPontryaginDualDiagramIso G).hom.app U))
      (ConcreteCategory.congr_hom (limit.isoLimitCone_inv_π
        ⟨_, ProfiniteGrp.limitConeIsLimit (finiteLayerPontryaginDualDiagram G)⟩ U) w))

open ContinuousCohomology.profiniteAbelianization in
omit [TotallyDisconnectedSpace G] in
/-- **Layer-`U` component of the layer-duality diagram iso** is the underlying
`MulEquiv` of the finite layer duality `layerPontryaginDualEquiv G U`
(`foundations:H-2-ab`, finite clause at the layer `G/U`, containing
`hTwoZDualIsoAbelianization (G/U)` via `layerDualAddEquiv`). -/
-- blueprint.tex foundations:H-2-ab (finite clause at the layer, via the diagram iso)
theorem finiteLayerPontryaginDualDiagramIso_hom_app_apply (U : OpenNormalSubgroup G)
    (z : PontryaginDual
      (Multiplicative ↑((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)))) :
    (finiteLayerPontryaginDualDiagramIso G).hom.app U z
      = layerPontryaginDualMulEquiv G U z := by
  rfl

open scoped ContinuousCohomology in
open ContinuousCohomology.profiniteAbelianization in
/-- **Layer restriction of the profinite `foundations:H-2-ab` iso** (third
restriction square for `abelianizedProj_recNakayamaMul`, task
`class-formations-10-1-3`).  For a profinite group `G` and an open normal subgroup
`U`, the profinite duality
`hTwoZPontryaginDualIsoAbelianization G : Θ²(G,ℤ)^∨ ≅ Gᵃᵇ` restricts on the layer
`U` — via the codomain projection `abelianizedProj G U : Gᵃᵇ →* (G/U)ᵃᵇ` — to the
**finite** layer duality `layerPontryaginDualMulEquiv G U`
(`H²(G/U,ℤ)^∨ ≅ (G/U)ᵃᵇ`, the underlying `MulEquiv` of `layerPontryaginDualEquiv`,
containing the finite `hTwoZDualIsoAbelianization (G/U)`) precomposed with the
layer restriction of the dual `finiteLayerPontryaginDualLeg G U : Θ²(G,ℤ)^∨ →
H²(G/U,ℤ)^∨`.

The proof assembles the three cone-leg laws of the equivalences assembling
`hTwoZPontryaginDualIsoAbelianization`
(`finiteLayerPontryaginDualEquiv ≫ continuousMulEquivLayerPontryaginDualLimit ≫
(continuousMulEquivAbelianizedLimit).symm`):
`limitπ_continuousMulEquivAbelianizedLimit` (codomain projection),
`limitπ_continuousMulEquivLayerPontryaginDualLimit` (middle iso), and
`finiteLayerPontryaginDualDiagramIso_hom_app_apply` (layer duality), with the
leg-`U` of `finiteLayerPontryaginDualEquiv` being `finiteLayerPontryaginDualLeg`. -/
-- blueprint.tex foundations:H-2-ab (profinite + finite clauses, layer restriction square)
theorem abelianizedProj_hTwoZPontryaginDualIsoAbelianization (U : OpenNormalSubgroup G)
    (χ : letI : TopologicalSpace ↥(hTwoProfiniteZ G) := hTwoProfiniteZTopology G
      PontryaginDual (Multiplicative ↥(hTwoProfiniteZ G))) :
    letI : TopologicalSpace ↥(hTwoProfiniteZ G) := hTwoProfiniteZTopology G
    abelianizedProj G U (hTwoZPontryaginDualIsoAbelianization G χ)
      = layerPontryaginDualMulEquiv G U (finiteLayerPontryaginDualLeg G U χ) := by
  rw [hTwoZPontryaginDualIsoAbelianization_apply, ← limitπ_continuousMulEquivAbelianizedLimit,
    ContinuousMulEquiv.apply_symm_apply, limitπ_continuousMulEquivLayerPontryaginDualLimit,
    finiteLayerPontryaginDualEquiv_apply_val, finiteLayerPontryaginDualDiagramIso_hom_app_apply]

end ContinuousCohomology
