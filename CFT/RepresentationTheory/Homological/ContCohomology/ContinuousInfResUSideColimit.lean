/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResMidColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.ClosedSubgroupColimit


/-!
# `↥U`-side reindexed apex identification for the continuous inflation–restriction diagram

This module supplies the (full, **no-invariants**) reindexing/apex identification
for the plain `↥U`-side finite-layer system, exactly analogous to the middle-term
construction `layerInfResMidColimIso` (`ContinuousInfResMidColimit.lean`).

For a profinite group `G`, a discrete `G`-module `A` (`hA : IsDiscrete A`) and an
open normal `U ⊴ G`, we identify the colimit over the coinitial `V ≤ U` layer
subcategory of the plain `↥U`-side system `uSideLayerSystem A ↑U n` with the
forgotten continuous cohomology of the subgroup `↥U`:

    colimit ((layerInfResIndex U).ι ⋙ uSideLayerSystem A ↑U n)
      ≅ (forgetTopModuleCat k).obj (Hⁿ_cont(↥U, res A)).

## Strategy

Two ingredients assemble the iso (mirroring `layerInfResMidColimIso`):

* **Coinitiality (cofinality).** The `V ≤ U` full subcategory inclusion
  `(layerInfResIndex U).ι` into the filtered index `(OpenNormalSubgroup G)ᵒᵖ` is
  `Functor.Final` (`layerInfResIndex_ι_final`, `ContinuousInfResMidColimit.lean`).
  Hence `Functor.Final.colimitIso` identifies
  `colimit ((layerInfResIndex U).ι ⋙ uSideLayerSystem A ↑U n)
     ≅ colimit (uSideLayerSystem A ↑U n)`.

* **Closed-subgroup layer colimit apex iso.**  With `H := (U : Subgroup G)`, which
  is closed as an open subgroup of a profinite group
  (`OpenSubgroup.isClosed`), `uSideLayerColimitIso A ↑U hA hHc n`
  (`ClosedSubgroupColimit.lean`) identifies the apex of
  `colimit (uSideLayerSystem A ↑U n)` with the forgotten `Hⁿ_cont(↥U, res A)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep.{u, u, u} k G) (n : ℕ) (U : OpenNormalSubgroup G)

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The underlying subgroup `(U : Subgroup G)` of an open normal subgroup of a
profinite group is closed (an open subgroup of a topological group is closed). -/
theorem OpenNormalSubgroup.isClosed_coe :
    IsClosed ((U : Subgroup G) : Set G) :=
  U.toOpenSubgroup.isClosed

/-- **`↥U`-side reindexed apex identification** (full, no-invariants analogue of
`layerInfResMidColimIso`).  For a profinite group `G`, a discrete `G`-module `A`
(`hA : IsDiscrete A`), an open normal `U ⊴ G` and `n : ℕ`, the colimit over the
coinitial `V ≤ U` layer subcategory of the plain `↥U`-side finite-layer system
`uSideLayerSystem A ↑U n` (`V ↦ Hⁿ_cont(UV/V, A^V)`) is identified with the
forgotten continuous cohomology `(forgetTopModuleCat k).obj Hⁿ_cont(↥U, res A)`.

Assembled as `Functor.Final.colimitIso` (cofinality of the `V ≤ U` inclusion,
`layerInfResIndex_ι_final`) composed with the closed-subgroup layer colimit apex
iso `uSideLayerColimitIso` (`ClosedSubgroupColimit.lean`) for `H := (U : Subgroup
G)` (closed as an open subgroup).  This is the `↥U`-side building block for the
short-complex colimit iso of `layerInfResDiagram A n U`; it is independent of the
invariants term.

`@[implicit_reducible]`: an iso relabel — the composite of the known isos
`Functor.Final.colimitIso` and `uSideLayerColimitIso`. -/
-- blueprint.tex triviality:sylow (2) / profinite-cohom:colim
-- (reindexed apex iso: colim of the restricted ↥U-side system ≅ Hⁿ_cont(↥U, res A))
@[implicit_reducible]
noncomputable def uSideLayerInfResColimIso (hA : IsDiscrete A) :
    colimit ((layerInfResIndex U).ι ⋙ uSideLayerSystem A (U : Subgroup G) n) ≅
      (forgetTopModuleCat k).obj
        (continuousCohomology n (discreteModel (Rep.res (U : Subgroup G).subtype A))) :=
  -- Step 1: cofinality of the `V ≤ U` inclusion.
  (Functor.Final.colimitIso (layerInfResIndex U).ι (uSideLayerSystem A (U : Subgroup G) n)) ≪≫
  -- Step 2: closed-subgroup layer colimit apex iso for `H := (U : Subgroup G)`.
  (uSideLayerColimitIso A (U : Subgroup G) hA (OpenNormalSubgroup.isClosed_coe U) n)

end ContinuousCohomology
