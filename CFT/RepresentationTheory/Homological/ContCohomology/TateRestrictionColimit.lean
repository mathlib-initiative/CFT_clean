/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateFunctor

public import CFT.RepresentationTheory.Homological.ContCohomology.RestrictionLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.HSideColimit


/-!
# Part 7: profinite restriction on `tateProfinite` — colimit regime (`i > 0`)

This module assembles the **profinite restriction morphism** on the profinite
Tate object in the positive-degree (colimit) regime, faithful to clause (b) of
`blueprint.tex \label{profinite-cohom:functor-limit}` and the res clause of
`prop:profinite-cup-compat` (iii).

For `i > 0` and an open (hence closed) subgroup `H ≤ G`,

* `tateProfinite A i = colimit (finiteLayerSystem A i.toNat)` over
  `(OpenNormalSubgroup G)ᵒᵖ` (`tateProfinite_of_pos`), and
* `tateProfinite (Rep.res H.subtype A) i = colimit (finiteLayerSystem (res A) i.toNat)`
  over `(OpenNormalSubgroup H)ᵒᵖ`.

The restriction morphism is built as the map on colimits induced by the
finite-layer restriction natural transformation `layerResNatTrans A H n`
(`RestrictionLimit.lean`) into the reindexed `H`-side system, followed by the
finality isomorphism identifying the reindexed colimit with the `H`-side colimit:
`reindexedResSystem A H n = restrictionIndexFunctor H ⋙ finiteLayerSystem (res A) n`
up to defeq, and `restrictionIndexFunctor H` is `Final`
(`restrictionIndexFunctor_final`, `HSideColimit.lean`), so
`colimit (restrictionIndexFunctor H ⋙ finiteLayerSystem (res A) n) ≅
 colimit (finiteLayerSystem (res A) n)` via `Functor.Final.colimitIso`.

## Main definitions

* `ContinuousCohomology.tateProfiniteResPos A H i hi hHc` — the profinite
  restriction `tateProfinite A i ⟶ tateProfinite (Rep.res H.subtype A) i` for
  `i > 0` (`hi : ¬ i ≤ 0`) and a closed subgroup `H` (`hHc`).

## Reuse

`layerResNatTrans` / `reindexedResSystem` (`RestrictionLimit.lean`);
`restrictionIndexFunctor` / `restrictionIndexFunctor_final`
(`HSideColimit.lean`); `tateProfinite` / `tateProfinite_of_pos` (`Tate.lean`);
`Functor.Final.colimitIso` (Mathlib). No layer-level or reindexing pieces are
redefined here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep groupCohomology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G) [CompactSpace H]

/-- **Profinite restriction morphism, colimit regime** (`i > 0`).
For a closed subgroup `H ≤ G` of a profinite group `G` and `i > 0`, the profinite
restriction `res^G_H : Ĥⁱ(G, A) ⟶ Ĥⁱ(H, res A)` on the profinite Tate object.

In degree `i > 0`, `tateProfinite _ i` is the filtered colimit of the
finite-layer inflation system, and restriction is the map on colimits induced by
the finite-layer restrictions `layerRes A H U n` (packaged as the natural
transformation `layerResNatTrans A H n` into the reindexed `H`-side system
`reindexedResSystem A H n`), post-composed with the finality identification of
that reindexed colimit with the `H`-side colimit. Since
`reindexedResSystem A H n = restrictionIndexFunctor H ⋙ finiteLayerSystem (res A) n`
definitionally, the finality isomorphism is `Functor.Final.colimitIso`
(`restrictionIndexFunctor` is `Final`, `restrictionIndexFunctor_final`).

The subgroup `H` is required to be **compact** (`[CompactSpace H]`) — for an open
(hence closed) subgroup of a profinite group this is automatic, and it is exactly
what is needed to form the profinite Tate object `tateProfinite (res A) i` at the
group `H`. The remaining `H`-side profinite instances (`IsTopologicalGroup ↥H`,
`TotallyDisconnectedSpace ↥H`) are inherited. -/
-- blueprint.tex profinite-cohom:functor-limit (b) / prop:profinite-cup-compat (iii)
--   (profinite restriction on `tateProfinite`, positive-degree colimit regime)
noncomputable def tateProfiniteResPos (i : ℤ) (hi : ¬ i ≤ 0) :
    tateProfinite A i ⟶ tateProfinite (Rep.res H.subtype A) i :=
  eqToHom (tateProfinite_of_pos A i hi)
    ≫ colimMap (layerResNatTrans A H i.toNat)
    ≫ (Functor.Final.colimitIso (restrictionIndexFunctor H)
        (finiteLayerSystem (Rep.res H.subtype A) i.toNat)).hom
    ≫ eqToHom (tateProfinite_of_pos (Rep.res H.subtype A) i hi).symm

end ContinuousCohomology
