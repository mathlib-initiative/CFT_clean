/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerTateCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ProfiniteInverseLimit


/-!
# Packaging each level-compact Tate layer `Ĥⁿ(G/U, Cᵁ)` as a `ProfiniteGrp`

For a level-compact coefficient representation `C : Rep k G` (`IsLevelCompact C`),
an open normal subgroup `U : OpenNormalSubgroup G` and a degree `n ≤ 0`, the
finite-layer Tate cohomology group

  `Ĥⁿ(G/U, Cᵁ) = (tateCohomologyFunctor n).obj (Rep.quotientToInvariants C U.toSubgroup)`

carries — by `class-formations-6-5-5-5-1`
(`CFT/ClassFormations/WholeLayerCompact.lean` and
`CFT/ClassFormations/LayerTateCompact.lean`) — the compact Hausdorff totally
disconnected topological additive group topology `wholeLayerTopology hlc U n`.
A compact Hausdorff totally disconnected (i.e. profinite) topological abelian
group is a `ProfiniteGrp` once viewed multiplicatively via the
`Multiplicative` type-tag.

This module bundles those four facts into the profinite object

  `layerTateProfiniteGrpLC C hlc U n hn : ProfiniteGrp`

which is the object-level input to the diagram-and-limit assembly of
`class-formations-6-5-5-5-3` (feeding `class-formations-6-5-5-5-3-2`). It reuses
the additive-to-multiplicative packaging `ClassFieldTheory.asProfiniteGrp`
(`ProfiniteInverseLimit.lean`), which is exactly `ProfiniteGrp.of (Multiplicative ·)`
built from the six additive topological-group instances.
-/

@[expose] public section

open CategoryTheory ContinuousCohomology Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- **The level-compact finite-layer Tate group as a profinite group**
(`cf:universal-norms-lc`, blueprint.tex 7268–7302). For `C : Rep k G`
level-compact, an open normal `U` and `n ≤ 0`, the finite-layer Tate group
`Ĥⁿ(G/U, Cᵁ) = (tateCohomologyFunctor n).obj (Rep.quotientToInvariants C U.toSubgroup)` carries
the compact Hausdorff totally disconnected topological additive group topology
`wholeLayerTopology hlc U n` (from `class-formations-6-5-5-5-1`:
`wholeLayerTopology_compactSpace`/`_t2Space`/`_isTopologicalAddGroup` and
`totallyDisconnectedSpace_layerTate`). Viewed multiplicatively via the
`Multiplicative` type-tag (packaged by `asProfiniteGrp`) it is a `ProfiniteGrp`.

The degree hypothesis `hn : n ≤ 0` is recorded for the interface (the layer is
Tate cohomology in degree `n ≤ 0`); the profinite topology itself is
degree-uniform in `n`. -/
-- blueprint.tex cf:universal-norms-lc (profinite structure on the Tate layers Ĥⁿ(G/U, Cᵁ),
-- n ≤ 0)
-- Transparent wrapper (`asProfiniteGrp` of the layer under local instances):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def layerTateProfiniteGrpLC (C : Rep k G) (hlc : IsLevelCompact C)
    (U : OpenNormalSubgroup G) (n : ℤ) (_hn : n ≤ 0) : ProfiniteGrp.{u} :=
  letI : TopologicalSpace
      ((tateCohomologyFunctor n).obj (Rep.quotientToInvariants C U.toSubgroup)) :=
    wholeLayerTopology hlc U n
  haveI : CompactSpace ((tateCohomologyFunctor n).obj (Rep.quotientToInvariants C U.toSubgroup)) :=
    wholeLayerTopology_compactSpace hlc U n
  haveI : T2Space ((tateCohomologyFunctor n).obj (Rep.quotientToInvariants C U.toSubgroup)) :=
    wholeLayerTopology_t2Space hlc U n
  haveI : TotallyDisconnectedSpace
      ((tateCohomologyFunctor n).obj (Rep.quotientToInvariants C U.toSubgroup)) :=
    totallyDisconnectedSpace_layerTate hlc U n
  haveI : IsTopologicalAddGroup
      ((tateCohomologyFunctor n).obj (Rep.quotientToInvariants C U.toSubgroup)) :=
    wholeLayerTopology_isTopologicalAddGroup hlc U n
  asProfiniteGrp ((tateCohomologyFunctor n).obj (Rep.quotientToInvariants C U.toSubgroup))

end ClassFieldTheory
