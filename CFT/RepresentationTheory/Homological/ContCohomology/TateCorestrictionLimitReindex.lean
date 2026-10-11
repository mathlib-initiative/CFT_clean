/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HSideColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.Tate

public import CFT.RepresentationTheory.Homological.ContCohomology.TateCorestrictionLimit

public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Part 7: initiality of `{U ⊴ G : U ⊆ H}` and the deflation-limit reindexing

This module provides the **limit-side substrate** for assembling the profinite
corestriction morphism `tateProfiniteCor A H i` in the deflation-limit regime
(`i ≤ 0`; blueprint `\label{profinite-cohom:functor-limit}` clause (c), Tate form).

The per-layer Tate corestriction `tateLayerCor A H U hUH i`
(`TateCorestrictionLimit.lean`) is indexed over the sub-poset
`{U ⊴ G : U ⊆ H}` of `OpenNormalSubgroup G`.  To assemble these layer maps into a
morphism between the two profinite Tate *limits* we need, dually to the
colimit-side cofinality of `HSideColimit.lean`:

1. the inclusion of the sub-poset `{U ⊴ G : U ⊆ H}` into `OpenNormalSubgroup G` is
   **initial** (`CategoryTheory.Functor.Initial`) — cofinal *downward*, because the
   open normal `U ⊆ H` form a neighbourhood basis of `1`;
2. the resulting **deflation-limit reindexing identifications**: the limit of the
   G-side deflation diagram `tateProfiniteDiagram A i hi` is computed by its
   restriction to `{U ⊆ H}`, and the H-side limit
   `tateProfinite (Rep.res H.subtype A) i` (`i ≤ 0`) is likewise computed by the
   H-side deflation diagram reindexed along `U ↦ U.subgroupOf H` over `{U ⊆ H}`.

## Main definitions

* `ContinuousCohomology.subposetLE H` — the object property
  `fun U => (U : Subgroup G) ≤ H` on `OpenNormalSubgroup G`; its full subcategory
  is the index poset `{U ⊴ G : U ⊆ H}`.
* `ContinuousCohomology.restrictionLimitFunctor H` — the (non-opposite)
  reindexing functor `OpenNormalSubgroup G ⥤ OpenNormalSubgroup H`, `U ↦ U.subgroupOf H`.

## Main results

* `ContinuousCohomology.exists_subposet_le` — **cofinality downward**: for every
  open normal `U ⊴ G` there is an open normal `V ⊴ G` with `V ⊆ H` and `V ≤ U`
  (requires `H` open).
* `ContinuousCohomology.subposetι_initial` — the sub-poset inclusion is
  `Functor.Initial`.
* `ContinuousCohomology.restrictionLimitFunctor_initial` — `U ↦ U.subgroupOf H`
  is `Functor.Initial` (dual of `restrictionIndexFunctor_final`).
* `ContinuousCohomology.isLimit_whisker_tateProfiniteDiagram` — the G-side limit
  identification over `{U ⊆ H}`.
* `ContinuousCohomology.isLimit_whisker_tateProfiniteDiagram_res` — the H-side
  deflation-limit reindexing identification over `{U ⊆ H}`.

## Reuse

`restrictionONS` / `restrictionONS_mono` / `exists_subgroupOf_le` (HSideColimit.lean);
`tateProfiniteDiagram` / `tateProfinite` (Tate.lean); the filtered-initial criteria
`Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful` /
`Functor.initial_of_exists_of_isCofiltered`
(`Mathlib/CategoryTheory/Filtered/Final.lean`) and the reindexing equivalence
`Functor.Initial.isLimitWhiskerEquiv` (`Mathlib/CategoryTheory/Limits/Final.lean`).
No deflation/transition piece is redefined.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep groupCohomology

namespace ContinuousCohomology

universe u

section Index

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The object property `fun U => (U : Subgroup G) ≤ H` on `OpenNormalSubgroup G`.
Its full subcategory `(subposetLE H).FullSubcategory` is the index poset
`{U ⊴ G : U ⊆ H}` over which the per-layer Tate corestriction is defined. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (the index sub-poset `{U ⊆ H}`)
@[implicit_reducible]
def subposetLE (H : Subgroup G) : ObjectProperty (OpenNormalSubgroup G) :=
  fun U => (U : Subgroup G) ≤ H

/-- The (non-opposite) reindexing functor `OpenNormalSubgroup G ⥤ OpenNormalSubgroup H`
sending an open normal `U ⊴ G` to `H ∩ U = U.subgroupOf H`.  This is the
limit-side counterpart of `restrictionIndexFunctor` (which is its opposite). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (reindexing `U ↦ H∩U`, limit side)
@[implicit_reducible]
def restrictionLimitFunctor (H : Subgroup G) :
    OpenNormalSubgroup G ⥤ OpenNormalSubgroup H :=
  (restrictionONS_mono H).functor

end Index

section Cofinal

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] (H : Subgroup G)

/-- **Cofinality downward of `{U ⊴ G : U ⊆ H}`** (limit-side analogue of
`exists_subgroupOf_le`). For a profinite group `G` and an **open** subgroup `H`,
every open normal `U ⊴ G` contains some open normal `V ⊴ G` with `V ⊆ H`: take an
open normal `U₀ ⊆ H` (which exists because `H` is an open neighbourhood of `1`) and
set `V = U₀ ⊓ U`, so `V ≤ U₀ ≤ H` and `V ≤ U`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (`{U ⊆ H}` cofinal downward)
theorem exists_subposet_le (hH : IsOpen (H : Set G)) (U : OpenNormalSubgroup G) :
    ∃ V : OpenNormalSubgroup G, (V : Subgroup G) ≤ H ∧ V ≤ U := by
  obtain ⟨U₀, hU₀⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hH (one_mem H)
  refine ⟨U₀ ⊓ U, ?_, inf_le_right⟩
  refine le_trans inf_le_left ?_
  intro x hx
  exact hU₀ hx

/-- The sub-poset inclusion `(subposetLE H).ι : {U ⊆ H} ⥤ OpenNormalSubgroup G` is
**initial** (`CategoryTheory.Functor.Initial`): the target is cofiltered (a
`SemilatticeInf`), the inclusion is fully faithful, and `exists_subposet_le`
supplies, for every `U ⊴ G`, an object `V ⊆ H` below it. This is the limit-side
analogue of `restrictionIndexFunctor_final`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (`{U ⊆ H}` initial ⇒ reindex the limit)
theorem subposetι_initial (hH : IsOpen (H : Set G)) : (subposetLE H).ι.Initial :=
  Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful _ (fun U => by
    obtain ⟨V, hVH, hVU⟩ := exists_subposet_le H hH U
    exact ⟨⟨V, hVH⟩, ⟨homOfLE hVU⟩⟩)

/-- The reindexing functor `U ↦ U.subgroupOf H` is **initial** (limit-side dual of
`restrictionIndexFunctor_final`): its source `OpenNormalSubgroup G` is cofiltered
and `exists_subgroupOf_le` supplies, for every `V ⊴ H`, some `U ⊴ G` with
`U.subgroupOf H ≤ V`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (`{H∩U}` cofinal ⇒ reindex the limit)
theorem restrictionLimitFunctor_initial : (restrictionLimitFunctor H).Initial := by
  apply Functor.initial_of_exists_of_isCofiltered
  · intro V
    obtain ⟨U, hUV⟩ := exists_subgroupOf_le H V
    exact ⟨U, ⟨homOfLE hUV⟩⟩
  · intro d c s s'
    exact ⟨c, 𝟙 c, Subsingleton.elim _ _⟩

end Cofinal

section Reindex

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] (A : Rep k G) (H : Subgroup G)

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- **G-side deflation-limit reindexing** (`profinite-cohom:functor-limit` clause
(c)). For an **open** subgroup `H ⊆ G` of a profinite group, the limit cone of the
G-side deflation inverse system `tateProfiniteDiagram A i hi` (`i ≤ 0`), restricted
(whiskered) along the initial inclusion `{U ⊆ H} ↪ OpenNormalSubgroup G`, is still
a limit cone. Hence `tateProfinite A i = lim_{U ⊆ H, def} Ĥⁱ(G/U, A^U)` may be
computed over the sub-poset `{U ⊆ H}` indexing the per-layer Tate corestriction. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (`tateProfinite A i` computed over `{U ⊆ H}`)
theorem isLimit_whisker_tateProfiniteDiagram (hH : IsOpen (H : Set G)) (i : ℤ) (hi : i ≤ 0) :
    Nonempty (IsLimit ((limit.cone (tateProfiniteDiagram A i hi)).whisker (subposetLE H).ι)) := by
  have := subposetι_initial H hH
  exact ⟨(Functor.Initial.isLimitWhiskerEquiv (subposetLE H).ι _).symm (limit.isLimit _)⟩

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- **H-side deflation-limit reindexing identification** (`profinite-cohom:functor-limit`
clause (b)/(c), limit side). For an **open** subgroup `H ⊆ G` of a profinite group
and a discrete `G`-module `A`, the limit cone of the H-side deflation inverse system
`tateProfiniteDiagram (Rep.res H.subtype A) i hi` (`i ≤ 0`), reindexed (whiskered)
along the initial composite `{U ⊆ H} ↪ OpenNormalSubgroup G → OpenNormalSubgroup H`,
`U ↦ U.subgroupOf H`, is still a limit cone.

Hence `tateProfinite (Rep.res H.subtype A) i = lim_{U ⊆ H, def} Ĥⁱ(H/(U∩H), (A↓H)^{U∩H})`
is computed over the *same* sub-poset `{U ⊆ H}` that indexes the G-side limit
(`isLimit_whisker_tateProfiniteDiagram`) and the per-layer Tate corestriction
`tateLayerCor` — the deflation-limit analogue of `isColimit_whisker_finiteLayerCocone`.

Openness of `H` gives `IsClosed (H : Set G)`, hence `CompactSpace ↥H`, so `↥H` is
profinite and the H-side deflation diagram is defined. -/
-- blueprint.tex profinite-cohom:functor-limit (b)/(c) (H-side limit reindexed over `{U ⊆ H}`)
theorem isLimit_whisker_tateProfiniteDiagram_res (hH : IsOpen (H : Set G)) (i : ℤ) (hi : i ≤ 0) :
    haveI : CompactSpace H :=
      isCompact_iff_compactSpace.mp (H.isClosed_of_isOpen hH).isCompact
    Nonempty (IsLimit ((limit.cone (tateProfiniteDiagram (Rep.res H.subtype A) i hi)).whisker
      ((subposetLE H).ι ⋙ restrictionLimitFunctor H))) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp (H.isClosed_of_isOpen hH).isCompact
  have := subposetι_initial H hH
  have := restrictionLimitFunctor_initial H
  have : ((subposetLE H).ι ⋙ restrictionLimitFunctor H).Initial :=
    Functor.initial_comp _ _
  exact ⟨(Functor.Initial.isLimitWhiskerEquiv
    ((subposetLE H).ι ⋙ restrictionLimitFunctor H) _).symm (limit.isLimit _)⟩

end Reindex

end ContinuousCohomology
