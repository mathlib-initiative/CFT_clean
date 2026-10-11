/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HSideColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.Tate

public import Mathlib.CategoryTheory.Filtered.Final

/-!
# Part 7: the `H`-side finite-layer *limit* reindexing (deflation regime, `i ≤ 0`)

For a subgroup `H ⊆ G` of a profinite group, `HSideColimit.lean` provides the
*colimit-regime* reindexing along `U ↦ H ∩ U = U.subgroupOf H`, packaged as the
functor `restrictionIndexFunctor H` on the **opposite** category
`(OpenNormalSubgroup G)ᵒᵖ ⥤ (OpenNormalSubgroup H)ᵒᵖ` (the shape for filtered
colimits).

The deflation Tate object `tateProfinite A i = limit (tateProfiniteDiagram A i)`
(`i ≤ 0`, `Tate.lean`) is a **limit** of a functor on the *non-opposite* category
`OpenNormalSubgroup G ⥤ ModuleCat`. So the limit regime needs the **covariant**
analogue of the reindexing, together with its **initiality** (the limit-side dual
of `restrictionIndexFunctor_final`), which then identifies the `H`-side deflation
limit reindexed over `U ⊴ G` with the genuine `H`-side deflation limit.

## Main definitions

* `ContinuousCohomology.restrictionIndexFunctorLim H` — the covariant
  reindexing functor `OpenNormalSubgroup G ⥤ OpenNormalSubgroup H`,
  `U ↦ U.subgroupOf H = H ∩ U` (object map reuses `restrictionONS H`, arrow map is
  the monotonicity `restrictionONS_mono H`).

## Main results

* `ContinuousCohomology.restrictionIndexFunctorLim_initial` — the covariant
  reindexing functor is `CategoryTheory.Functor.Initial` (the limit-side analogue
  of `restrictionIndexFunctor_final`), a direct consequence of the cofinality
  `exists_subgroupOf_le`.
* `ContinuousCohomology.tateProfiniteReindexLimIso` — the `H`-side deflation
  **limit** identification: for `i ≤ 0`,
  `limit (restrictionIndexFunctorLim H ⋙ tateProfiniteDiagram (Rep.res H.subtype A) i hi)
     ≅ limit (tateProfiniteDiagram (Rep.res H.subtype A) i hi)`,
  from `Functor.Initial.limitIso`.

## Reuse

Object map/cofinality: `restrictionONS`, `restrictionONS_mono`,
`exists_subgroupOf_le` (`HSideColimit.lean`). Deflation limit: `tateProfiniteDiagram`,
`tateProfinite_of_nonpos` (`Tate.lean`). Initiality criterion:
`CategoryTheory.Functor.initial_of_exists_of_isCofiltered`
(`Mathlib/CategoryTheory/Filtered/Final.lean`). The limit reindexing iso:
`CategoryTheory.Functor.Initial.limitIso` (`Mathlib/CategoryTheory/Limits/Final.lean`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep

namespace ContinuousCohomology

universe u

section IndexLim

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The **covariant reindexing functor** `OpenNormalSubgroup G ⥤ OpenNormalSubgroup H`
sending an open normal `U ⊴ G` to `H ∩ U = U.subgroupOf H`. It is the limit-regime
analogue of `restrictionIndexFunctor H` (which lives on the *opposite* category for
colimits). The object map reuses `restrictionONS H`; the arrow map is the
monotonicity `restrictionONS_mono H` of `U ↦ H ∩ U`. Pulling the `H`-side deflation
inverse system back along this functor produces the system indexed by `U ⊴ G`. -/
-- blueprint.tex profinite-cohom:tate-profinite (covariant reindexing `U ↦ H∩U`, limit regime)
@[implicit_reducible]
def restrictionIndexFunctorLim (H : Subgroup G) :
    OpenNormalSubgroup G ⥤ OpenNormalSubgroup H :=
  (restrictionONS_mono H).functor

@[simp]
theorem restrictionIndexFunctorLim_obj (H : Subgroup G) (U : OpenNormalSubgroup G) :
    (restrictionIndexFunctorLim H).obj U = restrictionONS H U := rfl

end IndexLim

section InitialLim

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] (H : Subgroup G)

/-- **Initiality of the covariant reindexing** `U ↦ H ∩ U`
(`profinite-cohom:tate-profinite`, limit regime): the intersections `H ∩ U` (over
open normal `U ⊴ G`) are coinitial among all open normal subgroups of `H`. This is
the limit-side analogue of `restrictionIndexFunctor_final` and reuses exactly the
same cofinality `exists_subgroupOf_le`; the second (equalizer) clause of the
cofiltered-initial criterion is automatic because a preorder category has
subsingleton hom-sets. Initiality is what lets us reindex the `H`-side deflation
limit along `U ⊴ G` without changing it. -/
-- blueprint.tex profinite-cohom:tate-profinite (`{H∩U}` coinitial ⇒ reindex the limit)
instance restrictionIndexFunctorLim_initial : (restrictionIndexFunctorLim H).Initial := by
  apply Functor.initial_of_exists_of_isCofiltered
  · intro V
    obtain ⟨U, hUV⟩ := exists_subgroupOf_le H V
    exact ⟨U, ⟨homOfLE hUV⟩⟩
  · intro d c s s'
    exact ⟨c, 𝟙 c, Subsingleton.elim _ _⟩

end InitialLim

section LimitReindex

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] (A : Rep k G) (H : Subgroup G)
  [CompactSpace H]

/-- **H-side deflation-limit identification** (`profinite-cohom:tate-profinite`,
deflation regime `i ≤ 0`). For a subgroup `H ⊆ G` of a profinite group and a
discrete `G`-module `A`, the `H`-side deflation inverse system
`tateProfiniteDiagram (Rep.res H.subtype A) i hi`, reindexed along the initial
covariant functor `U ↦ H ∩ U`, has the same limit as the original `H`-side system:

  `limit (restrictionIndexFunctorLim H ⋙ tateProfiniteDiagram (res A) i hi)
     ≅ limit (tateProfiniteDiagram (res A) i hi)`.

Together with `tateProfinite_of_nonpos` (which identifies
`tateProfinite (Rep.res H.subtype A) i` with the right-hand limit for `i ≤ 0`),
this exhibits the `H`-side profinite Tate object as the limit of the reindexed
deflation system over `U ⊴ G` — the target of the limit-regime restriction
morphism. It is `Functor.Initial.limitIso` for the initial reindexing functor
(`restrictionIndexFunctorLim_initial`). -/
-- blueprint.tex profinite-cohom:tate-profinite (reindexed `H`-side deflation limit)
noncomputable def tateProfiniteReindexLimIso (i : ℤ) (hi : i ≤ 0) :
    limit (restrictionIndexFunctorLim H ⋙ tateProfiniteDiagram (Rep.res H.subtype A) i hi)
      ≅ limit (tateProfiniteDiagram (Rep.res H.subtype A) i hi) :=
  Functor.Initial.limitIso (restrictionIndexFunctorLim H)
    (tateProfiniteDiagram (Rep.res H.subtype A) i hi)

end LimitReindex

end ContinuousCohomology
