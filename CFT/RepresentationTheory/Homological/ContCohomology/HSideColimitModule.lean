/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HSideColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportSystems


/-!
# Part 7: the `H`-side finite-layer colimit in `ModuleCat` (`profinite-cohom:functor-limit` (b))

For a **closed** subgroup `H ⊆ G` of a profinite group and a discrete `G`-module
`A`, `HSideColimit.lean` provides `isColimit_whisker_finiteLayerCocone`: the
reindexed cocone
`(finiteLayerCocone (Rep.res H.subtype A) n).whisker (restrictionIndexFunctor H)`
is a colimit cocone **in `TopModuleCat k`** over
`restrictionIndexFunctor H ⋙ finiteLayerSystemCont (Rep.res H.subtype A) n`, with
apex `Hⁿ_cont(H, res A)`.

This module pushes that identification through the forgetful functor
`forgetTopModuleCat k` to obtain the corresponding colimit **in `ModuleCat k`**,
over the codomain-side system
`hSideLayerSystem A H hHc n = restrictionIndexFunctor H ⋙
 finiteLayerSystemCont (Rep.res H.subtype A) n ⋙ forgetTopModuleCat k`
(`LayerTransportSystems.lean`).

## Main result

* `ContinuousCohomology.isColimit_forget_whisker_hSideLayerSystem` — a colimit
  cocone in `ModuleCat k` for the codomain-side system `hSideLayerSystem`, with
  apex `(forgetTopModuleCat k).obj (Hⁿ_cont(H, res A))`.

## Reuse

The `ModuleCat`-level forgotten colimit at the closed subgroup `H` is
`isColimit_forget_finiteLayerCocone` (`Colimit.lean`, exported for exactly this
purpose). Finality of the reindexing functor (`restrictionIndexFunctor_final`,
`HSideColimit.lean`) transports it along `restrictionIndexFunctor H` via
`CategoryTheory.Functor.Final.isColimitWhiskerEquiv`, and
`CategoryTheory.Functor.mapCoconeWhisker` commutes the `mapCocone`/`whisker`
order so the resulting apex is `(forgetTopModuleCat k).obj (Hⁿ_cont(H, res A))`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] (A : Rep.{u, u, u} k G) (H : Subgroup G)

/-- **H-side colimit in `ModuleCat`** (`profinite-cohom:functor-limit` clause (b),
`ModuleCat` half; prerequisite for the final assembly `triviality-2-3-2-2-4`).

For a **closed** subgroup `H ⊆ G` of a profinite group and a discrete `G`-module
`A`, applying the forgetful functor `forgetTopModuleCat k` to the reindexed
H-side finite-layer cocone yields a colimit cocone **in `ModuleCat k`** over the
codomain-side system
`hSideLayerSystem A H hHc n = restrictionIndexFunctor H ⋙
 finiteLayerSystemCont (Rep.res H.subtype A) n ⋙ forgetTopModuleCat k`
(the diagram of the returned cocone is definitionally `hSideLayerSystem A H hHc n`).
Its apex is `(forgetTopModuleCat k).obj (Hⁿ_cont(H, res A))`, i.e.

  `Hⁿ_cont(H, res A) = varinjlim_U Hⁿ_cont(H/(H∩U), (res A)^{H∩U})` in `ModuleCat k`.

Proof: whisker the `ModuleCat`-level forgotten colimit
`isColimit_forget_finiteLayerCocone (Rep.res H.subtype A)` along the final functor
`restrictionIndexFunctor H`, then commute the `mapCocone`/`whisker` order with
`Functor.mapCoconeWhisker`. -/
-- blueprint.tex profinite-cohom:functor-limit (b)
theorem isColimit_forget_whisker_hSideLayerSystem (hHc : IsClosed (H : Set G))
    (hA : IsDiscrete A) (n : ℕ) :
    Nonempty (IsColimit ((forgetTopModuleCat k).mapCocone
      ((finiteLayerCocone (Rep.res H.subtype A) n).whisker (restrictionIndexFunctor H)))) := by
  have : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
  -- The `ModuleCat`-level forgotten colimit at the profinite group `↥H`.
  obtain ⟨hforget⟩ :=
    isColimit_forget_finiteLayerCocone (Rep.res H.subtype A) (isDiscrete_res A H hA) n
  -- Transport it along the cofinal reindexing functor `U ↦ H ∩ U`.
  have hwhisk : IsColimit
      (((forgetTopModuleCat k).mapCocone (finiteLayerCocone (Rep.res H.subtype A) n)).whisker
        (restrictionIndexFunctor H)) :=
    (Functor.Final.isColimitWhiskerEquiv (restrictionIndexFunctor H) _).symm hforget
  -- Commute `mapCocone` with `whisker` to land on the codomain-side cocone.
  exact ⟨hwhisk.ofIsoColimit (Functor.mapCoconeWhisker
    (H := forgetTopModuleCat k) (E := restrictionIndexFunctor H)
    (c := finiteLayerCocone (Rep.res H.subtype A) n)).symm⟩

end ContinuousCohomology
