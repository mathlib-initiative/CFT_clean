/-
Copyright (c) 2026 CFT project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.FunctorLimit


/-!
# Homology of the finite-layer cochain colimit (`profinite-cohom:colim`)

`ContinuousCochain.lean` provides `isColimit_finiteLayerCochainCocone`: the
pullback cocone `finiteLayerCochainCocone M` over the finite-layer inhomogeneous
continuous cochain complexes is a colimit cocone (`blueprint.tex
\label{profinite-cohom:colim}`, chain level; `Θ` is an iso of complexes).

`FunctorLimit.lean` provides `preservesColimitsOfShape_homologyFunctor`: the
degree-`n` homology functor on `CochainComplex (ModuleCat k) ℕ` preserves filtered
colimits, since `ModuleCat k` satisfies `AB5` (filtered colimits are exact and
commute with homology).

Combining the two, this file passes the chain-level colimit through homology: the
image of `finiteLayerCochainCocone M` under the degree-`n` homology functor is
again a colimit cocone, i.e. `varinjlim_U Hⁿ(C^•(G ⧸ U, M^U)) ≅ Hⁿ(C^•(G, M))`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ContinuousCohomology

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
variable (M : Rep.{u} k G)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **The homology functor sends the finite-layer cochain colimit cocone to a
colimit cocone** (`profinite-cohom:colim`, homology level). Applying the degree-`n`
homology functor to the chain-level colimit cocone `finiteLayerCochainCocone M`
(a colimit by `isColimit_finiteLayerCochainCocone`) again yields a colimit cocone,
because the homology functor preserves the filtered colimit over
`(OpenNormalSubgroup G)ᵒᵖ` (`preservesColimitsOfShape_homologyFunctor`, i.e.
filtered colimits are exact and commute with cohomology in `ModuleCat k`). This is
the blueprint's "filtered colimits commute with cohomology" step:
`varinjlim_U Hⁿ(G ⧸ U, M^U) ≅ Hⁿ(G, M)`. -/
-- blueprint.tex profinite-cohom:colim (homology of the finite-layer cochain colimit)
theorem isColimit_homology_finiteLayerCochainCocone (hM : IsDiscrete M) (n : ℕ) :
    Nonempty (IsColimit
      ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapCocone
        (finiteLayerCochainCocone M))) := by
  obtain ⟨hc⟩ := isColimit_finiteLayerCochainCocone M hM
  have := CofilteredSystem.preservesColimitsOfShape_homologyFunctor
    (k := k) (J := (OpenNormalSubgroup G)ᵒᵖ) (ComplexShape.up ℕ) n
  exact ⟨isColimitOfPreserves _ hc⟩

end ContinuousCohomology
