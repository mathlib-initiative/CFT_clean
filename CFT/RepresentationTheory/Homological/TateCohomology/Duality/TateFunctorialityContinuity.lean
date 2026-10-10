/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateProfiniteTarget

public import CFT.RepresentationTheory.Homological.ContCohomology.TateFunctor


/-!
# Continuity of the direct-model Tate functoriality map (`j ≤ 0`)

For finitely generated discrete `G`-modules `A B : Rep ℤ G` (`Module.Finite ℤ`)
and a degree `j ≤ 0`, the underlying additive map of the profinite Tate
functoriality morphism `(tateProfiniteMap A B f j).hom` is **continuous** when
both `Ĥʲ(G, A)` and `Ĥʲ(G, B)` carry the projection-compatible profinite topology
`aSideTopologyNonpos` (`CFT/ClassFormations/NakayamaTateProfiniteTarget.lean`).

This is the shared continuity infrastructure consumed by the A-side `p`-Sylow
retraction-correction arguments (the `pSylowRetraction` naturality on the
profinite `j ≤ 0` Tate groups requires a *continuous* additive homomorphism).

## Proof route

Rather than transporting a `ProfiniteGrp` morphism by hand, we use the
cofiltered-limit **universal property** already packaged for `aSideTopologyNonpos`:
`continuous_into_aSide` reduces continuity of a map *into* `Ĥʲ(G, B)` to
layerwise continuity of each layer projection `tateProfiniteπ B j hj U ∘ (·)`.
For the functoriality map that composite is, by `tateProfiniteMap_comp_π`, the
finite-layer coefficient map post-composed with the source projection
`tateProfiniteπ A j hj U`, which is continuous into the discrete layer
(`tateProfiniteπ_continuous_aSide`); the finite-layer map is automatically
continuous out of the discrete source layer.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep ContinuousCohomology

namespace ClassFieldTheory

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Continuity of the direct-model Tate functoriality map** (`j ≤ 0`,
`cf:nakayama-tate-profinite` topology clause / `profinite-cohom:tate-les`).

For finitely generated `A B : Rep ℤ G` and `j ≤ 0`, the underlying additive map
of `tateProfiniteMap A B f j` is continuous when `Ĥʲ(G, A)` / `Ĥʲ(G, B)` carry the
profinite topology `aSideTopologyNonpos`.  Consumable by the `pSylowRetraction`
naturality arguments in the A-side `p`-primary iso proofs. -/
-- blueprint.tex profinite-cohom:tate-les (continuity of the induced maps, j ≤ 0)
theorem continuous_tateProfiniteMap_aSide (A B : Rep ℤ G)
    [Module.Finite ℤ A] [Module.Finite ℤ B] (f : A ⟶ B) (j : ℤ) (hj : j ≤ 0) :
    @Continuous _ _ (aSideTopologyNonpos A j hj) (aSideTopologyNonpos B j hj)
      ⇑(tateProfiniteMap A B f j).hom.toAddMonoidHom := by
  let := aSideTopologyNonpos A j hj
  -- Reduce continuity into `Ĥʲ(G, B)` to layerwise continuity.
  refine continuous_into_aSide B j hj
    (fun x => (tateProfiniteMap A B f j).hom.toAddMonoidHom x) ?_
  intro U
  let : TopologicalSpace ↥((tateProfiniteDiagram A j hj).obj U) := ⊥
  let : TopologicalSpace ↥((tateProfiniteDiagram B j hj).obj U) := ⊥
  -- The source projection is continuous into the discrete layer.
  have hπ : @Continuous _ _ (aSideTopologyNonpos A j hj)
      (⊥ : TopologicalSpace ↥((tateProfiniteDiagram A j hj).obj U))
      (tateProfiniteπ A j hj U) :=
    tateProfiniteπ_continuous_aSide A j hj U
  -- The finite-layer coefficient map (`= (tateProfiniteDiagramNatTrans …).app U`, in
  -- diagram-form types matching the projections) is continuous out of the discrete
  -- source layer.
  have hlayer : @Continuous ↥((tateProfiniteDiagram A j hj).obj U)
      ↥((tateProfiniteDiagram B j hj).obj U) ⊥ ⊥
      ⇑((tateProfiniteDiagramNatTrans A B f j hj).app U).hom := by
    have : DiscreteTopology ↥((tateProfiniteDiagram A j hj).obj U) := ⟨rfl⟩
    exact continuous_of_discreteTopology
  -- Each layer projection of the functoriality map is that finite-layer coefficient
  -- map post-composed with the source layer projection (`tateProfiniteMap_comp_π`).
  refine (hlayer.comp hπ).congr (fun x => ?_)
  have h := congrArg (fun m => m x) (tateProfiniteMap_comp_π A B f j hj U)
  simp only [ModuleCat.comp_apply] at h
  rw [← tateProfiniteDiagramNatTrans_app A B f j hj U] at h
  exact h.symm

end ClassFieldTheory
