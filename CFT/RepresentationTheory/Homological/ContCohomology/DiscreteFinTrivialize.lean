/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerShortExact


/-!
# A discrete finitely-generated `G`-module trivialises on an open normal subgroup

For a profinite group `G` and a representation `F : Rep ℤ G` that is **discrete**
(`ContinuousCohomology.IsDiscrete`, i.e. every element has open stabiliser)
and finitely generated over `ℤ` (`Module.Finite ℤ F.V`), there is an open normal
subgroup `N ◁ G` acting trivially on all of `F`
(`ContinuousCohomology.IsFixedBy F N`).

Faithful to `blueprint.tex sec:profinite-cohom` (discrete = smooth `G`-modules):
a smooth finitely-generated module is fixed by an open subgroup.

## Main results

* `exists_openNormal_isFixedBy_forall_le` — existence of an open normal `N`
  fixing `F`, together with the monotone consequence that every open normal
  `W ≤ N` also fixes `F`.
* `isTrivial_res_of_isFixedBy` — if `U` fixes `A`, then the restriction
  `Rep.res U.subtype A` is the trivial `Rep ℤ ↥U` (its representation morphism is
  `Representation.IsTrivial`).

## Reuse

The core existence lemma is `exists_openNormal_isFixedBy`
(`CFT/ProfiniteCohomology/LayerShortExact.lean`); we do **not** re-prove it. The
monotone step is `IsFixedBy.mono` from the same file. `IsFixedBy` is the
trivial-action predicate defined there, mirroring
`isDiscrete_of_isFixedBy_openNormal`
(`CFT/ProfiniteCohomology/SeamPSylowForward.lean`) as the reverse direction.

These packaged results are the first of three prerequisites for the free-summand
`H¹`-vanishing lemma `dual-5-3-1-1-6-1-1-2-3-2-3`; the biproduct-iso consumer
`dual-5-3-1-1-6-1-1-2-3-2-3-2` takes `IsFixedBy F W` as a hypothesis, supplied
here for `W = W₀ ⊓ N`.
-/

@[expose] public section

open CategoryTheory Rep Representation

namespace ContinuousCohomology

universe u

section Trivial

variable {k : Type u} {G : Type u} [CommRing k] [Group G]

/-- If the subgroup `U` acts trivially on `A` (`IsFixedBy A U`), then the
restriction `Rep.res U.subtype A` is a trivial representation of `↥U`: its
representation morphism sends every element to the identity.

Concretely `(Rep.res U.subtype A).ρ g = A.ρ (g : G)`, and `IsFixedBy` forces
this to be the identity linear map. -/
-- blueprint.tex sec:profinite-cohom (trivial action on the invariants layer)
theorem isTrivial_res_of_isFixedBy {A : Rep k G} {U : Subgroup G}
    (h : IsFixedBy A U) : Representation.IsTrivial ((Rep.res U.subtype A).ρ) where
  out g := by
    ext a
    exact h a (g : G) g.property

end Trivial

section Profinite

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **A discrete finitely-generated `G`-module trivialises on an open normal
subgroup.** For `F : Rep ℤ G` discrete (`IsDiscrete F`) and finitely generated
over `ℤ`, there is an open normal `N ◁ G` acting trivially on all of `F`
(`IsFixedBy F N`); moreover every open normal `W ≤ N` also fixes `F`.

The existence part is `exists_openNormal_isFixedBy` (intersect the finitely many
open stabilisers of a generating set and pass to the open normal core); the
monotone part is `IsFixedBy.mono`. -/
-- blueprint.tex sec:profinite-cohom (discrete + f.g. ⇒ fixed by an open normal)
theorem exists_openNormal_isFixedBy_forall_le (F : Rep ℤ G) (hF : IsDiscrete F)
    (hfg : Module.Finite ℤ F.V) :
    ∃ N : OpenNormalSubgroup G, IsFixedBy F (N : Subgroup G) ∧
      ∀ W : OpenNormalSubgroup G, (W : Subgroup G) ≤ (N : Subgroup G) →
        IsFixedBy F (W : Subgroup G) := by
  -- `exists_openNormal_isFixedBy` is stated for `Rep k G`, so its `Module.Finite ℤ` hypothesis is
  -- over `AddCommGroup.toIntModule`; ours is over `F.hV2` (the default since Mathlib #44219).
  obtain ⟨N, hN⟩ := exists_openNormal_isFixedBy F hF
    (by convert hfg using 2; exact Subsingleton.elim _ _)
  exact ⟨N, hN, fun _ hW => hN.mono hW⟩

end Profinite

end ContinuousCohomology
