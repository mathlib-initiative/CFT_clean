/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Colimit

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousCochain

public import Mathlib.Algebra.Category.ModuleCat.Topology.Basic
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Part 7 infra: joint surjectivity of the continuous inflation colimit legs

This module extracts, from the colimit description of profinite cohomology
`isColimit_finiteLayerCocone` (`profinite-cohom:colim`, deferred to
`profinite-cohom-1-2-1`), the *joint surjectivity* of the continuous inflation
cocone legs `continuousInf (discreteModel A) n U`:

> every class `ξ ∈ Hⁿ_cont(G, A)` is the inflation of some class living on a
> single finite layer `G ⧸ U` — there exist an open normal subgroup `U ⊴ G` and
> a class `ξU ∈ Hⁿ_cont(G ⧸ U, A^U)` with `continuousInf A n U (ξU) = ξ`.

This is exactly the elementwise content behind
`\label{profinite-cohom:colim}` / `\label{profinite-cohom:torsion}`: a continuous
cochain on the compact group `G` is locally constant, hence factors through a
finite quotient, so its cohomology class is inflated from that layer.

## Proof route

`TopModuleCat k`'s forgetful functor to `Type` is *not yet* known (in Mathlib) to
preserve filtered colimits, so `Concrete.isColimit_exists_rep` does not apply
directly to the `TopModuleCat`-valued cocone. Instead we use the `ModuleCat k`
colimit `isColimit_forget_finiteLayerCocone` (`Colimit.lean`): the forgetful image
`(forgetTopModuleCat k).mapCocone (finiteLayerCocone A n)` is a colimit cocone in
`ModuleCat k`, whose forgetful functor *does* preserve filtered colimits, and whose legs
are `continuousInf` on underlying modules. `Concrete.isColimit_exists_rep` (resp.
`Concrete.isColimit_exists_of_rep_eq`) on that colimit is then directly the joint
surjectivity (resp. the leg equalisation) of the continuous inflation legs. (An earlier
route through `TopModuleCat.ofCocone` and an apex isomorphism forced the proofs to
unfold `TopModuleCat.ofCocone`/`toCoinduced`, which have no API lemmas.)

The index category `(OpenNormalSubgroup G)ᵒᵖ` is filtered (instance from
`ContinuousCochain.lean`), so the `ModuleCat` forgetful functor preserves the
relevant colimit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep TopRep

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G)

/-- **Joint surjectivity of the continuous inflation colimit legs**
(`profinite-cohom:colim` / `profinite-cohom:torsion`, elementwise form).

For a profinite group `G` and a discrete `G`-module `A`, every continuous
cohomology class `ξ ∈ Hⁿ_cont(G, A)` is inflated from a single finite layer:
there is an open normal subgroup `U ⊴ G` and a class
`ξU ∈ Hⁿ_cont(G ⧸ U, A^U)` with `continuousInf A n U (ξU) = ξ`. This is the joint
surjectivity of the filtered colimit cocone `finiteLayerCocone A n`. -/
-- blueprint.tex profinite-cohom:colim (Prop; colimit description — joint surjectivity)
theorem exists_layer_continuousInf_eq (hA : IsDiscrete A) (n : ℕ)
    (ξ : continuousCohomology n (discreteModel A)) :
    ∃ (U : OpenNormalSubgroup G)
      (ξU : continuousCohomology n
        ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A))),
      (continuousInf (discreteModel A) n (U : Subgroup G)).hom ξU = ξ := by
  obtain ⟨hc⟩ := isColimit_forget_finiteLayerCocone.{u} A hA n
  have : PreservesColimitsOfShape (OpenNormalSubgroup G)ᵒᵖ (forget (ModuleCat.{u} k)) :=
    inferInstance
  -- The forgotten legs are `continuousInf` on underlying modules, so a representative of
  -- `ξ` in the `ModuleCat` colimit is a layer preimage of `ξ` under `continuousInf`.
  obtain ⟨U, y, hy⟩ := Concrete.isColimit_exists_rep _ hc ξ
  exact ⟨U.unop, y, hy⟩

/-- **Filtered-colimit equalisation of the inflation legs**
(`profinite-cohom:colim`, elementwise form). If two classes `z, w` on a common
finite layer `Hⁿ_cont(G ⧸ U, A^U)` inflate to the *same* class in
`Hⁿ_cont(G, A)` (`continuousInf A n U z = continuousInf A n U w`), then they are
already equalised at some deeper finite layer `V ≤ U`:
`continuousInflationMap A n hVU z = continuousInflationMap A n hVU w`.

This is the standard filtered-colimit fact that the kernel of a colimit leg is
the union of the kernels of the transition maps. Its proof mirrors
`exists_layer_continuousInf_eq`: use the forgotten `ModuleCat k` colimit (where
the forgetful functor preserves filtered colimits) and apply
`Concrete.isColimit_exists_of_rep_eq`; the two witnessing morphisms coincide because
the index poset `(OpenNormalSubgroup G)ᵒᵖ` is thin. -/
-- blueprint.tex profinite-cohom:colim (Prop; colimit description — leg equalisation)
theorem exists_le_continuousInflationMap_eq (hA : IsDiscrete A) (n : ℕ)
    (U : OpenNormalSubgroup G)
    (z w : continuousCohomology n
      ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A)))
    (h : (continuousInf (discreteModel A) n (U : Subgroup G)).hom z =
      (continuousInf (discreteModel A) n (U : Subgroup G)).hom w) :
    ∃ (V : OpenNormalSubgroup G) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)),
      (continuousInflationMap (discreteModel A) n hVU).hom z =
        (continuousInflationMap (discreteModel A) n hVU).hom w := by
  obtain ⟨hc⟩ := isColimit_forget_finiteLayerCocone.{u} A hA n
  have : PreservesColimitsOfShape (OpenNormalSubgroup G)ᵒᵖ (forget (ModuleCat.{u} k)) :=
    inferInstance
  -- Filtered-colimit equalisation in `ModuleCat k` supplies a common deeper layer.
  obtain ⟨W, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq.{u} _ hc z w h
  -- The index category is a thin poset, so the two morphisms coincide.
  obtain rfl : f = g := Subsingleton.elim f g
  exact ⟨W.unop, fun x hx => (leOfHom f.unop) hx, hfg⟩

end ContinuousCohomology
