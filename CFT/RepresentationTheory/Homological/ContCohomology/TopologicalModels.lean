/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic

/-!
# Part 7: topological coefficient models for continuous cohomology

Mathlib's continuous cohomology `continuousCohomology n X`
(`Mathlib/RepresentationTheory/Homological/ContCohomology/Basic.lean`) takes a
topological representation `X : TopRep k G`. To re-base Part 7's
profinite-cohomology colimit (`profinite-cohom:colim`) onto it, a discrete
`G`-module has to become such an object.

This module supplies exactly that object. The finite layers `A^U` are then
`(relInvariantsFunctor k U).obj (discreteModel A)` (Mathlib #41545, staged in
upstream), the invariants with the subspace topology, which is again
discrete; the inflation maps between them are in `Inflation.lean`.

## Main definitions

* `ContinuousCohomology.discreteModel A` — a `Rep k G` `A` viewed as an object
  of `TopRep k G` by equipping its underlying module with the **discrete**
  topology (`⊥`). Every `G`-action map is then automatically continuous (a map
  out of a discrete space is continuous), so the `TopRep k G` data typechecks. This is the
  topological model of a
  discrete `G`-module (`IsDiscrete A` from `FiniteLayers.lean`).
  -- blueprint.tex sec:profinite-cohom (discrete `G`-modules) / profinite-cohom:colim

## Conventions

`k` carries a `TopologicalSpace` together with `DiscreteTopology` (discrete `k`
is fine for the coefficient rings appearing here). With both `k` and the module
discrete, the product `k × M` is discrete, so scalar multiplication and addition
are continuous for free, which is what makes `TopModuleCat.of k M` typecheck on a
discretely-topologised module.
-/

@[expose] public section

open CategoryTheory

namespace ContinuousCohomology

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]

section DiscreteModel

variable {G : Type u} [Monoid G]

/-- A `k`-linear representation `A` of a monoid `G`, viewed as an object of
`TopRep k G` by giving its underlying `k`-module the **discrete** topology.

With the discrete topology every linear self-map of the module — in particular
every `A.ρ g` — is continuous (a map out of a discrete space is continuous), so
the `G`-action lands in the endomorphisms of the topological module and the
`TopRep k G` data typechecks. This is the topological model of a discrete
`G`-module.

`@[implicit_reducible]`: a transparent wrapper — `TopRep.of` (an `abbrev`) of the representation
`g ↦ A.ρ g` on the carrier of `A` itself, with the discrete topology installed by `letI`; so
consumers see `(discreteModel A).V = A` and `(discreteModel A).ρ g x = A.ρ g x` without a
transparency seam. -/
-- blueprint.tex sec:profinite-cohom (discrete `G`-modules) / profinite-cohom:colim
@[implicit_reducible]
def discreteModel (A : Rep k G) : TopRep k G :=
  letI : TopologicalSpace A := ⊥
  haveI : DiscreteTopology A := ⟨rfl⟩
  haveI : ContinuousSMul k A := ⟨continuous_of_discreteTopology⟩
  TopRep.of (ContRepresentation.ofMonoidHom
    { toFun := fun g => ⟨A.ρ g, continuous_of_discreteTopology⟩
      map_one' := by ext; simp
      map_mul' := fun _ _ => by ext; simp })

/-- The action of `discreteModel A` is the action of `A` (API lemma: consumers rewrite with it
instead of unfolding `discreteModel`). -/
-- blueprint.tex sec:profinite-cohom (discrete `G`-modules)
lemma discreteModel_ρ_apply (A : Rep k G) (g : G) (x : A) :
    (discreteModel A).ρ g x = A.ρ g x := rfl

/-- The carrier of `discreteModel A` is discrete by construction. -/
instance discreteModel_discreteTopology (A : Rep k G) :
    DiscreteTopology ↑(discreteModel A) := ⟨rfl⟩

end DiscreteModel

end ContinuousCohomology
