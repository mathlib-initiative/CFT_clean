/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.FiniteLayers
import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Part 7: topological coefficient models for continuous cohomology

Mathlib's continuous cohomology
(`Mathlib/RepresentationTheory/Homological/ContCohomology/Basic.lean`) is a functor
`continuousCohomology R G n : Action (TopModuleCat R) G ⥤ TopModuleCat R`. To
re-base Part 7's profinite-cohomology colimit (`profinite-cohom:colim`) onto it,
we first need the *coefficient objects* in the topological world: a discrete
`G`-module and each finite layer `A^U`, both viewed as objects of
`Action (TopModuleCat k) _`.

This module supplies exactly those objects (no cohomology map, no inflation legs,
no cocone — those are `profinite-cohom-1-2-2-2` / `profinite-cohom-1-2-2`).

## Main definitions

* `CFT.ProfiniteCohomology.discreteModel A` — a `Rep k G` `A` viewed as an object
  of `Action (TopModuleCat k) G` by equipping its underlying module with the
  **discrete** topology (`⊥`). Every `G`-action map is then automatically
  continuous (a map out of a discrete space is continuous), so the
  `Action (TopModuleCat k) G` data typechecks. This is the topological model of a
  discrete `G`-module (`IsDiscrete A` from `FiniteLayers.lean`).
  -- blueprint.tex sec:profinite-cohom (discrete `G`-modules) / profinite-cohom:colim

* `CFT.ProfiniteCohomology.fixedRepTop A U` — the fixed submodule `A^U`
  (`Rep.quotientToInvariants A U`) equipped with the discrete topology, as an object of
  `Action (TopModuleCat k) (G ⧸ U)`, where `U` is open normal so `G ⧸ U` is finite
  and discrete.
  -- blueprint.tex profinite-cohom:colim (the modules `A^U` over `G/U`)

## Conventions

`k` carries a `TopologicalSpace` together with `DiscreteTopology` (discrete `k`
is fine for the coefficient rings appearing here). With both `k` and the module
discrete, the product `k × M` is discrete, so scalar multiplication and addition
are continuous for free, which is what makes `TopModuleCat.of k M` typecheck on a
discretely-topologised module.
-/

open CategoryTheory Rep Representation ContinuousLinearMap TopRep

namespace CFT.ProfiniteCohomology

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]

section DiscreteModel

variable {G : Type u} [Monoid G]

/-- A `k`-linear representation `A` of a monoid `G`, viewed as an object of
`Action (TopModuleCat k) G` by giving its underlying `k`-module the **discrete**
topology.

With the discrete topology every linear self-map of the module — in particular
every `A.ρ g` — is continuous (a map out of a discrete space is continuous), so
the `G`-action lands in the endomorphisms of the topological module and the
`Action (TopModuleCat k) G` data typechecks. This is the topological model of a
discrete `G`-module. -/
-- blueprint.tex sec:profinite-cohom (discrete `G`-modules) / profinite-cohom:colim
noncomputable def discreteModel (A : Rep k G) : TopRep k G :=
  letI : TopologicalSpace A := ⊥
  haveI : DiscreteTopology A := ⟨rfl⟩
  haveI : ContinuousAdd A := ⟨continuous_of_discreteTopology⟩
  haveI : ContinuousNeg A := ⟨continuous_of_discreteTopology⟩
  haveI : IsTopologicalAddGroup A := ⟨⟩
  haveI : ContinuousSMul k A := ⟨continuous_of_discreteTopology⟩
  TopRep.of (ContRepresentation.ofMonoidHom
    { toFun := fun g => ⟨A.ρ g, continuous_of_discreteTopology⟩
      map_one' := by
        refine ContinuousLinearMap.ext fun a => ?_
        change A.ρ 1 a = a
        rw [map_one]; rfl
      map_mul' := fun g h => by
        refine ContinuousLinearMap.ext fun a => ?_
        change A.ρ (g * h) a = A.ρ g (A.ρ h a)
        rw [map_mul]; rfl })

/-- The carrier of `discreteModel A` is discrete by construction. -/
instance discreteModel_discreteTopology (A : Rep k G) :
    DiscreteTopology ↑(discreteModel A) := ⟨rfl⟩

end DiscreteModel

section FixedLayers

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The fixed submodule `A^U` (for `U` open normal, so `G ⧸ U` is finite and
discrete) equipped with the discrete topology, as an object of
`Action (TopModuleCat k) (G ⧸ U)`. This is the topological model of the finite
layer `A^U` used by continuous cohomology; the discrete `Rep k (G ⧸ U)`
`Rep.quotientToInvariants A (U : Subgroup G)` is fed through `discreteModel`. -/
-- blueprint.tex profinite-cohom:colim (the modules `A^U` over `G/U`)
noncomputable def fixedRepTop (A : Rep k G) (U : OpenNormalSubgroup G) :
    TopRep k (G ⧸ (U : Subgroup G)) :=
  discreteModel (Rep.quotientToInvariants A (U : Subgroup G))

/-- The carrier of `fixedRepTop A U` is discrete by construction. -/
instance fixedRepTop_discreteTopology (A : Rep k G) (U : OpenNormalSubgroup G) :
    DiscreteTopology ↑(fixedRepTop A U) := ⟨rfl⟩

end FixedLayers

end CFT.ProfiniteCohomology
