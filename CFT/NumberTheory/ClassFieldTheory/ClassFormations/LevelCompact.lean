/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Topology.Algebra.OpenSubgroup
public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers


/-!
# Part 9: Level-compact modules

This module introduces the topological vocabulary of Part 9 of the blueprint
(`\label{sec:class-formations}`), needed to control the negative-degree Tate
cohomology of a profinite group and, eventually, the surjectivity of the
reciprocity map.

## Main definitions

* `ClassFieldTheory.invSub A U` — the fixed submodule `C^U ⊆ C` (the invariants
  of the discrete `G`-module `C` under the open subgroup `U`), as an additive
  submodule of the ambient module `C`. This is the same object as
  `Representation.invariants (A.ρ.comp U.subtype)` used throughout Part 7
  (`Rep.quotientToInvariants`); we reuse that Mathlib object rather than
  redefining it.

* `ClassFieldTheory.sigmaMap A σ hσ` — the action map `σ : C^U → C^V`,
  `a ↦ σ·a`, which is well defined whenever `V ⊆ σ U σ⁻¹`.
  -- blueprint.tex cf:level-compact (the maps `σ : C^U → C^V`)

* `ClassFieldTheory.IsLevelCompact A` — the **level-compact** structure on a
  discrete `G`-module `C`: a compact Hausdorff topological (additive) group
  structure on each `C^U` (`U` open), with the action maps `σ : C^U → C^V`
  continuous whenever `V ⊆ σ U σ⁻¹`.
  -- blueprint.tex cf:level-compact (Def., sec:class-formations)

## Reuse

`skeleton.md` tags `cf:level-compact` as `build`: Mathlib has no packaged
"level-compact" notion, so the structure is greenfield. We reuse
`Representation.invariants` for `C^U` and Mathlib's
`TopologicalSpace`/`CompactSpace`/`T2Space`/`IsTopologicalAddGroup` classes for
the per-layer topology, per the Lean-facing note `cf:level-compact-lean`.
-/

@[expose] public section

open Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]

/-- The fixed submodule `C^U ⊆ C` of the discrete `G`-module `C` under the open
subgroup `U`, as an additive submodule of the ambient module. Definitionally
equal to `Representation.invariants (A.ρ.comp U.subtype)` (the object used for the
finite-layer modules `C^U` in Part 7). -/
-- blueprint.tex cf:level-compact (the abelian groups `C^U`)
@[reducible] noncomputable def invSub (A : Rep k G) (U : OpenSubgroup G) : Submodule k A :=
  invariants (A.ρ.comp U.toSubgroup.subtype : Representation k U A)

/-- Membership in `invSub`: `a ∈ C^U` iff `a` is fixed by every element of `U`. -/
theorem mem_invSub {A : Rep k G} {U : OpenSubgroup G} {a : A} :
    a ∈ invSub A U ↔ ∀ u : U, A.ρ u a = a :=
  Iff.rfl

/-- The action map `σ : C^U → C^V`, `a ↦ σ·a`, defined whenever
`V ⊆ σ U σ⁻¹`, i.e. `σ⁻¹ v σ ∈ U` for all `v ∈ V`. It restricts the linear
endomorphism `A.ρ σ` of `C` to a map of fixed submodules. -/
-- blueprint.tex cf:level-compact (the maps `σ : C^U → C^V`, `a ↦ σ a`)
--
-- A transparent wrapper: this is `(A.ρ σ).restrict _` (Mathlib's `LinearMap.restrict`) spelled
-- out as a literal, because the `restrict` spelling makes the definition noncomputable (it
-- depends on `invSub`). Tagged so consumers need no defeq marker to see through it
-- (port standard rule 2).
@[implicit_reducible]
def sigmaMap (A : Rep k G) {U V : OpenSubgroup G} (σ : G)
    (hσ : ∀ v : G, v ∈ V → σ⁻¹ * v * σ ∈ U) :
    invSub A U →ₗ[k] invSub A V where
  toFun a := ⟨A.ρ σ (a : A), by
    intro v
    change A.ρ (v : G) (A.ρ σ (a : A)) = A.ρ σ (a : A)
    have hu : σ⁻¹ * (v : G) * σ ∈ U := hσ v v.property
    have hfix : A.ρ (σ⁻¹ * (v : G) * σ) (a : A) = (a : A) :=
      a.property (⟨σ⁻¹ * (v : G) * σ, hu⟩ : U)
    have e : (v : G) * σ = σ * (σ⁻¹ * (v : G) * σ) := by group
    calc A.ρ (v : G) (A.ρ σ (a : A))
        = A.ρ ((v : G) * σ) (a : A) := by rw [map_mul, mul_apply_eq_comp]
      _ = A.ρ (σ * (σ⁻¹ * (v : G) * σ)) (a : A) := by rw [e]
      _ = A.ρ σ (a : A) := by rw [map_mul, mul_apply_eq_comp, hfix]⟩
  map_add' a b := Subtype.ext (by
    change A.ρ σ ((a : A) + (b : A)) = A.ρ σ (a : A) + A.ρ σ (b : A)
    rw [map_add])
  map_smul' m a := Subtype.ext (by
    change A.ρ σ (m • (a : A)) = m • A.ρ σ (a : A)
    exact map_smul (A.ρ σ) m (a : A))

@[simp]
theorem sigmaMap_apply {A : Rep k G} {U V : OpenSubgroup G} (σ : G)
    (hσ : ∀ v : G, v ∈ V → σ⁻¹ * v * σ ∈ U) (a : invSub A U) :
    (sigmaMap A σ hσ a : A) = A.ρ σ a := rfl

/-- A **level-compact** discrete `G`-module `C` (blueprint `cf:level-compact`):
for every open subgroup `U ⊆ G`, a compact Hausdorff topological additive-group
structure on the abelian group `C^U`, such that for all open `U, V` and every
`σ ∈ G` with `V ⊆ σ U σ⁻¹` the action map `σ : C^U → C^V`, `a ↦ σ·a`, is
continuous.

The topology is carried as a per-layer `TopologicalSpace` field, with the
`CompactSpace` / `T2Space` / `IsTopologicalAddGroup` requirements and the
continuity of the action maps as further fields, matching the Lean-facing note
`cf:level-compact-lean`. -/
-- blueprint.tex cf:level-compact (Def., sec:class-formations)
structure IsLevelCompact (A : Rep k G) where
  /-- A level-compact module is, by the blueprint definition, a **discrete**
  `G`-module. -/
  -- blueprint.tex cf:level-compact (level-compact modules are discrete)
  discrete : ContinuousCohomology.IsDiscrete A
  /-- The compact Hausdorff topology on each fixed layer `C^U`. -/
  topology : ∀ U : OpenSubgroup G, TopologicalSpace (invSub A U)
  /-- Each layer `C^U` is compact. -/
  compactSpace : ∀ U : OpenSubgroup G, @CompactSpace _ (topology U)
  /-- Each layer `C^U` is Hausdorff. -/
  t2Space : ∀ U : OpenSubgroup G, @T2Space _ (topology U)
  /-- Each layer `C^U` is a topological additive group. -/
  topologicalAddGroup : ∀ U : OpenSubgroup G,
    @IsTopologicalAddGroup _ (topology U) _
  /-- For `V ⊆ σ U σ⁻¹`, the action map `σ : C^U → C^V` is continuous. -/
  continuous_sigmaMap : ∀ (U V : OpenSubgroup G) (σ : G)
      (hσ : ∀ v : G, v ∈ V → σ⁻¹ * v * σ ∈ U),
      @Continuous _ _ (topology U) (topology V) (sigmaMap A σ hσ)

/-- A level-compact `G`-module is discrete (blueprint definition wording:
"A *discrete* `G`-module `C` is level-compact if …"). -/
-- blueprint.tex cf:level-compact (level-compact modules are discrete)
theorem IsLevelCompact.isDiscrete {A : Rep k G} (h : IsLevelCompact A) :
    ContinuousCohomology.IsDiscrete A := h.discrete

end ClassFieldTheory
