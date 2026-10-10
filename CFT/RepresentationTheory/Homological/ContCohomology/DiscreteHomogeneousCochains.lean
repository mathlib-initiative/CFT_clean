/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.DiscreteContinuousMap

public import CFT.RepresentationTheory.Homological.ContCohomology.TopologicalModels


/-!
# Degreewise discreteness of the homogeneous-cochain complex over a profinite group

For a profinite group `H` (compact, totally disconnected topological group) and a
representation `B : Rep k H` (with `k` discrete), we prove that the topological
building blocks of continuous cohomology of the *discrete model* of `B` are
degreewise discrete:

* `discreteTopology_functor_obj` — every term `TopRep.resolutionX (discreteModel B) m`
  of Mathlib's coinduction resolution, i.e. `C(H, C(H, …, C(H, B)))` with `m`
  factors, carries the discrete topology.
* `discreteTopology_homogeneousCochains_obj_X` — every term
  `(TopRep.homogeneousCochains (discreteModel B)).X n` of the
  homogeneous-cochain complex carries the discrete topology.

(Reshaped onto Mathlib's `TopRep` API, `tasks/sources/CONTCOHOM_TOPREP.md` §2:
`(MultiInd.functor k H m).obj X` is `TopRep.resolutionX X m`, and
`(homogeneousCochains k H).obj X` is `TopRep.homogeneousCochains X`.)

## Strategy

The first lemma is an induction on `m`. The base case `m = 0` is
`resolutionX X 0 = X`, here `discreteModel B`, discrete by construction. The step
case uses `resolutionX X (m+1) = (resolutionX X m).coind₁`, whose carrier is
`C(H, resolutionX X m)`, discrete by the reusable helper
`ContinuousMap.discreteTopology_continuousMap` (`H` compact, inner space discrete
by the induction hypothesis).

The second lemma: `(homogeneousCochains X).X n` is the `H`-invariants submodule of
`resolutionX X (n+1)`, a subspace of a discrete space, hence discrete.

Cites `blueprint.tex \label{profinite-cohom:colim}`.
-/

@[expose] public section

open CategoryTheory

namespace ContinuousCohomology

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H]

-- blueprint.tex profinite-cohom:colim (Proposition, colimit description) —
-- each iterated continuous-function term of the discrete model is discrete.
/-- Over a compact group `H`, every iterated continuous-function term
`TopRep.resolutionX (discreteModel B) m = C(H, C(H, …, C(H, B)))`
(with `m` factors) carries the discrete topology. -/
theorem discreteTopology_functor_obj (B : Rep k H) (m : ℕ) :
    DiscreteTopology (TopRep.resolutionX (discreteModel B) m : Type u) := by
  induction m with
  | zero => exact discreteModel_discreteTopology B
  | succ m ih =>
    -- `resolutionX X (m+1) = (resolutionX X m).coind₁`, with carrier
    -- `C(H, resolutionX X m)`; the compact/discrete helper applies.
    exact ContinuousMap.discreteTopology_continuousMap

-- blueprint.tex profinite-cohom:colim (Proposition, colimit description) —
-- each homogeneous-cochain term of the discrete model is discrete.
/-- Over a profinite group `H`, every term
`(TopRep.homogeneousCochains (discreteModel B)).X n` of the homogeneous-cochain
complex carries the discrete topology. The term is the `H`-invariants submodule
of `TopRep.resolutionX (discreteModel B) (n+1)`, a subspace of a discrete space. -/
theorem discreteTopology_homogeneousCochains_obj_X (B : Rep k H) (n : ℕ) :
    DiscreteTopology ((TopRep.homogeneousCochains (discreteModel B)).X n : Type u) := by
  have := discreteTopology_functor_obj B (n + 1)
  exact (inferInstance :
    DiscreteTopology (TopRep.resolutionX (discreteModel B) (n + 1)).ρ.invariants)

end ContinuousCohomology
