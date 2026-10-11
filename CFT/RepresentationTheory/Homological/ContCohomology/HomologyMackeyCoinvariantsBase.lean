/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyMackeySides


/-!
# Base-degree (`n = 0`) value of the coinvariants Mackey side

This module opens the SIDE-B half of the base-degree homology bridge (parent
task `…-1-2-1-2`, child `…-2`).  Fix a finite group `G`, `A : Rep k G`, a normal
subgroup `U ⊴ G` and a subgroup `K ≤ G`, and write `C := Rep.res K.subtype A`,
`U' := U.subgroupOf K`.

The base-degree (`n = 0`) value of the coinvariants Mackey side
`homologyMackeyCoinvariantsSide A U K 0`, after the `groupHomology.H0Iso`
coinvariants↔`H₀` identification, is the coinvariants class of the `U'`-norm side
`restrictNormSumK A K U x` (`HomologyMackeyMatching.lean`).  Because
`restrictNormSumK` is a *sum of `normEndo` outputs*, it lands in the
`(U∩K)`-invariants `A^{U∩K} = (Rep.quotientToInvariants C U').V`; this module first
packages that canonical lift as `invLiftRestrictNormSumK`, then (via the sibling per-factor
base-degree handles / assembly child) records the `H0Iso` characterisation.

## Reuse

`homologyMackeyCoinvariantsSide` / `coinvTransportPrefix`
(`HomologyMackeySides.lean`), `restrictNormSumK` / `coinvMk_eq_iff_mkQ_augIC`
(`HomologyMackeyMatching.lean`), `normEndo` / `normToInvariants` /
`normEndo_mem_invariants` / `coeffNorm` (`Deflation.lean`), `groupHomology.H0Iso`
/ `H0π` / `coinvariantsMk` (Mathlib `GroupHomology.LowDegree` + `Functoriality`).

-- blueprint.tex profinite-cohom:functor-limit (b) (base-degree coinvariants Mackey side)
-/

@[expose] public section

open CategoryTheory Rep Representation

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
  (A : Rep k G) (U : Subgroup G) [U.Normal] [Finite U]
  (K : Subgroup G) [Finite K]

/-- **Canonical `A^{U∩K}`-lift of the `U'`-norm Mackey side** (`U' := U.subgroupOf K`,
`C := Rep.res K.subtype A`).

`restrictNormSumK A K U x = ∑_{q : rightCosets K} normEndo C U' (A.ρ q.out x)` is a
sum of `normEndo`-outputs, hence lands in the `U'`-invariants
`A^{U∩K} = (Rep.quotientToInvariants C U').V` (`normEndo_mem_invariants`).  This is that canonical
lift; its underlying `A.V`-vector is `restrictNormSumK A K U x`
(`invLiftRestrictNormSumK_coe`). -/
-- blueprint.tex profinite-cohom:functor-limit (b) — A^{U∩K}-lift of the U'-norm side
noncomputable def invLiftRestrictNormSumK (x : A.V) :
    (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)).V :=
  ∑ q : rightCosets K,
    normToInvariants (Rep.res K.subtype A) (U.subgroupOf K) (A.ρ (Quotient.out q) x)

omit [Finite ↥U] in
/-- The underlying `A.V`-vector of the canonical lift `invLiftRestrictNormSumK` is
exactly the `U'`-norm Mackey side `restrictNormSumK`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — lift coercion = restrictNormSumK
theorem invLiftRestrictNormSumK_coe (x : A.V) :
    ((invLiftRestrictNormSumK A U K x :
        (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)).V) : A.V)
      = restrictNormSumK A K U x := by
  classical
  rw [invLiftRestrictNormSumK, restrictNormSumK, AddSubmonoid.coe_finsetSum]
  rfl

end ContinuousCohomology
