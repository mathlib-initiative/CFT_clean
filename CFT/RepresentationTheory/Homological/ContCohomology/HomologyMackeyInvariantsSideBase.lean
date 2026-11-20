/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyMackeySides


/-!
# Base-degree (`n = 0`) value of the INVARIANTS homology Mackey side

This module carries SIDE-A of the base-degree homology bridge (task
`profinite-cohom-…-1-2-1-2-1`, a child of the base-degree equality parent
`…-1-2-1-2`).  It provides the canonical `A^{U∩K}`-lift of the `G⧸U`-norm
double-coset sum `normSumCorLayer` (`HomologyMackeyMatching.lean`), which is the
coinvariants target of

```
(groupHomology.H0Iso (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).hom.hom
    ((homologyMackeyInvariantsSide A U K 0).hom
      ((groupHomology.H0Iso A).inv.hom (Representation.Coinvariants.mk A.ρ x)))
```

* `invLiftNormSumCorLayer A K U x` — the lift of `normSumCorLayer A K U x` into
  the `(U∩K)`-invariants `(Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)).V`.
  Every double-coset summand `A.ρ (gcLift K U c) (normEndo A U x)` is a
  `normEndo` output (via `rho_comp_normEndo`), hence `U`-invariant and in
  particular `(U∩K)`-invariant; the sum inherits the membership.

The base-degree characterization lemma that transports `homologyMackeyInvariantsSide`
through `groupHomology.H0Iso` onto `Representation.Coinvariants.mk _
(invLiftNormSumCorLayer A K U x)` is the deferred obligation of the assembly child
(see the task notes): it is assembled from per-factor base-degree characterizations
of the four transport factors of `homologyMackeyInvariantsSide` (deflation, homology
restriction / Shapiro, group-relabel iso, coefficient inclusion) each pushed through
`H0Iso` at `n = 0`.

## Reuse

`normSumCorLayer` (`HomologyMackeyMatching.lean`), `normEndo` /
`normEndo_mem_invariants` / `rho_comp_normEndo` (`Deflation.lean`), `gcLift`
(`DoubleCosetMatching.lean`), `Rep.quotientToInvariants` (`FiniteLayers.lean`).

-- blueprint.tex profinite-cohom:functor-limit (b) (base-degree invariants Mackey side)
-/

@[expose] public section

open CategoryTheory Rep Representation

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
  (A : Rep k G) (K U : Subgroup G) [U.Normal] [Finite ↥K] [Finite ↥U]

omit [Finite ↥K] in
/-- **`normSumCorLayer` is `(U∩K)`-invariant.**  Each double-coset summand
`A.ρ (gcLift K U c) (normEndo A U x)` equals `normEndo A U (A.ρ (gcLift K U c) x)`
(`rho_comp_normEndo`, using normality of `U`), which is fixed by every `u ∈ U`
(`normEndo_mem_invariants`); in particular it is fixed by every `u ∈ U∩K`, and the
sum inherits the invariance. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — normSumCorLayer ∈ A^{U∩K}
theorem normSumCorLayer_mem_invariants (x : A.V) :
    normSumCorLayer A K U x ∈
      invariants ((Rep.res K.subtype A).ρ.comp (U.subgroupOf K).subtype) := by
  rw [Representation.mem_invariants]
  intro s
  have hu : ((s : ↥K) : G) ∈ U := Subgroup.mem_subgroupOf.mp s.property
  change A.ρ ((s : ↥K) : G) (normSumCorLayer A K U x) = normSumCorLayer A K U x
  rw [normSumCorLayer, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e1 : A.ρ (gcLift K U c) (normEndo A U x)
      = normEndo A U (A.ρ (gcLift K U c) x) := rho_comp_normEndo A U _ x
  have hinv := (Representation.mem_invariants _ _).1
    (normEndo_mem_invariants A U (A.ρ (gcLift K U c) x)) ⟨((s : ↥K) : G), hu⟩
  simp only [e1]
  exact hinv

/-- **Canonical `A^{U∩K}`-lift of `normSumCorLayer`.**  The double-coset sum
`normSumCorLayer A K U x` viewed as an element of the `(U∩K)`-invariants
`(Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)).V`, using
`normSumCorLayer_mem_invariants`.  Its underlying vector in `A.V` is
`normSumCorLayer A K U x` (`invLiftNormSumCorLayer_coe`).

This is the coinvariants target of the base-degree (`n = 0`) value of
`homologyMackeyInvariantsSide A U K 0` after the `groupHomology.H0Iso`
identification. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — A^{U∩K}-lift of the G⧸U-norm sum
noncomputable def invLiftNormSumCorLayer (x : A.V) :
    (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)).V :=
  ⟨normSumCorLayer A K U x, normSumCorLayer_mem_invariants A K U x⟩

omit [Finite ↥K] in
@[simp]
theorem invLiftNormSumCorLayer_coe (x : A.V) :
    (invLiftNormSumCorLayer A K U x : A.V) = normSumCorLayer A K U x :=
  rfl

end ContinuousCohomology
