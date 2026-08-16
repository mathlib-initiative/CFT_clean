/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# Foundations: the inhomogeneous cochain complex and group cohomology `Hⁿ`

This module is the base of the CFT `Foundations` part. It exposes a thin,
well-namespaced (`CFT.Foundations`) API over the Mathlib declarations that
already implement the two base blueprint nodes, so that every downstream
foundations module builds on stable names.

* `CFT.Foundations.cochainComplex` — the inhomogeneous cochain complex
  `C^•(G, A)` with the blueprint differentials `∂¹`, `∂²`, general `∂ⁿ⁺¹`.
  This is a wrapper over `groupCohomology.inhomogeneousCochains`.
  -- blueprint.tex foundations:cochain-complex (Def. 1.5)

* `CFT.Foundations.cohomology` — `Hⁿ(G, A) = Zⁿ/Bⁿ`, the `n`-th cohomology of
  that complex. This is a wrapper over `groupCohomology`.
  -- blueprint.tex foundations:Hn (Def. 1.6)

## Reuse

Per `skeleton.md`, both nodes are `reuse` over
`Mathlib/RepresentationTheory/Homological/GroupCohomology/Basic.lean`:
`groupCohomology.inhomogeneousCochains` (the complex, whose differentials are
exactly the blueprint `∂ⁿ⁺¹` formulas) and `groupCohomology` (its homology,
taken in `ModuleCat k`). We do **not** re-define the complex here.

For a profinite group the blueprint requires the cochains `Gⁿ → A` to be
continuous; Mathlib's `inhomogeneousCochains` is the discrete-group version.
As the blueprint's *Reuse* remark records, the profinite theory is obtained by
instantiating this discrete API at each finite layer `G/U` (with `A : Rep ℤ (G/U)`)
and passing to the colimit (`prop:colim-finite`); that layer/colimit machinery
lives in later foundations modules, not here.
-/

open CategoryTheory

namespace CFT.Foundations

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- The inhomogeneous cochain complex `C^•(G, A)` of a `k`-linear
`G`-representation `A`. Its object in degree `n` is the module of functions
`Gⁿ → A`, and its differential `∂ⁿ⁺¹ : Cⁿ → Cⁿ⁺¹` is the blueprint coboundary
```
(∂¹ a)(σ)       = σ • a - a,
(∂² y)(σ, τ)    = σ • y(τ) - y(σ τ) + y(σ),
(∂ⁿ⁺¹ y)(σ₁,…,σₙ₊₁) = σ₁ • y(σ₂,…,σₙ₊₁)
                     + Σᵢ (-1)ⁱ y(σ₁,…,σᵢσᵢ₊₁,…,σₙ₊₁)
                     + (-1)ⁿ⁺¹ y(σ₁,…,σₙ).
```
Thin wrapper over `groupCohomology.inhomogeneousCochains`; not a new definition. -/
-- blueprint.tex foundations:cochain-complex (Def. 1.5)
noncomputable abbrev cochainComplex (A : Rep k G) :
    CochainComplex (ModuleCat k) ℕ :=
  groupCohomology.inhomogeneousCochains A

/-- Group cohomology `Hⁿ(G, A) = Zⁿ / Bⁿ`, defined as the `n`-th cohomology of
the inhomogeneous cochain complex `C^•(G, A)` (`CFT.Foundations.cochainComplex`),
taken in `ModuleCat k`. Thin wrapper over `groupCohomology`. -/
-- blueprint.tex foundations:Hn (Def. 1.6)
noncomputable abbrev cohomology (A : Rep k G) (n : ℕ) : ModuleCat k :=
  groupCohomology A n

/-- The cohomology `CFT.Foundations.cohomology A n` is by definition the `n`-th
homology of the cochain complex `CFT.Foundations.cochainComplex A`, matching the
`Zⁿ/Bⁿ` description of `foundations:Hn`. -/
theorem cohomology_def (A : Rep k G) (n : ℕ) :
    cohomology A n = (cochainComplex A).homology n :=
  rfl

/-- **Finiteness of group cohomology for a finite group with finite coefficients.**

If `G` is a finite group and the `G`-representation `M` has a finite underlying
module, then each cohomology group `Hⁱ(G, M) = groupCohomology M i` is finite.

Proof: `groupCohomology M i` is the `i`-th homology of the inhomogeneous cochain
complex, whose degree-`i` term is `(Fin i → G) → M`, finite as a function type
between finite types.  Homology is a subquotient of that term: the cycles embed
via the monomorphism `iCycles` (injective), so the cycles are finite, and the
homology is a quotient via the epimorphism `homologyπ` (surjective), so it is
finite too. -/
-- blueprint.tex foundations:Hn (Def. 1.6) — finiteness helper for finite G, finite M
theorem finite_groupCohomology
    {k G : Type u} [CommRing k] [Group G] [Finite G]
    (M : Rep k G) [Finite M.V] (i : ℕ) :
    Finite (groupCohomology M i) := by
  -- The degree-`i` cochain group `(Fin i → G) → M` is finite.
  have hX : Finite ((groupCohomology.inhomogeneousCochains M).X i) :=
    inferInstanceAs (Finite ((Fin i → G) → M))
  -- Cycles are a subobject (the monomorphism `iCycles` is injective), hence finite.
  have hcyc : Finite ((groupCohomology.inhomogeneousCochains M).cycles i) :=
    Finite.of_injective _
      ((ModuleCat.mono_iff_injective
        ((groupCohomology.inhomogeneousCochains M).iCycles i)).mp inferInstance)
  -- Homology is a quotient (the epimorphism `homologyπ` is surjective), hence finite.
  exact Finite.of_surjective _
    ((ModuleCat.epi_iff_surjective
      ((groupCohomology.inhomogeneousCochains M).homologyπ i)).mp inferInstance)

end CFT.Foundations
