/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import CFT.ForMathlib.RepresentationTheory.Rep.Basic

/-!
# Foundations: finiteness of group cohomology

The two base blueprint nodes — the inhomogeneous cochain complex `C^•(G, A)`
(`foundations:cochain-complex`, Def. 1.5) and `Hⁿ(G, A) = Zⁿ/Bⁿ`
(`foundations:Hn`, Def. 1.6) — are **used directly from Mathlib**:

* `groupCohomology.inhomogeneousCochains A` — the complex, whose differentials
  are exactly the blueprint `∂¹`, `∂²`, general `∂ⁿ⁺¹` formulas;
* `groupCohomology A n` — its `n`-th homology, taken in `ModuleCat k`, which is
  definitionally `(inhomogeneousCochains A).homology n`.

This module previously wrapped both under `CFT.Foundations` names
(`cochainComplex`, `cohomology`, `cohomology_def`); those were pure aliases
carrying no content and have been removed in favour of the Mathlib spellings.
What remains here is the one genuine addition: a finiteness helper that Mathlib
does not provide.

For a profinite group the blueprint requires the cochains `Gⁿ → A` to be
continuous; Mathlib's `inhomogeneousCochains` is the discrete-group version.
As the blueprint's *Reuse* remark records, the profinite theory is obtained by
instantiating this discrete API at each finite layer `G/U` (with `A : Rep ℤ (G/U)`)
and passing to the colimit (`prop:colim-finite`); that layer/colimit machinery
lives in later foundations modules, not here.
-/

namespace CFT.Foundations

universe u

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
