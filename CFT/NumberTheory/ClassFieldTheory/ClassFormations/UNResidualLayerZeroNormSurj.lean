/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNFlexibleFamilyResidual

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNWholeGroupKernelSES

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNormsSurj


/-!
# Part 9: residual layer norm-surjectivity — the faithful König core

## Statement-discrepancy correction (task `dual-abstract-htate-flexibility-reroute-1-1-2-1-3-1`)

This module previously carried `normSurjOnInvariants_unResidualSub_kernel`, a
per-`V` degree-`0` Tate vanishing in norm-surjectivity form:

> every `G/V`-*invariant* element `z` of the residual layer `A'(V)` is a full
> finite-layer norm `N_{G/V}(w)` of some `w ∈ A'(V)`,

under `(hlcA, hj, hsurj : UNSurjHyp, hdiv : LayerUniversalNormsDivisible)`.  That
statement — and the entire categorical chain built on it
(`isZero_tateCohomology_unResidualRepFaithful_kernel_zero`,
`isZero_tateCohomology_unResidualRep_zero`,
`normSurjOnInvariants_unResidual_of_unSurjHyp`) — was **refuted**.

**Refutation (finite `G`).**  `k = ℤ`, `G = ℤ/2 = {1, s}` discrete (finite ⟹
compact), `A = ℝ/ℤ` the circle with `ρ(s) = neg`, `A'' = 0`, `j = 0`, `V = ⊥`.
Then `A' = kernel j = A`, and `A'(⊥) = A` (the tower below `⊥` is trivial, so the
`layerUniversalNorms A ⊥ = A` constraint is vacuous).  All hypotheses hold:
`IsLevelCompact A` (the circle is a compact Hausdorff topological group, and
`IsLevelCompact` requires **only** compact Hausdorff layers — no
total-disconnectedness or torsion, see `LevelCompact.lean`), `UNSurjHyp` (the
targets are `0`), and `LayerUniversalNormsDivisible A` (`layerUniversalNorms A ⊥
= ℝ/ℤ` and `= {0}` at `⊤`, both divisible).  But `z = ½ ∈ A^G` is invariant
(`-½ ≡ ½`) while `layerNorm (kernel j) ⊥ w = w + s·w = w − w = 0` for all `w`, so
`z` is not a norm: `Θ⁰(ℤ/2, ℝ/ℤ_{-1}) = ℤ/2 ≠ 0`.  Divisibility does **not**
rescue it, and (crucially) neither would `[Infinite G]`: over the finite quotient
`Γ = G/V` a divisible level-compact module `M` still has `Θ⁰(Γ, M) ≠ 0` in
general (the circle is compact and divisible), so **no** source-faithful
hypothesis makes an arbitrary per-`V` `Θ⁰(G/V, A'(V)) = 0` — the blueprint never
proves a per-`V` vanishing.

**What the blueprint actually proves** (`cf:universal-norms-lc`) is the
**whole-group König norm-surjectivity** `N_{G/V} : \UN_V(A') → \UN_G(A')` onto,
i.e. every *whole-group* universal norm `y ∈ N_G(A')` lifts to a `V`-layer
universal norm `w ∈ \UN_V(A')` with `N_{G/V}(w) = y`.  Divisibility does **not**
enter here (this is pure compactness/König); it enters only in the *surjectivity*
hypothesis `UNSurjHyp` via `cf:tate-les-lc-surj`.  This whole-group content is
already established sorry-free as `exists_layerUniversalNorms_preimage`
(`LayerUniversalNormsSurj.lean`) and `universalNorms_map_surjective_unSurjHyp`
(`UNMapSurjective.lean`).

Accordingly the false per-`V` invariants form is **replaced** here by the
faithful König form `normSurjOnInvariants_unResidualSub_kernel_of_universalNorms`:
the load-bearing hypothesis is no longer `z ∈ invariants` but `↑z ∈
universalNorms (kernel j)` (whole-group universal norm), which is exactly the
premise `cf:universal-norms-lc` requires — and the lemma is proved sorry-free.

See the task notes for the propagation (the two false `IsZero` theorems in
`UNResidualLayerZeroVanish.lean` and the false per-`V` endpoint
`normSurjOnInvariants_unResidual_of_unSurjHyp` in `RestrictedNormCycleLiftSurj.lean`
are retired, and the downstream norm-cycle-lift re-architecture to the whole-group
endpoint is filed as a follow-up).

## Reuse

`exists_layerUniversalNorms_preimage` (`LayerUniversalNormsSurj.lean`),
`layerUniversalNorms_le_unResidualSub` (`UNFlexibleFamilyResidual.lean`),
`kerHij` / `kerLevelCompact` (`UNWholeGroupKernelSES.lean`), `universalNorms`,
`layerNorm` (`UniversalNorms.lean`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology
  TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- **Whole-group König norm-surjectivity into the residual layer** (the faithful
replacement for the refuted per-`V` invariants form; blueprint
`cf:universal-norms-lc`).

Every **whole-group universal norm** `↑z ∈ N_G(A')` of the kernel `A' = kernel j`
(where `z : (A')^V`) is a full finite-layer norm `N_{G/V}(w) = layerNorm (kernel j)
V w` of some `w` again lying in the residual layer
`A'(V) = unResidualSub (kernel j) A A'' (kernel.ι j) j V`.

Unlike the refuted per-`V` statement, the hypothesis here is membership in the
*whole-group* universal norms `universalNorms (kernel j)` (not `G/V`-invariance),
which is exactly what `cf:universal-norms-lc` supplies; and no divisibility is
needed (König compactness alone). -/
-- blueprint.tex cf:universal-norms-lc
--   (N_{G/V} : \UN_V(A') → \UN_G(A') onto, into the residual layer)
theorem normSurjOnInvariants_unResidualSub_kernel_of_universalNorms
    (A A'' : Rep.{u} k G) (j : A ⟶ A'')
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hj : IsContinuousFixedMap hlcA hlcA'' j)
    (V : OpenNormalSubgroup G)
    (z : Rep.quotientToInvariants (kernel j) V.toSubgroup)
    (hzUN : (z : (kernel j : Rep k G)) ∈ universalNorms (kernel j)) :
    ∃ w : Rep.quotientToInvariants (kernel j) V.toSubgroup,
      w ∈ unResidualSub (kernel j) A A'' (kernel.ι j) j V ∧
      layerNorm (kernel j) V w = z := by
  -- König: the whole-group universal norm `↑z` lifts to a `V`-layer universal
  -- norm `w` with `N_{G/V}(w) = ↑z` (`cf:universal-norms-lc`, sorry-free).
  obtain ⟨w, hwUN, hwval⟩ :=
    exists_layerUniversalNorms_preimage (kerLevelCompact hlcA hlcA'' hj) V hzUN
  refine ⟨w, ?_, ?_⟩
  · -- `\UN_V(A') ⊆ A'(V)` (the faithful flexibility inclusion).
    exact layerUniversalNorms_le_unResidualSub (kernel j) A A'' (kernel.ι j) j
      (kerHij j) V hwUN
  · -- Match the finite-layer norm value, resolving the `Fintype (G ⧸ V)` diamond
    -- (`fintypeQuotient V` inside `exists_layerUniversalNorms_preimage` vs the
    -- ambient `[Fintype …]`).
    apply Subtype.ext
    exact hwval

end ClassFieldTheory
