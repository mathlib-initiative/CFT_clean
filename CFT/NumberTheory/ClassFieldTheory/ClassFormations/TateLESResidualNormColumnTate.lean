/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnake


/-!
# Part 9: finite Tate exactness of the residual-norm column at `V`

Task `dual-abstract-htate-residual-norm-tate-exactness-V`.

This module supplies the finite-level Tate-exactness fact about the
**residual-norm column** `unResidualNorm : A'(V) = ker N_V(j) → (A')^G` that the
comparable-level correction
`negOneLimitSnakeBridge_level_delta_seed_correction`
(`TateLESThreadSnakeDelta.lean`, task `…-4-1-3-2-1`) needs:

> for `V` a level and `a' ∈ (A')^W`, if `N_{G/W}(a') = layerNorm A' W a'` is a
> **whole-group universal norm** of `A'` (`∈ universalNorms A'`), then it lies in
> the range of the residual norm `unResidualNorm` at the level `V`.

## Statement-discrepancy correction (route decision, session 2)

The task was originally phrased with the load-bearing hypothesis `hd :
i(a') = N_{W/V}(x_b − yV)` (`x_b ∈ \UN_V(A)` a universal norm), *hoping* that this
single-level norm-transition relation would make `N_{G/W}(a')` reachable by the
residual norm.  Session 1 gave a verified **circular reduction** showing this is
insufficient: producing a residual witness at `V` requires `i(κ') ∈ \UN_V(A)`, an
infinite family of `N_{V/V'}`-descent conditions, and the natural correction loops
back to the same shape for a different invariant.

This is the *same* under-specification that was already **refuted** for the sibling
per-`V` invariants form: `normSurjOnInvariants_unResidualSub_kernel` (a per-`V`
`Θ⁰ = 0`) is false (concrete `ℤ/2`-circle model, see
`UNResidualLayerZeroNormSurj.lean`), and its faithful replacement
`normSurjOnInvariants_unResidualSub_kernel_of_universalNorms` requires exactly the
**whole-group** universal-norm hypothesis `∈ universalNorms`.  Accordingly the
faithful minimal hypotheses for THIS lemma are:

* `IsLevelCompact A'` — the standing compactness hypothesis of the level-compact
  Tate LES `cf:tate-les-lc` (the König finite-intersection step is false without
  it; in the consumer environment `A' = kernel j` it is `kerLevelCompact`), and
* `(layerNorm A' W a' : A') ∈ universalNorms A'` — the whole-group universal-norm
  membership (`cf:universal-norms-lc`), which the consumer must establish from the
  universal-norm provenance of `x_b` via the Mittag-Leffler / `lim¹ = 0` descent
  (cf. `NegOneUniversalNormDescentML.lean`, which proves precisely such a
  `∈ universalNorms A'` descent).

Under those hypotheses the fact is *already* the whole-group König norm-surjectivity
of the residual column `mem_unResidualNorm_range_of_forall_mem_normImage`
(`TateLESBoundaryZeroSnake.lean`); this module packages it in the
`N_{G/W}(a')`-shape the correction consumes.

## Reuse (do NOT reprove)

`mem_unResidualNorm_range_of_forall_mem_normImage`, `unResidualNorm`
(`TateLESBoundaryZeroSnake.lean` / `TateLESBoundaryZeroSnakeLayer.lean`),
`universalNorms`, `mem_universalNorms`, `normImage`, `normImage_mem_invariants`,
`layerNorm` (`UniversalNorms.lean`, `FlexibleFamilyResidual.lean`),
`IsLevelCompact` (`LevelCompact.lean`).
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- **Finite Tate exactness of the residual-norm column at `V`** (faithful
whole-group form; blueprint `cf:tate-les-lc(i)` / `cf:universal-norms-lc`).

For a short exact sequence `0 → A' → A → A'' → 0` with `A'` level-compact, a level
`V`, and `a' ∈ (A')^W`: if the finite-group norm `N_{G/W}(a') = layerNorm A' W a'`
is a **whole-group universal norm** of `A'`, then it lies in the range of the
residual norm `unResidualNorm` at the level `V`, i.e. there is
`κ ∈ A'(V) = ker N_V(j)` with `unResidualNorm(κ) = N_{G/W}(a')`.

The whole-group universal-norm hypothesis is essential: the per-level invariants
form is provably false (`UNResidualLayerZeroNormSurj.lean`).  See the module header
for the route decision. -/
-- blueprint.tex cf:tate-les-lc(i) / cf:universal-norms-lc
--   (`N_G A' ⊆ range(unResidualNorm at V)`, residual-column Tate exactness)
theorem unResidualNorm_hits_layerNorm_transition
    (A' A A'' : Rep.{u} k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A')
    (V W : OpenNormalSubgroup G)
    (a' : Rep.quotientToInvariants A' W.toSubgroup)
    (hUN : ((layerNorm A' W (a' : Rep.quotientToInvariants A' W.toSubgroup) :
        Rep.quotientToInvariants A' W.toSubgroup) : A') ∈ universalNorms A') :
    ∃ κ : ↥(unResidualA' A A'' j V),
      ((unResidualNorm A' A A'' i j hij hexact hmono V κ : invariants A'.ρ) : A')
        = ((layerNorm A' W (a' : Rep.quotientToInvariants A' W.toSubgroup) :
            Rep.quotientToInvariants A' W.toSubgroup) : A') := by
  -- Package `N_{G/W}(a')` as an element of `(A')^G = invariants A'.ρ`: it is a
  -- finite-group norm image, hence `G`-invariant (`normImage_mem_invariants`).
  have hmemW : ((layerNorm A' W (a' : Rep.quotientToInvariants A' W.toSubgroup) :
        Rep.quotientToInvariants A' W.toSubgroup) : A') ∈ normImage A' W :=
    Submodule.mem_map.2
      ⟨layerNorm A' W (a' : Rep.quotientToInvariants A' W.toSubgroup),
        LinearMap.mem_range_self (layerNorm A' W) _, rfl⟩
  set c : invariants A'.ρ :=
    ⟨((layerNorm A' W (a' : Rep.quotientToInvariants A' W.toSubgroup) :
        Rep.quotientToInvariants A' W.toSubgroup) : A'),
      normImage_mem_invariants A' W hmemW⟩ with hc
  -- Whole-group universal-norm membership ⟹ norm image at *every* level.
  have h : ∀ U : OpenNormalSubgroup G, ((c : invariants A'.ρ) : A') ∈ normImage A' U :=
    fun U => (mem_universalNorms.mp hUN) U
  -- The residual-column König norm-surjectivity closes it at the level `V`.
  obtain ⟨κ, hκ⟩ :=
    LinearMap.mem_range.mp
      (mem_unResidualNorm_range_of_forall_mem_normImage
        A' A A'' i j hij hexact hmono hA' c h V)
  exact ⟨κ, by rw [hκ]⟩

end ClassFieldTheory
