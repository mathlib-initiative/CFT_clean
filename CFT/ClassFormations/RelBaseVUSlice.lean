/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.RelBaseVWholeGroup

/-!
# Part 9: the `U`-slice of the base-`V` whole-group thread

This module records the exact `U`-slice of the whole-group thread produced by
`layerNormLimit_exists_of_layerUniversalNorms` (recipe step (1) of the route-B
discharge of the crux `exists_fixedRep_A'_normTransition_eq`, task
`…-steering-3-1-2-1`).

## Main result

* `layerNormLimit_slices_of_layerUniversalNorms` — for a level-`V` universal norm
  `a₀ ∈ layerUniversalNorms A V` and any `V ≤ U`, the whole-group thread
  `X ∈ layerNormLimit A` of step (1) satisfies BOTH `X_V = a₀` (verbatim, not just
  up to `j`) and `X_U = N_{U/V}(a₀)` (its norm-transition coherence at `V ≤ U`).

## Why this is the canonical starting point for the crux grind (and why it is NOT
a wrapper)

Session-40's `layerNormLimit_jSlice_of_layerUniversalNorms` produced a thread with
only `j(X_V) = j(a₀)` (a `j`-pullback losing the exact `V`-slice).  The present
lemma is strictly sharper and `hdiv`-free: it fixes `X_V = a₀` *on the nose*, so
its `U`-slice is exactly `N_{U/V}(a₀)`.  At the crux call site `hzi` reads
`N_{U/V}(a₀) = i(z)`, hence `X_U = i(z)` verbatim.

This makes the residual-`j`-lift route's obstruction fully transparent: the naive
level-`V` lift `ã := X_V = a₀` of `j(a₀)` has `N_{U/V}(ã) = X_U = i(z)`, so the
required correction (subtract an `i`-image whose `N_{U/V}` cancels the residual)
is *exactly* to write `z` as an `N_{U/V}`-image from `(A')^V` — i.e. the crux
itself.  Thus the residual-`j`-lift reformulation is crux-equivalent (a wrapper),
and the sole genuinely-new content of the crux is the coherent `A'`-column limit
surjectivity (whose single-level version is FALSE, only true in the compact
`{W ⊊ V}` limit under `NoMinimalOpenNormal G`).  See the task `notes:`.

The lemma itself is NOT a wrapper of the crux: it consumes neither `i`/`z` nor
`hznorm`, and does not produce the crux output `c`; it is the purely structural
`U`-slice of the step-(1) thread, reusable for any level-compact `A`.

## Reuse

`layerNormLimit_exists_of_layerUniversalNorms` (step (1)), `mem_AddInvLim`
(norm-limit coherence), `layerNormTransition`.
-/

open CategoryTheory Representation CFT.ProfiniteCohomology

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep.{u} k G}

-- BUMP: A.1 — flexibility / restricted-deflation `eqToHom` seams need the pre-v4.35 defeq check;
-- Mathlib's knob.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Both slices of the base-`V` whole-group thread.**  For a level-`V` universal
norm `a₀ ∈ \UN_V(A)` and `V ≤ U`, the step-(1) thread `X ∈ layerNormLimit A` has
`V`-slice equal to `a₀` verbatim, and hence `U`-slice equal to `N_{U/V}(a₀)` (by
the norm-transition coherence of the inverse limit at `V ≤ U`).  `hdiv`-free and
firewall-clean. -/
-- blueprint.tex cf:universal-norms-lc (exact `V`/`U` slices of the base-`V` thread)
theorem layerNormLimit_slices_of_layerUniversalNorms
    (hlc : IsLevelCompact A) {V U : OpenNormalSubgroup G} (hVU : V ≤ U)
    {a₀ : Rep.quotientToInvariants A V.toSubgroup} (ha₀ : a₀ ∈ layerUniversalNorms A V) :
    ∃ X : layerNormLimit A,
      (X.1 (OrderDual.toDual V) : Rep.quotientToInvariants A V.toSubgroup) = a₀ ∧
      (X.1 (OrderDual.toDual U) : Rep.quotientToInvariants A U.toSubgroup)
        = layerNormTransition (A := A) hVU a₀ := by
  obtain ⟨X, hXV⟩ := layerNormLimit_exists_of_layerUniversalNorms hlc ha₀
  refine ⟨X, hXV, ?_⟩
  -- Norm-limit coherence at the dual pair `toDual U ≤ toDual V`:
  -- `N_{U/V}(X_V) = X_U`.
  have hle : (OrderDual.toDual U : (OpenNormalSubgroup G)ᵒᵈ)
      ≤ OrderDual.toDual V := OrderDual.toDual_le_toDual.mpr hVU
  have hcoh := (mem_AddInvLim.mp X.2) hle
  -- `hcoh : (layerNormTransition _).toAddMonoidHom (X.1 (toDual V)) = X.1 (toDual U)`.
  rw [LinearMap.toAddMonoidHom_coe] at hcoh
  -- Rewrite `X.1 (toDual V) = a₀` and read off the `U`-slice.  The two `≤` proofs
  -- carried by `layerNormTransition` differ only in a `Prop`, so the underlying
  -- values agree (`layerNormTransition_coe`, independent of the proof).
  apply Subtype.ext
  rw [← hcoh, hXV, layerNormTransition_coe, layerNormTransition_coe]
  simp only [OrderDual.ofDual_toDual]
  rfl

end CFT.ClassFormations
