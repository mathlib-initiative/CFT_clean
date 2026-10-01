/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.RelBaseVWholeGroup

/-!
# Part 9: the closing engine for the `A'`-column norm-transition preimage

This module records the sorry-free *closing engine* for the route-B discharge of
the crux `exists_fixedRep_A'_normTransition_eq` (task `…-steering-3-1-2-1`).

Across sessions 32–41 the residual content of that crux was pinned, by three
independent elementary derivations, to the single membership statement

  `z ∈ layerUniversalNorms A' U`  (the *coherent `A'`-column limit surjectivity*),

whose single-level version is FALSE and which is only established in the compact
`{W ⊊ V}` limit under `NoMinimalOpenNormal G`.  This module supplies the LAST
step: once that membership is available, the crux conclusion follows by pure
norm-limit algebra — *no* further limit argument is needed.

## Main result

* `crux_closer_of_z_mem_layerUniversalNorms` — for `V ≤ U` and
  `z ∈ layerUniversalNorms A' U`, there is `c ∈ (A')^V` with
  `N_{U/V}(c) = z`.  This is exactly the crux conclusion
  `∃ c, layerNormTransition hVU c = z`.

## Why this narrows the grind to a single membership (and why it is NOT the crux)

The crux ships more than `z ∈ \UN_U(A')`: it must *prove* that membership from
`hznorm : N_{G/U}(z) = 0`, `hzi : i(z) = N_{U/V}(a₀)`, and the universal-norm
carrier `a₀ ∈ \UN_V(A)` — that is the genuine (compact-limit) content, and it is
strictly larger than what this closer consumes.  This closer is the purely
structural read-off in the *other* direction: it takes the membership as a
hypothesis and does not touch `i`, `hznorm`, `hzi`, or `a₀`.  With this engine
landed, the sole remaining obligation of the crux grind is:

  produce `hzUN : z ∈ layerUniversalNorms A' U`

after which `crux_closer_of_z_mem_layerUniversalNorms hlcA' hVU hzUN` closes the
goal verbatim.

The construction reuses the step-(1) whole-group section
`layerNormLimit_exists_of_layerUniversalNorms` at level `U` (target `z`), then
reads its `V`-slice through the inverse-limit coherence `mem_AddInvLim` at the
dual edge `toDual U ≤ toDual V`.  It is `hdiv`-FREE and firewall-clean.
-/

open CategoryTheory Representation CFT.ProfiniteCohomology

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep.{u} k G}

-- BUMP: A.1 — flexibility / restricted-deflation `eqToHom` seams need the pre-v4.35 defeq check;
-- Mathlib's knob.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Closing engine for the `A'`-column norm-transition preimage.**  For a
level-`U` universal norm `z ∈ \UN_U(A)` and `V ≤ U`, the norm transition
`N_{U/V}` hits `z` from `(A)^V`.  This is exactly the crux conclusion shape
`∃ c, layerNormTransition hVU c = z`, so once the crux grind establishes
`z ∈ layerUniversalNorms A' U` this lemma (instantiated at `A := A'`) closes the
goal.  `hdiv`-free and firewall-clean. -/
-- blueprint.tex cf:universal-norms-lc / cf:tate-les-lc(i)
--   (closing read-off: universal norm at `U` ⇒ norm-transition preimage at `V`)
theorem crux_closer_of_z_mem_layerUniversalNorms
    (hlc : IsLevelCompact A) {V U : OpenNormalSubgroup G} (hVU : V ≤ U)
    {z : Rep.quotientToInvariants A U.toSubgroup} (hz : z ∈ layerUniversalNorms A U) :
    ∃ c : Rep.quotientToInvariants A V.toSubgroup, layerNormTransition (A := A) hVU c = z := by
  obtain ⟨Y, hYU⟩ := layerNormLimit_exists_of_layerUniversalNorms hlc hz
  refine ⟨Y.1 (OrderDual.toDual V), ?_⟩
  -- Inverse-limit coherence at the dual edge `toDual U ≤ toDual V`:
  -- `N_{U/V}(Y_V) = Y_U`.
  have hle : (OrderDual.toDual U : (OpenNormalSubgroup G)ᵒᵈ)
      ≤ OrderDual.toDual V := OrderDual.toDual_le_toDual.mpr hVU
  have hcoh := (mem_AddInvLim.mp Y.2) hle
  rw [LinearMap.toAddMonoidHom_coe] at hcoh
  -- `hcoh : (layerNormTransition _) (Y.1 (toDual V)) = Y.1 (toDual U)`.
  -- The `≤` proof carried by the coherence differs from `hVU` only in a `Prop`
  -- (`layerNormTransition_coe`, independent of the proof), and `hYU` fixes the
  -- `U`-slice to `z`.
  apply Subtype.ext
  rw [← hYU, ← hcoh, layerNormTransition_coe, layerNormTransition_coe]
  simp only [OrderDual.ofDual_toDual]
  rfl

end CFT.ClassFormations
