/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelBaseVThread

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormLimits


/-!
# Part 9: whole-group section from a base-`V` universal norm

This module upgrades the base-`V` coherent norm-thread of
`CFT/ClassFormations/RelBaseVThread.lean` (`RelBaseV.relFibre_coherent_thread`,
defined only over the cofiltered subcategory `{W ≤ V}`) to a *whole-group*
element of the norm inverse limit `layerNormLimit A` (indexed by ALL open normal
subgroups).

## Main result

* `layerNormLimit_exists_of_layerUniversalNorms` — for `a₀ ∈ layerUniversalNorms A V`
  there is `X ∈ layerNormLimit A` whose `V`-coordinate is `a₀`.

The construction requires **no new König argument**: given the below-`V` thread
`s : ∀ W ≤ V, A^W` (coherent, with `N_{V/W}(s_W) = a₀`), the whole-group family

  `X_W := N_{(W ⊓ V)/W}(s_{W ⊓ V})`

is coherent by pure norm algebra.  Indeed for `W₁ ≤ W₂`,

  `N_{W₁/W₂}(X_{W₁}) = N_{(W₁⊓V)/W₂}(s_{W₁⊓V})`        (`layerNormTransition_comp`)
                     `= N_{(W₂⊓V)/W₂}(N_{(W₁⊓V)/(W₂⊓V)}(s_{W₁⊓V}))`  (comp)
                     `= N_{(W₂⊓V)/W₂}(s_{W₂⊓V}) = X_{W₂}`  (thread coherence,
                                                            `W₁⊓V ≤ W₂⊓V`).

and `X_V = N_{V/V}(s_V) = a₀`.  This is the sole mechanizable engine gap for
recipe step (1) of the route-B discharge of the crux
`exists_fixedRep_A'_normTransition_eq` (task `…-steering-3-1-2-1`): extend the
level-`V` universal-norm datum `j(a₀) ∈ \UN_V(A'')` to a whole-group family
`Y ∈ layerNormLimit A''` before pulling it back through
`layerNormLimitMap_surjective`.  It is `hdiv`-FREE and firewall-clean.

## Reuse

`RelBaseV.relFibre_coherent_thread`/`_top` (base-`V` König thread),
`layerNormLimit`/`mem_AddInvLim`, `layerNormTransition_comp`,
`layerNormTransition_self`, the `SemilatticeInf` structure on
`OpenNormalSubgroup G`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep.{u} k G}

/-- **Whole-group section from a base-`V` universal norm.**  For
`a₀ ∈ layerUniversalNorms A V`, the below-`V` coherent thread of
`RelBaseV.relFibre_coherent_thread` glues (by pure norm algebra, no new König
step) to an element `X ∈ layerNormLimit A` whose `V`-coordinate is `a₀`.  The
family is `X_W := N_{(W ⊓ V)/W}(s_{W ⊓ V})`.

This is recipe step (1) of the route-B discharge of the crux
`exists_fixedRep_A'_normTransition_eq`: it produces the whole-group thread whose
`V`-slice is the given level-`V` universal norm, `hdiv`-free and
firewall-clean. -/
-- blueprint.tex cf:universal-norms-lc (whole-group thread from a base-`V` universal norm)
theorem layerNormLimit_exists_of_layerUniversalNorms
    (hlc : IsLevelCompact A) {V : OpenNormalSubgroup G}
    {a₀ : Rep.quotientToInvariants A V.toSubgroup} (ha₀ : a₀ ∈ layerUniversalNorms A V) :
    ∃ X : layerNormLimit A,
      (X.val (OrderDual.toDual V) : Rep.quotientToInvariants A V.toSubgroup) = a₀ := by
  obtain ⟨s, hfib, hcoh⟩ := RelBaseV.relFibre_coherent_thread hlc ha₀
  -- the whole-group family `X_W := N_{(W ⊓ V)/W}(s_{W ⊓ V})`
  refine ⟨⟨fun i =>
      layerNormTransition (A := A) (inf_le_left)
        (s ⟨(OrderDual.ofDual i) ⊓ V, inf_le_right⟩), ?_⟩, ?_⟩
  · -- coherence: this family lies in the norm inverse limit `layerNormLimit A`
    rw [layerNormLimit, mem_AddInvLim]
    intro i j h
    have hW : (OrderDual.ofDual j : OpenNormalSubgroup G) ≤ OrderDual.ofDual i :=
      OrderDual.ofDual_le_ofDual.mpr h
    -- abbreviations for the two real subgroups `W₁ ≤ W₂`
    set W₁ := (OrderDual.ofDual j : OpenNormalSubgroup G) with hW1
    set W₂ := (OrderDual.ofDual i : OpenNormalSubgroup G) with hW2
    change layerNormTransition (A := A) hW
        (layerNormTransition (A := A) (inf_le_left) (s ⟨W₁ ⊓ V, inf_le_right⟩))
      = layerNormTransition (A := A) (inf_le_left) (s ⟨W₂ ⊓ V, inf_le_right⟩)
    -- LHS: compose `N_{(W₁⊓V)/W₁}` with `N_{W₁/W₂}` to `N_{(W₁⊓V)/W₂}`
    rw [layerNormTransition_comp (inf_le_left) hW]
    -- RHS: rewrite `s_{W₂⊓V}` via thread coherence `N_{(W₁⊓V)/(W₂⊓V)}`, then compose
    have hle : (W₁ ⊓ V : OpenNormalSubgroup G) ≤ W₂ ⊓ V := inf_le_inf_right V hW
    rw [← hcoh (W₁ := ⟨W₁ ⊓ V, inf_le_right⟩) (W₂ := ⟨W₂ ⊓ V, inf_le_right⟩) hle,
      layerNormTransition_comp hle (inf_le_left)]
  · -- the `V`-coordinate: `X_V = N_{V/V}(s_V) = a₀`
    change (layerNormTransition (A := A) (inf_le_left)
        (s ⟨(OrderDual.ofDual (OrderDual.toDual V)) ⊓ V, inf_le_right⟩)
          : Rep.quotientToInvariants A V.toSubgroup) = a₀
    simp only [OrderDual.ofDual_toDual]
    exact hfib ⟨V ⊓ V, inf_le_right⟩

end ClassFieldTheory
