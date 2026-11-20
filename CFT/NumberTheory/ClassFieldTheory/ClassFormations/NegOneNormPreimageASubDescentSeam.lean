/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NegOneNormPreimageASubFibre

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormColumns


/-!
# Part 10: the per-level descent *seam* for the A'-preimage fibre nonemptiness

This module supplies the two **machine-checked, `sorry`-free bookend lemmas** that
frame the (genuinely analytic) per-fibre nonemptiness input consumed by
`preimFibre_coherent_section`
(`CFT/ClassFormations/NegOneNormPreimageASubFibre.lean`).  Its purpose is to
isolate, in verified Lean, the *mechanical* halves of the per-level argument so
that the remaining obligation is EXACTLY the divisibility / Mittag-Leffler
(`lim¹ = 0`, Baer-injectivity) heart of `cf:tate-les-lc-surj` — nothing more.

Fix the short exact sequence `A' →i A →j A''`, a `G`-invariant target
`c₀ : invariants A'.ρ`, and a level `W`.  The per-fibre nonemptiness at `W`,
`(preimFibreSet A' W c₀).Nonempty`, is reached in three steps:

* **Step 1 (extraction, this file).**  From a middle-module *layer* universal
  norm `x ∈ \UN_V(A)` with `N_{G/V}(x) = i(c₀)` and any `W ≤ V`, produce a
  `W`-level preimage `x_W ∈ A^W` with `N_{G/W}(x_W) = i(c₀)`
  (`normPreimage_of_layerUniversalNorms`).  This is pure universal-norm
  membership (`mem_layerUniversalNorms`) plus norm transitivity
  (`layerNorm_comp_normTransition`).

* **Step 2 (the analytic core, NOT this file).**  From `x_W` produce a `W`-fixed
  `z ∈ A^W` with `j(z) = 0` and `N_{G/W}(z) = i(c₀)`, using `hsurj` and the
  ℤ-injectivity of `\UN_W(A)` (`layerUniversalNorms_injective_module hdiv W`,
  Baer) together with the coherent norm-kernel `A''`-thread.  **This is the
  irreducible `lim¹ = 0` step** and is left to the owning task; it is NOT a
  mechanical consequence of Steps 1/3 (the `C₂`/`𝔽₂` refutation
  `…-negonedescent-falsity` shows norm-kernel ⟹ augmentation is FALSE, so the
  divisibility input is genuinely load-bearing here).

* **Step 3 (pullback, this file).**  From such a `z` produce `w' ∈ A'^W` with
  `N_{G/W}(w') = c₀`, i.e. an element of `preimFibreSet A' W c₀`
  (`preimFibreSet_nonempty_of_descent`).  This is the exactness pull-back
  `im i = ker j` + `hom_norm_apply` + injectivity of `i`, the exact `W`-level
  analogue of the already machine-checked `negOneNormImageDescent_pullback`.

## Import discipline

Strictly BELOW `NegOneUniversalNormDescentML`; imports only the scaffold
`NegOneNormPreimageASubFibre` and `UniversalNormColumns`.  No `hdiv`, no coherent
`A''` thread, no snake `δ = 0`, no new axioms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-! ## Step 1 — the middle-module `W`-level norm preimage of `i(c₀)` -/

/-- **Step 1 (extraction).**  A middle-module *layer* universal norm
`x ∈ \UN_V(A)` whose layer norm is `t` is, at any finer level `W ≤ V`, the
`N_{V/W}`-transition of some `x_W ∈ A^W`; by norm transitivity
(`layerNorm_comp_normTransition`, `N_{G/W} = N_{G/V} ∘ N_{V/W}`) that preimage has
`N_{G/W}(x_W) = N_{G/V}(x) = t`.

Here `t` will be `i(c₀)`; this exhibits the middle-module fibre over `i(c₀)` as
nonempty at every level `W ≤ V`.  It is the input `x_W` on which the Step-2
divisibility/Mittag-Leffler correction operates. -/
-- blueprint.tex cf:tate-les-lc-surj (`x_W ∈ A^W` with `N_{G/W}(x_W) = i(c₀)`, ~7404–7470)
theorem normPreimage_of_layerUniversalNorms {A : Rep.{u} k G}
    {V : OpenNormalSubgroup G} {x : Rep.quotientToInvariants A V.toSubgroup}
    (hxUN : x ∈ layerUniversalNorms A V) {t : A}
    (hxnorm : ((layerNorm A V x : Rep.quotientToInvariants A V.toSubgroup) : A) = t)
    {W : OpenNormalSubgroup G} (hWV : W ≤ V) :
    ∃ xW : Rep.quotientToInvariants A W.toSubgroup,
      ((layerNorm A W xW : Rep.quotientToInvariants A W.toSubgroup) : A) = t := by
  obtain ⟨xW, hxW⟩ := (mem_layerUniversalNorms.mp hxUN) ⟨W, hWV⟩
  refine ⟨xW, ?_⟩
  -- `N_{G/V}(N_{V/W} xW) = N_{G/W}(xW)`, and `N_{V/W} xW = x`.
  have hcomp := layerNorm_comp_normTransition (A := A) hWV xW
  rw [hxW] at hcomp
  rw [← hcomp, hxnorm]

/-! ## Step 3 — the exactness pull-back from the middle to `A'` -/

/-- **Step 3 (pull-back).**  Given a `W`-fixed `z ∈ A^W` with `j(z) = 0` and
`N_{G/W}(z) = i(c₀)`, the exactness `im i = ker j` produces `w' ∈ A'^W` with
`i(w') = z`; `w'` is `W`-fixed by injectivity of `i` (from equivariance and
`i(σ·w') = σ·i(w') = σ·z = z = i(w')`), and `hom_norm_apply` + injectivity give
`N_{G/W}(w') = c₀`.  Hence `w' ∈ preimFibreSet A' W c₀`, so that fibre is
nonempty.

This is the exact `W`-level analogue of the machine-checked
`negOneNormImageDescent_pullback`; it consumes only the SES data
(`hexact`/`hmono`), no `hdiv` and no thread. -/
-- blueprint.tex cf:tate-les-lc-surj (exactness pull-back to `A'`, `W`-level, ~7404–7470)
-- Length (~45 lines): necessary as written — three independent transports (`W`-fixedness of
-- the pulled-back vector, the norm compatibility through `fixedRepMap`, fibre membership),
-- each a few lines through the existing API (`Rep.hom_comm_apply`, `fixedRepMap_val`,
-- `hom_norm_apply`, `mem_preimFibreSet`). Extractable lemma: the fixedness step is "invariance
-- pulls back along an injective equivariant map"; it has no other consumer in this slab, so it
-- stays inline. No construction defect; the strategy is direct (the `W`-level analogue of
-- `negOneNormImageDescent_pullback`), not circular.
theorem preimFibreSet_nonempty_of_descent {A' A A'' : Rep.{u} k G}
    (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (c₀ : invariants A'.ρ) {W : OpenNormalSubgroup G}
    (z : Rep.quotientToInvariants A W.toSubgroup)
    (hjz : j.hom (z : A) = 0)
    (hznorm : ((layerNorm A W z : Rep.quotientToInvariants A W.toSubgroup) : A)
        = (i.hom ((c₀ : invariants A'.ρ) : A') : A)) :
    (preimFibreSet A' W c₀).Nonempty := by
  classical
  -- `j(z) = 0`, so `z ∈ ker j = im i`; pick `w₀ ∈ A'` with `i(w₀) = z`.
  have hmem : (z : A) ∈ Set.range i.hom.toLinearMap := (hexact _).mp hjz
  obtain ⟨w₀, hw₀⟩ := hmem
  -- `w₀` is `W`-fixed: `i(σ·w₀) = σ·i(w₀) = σ·z = z = i(w₀)`, cancel by `hmono`.
  have hzfix : ∀ v : W.toSubgroup, A.ρ (v : G) (z : A) = (z : A) := fun v =>
    (mem_invariants (A.ρ.comp W.toSubgroup.subtype) (z : A)).mp z.property v
  have hw₀fix : w₀ ∈ invariants (A'.ρ.comp W.toSubgroup.subtype) := by
    rw [mem_invariants]
    intro v
    apply hmono
    change i.hom (A'.ρ (v : G) w₀) = i.hom w₀
    rw [Rep.hom_comm_apply i (v : G) w₀]
    change A.ρ (v : G) (i.hom.toLinearMap w₀) = i.hom.toLinearMap w₀
    rw [hw₀, hzfix v, ← hw₀]
  set w : Rep.quotientToInvariants A' W.toSubgroup := ⟨w₀, hw₀fix⟩ with hw
  -- `fixedRepMap i` sends `w` to `z` (same underlying value `i(w₀) = z`).
  have hfw : (fixedRepMap A' A i W.toSubgroup).hom w = z := by
    apply Subtype.ext
    rw [fixedRepMap_val A' A i W w]
    exact hw₀
  -- `i(N_{G/W} w) = N_{G/W}(i·w) = N_{G/W} z = i(c₀)`; cancel by injectivity.
  have hnormval : ((layerNorm A' W w : Rep.quotientToInvariants A' W.toSubgroup) : A')
      = ((c₀ : invariants A'.ρ) : A') := by
    apply hmono
    change i.hom ((layerNorm A' W w : Rep.quotientToInvariants A' W.toSubgroup) : A')
      = i.hom ((c₀ : invariants A'.ρ) : A')
    have hnat := hom_norm_apply (fixedRepMap A' A i W.toSubgroup) w
    have hlhs : ((fixedRepMap A' A i W.toSubgroup).hom (layerNorm A' W w)
          : Rep.quotientToInvariants A W.toSubgroup) = layerNorm A W z := by
      change (fixedRepMap A' A i W.toSubgroup).hom
          (Representation.norm (Rep.quotientToInvariants A' W.toSubgroup).ρ w)
        = layerNorm A W z
      rw [hnat, hfw]
      rfl
    have hval := congrArg (fun s : Rep.quotientToInvariants A W.toSubgroup => (s : A)) hlhs
    rw [fixedRepMap_val A' A i W (layerNorm A' W w)] at hval
    rw [hval, hznorm]
  -- assemble fibre membership: `N_{G/W}(w) = invariantsToLayer W c₀`.
  refine ⟨w, ?_⟩
  rw [mem_preimFibreSet]
  apply Subtype.ext
  rw [invariantsToLayer_coe]
  exact hnormval

end ClassFieldTheory
