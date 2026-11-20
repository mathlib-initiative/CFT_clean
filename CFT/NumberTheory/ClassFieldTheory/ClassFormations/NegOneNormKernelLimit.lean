/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESDefs


/-!
# Part 9: the norm-kernel half of the `i = -1` flexibility isomorphism

This module proves the **norm-kernel ("numerator") half** of the `i = -1`
flexibility isomorphism (`\label{cf:flexibility}`, blueprint.tex ~7378–7400):

  `𝔫_G A = varprojlim_U ({}_{N_{G/U}}A^U over A(U))`,

i.e. the degree-`(-1)` norm-kernel inverse limit `negOneLimit A` (taken over the
full layers `A^U`) coincides with the sub-limit whose components additionally lie
in the flexible submodules `A(U) = F.sub U`.

The mathematical content is the *easy* inclusion of the flexibility proof: any
coherent thread `x ∈ negOneLimit A` has each component
`x_U ∈ ⋂_{V ⊆ U} N_{U/V}A^V = N_U A = layerUniversalNorms A U`, precisely by the
`AddInvLim` coherence condition; and `N_U A ⊆ A(U)` is the faithful flexibility
hypothesis `FlexibleFamily.layerUniversalNorms_le`. Hence every thread of
`negOneLimit A` automatically satisfies the extra "`∈ A(U)`" constraint, so the
two inverse limits are equal (injectivity is the trivial inclusion
`A(U) ⊆ A^U`).

## Main results

* `ClassFieldTheory.layerNormLimit_component_mem_layerUniversalNorms` — each
  component of a coherent norm-transition thread lands in `N_U A`.
* `ClassFieldTheory.FlexibleFamily.negOneLimitOverSub` — the sub-limit of
  `negOneLimit A` whose components also lie in `A(U) = F.sub U`.
* `ClassFieldTheory.FlexibleFamily.negOneLimitOverSub_eq` — that sub-limit
  equals `negOneLimit A` (the norm-kernel identification).

## Reuse

No new norm machinery is introduced. We reuse `negOneLimit`, `layerNormLimit`,
`layerNormTransition`, `mem_AddInvLim` (`UniversalNormLimits`),
`layerUniversalNorms` / `mem_layerUniversalNorms` (`LayerUniversalNorms`), and
the `FlexibleFamily.layerUniversalNorms_le` field (`TateLESDefs`).
-/

@[expose] public section

open Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- **Each component of a coherent norm-transition thread is a per-layer universal
norm.** For `x` in the norm-transition inverse limit `layerNormLimit A`, the
coherence condition `N_{U/V}(x_V) = x_U` (for every `V ⊆ U`) says exactly that
`x_U` is an `N_{U/V}`-norm from `A^V` for every `V ⊆ U`, i.e.
`x_U ∈ N_U A = layerUniversalNorms A U`. -/
-- blueprint.tex cf:flexibility (norm kernel identification, i = -1)
theorem layerNormLimit_component_mem_layerUniversalNorms {A : Rep k G}
    {x : ∀ U : (OpenNormalSubgroup G)ᵒᵈ, Rep.quotientToInvariants A (OrderDual.ofDual U).toSubgroup}
    (hx : x ∈ layerNormLimit A) (U : (OpenNormalSubgroup G)ᵒᵈ) :
    x U ∈ layerUniversalNorms A (OrderDual.ofDual U) := by
  rw [layerNormLimit, mem_AddInvLim] at hx
  rw [mem_layerUniversalNorms]
  intro V
  -- coherence with `i = U`, `j = toDual V.1` (`U ≤ toDual V.1` in the dual order
  -- is exactly `V.1 ≤ ofDual U = V.2`).
  have hle : U ≤ OrderDual.toDual V.val := V.property
  refine ⟨x (OrderDual.toDual V.val), ?_⟩
  -- `f hle = (layerNormTransition _).toAddMonoidHom`; proofs of `≤` are irrelevant,
  -- and `L.toAddMonoidHom a = L a` definitionally.
  exact hx hle

variable {A : Rep k G}

namespace FlexibleFamily

/-- **The norm-kernel inverse limit over the flexible submodules `A(U)`.** The
sub-limit of `negOneLimit A = varprojlim_U ({}_{N_{G/U}}A^U)` consisting of those
coherent norm-kernel threads all of whose components additionally lie in the
flexible submodule `A(U) = F.sub U`. This is `varprojlim_U ({}_{N_{G/U}}A^U over
A(U))`, the right-hand side of the norm-kernel half of the `i = -1` flexibility
isomorphism. -/
-- blueprint.tex cf:flexibility (norm kernel identification, i = -1)
def negOneLimitOverSub (F : FlexibleFamily A) :
    AddSubgroup (∀ U : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual U).toSubgroup) where
  carrier := {x | x ∈ negOneLimit A ∧
    ∀ U : (OpenNormalSubgroup G)ᵒᵈ, x U ∈ F.sub (OrderDual.ofDual U)}
  zero_mem' := ⟨(negOneLimit A).zero_mem, fun _ => (F.sub _).zero_mem⟩
  add_mem' hx hy := ⟨(negOneLimit A).add_mem hx.1 hy.1,
    fun U => (F.sub _).add_mem (hx.2 U) (hy.2 U)⟩
  neg_mem' hx := ⟨(negOneLimit A).neg_mem hx.1, fun U => (F.sub _).neg_mem (hx.2 U)⟩

/-- Membership in `negOneLimitOverSub`: a norm-kernel thread all of whose components
lie in `F.sub` (the unfolding API of the definition). -/
theorem mem_negOneLimitOverSub (F : FlexibleFamily A)
    {x : ∀ U : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual U).toSubgroup} :
    x ∈ F.negOneLimitOverSub ↔ x ∈ negOneLimit A ∧
      ∀ U : (OpenNormalSubgroup G)ᵒᵈ, x U ∈ F.sub (OrderDual.ofDual U) :=
  Iff.rfl

/-- **The norm-kernel half of the `i = -1` flexibility isomorphism.** The
sub-limit `negOneLimitOverSub F` (threads whose components lie in `A(U)`) equals
the full norm-kernel limit `negOneLimit A`. The nontrivial inclusion is
surjectivity: each thread component `x_U ∈ N_U A ⊆ A(U)` automatically, by
coherence (`layerNormLimit_component_mem_layerUniversalNorms`) and the faithful
flexibility hypothesis `F.layerUniversalNorms_le`. The reverse inclusion is the
trivial `A(U) ⊆ A^U`. -/
-- blueprint.tex cf:flexibility (norm kernel identification, i = -1)
theorem negOneLimitOverSub_eq (F : FlexibleFamily A) :
    F.negOneLimitOverSub = negOneLimit A := by
  apply le_antisymm
  · -- `A(U) ⊆ A^U`: forget the extra membership constraint.
    intro x hx
    exact (F.mem_negOneLimitOverSub.mp hx).1
  · -- surjectivity: every `negOneLimit` thread already lands in each `A(U)`.
    intro x hx
    refine F.mem_negOneLimitOverSub.mpr ⟨hx, fun U => ?_⟩
    exact F.layerUniversalNorms_le (OrderDual.ofDual U)
      (layerNormLimit_component_mem_layerUniversalNorms hx.1 U)

end FlexibleFamily

end ClassFieldTheory
