/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Limits.Konig
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityProduct

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityFibreSystem

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityAugLimit

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNorms

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms


/-!
# Part 9: augmentation surjectivity of the `i = -1` flexibility isomorphism

This module assembles the augmentation ("denominator") surjectivity step of the
flexibility lemma (`blueprint.tex` ~7415–7427, `\label{cf:flexibility}`, the
`i = -1` product-space argument). The `A(U)`-side augmentation limit
`FlexibleFamily.augLimitSub F` injects into `I_G A = augLimit A`
(`FlexibleFamily.augLimitSub_le_augLimit`, from `class-formations-5-3-2-1`); the
content here is that this injection is **onto**:

  `augLimit A ≤ F.augLimitSub`,

i.e. every element of `varprojlim_U aug_{G/U} A^U` lifts to
`varprojlim_U aug_{G/U} A(U)`.

## Proof outline (blueprint's product-space argument, `i = -1`)

Fix `x ∈ augLimit A` and an open normal `U`. Working over the cofiltered index of
open normal `V ⊆ U`, one assembles the nonempty compact fibres
`f_V⁻¹(a_U)` (`flexFV_fibre_nonempty` / `flexFV_fibre_isCompact` /
`flexFV_fibre_isClosed`, from `class-formations-5-3-2-2`) into an inverse system
of nonempty compact Hausdorff spaces, applies the Mathlib nonempty-compact
cofiltered-limit lemma
`TopCat.nonempty_limitCone_of_compact_t2_cofiltered_system`, and extracts a
thread `(ã_V)`. Its `U`-component `ã_U = (a_σ)_{σ∈G/U}` has each coordinate
`a_σ ∈ N_U A = universalNorms` (via `mem_universalNorms`), hence
`a_U = x_U = ∑_σ (σ-1) a_σ ∈ aug_{G/U} N_U A ⊆ aug_{G/U} A(U) = augSubLayer F U`
(using `FlexibleFamily.normImage_le`). Since this holds at every `U`,
`x ∈ F.augLimitSub`.

The Königs-lemma assembly is substantial (build the fibre functor into `TopCat`,
its `IsCofilteredOrEmpty` index, and the per-object `Nonempty`/`CompactSpace`/
`T2Space` instances; extract the thread; and the `universalNorms` coordinate
argument). It is therefore carried out in the follow-up tasks:

* `class-formations-5-3-2-3-1` — the fibre inverse system as a functor into
  `TopCat` on the cofiltered index of open normal `V ⊆ U`, with its
  `IsCofilteredOrEmpty` instance and the packaged `Nonempty`/`CompactSpace`/
  `T2Space` facts for the fibre objects;
* `class-formations-5-3-2-3-2` — apply the König limit lemma, extract the thread,
  prove each coordinate lies in `universalNorms`, and conclude
  `augLimit A ≤ F.augLimitSub` (fills the `sorry` below).

## Reuse

Consumes the product/fibre objects of `ClassFieldTheory.FlexibilityProduct`
(`flexProd`, `flexFV`, `flexFV_fibre_*`), the `A(U)`-side limit objects of
`ClassFieldTheory.FlexibilityAugLimit` (`augLimitSub`, `augLimitSub_le_augLimit`,
`augSubLayer`), and `ClassFieldTheory.{universalNorms, mem_universalNorms,
normImage, layerNormTransition_coe_sum}`, plus `FlexibleFamily.normImage_le` /
`transition_le`.
-/

@[expose] public section

open Representation ContinuousCohomology CategoryTheory

namespace ClassFieldTheory

universe u

-- The whole `i = -1` König construction lives in a single universe `u`
-- (`flexProd`/`fibreObj`/`TopCat.{u}` all pin the module universe to `u`), so we
-- fix `A`'s module universe to `u` here too. This is what lets the
-- universe-monomorphic `fibreThread'` (single universe, hence provable without
-- the diverging `u₂ =?= u₁` `Rep.V` reduction) be consumed downstream without
-- an isDefEq loop; see `class-formations-5-3-2-3-2-2-1-1`.
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep.{u, u, u} k G}

namespace FlexibleFamily

variable (F : FlexibleFamily A)

/-- **Augmentation surjectivity of the `i = -1` flexibility isomorphism.** The
injection `varprojlim_U aug_{G/U} A(U) ↪ I_G A` of `augLimitSub_le_augLimit` is
onto: every element of `augLimit A` lifts to `F.augLimitSub`. This is the named
lemma consumed by `class-formations-5-3-3`.

Proved by the blueprint's compact product-space argument: for each open normal
`U`, the nonempty compact fibres `f_V⁻¹(x_U)` over the cofiltered index of open
normal `V ⊆ U` have nonempty inverse limit (König, `fibreLimitNonempty`),
yielding a thread whose coordinates are per-layer universal norms `∈ \UN{U}{A} ⊆
A(U)`, so `x_U ∈ aug_{G/U} A(U)`. -/
-- blueprint.tex cf:flexibility (augmentation product-space argument, i = -1)
theorem augLimit_le_augLimitSub (hlc : IsLevelCompact A) :
    augLimit A ≤ F.augLimitSub := by
  intro x hx
  refine ⟨hx.1, fun U => ?_⟩
  set U₀ := OrderDual.ofDual U with hU₀
  -- König thread over the fibre system: coordinates `a σ` with coset-sum `= x U`
  -- and per-layer coherence (each `a σ` is an `N_{U₀/V}`-norm for every `V ⊆ U₀`).
  obtain ⟨a, hsum, hcoh⟩ := fibreThread' hlc hx U₀
  -- Each coordinate is a per-layer universal norm `∈ \UN{U₀}{A}`.
  have huniv : ∀ σ, a σ ∈ layerUniversalNorms A U₀ := fun σ => by
    rw [mem_layerUniversalNorms]
    rintro ⟨V, hV⟩
    obtain ⟨b, hb⟩ := hcoh V hV
    exact ⟨b σ, hb σ⟩
  -- Hence each coordinate lies in `A(U₀) = F.sub U₀` (faithful flexibility field).
  have hsub : ∀ σ, a σ ∈ F.sub U₀ := fun σ => F.layerUniversalNorms_le U₀ (huniv σ)
  -- `x U` is the augmentation sum of the lifted coordinates in `A(U₀)`.
  rw [augSubLayer]
  refine Submodule.mem_map.mpr
    ⟨∑ σ, ((F.residualRep U₀).ρ σ ⟨a σ, hsub σ⟩ - ⟨a σ, hsub σ⟩), ?_, ?_⟩
  · exact Submodule.sum_mem _
      (fun σ _ => Representation.Coinvariants.sub_mem_ker σ
        (⟨a σ, hsub σ⟩ : F.residualRep U₀))
  · rw [map_sum]
    refine (Finset.sum_congr rfl (fun σ _ => ?_)).trans hsum
    rw [map_sub, layerIncl_apply, layerIncl_apply, residualRep_ρ_coe]

-- Consumption sanity check (kept as a regression guard): a *fresh* downstream
-- context can `obtain` from `fibreThread'` within the default heartbeat budget,
-- both against a `True` goal and against a `fixedRep`-heavy membership goal.
-- See `class-formations-5-3-2-3-2-2`.
example (hlc : IsLevelCompact A)
    {x : ∀ W : (OpenNormalSubgroup G)ᵒᵈ, Rep.quotientToInvariants A (OrderDual.ofDual W).toSubgroup}
    (hx : x ∈ augLimit A) (U₀ : OpenNormalSubgroup G) : True := by
  obtain ⟨a, hsum, hcoh⟩ := fibreThread' hlc hx U₀
  trivial

example (hlc : IsLevelCompact A)
    {x : ∀ W : (OpenNormalSubgroup G)ᵒᵈ, Rep.quotientToInvariants A (OrderDual.ofDual W).toSubgroup}
    (hx : x ∈ augLimit A) (U₀ : OpenNormalSubgroup G) :
    x (OrderDual.toDual U₀) ∈ augSub A U₀ := by
  obtain ⟨a, hsum, hcoh⟩ := fibreThread' hlc hx U₀
  exact hx.2 (OrderDual.toDual U₀)

end FlexibleFamily

end ClassFieldTheory
