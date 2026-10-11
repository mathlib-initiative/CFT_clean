/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerPontryaginDual

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Discrete-torsion `CharacterModule` ↔ `PontryaginDual` bridge

The finite-layer reconciliation
`ContinuousCohomology.characterModulePontryaginDualEquiv`
(`LayerPontryaginDual.lean`) identifies, for a **finite** discrete abelian group
`M`, the algebraic character module `CharacterModule M = M →+ ℚ/ℤ` with Mathlib's
topological Pontryagin dual `PontryaginDual (Multiplicative M)` (continuous
characters into `Circle`).  This module extends that reconciliation to any
**discrete torsion** abelian group `M` (`IsAddTorsion M`), which is exactly
what the `i ≤ 0` regime of `cf:nakayama-tate-profinite` needs on the `A`-side:
there `M = Ĥ^{2-i}(G, A)` with `2 - i ≥ 2 ≥ 1` is discrete and torsion
(`isTorsion_tateProfinite`), a filtered colimit of finite discrete layers.

## Why torsion is the right (and only) hypothesis

The bridge is postcomposition with the embedding
`qCircleHom : Multiplicative (ℚ/ℤ) ↪ Circle`
(`= AddCircle.toCircle ∘ (ℚ/ℤ ↪ ℝ/ℤ)`, `ratCircleToRealCircle`), sending an
algebraic character `c : M →+ ℚ/ℤ` to the continuous character
`Multiplicative M →ₜ* Circle`.  Injectivity holds for any discrete `M`
(`qCircleHom` is injective).  Surjectivity is exactly the statement that every
continuous character `M → Circle` lands in the *torsion* subgroup of `Circle`,
i.e. in the image `ℚ/ℤ` of `qCircleHom`: for `m` of finite additive order `n`, the
value `χ(m)` has multiplicative order dividing `n`, hence is a finite-order point
of `Circle`, hence (via `AddCircle.homeomorphCircle` and the rational-point
characterisation `AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div`) equals
`qCircleHom v` for a unique `v ∈ ℚ/ℤ`.  This fails for non-torsion `M` (a character
may hit non-torsion points of `Circle = ℝ/ℤ`), so `IsAddTorsion M` is
load-bearing.

## Reuse

* `qCircleHom`, `ratCircleToRealCircle`, `qCircleHom_injective`
  (`ContinuousCohomology`, `LayerPontryaginDual.lean`) — the `ℚ/ℤ ↪ Circle`
  coefficient bridge.
* `AddCircle.homeomorphCircle`, `AddCircle.toCircle`,
  `AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div` (Mathlib).
-/

@[expose] public section

open CategoryTheory
open ContinuousCohomology

namespace ClassFieldTheory

/-- Every finite-*additive*-order point of the real circle `ℝ/ℤ = AddCircle (1:ℝ)`
is a **rational** point, i.e. lies in the image of the `ℚ/ℤ ↪ ℝ/ℤ` embedding
`ratCircleToRealCircle`.  This is the rational-point characterisation of torsion in
`AddCircle` (`AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div`). -/
-- blueprint.tex cf:nakayama-tate-profinite (torsion points of ℝ/ℤ are rational)
theorem exists_ratCircle_of_isOfFinAddOrder (u : AddCircle (1 : ℝ))
    (hu : IsOfFinAddOrder u) :
    ∃ v : AddCircle (1 : ℚ), ratCircleToRealCircle v = u := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  induction u using QuotientAddGroup.induction_on with
  | _ a =>
    obtain ⟨q, hq⟩ := AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.mp hu
    refine ⟨QuotientAddGroup.mk q, ?_⟩
    -- `ratCircleToRealCircle ⟦q⟧ = ⟦(q : ℝ)⟧`, and `(q : ℝ) = a / 1 = a`.
    rw [ratCircleToRealCircle, QuotientAddGroup.map_mk]
    have hxa : (Rat.castHom ℝ).toAddMonoidHom q = a := by
      rw [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, eq_ratCast]
      rw [div_one] at hq
      exact hq
    rw [hxa]

/-- Every **finite-order** point of `Circle` lies in the image of
`qCircleHom : Multiplicative (ℚ/ℤ) → Circle`.  Via `AddCircle.homeomorphCircle`
(`Circle ≅ ℝ/ℤ`) it is a finite-additive-order point of `ℝ/ℤ`, hence rational
(`exists_ratCircle_of_isOfFinAddOrder`), hence in the image of `qCircleHom`. -/
-- blueprint.tex cf:nakayama-tate-profinite (finite-order points of Circle are ℚ/ℤ)
theorem qCircleHom_mem_range_of_isOfFinOrder (z : Circle) (hz : IsOfFinOrder z) :
    z ∈ qCircleHom.range := by
  set u : AddCircle (1 : ℝ) := (AddCircle.homeomorphCircle (one_ne_zero)).symm z with hu
  have hzu : AddCircle.toCircle u = z := by
    rw [hu, ← AddCircle.homeomorphCircle_apply (one_ne_zero)]
    exact (AddCircle.homeomorphCircle (one_ne_zero)).apply_symm_apply z
  -- `u` has finite additive order (transported from `z` through the injective `toCircle`).
  have hufin : IsOfFinAddOrder u := by
    obtain ⟨n, hn, hzn⟩ := (isOfFinOrder_iff_pow_eq_one).mp hz
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ?_⟩
    apply AddCircle.injective_toCircle (one_ne_zero)
    rw [AddCircle.toCircle_nsmul, hzu, hzn, AddCircle.toCircle_zero]
  obtain ⟨v, hv⟩ := exists_ratCircle_of_isOfFinAddOrder u hufin
  refine ⟨Multiplicative.ofAdd v, ?_⟩
  -- `qCircleHom (ofAdd v) = toCircle (ratCircleToRealCircle v) = toCircle u = z`.
  rw [qCircleHom_apply, toAdd_ofAdd, hv]
  exact hzu

variable (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]

/-- **The `CharacterModule → PontryaginDual` bridge hom for a discrete abelian
group** (no finiteness assumption).  Postcomposition with `qCircleHom` turns an
algebraic character `c : CharacterModule M = M →+ ℚ/ℤ` into a continuous character
`Multiplicative M →ₜ* Circle` (continuity automatic on the discrete `M`).  This is
the general-`M` version of
`ContinuousCohomology.characterModuleToPontryaginDualHom` (which is stated only
for `[Finite M]`); the underlying formula is identical. -/
-- blueprint.tex cf:nakayama-tate-profinite (CharacterModule → PontryaginDual, discrete M)
noncomputable def torsionCharacterToPontryaginHom :
    Multiplicative (CharacterModule M) →* PontryaginDual (Multiplicative M) where
  toFun f :=
    { toMonoidHom := qCircleHom.comp (AddMonoidHom.toMultiplicative
        (f.toAdd : M →+ AddCircle (1 : ℚ)))
      continuous_toFun := continuous_of_discreteTopology }
  map_one' := by
    apply ContinuousMonoidHom.ext; intro x; exact map_one qCircleHom
  map_mul' a b := by
    apply ContinuousMonoidHom.ext; intro x
    exact map_mul qCircleHom _ _

@[simp] theorem torsionCharacterToPontryaginHom_apply_apply
    (f : Multiplicative (CharacterModule M)) (x : Multiplicative M) :
    torsionCharacterToPontryaginHom M f x
      = qCircleHom (Multiplicative.ofAdd ((f.toAdd : M →+ AddCircle (1 : ℚ)) x.toAdd)) :=
  rfl

theorem torsionCharacterToPontryaginHom_injective :
    Function.Injective (torsionCharacterToPontryaginHom M) := by
  intro a b hab
  apply Multiplicative.toAdd.injective
  ext m
  have h := DFunLike.congr_fun hab (Multiplicative.ofAdd m)
  rw [torsionCharacterToPontryaginHom_apply_apply, torsionCharacterToPontryaginHom_apply_apply] at h
  exact qCircleHom_injective h

/-- **Surjectivity of the bridge hom for a torsion group.**  Every continuous
character `χ : Multiplicative M → Circle` factors through the torsion subgroup
`ℚ/ℤ ⊂ Circle` because `M` is torsion, so it is the image of an algebraic character
`M →+ ℚ/ℤ`. -/
-- blueprint.tex cf:nakayama-tate-profinite (surjectivity, torsion M)
theorem torsionCharacterToPontryaginHom_surjective (hM : IsAddTorsion M) :
    Function.Surjective (torsionCharacterToPontryaginHom M) := by
  intro χ
  -- Every value `χ x` is a finite-order point of `Circle`, hence in `qCircleHom.range`.
  have hmem : ∀ x : Multiplicative M, χ.toMonoidHom x ∈ qCircleHom.range := by
    intro x
    apply qCircleHom_mem_range_of_isOfFinOrder
    obtain ⟨n, hn, hnm⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hM x.toAdd)
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
    rw [← map_pow]
    have hx : x ^ n = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one]
      exact hnm
    rw [hx, map_one]
  -- The algebraic character: `m ↦ (ofInjective qCircleHom_injective).symm ⟨χ m, _⟩`.
  let φ : Multiplicative M →* Multiplicative (AddCircle (1 : ℚ)) :=
    (MonoidHom.ofInjective qCircleHom_injective).symm.toMonoidHom.comp
      (χ.toMonoidHom.codRestrict qCircleHom.range hmem)
  refine ⟨Multiplicative.ofAdd (AddMonoidHom.toMultiplicative.symm φ), ?_⟩
  apply ContinuousMonoidHom.ext
  intro x
  -- The preimage is built on `M →+ ℚ/ℤ`, which is Mathlib's `CharacterModule M` only up to
  -- unfolding that (Mathlib) definition, so the goal is restated once with `change`.
  refine (torsionCharacterToPontryaginHom_apply_apply M _ x).trans ?_
  change qCircleHom ((MonoidHom.ofInjective qCircleHom_injective).symm
      (χ.toMonoidHom.codRestrict qCircleHom.range hmem x)) = χ x
  rw [MonoidHom.apply_ofInjective_symm qCircleHom_injective, MonoidHom.codRestrict_apply]
  rfl

/-- **Discrete-torsion `CharacterModule` ↔ `PontryaginDual` reconciliation.**
For a discrete torsion abelian group `M`, the algebraic character module
`CharacterModule M = M →+ ℚ/ℤ` is `MulEquiv` (viewed multiplicatively) to the
topological Pontryagin dual `PontryaginDual (Multiplicative M)`.  Generalises
`ContinuousCohomology.characterModulePontryaginDualEquiv` (finite `M`) to any
discrete torsion `M`; the underlying map is `torsionCharacterToPontryaginHom`. -/
-- blueprint.tex cf:nakayama-tate-profinite (CharacterModule ≃ PontryaginDual, torsion M)
noncomputable def torsionCharacterPontryaginMulEquiv (hM : IsAddTorsion M) :
    Multiplicative (CharacterModule M) ≃* PontryaginDual (Multiplicative M) :=
  MulEquiv.ofBijective (torsionCharacterToPontryaginHom M)
    ⟨torsionCharacterToPontryaginHom_injective M,
      torsionCharacterToPontryaginHom_surjective M hM⟩

/-- **Additive form** of the discrete-torsion reconciliation:
`CharacterModule M ≃+ Additive (PontryaginDual (Multiplicative M))`.  This is the
colimit-level analogue of the finite-layer
`characterModulePontryaginDualAddEquiv`. -/
-- blueprint.tex cf:nakayama-tate-profinite (CharacterModule ≃+ Additive PontryaginDual, torsion M)
noncomputable def torsionCharacterPontryaginAddEquiv (hM : IsAddTorsion M) :
    CharacterModule M ≃+ Additive (PontryaginDual (Multiplicative M)) :=
  MulEquiv.toAdditiveRight (torsionCharacterPontryaginMulEquiv M hM)

@[simp] theorem torsionCharacterPontryaginAddEquiv_apply
    (hM : IsAddTorsion M) (c : CharacterModule M) (x : Multiplicative M) :
    Additive.toMul (torsionCharacterPontryaginAddEquiv M hM c) x
      = qCircleHom (Multiplicative.ofAdd ((c : M →+ AddCircle (1 : ℚ)) x.toAdd)) :=
  rfl

end ClassFieldTheory
