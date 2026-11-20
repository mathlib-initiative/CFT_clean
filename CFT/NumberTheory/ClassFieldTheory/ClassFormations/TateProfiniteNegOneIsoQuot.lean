/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteNegOneInvLim

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NegOneSurjective


/-!
# `cf:flexibility` (i = -1): the A-side quotient-limit isomorphism `tateProfiniteNegOneIsoQuot`

Task `class-formations-5-3-3-1-1-3` (final assembly of the parent target
`class-formations-5-3-3-1-1`).  This module is the degree-`(-1)` analogue of the
`k`-linear quotient identification + packaged `ModuleCat` isomorphism block of
`TateProfiniteZeroIsoQuot.lean` (`tateZeroLinearQuotEquiv` /
`tateProfiniteZeroIsoQuot`).

Building on:
* the categorical inverse-limit presentation `tateProfiniteNegOneInvLimIso`
  (`TateProfiniteNegOneInvLim.lean`, sibling `-1-1-2`),
* the additive surjectivity `tateNegOneDiag_surjective` (`NegOneSurjective.lean`),

it upgrades the degree-`(-1)` diagonal to a `k`-linear map
`tateNegOneDiagLinear`, identifies its kernel with the augmentation limit and its
image with everything (surjective), and packages the resulting `k`-linear
quotient equivalence as the `ModuleCat.{u} k` isomorphism

```
  tateProfiniteNegOneIsoQuot (hA : IsLevelCompact A) :
      tateProfinite A (-1) ≅
        ModuleCat.of k (↥(negOneLimitSub A) ⧸ (augLimitSub A).comap (negOneLimitSub A).subtype)
```

Here `negOneLimitSub A`, `augLimitSub A` are the `Submodule k` refinements of the
additive `negOneLimit A`, `augLimit A` (the transition maps `layerNormTransition`
and the fibre submodules `normKer`, `augSub` are all `k`-linear, so the coherent
families form genuine `k`-submodules of the product), so that
`negOneLimit A ⧸ augLimit A` is an honest `Submodule k` quotient.

-- blueprint.tex cf:flexibility (i = -1 A-side presentation)
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Rep k G)

/-! ## The `Submodule k` refinements `negOneLimitSub`, `augLimitSub` -/

/-- The `Submodule k` refinement of the norm-kernel limit `𝔫_G C = negOneLimit A`:
its underlying set is defeq to `negOneLimit A`, now carrying its native
`k`-module structure (the norm transitions `layerNormTransition` are `k`-linear
and the fibre norm kernels `normKer` are `k`-submodules). -/
-- blueprint.tex cf:flexibility (`𝔫_G C` as a `k`-submodule inverse limit)
-- Tagged (as `negOneLimit`): `tateNegOneDiagLinear` and `tateNegOneDiagLinear_val_apply` project
-- `x.2.2 U` out of membership, which is only well-typed at `.implicit` when the carrier is visible.
@[implicit_reducible]
noncomputable def negOneLimitSub :
    Submodule k (∀ U : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual U).toSubgroup) where
  carrier := negOneLimit A
  zero_mem' := (negOneLimit A).zero_mem
  add_mem' hx hy := (negOneLimit A).add_mem hx hy
  smul_mem' c x hx := by
    refine ⟨?_, fun U => (normKer A _).smul_mem c (hx.2 U)⟩
    rw [layerNormLimit, mem_AddInvLim]
    intro i j h
    have hxij := (mem_AddInvLim.mp hx.1) h
    simp only [Pi.smul_apply]
    rw [LinearMap.toAddMonoidHom_coe] at hxij ⊢
    rw [map_smul, hxij]

omit [TotallyDisconnectedSpace G] in
theorem mem_negOneLimitSub {x} :
    x ∈ negOneLimitSub A ↔ x ∈ negOneLimit A := Iff.rfl

/-- The `Submodule k` refinement of the augmentation limit `I_G C = augLimit A`:
its underlying set is defeq to `augLimit A` (the fibre augmentation submodules
`augSub` are `k`-submodules). -/
-- blueprint.tex cf:flexibility (`I_G C` as a `k`-submodule inverse limit)
noncomputable def augLimitSub :
    Submodule k (∀ U : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual U).toSubgroup) where
  carrier := augLimit A
  zero_mem' := (augLimit A).zero_mem
  add_mem' hx hy := (augLimit A).add_mem hx hy
  smul_mem' c x hx := by
    refine ⟨?_, fun U => (augSub A _).smul_mem c (hx.2 U)⟩
    rw [layerNormLimit, mem_AddInvLim]
    intro i j h
    have hxij := (mem_AddInvLim.mp hx.1) h
    simp only [Pi.smul_apply]
    rw [LinearMap.toAddMonoidHom_coe] at hxij ⊢
    rw [map_smul, hxij]

omit [TotallyDisconnectedSpace G] in
theorem mem_augLimitSub {x} :
    x ∈ augLimitSub A ↔ x ∈ augLimit A := Iff.rfl

/-! ## The `k`-linear degree-`(-1)` diagonal `tateNegOneDiagLinear` -/

/-- The `k`-linear degree-`(-1)` diagonal
`𝔫_G C → varprojlim_U Θ⁻¹(G/U,C^U)`, sending a coherent norm family to the
family of its classes modulo the augmentation submodules.  The `k`-linear
refinement of `tateNegOneDiag`. -/
-- blueprint.tex cf:universal-norms-lc (`𝔫_G C → Θ⁻¹(G,C)`)
noncomputable def tateNegOneDiagLinear :
    ↥(negOneLimitSub A) →ₗ[k] ↥(tateNegOneLimitSub A) where
  toFun x := ⟨fun U => Submodule.Quotient.mk ⟨x.val U, x.property.2 U⟩, by
    rw [mem_tateNegOneLimitSub]
    intro i j h
    change (tateNegOneTransition (A := A) (OrderDual.ofDual_le_ofDual.mpr h)).toAddMonoidHom
        (Submodule.Quotient.mk ⟨x.val j, x.property.2 j⟩)
        = Submodule.Quotient.mk ⟨x.val i, x.property.2 i⟩
    rw [LinearMap.toAddMonoidHom_coe, tateNegOneTransition, Submodule.mapQ_apply]
    congr 1
    apply Subtype.ext
    rw [normKerTransition_coe]
    exact x.property.1 (OrderDual.ofDual_le_ofDual.mpr h)⟩
  map_add' x y := by
    apply Subtype.ext; funext U
    exact Submodule.Quotient.mk_add
      (p := (augSub A (OrderDual.ofDual U)).comap (normKer A (OrderDual.ofDual U)).subtype)
      (x := ⟨x.val U, x.property.2 U⟩) (y := ⟨y.val U, y.property.2 U⟩)
  map_smul' r x := by
    apply Subtype.ext; funext U
    exact Submodule.Quotient.mk_smul
      ((augSub A (OrderDual.ofDual U)).comap (normKer A (OrderDual.ofDual U)).subtype)
      r ⟨x.val U, x.property.2 U⟩

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem tateNegOneDiagLinear_val_apply (x : ↥(negOneLimitSub A))
    (U : (OpenNormalSubgroup G)ᵒᵈ) :
    (tateNegOneDiagLinear A x).val U = Submodule.Quotient.mk ⟨x.val U, x.property.2 U⟩ :=
  rfl

omit [TotallyDisconnectedSpace G] in
theorem tateNegOneDiagLinear_ker :
    LinearMap.ker (tateNegOneDiagLinear A)
      = (augLimitSub A).comap (negOneLimitSub A).subtype := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, mem_augLimitSub]
  constructor
  · intro h
    refine ⟨x.property.1, fun U => ?_⟩
    have hval := congrFun (congrArg Subtype.val h) U
    rw [tateNegOneDiagLinear_val_apply] at hval
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply] at hval
    have hmem := (Submodule.Quotient.mk_eq_zero _).mp hval
    rw [Submodule.mem_comap, Submodule.subtype_apply] at hmem
    exact hmem
  · intro h
    apply Subtype.ext; funext U
    rw [tateNegOneDiagLinear_val_apply]
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (by rw [Submodule.mem_comap, Submodule.subtype_apply]; exact h.2 U)

omit [TotallyDisconnectedSpace G] in
theorem tateNegOneDiagLinear_surjective (hlc : IsLevelCompact A) :
    Function.Surjective (tateNegOneDiagLinear A) := by
  intro y
  obtain ⟨c, hc⟩ := tateNegOneDiag_surjective hlc
    (⟨y.val, (mem_tateNegOneLimitSub A).mp y.property⟩ : tateNegOneLimit A)
  refine ⟨⟨c.val, (mem_negOneLimitSub A).mpr c.property⟩, ?_⟩
  apply Subtype.ext; funext U
  rw [tateNegOneDiagLinear_val_apply, ← tateNegOneDiag_val_apply]
  exact congrFun (congrArg Subtype.val hc) U

/-- **`cf:universal-norms-lc` (ii), `k`-linear form.**  For level-compact `A`, the
concrete degree-`(-1)` Tate inverse limit is `𝔫_G C / I_G C`, `k`-linearly. -/
-- blueprint.tex cf:universal-norms-lc (`Θ⁻¹(G,C) ≅ 𝔫_G C / I_G C`)
noncomputable def tateNegOneLinearQuotEquiv (hlc : IsLevelCompact A) :
    ↥(tateNegOneLimitSub A) ≃ₗ[k]
      (↥(negOneLimitSub A) ⧸ (augLimitSub A).comap (negOneLimitSub A).subtype) :=
  ((LinearMap.quotKerEquivOfSurjective (tateNegOneDiagLinear A)
      (tateNegOneDiagLinear_surjective A hlc)).symm.trans
    (Submodule.quotEquivOfEq _ _ (tateNegOneDiagLinear_ker A)))

/-! ## The packaged `ModuleCat` isomorphism -/

/-- **`cf:flexibility` (i = -1 A-side).**  For level-compact `A`, the degree-`(-1)`
profinite Tate group `Θ⁻¹(G,A) = tateProfinite A (-1)` is `𝔫_G A / I_G A`, as a
`ModuleCat.{u} k` isomorphism.  This is the degree-`(-1)` analogue of
`tateProfiniteZeroIsoQuot`, delivering the parent target
`class-formations-5-3-3-1-1`. -/
-- blueprint.tex cf:flexibility (i = -1 A-side presentation)
noncomputable def tateProfiniteNegOneIsoQuot (hA : IsLevelCompact A) :
    tateProfinite A (-1) ≅
      ModuleCat.of k
        (↥(negOneLimitSub A) ⧸ (augLimitSub A).comap (negOneLimitSub A).subtype) :=
  (tateProfiniteNegOneInvLimIso A).trans (tateNegOneLinearQuotEquiv A hA).toModuleIso

omit [TotallyDisconnectedSpace G] in
/-- Evaluation API for `tateProfiniteNegOneIsoQuot`: its forward map is the inverse-limit
presentation followed by `tateNegOneLinearQuotEquiv`. Consumers rewrite with this instead of
unfolding the iso composite. -/
theorem tateProfiniteNegOneIsoQuot_hom_apply (hA : IsLevelCompact A) (w : tateProfinite A (-1)) :
    (tateProfiniteNegOneIsoQuot A hA).hom.hom w
      = tateNegOneLinearQuotEquiv A hA ((tateProfiniteNegOneInvLimIso A).hom.hom w) :=
  rfl

end ClassFieldTheory
