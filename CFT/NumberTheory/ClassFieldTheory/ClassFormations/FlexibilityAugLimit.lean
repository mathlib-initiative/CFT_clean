/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESDefs


/-!
# Part 9: the `A(U)`-side augmentation limit object of the `i = -1` flexibility iso

For a `FlexibleFamily A` (blueprint.tex ~7358–7368, `\label{cf:flexibility}`) the
augmentation ("denominator") half of the `i = -1` flexibility isomorphism
(blueprint.tex ~7404–7427) is the natural injection

  `varprojlim_U aug_{G/U} A(U)  ↪  varprojlim_U aug_{G/U} A^U  =  I_G A`.

This module introduces the `A(U)`-side object, mirroring the `A^U`-side objects
`ClassFieldTheory.{augSub, augLimit}` of
`CFT/ClassFormations/UniversalNormLimits.lean`:

* `FlexibleFamily.augSubLayer F U` — the augmentation submodule `aug_{G/U} A(U)`
  of the residual `G/U`-representation `F.residualRep U`, transported into
  `A^U = Rep.quotientToInvariants A U`; together with `augSubLayer_le_augSub`, the inclusion
  `aug_{G/U} A(U) ⊆ aug_{G/U} A^U` coming from `A(U) ⊆ A^U`;
* `FlexibleFamily.augLimitSub F` — the inverse limit `varprojlim_U aug_{G/U} A(U)`
  along the norm transitions `layerNormTransition` (mirroring `augLimit`, but with
  `augSubLayer` in place of `augSub`);
* `FlexibleFamily.augLimitSub_le_augLimit` — the natural injection
  `varprojlim_U aug_{G/U} A(U) ↪ I_G A`, componentwise `augSubLayer ≤ augSub`.

## Reuse

Reuses `ClassFieldTheory.{augSub, augLimit, layerNormTransition, layerNormLimit,
augSub_le_normKer}` and `FlexibleFamily.{sub, residualRep, residualRep_ρ_coe}`.
The augmentation submodule is `Representation.Coinvariants.ker` of the residual
representation, exactly as `augSub` uses it for `A^U`.
-/

@[expose] public section

open Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

namespace FlexibleFamily

variable (F : FlexibleFamily A)

/-- The inclusion `A(U) ↪ A^U` as a `k`-linear map from the residual
representation's carrier, i.e. `(F.sub U).subtype` with domain the type of
`F.residualRep U`. -/
-- blueprint.tex cf:flexibility (`A(U) ⊆ A^U`)
noncomputable def layerIncl (U : OpenNormalSubgroup G) :
    (F.residualRep U) →ₗ[k] Rep.quotientToInvariants A U.toSubgroup :=
  (F.sub U).subtype

@[simp]
theorem layerIncl_apply (U : OpenNormalSubgroup G) (x : F.residualRep U) :
    F.layerIncl U x = (x.val : Rep.quotientToInvariants A U.toSubgroup) :=
  rfl

/-- The augmentation submodule `aug_{G/U} A(U)` of the residual
`G/U`-representation `A(U) = F.sub U`, transported (via the inclusion
`A(U) ⊆ A^U`) into `A^U = Rep.quotientToInvariants A U`. It is `Representation.Coinvariants.ker`
of `(F.residualRep U).ρ` — exactly as `augSub` is `Coinvariants.ker` of the
ambient `A^U`-representation — pushed forward along `layerIncl`. -/
-- blueprint.tex cf:flexibility (A(U)-side augmentation limit, i = -1)
noncomputable def augSubLayer (U : OpenNormalSubgroup G) :
    Submodule k (Rep.quotientToInvariants A U.toSubgroup) :=
  (Representation.Coinvariants.ker (F.residualRep U).ρ).map (F.layerIncl U)

/-- `aug_{G/U} A(U) ⊆ aug_{G/U} A^U`: the inclusion `A(U) ⊆ A^U` carries the
augmentation submodule of `A(U)` into that of `A^U`, since the residual
`G/U`-action on `A(U)` is the restriction of the action on `A^U`. -/
-- blueprint.tex cf:flexibility (A(U)-side augmentation limit, i = -1)
theorem augSubLayer_le_augSub (U : OpenNormalSubgroup G) :
    F.augSubLayer U ≤ augSub A U := by
  rw [augSubLayer, augSub, Submodule.map_le_iff_le_comap]
  intro z hz
  rw [Submodule.mem_comap]
  induction hz using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨⟨g, x⟩, rfl⟩ := hy
      rw [map_sub, layerIncl_apply, layerIncl_apply, residualRep_ρ_coe]
      exact Representation.Coinvariants.sub_mem_ker g
        (x.val : Rep.quotientToInvariants A U.toSubgroup)
  | zero => rw [map_zero]; exact (augSub A U).zero_mem
  | add a b _ _ ha hb => rw [map_add]; exact (augSub A U).add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact (augSub A U).smul_mem c ha

/-- **The `A(U)`-side augmentation limit** `varprojlim_U aug_{G/U} A(U)`, the
inverse limit of the augmentation submodules `aug_{G/U} A(U) ⊆ A^U` along the
norm transition maps `layerNormTransition`: the coherent families in
`layerNormLimit` all of whose components lie in `augSubLayer`. Mirrors
`ClassFieldTheory.augLimit`, with `augSubLayer F` in place of `augSub A`. The
transition maps carry `augSubLayer` into `augSubLayer` by `F.transition_le`
together with `augSubLayer_le_augSub`, so this is a genuine sub-inverse-limit. -/
-- blueprint.tex cf:flexibility (A(U)-side augmentation limit, i = -1)
noncomputable def augLimitSub :
    AddSubgroup (∀ U : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual U).toSubgroup) where
  carrier := {x | x ∈ layerNormLimit A ∧
    ∀ U : (OpenNormalSubgroup G)ᵒᵈ, x U ∈ F.augSubLayer (OrderDual.ofDual U)}
  zero_mem' := ⟨(layerNormLimit A).zero_mem, fun _ => (F.augSubLayer _).zero_mem⟩
  add_mem' hx hy := ⟨(layerNormLimit A).add_mem hx.1 hy.1,
    fun U => (F.augSubLayer _).add_mem (hx.2 U) (hy.2 U)⟩
  neg_mem' hx := ⟨(layerNormLimit A).neg_mem hx.1,
    fun U => (F.augSubLayer _).neg_mem (hx.2 U)⟩

/-- Membership in `augLimitSub`: a coherent family all of whose components lie in
`augSubLayer` (the unfolding API of the definition). -/
theorem mem_augLimitSub {x : ∀ U : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual U).toSubgroup} :
    x ∈ F.augLimitSub ↔ x ∈ layerNormLimit A ∧
      ∀ U : (OpenNormalSubgroup G)ᵒᵈ, x U ∈ F.augSubLayer (OrderDual.ofDual U) :=
  Iff.rfl

/-- **The natural injection** `varprojlim_U aug_{G/U} A(U) ↪ I_G A`: the `A(U)`-side
augmentation limit sits inside `I_G A = varprojlim_U aug_{G/U} A^U = augLimit A`,
by `augSubLayer_le_augSub` componentwise. -/
-- blueprint.tex cf:flexibility (A(U)-side augmentation limit, i = -1)
theorem augLimitSub_le_augLimit : F.augLimitSub ≤ augLimit A :=
  fun _ hx => ⟨(F.mem_augLimitSub.mp hx).1,
    fun U => F.augSubLayer_le_augSub (OrderDual.ofDual U) ((F.mem_augLimitSub.mp hx).2 U)⟩

end FlexibleFamily

end ClassFieldTheory
