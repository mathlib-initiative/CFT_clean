/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Induced

/-!
# Induction along a group isomorphism equals restriction along its inverse

Reusable `Rep`-level infrastructure with no existing Mathlib or project analogue.

For a group isomorphism `e : G ≃* H` and `A : Rep k G` we construct a natural
`Rep k H`-isomorphism

    Rep.ind e.toMonoidHom A ≅ Rep.res e.symm.toMonoidHom A.

Induction along an isomorphism is (naturally) the same as restriction /
relabelling along the inverse.  We give the honest, `sorry`-free generator-wise
construction:

* forward map `⟦single h ⊗ a⟧ ↦ A.ρ (e.symm h)⁻¹ a` (well defined on
  `(k[H] ⊗ A)_G`);
* inverse map `a ↦ ⟦single 1 ⊗ a⟧`.

Both are `H`-equivariant for the induced action `h₁ • ⟦single h ⊗ a⟧ =
⟦single (h h₁⁻¹) ⊗ a⟧` on the left and the relabelled action
`(res e.symm A).ρ h₁ = A.ρ (e.symm h₁)` on the right, and mutually inverse.

## Main definitions

* `ContinuousCohomology.indEquivRes e A : Rep.ind e.toMonoidHom A ≅
  Rep.res e.symm.toMonoidHom A`.

## Reuse

`Rep.ind` / `Representation.IndV` / `Representation.ind_mk` / `Representation.IndV.mk`
(Mathlib `RepresentationTheory/Induced.lean`), `Rep.res` (Mathlib
`RepresentationTheory/Rep/Res.lean`), `Representation.Coinvariants` and
`Coinvariants.mk_tmul_inv` (Mathlib `RepresentationTheory/Coinvariants.lean`),
`Rep.mkIso` / `Representation.Equiv.mk` (Mathlib `RepresentationTheory`).

-- blueprint.tex profinite-cohom:functor-limit (c) — ind along a group iso = res along its inverse
-/

@[expose] public section

open CategoryTheory Rep Representation Finsupp TensorProduct

namespace ContinuousCohomology

universe u

section IndEquivRes

variable {k : Type u} [CommRing k] {G H : Type u} [Group G] [Group H]
  (e : G ≃* H) (A : Rep k G)

/-- The underlying linear map of the forward direction of `indEquivRes`, sending
`⟦single h ⊗ a⟧` to `A.ρ (e.symm h)⁻¹ a`. -/
noncomputable def indEquivResFwd :
    Representation.IndV e.toMonoidHom A.ρ →ₗ[k] A.V :=
  Coinvariants.lift _
    (TensorProduct.lift ((Finsupp.linearCombination k
      (fun h : H => (A.ρ ((e.symm h)⁻¹) : A.V →ₗ[k] A.V))) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap))
    (fun g => by
      ext h a
      simp only [LinearMap.coe_comp, Function.comp_apply,
        TensorProduct.AlgebraTensorModule.curry_apply,
        TensorProduct.curry_apply, LinearMap.coe_restrictScalars, Representation.tprod_apply,
        MonoidHom.coe_comp, TensorProduct.map_tmul, TensorProduct.lift.tmul,
        MulEquiv.coe_toMonoidHom, Representation.ofMulAction_single, MonoidAlgebra.lsingle_apply,
        LinearEquiv.coe_toLinearMap, MonoidAlgebra.coeffLinearEquiv_apply,
        MonoidAlgebra.coeff_single,
        smul_eq_mul, Finsupp.linearCombination_single, one_smul]
      -- goal: `A.ρ (e.symm (e g * h))⁻¹ (A.ρ g a) = A.ρ (e.symm h)⁻¹ a`
      rw [map_mul, MulEquiv.symm_apply_apply, ← mul_apply_eq_comp, ← map_mul]
      congr 2
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one])

-- `indEquivResFwd` is a transparent wrapper: Mathlib's `Coinvariants.lift` of the explicitly given
-- bilinear map `TensorProduct.lift (linearCombination ∘ₗ coeffLinearEquiv)` (no new data, no
-- choice; the third argument is the equivariance Prop).  Tagging it `implicit_reducible` takes it
-- off the default-transparency path of its own generator formula below, which has to unfold it
-- once: measured with `dashboard/tools/seamcheck.py`, the load-bearing set of
-- `indEquivResFwd_mk_tmul` contains `ContinuousCohomology.indEquivResFwd` without the tag and
-- no `CFT.*` constant with it (the residual failure of that lemma is Mathlib's
-- `Finsupp`/`TensorProduct`/`Coinvariants` coercion layers, reported NOT-CAPTURED).  Standalone
-- `attribute` line rather than `@[...]` so the `def`'s recorded signature stays byte-identical to
-- the port source.
attribute [implicit_reducible] indEquivResFwd

/-- The forward map on a tmul generator (unfolded form of `IndV.mk`). -/
@[simp]
theorem indEquivResFwd_mk_tmul (h : H) (a : A) :
    indEquivResFwd e A (Coinvariants.mk _ (MonoidAlgebra.single h (1 : k) ⊗ₜ[k] a))
      = A.ρ ((e.symm h)⁻¹) a := by
  simp only [indEquivResFwd, Coinvariants.lift_mk, TensorProduct.lift.tmul,
    LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single, one_smul]

@[simp]
theorem indEquivResFwd_mk (h : H) (a : A) :
    indEquivResFwd e A (Representation.IndV.mk e.toMonoidHom A.ρ h a)
      = A.ρ ((e.symm h)⁻¹) a := by
  simp only [Representation.IndV.mk, LinearMap.coe_comp, Function.comp_apply,
    TensorProduct.mk_apply, indEquivResFwd_mk_tmul]

/-- The induced `H`-action on a tmul generator (unfolded form of `ind_mk`). -/
theorem ind_mk_tmul (h₁ h : H) (a : A) :
    Representation.ind e.toMonoidHom A.ρ h₁
        (Coinvariants.mk _ (MonoidAlgebra.single h (1 : k) ⊗ₜ[k] a))
      = Coinvariants.mk _ (MonoidAlgebra.single (h * h₁⁻¹) (1 : k) ⊗ₜ[k] a) := by
  have := Representation.ind_mk (φ := e.toMonoidHom) A.ρ h₁ h a
  simpa only [Representation.IndV.mk, LinearMap.coe_comp, Function.comp_apply,
    TensorProduct.mk_apply] using this

/-- The underlying linear equivalence of `indEquivRes`: `(k[H] ⊗ A)_G ≃ₗ A`. -/
noncomputable def indEquivResLinearEquiv :
    Representation.IndV e.toMonoidHom A.ρ ≃ₗ[k] A.V where
  toLinearMap := indEquivResFwd e A
  invFun := Representation.IndV.mk e.toMonoidHom A.ρ 1
  left_inv := by
    have hcomp : (Representation.IndV.mk e.toMonoidHom A.ρ 1).comp (indEquivResFwd e A)
        = LinearMap.id := by
      refine Representation.IndV.hom_ext _ _ (fun h => ?_)
      refine LinearMap.ext (fun a => ?_)
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
        indEquivResFwd_mk_tmul, Representation.IndV.mk, TensorProduct.mk_apply]
      -- `⟦single 1 ⊗ A.ρ (e.symm h)⁻¹ a⟧ = ⟦single h ⊗ a⟧`
      have hmk := Coinvariants.mk_tmul_inv ((Representation.leftRegular k H).comp e.toMonoidHom) A.ρ
        (MonoidAlgebra.single (1 : H) (1 : k)) a (e.symm h)
      simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply, Representation.ofMulAction_single, smul_eq_mul,
        mul_one] at hmk
      exact hmk
    intro x
    exact LinearMap.congr_fun hcomp x
  right_inv := by
    intro a
    change indEquivResFwd e A (Representation.IndV.mk e.toMonoidHom A.ρ 1 a) = a
    rw [indEquivResFwd_mk]
    simp only [map_one, inv_one, one_apply_eq_self]

@[simp]
theorem indEquivResLinearEquiv_apply (x : Representation.IndV e.toMonoidHom A.ρ) :
    indEquivResLinearEquiv e A x = indEquivResFwd e A x := rfl

/-- **Induction along a group isomorphism equals restriction along its inverse.**
For `e : G ≃* H` and `A : Rep k G`, a natural `Rep k H`-isomorphism
`Rep.ind e.toMonoidHom A ≅ Rep.res e.symm.toMonoidHom A`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) — ind_e A ≅ res_{e⁻¹} A
noncomputable def indEquivRes :
    Rep.ind e.toMonoidHom A ≅ Rep.res e.symm.toMonoidHom A :=
  Rep.mkIso <| Representation.Equiv.mk (indEquivResLinearEquiv e A) <| by
    intro h₁
    refine Representation.IndV.hom_ext _ _ (fun h => ?_)
    refine LinearMap.ext (fun a => ?_)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
      indEquivResLinearEquiv_apply, Representation.IndV.mk, TensorProduct.mk_apply]
    -- LHS: fwd (ind h₁ ⟦single h ⊗ a⟧) = fwd ⟦single (h h₁⁻¹) ⊗ a⟧
    rw [ind_mk_tmul, indEquivResFwd_mk_tmul, indEquivResFwd_mk_tmul]
    -- goal: A.ρ (e.symm (h h₁⁻¹))⁻¹ a = (res e.symm A).ρ h₁ (A.ρ (e.symm h)⁻¹ a)
    rw [Rep.coe_res_obj_ρ', MulEquiv.coe_toMonoidHom, ← mul_apply_eq_comp, ← map_mul]
    congr 2
    simp only [map_mul, map_inv, mul_inv_rev, inv_inv]

-- `indEquivRes` is a transparent wrapper: `Rep.mkIso` of `Representation.Equiv.mk` applied to the
-- linear equivalence `indEquivResLinearEquiv` (an iso relabel, no new data).  Tagging it
-- `implicit_reducible` removes the seam in its unfolding lemma `indEquivRes_hom_mk` below
-- outright: with the tag seamcheck reports that lemma OK, without it the lemma FAILs at
-- `.implicit` with load-bearing set exactly `[ContinuousCohomology.indEquivRes]`.  Written as a
-- standalone `attribute` line rather
-- than an `@[...]` on the `def` so that the declaration's signature stays byte-identical to the
-- port source.
attribute [implicit_reducible] indEquivRes

/-- **Generator formula for `indEquivRes.hom`.** The forward morphism of the
`ind ≅ res` isomorphism sends `IndV.mk e.toMonoidHom A.ρ h a` to `A.ρ (e.symm h)⁻¹ a`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (generator formula: ind_e A ≅ res_{e⁻¹} A)
theorem indEquivRes_hom_mk (h : H) (a : A) :
    (indEquivRes e A).hom.hom (Representation.IndV.mk e.toMonoidHom A.ρ h a)
      = A.ρ ((e.symm h)⁻¹) a := by
  simp only [indEquivRes]
  rw [Rep.mkIso_hom_hom_apply, Representation.Equiv.toLinearMap_mk', LinearEquiv.coe_toLinearMap,
    indEquivResLinearEquiv_apply, indEquivResFwd_mk]

end IndEquivRes

end ContinuousCohomology
