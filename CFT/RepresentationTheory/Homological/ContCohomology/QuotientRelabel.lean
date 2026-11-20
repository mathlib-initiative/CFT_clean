/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupIso


/-!
# Quotient-relabel infrastructure for a compatible pair `(e, φ)`

This module provides the two pieces of *infrastructure* that let a compatible
pair `(e, φ)` on the whole finite groups descend to a compatible pair on the
`U`-fixed layers, so the deflation/relabel naturality square can be *stated*
downstream (`profinite-cohom-18-5-2-1-2-1-2`).  There is **no** deflation
content here — only the descended group iso and coefficient iso.

## Setting

Finite groups `G₁ G₂`, `e : G₁ ≃* G₂`, `U₂ ⊴ G₂`, and the *pulled-back* normal
subgroup `U₁ := U₂.comap e.toMonoidHom` (so `U₁ = e⁻¹(U₂)` and `U₁.map e = U₂`).
Coefficients `A : Rep k G₁`, `B : Rep k G₂`, and a compatible coefficient
isomorphism `φ : Rep.res e.toMonoidHom B ≅ A`.

## Main definitions

* `ContinuousCohomology.quotRelabelEquiv e U₂ : G₁ ⧸ U₁ ≃* G₂ ⧸ U₂` — the
  descent of `e` to the quotients, `QuotientGroup.congr` along `e` using
  `U₁.map e = U₂`.
* `ContinuousCohomology.fixedRepCompatIso φ :
    Rep.res (quotRelabelEquiv e U₂).toMonoidHom (Rep.quotientToInvariants B U₂)
      ≅ Rep.quotientToInvariants A U₁`
  — the honest restriction of `φ` to the fixed submodules, identity on
  underlying vectors (given by `φ.hom` on vectors), a genuine iso with inverse
  from `φ.inv`.

## Faithfulness

`U₁` is *exactly* `U₂.comap e.toMonoidHom`; `quotRelabelEquiv` is the genuine
quotient descent (`quotRelabelEquiv e U₂ (mk g) = mk (e g)`); and
`fixedRepCompatIso φ` acts on underlying vectors as `φ.hom` (pinned by
`fixedRepCompatIso_hom_apply_coe`).  Both are `sorry`-free constructions.

## Reuse

`QuotientGroup.congr` (`Mathlib/GroupTheory/QuotientGroup/Defs.lean`),
`Subgroup.map_comap_eq_self_of_surjective` (`.../Subgroup/Ker.lean`),
`Rep.mkIso` / `Representation.Equiv.mk` (`.../RepresentationTheory/`), and the
Mathlib `Rep.quotientToInvariants`.  The construction mirrors
`TateCohomology.infTransCoeffIso` (the third-isomorphism coefficient iso).
-/

@[expose] public section

open CategoryTheory Rep Representation

namespace ContinuousCohomology

universe u

section CompatiblePairLayers

variable {k : Type u} [CommRing k]
variable {G₁ G₂ : Type u} [Group G₁] [Group G₂]
variable (e : G₁ ≃* G₂) (U₂ : Subgroup G₂) [U₂.Normal]

/-- **Quotient-relabeling group isomorphism** `ē : G₁ ⧸ e⁻¹(U₂) ≃* G₂ ⧸ U₂`, the
descent of `e` to the quotients (via `QuotientGroup.congr` along `e`, using
`(U₂.comap e).map e = U₂`). -/
-- blueprint.tex foundations:conj (Prop. 1.18) — quotient descent of a group iso
@[implicit_reducible]
noncomputable def quotRelabelEquiv :
    G₁ ⧸ (U₂.comap e.toMonoidHom) ≃* G₂ ⧸ U₂ :=
  QuotientGroup.congr (U₂.comap e.toMonoidHom) U₂ e
    (Subgroup.map_comap_eq_self_of_surjective e.surjective U₂)

@[simp]
theorem quotRelabelEquiv_mk (g : G₁) :
    quotRelabelEquiv e U₂ (QuotientGroup.mk g) = QuotientGroup.mk (e g) :=
  rfl

@[simp]
theorem quotRelabelEquiv_toMonoidHom_apply (g : G₁) :
    (quotRelabelEquiv e U₂).toMonoidHom (QuotientGroup.mk g) = QuotientGroup.mk (e g) :=
  rfl

section Coeff

variable {A : Rep k G₁} {B : Rep k G₂} (φ : Rep.res e.toMonoidHom B ≅ A)

omit [U₂.Normal] in
/-- Forward invariance: if `x ∈ B^{U₂}` then `φ.hom x ∈ A^{U₁}` (`U₁ = e⁻¹(U₂)`). -/
theorem fixedRepCompat_memFwd
    (x : invariants (B.ρ.comp U₂.subtype)) :
    φ.hom.hom x.val ∈ invariants (A.ρ.comp (U₂.comap e.toMonoidHom).subtype) := by
  intro u
  -- `e u ∈ U₂`, so `x` is fixed by `e u`.
  have hx : B.ρ (e u.val) x.val = x.val := x.property ⟨e u.val, u.property⟩
  have hc := Rep.hom_comm_apply φ.hom u.val x.val
  -- hc : φ.hom.hom ((res e B).ρ u x.1) = A.ρ u (φ.hom.hom x.1)
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype,
    MulEquiv.coe_toMonoidHom] at *
  rw [← hc, hx]

omit [U₂.Normal] in
/-- Backward invariance: if `y ∈ A^{U₁}` then `φ.inv y ∈ B^{U₂}`. -/
theorem fixedRepCompat_memBwd
    (y : invariants (A.ρ.comp (U₂.comap e.toMonoidHom).subtype)) :
    φ.inv.hom y.val ∈ invariants (B.ρ.comp U₂.subtype) := by
  intro v
  -- pick the `e`-preimage `u := e⁻¹ v ∈ U₁`.
  have hev : e (e.symm v.val) = v.val := by simp
  have huU : e.symm v.val ∈ U₂.comap e.toMonoidHom := by
    simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, hev]; exact v.property
  have hy : A.ρ (e.symm v.val) y.val = y.val := y.property ⟨e.symm v.val, huU⟩
  have hc := Rep.hom_comm_apply φ.inv (e.symm v.val) y.val
  -- hc : φ.inv.hom (A.ρ (e⁻¹ v) y.1) = (res e B).ρ (e⁻¹ v) (φ.inv.hom y.1)
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype,
    MulEquiv.coe_toMonoidHom] at *
  rw [← hev, ← hc, hy]

/-- The coefficient linear identification `B^{U₂} ≃ₗ A^{U₁}` (`U₁ = e⁻¹(U₂)`),
given on underlying vectors by `φ.hom` (inverse by `φ.inv`). -/
noncomputable def fixedRepCompatLinearEquiv :
    invariants (B.ρ.comp U₂.subtype) ≃ₗ[k]
      invariants (A.ρ.comp (U₂.comap e.toMonoidHom).subtype) where
  toFun x := ⟨φ.hom.hom x.val, fixedRepCompat_memFwd e U₂ φ x⟩
  map_add' x y := Subtype.ext (map_add φ.hom.hom x.val y.val)
  map_smul' c x := Subtype.ext (map_smul φ.hom.hom c x.val)
  invFun y := ⟨φ.inv.hom y.val, fixedRepCompat_memBwd e U₂ φ y⟩
  left_inv x := Subtype.ext (by
    have h := ConcreteCategory.congr_hom φ.hom_inv_id x.val
    simpa only [Rep.hom_comp, Rep.hom_id, Representation.IntertwiningMap.comp_apply,
      Representation.IntertwiningMap.id_apply] using h)
  right_inv y := Subtype.ext (by
    have h := ConcreteCategory.congr_hom φ.inv_hom_id y.val
    simpa only [Rep.hom_comp, Rep.hom_id, Representation.IntertwiningMap.comp_apply,
      Representation.IntertwiningMap.id_apply] using h)

omit [U₂.Normal] in
@[simp]
theorem fixedRepCompatLinearEquiv_apply_coe (x : invariants (B.ρ.comp U₂.subtype)) :
    ((fixedRepCompatLinearEquiv e U₂ φ x :
        invariants (A.ρ.comp (U₂.comap e.toMonoidHom).subtype)) : A)
      = φ.hom.hom x.val :=
  rfl

/-- **The induced fixed-submodule coefficient isomorphism** for a compatible
pair `(e, φ)`:
`res ē (B^{U₂}) ≅ A^{U₁}` (with `ē = quotRelabelEquiv e U₂`, `U₁ = e⁻¹(U₂)`).
Its underlying linear map is `φ.hom` restricted/corestricted between the `U₂`-
and `U₁`-invariant submodules. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — descent of the coefficient iso to layers
noncomputable def fixedRepCompatIso :
    Rep.res (quotRelabelEquiv e U₂).toMonoidHom (Rep.quotientToInvariants B U₂) ≅
      Rep.quotientToInvariants A (U₂.comap e.toMonoidHom) :=
  Rep.mkIso <| Representation.Equiv.mk (fixedRepCompatLinearEquiv e U₂ φ) <| by
    intro g
    refine QuotientGroup.induction_on g fun a => ?_
    ext x
    have hc := Rep.hom_comm_apply φ.hom a x.val
    simp only [LinearMap.comp_apply, fixedRepCompatLinearEquiv,
      Rep.res_obj_ρ, MonoidHom.comp_apply,
      quotRelabelEquiv_toMonoidHom_apply,
      Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
      LinearMap.coe_restrict_apply]
    -- both sides reduce to `φ.hom.hom (B.ρ (e a) x.1)` vs `A.ρ a (φ.hom.hom x.1)`
    exact hc

/-- Carrier lemma pinning `(fixedRepCompatIso φ).hom` on underlying vectors to
`φ.hom`, so downstream `Rep.hom_ext; ext; rfl`-style chases close. -/
@[simp]
theorem fixedRepCompatIso_hom_apply_coe (x : invariants (B.ρ.comp U₂.subtype)) :
    (((fixedRepCompatIso e U₂ φ).hom.hom x :
        invariants (A.ρ.comp (U₂.comap e.toMonoidHom).subtype)) : A)
      = φ.hom.hom x.val :=
  rfl

/-- Carrier lemma pinning `(fixedRepCompatIso φ).inv` on underlying vectors to
`φ.inv`, the `.inv` twin of `fixedRepCompatIso_hom_apply_coe`. -/
@[simp]
theorem fixedRepCompatIso_inv_apply_coe
    (y : invariants (A.ρ.comp (U₂.comap e.toMonoidHom).subtype)) :
    (((fixedRepCompatIso e U₂ φ).inv.hom y : invariants (B.ρ.comp U₂.subtype)) : B)
      = φ.inv.hom y.val :=
  rfl

end Coeff

end CompatiblePairLayers

end ContinuousCohomology
