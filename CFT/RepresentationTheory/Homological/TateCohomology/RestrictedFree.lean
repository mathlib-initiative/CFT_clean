/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.RepresentationTheory.Rep.Res
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Equiv
public import Mathlib.GroupTheory.Coset.Basic

/-!
# Foundations: the restricted `G`-free representation is a free `k[H]`-module

For a subgroup `H ⊆ G` and an index type `α`, the degree-`n` term of the bar/free
resolution of the trivial `G`-module is `Rep.free k G α`, whose underlying module is
`α →₀ (G →₀ k)` and whose `G`-action is the (pointwise) left regular action.

When we *restrict* the group along `H.subtype`, the object
`Rep.res H.subtype (Rep.free k G α)` is `Representation.free k G α` with `ρ` restricted
to `H`. This is **not** of the form `Representation.free k H β`, so neither `Rep.freeLift`
nor the `k[G]`-basis `Rep.freeAsModuleBasis` applies to it. This file supplies the missing
tool: a choice of right-coset section `rep : Quotient (rightRel H) → G` presents

  `Rep.res H.subtype (Rep.free k G α) ≅ Rep.free k H (α × Quotient (rightRel H))`,

i.e. `k[G] ≅ ⊕_{H\G} k[H]` as `k[H]`-modules, tensored with the `α`-index. Concretely,
every `g : G` factors uniquely as `g = h · rep ⟦g⟧` with `h ∈ H`; this is the basis change.

From the iso we derive, for any `B : Rep k H`, the `freeLift`-style universal map
`resFreeLift` out of the restricted free module, together with its defining computation on
the `k[H]`-basis elements `single a (MonoidAlgebra.single (rep q) 1)` and an extensionality lemma
`res_free_ext`.

-- blueprint.tex foundations:cor (remark: independence of the choice of coset representatives)

## Reuse

* `Rep.free`, `Rep.res`, `Rep.freeLift`, `Rep.mkIso` (Mathlib RepresentationTheory).
* `Representation.free`, `Representation.free_single_single`, `Representation.freeLift`
  (Mathlib `RepresentationTheory/Basic.lean`, `Equiv.lean`).
* `Finsupp.curryLinearEquiv`, `Finsupp.domLCongr` and `QuotientGroup.rightRel`.
-/

@[expose] public section

open CategoryTheory QuotientGroup Finsupp

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

section

variable (H : Subgroup G)
  (rep : Quotient (QuotientGroup.rightRel H) → G)
  (hrep : ∀ q, Quotient.mk _ (rep q) = q)

include hrep

/-- Every `g : G` differs from the chosen representative of its right coset `⟦g⟧` by an
element of `H`: `g * (rep ⟦g⟧)⁻¹ ∈ H`. -/
theorem resFree_mem (g : G) : g * (rep (Quotient.mk _ g))⁻¹ ∈ H := by
  have h : Quotient.mk (QuotientGroup.rightRel H) (rep (Quotient.mk _ g))
      = Quotient.mk _ g := hrep _
  exact QuotientGroup.rightRel_apply.mp (Quotient.exact h)

/-- The section-dependent bijection `G ≃ (H\G) × H` sending `g ↦ (⟦g⟧, g · (rep ⟦g⟧)⁻¹)`
with inverse `(q, h) ↦ h · rep q`. This is `k[G] ≅ ⊕_{H\G} k[H]` on the level of indexing
types. -/
def resFreeIndexEquiv : G ≃ Quotient (QuotientGroup.rightRel H) × H where
  toFun g := (Quotient.mk _ g, ⟨g * (rep (Quotient.mk _ g))⁻¹, resFree_mem H rep hrep g⟩)
  invFun p := (p.2 : G) * rep p.1
  left_inv g := by simp [mul_assoc]
  right_inv := by
    rintro ⟨q, h⟩
    have hq : Quotient.mk (QuotientGroup.rightRel H) ((h : G) * rep q) = q := by
      have hrel : Quotient.mk (QuotientGroup.rightRel H) ((h : G) * rep q)
          = Quotient.mk _ (rep q) :=
        Quotient.sound (QuotientGroup.rightRel_apply.mpr (by
          have hcalc : (rep q) * ((h : G) * rep q)⁻¹ = (h : G)⁻¹ := by
            rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
          rw [hcalc]; exact H.inv_mem h.property))
      rw [hrel, hrep q]
    refine Prod.ext hq ?_
    apply Subtype.ext
    simp only [hq]
    rw [mul_assoc, mul_inv_cancel, mul_one]

@[simp] lemma resFreeIndexEquiv_symm_apply
    (p : Quotient (QuotientGroup.rightRel H) × H) :
    (resFreeIndexEquiv H rep hrep).symm p = (p.2 : G) * rep p.1 := rfl

lemma resFreeIndexEquiv_apply (g : G) :
    resFreeIndexEquiv H rep hrep g
      = (Quotient.mk _ g, ⟨g * (rep (Quotient.mk _ g))⁻¹, resFree_mem H rep hrep g⟩) := rfl

variable (k)
variable (α : Type u)

/-- The `k`-linear reindexing bijection `(α × G) ≃ ((α × H\G) × H)` underlying the coset
decomposition, built from `resFreeIndexEquiv`. -/
def resFreeProdEquiv :
    (α × G) ≃ ((α × Quotient (QuotientGroup.rightRel H)) × H) :=
  ((Equiv.refl α).prodCongr (resFreeIndexEquiv H rep hrep)).trans
    (Equiv.prodAssoc α (Quotient (QuotientGroup.rightRel H)) H).symm

lemma resFreeProdEquiv_apply (a : α) (g : G) :
    resFreeProdEquiv H rep hrep α (a, g)
      = ((a, Quotient.mk _ g), ⟨g * (rep (Quotient.mk _ g))⁻¹, resFree_mem H rep hrep g⟩) := rfl

/-- The underlying `k`-linear equivalence of the coset presentation:
`(α →₀ k[G]) ≃ₗ[k] ((α × H\G) →₀ k[H])`. -/
noncomputable def resFreeLinearEquiv :
    (α →₀ MonoidAlgebra k G) ≃ₗ[k]
      (α × Quotient (QuotientGroup.rightRel H)) →₀ MonoidAlgebra k H :=
  (Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv k)).trans
    (((Finsupp.curryLinearEquiv k).symm.trans
      ((Finsupp.domLCongr (resFreeProdEquiv H rep hrep α)).trans
        (Finsupp.curryLinearEquiv k))).trans
      (Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv k).symm))

@[simp] lemma resFreeLinearEquiv_single_single (a : α) (g : G) (r : k) :
    resFreeLinearEquiv k H rep hrep α (single a (MonoidAlgebra.single g r))
      = single (a, Quotient.mk _ g)
          (MonoidAlgebra.single ⟨g * (rep (Quotient.mk _ g))⁻¹, resFree_mem H rep hrep g⟩ r) := by
  simp only [resFreeLinearEquiv, LinearEquiv.trans_apply,
    Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single,
      MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single]
  rw [show (Finsupp.curryLinearEquiv k).symm (single a (single g r))
        = single (a, g) r from by
      rw [← Finsupp.uncurry_single]; rfl]
  rw [Finsupp.domLCongr_single]
  rw [show resFreeProdEquiv H rep hrep α (a, g)
        = ((a, Quotient.mk _ g),
            ⟨g * (rep (Quotient.mk _ g))⁻¹, resFree_mem H rep hrep g⟩) from rfl]
  rw [show (Finsupp.curryLinearEquiv k)
        (single ((a, Quotient.mk _ g),
          (⟨g * (rep (Quotient.mk _ g))⁻¹, resFree_mem H rep hrep g⟩ : H)) r)
        = single (a, Quotient.mk _ g)
            (single ⟨g * (rep (Quotient.mk _ g))⁻¹, resFree_mem H rep hrep g⟩ r) from by
      change Finsupp.curry _ = _; rw [Finsupp.curry_single]]
  rw [Finsupp.mapRange_single]
  rfl

omit hrep in
/-- Action of the restricted `G`-free representation on a basis element (left regular,
restricted to `H`). -/
lemma res_free_rho_single (h : H) (a : α) (g : G) (r : k) :
    (Rep.res H.subtype (Rep.free k G α)).ρ h (single a (MonoidAlgebra.single g r))
      = single a (MonoidAlgebra.single ((h : G) * g) r) := by
  simp

/-- The `k[H]`-equivariance of the coset presentation `resFreeLinearEquiv`:
it intertwines the restricted `G`-action with the free `H`-action. -/
lemma resFreeLinearEquiv_comm (h : H) :
    (resFreeLinearEquiv k H rep hrep α).toLinearMap ∘ₗ
        (Rep.res H.subtype (Rep.free k G α)).ρ h
      = (Representation.free k H (α × Quotient (QuotientGroup.rightRel H))) h ∘ₗ
        (resFreeLinearEquiv k H rep hrep α).toLinearMap := by
  refine Finsupp.lhom_ext' fun a => MonoidAlgebra.lhom_ext' fun g => LinearMap.ext_ring ?_
  change (resFreeLinearEquiv k H rep hrep α)
        ((Rep.res H.subtype (Rep.free k G α)).ρ h (single a (MonoidAlgebra.single g 1)))
      = (Representation.free k H (α × Quotient (QuotientGroup.rightRel H))) h
          ((resFreeLinearEquiv k H rep hrep α) (single a (MonoidAlgebra.single g 1)))
  rw [res_free_rho_single, resFreeLinearEquiv_single_single,
    resFreeLinearEquiv_single_single, Representation.free_single_single]
  -- both sides are `single (a, •) (single ⟨•⟩ r)`; reconcile via `⟦h*g⟧ = ⟦g⟧`.
  have hgq : Quotient.mk (QuotientGroup.rightRel H) ((h : G) * g)
      = Quotient.mk _ g :=
    Quotient.sound (QuotientGroup.rightRel_apply.mpr (by
      have hcalc : g * ((h : G) * g)⁻¹ = (h : G)⁻¹ := by
        rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [hcalc]; exact H.inv_mem h.property))
  have hx : (⟨(h : G) * g * (rep (Quotient.mk _ ((h : G) * g)))⁻¹,
          resFree_mem H rep hrep ((h : G) * g)⟩ : H)
      = h * ⟨g * (rep (Quotient.mk _ g))⁻¹, resFree_mem H rep hrep g⟩ := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, hgq, mul_assoc]
  rw [hx, hgq]

variable {B : Rep k H}

/-- The section-dependent representation isomorphism presenting the restricted `G`-free
module as a free `k[H]`-module: `k[G] ≅ ⊕_{H\G} k[H]` (tensored with `α`).

-- blueprint.tex foundations:cor (remark: independence of the choice of coset representatives) -/
noncomputable def resFreeIso :
    Rep.res H.subtype (Rep.free k G α)
      ≅ Rep.free k H (α × Quotient (QuotientGroup.rightRel H)) :=
  Rep.mkIso
    (Representation.Equiv.mk (resFreeLinearEquiv k H rep hrep α)
      (fun h => resFreeLinearEquiv_comm k H rep hrep α h))

/-- The defining computation: `resFreeIso.hom` sends the `k[H]`-basis element
`single a (MonoidAlgebra.single (rep q) 1)` of the restricted free module to the free
`k[H]`-generator
`single (a, q) (MonoidAlgebra.single 1 1)`. -/
@[simp] lemma resFreeIso_hom_single (a : α) (q : Quotient (QuotientGroup.rightRel H)) :
    (resFreeIso k H rep hrep α).hom.hom (single a (MonoidAlgebra.single (rep q) 1))
      = single (a, q) (MonoidAlgebra.single 1 1) := by
  change (resFreeLinearEquiv k H rep hrep α) (single a (MonoidAlgebra.single (rep q) 1)) = _
  rw [resFreeLinearEquiv_single_single]
  have hqq : Quotient.mk (QuotientGroup.rightRel H) (rep q) = q := hrep q
  have hx : (⟨rep q * (rep (Quotient.mk _ (rep q)))⁻¹, resFree_mem H rep hrep (rep q)⟩ : H)
      = 1 := by
    apply Subtype.ext
    simp only [Subgroup.coe_one, hqq, mul_inv_cancel]
  rw [hx, hqq]

/-- `freeLift`-style universal map out of the restricted `G`-free module: given
`f : α × (H\G) → B`, the `k[H]`-linear morphism
`Rep.res H.subtype (Rep.free k G α) ⟶ B` obtained by transporting `Rep.freeLift` along
`resFreeIso`. Its value on `single a (MonoidAlgebra.single (rep q) 1)` is `f (a, q)`. -/
noncomputable def resFreeLift
    (f : α × Quotient (QuotientGroup.rightRel H) → B) :
    Rep.res H.subtype (Rep.free k G α) ⟶ B :=
  (resFreeIso k H rep hrep α).hom ≫ Rep.freeLift k H B f

@[simp] lemma resFreeLift_hom_single
    (f : α × Quotient (QuotientGroup.rightRel H) → B)
    (a : α) (q : Quotient (QuotientGroup.rightRel H)) :
    (resFreeLift k H rep hrep α f).hom (single a (MonoidAlgebra.single (rep q) 1)) = f (a, q) := by
  change (Rep.freeLift k H B f).hom
      ((resFreeIso k H rep hrep α).hom.hom (single a (MonoidAlgebra.single (rep q) 1))) = f (a, q)
  rw [resFreeIso_hom_single]
  simp

/-- Extensionality for morphisms out of the restricted `G`-free module: two `k[H]`-linear
maps that agree on the coset-basis elements `single a (MonoidAlgebra.single (rep q) 1)` are equal.
-/
lemma res_free_ext {f g : Rep.res H.subtype (Rep.free k G α) ⟶ B}
    (h : ∀ (a : α) (q : Quotient (QuotientGroup.rightRel H)),
      f.hom (single a (MonoidAlgebra.single (rep q) 1)) = g.hom (single a (MonoidAlgebra.single
        (rep q) 1))) :
    f = g := by
  have hcomp : (resFreeIso k H rep hrep α).inv ≫ f = (resFreeIso k H rep hrep α).inv ≫ g := by
    apply Rep.free_ext k H B
    intro i
    obtain ⟨a, q⟩ := i
    change f.hom ((resFreeIso k H rep hrep α).inv.hom (single (a, q) (MonoidAlgebra.single 1 1)))
      = g.hom ((resFreeIso k H rep hrep α).inv.hom (single (a, q) (MonoidAlgebra.single 1 1)))
    have hinv : (resFreeIso k H rep hrep α).inv.hom (single (a, q) (MonoidAlgebra.single 1 1))
        = single a (MonoidAlgebra.single (rep q) 1) := by
      rw [← resFreeIso_hom_single k H rep hrep α a q]
      simp
    rw [hinv]; exact h a q
  have := congrArg (fun t => (resFreeIso k H rep hrep α).hom ≫ t) hcomp
  simpa using this

end

end TateCohomology

-- Port note (task port-foundations-p15-payload, PORT_STANDARD.md §3 rules 2-3): transparency
-- tag(s) for the transparent wrapper definition(s) named below.  Written as separate
-- `attribute` commands so the declaration signatures stay byte-identical to `port-source`
-- (rule 5, `sigdiff`).  Why each is a wrapper: see dashboard/definitions/<name>.json.
attribute [implicit_reducible] TateCohomology.resFreeIndexEquiv
attribute [implicit_reducible] TateCohomology.resFreeProdEquiv
attribute [implicit_reducible] TateCohomology.resFreeLinearEquiv
attribute [implicit_reducible] TateCohomology.resFreeIso
attribute [implicit_reducible] TateCohomology.resFreeLift
