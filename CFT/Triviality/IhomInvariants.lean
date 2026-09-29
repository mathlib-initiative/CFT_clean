/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RepresentationTheory.Invariants

/-!
# Triviality: `H⁰(G, Hom(A, B)) ≅ (A ⟶ B)` and post-composition compatibility

This module provides the invariants/`H⁰`–vs–`Hom` identification that Step 2 of the
blueprint proof of `\label{triviality:two-degree}` needs, together with the
compatibility of that identification with post-composition.

For `A B : Rep k G`, the internal hom `(Rep.ihom A).obj B` is the representation
`Homₖ(A, B)` with action `g • x = B.ρ g ∘ₗ x ∘ₗ A.ρ g⁻¹` (see
`Rep.ihom_obj_ρ_apply`). Its `G`-invariants are exactly the intertwining maps
`A.ρ.IntertwiningMap B.ρ`, i.e. the morphisms `A ⟶ B`. Mathlib packages this as
`Representation.linHom.invariantsEquivRepHom`, since `((Rep.ihom A).obj B).ρ` is
definitionally `Representation.linHom A.ρ B.ρ`.

## Main declarations

* `CFT.Triviality.ihomInvariantsEquiv A B : (A ⟶ B) ≃ₗ[k] ((Rep.ihom A).obj B).ρ.invariants`.
* `CFT.Triviality.ihomInvariantsEquiv_naturality` : the invariants functor applied to
  `(Rep.ihom A).map g` is post-composition `s ↦ s ≫ g` under `ihomInvariantsEquiv`.
-/

open CategoryTheory Representation

namespace CFT.Triviality

universe u v w

variable {k : Type u} [CommRing k] {G : Type v} [Group G]

/-- The natural identification of `G`-maps `A ⟶ B` with the `G`-invariants of the
internal hom `Hom(A, B) = (Rep.ihom A).obj B`. An invariant of the internal hom is a
linear map `x : A.V →ₗ[k] B.V` with `B.ρ g ∘ₗ x ∘ₗ A.ρ g⁻¹ = x` for all `g`
(`Rep.ihom_obj_ρ_apply`), i.e. an intertwining map, i.e. a morphism `A ⟶ B`. Built as
the inverse of `Representation.linHom.invariantsEquivRepHom`, using that
`((Rep.ihom A).obj B).ρ` is definitionally `Representation.linHom A.ρ B.ρ`. -/
-- blueprint.tex triviality:two-degree (Step 2, H⁰(Hom(A,-)) = Hom identification)
noncomputable def ihomInvariantsEquiv (A B : Rep.{w} k G) :
    (A ⟶ B) ≃ₗ[k] ((Rep.ihom A).obj B).ρ.invariants :=
  (Representation.linHom.invariantsEquivRepHom A B).symm

-- Transparent wrapper: the `symm` of Mathlib's `invariantsEquivRepHom`, no data of
-- its own (the attribute is written here rather than on the declaration to keep the
-- ported signature byte-identical to the source).
attribute [implicit_reducible] ihomInvariantsEquiv

@[simp] theorem ihomInvariantsEquiv_apply_coe (A B : Rep.{w} k G) (s : A ⟶ B) :
    (ihomInvariantsEquiv A B s).val = s.hom.toLinearMap :=
  rfl

/-- Post-composition compatibility (naturality in the target): for `g : B ⟶ C`, applying
the invariants functor to `(Rep.ihom A).map g` corresponds, under `ihomInvariantsEquiv`,
to post-composition `s ↦ s ≫ g`. -/
-- blueprint.tex triviality:two-degree (Step 2, H⁰(Hom(A,-)) = Hom identification)
theorem ihomInvariantsEquiv_naturality (A : Rep.{w} k G) {B C : Rep.{w} k G} (g : B ⟶ C)
    (s : A ⟶ B) :
    ((Rep.invariantsFunctor k G).map ((Rep.ihom A).map g)).hom (ihomInvariantsEquiv A B s)
      = ihomInvariantsEquiv A C (s ≫ g) := by
  apply Subtype.ext
  rfl

end CFT.Triviality
