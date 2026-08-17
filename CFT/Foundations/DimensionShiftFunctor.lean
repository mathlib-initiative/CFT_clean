/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.DimensionShift

/-!
# The positive dimension-shift functor

This module packages the object map `shiftUp` and morphism map `shiftUpMap`
(defined in `CFT.Foundations.DimensionShift`) as a genuine functor
`shiftUpFunctor : Rep k G ⥤ Rep k G`, together with the functor laws
`shiftUpMap_id` / `shiftUpMap_comp`.

It is deliberately kept in a small leaf module that *imports* `DimensionShift`
(rather than being appended to `DimensionShift.lean`) so that adding it does not
invalidate the heavily-depended-upon `DimensionShift` olean and force a
recompile of its ~25 downstream dependents; only this leaf module needs to
compile. The mathematical content is unchanged: `shiftUpFunctor.obj = shiftUp`
and `shiftUpFunctor.map = shiftUpMap` definitionally.
-/

open CategoryTheory CategoryTheory.Limits

namespace CFT.Foundations

variable {k G : Type*} [CommRing k] [Group G]

set_option backward.isDefEq.respectTransparency false in
/-- `shiftUpMap` preserves identities. -/
-- blueprint.tex foundations:dim-shift (Prop.)
@[simp] theorem shiftUpMap_id (A : Rep k G) :
    shiftUpMap (𝟙 A) = 𝟙 (shiftUp A) := by
  apply (cancel_epi (cokernel.π (shiftUpHom A))).1
  have h : indMap (𝟙 A) = 𝟙 (ind A) := by
    apply Rep.hom_ext; ext x; funext τ; simp
  rw [cokernelπ_shiftUpMap, h, Category.id_comp]
  exact (Category.comp_id _).symm

set_option backward.isDefEq.respectTransparency false in
/-- `shiftUpMap` preserves composition. -/
-- blueprint.tex foundations:dim-shift (Prop.)
@[simp] theorem shiftUpMap_comp {A B C : Rep k G} (f : A ⟶ B) (g : B ⟶ C) :
    shiftUpMap (f ≫ g) = shiftUpMap f ≫ shiftUpMap g := by
  apply (cancel_epi (cokernel.π (shiftUpHom A))).1
  have h : indMap (f ≫ g) = indMap f ≫ indMap g := by
    apply Rep.hom_ext; ext x; funext τ; simp
  rw [cokernelπ_shiftUpMap, h, Category.assoc, cokernelπ_shiftUpMap_assoc,
    cokernelπ_shiftUpMap]

/-- **The positive dimension-shift functor** `A ↦ shiftUp A = coker(A ↪ Ind_G A)`
on `Rep k G`, packaging `shiftUp` on objects and `shiftUpMap` on morphisms. This
lets `A ↦ shiftUp A` participate as a functor in downstream natural
transformations (e.g. whiskering inflation/connecting maps against `shiftUp`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); foundations:dim-shift (Prop.)
noncomputable def shiftUpFunctor : Rep k G ⥤ Rep k G where
  obj A := shiftUp A
  map f := shiftUpMap f
  map_id A := shiftUpMap_id A
  map_comp f g := shiftUpMap_comp f g

@[simp]
lemma shiftUpFunctor_obj (A : Rep k G) :
    (shiftUpFunctor (k := k) (G := G)).obj A = shiftUp A := rfl

@[simp]
lemma shiftUpFunctor_map {A B : Rep k G} (f : A ⟶ B) :
    (shiftUpFunctor (k := k) (G := G)).map f = shiftUpMap f := rfl

end CFT.Foundations
