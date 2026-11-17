/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.DimensionShift


/-!
# The positive dimension-shift functor

This module packages the object map `shiftUp` and morphism map `shiftUpMap` (defined in
`TateCohomology.DimensionShift`) as a functor `shiftUpFunctor : Rep k G ⥤ Rep k G`.

The functor laws come from a generic construction, set up as in kbuzzard's `up`: the pointwise
cokernel `cokerFunctor α` of a natural transformation `α : 𝟭 C ⟶ I`
(`@[simps, implicit_reducible]`), applied to the constant inclusion `shiftUpι : 𝟭 ⟶ indFunctor`.
`cokerFunctor shiftUpι` is definitionally `shiftUpFunctor` (`cokerFunctor_shiftUpι`).  The base
change `cokerFunctorChange` of a cokernel functor along a cokernel-preserving functor is what
`InflationRestrictionGroupChange.lean` uses for the change of group of `shiftUp`.

It is kept in a small leaf module that imports `DimensionShift` (rather than being appended to
`DimensionShift.lean`) so that it does not invalidate the heavily-depended-upon
`DimensionShift` olean.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace TateCohomology

section CokerFunctor

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroMorphisms C] [HasZeroMorphisms D] [HasCokernels C] [HasCokernels D]

/-- The pointwise cokernel `X ↦ coker (α.app X)` of a natural transformation
`α : 𝟭 C ⟶ I`, as a functor `C ⥤ C` (the shape of kbuzzard's `up`).  With
`α = shiftUpι` it is `shiftUpFunctor`. -/
@[simps, implicit_reducible]
noncomputable def cokerFunctor {I : C ⥤ C} (α : 𝟭 C ⟶ I) : C ⥤ C where
  obj X := cokernel (α.app X)
  map {X Y} f := cokernel.map (α.app X) (α.app Y) f (I.map f) (α.naturality f)
  map_id X := by ext; simp
  map_comp f g := by ext; simp

omit [HasCokernels D] in
/-- A functor preserving cokernels sends cokernel projections to epimorphisms. -/
lemma epi_map_cokernel_π (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesColimitsOfShape WalkingParallelPair F] {X Y : C} (f : X ⟶ Y) :
    Epi (F.map (cokernel.π f)) := by
  have h := PreservesCokernel.π_iso_hom F f
  rw [← Iso.eq_comp_inv] at h
  rw [h]
  infer_instance

section Change

variable (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesColimitsOfShape WalkingParallelPair F]
  {I : C ⥤ C} {J : D ⥤ D} (α : 𝟭 C ⟶ I) (β : 𝟭 D ⟶ J) (θ : I ⋙ F ⟶ F ⋙ J)
  (hθ : ∀ X, F.map (α.app X) ≫ θ.app X = β.app (F.obj X))

/-- The component of `cokerFunctorChange` at `X`: the preservation iso
`F (coker αX) ≅ coker (F αX)` followed by `cokernel.map` along `(𝟙, θ.app X)`. -/
@[implicit_reducible]
noncomputable def cokerFunctorChangeApp (X : C) :
    F.obj (cokernel (α.app X)) ⟶ cokernel (β.app (F.obj X)) :=
  (PreservesCokernel.iso F (α.app X)).hom ≫
    cokernel.map (F.map (α.app X)) (β.app (F.obj X)) (𝟙 _) (θ.app X)
      (by rw [Category.id_comp]; exact (hθ X).symm)

/-- The defining property of `cokerFunctorChangeApp`: it is induced by `θ` on the
cokernel projections. -/
@[reassoc]
lemma map_cokernelπ_cokerFunctorChangeApp (X : C) :
    F.map (cokernel.π (α.app X)) ≫ cokerFunctorChangeApp F α β θ hθ X
      = θ.app X ≫ cokernel.π (β.app (F.obj X)) := by
  simp [cokerFunctorChangeApp, cokernel.map]

/-- **Base change of cokernel functors.**  For a cokernel-preserving `F : C ⥤ D` and
`θ : I ⋙ F ⟶ F ⋙ J` compatible with the units, the induced natural transformation
`cokerFunctor α ⋙ F ⟶ F ⋙ cokerFunctor β`. -/
@[implicit_reducible]
noncomputable def cokerFunctorChange : cokerFunctor α ⋙ F ⟶ F ⋙ cokerFunctor β where
  app X := cokerFunctorChangeApp F α β θ hθ X
  naturality X Y f := by
    have := epi_map_cokernel_π F (α.app X)
    change F.map ((cokerFunctor α).map f) ≫ cokerFunctorChangeApp F α β θ hθ Y
      = cokerFunctorChangeApp F α β θ hθ X ≫ (cokerFunctor β).map (F.map f)
    rw [← cancel_epi (F.map (cokernel.π (α.app X))), ← F.map_comp_assoc]
    simp only [cokerFunctor_map, cokernel.map, cokernel.π_desc]
    rw [F.map_comp_assoc, map_cokernelπ_cokerFunctorChangeApp]
    refine (θ.naturality_assoc f _).trans ?_
    refine Eq.trans ?_ (map_cokernelπ_cokerFunctorChangeApp_assoc F α β θ hθ X _).symm
    simp

/-- The defining property of `cokerFunctorChange`. -/
@[reassoc]
lemma map_cokernelπ_cokerFunctorChange_app (X : C) :
    F.map (cokernel.π (α.app X)) ≫ (cokerFunctorChange F α β θ hθ).app X
      = θ.app X ≫ cokernel.π (β.app (F.obj X)) :=
  map_cokernelπ_cokerFunctorChangeApp F α β θ hθ X

end Change

end CokerFunctor

section ShiftUp

variable {k G : Type*} [CommRing k] [Group G]

/-- The constant inclusion `A ↪ Ind_G(A)` (`shiftUpHom`) as a natural transformation
`𝟭 ⟶ indFunctor`; its naturality is `shiftUpHom_naturality`. -/
-- blueprint.tex foundations:dim-shift (Prop.)
noncomputable def shiftUpι : 𝟭 (Rep k G) ⟶ indFunctor where
  app A := shiftUpHom A
  naturality _ _ f := (shiftUpHom_naturality f).symm

/-- `shiftUpMap` preserves identities: the identity law of `cokerFunctor shiftUpι`. -/
-- blueprint.tex foundations:dim-shift (Prop.)
@[simp] theorem shiftUpMap_id (A : Rep k G) :
    shiftUpMap (𝟙 A) = 𝟙 (shiftUp A) :=
  (cokerFunctor (shiftUpι (k := k) (G := G))).map_id A

/-- `shiftUpMap` preserves composition: the composition law of `cokerFunctor shiftUpι`. -/
-- blueprint.tex foundations:dim-shift (Prop.)
@[simp] theorem shiftUpMap_comp {A B C : Rep k G} (f : A ⟶ B) (g : B ⟶ C) :
    shiftUpMap (f ≫ g) = shiftUpMap f ≫ shiftUpMap g :=
  (cokerFunctor (shiftUpι (k := k) (G := G))).map_comp f g

/-- **The positive dimension-shift functor** `A ↦ shiftUp A = coker(A ↪ Ind_G A)`
on `Rep k G`, packaging `shiftUp` on objects and `shiftUpMap` on morphisms. This
lets `A ↦ shiftUp A` participate as a functor in downstream natural
transformations (e.g. whiskering inflation/connecting maps against `shiftUp`).
It is definitionally `cokerFunctor shiftUpι` (`cokerFunctor_shiftUpι`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); foundations:dim-shift (Prop.)
noncomputable def shiftUpFunctor : Rep k G ⥤ Rep k G where
  obj A := shiftUp A
  map f := shiftUpMap f
  map_id A := shiftUpMap_id A
  map_comp f g := shiftUpMap_comp f g

-- Transparent wrapper (PORT_STANDARD.md §5): a functor record whose two fields are the
-- already-defined `shiftUp` / `shiftUpMap` (it is `cokerFunctor shiftUpι`, itself tagged).
-- Tagged so that downstream naturality proofs (`TateCohomology.InflationRestriction`) need not
-- unfold it at default transparency. Kept as a separate `attribute` command so the declaration
-- text stays byte-identical for the gate's signature diff.
attribute [implicit_reducible] shiftUpFunctor

@[simp]
lemma shiftUpFunctor_obj (A : Rep k G) :
    (shiftUpFunctor (k := k) (G := G)).obj A = shiftUp A := rfl

@[simp]
lemma shiftUpFunctor_map {A B : Rep k G} (f : A ⟶ B) :
    (shiftUpFunctor (k := k) (G := G)).map f = shiftUpMap f := rfl

/-- `shiftUpFunctor` is (definitionally) the generic cokernel functor of `shiftUpι`. -/
lemma cokerFunctor_shiftUpι :
    cokerFunctor (shiftUpι (k := k) (G := G)) = shiftUpFunctor := rfl

end ShiftUp

end TateCohomology
