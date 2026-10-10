/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateNonposLimitLeg


/-!
# Cone-leg law (e2) of the re-indexed cofinal `i ≤ 0` limit iso

This module discharges STEP A's e2-leg (`class-formations-10-1-2-1-1`), the
`U`-coordinate cone-leg law of the re-indexed cofinal limit iso
`homTateProfiniteGrpCofinalLimitIso` (`NakayamaTateNonposLimitLeg.lean`).

For an object `V` of the trivializing subcategory
`(trivializingProperty A).FullSubcategory` — so `U := (trivializingProperty A).ι.obj V`
is an open normal subgroup with `A^U = A` — the `U`-projection (`.val U`) of the
categorical limit `ProfiniteGrp.limit (aLayerPontryaginDualDiagram A (2 - i).toNat)`
composed with `(homTateProfiniteGrpCofinalLimitIso A hA fm i hi).hom` equals the
underlying map of the object component `cofinalNonposLayerIsoComponent A hA fm i hi V`
applied to the domain `U`-projection
`limit.π (tateProfiniteFiniteDiagramOfFinite … ⋙ forget₂ FiniteGrp ProfiniteGrp) U`.

The proof pushes the projection through the four-iso composite defining
`homTateProfiniteGrpCofinalLimitIso`, using the cone-leg laws of
`Functor.Initial.limitIso` (initiality of the trivializing inclusion),
`HasLimit.isoOfNatIso`, and `limit.isoLimitCone` for the explicit
`ProfiniteGrp.limitCone`.  Faithful, no added hypotheses (only `V` in the cofinal
subsystem); A and i stay general (A f.g. ℤ-free discrete, i ≤ 0).  No new axioms.

blueprint.tex: cf:nakayama-tate-profinite (`\label{cf:nakayama-tate-profinite}`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Opposite ContinuousCohomology

namespace ClassFieldTheory

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] (hA : IsDiscrete A)
  {C : Rep ℤ G} (fm : FormationModule C)

/-- **`.inv` cone-leg law of `Functor.Initial.limitIso`.**  For an initial functor
`ι'` and a diagram `F` with a limit, the `V`-projection of the pulled-back limit,
precomposed with `(Functor.Initial.limitIso ι' F).inv`, is the projection of the
original limit at `ι'.obj V`.  This is exactly `limit.pre_π` for
`limit.pre F ι' = (…).inv`. -/
private theorem initial_limitIso_inv_π {J K E : Type*} [Category J] [Category K]
    [Category E] (ι' : J ⥤ K) [ι'.Initial] (F : K ⥤ E) [HasLimit F] (V : J) :
    (Functor.Initial.limitIso ι' F).inv ≫ limit.π (ι' ⋙ F) V = limit.π F (ι'.obj V) := by
  rw [Functor.Initial.limitIso_inv]
  exact limit.pre_π F ι' V

/-- **`.hom` cone-leg law of `Functor.Initial.limitIso`.**  Dual direction of
`initial_limitIso_inv_π`. -/
private theorem initial_limitIso_hom_π {J K E : Type*} [Category J] [Category K]
    [Category E] (ι' : J ⥤ K) [ι'.Initial] (F : K ⥤ E) [HasLimit F] (V : J) :
    (Functor.Initial.limitIso ι' F).hom ≫ limit.π F (ι'.obj V) = limit.π (ι' ⋙ F) V := by
  rw [← Iso.eq_inv_comp, initial_limitIso_inv_π]

/-- **Coordinates through a three-iso composite into `ProfiniteGrp.limit`.**  For
`e₁ ≪≫ e₂ ≪≫ e₃` into the categorical limit of `F`, followed by `limitIsoProfiniteGrpLimit F`,
the `j`-coordinate is the cone leg `limit.π F j` of the composite.  Right-associated, in the
shape of `homTateProfiniteGrpCofinalLimitIso`. -/
private theorem val_trans_limitIsoProfiniteGrpLimit_hom {J : Type} [SmallCategory J]
    (F : J ⥤ ProfiniteGrp.{0}) {X Y Z : ProfiniteGrp.{0}} (e₁ : X ≅ Y) (e₂ : Y ≅ Z)
    (e₃ : Z ≅ limit F) (x : X) (j : J) :
    ((e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ limitIsoProfiniteGrpLimit F).hom x).val j
      = (e₁.hom ≫ e₂.hom ≫ e₃.hom ≫ limit.π F j) x := by
  simp only [Iso.trans_hom, ProfiniteGrp.hom_comp, ContinuousMonoidHom.comp_toFun]
  exact limitIsoProfiniteGrpLimit_hom_val F _ j

/-- **Morphism-level e2-leg.**  The first three isos of `homTateProfiniteGrpCofinalLimitIso`
followed by the `U`-leg of the A-side limit equal the domain `U`-leg followed by the object
component `cofinalNonposLayerIsoComponent A hA fm i hi V`. -/
private theorem homTateProfiniteGrpCofinalLimitIso_leg (i : ℤ) (hi : i ≤ 0)
    (V : (trivializingProperty A).FullSubcategory) :
    haveI := neZero_twoSubToNat hi
    haveI : @Module.Finite ℤ (↑A) _ _ (AddCommGroup.toIntModule _) := by
      convert (inferInstance : Module.Finite ℤ A) using 2
      exact Subsingleton.elim _ _
    haveI := trivializingProperty_ι_initial A hA
    (Functor.Initial.limitIso (trivializingProperty A).ι
        (tateProfiniteFiniteDiagramOfFinite ((Rep.ihom A).obj C) i hi
          (tateProfiniteLayersFinite_homRep A hA fm i hi) ⋙ forget₂ FiniteGrp ProfiniteGrp)).inv ≫
      (HasLimit.isoOfNatIso
        (F := (trivializingProperty A).ι ⋙ (tateProfiniteFiniteDiagramOfFinite ((Rep.ihom A).obj C)
          i hi (tateProfiniteLayersFinite_homRep A hA fm i hi) ⋙ forget₂ FiniteGrp ProfiniteGrp))
        (G := (trivializingProperty A).ι ⋙
          (aSideLayerDualFunctor A (2 - i).toNat ⋙ forget₂ FiniteGrp ProfiniteGrp))
        (Functor.isoWhiskerRight (cofinalNonposLayerNatIso A hA fm i hi)
          (forget₂ FiniteGrp ProfiniteGrp))).hom ≫
      (Functor.Initial.limitIso (trivializingProperty A).ι
        (aSideLayerDualFunctor A (2 - i).toNat ⋙ forget₂ FiniteGrp ProfiniteGrp)).hom ≫
      limit.π (aLayerPontryaginDualDiagram A (2 - i).toNat) ((trivializingProperty A).ι.obj V)
      = limit.π (tateProfiniteFiniteDiagramOfFinite ((Rep.ihom A).obj C) i hi
          (tateProfiniteLayersFinite_homRep A hA fm i hi) ⋙ forget₂ FiniteGrp ProfiniteGrp)
            ((trivializingProperty A).ι.obj V) ≫
          (forget₂ FiniteGrp ProfiniteGrp).map
            (cofinalNonposLayerIsoComponent A hA fm i hi V).hom := by
  have := neZero_twoSubToNat hi
  -- `aLayerPontryaginDualDiagram A n` is `aSideLayerDualFunctor A n ⋙ forget₂ …` (tagged wrappers).
  change _ ≫ _ ≫ _ ≫ limit.π (aSideLayerDualFunctor A (2 - i).toNat ⋙
    forget₂ FiniteGrp ProfiniteGrp) ((trivializingProperty A).ι.obj V) = _
  rw [initial_limitIso_hom_π, HasLimit.isoOfNatIso_hom_π, ← Category.assoc,
    initial_limitIso_inv_π, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    cofinalNonposLayerNatIso_hom_app]

/-- **STEP A e2-leg.**  `U`-coordinate cone-leg law of the re-indexed cofinal
`i ≤ 0` limit iso `homTateProfiniteGrpCofinalLimitIso`.  For an object `V` of the
cofinal trivializing subcategory (`U := (trivializingProperty A).ι.obj V`, so
`A^U = A`), the `U`-projection of `ProfiniteGrp.limit (aLayerPontryaginDualDiagram
A (2 - i).toNat)`, composed with `(homTateProfiniteGrpCofinalLimitIso …).hom`,
equals the underlying map of the object component `cofinalNonposLayerIsoComponent
A hA fm i hi V` applied to the domain `U`-projection. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, e2 cone-leg law of the cofinal limit iso)
theorem val_homTateProfiniteGrpCofinalLimitIso_hom (i : ℤ) (hi : i ≤ 0)
    (V : (trivializingProperty A).FullSubcategory)
    (x : homTateProfiniteGrp A hA fm i hi) :
    haveI := neZero_twoSubToNat hi
    ((homTateProfiniteGrpCofinalLimitIso A hA fm i hi).hom x).val
        ((trivializingProperty A).ι.obj V)
      = (forget₂ FiniteGrp ProfiniteGrp).map
          (cofinalNonposLayerIsoComponent A hA fm i hi V).hom
          (limit.π (tateProfiniteFiniteDiagramOfFinite ((Rep.ihom A).obj C) i hi
              (tateProfiniteLayersFinite_homRep A hA fm i hi) ⋙
                forget₂ FiniteGrp ProfiniteGrp)
            ((trivializingProperty A).ι.obj V) x) := by
  have := neZero_twoSubToNat hi
  rw [homTateProfiniteGrpCofinalLimitIso]
  refine (val_trans_limitIsoProfiniteGrpLimit_hom _ _ _ _ x _).trans ?_
  rw [Iso.symm_hom]
  have h := ConcreteCategory.congr_hom (homTateProfiniteGrpCofinalLimitIso_leg A hA fm i hi V) x
  rw [ConcreteCategory.comp_apply] at h
  exact h

end ClassFieldTheory
