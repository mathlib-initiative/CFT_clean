/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.NakayamaTateNonposLimitLeg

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

open CategoryTheory CategoryTheory.Limits Rep Opposite CFT.ProfiniteCohomology

namespace CFT.ClassFormations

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
  simp only [Functor.Initial.limitIso, Iso.symm_hom, asIso_inv]
  rw [IsIso.inv_comp_eq]
  exact (limit.pre_π F ι' V).symm

-- BUMP: A.1 (`respectTransparency.types`): `.val (ι.obj V)` cone-leg seam on the
-- `ProfiniteGrp.limit` subtype carrier.
set_option backward.isDefEq.respectTransparency.types false in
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
  haveI := neZero_twoSubToNat hi
  -- `trivializingProperty_ι_initial` is stated for `Rep k G`, so its finiteness hypothesis is over
  -- `AddCommGroup.toIntModule`; ours is over `A.hV2` (the default since Mathlib #44219).
  haveI : @Module.Finite ℤ (↑A) _ _ (AddCommGroup.toIntModule _) := by
    convert (inferInstance : Module.Finite ℤ A) using 2 <;> exact Subsingleton.elim _ _
  haveI := trivializingProperty_ι_initial A hA
  set ι := (trivializingProperty A).ι with hιdef
  set forg := forget₂ FiniteGrp ProfiniteGrp with hforgdef
  set L := tateProfiniteFiniteDiagramOfFinite ((Rep.ihom A).obj C) i hi
    (tateProfiniteLayersFinite_homRep A hA fm i hi) with hLdef
  set R := aSideLayerDualFunctor A (2 - i).toNat with hRdef
  set D := aLayerPontryaginDualDiagram A (2 - i).toNat with hDdef
  set w : (ι ⋙ (L ⋙ forg)) ≅ (ι ⋙ (R ⋙ forg)) :=
    Functor.isoWhiskerRight (cofinalNonposLayerNatIso A hA fm i hi) forg with hwdef
  -- Retype `x` at the syntactic limit (defeq: `homTateProfiniteGrp = limit (L ⋙ forg)`),
  -- so the domain cone-leg rewrite below stays type-correct.
  change ↑(limit (L ⋙ forg)).toProfinite.toTop at x
  -- The four-iso composite applied to `x`, unfolded.
  have hx : (homTateProfiniteGrpCofinalLimitIso A hA fm i hi).hom x
      = (limit.isoLimitCone ⟨_, ProfiniteGrp.limitConeIsLimit D⟩).hom
          ((Functor.Initial.limitIso ι (R ⋙ forg)).hom
            ((HasLimit.isoOfNatIso w).hom
              ((Functor.Initial.limitIso ι (L ⋙ forg)).symm.hom x))) := rfl
  rw [hx]
  -- `.val U y` is `(ProfiniteGrp.limitCone D).π.app U y` by definition.
  have hval : ∀ (y : ProfiniteGrp.limit D),
      y.val (ι.obj V) = (ProfiniteGrp.limitCone D).π.app (ι.obj V) y := fun _ => rfl
  rw [hval]
  -- Per-iso cone-leg laws (element form).
  -- Last iso: `.val U` ↔ `limit.π D U` (`limit.isoLimitCone_hom_π`).
  have hLC := CategoryTheory.congr_fun
    (limit.isoLimitCone_hom_π
      (⟨_, ProfiniteGrp.limitConeIsLimit D⟩ : LimitCone D)
      (ι.obj V))
    ((Functor.Initial.limitIso ι (R ⋙ forg)).hom
      ((HasLimit.isoOfNatIso w).hom
        ((Functor.Initial.limitIso ι (L ⋙ forg)).symm.hom x)))
  rw [ProfiniteGrp.comp_apply] at hLC
  -- A-side `Functor.Initial.limitIso` `.hom` cone-leg law.
  have hC := CategoryTheory.congr_fun (initial_limitIso_hom_π ι (R ⋙ forg) V)
    ((HasLimit.isoOfNatIso w).hom
      ((Functor.Initial.limitIso ι (L ⋙ forg)).symm.hom x))
  rw [ProfiniteGrp.comp_apply] at hC
  -- Cone-leg law of `HasLimit.isoOfNatIso w`.
  have hW := CategoryTheory.congr_fun (HasLimit.isoOfNatIso_hom_π w V)
    ((Functor.Initial.limitIso ι (L ⋙ forg)).symm.hom x)
  rw [ProfiniteGrp.comp_apply, ProfiniteGrp.comp_apply] at hW
  -- `.symm.hom` = `.inv` cone-leg law of the domain `Functor.Initial.limitIso`.
  have hL := CategoryTheory.congr_fun (initial_limitIso_inv_π ι (L ⋙ forg) V) x
  rw [ProfiniteGrp.comp_apply] at hL
  -- Identify `w.hom.app V` with `forg.map (component V).hom`.
  have hwapp : w.hom.app V
      = forg.map (cofinalNonposLayerIsoComponent A hA fm i hi V).hom := by
    rw [hwdef, cofinalNonposLayerNatIso]
    simp only [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      NatIso.ofComponents_hom_app]
  -- Chain the per-iso legs (term-level `.trans`, so `D` / `R ⋙ forg` unify by defeq;
  -- avoids `rw`'s `kabstract` over the `D`–`R ⋙ forg` junction inside the composite).
  refine hLC.trans (hC.trans (hW.trans ?_))
  -- BUMP: A.3 (`rw` closes the residual `rfl` goal itself); trailing `rfl` dropped.
  rw [Iso.symm_hom, hL, hwapp]

end CFT.ClassFormations
