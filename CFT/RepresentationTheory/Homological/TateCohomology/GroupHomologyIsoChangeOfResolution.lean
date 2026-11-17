/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroGlueHomology


/-!
# `groupHomologyIso` change-of-resolution at the chains/cycles level

`groupHomologyIso A n P : groupHomology A n ≅ (P.complex.coinvariantsTensorObj A).homology n`
is the derived-functor change-of-resolution comparison (built from `torIso`, i.e.
`ProjectiveResolution.isoLeftDerivedObj`, and `groupHomologyIsoTor`).  For the degree-`1` Shapiro
generator-duality anchor (`p15-degree-one-anchor-1-4-1-4-1`) we need to *descend* the composite
`homologyπ (P.complex.coinvariantsTensorObj A) n ≫ (groupHomologyIso A n P).inv` from homology to
cycles, so that both sides of the residual leaf end at the same `groupHomology.π A n`.

The key fact (proved here, generically and `Fintype`-free) is that `(groupHomologyIso A n P).inv`
is a composite of two honest `homologyMap`s of chain maps — the projective-resolution comparison
chain map `P ⟶ barResolution` and the inverse of the `inhomogeneousChainsIso` chain iso.  Hence
`homologyπ_naturality` fires through it.

This is assembled entirely from the two `ShapiroGlueHomology` lemmas which already prove the
derived-functor content (single source of truth): `groupHomologyIso_inv_eq_barResolution`
(the `isoLeftDerivedObj`/`torIso` collapse at `𝟙` reducing an arbitrary resolution to the bar one)
and `groupHomologyIso_barResolution_hom` (the bar-resolution collapse of `groupHomologyIso` to
`homologyMap` of `inhomogeneousChainsIso`).  This module only adds the concrete comparison chain
map `resolutionToBar` and specializes those two lemmas to it.

-- blueprint.tex foundations:shapiro (Prop. 1.13) -- change-of-resolution substrate
-/

@[expose] public section

open CategoryTheory groupHomology Rep

namespace TateCohomology

universe u

variable {k H : Type u} [CommRing k] [Group H] [DecidableEq H]

/-- The projective-resolution comparison chain map from an arbitrary projective resolution `P`
of the trivial representation to the bar resolution, obtained by lifting the identity. -/
noncomputable def resolutionToBar (P : ProjectiveResolution (Rep.trivial k H k)) :
    P.complex ⟶ (barResolution k H).complex :=
  ProjectiveResolution.lift (𝟙 _) P (barResolution k H)

omit [DecidableEq H] in
open scoped Classical in
/-- `(groupHomologyIso A n (barResolution k H)).inv = homologyMap (inhomogeneousChainsIso A).inv n`:
the `.inv` companion of `ShapiroGlueHomology.groupHomologyIso_barResolution_hom`. -/
private lemma groupHomologyIso_barResolution_inv (A : Rep k H) (n : ℕ) :
    (groupHomologyIso A n (barResolution k H)).inv
      = HomologicalComplex.homologyMap (inhomogeneousChainsIso A).inv n := by
  -- Package the bar-resolution `.hom` computation as an iso equality, then read off `.inv`;
  -- this routes both sides through the `barComplex` type so the seam never surfaces.
  have h : groupHomologyIso A n (barResolution k H)
      = HomologicalComplex.homologyMapIso (inhomogeneousChainsIso A) n := by
    apply Iso.ext
    rw [groupHomologyIso_barResolution_hom, HomologicalComplex.homologyMapIso_hom]
  rw [h, HomologicalComplex.homologyMapIso_inv]

omit [DecidableEq H] in
open scoped Classical in
-- Flag width (PORT_STANDARD.md §3): `port-source` declares the narrower
-- `backward.isDefEq.respectTransparency.types false` here.  Measured in this repository
-- (2026-10-01): with the `.types` variant this proof fails with `unsolved goals` at the two
-- `simp` steps of `comm`/`hlift` below (lines 77-78) — CFT_clean's cleaned `ShapiroGlueHomology`
-- states `groupHomologyIso_inv_eq_barResolution` with different `Fintype`/`DecidableEq`
-- binders, so the `isDefEq` calls that have to see through `resolutionToBar` are term-level,
-- not type-level.  Hence the full flag; the seam is declared and annotated.
set_option backward.isDefEq.respectTransparency false in
/-- **Change-of-resolution descent for `groupHomologyIso.inv`.**
`(groupHomologyIso A n P).inv` equals the composite of two `homologyMap`s of chain maps: the
homology of the projective-resolution comparison `P ⟶ barResolution` (`resolutionToBar P`), followed
by the homology of `(inhomogeneousChainsIso A).inv`.

Assembled from the two existing `ShapiroGlueHomology` lemmas (single source of truth for the
derived-functor content): `groupHomologyIso_inv_eq_barResolution` specialized to
`φ := resolutionToBar P`, followed by rewriting the trailing bar-resolution factor with
`groupHomologyIso_barResolution_inv` (the `.inv` of `groupHomologyIso_barResolution_hom`). -/
lemma groupHomologyIso_inv_eq (A : Rep k H) (n : ℕ)
    (P : ProjectiveResolution (Rep.trivial k H k)) :
    (groupHomologyIso A n P).inv
      = HomologicalComplex.homologyMap
          ((((Rep.coinvariantsTensor k H).obj A).mapHomologicalComplex _).map
            (resolutionToBar P)) n
        ≫ HomologicalComplex.homologyMap (inhomogeneousChainsIso A).inv n := by
  have comm : (resolutionToBar (H := H) P).f 0 ≫ (barResolution k H).π.f 0 = P.π.f 0 := by
    simp only [resolutionToBar]
    simp
  rw [groupHomologyIso_inv_eq_barResolution A P (resolutionToBar P) comm n,
    groupHomologyIso_barResolution_inv]
  -- Both sides are identical up to the defeq (barResolution k H).complex = barComplex k H
  -- middle-object seam; close it at default transparency.

omit [DecidableEq H] in
/-- The comparison `resolutionToBar P` lifts the identity of the trivial representation: it is
compatible with the augmentations `P.π` and `(barResolution k H).π`. -/
lemma resolutionToBar_comp_π (P : ProjectiveResolution (Rep.trivial k H k)) :
    resolutionToBar P ≫ (barResolution k H).π = P.π := by
  rw [resolutionToBar, ProjectiveResolution.lift_commutes, CategoryTheory.Functor.map_id,
    Category.comp_id]

omit [DecidableEq H] in
/-- **Homology-well-definedness of resolution comparisons.**  Two chain maps
`ℓ₁ ℓ₂ : P.complex ⟶ Q.complex` between projective resolutions of the trivial representation
that both lift the identity (are compatible with the augmentations) are chain homotopic
(`ProjectiveResolution.liftHomotopy`), hence induce the same map on homology after applying any
additive coefficient functor `F` degreewise (`Functor.mapHomotopy` + `Homotopy.homologyMap_eq`).

This is the lever that quotients out the non-canonical `factorThru` choices inside
`resolutionToBar P`: any explicit, closed-form comparison `ℓ` lifting the identity may replace
`resolutionToBar P` under `homologyMap (F.map -) n`. -/
lemma homologyMap_mapHomologicalComplex_eq_of_lifts (F : Rep k H ⥤ ModuleCat.{u} k) [F.Additive]
    (P Q : ProjectiveResolution (Rep.trivial k H k)) (ℓ₁ ℓ₂ : P.complex ⟶ Q.complex)
    (h₁ : ℓ₁ ≫ Q.π = P.π) (h₂ : ℓ₂ ≫ Q.π = P.π) (n : ℕ) :
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map ℓ₁) n
      = HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map ℓ₂) n :=
  Homotopy.homologyMap_eq (F.mapHomotopy
    (ProjectiveResolution.liftHomotopy (𝟙 _) ℓ₁ ℓ₂
      (by rw [CategoryTheory.Functor.map_id, Category.comp_id, h₁])
      (by rw [CategoryTheory.Functor.map_id, Category.comp_id, h₂]))) n

omit [DecidableEq H] in
/-- Specialization of `homologyMap_mapHomologicalComplex_eq_of_lifts` to the bar-resolution
comparison `resolutionToBar P`: it may be replaced, under `homologyMap (F.map -) n`, by any
chain map `ℓ : P.complex ⟶ (barResolution k H).complex` lifting the identity. -/
lemma homologyMap_map_resolutionToBar_eq (F : Rep k H ⥤ ModuleCat.{u} k) [F.Additive]
    (P : ProjectiveResolution (Rep.trivial k H k)) (ℓ : P.complex ⟶ (barResolution k H).complex)
    (hℓ : ℓ ≫ (barResolution k H).π = P.π) (n : ℕ) :
    HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map (resolutionToBar P)) n
      = HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map ℓ) n :=
  homologyMap_mapHomologicalComplex_eq_of_lifts F P (barResolution k H) _ ℓ
    (resolutionToBar_comp_π P) hℓ n
end TateCohomology

-- Port note (task port-foundations-p15-payload, PORT_STANDARD.md §3 rules 2-3): transparency
-- tags for the transparent wrapper definitions above (functor/iso composites, `ConnectData`
-- and structure literals).  They are written as a separate `attribute` command so that the
-- declaration signatures stay byte-identical to `port-source` (rule 5, `sigdiff`).
attribute [implicit_reducible] TateCohomology.resolutionToBar
