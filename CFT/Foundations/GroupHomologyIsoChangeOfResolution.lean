/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
import CFT.Foundations.ShapiroGlueHomology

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

open CategoryTheory groupHomology Rep

namespace CFT.Foundations

universe u

variable {k H : Type u} [CommRing k] [Group H] [DecidableEq H]

/-- The projective-resolution comparison chain map from an arbitrary projective resolution `P`
of the trivial representation to the bar resolution, obtained by lifting the identity. -/
noncomputable def resolutionToBar (P : ProjectiveResolution (Rep.trivial k H k)) :
    P.complex ⟶ (barResolution k H).complex :=
  ProjectiveResolution.lift (𝟙 _) P (barResolution k H)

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
    simpa using ProjectiveResolution.lift_commutes_zero (𝟙 _) P (barResolution k H)
  rw [groupHomologyIso_inv_eq_barResolution A P (resolutionToBar P) comm n,
    groupHomologyIso_barResolution_inv]
  -- Both sides are identical up to the defeq (barResolution k H).complex = barComplex k H
  -- middle-object seam; close it at default transparency.
  rfl

end CFT.Foundations
