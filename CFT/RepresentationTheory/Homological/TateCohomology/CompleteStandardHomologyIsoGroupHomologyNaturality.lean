/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardHomologyIsoGroupHomology


/-!
# Foundations: coefficient-module naturality of the negative-degree homology reduction

blueprint.tex `foundations:tate-def` (Def. 1.11).

This module supplies the **coefficient-module naturality** of the homology-side
reduction

  `completeStandardHomComplexIsoGroupHomology M`
  `    : (completeStandardHomComplex M).homology (-2 : ℤ) ≅ groupHomology M 1`

(abbreviated `csC M` below), landed in
`CFT/Foundations/CompleteStandardHomologyIsoGroupHomology.lean`.

For a morphism of coefficient modules `f : M ⟶ N`, the up-ℤ Hom-complex
functorial map `completeStandardHomComplexMap f`
(`CFT/Foundations/CompleteResolutionTateBridge.lean`) is carried by `csC` to the
group-homology functorial map `groupHomology.map (MonoidHom.id Γ) f 1`:

  `homologyMap (completeStandardHomComplexMap f) (-2) ≫ (csC N).hom`
  `  = (csC M).hom ≫ groupHomology.map (MonoidHom.id Γ) f 1`.

## Why this is a genuine ingredient, not a wrapper

`csC` is the composite of two homology isos: the transported chain iso
`tateComplexStandardHomIso` (Hom-complex ↔ Tate complex) and Mathlib's
Tate/group-homology natural iso `TateCohomology.isoGroupHomology (-2) 1`.  This
lemma lifts the *whole* coefficient square through *both* factors: it conjugates
the `tateComplexStandardHomIso` naturality (in its reshape-normalised
inverse-square form `completeStandardHomComplexMap_homologyMap_naturality_inv`,
landed as a prerequisite) with the module-naturality of `isoGroupHomology`.  It
is Tate-free on the *C-side* — it consumes only coefficient-module naturality of
`csC`'s own two factors, never the C-side Tate–Shapiro composite — so it is the
`a`-factor lever for the item-(ii) Hom ↔ tensor-coinvariants duality intertwiner.

## Route provenance

Task `profinite-cohom-…-3-1-3-2` (item (ii) of the ℤ/homology coefficient
bridge).  The reshape-seam obstruction that blocked this assembly in an earlier
session is discharged upstream by
`completeStandardHomComplexMap_homologyMap_naturality_inv`
(prerequisite `…-3-1-3-2-1`, landed in
`CFT/Foundations/CompleteResolutionTateBridge.lean`), whose Hom-complex map is
typed over `ComplexShape.up ℤ` so its `homologyMap` composes syntactically with
the `tateComplexStandardHomIso` homology factors.
-/

@[expose] public section

open CategoryTheory

namespace TateCohomology

universe u

variable {k : Type u} [CommRing k]
variable {Γ : Type u} [Group Γ] [Finite Γ] [DecidableEq Γ]

attribute [local instance] Fintype.ofFinite in
set_option backward.isDefEq.respectTransparency false in
/-- **Coefficient-module naturality of the negative-degree homology reduction.**
For a morphism `f : M ⟶ N` of coefficient modules, the negative-degree reduction
`csC = completeStandardHomComplexIsoGroupHomology` intertwines the up-ℤ
Hom-complex functorial map `completeStandardHomComplexMap f` with the
group-homology functorial map `groupHomology.map (MonoidHom.id Γ) f 1`.

Proof: unfold `csC` into its two homology factors, then conjugate the
reshape-normalised inverse-square naturality
`completeStandardHomComplexMap_homologyMap_naturality_inv` (the
`tateComplexStandardHomIso` factor) with the module-naturality of Mathlib's
`TateCohomology.isoGroupHomology (-2) 1` natural iso (the
`tateCohomologyIsoGroupHomology` factor).
-- blueprint.tex foundations:tate-def (Def. 1.11) — csC coefficient naturality -/
theorem completeStandardHomComplexIsoGroupHomology_naturality
    {M N : Rep k Γ} (f : M ⟶ N) :
    HomologicalComplex.homologyMap (completeStandardHomComplexMap f) (-2 : ℤ)
        ≫ (completeStandardHomComplexIsoGroupHomology N).hom
      = (completeStandardHomComplexIsoGroupHomology M).hom
        ≫ groupHomology.map (MonoidHom.id Γ) f 1 := by
  have hmn : (-2 : ℤ) = -((1 : ℕ) + 1) := by norm_num
  -- The reshape-normalised inverse-square naturality of `tateComplexStandardHomIso`.
  have key := completeStandardHomComplexMap_homologyMap_naturality_inv f (-2)
  -- Module-naturality of `TateCohomology.isoGroupHomology (-2) 1` (defeq retype).
  have hnat' :
      HomologicalComplex.homologyMap (tateComplex.map f) (-2)
          ≫ (tateCohomologyIsoGroupHomology N (-2) 1 hmn).hom
        = (tateCohomologyIsoGroupHomology M (-2) 1 hmn).hom
          ≫ groupHomology.map (MonoidHom.id Γ) f 1 :=
    (TateCohomology.isoGroupHomology (R := k) (G := Γ) (-2) 1 hmn).hom.naturality f
  -- Unfold `csC` into its two homology factors and conjugate.
  simp only [completeStandardHomComplexIsoGroupHomology, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_inv, HomologicalComplex.homologyFunctor_map]
  rw [← Category.assoc, key, Category.assoc, hnat', ← Category.assoc]

end TateCohomology
