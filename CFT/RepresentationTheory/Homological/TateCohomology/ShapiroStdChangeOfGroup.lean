/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroGlue

public import CFT.RepresentationTheory.Homological.TateCohomology.SubtypeBarComparison

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionTateBridgeGroupIsoRelabel


/-!
# Foundations: the std-side change-of-group comparison chain map

This module builds the **std-side analogue** of `barChangeOfGroupChainMap`
(`ShapiroGlue.lean`): a chain map

  `stdChangeOfGroupChainMap H :
      (Rep.barResolution k ↥H).complex ⟶ (shRes H).complex`

between the two ↥H-projective resolutions `barResolution k ↥H` and
`shRes H = Res(barResolution k G)`, assembled *through* the ↥H bar↔standard
comparison, the explicit subgroup-inclusion comparison `barCmp H` on the standard
resolutions, and the restricted G-level standard↔bar comparison.  Concretely it is
the composite in `Rep k ↥H`

  bar(↥H)  --(isoStandardComplex k ↥H).hom-->  std(↥H)
           --barCmp H-->  Res(standardComplex k G)
           --Res((isoStandardComplex k G).inv)-->  Res(barComplex k G) = (shRes H).complex .

Here `(barResolution k ↥H).complex = barComplex k ↥H`,
`restrictedStandardComplex H = Res(standardComplex k G)`, and
`Res(barComplex k G) = (shRes H).complex` all hold definitionally.

The second declaration `stdChangeOfGroupChainMap_lifts_id` proves the
identity-covering (augmentation) compatibility mirroring
`barChangeOfGroupChainMap_lifts_id`: in degree `0` all three comparison maps only
reindex/relabel the bar generator, which the augmentation forgets.

This is the std-side comparison chain map that
`CFT/Foundations/ShapiroStdBarMatch.lean` consumes (through the parent task
`foundations-10-2-5-1-1-2-1-3-1-5-2-3-1-5`) to discharge the residual `have HS`
homology square.

-- blueprint.tex foundations:shapiro (Prop. 1.13), foundations:restr-complete (Lemma 1.19)
-/

@[expose] public section

-- Route P (gate p15-finite-refactor-1-2-gate): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary
-- (Fintype.ofFinite; proof-irrelevance defeq).

open CategoryTheory Rep Finsupp

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-- **The std-side change-of-group comparison chain map.**  The chain map
`(Rep.barResolution k ↥H).complex ⟶ (shRes H).complex` obtained (contravariantly)
as the composite in `Rep k ↥H`

  bar(↥H)  --(isoStandardComplex k ↥H).hom-->  std(↥H)
           --barCmp H-->  Res(standardComplex k G)
           --Res((isoStandardComplex k G).inv)-->  Res(barComplex k G) = (shRes H).complex .

It is the std-side analogue of `barChangeOfGroupChainMap H`, and is a genuine
identity-covering comparison chain map between the two ↥H-projective resolutions
`barResolution k ↥H` and `shRes H` (see `stdChangeOfGroupChainMap_lifts_id`).
-- blueprint.tex foundations:shapiro (Prop. 1.13), foundations:restr-complete (Lemma 1.19) -/
noncomputable def stdChangeOfGroupChainMap (H : Subgroup G) :
    (Rep.barResolution k ↥H).complex ⟶ (shRes H).complex :=
  (Rep.barComplex.isoStandardComplex k ↥H).hom ≫ barCmp H ≫
    ((Rep.resFunctor H.subtype).mapHomologicalComplex _).map
      (Rep.barComplex.isoStandardComplex k G).inv

omit [Finite G] in
attribute [local implicit_reducible]
  CategoryTheory.Functor.mapProjectiveResolution Rep.barResolution in
/-- The degree-`0` component of `stdChangeOfGroupChainMap` unfolds to the composite
of the three degree-`0` comparison components. -/
lemma stdChangeOfGroupChainMap_f_zero (H : Subgroup G) :
    (stdChangeOfGroupChainMap H).f 0
      = (Rep.barComplex.isoStandardComplex k ↥H).hom.f 0 ≫ (barCmp H).f 0 ≫
          (Rep.resFunctor H.subtype).map
            ((Rep.barComplex.isoStandardComplex k G).inv.f 0) := by
  rw [stdChangeOfGroupChainMap, HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  rfl

omit [Finite G] in
set_option backward.isDefEq.respectTransparency false in
/-- **Augmentation cancellation on the G-side.**  Applying the G-bar augmentation
`(barResolution k G).π.f 0` to the image of the G-standard↔bar comparison
`(isoStandardComplex k G).inv.f 0` recovers the G-standard augmentation
`standardComplex.ε k G` (the two comparison isos cancel and
`εToSingle₀.f 0 = ε`). -/
lemma barResolution_augmentation_isoInv (z : (Rep.standardComplex k G).X 0) :
    ((Rep.barResolution k G).π.f 0).hom
        (((Rep.barComplex.isoStandardComplex k G).inv.f 0).hom z)
      = (Rep.standardComplex.ε k G).hom z := by
  have hcancel : ((Rep.barComplex.isoStandardComplex k G).hom.f 0)
      (((Rep.barComplex.isoStandardComplex k G).inv.f 0) z) = z := by
    rw [← Rep.comp_apply, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
      HomologicalComplex.id_f, Rep.id_apply]
  rw [show (Rep.barResolution k G).π.f 0
      = (Rep.barComplex.isoStandardComplex k G).hom.f 0
          ≫ (Rep.standardComplex.εToSingle₀ k G).f 0 from rfl,
    Rep.comp_apply]
  erw [hcancel]
  rw [show (Rep.standardComplex.εToSingle₀ k G).f 0 = Rep.standardComplex.ε k G from
      ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _]
  rfl

omit [Finite G] in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 800 in
/-- **The std-side change-of-group chain map lifts the identity.**  In degree `0`
the augmentations are compatible:
`(stdChangeOfGroupChainMap H).f 0 ≫ (shRes H).π.f 0 = (barResolution k ↥H).π.f 0`.
Both sides send the bar generator to the augmentation value `1 : k`: the ↥H
bar↔standard comparison lands on the standard generator `single (fun _ => 1) 1`,
`barCmp H` relabels the index along `H.subtype`, and the G-standard↔bar comparison
is cancelled by the G-bar augmentation (`barResolution_augmentation_isoInv`),
leaving the G-standard counit which evaluates the relabelled generator to `1`; the
RHS is `barResolution_augmentation_single`.  This is the `comm` hypothesis of the
covers engine `groupCohomologyIso_homologyMap_linYonedaPrecomp_eq_of_covers`.
-- blueprint.tex foundations:shapiro (Prop. 1.13), foundations:restr-complete (Lemma 1.19) -/
theorem stdChangeOfGroupChainMap_lifts_id (H : Subgroup G) :
    (stdChangeOfGroupChainMap H).f 0 ≫ (shRes H).π.f 0
      = (Rep.barResolution k ↥H).π.f 0 := by
  apply Rep.free_ext
  intro x
  rw [Rep.comp_apply, stdChangeOfGroupChainMap_f_zero]
  -- Compute the composite of the three comparison components on the bar generator.
  rw [Rep.comp_apply, Rep.comp_apply]
  -- factor 1: ↥H bar↔standard comparison sends the bar generator to the standard
  -- generator `single (fun _ => 1) 1`.
  have hf1 : ((Rep.barComplex.isoStandardComplex k ↥H).hom.f 0).hom
        (single x (MonoidAlgebra.single (1 : ↥H) 1))
      = MonoidAlgebra.single (fun _ : Fin 1 => (1 : ↥H)) (1 : k) := by
    simp only [Rep.barComplex.isoStandardComplex,
      HomologicalComplex.Hom.isoOfComponents_hom_f, Iso.symm_hom]
    exact diagonalSuccIsoFree_inv_single_gen x
  rw [hf1]
  -- factor 2: `barCmp H` relabels the index along `H.subtype`.
  rw [barCmp_f, barCmpComponent_hom_single]
  -- The `resFunctor` wrapper is the identity on underlying maps, so `(shRes H).π.f 0`
  -- acts as `(barResolution k G).π.f 0`.
  simp only [shRes, Functor.mapProjectiveResolution_π, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  simp only [HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  change ((Rep.barResolution k G).π.f 0).hom
      (((Rep.barComplex.isoStandardComplex k G).inv.f 0).hom
        (MonoidAlgebra.single (⇑H.subtype ∘ (fun _ : Fin 1 => (1 : ↥H))) (1 : k)))
    = ((Rep.barResolution k ↥H).π.f 0).hom (single x (MonoidAlgebra.single (1 : ↥H) 1))
  -- factor 3 + G augmentation collapses to the G-standard counit.
  rw [barResolution_augmentation_isoInv, barResolution_augmentation_single]
  -- LHS: `ε (single _ 1) = 1`.
  rw [Rep.standardComplex.ε]
  erw [Finsupp.linearCombination_single]
  simp

end TateCohomology
