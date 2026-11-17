/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.GroupHomologyIsoComparison

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardBarComparison


/-!
# `groupHomologyIso` comparison for the standard vs bar resolution of `k` over `H`

Homology-side analogue of
`TateCohomology.groupCohomologyIso_standardResolution_barResolution_eq_homologyMap`
(`CFT/Foundations/StandardBarGroupCohomologyIso.lean`).

This module specialises the general homology comparison handle
`TateCohomology.groupHomologyIso_comparison_eq_homologyMap`
(`CFT/Foundations/GroupHomologyIsoComparison.lean`) to the *concrete*
identity-covering comparison chain map between Mathlib's two projective
resolutions of the trivial representation `k` over a finite group `H`:

* `Rep.barResolution k H` (complex `Rep.barComplex k H`), and
* `Rep.standardResolution k H` (complex `Rep.standardComplex k H`),

using the chapter-local comparison isomorphism
`TateCohomology.completeStandardBarIso k H : barComplex k H ≅ standardComplex k H`
(= Mathlib's `Rep.barComplex.isoStandardComplex`), whose degree-`0` component
covers the identity augmentation of `k`
(`completeStandardBarIso_hom_f_zero_comp_augmentation`, and definitionally the
two augmentations agree since `barResolution.π = isoStandardComplex.hom ≫
standardComplex.εToSingle₀` while `standardResolution.π = εToSingle₀`).

Direction note.  As explained in `GroupHomologyIsoComparison.lean`, the homology
functor `F = (Rep.coinvariantsTensor k H).obj B` is *covariant*, so for the
comparison chain map `φ = (completeStandardBarIso k H).hom : barComplex ⟶
standardComplex` the well-typed comparison identity places the *bar* resolution
on the `inv` side and the *standard* resolution on the `hom` side.  This is the
faithful homology transpose of the cohomology handle's
`standardResolution.inv ≫ barResolution.hom` (which pairs there with the
contravariant `linYonedaPrecomp` running `standard ⟶ bar`).

Blueprint: `foundations:shapiro` (Prop. 1.13); `foundations:tate-def` (Def. 1.11).
-/

@[expose] public section

-- Route P (gate p15-finite-refactor-1-6-1): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary.

open CategoryTheory Limits

namespace TateCohomology

universe u

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [Finite H] [DecidableEq H]

omit [DecidableEq H] in
open scoped Classical in
omit [Finite H] in
/-- **`groupHomologyIso` comparison between the bar and standard resolutions of
`k` over `H`.**  The composite of the two resolution-independence isomorphisms
`groupHomologyIso` — one built on `Rep.barResolution k H`, one on
`Rep.standardResolution k H` — equals the `homologyMap` of the
`coinvariantsTensor`-image of the identity-covering comparison
`completeStandardBarIso k H`.

This specialises `groupHomologyIso_comparison_eq_homologyMap` to the concrete
comparison chain map `(completeStandardBarIso k H).hom : barComplex ⟶
standardComplex`, whose degree-`0` component covers the identity augmentation of
`k` (definitionally: `barResolution.π = completeStandardBarIso.hom ≫ εToSingle₀`
and `standardResolution.π = εToSingle₀`).

-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:tate-def (Def. 1.11) -/
theorem groupHomologyIso_standardResolution_barResolution_eq_homologyMap
    (B : Rep k H) (n : ℕ) :
    (groupHomologyIso B n (Rep.barResolution k H)).inv
        ≫ (groupHomologyIso B n (Rep.standardResolution k H)).hom
      = HomologicalComplex.homologyMap
          ((((Rep.coinvariantsTensor k H).obj B).mapHomologicalComplex
              (ComplexShape.down ℕ)).map (completeStandardBarIso k H).hom) n :=
  groupHomologyIso_comparison_eq_homologyMap B (Rep.barResolution k H)
    (Rep.standardResolution k H) (completeStandardBarIso k H).hom rfl n

end TateCohomology
