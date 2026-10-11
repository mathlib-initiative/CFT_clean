/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.GroupCohomologyIsoComparison

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardBarComparison


/-!
# `groupCohomologyIso` comparison for the standard vs bar resolution of `k` over `H`

This module specialises the general bar-resolution comparison handle
`TateCohomology.groupCohomologyIso_comparison_eq_homologyMap`
(`CFT/Foundations/GroupCohomologyIsoComparison.lean`) to the *concrete*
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

The resulting handle expresses the composite of the two resolution-independence
isomorphisms `groupCohomologyIso` (one for each resolution) as the `homologyMap`
of the precomposition chain map induced by `completeStandardBarIso`.  Since the
positive half of `completeStandardComplex k H` is *definitionally*
`standardComplex k H`, this is exactly the bar-resolution counterpart of the
`OUR`-side handle `homologyIsoOp_inv_eq_f_general` needed by the positive-degree
Tate–Shapiro/`coindIso` identification
(`foundations-10-2-5-2-1-1-1-1-1-1-2`).

Blueprint: `foundations:shapiro` (Prop. 1.13); `foundations:tate-cor-res`
(Prop. 1.20); `foundations:tate-def` (Def. 1.11).
-/

@[expose] public section

-- Route P (gate p15-finite-refactor-1-6-1): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary.
attribute [local instance] Fintype.ofFinite

open CategoryTheory Limits Opposite

namespace TateCohomology

universe u

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [Finite H]

omit [Finite H] in
/-- **`groupCohomologyIso` comparison between the standard and bar resolutions of
`k` over `H`.**  The composite of the two resolution-independence isomorphisms
`groupCohomologyIso` — one built on `Rep.standardResolution k H`, one on
`Rep.barResolution k H` — equals the `homologyMap` of the precomposition chain
map induced by the identity-covering comparison `completeStandardBarIso k H`.

This specialises `groupCohomologyIso_comparison_eq_homologyMap` to the concrete
comparison chain map `(completeStandardBarIso k H).hom : barComplex ⟶
standardComplex`, whose degree-`0` component covers the identity augmentation of
`k` (definitionally: `barResolution.π = completeStandardBarIso.hom ≫ εToSingle₀`
and `standardResolution.π = εToSingle₀`).

-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:tate-def (Def. 1.11) -/
theorem groupCohomologyIso_standardResolution_barResolution_eq_homologyMap
    (B : Rep k H) (n : ℕ) :
    (groupCohomologyIso B n (Rep.standardResolution k H)).inv
        ≫ (groupCohomologyIso B n (Rep.barResolution k H)).hom
      = HomologicalComplex.homologyMap
          (linYonedaPrecomp (Rep.barResolution k H) (Rep.standardResolution k H)
            (completeStandardBarIso k H).hom B) n :=
  groupCohomologyIso_comparison_eq_homologyMap B (Rep.barResolution k H)
    (Rep.standardResolution k H) (completeStandardBarIso k H).hom rfl n

end TateCohomology
