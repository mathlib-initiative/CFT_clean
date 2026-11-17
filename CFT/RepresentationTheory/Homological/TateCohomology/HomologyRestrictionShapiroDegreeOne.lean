/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.StandardBarGroupHomologyIso


/-!
# Degree-1 standard-vs-bar resolution agreement on `H₁((Res P)_K)` (class level)

This module descends the standard-vs-bar homology resolution comparison
`TateCohomology.groupHomologyIso_standardResolution_barResolution_eq_homologyMap`
(`CFT/Foundations/StandardBarGroupHomologyIso.lean`, child
`profinite-cohom-18-2-4-1-1-1-3-1-2-1-3-1-1-1-2`) to **degree `1`** and reads it
as a *cycles₁-level "same class"* statement over the coefficient
`C := Rep.res K.subtype A` for a finite group `G` and a finite subgroup
`K ≤ G`.

For the two projective resolutions of the trivial representation `k` over `↥K`,

* `Rep.barResolution k ↥K` (bar route: this is the resolution consumed through
  `groupHomology.coinvariantsTensorResProjectiveResolutionIso` /
  `coinvariantsTensorIndNatIso` in
  `CFT/ProfiniteCohomology/HomologyRestrictionShapiroDesc.lean`), and
* `Rep.standardResolution k ↥K` (complete/standard route: the positive half of
  `completeStandardComplex k ↥K` is *definitionally* `Rep.standardComplex k ↥K`
  — see `CFT/Foundations/CompleteStandardBarComparison.lean` — so this is the
  degree-`1` term coming from `completeStandardResolutionRestricted K` /
  `tateComplexStandardHomIso`),

the `k[↥K]`-linear comparison isomorphism
`TateCohomology.completeStandardBarIso k ↥K : barComplex ≅ standardComplex`
covers the identity augmentation, so its `coinvariantsTensor`-image induces the
identity on `groupHomology C 1`.  Concretely, the isomorphism
`groupHomologyIso C 1 (Rep.barResolution k ↥K)` composed with that induced map
equals `groupHomologyIso C 1 (Rep.standardResolution k ↥K)`: a homology class of
`H₁(K, C)` presented over the bar resolution and its image under the
resolution-comparison isomorphism represent the **same class** over the
complete/standard resolution.

No Tate/Shapiro transport (`tateSh`, `tateNegIsoHomology`,
`tateCohomologyIsoGroupHomology`, `Ĥ⁻²≅H₁`) appears here — only the two
projective resolutions and their `coinvariantsTensor` homology at degree `1`.

-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:tate-def (Def. 1.11)
-/

@[expose] public section

-- Route P (gate p15-finite-refactor-1-6-1): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary.

open CategoryTheory

-- Relocation note (task profinite-cohom-relocate-restricted-std-duality-to-foundations):
-- this module was moved from CFT/ProfiniteCohomology/ into CFT/Foundations/ so its
-- Tate-C-side-free RHS-elimination lemmas are usable in-layer by Foundations consumers
-- without a Foundations→ProfiniteCohomology layering inversion.  Namespace kept as
-- `ContinuousCohomology` (fallback per task spec) so consumer references are unchanged.
namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
    (A : Rep.{u} k G) (K : Subgroup G) [Finite ↥K] [DecidableEq ↥K]

/-- The degree-`1` `coinvariantsTensor`-image of the standard-vs-bar comparison
chain map `completeStandardBarIso k ↥K`, with coefficient `C := Rep.res K.subtype A`.
This is the map identifying the bar-route and complete/standard-route degree-`1`
homology terms. -/
noncomputable abbrev standardBarComparisonMapDegOne :
    ((Rep.barResolution k ↥K).complex.coinvariantsTensorObj (Rep.res K.subtype A)).homology 1 ⟶
      ((Rep.standardResolution k ↥K).complex.coinvariantsTensorObj
        (Rep.res K.subtype A)).homology 1 :=
  HomologicalComplex.homologyMap
    ((((Rep.coinvariantsTensor k ↥K).obj (Rep.res K.subtype A)).mapHomologicalComplex
        (ComplexShape.down ℕ)).map (TateCohomology.completeStandardBarIso k ↥K).hom) 1

omit [DecidableEq ↥K] in
open scoped Classical in
omit [Finite G] [Finite ↥K] in
/-- **Degree-1 standard-vs-bar agreement on `H₁(K, C)` (categorical form).**

The resolution-independence isomorphism `groupHomologyIso C 1` built on the *bar*
resolution `Rep.barResolution k ↥K`, followed by the `coinvariantsTensor`-image
of the identity-covering comparison `completeStandardBarIso k ↥K`, equals the
isomorphism built on the *complete/standard* resolution `Rep.standardResolution k ↥K`.

Here `C := Rep.res K.subtype A`.  This is the degree-`1` specialisation of
`TateCohomology.groupHomologyIso_standardResolution_barResolution_eq_homologyMap`.

-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
theorem groupHomologyIso_standardResolution_barResolution_hom_deg_one :
    (groupHomologyIso (Rep.res K.subtype A) 1 (Rep.barResolution k ↥K)).hom
        ≫ standardBarComparisonMapDegOne A K
      = (groupHomologyIso (Rep.res K.subtype A) 1 (Rep.standardResolution k ↥K)).hom := by
  have h := TateCohomology.groupHomologyIso_standardResolution_barResolution_eq_homologyMap
    k ↥K (Rep.res K.subtype A) 1
  -- `h : (iso bar).inv ≫ (iso standard).hom = comparisonMap`
  rw [standardBarComparisonMapDegOne, ← h, Iso.hom_inv_id_assoc]

omit [DecidableEq ↥K] in
open scoped Classical in
omit [Finite G] [Finite ↥K] in
/-- **Degree-1 standard-vs-bar agreement on `H₁(K, C)` (class/cycles₁ level).**

A homology class `c : groupHomology C 1` presented over the bar resolution — its
image `(groupHomologyIso C 1 (barResolution k ↥K)).hom c`, a class of the
`coinvariantsTensor` complex of the bar resolution, i.e. a class of a 1-cycle over
the bar resolution — maps, under the `coinvariantsTensor`-image of the
resolution-comparison isomorphism `completeStandardBarIso k ↥K`, to precisely the
class `(groupHomologyIso C 1 (standardResolution k ↥K)).hom c` presented over the
complete/standard resolution.  Hence the bar-route 1-cycle and its comparison
image represent the **same class** in `H₁(K, C)`.

Here `C := Rep.res K.subtype A`.

-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
theorem standardBarComparison_sameClass_deg_one
    (c : groupHomology (Rep.res K.subtype A) 1) :
    (standardBarComparisonMapDegOne A K).hom
        ((groupHomologyIso (Rep.res K.subtype A) 1 (Rep.barResolution k ↥K)).hom.hom c)
      = (groupHomologyIso (Rep.res K.subtype A) 1 (Rep.standardResolution k ↥K)).hom.hom c := by
  have h := groupHomologyIso_standardResolution_barResolution_hom_deg_one A K
  have h2 := congrArg (fun f => ModuleCat.Hom.hom f c) h
  simpa [ModuleCat.hom_comp] using h2

end ContinuousCohomology
