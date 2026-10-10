/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro

/-!
# Restricted bar resolution and the identity-covering comparison lift

Shared single-source home for two notions used by both the degree-`1` restricted
bar bridge (`HomologyRestrictionShapiroBarBridge.lean`) and the base-degree
cycles-level Shapiro read-off (`IndIsoBaseDegreeCyclesReadoff.lean`):

* `restrictedBarResolution K` — the restriction along a subgroup `K ≤ G` of the
  bar resolution `Rep.barResolution k G`, a projective resolution of the trivial
  `↥K`-representation `k`.
* `restrictedBarComparison K` — the identity-covering `ProjectiveResolution.lift`
  from `restrictedBarResolution K` to the intrinsic `Rep.barResolution k ↥K`.

Both require only `[CommRing k] [Group G]`; they are placed in this low module so
neither downstream file has to re-declare them.

-- blueprint.tex foundations:shapiro (Prop. 1.13)
-/

@[expose] public section

open CategoryTheory

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] (K : Subgroup G)

/-- The restricted bar-resolution of the trivial `↥K`-representation `k`:
`(Rep.resFunctor K.subtype).mapProjectiveResolution (Rep.barResolution k G)`.
This is the projective resolution of `Rep.trivial k ↥K k` consumed both by the
bar route in `HomologyRestrictionShapiroDesc.lean` and by the base-degree Shapiro
chain map (`coinvariantsTensorResProjectiveResolutionIso _ _ (barResolution k G)`). -/
noncomputable abbrev restrictedBarResolution :
    ProjectiveResolution (Rep.trivial k ↥K k) :=
  (Rep.resFunctor K.subtype).mapProjectiveResolution (Rep.barResolution k G)

/-- The identity-covering comparison chain map from the restricted bar resolution
`restrictedBarResolution K` to the intrinsic `Rep.barResolution k ↥K`.  Both
resolve `Rep.trivial k ↥K k`, so `ProjectiveResolution.lift` of the identity
augmentation gives an identity-covering chain map. -/
noncomputable abbrev restrictedBarComparison :
    (restrictedBarResolution K (k := k) (G := G)).complex ⟶
      (Rep.barResolution k ↥K).complex :=
  ProjectiveResolution.lift (𝟙 _) (restrictedBarResolution K (k := k) (G := G))
    (Rep.barResolution k ↥K)

end ContinuousCohomology
