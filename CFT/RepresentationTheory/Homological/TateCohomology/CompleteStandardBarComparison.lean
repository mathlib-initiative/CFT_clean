/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardComplex


/-!
# Foundations: the explicit nonneg-degree comparison `barComplex ↔ complete standard resolution`

blueprint.tex `foundations:tate-def` (Def. 1.11), `foundations:restr-complete`
(Lemma 1.19).

This module exposes the concrete `k[H]`-linear, **nonneg-degree** chain
comparison between Mathlib's bar resolution `Rep.barComplex k H` and the
positive (chain) half of the complete standard resolution
`completeStandardComplex k H`, together with the augmentation-commutation lemmas
downstream tasks need to feed the complete-resolution `Covers`/`homologyIsoOp`
machinery.

## Key structural facts reused

* **`Rep.barComplex.isoStandardComplex k H : barComplex k H ≅ standardComplex k H`**
  (Mathlib, `Mathlib/RepresentationTheory/Homological/Resolution.lean`) — an
  honest *isomorphism* of chain complexes of representations, with degree-`n`
  component `(diagonalSuccIsoFree k H n).symm`
  (`(g₁, …, gₙ) ↦ (1, g₁, g₁g₂, …, g₁⋯gₙ)`).  This is the explicit comparison
  map the task asks for: it is `k[H]`-linear and lives entirely in nonneg
  degrees.

* The positive part of `completeStandardComplex k H` is **definitionally**
  `Rep.standardComplex k H`: `completeStandardComplex.X_ofNat` and `d_ofNat`
  hold by `rfl` (`CompleteStandardComplex.lean`).  Hence the required nonneg
  comparison between the bar resolution and the complete standard resolution is
  precisely `Rep.barComplex.isoStandardComplex`, re-indexed into `ℤ` in nonneg
  degrees.

* The augmentation `ε` of the complete standard resolution is definitionally
  `Rep.standardComplex.ε` (`completeAugmentation`, `CompleteResolutionSeam.lean`),
  and Mathlib packages the bar resolution's augmentation as
  `Rep.barResolution.π = isoStandardComplex.hom ≫ standardComplex.εToSingle₀`.
  Combining these gives the augmentation-commutation lemma
  `isoStandardComplex_hom_f_zero_comp_augmentation` below.

## Type-mismatch note (for the proof child)

`Rep.barResolution k H` is a one-sided `ProjectiveResolution` (nonneg only)
while `CompleteResolution` is a two-sided `ℤ`-indexed complex; the
`CompleteResolution.Covers` / `homologyIsoOp_..._eq_of_covers` handles are stated
for `CompleteResolution` pairs.  The comparison here therefore lives purely at
the level of the nonneg-degree part (`X (n : ℤ)` for `n : ℕ`), which is exactly
where the parent's `homologyIsoOp`↔`groupCohomologyIso` identification is read
off.
-/

@[expose] public section

-- Route P (gate p15-finite-refactor-1-6-1): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary.
attribute [local instance] Fintype.ofFinite

open CategoryTheory

universe u

namespace TateCohomology

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [Finite H]

-- blueprint.tex foundations:tate-def (Def. 1.11)
/-- The **explicit nonneg-degree comparison chain map**: the isomorphism
`Rep.barComplex k H ≅ Rep.standardComplex k H` of Mathlib, whose target is
definitionally the positive half of `completeStandardComplex k H`
(`completeStandardComplex.X_ofNat`/`d_ofNat` are `rfl`).  Exposed under a
chapter-local name as the identity-covering comparison the parent Tate
change-of-group task consumes.  It is `k[H]`-linear and lives in nonneg degrees. -/
noncomputable def completeStandardBarIso :
    Rep.barComplex k H ≅ Rep.standardComplex k H :=
  Rep.barComplex.isoStandardComplex k H

/-- The degree-`n` component of `completeStandardBarIso` lands (definitionally) in
the positive half `(completeStandardComplex k H).X (n : ℤ)`. -/
noncomputable def completeStandardBarIsoPos (n : ℕ) :
    (Rep.barComplex k H).X n ≅ (completeStandardComplex k H).X (n : ℤ) :=
  HomologicalComplex.Hom.isoApp (completeStandardBarIso k H) n
    ≪≫ eqToIso (completeStandardComplex.X_ofNat k H n).symm

omit [Finite H] in
-- blueprint.tex foundations:tate-def (Def. 1.11)
/-- **Mathlib's packaging of the bar-resolution augmentation.**  By definition of
`Rep.barResolution`, its augmentation `π` factors through the comparison
isomorphism `isoStandardComplex` and the standard-resolution augmentation
`εToSingle₀`.  Holds by `rfl`; recorded here for downstream reuse. -/
theorem barResolution_π_eq :
    (Rep.barResolution k H).π
      = (completeStandardBarIso k H).hom ≫ Rep.standardComplex.εToSingle₀ k H :=
  rfl

-- blueprint.tex foundations:restr-complete (Lemma 1.19)
set_option backward.isDefEq.respectTransparency false in
omit [Finite H] in
/-- **Augmentation commutation at degree `0`.**  The degree-`0` component of the
explicit comparison map, followed by the complete standard resolution's
augmentation `ε : X₀ ⟶ k` (`completeStandardComplex.augmentation`, definitionally
`Rep.standardComplex.ε`), equals the degree-`0` component of the bar resolution's
augmentation `π`.  This is the identity-covering condition, at the augmentation
end, in nonneg degrees. -/
theorem completeStandardBarIso_hom_f_zero_comp_augmentation :
    (completeStandardBarIso k H).hom.f 0 ≫ completeStandardComplex.augmentation k H
      = (Rep.barResolution k H).π.f 0 := by
  rw [barResolution_π_eq, HomologicalComplex.comp_f]
  have h0 : (Rep.standardComplex.εToSingle₀ k H).f 0 = Rep.standardComplex.ε k H := by
    simp [Rep.standardComplex.εToSingle₀, ChainComplex.toSingle₀Equiv]
  rw [h0]
  rfl

end TateCohomology
