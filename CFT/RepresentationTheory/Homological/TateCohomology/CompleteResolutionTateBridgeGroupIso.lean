/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionTateBridge

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupIso


/-!
# Foundations: positive-degree homology reduction of the complete-standard Hom complex

blueprint.tex `foundations:tate-def` (Def. 1.11).

This module supplies the **"bar leg"** of the resolution-independence crux
`foundations-10-2-5-1-1-1`: for a finite group `Γ` and coefficient module `M`,
the positive-degree homology of the contravariant `Hom_Γ(-, M)` complex over the
complete standard resolution is the ordinary group cohomology:

  `completeStandardHomComplexIsoGroupCohomology M n :`
  `    (completeStandardHomComplex M).homology (n : ℤ) ≅ groupCohomology M n`   (`n ≥ 1`).

## Packaging note (see the parent task `foundations-10-2-5-1-1-1`)

The parent's originally-suggested RHS used
`CompleteResolution.homologyIsoOp (completeStandardResolution k Γ)
<bar-resolution-as-complete> n`, which is **not** constructible: `homologyIsoOp`
compares two *complete* (ℤ-graded) resolutions, whereas Mathlib's bar/standard
resolution is an ordinary *projective* (non-negative) resolution.  Instead we
reduce the complete-standard Hom complex to group cohomology through the already
established, fully-proved chain isomorphism

  `tateComplexStandardHomIso M : tateComplex M ≅ completeStandardHomComplex M`
  (`CFT/Foundations/CompleteResolutionTateBridge.lean`),

which identifies positive-degree homology with `(tateComplex M).homology (n:ℤ)`,
and then Mathlib's Tate/group-cohomology identification
`tateCohomologyIsoGroupCohomology M n` (`CFT/Foundations/Tate.lean`, over
`TateCohomology.isoGroupCohomology`).  The Tate complex's own positive part is
built (in `TateCohomology.isoGroupCohomology`) precisely from the standard/bar
projective resolution machinery, so the composite is the desired positive-degree
reduction; and both legs are sorry-free.
-/

@[expose] public section

open CategoryTheory

namespace TateCohomology

universe u

variable {k : Type u} [CommRing k]
variable {Γ : Type u} [Group Γ] [Finite Γ] [DecidableEq Γ]

attribute [local instance] Fintype.ofFinite in
/-- **Bar leg of the resolution-independence crux.**  For `n ≥ 1`, the
positive-degree homology of the contravariant `Hom_Γ(-, M)` complex over the
complete standard resolution is the ordinary group cohomology `Hⁿ(Γ, M)`.

Built by transporting through the fully-proved chain isomorphism
`tateComplexStandardHomIso M : tateComplex M ≅ completeStandardHomComplex M`
(which identifies the homology with `(tateComplex M).homology (n:ℤ)`) followed by
Mathlib's Tate/group-cohomology identification `tateCohomologyIsoGroupCohomology`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — bar leg -/
noncomputable def completeStandardHomComplexIsoGroupCohomology
    (M : Rep k Γ) (n : ℕ) [NeZero n] :
    (completeStandardHomComplex M).homology (n : ℤ) ≅ groupCohomology M n :=
  ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) (n : ℤ)).mapIso
      (tateComplexStandardHomIso M)).symm ≪≫ tateCohomologyIsoGroupCohomology M n

attribute [local instance] Fintype.ofFinite in
/-- **Crux assembly.**  The complete-standard Hom bridge homology map, composed with the
positive-degree reduction `completeStandardHomComplexIsoGroupCohomology`, agrees with the Tate
`ConnectData` positive-degree identification `homologyIsoPos` (which is the map
`Ĥⁿ(Γ, M) → Hⁿ(Γ, M)`).

Proof: `completeStandardHomComplexIsoGroupCohomology` is defined as the transported homology iso
followed by `tateCohomologyIsoGroupCohomology`.  Its `hom` component starts with
`homologyMap (tateComplexStandardHomIso M).inv`, which cancels the leading
`homologyMap (tateComplexStandardHomIso M).hom`, leaving `tateCohomologyIsoGroupCohomology M n`,
which equals `homologyIsoPos` by `tateCohomologyIsoGroupCohomology_eq`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — crux assembly -/
theorem tateComplexStandardHomIso_homologyMap_eq_homologyIsoPos
    (M : Rep k Γ) (n : ℕ) [NeZero n] :
    ((tateComplexConnectData M).homologyIsoPos n (n : ℤ) rfl).hom
      = HomologicalComplex.homologyMap (tateComplexStandardHomIso M).hom (n : ℤ)
          ≫ (completeStandardHomComplexIsoGroupCohomology M n).hom := by
  simp only [completeStandardHomComplexIsoGroupCohomology,
    ← HomologicalComplex.homologyFunctor_map (ModuleCat k) (ComplexShape.up ℤ) (n : ℤ),
    ← Functor.mapIso_hom, tateCohomologyIsoGroupCohomology_eq]
  exact (Iso.hom_inv_id_assoc _ _).symm

end TateCohomology
