/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardHomConnectData

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroGlue


/-!
# Foundations: resolution-independence bridge for the complete-standard Hom complex

blueprint.tex `foundations:tate-def` (Def. 1.11).

The positive-degree reduction
`completeStandardHomComplexIsoGroupCohomology M n :
  (completeStandardHomComplex M).homology (n : ℤ) ≅ groupCohomology M n`
(`CFT/Foundations/CompleteResolutionTateBridgeGroupIso.lean`) is built through the
Tate route.  This module shows it factors through Mathlib's *bar-resolution*
comparison `groupCohomologyIso M n (Rep.barResolution k Γ)` via the explicit
identity-covering comparison chain map `Rep.barComplex.isoStandardComplex`
(transported contravariantly through `linearYonedaObj` by `linYonedaObjMapIso`).

Concretely (`completeStandardHomComplexIsoGroupCohomology_eq_barComparison`):

  `(completeStandardHomComplexIsoGroupCohomology M n).hom`
  `  = (csHomComplexHomologyIsoPos M n).hom`
  `      ≫ homologyMap (linYonedaObjMapIso (barComplex.isoStandardComplex) M).hom n`
  `      ≫ (groupCohomologyIso M n (Rep.barResolution k Γ)).inv`

i.e. the Tate-built comparison agrees with Mathlib's bar-resolution comparison
after transporting along the explicit comparison map.

This is the single-group resolution-independence infrastructure that the
cross-group commutation `foundations-10-2-5-1-1-2-1-3-1-5` was blocked on.  It
refers to no cross-group / coind / `Theta` data.

## Ingredients

* `tateComplexStandardHomIso_homologyMap_eq_homologyIsoPos`
  (`CompleteResolutionTateBridgeGroupIso.lean`) unfolds the Tate leg of
  `completeStandardHomComplexIsoGroupCohomology`.
* `tateComplexStandardHomIso_hom_homologyMap_reindex`
  (`CompleteStandardHomConnectData.lean`) supplies the ℤ→ℕ positive-degree
  reindex of the bridge homology map.
* `groupCohomologyIso_barResolution_hom` (`ShapiroGlue.lean`) collapses the
  bar-side comparison `groupCohomologyIso M n (barResolution k Γ)` to the homology
  map of `groupCohomology.inhomogeneousCochainsIso M`.
* `inhomogeneousCochainsStandardHomIso` (`CompleteResolutionTateBridge.lean`) is
  `inhomogeneousCochainsIso ≪≫ (linYonedaObjMapIso barComplex.isoStandardComplex).symm`.
-/

@[expose] public section

open CategoryTheory

namespace TateCohomology

universe u

variable {k : Type u} [CommRing k]
variable {Γ : Type u} [Group Γ] [Finite Γ] [DecidableEq Γ]

attribute [local instance] Fintype.ofFinite in
/-- **Resolution-independence bridge.**  The positive-degree reduction
`completeStandardHomComplexIsoGroupCohomology M n` (built via the Tate route)
factors through Mathlib's bar-resolution comparison
`groupCohomologyIso M n (Rep.barResolution k Γ)` via the explicit comparison chain
map `Rep.barComplex.isoStandardComplex` (transported contravariantly through
`linearYonedaObj`).

Proof route (single-group throughout):
* `tateComplexStandardHomIso_homologyMap_eq_homologyIsoPos` gives
  `homologyIsoPos(tate).hom = homologyMap (bridge).hom (n:ℤ) ≫ G` (`G` the reduction);
* the reindex handle rewrites `homologyMap (bridge).hom (n:ℤ)` as
  `homologyIsoPos(tate).hom ≫ homologyMap (posBridge).hom n ≫ (csHomComplexHomologyIsoPos).inv`;
* cancelling `homologyIsoPos(tate).hom` yields
  `G = (csHomComplexHomologyIsoPos).hom ≫ homologyMap (posBridge).inv n`;
* unfolding `posBridge = inhomogeneousCochainsIso ≪≫ (linYonedaObjMapIso …).symm` and
  applying `groupCohomologyIso_barResolution_hom` turns the `inhomogeneousCochainsIso`
  leg into `(groupCohomologyIso …).inv`, leaving the comparison map.
-- blueprint.tex foundations:tate-def (Def. 1.11) — resolution-independence bridge -/
theorem completeStandardHomComplexIsoGroupCohomology_eq_barComparison
    (M : Rep k Γ) (n : ℕ) [NeZero n] :
    (completeStandardHomComplexIsoGroupCohomology M n).hom
      = (csHomComplexHomologyIsoPos M n).hom
          ≫ HomologicalComplex.homologyMap
              (linYonedaObjMapIso (Rep.barComplex.isoStandardComplex k Γ) M).hom n
          ≫ (groupCohomologyIso M n (Rep.barResolution k Γ)).inv := by
  have key1 := tateComplexStandardHomIso_homologyMap_eq_homologyIsoPos M n
  have key2 := tateComplexStandardHomIso_hom_homologyMap_reindex M n
  -- `key1 : homologyIsoPos(tate).hom = homologyMap (bridge).hom (n:ℤ) ≫ G`
  -- `key2 : homologyMap (bridge).hom (n:ℤ) = homologyIsoPos(tate).hom ≫ (F ≫ Cinv)`
  -- Invert `key1` (the tate homology map is an iso) to solve for `G`.
  have hGeq :
      (completeStandardHomComplexIsoGroupCohomology M n).hom
        = (HomologicalComplex.homologyMapIso (tateComplexStandardHomIso M) (n : ℤ)).inv
            ≫ ((tateComplexConnectData M).homologyIsoPos n (n : ℤ) rfl).hom := by
    refine (Iso.eq_inv_comp _).mpr ?_
    rw [HomologicalComplex.homologyMapIso_hom]
    exact key1.symm
  -- `key2` says the tate homology iso factors as `homologyIsoPos(tate) ≪≫ S`,
  -- where `S = homologyMapIso (bridge) n ≪≫ (csHomComplexHomologyIsoPos M n).symm`.
  have hTiso :
      HomologicalComplex.homologyMapIso (tateComplexStandardHomIso M) (n : ℤ)
        = ((tateComplexConnectData M).homologyIsoPos n (n : ℤ) rfl)
            ≪≫ (HomologicalComplex.homologyMapIso (inhomogeneousCochainsStandardHomIso M) n
                ≪≫ (csHomComplexHomologyIsoPos M n).symm) := by
    apply Iso.ext
    simp only [Iso.trans_hom, HomologicalComplex.homologyMapIso_hom, Iso.symm_hom]
    exact key2
  -- Substitute and cancel `homologyIsoPos(tate)` to identify `G` with `S.inv`.
  have hG :
      (completeStandardHomComplexIsoGroupCohomology M n).hom
        = (HomologicalComplex.homologyMapIso (inhomogeneousCochainsStandardHomIso M) n
            ≪≫ (csHomComplexHomologyIsoPos M n).symm).inv := by
    rw [hGeq, hTiso, Iso.trans_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hG, Iso.trans_inv, Iso.symm_inv, HomologicalComplex.homologyMapIso_inv]
  congr 1
  -- `homologyMap (inhomogeneousCochainsStandardHomIso M).inv n`
  --   = homologyMap (linYonedaObjMapIso …).hom n ≫ (groupCohomologyIso …).inv
  simp only [inhomogeneousCochainsStandardHomIso, Iso.trans_inv, Iso.symm_inv,
    HomologicalComplex.homologyMap_comp]
  congr 1
  -- `homologyMap (inhomogeneousCochainsIso M).inv n = (groupCohomologyIso …).inv`
  have hiso : groupCohomologyIso M n (Rep.barResolution k Γ)
      = HomologicalComplex.homologyMapIso (groupCohomology.inhomogeneousCochainsIso M) n := by
    apply Iso.ext
    rw [groupCohomologyIso_barResolution_hom, HomologicalComplex.homologyMapIso_hom]
  rw [hiso, HomologicalComplex.homologyMapIso_inv]

end TateCohomology
