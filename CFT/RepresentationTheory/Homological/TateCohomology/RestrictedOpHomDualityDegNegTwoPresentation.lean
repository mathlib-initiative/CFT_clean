/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.HomologyIsoOpRestrictedStandardDuality

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroNaturalityCoreComplete


/-!
# Foundations: `homologyMap` + reindex presentation of `restrictedOpHomDualityDegNegTwo`

blueprint.tex `foundations:restr-complete` (Lemma 1.19), `foundations:tate-def` (Def. 1.11).

## Purpose (task `profinite-cohom-…-3-1-5`, item (ii) of the parent descent)

The parent's element-level `homologyπ` generator descent
(`indCoind_coeff_alignment_pos_deg_one_inner_module`) can only push
`HomologicalComplex.homologyπ` outward through factors that are *bare
`homologyMap`s* (via `HomologicalComplex.homologyπ_naturality`) or *homology
reindex isos* (via Mathlib's `homologyπ_restrictionHomologyIso_hom/inv`).  The
homology-level iso `(restrictedOpHomDualityDegNegTwo A K).hom` blocks that push
because, as defined, it is a composite of *homology-level* isos
(`CompleteResolution.homologyIsoOp`, `completeStandardHomComplexIsoGroupHomology`,
`groupHomologyIso`, `completeStandardRestrictedComparisonDegOneIso`), none of them
syntactically a `homologyMap`.

This module discharges item (ii): it re-presents the combination that the parent
actually holds — `restrictedOpHomDualityDegNegTwo.hom` post-composed with the
positive-part `groupHomologyIso` inverse (i.e. the **peel composite**
`homologyIsoOp REST STD (-2) ≫ completeStandardHomComplexIsoGroupHomology`) — as

    homologyMap δ₁ (-2) ≫ homologyMap δ₂ (-2) ≫ (homologyIsoNeg 1 (-2)).hom

where `δ₁, δ₂` are explicit **chain maps** and `homologyIsoNeg` is the single,
genuinely unavoidable **degree-flip reindex iso** `(-2) ↔ (+1)` supplied by the
Tate `ConnectData` (`Mathlib.Algebra.Homology.Embedding.Connect`).

## Why the reindex iso cannot be a `homologyMap`

`restrictedOpHomDualityDegNegTwo` relates the degree `-2` homology of a
`ℤ`-indexed complex to the degree `+1` homology of an `ℕ`-indexed complex.
`homologyMap` preserves degree, so **no** presentation of this iso can be a pure
composite of `homologyMap`s: a degree-changing homology iso is mandatory.  The
Tate `ConnectData.homologyIsoNeg` is precisely such an iso, and it is
`(restrictionHomologyIso …).symm ≪≫ homologyMapIso (restrictionLEIso)`, whose
non-`homologyMap` half `restrictionHomologyIso` carries the Mathlib
`homologyπ`-compatibility lemmas
`HomologicalComplex.homologyπ_restrictionHomologyIso_hom` /
`…_inv` (`Mathlib.Algebra.Homology.Embedding.RestrictionHomology`).  Hence the
parent's `homologyπ` generator descent *can* be pushed through this factor — it
just needs those reindex-compatibility lemmas in addition to
`homologyπ_naturality`.

## Route note (Tate-free constraint)

The presentation reuses only the **standard-side** Tate bridge lemmas that
`completeStandardHomComplexIsoGroupHomology` is itself built from
(`tateComplexStandardHomIso`, `tateCohomologyIsoGroupHomology_eq`,
`homologyMap_completeStdComparisonOpMapRev_eq_homologyIsoOp_hom`).  It does **not**
route through the forbidden `C`-side Tate–Shapiro composite
`tateCohomologyCoindIso` / `homologyCoindIso_comp_tateNegIsoHomology` (the
circular route), so the hard constraint inherited from the parent is respected.
-/

@[expose] public section

open CategoryTheory

-- `DecidableEq G` is consumed only inside the proofs (through the standard-resolution
-- comparison lemmas), not in the statement types; keep it as a section variable.

namespace ContinuousCohomology

open TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
    (A : Rep.{u} k G) (K : Subgroup G) [Finite ↥K] [DecidableEq ↥K]

set_option linter.unusedDecidableInType false in
set_option linter.unusedSectionVars false in
/-- **`homologyMap` + reindex presentation of the peel composite (deliverable
`…-3-1-5`, item (ii)).**

The peel composite `homologyIsoOp REST STD (-2) ≫
completeStandardHomComplexIsoGroupHomology (Res A)` — which, by
`restrictedOpHomDualityDegNegTwo_hom_eq_peel_composite`, equals
`(restrictedOpHomDualityDegNegTwo A K).hom` post-composed with the positive-part
`groupHomologyIso` inverse — is presented as two explicit `homologyMap`s followed
by the single degree-flip reindex iso `homologyIsoNeg 1 (-2)` of the Tate
`ConnectData`.

Both `homologyMap` factors are pushed through by
`HomologicalComplex.homologyπ_naturality`; the final `homologyIsoNeg` factor is a
reindex iso whose `homologyπ`-compatibility is Mathlib's
`homologyπ_restrictionHomologyIso_hom/inv`.  This is exactly the shape the
parent's element-level generator descent requires.

Proof: rewrite the RHS-of-`homologyIsoOp_restricted_std_hom_seam_eq_posResolution`
form of the peel composite: `homologyIsoOp.hom` becomes `homologyMap` via
`homologyMap_completeStdComparisonOpMapRev_eq_homologyIsoOp_hom`, and the
`tateCohomologyIsoGroupHomology` factor becomes the `ConnectData` `homologyIsoNeg`
via `tateCohomologyIsoGroupHomology_eq`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11)
theorem restrictedOpHomDualityDegNegTwo_hom_comp_posInv_eq_homologyMap_reindex :
    (restrictedOpHomDualityDegNegTwo A K).hom
        ≫ (groupHomologyIso (Rep.res K.subtype A) 1
            (completeStandardRestrictedPosResolution (k := k) (G := G) K)).inv
      = HomologicalComplex.homologyMap
          ((((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A)).mapHomologicalComplex
              (ComplexShape.down ℤ).symm).map
            (completeStdComparisonOpMapRev (k := k) (H := K))) (-2)
        ≫ HomologicalComplex.homologyMap
            (tateComplexStandardHomIso (Rep.res K.subtype A)).inv (-2)
        ≫ ((tateComplexConnectData (Rep.res K.subtype A)).homologyIsoNeg 1 (-2)
            (by norm_num)).hom := by
  -- Mathlib v4.36: the `rw` chain now closes the goal by `rfl`; the former terminal
  -- `rfl` is redundant.
  rw [← homologyIsoOp_restricted_std_hom_seam_eq_posResolution,
    homologyMap_completeStdComparisonOpMapRev_eq_homologyIsoOp_hom,
    tateCohomologyIsoGroupHomology_eq]

set_option linter.unusedDecidableInType false in
/-- **`homologyMap` + reindex presentation of `restrictedOpHomDualityDegNegTwo.hom`
itself.**

Corollary of
`restrictedOpHomDualityDegNegTwo_hom_comp_posInv_eq_homologyMap_reindex`: undo the
post-composition with the positive-part `groupHomologyIso` inverse to obtain the
`.hom` directly.  Note the trailing `groupHomologyIso (…) 1 pos).hom`: this is the
non-`homologyMap` factor that reaches the degree `+1` `coinvariantsTensor`
homology codomain — in the parent's actual descent it is cancelled against the
`groupHomologyIso (…) 1 pos).inv` factor supplied separately by item (iii)
(`groupHomologyIso_comparison_eq_homologyMap`), so the effective object the parent
pushes `homologyπ` through is the peel-composite form above. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11)
theorem restrictedOpHomDualityDegNegTwo_hom_eq_homologyMap_reindex :
    (restrictedOpHomDualityDegNegTwo A K).hom
      = (HomologicalComplex.homologyMap
            ((((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A)).mapHomologicalComplex
                (ComplexShape.down ℤ).symm).map
              (completeStdComparisonOpMapRev (k := k) (H := K))) (-2)
          ≫ HomologicalComplex.homologyMap
              (tateComplexStandardHomIso (Rep.res K.subtype A)).inv (-2)
          ≫ ((tateComplexConnectData (Rep.res K.subtype A)).homologyIsoNeg 1 (-2)
              (by norm_num)).hom)
        ≫ (groupHomologyIso (Rep.res K.subtype A) 1
            (completeStandardRestrictedPosResolution (k := k) (G := G) K)).hom := by
  exact (Iso.comp_inv_eq _).mp
    (restrictedOpHomDualityDegNegTwo_hom_comp_posInv_eq_homologyMap_reindex A K)

end ContinuousCohomology
