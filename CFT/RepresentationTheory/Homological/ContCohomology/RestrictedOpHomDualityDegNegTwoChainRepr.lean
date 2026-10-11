/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.RestrictedOpHomDualityDegNegTwoPresentation

public import CFT.RepresentationTheory.Homological.ContCohomology.CompleteStandardHomIsoGroupHomologyChainRepr



/-!
# Chain- and cycles-level presentation of `restrictedOpHomDualityDegNegTwo` at `-2`

blueprint.tex `foundations:restr-complete` (Lemma 1.19), `foundations:shapiro`
(Prop. 1.13), `foundations:tate-def` (Def. 1.11).

This module supplies the **symmetric `homologyπ`-compatibility tool** requested by
the degree-1 Shapiro coefficient-core descent (task
`p15-degree-one-anchor-1-1`, recipe step 3 of `p15-degree-one-anchor-1`).  It is
the RHS partner of the already-existing LHS (Coind-side) compatibility
`homologyπ_completeStandardHomComplexIsoGroupHomology`
(`CompleteStandardHomIsoGroupHomologyChainRepr.lean`).

## What it does

The presentation iso `(restrictedOpHomDualityDegNegTwo A K).hom` is a homology-level
composite of four isos, none of them syntactically a `homologyMap`.  The parent's
element-level generator descent must push
`HomologicalComplex.homologyπ` of the degree-`-2` `Hom_K(-, Res A)` complex over
the *restricted* complete standard resolution **outward** through it to reach a
cycles-level map.

Using the landed `homologyMap` + reindex presentation
`restrictedOpHomDualityDegNegTwo_hom_eq_homologyMap_reindex`
(`= homologyMap δ₁ ≫ homologyMap δ₂ ≫ homologyIsoNeg.hom ≫ groupHomologyIso pos.hom`),
the two `homologyMap` factors `δ₁ = completeStdComparisonOpMapRev`,
`δ₂ = (tateComplexStandardHomIso _).inv` are pushed by
`HomologicalComplex.homologyπ_naturality`, and the single unavoidable degree-flip
reindex `homologyIsoNeg 1 (-2)` (`= tateCohomologyIsoGroupHomology _ (-2) 1` at
`Int.negSucc 1 = -2`) by the general cycles-level compatibility
`groupCohomology.homologyπ_negTateCyclesIso (Res A) 1`.  The remaining
`groupHomologyIso pos.hom` factor is *not* a `homologyMap` (it changes degree /
crosses to the coinvariantsTensor homology) and stays as an explicit
homology-level factor — exactly as the LHS partner leaves
`groupHomology.π M 1` at the end.  In the parent's actual descent it is cancelled
against the separately supplied `groupHomologyIso pos.inv`.

Deliverable:

  `homologyπ (opHom-restricted complex) (-2) ≫ restrictedOpHomDualityDegNegTwo.hom`
    `= cyclesMap δ₁ (-2) ≫ cyclesMap δ₂ (-2)`
    `    ≫ (negTateCyclesIso (Res A) 1).hom ≫ groupHomology.π (Res A) 1`
    `    ≫ (groupHomologyIso (Res A) 1 (completeStandardRestrictedPosResolution K)).hom`.

## Route note (Tate-free constraint)

The proof reuses only the presentation lemma
`restrictedOpHomDualityDegNegTwo_hom_eq_homologyMap_reindex` (built from the
standard-side Tate bridge) and the general negative-seam cycles compatibility
`groupCohomology.homologyπ_negTateCyclesIso`.  It does **not** unfold the forbidden
`C`-side Tate–Shapiro composite `tateCohomologyCoindIso` /
`homologyCoindIso_comp_tateNegIsoHomology`, so the parent's hard constraint is
respected.
-/

@[expose] public section

open CategoryTheory

namespace ContinuousCohomology

open TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
    (A : Rep.{u} k G) (K : Subgroup G) [Finite ↥K] [DecidableEq ↥K]

-- Long proof (~75 lines). Necessary? Mostly yes: the bulk is the *statements* of the two
-- local steps `hnat` and `key0`, which must spell out the giant `linearYoneda` complexes so
-- the `homologyπ` junctions match syntactically; the reasoning itself is five rewrites.
-- Extractable? `key0` is already the partner lemma `homologyπ_completeStandardHomComplexIso…`
-- re-typed; `hcmp`/`hinv` are the `asIso` characterisation of the comparison iso (one-off).
-- Constructions fine, strategy direct (peel the presentation iso factor by factor), not circular.
omit [DecidableEq G] in
-- `completeStandardHomComplex` reshape vs `(linearYoneda …).mapHomologicalComplex (down ℤ).symm`
set_option backward.isDefEq.respectTransparency.types false in
/-- **`homologyπ`-compatible presentation of `restrictedOpHomDualityDegNegTwo`
at degree `-2` (RHS partner of
`homologyπ_completeStandardHomComplexIsoGroupHomology`).**

Pushing `HomologicalComplex.homologyπ` of the degree-`-2` `Hom_K(-, Res A)` complex
over the restricted complete standard resolution outward through the presentation
iso `(restrictedOpHomDualityDegNegTwo A K).hom` yields the cycles-level composite

  `cyclesMap δ₁ (-2) ≫ cyclesMap (tateComplexStandardHomIso (Res A)).inv (-2)`
  `  ≫ (negTateCyclesIso (Res A) 1).hom ≫ groupHomology.π (Res A) 1`
  `  ≫ (groupHomologyIso (Res A) 1 (completeStandardRestrictedPosResolution K)).hom`

with `δ₁ = ((linearYoneda …).obj (Res A)).mapHomologicalComplex _).map
completeStdComparisonOpMapRev`.

The two `homologyMap` factors of the reindex presentation are peeled by
`HomologicalComplex.homologyπ_naturality`; the abstract degree-flip
`homologyIsoNeg 1 (-2)` factor is peeled by `groupCohomology.homologyπ_negTateCyclesIso
(Res A) 1` at `Int.negSucc 1 = -2`.  The trailing `groupHomologyIso pos.hom`
factor is the non-`homologyMap` degree-changing factor and is left in place
(mirroring `groupHomology.π M 1` in the LHS partner). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13)
theorem homologyπ_restrictedOpHomDualityDegNegTwo :
    (((((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A)).mapHomologicalComplex
              (ComplexShape.down ℤ).symm).obj
            ((completeStandardResolutionRestricted (k := k) K).complex.op)).homologyπ (-2 : ℤ))
        ≫ (restrictedOpHomDualityDegNegTwo A K).hom
      = HomologicalComplex.cyclesMap
            ((((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A)).mapHomologicalComplex
                (ComplexShape.down ℤ).symm).map
              (completeStdComparisonOpMapRev (k := k) (H := K))) (-2 : ℤ)
          ≫ HomologicalComplex.cyclesMap
              (tateComplexStandardHomIso (Rep.res K.subtype A)).inv (Int.negSucc 1)
          ≫ (groupCohomology.negTateCyclesIso (Rep.res K.subtype A) 1).hom
          ≫ groupHomology.π (Rep.res K.subtype A) 1
          ≫ (groupHomologyIso (Rep.res K.subtype A) 1
              (completeStandardRestrictedPosResolution (k := k) (G := G) K)).hom := by
  -- Collapse the tail `groupHomologyIso std ≫ comparisonDegOneIso.symm` of the
  -- presentation iso to a single `groupHomologyIso pos`, exposing the standard-side
  -- `completeStandardHomComplexIsoGroupHomology` LHS partner.
  set stdIso := groupHomologyIso (Rep.res K.subtype A) 1 (Rep.standardResolution k ↥K)
    with hstd
  set posIso := groupHomologyIso (Rep.res K.subtype A) 1
      (completeStandardRestrictedPosResolution (k := k) (G := G) K) with hpos
  have hcmp : (completeStandardRestrictedComparisonDegOneIso A K).hom
      = posIso.inv ≫ stdIso.hom := by
    rw [hstd, hpos,
      groupHomologyIso_completeStandardRestricted_standardResolution_eq_homologyMap,
      completeStandardRestrictedComparisonDegOneIso, asIso_hom]
  have hinv : (completeStandardRestrictedComparisonDegOneIso A K).inv
      = stdIso.inv ≫ posIso.hom := by
    rw [← cancel_epi (completeStandardRestrictedComparisonDegOneIso A K).hom,
      Iso.hom_inv_id, hcmp]
    simp
  have hsimp : (restrictedOpHomDualityDegNegTwo A K).hom
      = (CompleteResolution.homologyIsoOp
            ((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A))
            (completeStandardResolutionRestricted (k := k) K)
            (completeStandardResolution k ↥K) (-2)).hom
        ≫ (completeStandardHomComplexIsoGroupHomology (Rep.res K.subtype A)).hom
        ≫ posIso.hom := by
    rw [restrictedOpHomDualityDegNegTwo]
    simp only [Iso.trans_hom, Iso.symm_hom, hinv, ← hstd, Iso.hom_inv_id_assoc]
  -- `homologyπ` naturality through the `homologyIsoOp` factor, which is the
  -- `homologyMap` of the reverse comparison chain map `δ₁ := completeStdComparisonOpMapRev`.
  have hnat : (((((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A)).mapHomologicalComplex
            (ComplexShape.down ℤ).symm).obj
          ((completeStandardResolutionRestricted (k := k) K).complex.op)).homologyπ (-2 : ℤ))
        ≫ (CompleteResolution.homologyIsoOp
            ((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A))
            (completeStandardResolutionRestricted (k := k) K)
            (completeStandardResolution k ↥K) (-2)).hom
      = HomologicalComplex.cyclesMap
            ((((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A)).mapHomologicalComplex
                (ComplexShape.down ℤ).symm).map
              (completeStdComparisonOpMapRev (k := k) (H := K))) (-2 : ℤ)
          ≫ (((((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A)).mapHomologicalComplex
                (ComplexShape.down ℤ).symm).obj
              ((completeStandardResolution k ↥K).complex.op)).homologyπ (-2 : ℤ)) := by
    have h1 := HomologicalComplex.homologyπ_naturality
      ((((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A)).mapHomologicalComplex
          (ComplexShape.down ℤ).symm).map
        (completeStdComparisonOpMapRev (k := k) (H := K))) (-2 : ℤ)
    rw [homologyMap_completeStdComparisonOpMapRev_eq_homologyIsoOp_hom
        (Rep.res K.subtype A) (-2 : ℤ)] at h1
    exact h1
  -- The LHS (Coind-side) partner lemma, re-typed over the *raw* `(down ℤ).symm`-shaped
  -- complex (defeq to the reshaped `completeStandardHomComplex (Res A)`) and with the
  -- Tate cycles index written as `Int.negSucc 1` (defeq to `-2`, but syntactically
  -- matching `negTateCyclesIso`'s domain so no `-2`/`negSucc` seam is re-associated).
  have key0 : (((((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A)).mapHomologicalComplex
            (ComplexShape.down ℤ).symm).obj
          ((completeStandardResolution k ↥K).complex.op)).homologyπ (-2 : ℤ))
        ≫ (completeStandardHomComplexIsoGroupHomology (Rep.res K.subtype A)).hom
      = HomologicalComplex.cyclesMap
            (tateComplexStandardHomIso (Rep.res K.subtype A)).inv (Int.negSucc 1)
          ≫ (groupCohomology.negTateCyclesIso (Rep.res K.subtype A) 1).hom
          ≫ groupHomology.π (Rep.res K.subtype A) 1 :=
    homologyπ_completeStandardHomComplexIsoGroupHomology (Rep.res K.subtype A)
  -- Assemble: push `homologyπ` through `homologyIsoOp` (`hnat`, a seam-free
  -- `cyclesMap ≫ homologyπ` junction), peel the leading `cyclesMap δ₁` with `congr`,
  -- then push through `completeStandardHomComplexIsoGroupHomology` (`key0`).  The Tate
  -- cycles index is pinned to `Int.negSucc 1` so the `cyclesMap … ≫ negTateCyclesIso`
  -- junction carries no `-2`/`negSucc` seam and the closing associativity is safe.
  rw [hsimp, ← Category.assoc, hnat, Category.assoc]
  congr 1
  rw [← Category.assoc]
  rw [key0]
  rfl

end ContinuousCohomology
