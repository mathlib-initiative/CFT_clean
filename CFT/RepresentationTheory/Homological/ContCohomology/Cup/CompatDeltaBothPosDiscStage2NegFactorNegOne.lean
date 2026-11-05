/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2NegFactor

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2PassNegOneBridge


/-!
# Route-(1) final assembly — stage 2c, degree `-1` (`N = 0`) twin

blueprint.tex `prop:profinite-cup-compat` (v'-β) proof body (continuous-cochain
route (1)) / `cup:delta-both` (a) / `cup:tate` / `profinite-cohom:deflation-chain`.

This module is the **`N = 0` twin** of
`CFT/ProfiniteCup/CompatDeltaBothPosDiscStage2NegFactor.lean` (stage 2c:
`negAlpha_eq_tateProfiniteπ` and `negConn_eq_tateProfiniteπ_tateProfiniteδ`).

Stage 2c identifies the two negative layer-`W` classes with the layer-`W` limit
projections (`tateProfiniteπ`) of the whole-group integral profinite Tate
connecting data of `α`.  At `N = 0` the degrees are `-1` (representative factor)
and `0` (connecting factor), so both identifications go through the
**norm-kernel / `nkNegOneCochain`** presentation (`groupCohomology.tateNegOneClass`)
instead of the complete-resolution `tateNegClass` model (which is invalid at
`N = 0`).

## Main results

* `negAlpha_eq_tateNegOneClass_negOne` — the representative factor: the layer-`W`
  class `tateNegOneClass (Rep.quotientToInvariants T.X₃ W) a ha` equals the layer-`W` limit
  projection `(tateProfiniteπ T.X₃ (-1) hi W).hom α`.  This is exactly the stage-1
  bundle identity `hyclass` carried through the packages (the `N = 0` analog of
  `negAlpha_eq_tateProfiniteπ`).
* `negConn_layer_eq_tateδ_negOne` — the **finite-layer descent** (the sole
  genuinely new obligation): the layer-`W` class of the degree-`0` connecting
  cochain `b_conn` equals `tateδ (layerShortExact … W) (-1)` applied to the
  degree-`-1` class `tateNegOneClass (Rep.quotientToInvariants T.X₃ W) a ha`.  Reuses the
  degree-generic core `deflLayerClass_eq_tateδ_of` (`NegFactor.lean`) instantiated
  at `n = -1`, `za := tateNegOneHomCycle (Rep.quotientToInvariants T.X₃ W) a ha`, feeding the
  cochain-to-class bridge `nkNegOneCochain_eq_iCycles_tateNegOneHomCycle`
  (`CompatDeltaBothPosDiscStage2PassNegOneBridge.lean`) and the comparison-bridge
  representative `tateCohomologyIsoLinearYonedaHomology_tateNegOneClass`
  (`CFT/Cup/TateExplicit.lean`).
* `negConn_eq_tateProfiniteπ_tateProfiniteδ_negOne` — the connecting factor:
  `deflLayerClass (Rep.quotientToInvariants T.X₁ W) 0 b_conn hcb` equals the layer-`W` limit
  projection `(tateProfiniteπ T.X₁ 0 hi' W).hom ((tateProfiniteδ T … (-1)).hom α)`
  of the whole-group Tate connecting class of `α` at degree `-1`, for `W ≤ UT`.
  Verbatim `N ≥ 1` mirror using `tateProfiniteδ_neg` (`TateLES.lean:1701`) and the
  layer commutation `tateProfiniteδNeg_comp_π`.

## Degree bookkeeping

The negative cochain `nkNegOneCochain (Rep.quotientToInvariants T.X₃ W) a` forces `b_lift` to sit
at `Int.negSucc 0` (`= -1`); the connecting cochain `b_conn` and everything on the
`tateProfinite`/`tateCohomology` side use the reduced degrees `-1` and `0`.  The
descent instantiates the degree-generic core at `n = -1` (keeping the
comparison-bridge inputs syntactically at `-1`) and lets `refine` reconcile the
`Int.negSucc 0`/`-1` cochain degrees by defeq.

Faithful to blueprint `prop:profinite-cup-compat` (v'-β) / `cup:tate` /
`profinite-cohom:deflation-chain`.  GOTCHAs: universe-0 `G`; qualify
`ContinuousCohomology.IsDiscrete`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace ContinuousCohomology

open TateCohomology ContinuousCohomology groupCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

open scoped Classical in
/-- **Negative representative factor `NEGα` (stage 2c, `N = 0` / norm-kernel).**
The layer-`W` norm-kernel class
`groupCohomology.tateNegOneClass (Rep.quotientToInvariants T.X₃ W) a ha`
is the layer-`W` limit projection `tateProfiniteπ` of the whole-group class `α`
at degree `-1`.  This is exactly the stage-1 bundle identity `hyclass`; it is
exposed here under a name matching the stage-2c deliverable, the `N = 0` analog
of `negAlpha_eq_tateProfiniteπ`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / cf:tate-les-lc (degree -1)
theorem negAlpha_eq_tateNegOneClass_negOne (T : ShortComplex (Rep ℤ G))
    (hi : (-1 : ℤ) ≤ 0) (W : OpenNormalSubgroup G)
    (α : tateProfinite T.X₃ (-1))
    (a : Rep.quotientToInvariants T.X₃ (W : Subgroup G))
    (ha : (TateCohomology.normCoinvariantsToInvariants
            (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).hom
            (((Rep.coinvariantsMk ℤ (G ⧸ (W : Subgroup G))).app
                (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).hom a) = 0)
    (hyclass : (tateProfiniteπ T.X₃ (-1) hi W).hom α
        = groupCohomology.tateNegOneClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a ha) :
    groupCohomology.tateNegOneClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a ha
      = (tateProfiniteπ T.X₃ (-1) hi W).hom α :=
  hyclass.symm

section NegFactorAssembly

-- Route P (p15-finite-refactor-7): hypothesis binder [Fintype _] -> [Finite _];
-- enumerations required by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- `Fintype` out of `[Finite]`: `port-source` carried a section-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` supplies the same `Fintype.ofFinite` datum (idiom of
-- `CFT/ProfiniteCup/DeflationFiberSum.lean`).
noncomputable local instance instFintypeOfFiniteCDBPS2NFNO (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {H : Type} [Group H] [Finite H] [DecidableEq H]

/-- Applying `forget₂ (ModuleCat ℤ) Ab` to a morphism and evaluating at an element
agrees with evaluating the underlying linear map; local copy. -/
private lemma forget₂Ab_apply₄ {M N : ModuleCat ℤ} (f : M ⟶ N) (x : M) :
    (forget₂ (ModuleCat ℤ) Ab).map f x = f.hom x := rfl

omit [DecidableEq H] in
/-- The differential of `homCochainComplex` is precomposition with the resolution
differential; local copy of the `private` `homCochainComplex_d_hom'`. -/
private lemma homCochainComplex_d_hom₄ (A : Rep ℤ H) (i j : ℤ)
    (u : (groupCohomology.homCochainComplex A).X i) :
    ((groupCohomology.homCochainComplex A).d i j).hom u
      = (completeStandardComplex ℤ H).d j i ≫ u := by
  simp only [groupCohomology.homCochainComplex, ChainComplex.linearYonedaObj_d]
  rfl

end NegFactorAssembly

open scoped Classical in
attribute [local implicit_reducible] CategoryTheory.linearYoneda ChainComplex.linearYonedaObj in
/-- **Finite-layer descent of the negative connecting factor (stage 2c crux,
`N = 0` / norm-kernel).**  The layer-`W` class of the degree-`0` connecting cochain
`b_conn` (`deflLayerClass … 0 b_conn hcb = homologyπ b_conn`) equals the
finite-layer Tate connecting map `tateδ (layerShortExact T … W) (-1)` applied to
the degree-`-1` norm-kernel class `tateNegOneClass (Rep.quotientToInvariants T.X₃ W) a ha`.

`b_conn` is the completeStandardComplex/`homCochainComplex`-model snake connecting
representative for the norm-kernel element `a`: the stage-1 relations `hbg`
(`b_lift ≫ g^W = nkNegOneCochain … a`, a lift of the cochain of `NEGα` along
`Hom_G(X_•, T.g^W)`) and `hbf` (`b_conn ≫ f^W = ∂ ≫ b_lift`, the pullback of
`∂ b_lift` along `Hom_G(X_•, T.f^W)`) are exactly the snake-lemma lift/pullback
data feeding the degree-generic descent `deflLayerClass_eq_tateδ_of`
(`NegFactor.lean`).  The `N = 0` reconciliation of the norm-kernel cochain
`nkNegOneCochain … a` with the `homCochainComplex`-cycle
`iCycles (tateNegOneHomCycle … a ha)` is the landed bridge
`nkNegOneCochain_eq_iCycles_tateNegOneHomCycle`
(`CompatDeltaBothPosDiscStage2PassNegOneBridge.lean`). -/
-- blueprint.tex cup:tate (proof) + cf:tate-les-lc (degree -1) — finite-layer connecting rep
theorem negConn_layer_eq_tateδ_negOne (T : ShortComplex (Rep ℤ G)) (hT : T.ShortExact)
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (W : OpenNormalSubgroup G) (hWU : (W : Subgroup G) ≤ (UT : Subgroup G))
    (a : Rep.quotientToInvariants T.X₃ (W : Subgroup G))
    (ha : (TateCohomology.normCoinvariantsToInvariants
            (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).hom
            (((Rep.coinvariantsMk ℤ (G ⧸ (W : Subgroup G))).app
                (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).hom a) = 0)
    (b_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (Int.negSucc 0)
        ⟶ Rep.quotientToInvariants T.X₂ (W : Subgroup G))
    (b_conn : (groupCohomology.homCochainComplex (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).X
        (-1 + 1))
    (hbg : b_lift ≫ fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G)
        = nkNegOneCochain (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a)
    (hbf : ((groupCohomology.homCochainComplexMap
          (fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G))).f (-1 + 1)).hom b_conn
        = ((groupCohomology.homCochainComplex (Rep.quotientToInvariants T.X₂ (W : Subgroup G))).d
            (-1) (-1 + 1)).hom b_lift)
    (hcb : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).d
          (-1 + 1) (-1 + 1 + 1)) b_conn = 0) :
    deflLayerClass (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) (-1 + 1) b_conn hcb
      = (TateCohomology.δ (layerShortExact T hT UT hT₁ hT₂ hT₃ W hWU) (-1)).hom
          (groupCohomology.tateNegOneClass
            (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a ha) := by
  classical
  set hS := layerShortExact T hT UT hT₁ hT₂ hT₃ W hWU with hSeq
  -- Instantiate the general finite-layer descent at the layer short exact sequence,
  -- with `za := tateNegOneHomCycle` (degree `-1`) and `α := tateNegOneClass`.
  refine deflLayerClass_eq_tateδ_of (H := G ⧸ (W : Subgroup G)) hS (-1)
    (groupCohomology.tateNegOneHomCycle (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a ha)
    (groupCohomology.tateNegOneClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a ha)
    b_lift b_conn ?_ ?_ hbf ?_ hcb
  · -- hαclass: the comparison-bridge class of `tateNegOneClass` is `homologyπ za`
    exact groupCohomology.tateCohomologyIsoLinearYonedaHomology_tateNegOneClass
      (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a ha
  · -- hlift: `b_lift` lifts `iCycles za` along `Hom(X_•, g^W)`
    change ((groupCohomology.homCochainComplexMap
        (fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G))).f (-1)).hom b_lift
      = ((homCochainComplex (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).iCycles (-1)).hom
        (groupCohomology.tateNegOneHomCycle (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a ha)
    rw [groupCohomology.homCochainComplexMap_f_hom_apply,
      -- cochain-to-class bridge, landed in CompatDeltaBothPosDiscStage2PassNegOneBridge
      ← nkNegOneCochain_eq_iCycles_tateNegOneHomCycle
        (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a ha]
    exact hbg
  · -- hcoc: `b_conn` is a cocycle (`.hom` form at `d (n+1) (n+2)`)
    change ((groupCohomology.homCochainComplex (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).d
        (-1 + 1) (-1 + 1 + 1)).hom b_conn = 0
    rw [← forget₂Ab_apply₄]
    exact hcb

open scoped Classical in
/-- **Negative connecting factor `NEGCONN` (stage 2c, `N = 0` / norm-kernel).**
The layer-`W` class of the degree-`0` connecting cochain `b_conn` equals the
layer-`W` limit projection `tateProfiniteπ` of the whole-group integral profinite
Tate connecting class `(tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (-1)).hom α` of `α`.

Glue (verbatim `N ≥ 1` mirror, adapted to degree `-1`): the finite-layer descent
`negConn_layer_eq_tateδ_negOne` reduces `NEGCONN` to `tateδ (layerShortExact … W)
(-1)` of `NEGα = tateNegOneClass … a ha`; `hyclass` rewrites `NEGα` as
`(tateProfiniteπ … W).hom α`; on `i = -1 ≤ -1` the whole-group `tateProfiniteδ T`
is its negative branch (`tateProfiniteδ_neg`); and the layer commutation
`tateProfiniteδNeg_comp_π` (available since `W ≤ UT`) turns
`tateδ (layerShortExact … W)` after `tateProfiniteπ` into `tateProfiniteπ` after
`tateProfiniteδNeg`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / cf:tate-les-lc / profinite-cohom:deflation-chain
theorem negConn_eq_tateProfiniteπ_tateProfiniteδ_negOne (T : ShortComplex (Rep ℤ G))
    (hT : T.ShortExact) (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (hi : (-1 : ℤ) ≤ 0) (hi' : (-1 + 1 : ℤ) ≤ 0)
    (W : OpenNormalSubgroup G) (hWU : (W : Subgroup G) ≤ (UT : Subgroup G))
    (α : tateProfinite T.X₃ (-1))
    (a : Rep.quotientToInvariants T.X₃ (W : Subgroup G))
    (ha : (TateCohomology.normCoinvariantsToInvariants
            (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).hom
            (((Rep.coinvariantsMk ℤ (G ⧸ (W : Subgroup G))).app
                (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).hom a) = 0)
    (b_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (Int.negSucc 0)
        ⟶ Rep.quotientToInvariants T.X₂ (W : Subgroup G))
    (b_conn : (groupCohomology.homCochainComplex (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).X
        (-1 + 1))
    (hbg : b_lift ≫ fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G)
        = nkNegOneCochain (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a)
    (hbf : ((groupCohomology.homCochainComplexMap
          (fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G))).f (-1 + 1)).hom b_conn
        = ((groupCohomology.homCochainComplex (Rep.quotientToInvariants T.X₂ (W : Subgroup G))).d
            (-1) (-1 + 1)).hom b_lift)
    (hcb : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).d
          (-1 + 1) (-1 + 1 + 1)) b_conn = 0)
    (hyclass : (tateProfiniteπ T.X₃ (-1) hi W).hom α
        = groupCohomology.tateNegOneClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a ha) :
    deflLayerClass (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) (-1 + 1) b_conn hcb
      = (tateProfiniteπ T.X₁ (-1 + 1) hi' W).hom
          ((tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (-1)).hom α) := by
  -- Finite-layer descent: `NEGCONN = tateδ (layerShortExact … W) (-1) (NEGα)`.
  rw [negConn_layer_eq_tateδ_negOne T hT UT hT₁ hT₂ hT₃ W hWU a ha b_lift b_conn hbg hbf hcb,
    ← hyclass]
  -- Whole-group `δ` reduces to its negative branch on `i = -1 ≤ -1`.
  rw [tateProfiniteδ_neg T hT UT hT₁ hT₂ hT₃ (-1) (by norm_num)]
  -- Layer commutation `δNeg ≫ π = π ≫ tateδ (layerShortExact … W)`, applied to `α`.
  have happ := congrArg (fun m => m.hom α)
    (tateProfiniteδNeg_comp_π T hT UT hT₁ hT₂ hT₃ (-1) (by norm_num) ⟨W, hWU⟩)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  exact happ.symm

end ContinuousCohomology
