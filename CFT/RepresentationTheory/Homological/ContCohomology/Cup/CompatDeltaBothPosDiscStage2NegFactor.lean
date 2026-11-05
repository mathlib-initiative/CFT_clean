/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2Pass

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeflLayerBotRelabel

public import CFT.RepresentationTheory.Homological.ContCohomology.TateLES


/-!
# Route-(1) final assembly — stage 2c: identify the negative connecting factor

blueprint.tex `prop:profinite-cup-compat` (v'-β) proof body (continuous-cochain
route, L6380–L6500) / `cup:delta-both` (a) / `cup:tate` /
`profinite-cohom:deflation-chain`.

This module is **stage 2c** (`dual-5-2-2-4-3-compat-lc-3-3-1-4-2-3`) of the
route-(1) final assembly.  Stage 2a (`…-4-2-1`,
`CompatDeltaBothPosDiscStage2Pass.lean`) produced, at a fixed open normal `W`,
the layer-`W` negative-side classes

* `NEGα    = groupCohomology.tateNegClass (Rep.quotientToInvariants T.X₃ W) N y hy`
  (the class of the negative deflation cochain), and
* `NEGCONN = deflLayerClass (Rep.quotientToInvariants T.X₁ W) (Int.negSucc N + 1) b_conn hcb`
  (`= homologyπ b_conn`, the class of the negative connecting cochain).

Stage 2c identifies these two classes with the layer-`W` limit projections
(`tateProfiniteπ`) of the whole-group integral profinite Tate connecting data of
`α`:

* **`NEGα` factor** — `NEGα = (tateProfiniteπ T.X₃ (Int.negSucc N) hi W).hom α`;
  this is *exactly* the stage-1 bundle identity `hyclass`, carried through the
  `Stage1Output`/`Stage2aOutput` packages, so it is available directly
  (`negAlpha_eq_tateProfiniteπ`).
* **`NEGCONN` factor** — `NEGCONN` equals the layer-`W` limit projection of the
  whole-group Tate connecting class `(tateProfiniteδ T hT UT hT₁ hT₂ hT₃
  (Int.negSucc N)).hom α`, via:
  - `tateProfiniteδ_neg` (`TateLES.lean:1701`): on the range `i ≤ -1` the
    whole-group `tateProfiniteδ T` reduces to its negative branch
    `tateProfiniteδNeg`;
  - `tateProfiniteδNeg_comp_π` (`TateConnecting.lean:234`): the layer commutation
    `δNeg ≫ π_W = π_W ≫ tateδ (layerShortExact … W)` for `W ≤ UT`, so the layer
    projection of the whole-group connecting class is the finite-layer Tate
    connecting map `tateδ` applied to the layer projection of `α`;
  - `hyclass`: that layer projection of `α` is `NEGα`;
  - the finite-layer descent `negConn_layer_eq_tateδ` (the class of the
    connecting cochain `b_conn` equals `tateδ (layerShortExact … W)` of `NEGα`),
    carried below as the sole remaining obligation of this task.

## The `W ≤ UT` hypothesis

The layer commutation `tateProfiniteδNeg_comp_π` is only available for layers
`W ≤ UT` (below the trivializing subgroup of `T`).  The stage-1 producer
`profiniteCup_delta_both_posDisc_neg_stage1` *does* select `W ≤ UT`, but the
current `Stage1Output`/`Stage2aOutput` packages **discard** the `W ≤ UT` witness.
The identification lemmas here therefore take `hWU : (W : Subgroup G) ≤
(UT : Subgroup G)` as an explicit hypothesis; the stage-2 packaging (`…-4-2-4`)
will need `Stage1Output`/`Stage2aOutput` to additionally carry the `W ≤ UT`
witness (filed as a follow-up).

Faithful to blueprint `prop:profinite-cup-compat` (v'-β) / `cup:tate` /
`profinite-cohom:deflation-chain`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace ContinuousCohomology

open TateCohomology ContinuousCohomology groupCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
open scoped Classical in
/-- **Negative representative factor `NEGα` (stage 2c).**  The layer-`W` class of
the negative deflation cochain,
`groupCohomology.tateNegClass (Rep.quotientToInvariants T.X₃ W) N y hy`,
is the layer-`W` limit projection `tateProfiniteπ` of the whole-group class `α`.
This is exactly the stage-1 bundle identity `hyclass`; it is exposed here under a
name matching the stage-2c deliverable so the packaging child `…-4-2-4` can cite
it directly. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / cf:tate-les-lc (negative range)
theorem negAlpha_eq_tateProfiniteπ (T : ShortComplex (Rep ℤ G)) (N : ℕ) [NeZero N]
    (hi : (Int.negSucc N : ℤ) ≤ 0) (W : OpenNormalSubgroup G)
    (α : tateProfinite T.X₃ (Int.negSucc N))
    (y : Rep.EquivariantValueFun (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
        (Fin (N + 1) → G ⧸ (W : Subgroup G)))
    (hy : TateCohomology.IsCompleteResolutionCocycle
        (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y)
    (hyclass : (tateProfiniteπ T.X₃ (Int.negSucc N) hi W).hom α
        = groupCohomology.tateNegClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y hy) :
    groupCohomology.tateNegClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y hy
      = (tateProfiniteπ T.X₃ (Int.negSucc N) hi W).hom α :=
  hyclass.symm

/-! ## Assembly helpers for the stage-2c crux

The cochain reconciliation KEY input
`botRelabelNegCochain_eq_componentNegEquiv_reduce` is now provided upstream in
`ContinuousCohomology.CompatDeltaBothPosDiscStage2Pass` (imported); it is consumed
below to identify the `b_lift` lift of `iCycles (tateNegClassHomCochainCycle …)`. -/

section NegFactorAssembly

-- Route P (p15-finite-refactor-7): hypothesis binder [Fintype _] -> [Finite _];
-- enumerations required by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- `Fintype` out of `[Finite]`: `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` supplies the same `Fintype.ofFinite` datum (idiom of
-- `CFT/ProfiniteCup/DeflationFiberSum.lean`).
noncomputable local instance instFintypeOfFiniteCDBPS2NF (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {H : Type} [Group H] [Finite H] [DecidableEq H]

/-- Applying `forget₂ (ModuleCat ℤ) Ab` to a morphism and evaluating at an element
agrees with evaluating the underlying linear map; local copy. -/
private lemma forget₂Ab_apply₃ {M N : ModuleCat ℤ} (f : M ⟶ N) (x : M) :
    (forget₂ (ModuleCat ℤ) Ab).map f x = f.hom x := rfl

omit [DecidableEq H] in
/-- The differential of `homCochainComplex` is precomposition with the resolution
differential; local copy of the `private` `homCochainComplex_d_hom'`. -/
private lemma homCochainComplex_d_hom₃ (A : Rep ℤ H) (i j : ℤ)
    (u : (groupCohomology.homCochainComplex A).X i) :
    ((groupCohomology.homCochainComplex A).d i j).hom u
      = (completeStandardComplex ℤ H).d j i ≫ u := by
  simp only [groupCohomology.homCochainComplex, ChainComplex.linearYonedaObj_d]
  rfl

omit [DecidableEq H] in
open scoped Classical in
/-- **General finite-layer connecting-cochain descent.**  For a short exact
sequence `SA` of `H`-modules (`H` finite), a degree-`n` `homCochainComplex SA.X₃`
cycle `za` whose comparison-bridge class is a given `α ∈ Ĥⁿ(SA.X₃)`, a lift
`a_lift` of `iCycles za` along `Hom(X_•, SA.g)`, and a pullback `a_conn` along
`Hom(X_•, SA.f)` of `∂ a_lift`, the layer class `deflLayerClass SA.X₁ (n+1) a_conn`
of the connecting cochain equals `tateδ SA α`.

This is the resolution-independent core: `homComplexδ_homologyπ` computes the
Hom-complex snake connecting map on `homologyπ za`, and `tateδ_bridge_compat`
identifies it (through the comparison bridge) with `tateδ`. -/
-- blueprint.tex cup:tate (proof) + cf:tate-les-lc (negative range)
theorem deflLayerClass_eq_tateδ_of {SA : ShortComplex (Rep ℤ H)} (hSA : SA.ShortExact)
    (n : ℤ) (za : (groupCohomology.homCochainComplex SA.X₃).cycles n)
    (α : tateCohomology SA.X₃ n)
    (a_lift : (groupCohomology.homCochainComplex SA.X₂).X n)
    (a_conn : (groupCohomology.homCochainComplex SA.X₁).X (n + 1))
    (hαclass : (groupCohomology.tateCohomologyIsoLinearYonedaHomology SA.X₃ n).hom.hom α
        = ((groupCohomology.homCochainComplex SA.X₃).homologyπ n).hom za)
    (hlift : ((groupCohomology.homCochainComplexMap SA.g).f n).hom a_lift
        = ((groupCohomology.homCochainComplex SA.X₃).iCycles n).hom za)
    (hconn : ((groupCohomology.homCochainComplexMap SA.f).f (n + 1)).hom a_conn
        = ((groupCohomology.homCochainComplex SA.X₂).d n (n + 1)).hom a_lift)
    (hcoc : ((groupCohomology.homCochainComplex SA.X₁).d (n + 1) (n + 2)).hom a_conn = 0)
    (hcb : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex SA.X₁).d (n + 1) (n + 1 + 1)) a_conn = 0) :
    deflLayerClass SA.X₁ (n + 1) a_conn hcb
      = (TateCohomology.δ hSA n).hom α := by
  -- injectivity of the comparison bridge in degree `n+1`
  have hb1 : Function.Injective
      ⇑(groupCohomology.tateCohomologyIsoLinearYonedaHomology SA.X₁ (n + 1)).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hb1
  -- bridge compatibility of `tateδ` with `homComplexδ`, evaluated at `α`
  have hcompat :
      (groupCohomology.tateCohomologyIsoLinearYonedaHomology SA.X₁ (n + 1)).hom.hom
          ((TateCohomology.δ hSA n).hom α)
        = (groupCohomology.homComplexδ hSA n).hom
            ((groupCohomology.tateCohomologyIsoLinearYonedaHomology SA.X₃ n).hom.hom α) := by
    have h := congrArg (fun m => m.hom α) (groupCohomology.tateδ_bridge_compat hSA n)
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h
  -- snake representative of `homComplexδ` on `homologyπ za`
  have hsnake := groupCohomology.homComplexδ_homologyπ hSA n za a_lift hlift a_conn hconn hcoc
  -- compute both sides
  change ⇑(groupCohomology.tateCohomologyIsoLinearYonedaHomology SA.X₁ (n + 1)).hom
      (deflLayerClass SA.X₁ (n + 1) a_conn hcb)
    = ⇑(groupCohomology.tateCohomologyIsoLinearYonedaHomology SA.X₁ (n + 1)).hom
      ((TateCohomology.δ hSA n).hom α)
  rw [hcompat, hαclass, hsnake]
  unfold deflLayerClass
  rw [ModuleCat.hom_inv_apply]
  -- the two `cyclesMk a_conn` differ only in the (erased) next-index proof and the
  -- `.hom`/`forget₂`-form cocycle witness; both are definitionally equal.
  rfl

end NegFactorAssembly

omit [TotallyDisconnectedSpace G] in
open scoped Classical in
attribute [local implicit_reducible] CategoryTheory.linearYoneda ChainComplex.linearYonedaObj in
/-- **Finite-layer descent of the negative connecting factor (stage 2c crux).**
The layer-`W` class of the negative connecting cochain `b_conn`
(`deflLayerClass … b_conn hcb = homologyπ b_conn`) equals the finite-layer Tate
connecting map `tateδ (layerShortExact T … W)` applied to the class `NEGα`
(`groupCohomology.tateNegClass (Rep.quotientToInvariants T.X₃ W) N y hy`).

`b_conn` is the completeStandardComplex/`homCochainComplex`-model snake connecting
representative for the cocycle `y`: the stage-1 relations `hbg`
(`b_lift ≫ g^W = botRelabelNegCochain … y`, a lift of the cochain of `NEGα` along
`Hom_G(X_•, T.g^W)`) and `hbf` (`b_conn ≫ f^W = ∂ ≫ b_lift`, the pullback of
`∂ b_lift` along `Hom_G(X_•, T.f^W)`) are exactly the snake-lemma lift/pullback
data feeding `homComplexδ_homologyπ` (`Cup/HomComplexConnecting.lean:242`), whose
homology connecting map is `tateδ` under the comparison bridge
`tateδ_bridge_compat` (same file).  The proof therefore replays
`homComplexδ_homologyπ` at `(b_lift, b_conn)` and reconciles the
`botRelabelNegCochain … y` cochain with the `homCochainComplex`-cycle of
`groupCohomology.tateNegClass` (`tateNegClassHomCochainCycle`,
`Cup/TateNegChainRepr.lean`). -/
-- blueprint.tex cup:tate (proof) + cf:tate-les-lc (negative range) — finite-layer connecting rep
theorem negConn_layer_eq_tateδ (T : ShortComplex (Rep ℤ G)) (hT : T.ShortExact)
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (N : ℕ) [NeZero N]
    (W : OpenNormalSubgroup G) (hWU : (W : Subgroup G) ≤ (UT : Subgroup G))
    (y : Rep.EquivariantValueFun (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
        (Fin (N + 1) → G ⧸ (W : Subgroup G)))
    (hy : TateCohomology.IsCompleteResolutionCocycle
        (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y)
    (b_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (Int.negSucc N)
        ⟶ Rep.quotientToInvariants T.X₂ (W : Subgroup G))
    (b_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (Int.negSucc N + 1)
        ⟶ Rep.quotientToInvariants T.X₁ (W : Subgroup G))
    (hbg : b_lift ≫ fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G)
        = botRelabelNegCochain (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y)
    (hbf : b_conn ≫ fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d
            (Int.negSucc N + 1) (Int.negSucc N) ≫ b_lift)
    (hcb : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).d
          (Int.negSucc N + 1) (Int.negSucc N + 1 + 1)) b_conn = 0) :
    deflLayerClass (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) (Int.negSucc N + 1) b_conn hcb
      = (TateCohomology.δ (layerShortExact T hT UT hT₁ hT₂ hT₃ W hWU)
            (Int.negSucc N)).hom
          (groupCohomology.tateNegClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
            N y hy) := by
  classical
  set hS := layerShortExact T hT UT hT₁ hT₂ hT₃ W hWU with hSeq
  -- Instantiate the general finite-layer descent at the layer short exact sequence,
  -- with `za := tateNegClassHomCochainCycle` and `α := tateNegClass`.
  refine deflLayerClass_eq_tateδ_of (H := G ⧸ (W : Subgroup G)) hS (Int.negSucc N)
    (groupCohomology.tateNegClassHomCochainCycle
      (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y hy)
    (groupCohomology.tateNegClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y hy)
    b_lift b_conn ?_ ?_ ?_ ?_ hcb
  · -- hαclass: the comparison-bridge class of `tateNegClass` is `homologyπ za`
    exact groupCohomology.tateCohomologyIsoLinearYonedaHomology_hom_tateNegClass
      (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y hy
  · -- hlift: `b_lift` lifts `iCycles za` along `Hom(X_•, g^W)`
    change ((groupCohomology.homCochainComplexMap
        (fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G))).f (Int.negSucc N)).hom b_lift
      = ((groupCohomology.homCochainComplex
            (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).iCycles
          (Int.negSucc N)).hom
        (groupCohomology.tateNegClassHomCochainCycle
          (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y hy)
    rw [groupCohomology.homCochainComplexMap_f_hom_apply,
      groupCohomology.iCycles_tateNegClassHomCochainCycle,
      -- reconciliation KEY input, provided upstream in CompatDeltaBothPosDiscStage2Pass
      ← botRelabelNegCochain_eq_componentNegEquiv_reduce
        (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y]
    exact hbg
  · -- hconn: `b_conn` pulls back `∂ b_lift` along `Hom(X_•, f^W)`
    change ((groupCohomology.homCochainComplexMap
        (fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G))).f (Int.negSucc N + 1)).hom b_conn
      = ((groupCohomology.homCochainComplex (Rep.quotientToInvariants T.X₂ (W : Subgroup G))).d
          (Int.negSucc N) (Int.negSucc N + 1)).hom b_lift
    rw [groupCohomology.homCochainComplexMap_f_hom_apply, homCochainComplex_d_hom₃]
    exact hbf
  · -- hcoc: `b_conn` is a cocycle (`.hom` form at `d (n+1) (n+2)`)
    have hidx : (Int.negSucc N + 1 + 1 : ℤ) = Int.negSucc N + 2 := by ring
    change ((groupCohomology.homCochainComplex (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).d
        (Int.negSucc N + 1) (Int.negSucc N + 2)).hom b_conn = 0
    rw [← hidx, ← forget₂Ab_apply₃]
    exact hcb

omit [TotallyDisconnectedSpace G] in
open scoped Classical in
/-- **Negative connecting factor `NEGCONN` (stage 2c).**  The layer-`W` class of
the negative connecting cochain `b_conn` equals the layer-`W` limit projection
`tateProfiniteπ` of the whole-group integral profinite Tate connecting class
`(tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (Int.negSucc N)).hom α` of `α`.

Glue: on `i = Int.negSucc N ≤ -1` the whole-group `tateProfiniteδ T` is its
negative branch (`tateProfiniteδ_neg`); the finite-layer descent
`negConn_layer_eq_tateδ` reduces `NEGCONN` to `tateδ (layerShortExact … W)` of
`NEGα = tateNegClass … y hy`; `hyclass` rewrites `NEGα` as `(tateProfiniteπ … W).hom
α`; and the layer commutation `tateProfiniteδNeg_comp_π` (available since
`W ≤ UT`) turns `tateδ (layerShortExact … W)` after `tateProfiniteπ` into
`tateProfiniteπ` after `tateProfiniteδNeg`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / cf:tate-les-lc / profinite-cohom:deflation-chain
theorem negConn_eq_tateProfiniteπ_tateProfiniteδ (T : ShortComplex (Rep ℤ G)) (hT : T.ShortExact)
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (N : ℕ) [NeZero N]
    (hi : (Int.negSucc N : ℤ) ≤ 0) (hi' : (Int.negSucc N + 1 : ℤ) ≤ 0)
    (W : OpenNormalSubgroup G) (hWU : (W : Subgroup G) ≤ (UT : Subgroup G))
    (α : tateProfinite T.X₃ (Int.negSucc N))
    (y : Rep.EquivariantValueFun (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
        (Fin (N + 1) → G ⧸ (W : Subgroup G)))
    (hy : TateCohomology.IsCompleteResolutionCocycle
        (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y)
    (b_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (Int.negSucc N)
        ⟶ Rep.quotientToInvariants T.X₂ (W : Subgroup G))
    (b_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (Int.negSucc N + 1)
        ⟶ Rep.quotientToInvariants T.X₁ (W : Subgroup G))
    (hbg : b_lift ≫ fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G)
        = botRelabelNegCochain (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y)
    (hbf : b_conn ≫ fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d
            (Int.negSucc N + 1) (Int.negSucc N) ≫ b_lift)
    (hcb : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).d
          (Int.negSucc N + 1) (Int.negSucc N + 1 + 1)) b_conn = 0)
    (hyclass : (tateProfiniteπ T.X₃ (Int.negSucc N) hi W).hom α
        = groupCohomology.tateNegClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y hy) :
    deflLayerClass (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) (Int.negSucc N + 1) b_conn hcb
      = (tateProfiniteπ T.X₁ (Int.negSucc N + 1) hi' W).hom
          ((tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (Int.negSucc N)).hom α) := by
  -- Finite-layer descent: `NEGCONN = tateδ (layerShortExact … W) (NEGα)`.
  rw [negConn_layer_eq_tateδ T hT UT hT₁ hT₂ hT₃ N W hWU y hy b_lift b_conn hbg hbf hcb,
    ← hyclass]
  -- Whole-group `δ` reduces to its negative branch on `i ≤ -1`.
  rw [tateProfiniteδ_neg T hT UT hT₁ hT₂ hT₃ (Int.negSucc N) (by omega)]
  -- Layer commutation `δNeg ≫ π = π ≫ tateδ (layerShortExact … W)`, applied to `α`.
  have happ := congrArg (fun m => m.hom α)
    (tateProfiniteδNeg_comp_π T hT UT hT₁ hT₂ hT₃ (Int.negSucc N) (by omega) ⟨W, hWU⟩)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  exact happ.symm

end ContinuousCohomology
