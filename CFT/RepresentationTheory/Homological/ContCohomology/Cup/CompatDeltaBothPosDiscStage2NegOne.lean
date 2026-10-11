/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2PassNegOne

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2NegFactorNegOne

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2PosConn

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2AhatConn

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2


/-!
# Route-(1) final assembly — stage 2d-iii, degree `-1` (`N = 0`) twin

blueprint.tex `prop:profinite-cup-compat` (v'-β) proof body (continuous-cochain
route, L6380–L6500) / `cup:delta-both-tate` (a) / `profinite-cohom:deflation-chain`.

This module is the **`N = 0` twin** of
`CFT/ProfiniteCup/CompatDeltaBothPosDiscStage2.lean`
(`Stage2Output` / `profiniteCup_delta_both_posDisc_neg_stage2`) and **discharges
the deliverable of the producer task
`dual-5-2-2-4-3-compat-lc-3-3-1-4-3-2-1`**.

It consumes the degree-`-1` stage-2a output package
`profiniteCup_delta_both_posDisc_neg_stage2a_negOne` / `Stage2aOutputNegOne`
(`CompatDeltaBothPosDiscStage2PassNegOne.lean`) and packages it, together with
the degree-`-1` negative-factor identifications and the (reused, unchanged)
positive-factor identifications, into the **stage-2 output**
`profiniteCup_delta_both_posDisc_neg_stage2_negOne`.

## Shape of `Stage2OutputNegOne`

As in `Stage2Output`, the two positive-factor identifications run in the
`tateProfiniteι` (layer → whole) direction and cannot be substituted into the
layer cup; only the negative (`tateProfiniteπ`, whole → layer) factors can.
`Stage2OutputNegOne … W` therefore existentially bundles the same connecting
data as `Stage2aOutputNegOne` (keeping `W` **explicit**) together with the
conjunction of

* the `W ≤ UT` witness;
* the level-`W` two-term `tateCupOfDiagonal … = 0` class identity with the
  **negative** factors substituted by their whole-module descriptions from the
  degree-`-1` negFactor: the `T.X₃` factor at degree `-1` as
  `(tateProfiniteπ T.X₃ (-1) hi W).hom α`
  (`negAlpha_eq_tateNegOneClass_negOne`), and the connecting factor at degree
  `0` as `(tateProfiniteπ T.X₁ (-1 + 1) hi' W).hom
  ((tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (-1)).hom α)`
  (`negConn_eq_tateProfiniteπ_tateProfiniteδ_negOne`); the positive factors left
  as the layer classes `POS = deflLayerClass (Rep.quotientToInvariants S.X₁ W) (m+1) a_conn hca`
  and `AHAT_W = deflLayerClass (Rep.quotientToInvariants S.X₃ W) m a'' haa`;
* the positive-factor identification `ι(POS) = (tateProfiniteδPosDisc S …).hom
  ahat` (stage 2d-i, reused **unchanged**);
* the deflated positive restriction `ι(AHAT_W) = ahat` (stage 2d-ii, reused
  **unchanged**).

## Proof

`obtain ⟨W, hWU, hout⟩ := profiniteCup_delta_both_posDisc_neg_stage2a_negOne …`;
destructure the `Stage2aOutputNegOne` package; substitute the two negative
factors in the `= 0` identity by rewriting with the degree-`-1` negFactor lemmas;
supply the two positive identifications from the (degree-independent, m = 2)
stage 2d-i / 2d-ii lemmas reused unchanged (`descend_forget₂_cocycle_of_a_conn`
is likewise degree-independent and reused); refine into
`⟨W, Stage2OutputNegOne …⟩`.

Faithful to blueprint `prop:profinite-cup-compat` (v'-β).  NO `U`-invariant /
layer SES for `S`.  NO new `axiom`; NO residual `sorry` (all deferred content
lives in children `-1`, `-2`, `-3`).  GOTCHAs: universe-0 `G`; qualify
`ContinuousCohomology.IsDiscrete`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace ContinuousCohomology

open TateCohomology ContinuousCohomology groupCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

open scoped Classical in
/-- **Stage-2 output package at a fixed open normal `W ≤ UT`, degree `-1`
(`N = 0`).**  The `N = 0` / norm-kernel twin of `Stage2Output`
(`CompatDeltaBothPosDiscStage2.lean`), with `W` **explicit** and `[NeZero N]`
dropped.  Bundles the same connecting data as `Stage2aOutputNegOne` together with:
the `W ≤ UT` witness; the level-`W` two-term `tateCupOfDiagonal … = 0` class
identity with the **negative** factors substituted by their whole-module
`tateProfiniteπ`/`tateProfiniteδ` descriptions (degree-`-1` negFactor); and the
two positive-factor identifications `ι(POS) = (tateProfiniteδPosDisc S …).hom
ahat` (stage 2d-i) and `ι(AHAT_W) = ahat` (stage 2d-ii).

`@[implicit_reducible]`: a transparent wrapper — a named `Prop` (an `∃ … ∧ …` with no data of
its own, like `Stage2Output` / `Stage2aOutputNegOne`), so the producer's anonymous-constructor
proof and the consumers' `obtain` see through it without a transparency seam. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) proof body / cup:delta-both-tate (a), degree -1
@[implicit_reducible]
def Stage2OutputNegOne
    (S T : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (hT : T.ShortExact) (C : Rep ℤ G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C) (φ_left : S.X₃ ⊗ T.X₁ ⟶ C) (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (hd₁ : ContinuousCohomology.IsDiscrete S.X₁) (hd₂ : ContinuousCohomology.IsDiscrete S.X₂)
    (hd₃ : ContinuousCohomology.IsDiscrete S.X₃)
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (m : ℤ) (hm : 1 ≤ m) (hmn : m.toNat + 1 = (m + 1).toNat)
    [NeZero m.toNat] [NeZero (m + 1).toNat]
    (hi : (-1 : ℤ) ≤ 0) (hi' : (-1 + 1 : ℤ) ≤ 0)
    (ahat : (forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (tateProfinite S.X₃ m))
    (α : tateProfinite T.X₃ (-1))
    (W : OpenNormalSubgroup G) : Prop :=
  -- `φ` and `hmn` are part of the uniform stage-1/2 interface but not of this package; the
  -- `let`s (zeta-reducible) are the uses that keep the binder names of `port-source`
  -- (TechDebt §12).
  let _ := φ
  let _ := hmn
  ∃ (D : groupCohomology.DiagonalApprox ℤ (G ⧸ (W : Subgroup G)))
    (z'' : contCochainSubmodule S.X₃ m.toNat)
    (hz'' : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
        ((contCochainComplex S.X₃).d m.toNat (m + 1).toNat) z'' = 0)
    (a_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X m
        ⟶ Rep.quotientToInvariants S.X₂ (W : Subgroup G))
    (a_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (m + 1)
        ⟶ Rep.quotientToInvariants S.X₁ (W : Subgroup G))
    (a'' : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X m
        ⟶ Rep.quotientToInvariants S.X₃ (W : Subgroup G))
    (_hga : a_lift ≫ fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G) = a'')
    (hfa : a_conn ≫ fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d (m + 1) m ≫ a_lift)
    -- Negative representative in the **norm-kernel** model (in place of `(y, hy)`).
    (a : Rep.quotientToInvariants T.X₃ (W : Subgroup G))
    (ha : (TateCohomology.normCoinvariantsToInvariants
            (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).hom
            (((Rep.coinvariantsMk ℤ (G ⧸ (W : Subgroup G))).app
                (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).hom a) = 0)
    -- the positive **continuous** datum threaded from stage 1.
    (z : contCochainSubmodule S.X₂ m.toNat)
    (x : contCochainSubmodule S.X₁ (m + 1).toNat)
    (hcz : (∀ (σ u : Fin m.toNat → G), (∀ i, u i ∈ W) → z.val (σ * u) = z.val σ) ∧
        ∀ (σ : Fin m.toNat → G) (g : G), g ∈ W → S.X₂.ρ g (z.val σ) = z.val σ)
    (hcx : (∀ (σ u : Fin (m + 1).toNat → G), (∀ i, u i ∈ W) → x.val (σ * u) = x.val σ) ∧
        ∀ (σ : Fin (m + 1).toNat → G) (g : G), g ∈ W → S.X₁.ρ g (x.val σ) = x.val σ)
    (_hlift : ∀ g, S.g.hom (z.val g) = z''.val g)
    (_hx : ∀ g, S.f.hom (x.val g) =
        (((contCochainComplex S.X₂).d m.toNat (m + 1).toNat).hom z).val g)
    (_hxv : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
        ((contCochainComplex S.X₁).d (m + 1).toNat ((m + 1).toNat + 1)) x = 0)
    (b_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (Int.negSucc 0)
        ⟶ Rep.quotientToInvariants T.X₂ (W : Subgroup G))
    (b_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (Int.negSucc 0 + 1)
        ⟶ Rep.quotientToInvariants T.X₁ (W : Subgroup G))
    (_hbg : b_lift ≫ fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G)
        = nkNegOneCochain (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a)
    (hbf : b_conn ≫ fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d
            (Int.negSucc 0 + 1) (Int.negSucc 0) ≫ b_lift)
    -- derived cocycle witnesses (the three cocycle lemmas, in the `forget₂`-form)
    (hca : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants S.X₁ (W : Subgroup G))).d
          (m + 1) (m + 1 + 1))
        a_conn = 0)
    (haa : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex
            (Rep.quotientToInvariants S.X₃ (W : Subgroup G))).d m (m + 1))
        a'' = 0)
    (hcb : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).d
          (Int.negSucc 0 + 1) (Int.negSucc 0 + 1 + 1)) b_conn = 0),
    ((W : Subgroup G) ≤ (UT : Subgroup G)) ∧
    ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
          (show ((m + 1) + Int.negSucc 0 : ℤ) = m + Int.negSucc 0 + 1 by ring))).hom
        ((groupCohomology.tateCupOfDiagonal D (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
            (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
            (Rep.quotientToInvariants C (W : Subgroup G))
            (fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G)) (m + 1)
            (Int.negSucc 0)).hom
          (deflLayerClass (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (m + 1) a_conn hca ⊗ₜ[ℤ]
            (tateProfiniteπ T.X₃ (-1) hi W).hom α))
      + ((-1 : ℤ) ^ m.natAbs) •
          (eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
              (show (m + (Int.negSucc 0 + 1) : ℤ) = m + Int.negSucc 0 + 1 by ring))).hom
            ((groupCohomology.tateCupOfDiagonal D (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
                (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                (Rep.quotientToInvariants C (W : Subgroup G))
                (fixedTensorPairing S.X₃ T.X₁ C φ_left (W : Subgroup G)) m
                (Int.negSucc 0 + 1)).hom
              (deflLayerClass (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m a'' haa ⊗ₜ[ℤ]
                (tateProfiniteπ T.X₁ (-1 + 1) hi' W).hom
                  ((tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (-1)).hom α)))
      = 0) ∧
    ((tateProfiniteι S.X₁ (m + 1) (show ¬ ((m + 1 : ℤ) ≤ 0) by linarith) W).hom
        ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
            (m + 1).toNat).hom.hom
          ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G)))
              (Int.toNat_of_nonneg (by linarith : (0 : ℤ) ≤ m + 1)).symm)).hom
            (deflLayerClass (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (m + 1) a_conn hca)))
      = (tateProfiniteδPosDisc S hS hd₁ hd₂ hd₃ m hm).hom ahat) ∧
    ((tateProfiniteι S.X₃ m (show ¬ ((m : ℤ) ≤ 0) by linarith) W).hom
        ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
            m.toNat).hom.hom
          ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)))
              (Int.toNat_of_nonneg (le_trans zero_le_one hm)).symm)).hom
            (deflLayerClass (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m a'' haa)))
      = ahat)

/-- The differential of `homCochainComplex` is precomposition with the resolution
differential; local copy of the `private` helper `homCochainComplex_d_hom₄` of
`CompatDeltaBothPosDiscStage2NegFactorNegOne.lean`. -/
private lemma homCochainComplex_d_hom₅ {H : Type} [Group H] [Finite H] (A : Rep ℤ H) (i j : ℤ)
    (u : (groupCohomology.homCochainComplex A).X i) :
    ((groupCohomology.homCochainComplex A).d i j).hom u
      = (completeStandardComplex ℤ H).d j i ≫ u := by
  simp only [groupCohomology.homCochainComplex, ChainComplex.linearYonedaObj_d]
  rfl

/-- A connecting cochain `b` pulling back `∂ b'` along `fA` in the composition form
`b ≫ fA = ∂ ≫ b'` does so in the `homCochainComplexMap`/`homCochainComplex.d` form consumed
by the negFactor lemmas (through the API lemmas `homCochainComplexMap_f_hom_apply` and
`homCochainComplex_d_hom₅`). -/
private lemma homCochainComplexMap_f_hom_eq_d_hom {H : Type} [Group H] [Finite H]
    {A A' : Rep ℤ H} (fA : A ⟶ A') (i j : ℤ)
    (b : (completeStandardComplex ℤ H).X j ⟶ A) (b' : (completeStandardComplex ℤ H).X i ⟶ A')
    (h : b ≫ fA = (completeStandardComplex ℤ H).d j i ≫ b') :
    ((groupCohomology.homCochainComplexMap fA).f j).hom b
      = ((groupCohomology.homCochainComplex A').d i j).hom b' :=
  (groupCohomology.homCochainComplexMap_f_hom_apply fA j b).trans
    (h.trans (homCochainComplex_d_hom₅ A' i j b').symm)

open scoped Classical in
/-- **Route-(1) final assembly, stage 2d-iii — degree `-1` (`N = 0`) twin.**
Packages the degree-`-1` stage-2a output and the two negative-factor
identifications, together with the reused positive-factor identifications, into
the stage-2 output package `Stage2OutputNegOne`.  Consumes
`profiniteCup_delta_both_posDisc_neg_stage2a_negOne`; the negative factors are
substituted via `negAlpha_eq_tateNegOneClass_negOne` /
`negConn_eq_tateProfiniteπ_tateProfiniteδ_negOne`, and the positive factors via
the degree-independent (m = 2) stage 2d-i / 2d-ii lemmas reused unchanged.

This producer is the object requested by the producer task
`dual-5-2-2-4-3-compat-lc-3-3-1-4-3-2-1`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) proof body (continuous-cochain route, L6380–L6500)
-- blueprint.tex profinite-cup:cts-delta / cup:delta-both-tate (a), degree -1
theorem profiniteCup_delta_both_posDisc_neg_stage2_negOne
    (S T : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (hT : T.ShortExact) (C : Rep ℤ G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C) (φ_left : S.X₃ ⊗ T.X₁ ⟶ C) (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (hleft : MonoidalCategory.tensorHom (𝟙 S.X₂) T.f ≫ φ =
      MonoidalCategory.tensorHom S.g (𝟙 T.X₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom S.f (𝟙 T.X₂) ≫ φ =
      MonoidalCategory.tensorHom (𝟙 S.X₁) T.g ≫ φ_right)
    (hd₁ : ContinuousCohomology.IsDiscrete S.X₁) (hd₂ : ContinuousCohomology.IsDiscrete S.X₂)
    (hd₃ : ContinuousCohomology.IsDiscrete S.X₃)
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (m : ℤ) (hm : 1 ≤ m) (hmn : m.toNat + 1 = (m + 1).toNat)
    [NeZero m.toNat] [NeZero (m + 1).toNat]
    (hi : (-1 : ℤ) ≤ 0) (hi' : (-1 + 1 : ℤ) ≤ 0)
    (ahat : (forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (tateProfinite S.X₃ m))
    (α : tateProfinite T.X₃ (-1)) :
    ∃ (W : OpenNormalSubgroup G),
      Stage2OutputNegOne S T hS hT C φ φ_left φ_right hd₁ hd₂ hd₃ UT hT₁ hT₂ hT₃ m hm hmn hi hi'
        ahat α W := by
  obtain ⟨W, hWU, hout⟩ := profiniteCup_delta_both_posDisc_neg_stage2a_negOne S T hS hT C φ
    φ_left φ_right hleft hright hd₁ hd₂ hd₃ UT hT₁ hT₂ hT₃ m hm hmn hi ahat α
  obtain ⟨D, z'', hz'', a_lift, a_conn, a'', hga, hfa, a, ha, z, x, hcz, hcx, hlift, hx, hxv,
    b_lift, b_conn, hbg, hbf, hca, haa, hcb, hahat, hyclass, hLid, hCid, hid0⟩ := hout
  refine ⟨W, D, z'', hz'', a_lift, a_conn, a'', hga, hfa, a, ha, z, x, hcz, hcx, hlift, hx, hxv,
    b_lift, b_conn, hbg, hbf, hca, haa, hcb, hWU, ?_, ?_, ?_⟩
  · -- (2c) substitute the two negative factors into the `= 0` class identity.  Rewrite
    -- the goal's whole-module `tateProfiniteπ` factors back to the stage-2a forms
    -- (`tateNegOneClass` / `deflLayerClass`) via the degree-`-1` negFactor lemmas, then
    -- close with the stage-2a `= 0` identity (`exact` reconciles `-1 + 1` vs
    -- `Int.negSucc 0 + 1` in the connecting-factor degree by defeq).  The negFactor lemma
    -- takes `hbf` in its `homCochainComplexMap`-form: `homCochainComplexMap_f_hom_eq_d_hom`
    -- converts the composition form the stage-2a package provides.
    rw [← negAlpha_eq_tateNegOneClass_negOne T hi W α a ha hyclass,
      ← negConn_eq_tateProfiniteπ_tateProfiniteδ_negOne T hT UT hT₁ hT₂ hT₃ hi hi' W hWU α a ha
        b_lift b_conn hbg
        (homCochainComplexMap_f_hom_eq_d_hom _ _ _ b_conn b_lift hbf) hcb hyclass]
    exact hid0
  · -- (2d-i) positive connecting factor identification `ι(POS) = δPosDisc ahat`.
    have hcaD := descend_forget₂_cocycle_of_a_conn S.X₁ m hm W x hcx.1 hcx.2 a_conn hca hCid
    exact tateProfiniteι_deflLayerClass_a_conn_eq_tateProfiniteδPosDisc S hS hd₁ hd₂ hd₃ m hm hmn
      (show ¬ ((m + 1 : ℤ) ≤ 0) by linarith) W z'' hz'' z hlift x hcx.1 hcx.2 hx hxv hcaD
      a_conn hca hCid ahat hahat
  · -- (2d-ii) deflated positive restriction factor identification `ι(AHAT_W) = ahat`.
    exact tateProfiniteι_deflLayerClass_a''_eq_ahat S hS hd₁ hd₂ hd₃ m hm hmn
      (show ¬ ((m : ℤ) ≤ 0) by linarith) W z'' hz'' z hcz hlift a_lift a'' hga hLid haa ahat hahat

end ContinuousCohomology
