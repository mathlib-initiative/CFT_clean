/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2PosConn

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2AhatConn

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2NegFactor


/-!
# Route-(1) final assembly — stage 2d-iii: package the stage-2 output

blueprint.tex `prop:profinite-cup-compat` (v'-β) proof body (continuous-cochain
route, L6380–L6500) / `cup:delta-both-tate` (a) / `profinite-cohom:deflation-chain`.

This module is the final piece of **stage 2d**
(`dual-5-2-2-4-3-compat-lc-3-3-1-4-2-4`) of the route-(1) final assembly.  It
consumes the stage-2a output package
`profiniteCup_delta_both_posDisc_neg_stage2a`
(`CompatDeltaBothPosDiscStage2Pass.lean`) and the four factor lemmas produced by
stages 2b–2d-ii and packages them into the **stage-2 output**
`profiniteCup_delta_both_posDisc_neg_stage2`.

## Shape of `Stage2Output`

Because the two positive-factor identifications run in the `tateProfiniteι`
(layer → whole) direction, the positive factors **cannot** be substituted into the
layer cup; only the negative (`tateProfiniteπ`, whole → layer) factors can.
`Stage2Output … W` therefore existentially bundles the same connecting data as
`Stage2aOutput` (keeping `W` **explicit**, mirroring `Stage1Output`/`Stage2aOutput`,
to avoid the statement-elaboration `whnf` blowup recorded in stage-1 session 3)
together with the conjunction of

* the `W ≤ UT` witness (needed by stage 2c and downstream);
* the level-`W` two-term `tateCupOfDiagonal … = 0` class identity with the
  **negative** factors substituted — `tateNegClass … = (tateProfiniteπ T.X₃
  (negSucc N) hi W).hom α` (stage 2c `negAlpha_eq_tateProfiniteπ`) and
  `deflLayerClass … b_conn = (tateProfiniteπ T.X₁ (negSucc N + 1) hi' W).hom
  ((tateProfiniteδ T …).hom α)` (stage 2c `negConn_eq_tateProfiniteπ_tateProfiniteδ`),
  the positive factors left as the layer classes `POS = deflLayerClass
  (Rep.quotientToInvariants S.X₁ W) (m+1) a_conn hca` and
  `AHAT_W = deflLayerClass (Rep.quotientToInvariants S.X₃ W)
  m a'' haa`;
* the positive-factor identification `ι(POS) = (tateProfiniteδPosDisc S …).hom
  ahat` (stage 2d-i `tateProfiniteι_deflLayerClass_a_conn_eq_tateProfiniteδPosDisc`);
* the deflated positive-factor restriction `ι(AHAT_W) = ahat` (stage 2d-ii
  `tateProfiniteι_deflLayerClass_a''_eq_ahat`).

## Proof

`obtain ⟨W, hWU, hout⟩ := profiniteCup_delta_both_posDisc_neg_stage2a …`;
destructure the `Stage2aOutput` package; substitute the two negative factors in
the `= 0` identity by rewriting with the stage-2c lemmas; supply the two positive
identifications from stages 2d-i / 2d-ii; refine into `⟨W, Stage2Output …⟩`.

Faithful to blueprint `prop:profinite-cup-compat` (v'-β).  NO `U`-invariant / layer
SES for `S`.  NO new `axiom`; NO residual `sorry` (all deferred content lives in
2a/2b/2c/2d-i/2d-ii).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace ContinuousCohomology

open TateCohomology ContinuousCohomology groupCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

open scoped Classical in
/-- **Stage-2 output package** at a fixed open normal `W ≤ UT`.  Bundles the same
connecting data as `Stage2aOutput` together with: the `W ≤ UT` witness; the
level-`W` two-term `tateCupOfDiagonal … = 0` class identity with the **negative**
factors substituted by their whole-module `tateProfiniteπ`/`tateProfiniteδ`
descriptions (stage 2c); and the two positive-factor identifications
`ι(POS) = (tateProfiniteδPosDisc S …).hom ahat` (stage 2d-i) and
`ι(AHAT_W) = ahat` (stage 2d-ii).  `W` is explicit to keep the identity out from
under an existential during statement elaboration (mirrors `Stage2aOutput`).

`@[implicit_reducible]`: a transparent wrapper — a named `Prop` (an `∃ … ∧ …` with no data of
its own, like `Stage2aOutput`), so the producer's anonymous-constructor proof and the consumers'
`obtain` see through it without a transparency seam. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) proof body / cup:delta-both-tate (a)
@[implicit_reducible]
def Stage2Output
    (S T : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (hT : T.ShortExact) (C : Rep ℤ G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C) (φ_left : S.X₃ ⊗ T.X₁ ⟶ C) (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (hd₁ : ContinuousCohomology.IsDiscrete S.X₁) (hd₂ : ContinuousCohomology.IsDiscrete S.X₂)
    (hd₃ : ContinuousCohomology.IsDiscrete S.X₃)
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (m : ℤ) (hm : 1 ≤ m) (hmn : m.toNat + 1 = (m + 1).toNat)
    [NeZero m.toNat] [NeZero (m + 1).toNat]
    (N : ℕ) [NeZero N] (hi : (Int.negSucc N : ℤ) ≤ 0) (hi' : (Int.negSucc N + 1 : ℤ) ≤ 0)
    (ahat : (forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (tateProfinite S.X₃ m))
    (α : tateProfinite T.X₃ (Int.negSucc N))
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
    (y : Rep.EquivariantValueFun (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
        (Fin (N + 1) → G ⧸ (W : Subgroup G)))
    (hy : TateCohomology.IsCompleteResolutionCocycle
        (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y)
    -- the positive **continuous** datum threaded from stage 1 (exposes the descend
    -- identities so stage 2b can rewrite `a_conn` to the descend of `x`).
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
    (b_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (Int.negSucc N)
        ⟶ Rep.quotientToInvariants T.X₂ (W : Subgroup G))
    (b_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (Int.negSucc N + 1)
        ⟶ Rep.quotientToInvariants T.X₁ (W : Subgroup G))
    (_hbg : b_lift ≫ fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G)
        = botRelabelNegCochain (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y)
    (hbf : b_conn ≫ fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d
            (Int.negSucc N + 1) (Int.negSucc N) ≫ b_lift)
    -- derived cocycle witnesses (the three cocycle lemmas of this module,
    -- in the `forget₂`-differential form required by `cyclesMk`)
    (hca : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants S.X₁ (W : Subgroup G))).d
          (m + 1) (m + 1 + 1))
        a_conn = 0)
    (haa : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants S.X₃ (W : Subgroup G))).d
          m (m + 1))
        a'' = 0)
    (hcb : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).d
          (Int.negSucc N + 1) (Int.negSucc N + 1 + 1)) b_conn = 0),
    ((W : Subgroup G) ≤ (UT : Subgroup G)) ∧
    ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
          (show ((m + 1) + Int.negSucc N : ℤ) = m + Int.negSucc N + 1 by ring))).hom
        ((groupCohomology.tateCupOfDiagonal D (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
            (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
            (Rep.quotientToInvariants C (W : Subgroup G))
            (fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G)) (m + 1)
            (Int.negSucc N)).hom
          (deflLayerClass (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (m + 1) a_conn hca ⊗ₜ[ℤ]
            (tateProfiniteπ T.X₃ (Int.negSucc N) hi W).hom α))
      + ((-1 : ℤ) ^ m.natAbs) •
          (eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
              (show (m + (Int.negSucc N + 1) : ℤ) = m + Int.negSucc N + 1 by ring))).hom
            ((groupCohomology.tateCupOfDiagonal D (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
                (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                (Rep.quotientToInvariants C (W : Subgroup G))
                (fixedTensorPairing S.X₃ T.X₁ C φ_left (W : Subgroup G)) m
                (Int.negSucc N + 1)).hom
              (deflLayerClass (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m a'' haa ⊗ₜ[ℤ]
                (tateProfiniteπ T.X₁ (Int.negSucc N + 1) hi' W).hom
                  ((tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (Int.negSucc N)).hom α)))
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

omit [TotallyDisconnectedSpace G] in
/-- **Descend-form cocycle witness from the `a_conn`-form witness.**  The
descend/`toNat` cochain `descendContCochainMorphism A W (m+1).toNat x` inherits its
cocycle-ness (in the `AddCommGrpCat`/`homCochainComplex` differential form required
by stage 2d-i) from the `a_conn`-form witness `hca` via the stage-1 descend
equality `hCid : a_conn = eqToHom (…) ≫ descend`.  Reducing `m` to a native `↑p`
collapses the `(m+1)` ↔ `↑((m+1).toNat)` degree spellings (both defeq), so the
degree-`eqToHom` carried by `hCid` is the identity and the two witnesses coincide. -/
-- blueprint.tex cup:delta-both-tate (a) — descend-form well-typedness of the positive class
theorem descend_forget₂_cocycle_of_a_conn
    (A : Rep ℤ G) (m : ℤ) (hm : 1 ≤ m) (W : OpenNormalSubgroup G)
    (x : contCochainSubmodule A (m + 1).toNat)
    (hconst : ∀ (σ u : Fin (m + 1).toNat → G), (∀ i, u i ∈ W) → x.val (σ * u) = x.val σ)
    (hfix : ∀ (σ : Fin (m + 1).toNat → G) (g : G), g ∈ W → A.ρ g (x.val σ) = x.val σ)
    (a_conn : (groupCohomology.homCochainComplex (Rep.quotientToInvariants A (W : Subgroup G))).X
      (m + 1))
    (hca : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants A (W : Subgroup G))).d
          (m + 1) (m + 1 + 1))
        a_conn = 0)
    (hCid : a_conn = eqToHom (congrArg (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X
          (Int.toNat_of_nonneg (by linarith : (0 : ℤ) ≤ m + 1)).symm)
        ≫ descendContCochainMorphism A W (m + 1).toNat x hconst hfix) :
    (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants A (W : Subgroup G))).d
          ((m + 1).toNat : ℤ) (((m + 1).toNat : ℤ) + 1))
        (descendContCochainMorphism A W (m + 1).toNat x hconst hfix) = 0 := by
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, m = (p : ℤ) :=
    ⟨m.toNat, (Int.toNat_of_nonneg (le_trans zero_le_one hm)).symm⟩
  rw [hCid] at hca
  exact hca

open scoped Classical in
/-- **Route-(1) final assembly, stage 2d-iii.**  Packages the stage-2a output and
the four factor lemmas into the stage-2 output package `Stage2Output`: for a fixed
open normal `W ≤ UT` the two-term `tateCupOfDiagonal … = 0` class identity holds
with the negative factors expressed via the whole-module `tateProfiniteπ`/
`tateProfiniteδ` (stage 2c), while the positive factors are identified through
their `tateProfiniteι` coprojections with `tateProfiniteδPosDisc S … ahat`
(stage 2d-i) and `ahat` (stage 2d-ii).  Consumes
`profiniteCup_delta_both_posDisc_neg_stage2a`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) proof body (continuous-cochain route, L6380–L6500)
-- blueprint.tex profinite-cup:cts-delta / cup:delta-both-tate (a)
theorem profiniteCup_delta_both_posDisc_neg_stage2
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
    (N : ℕ) [NeZero N] (hi : (Int.negSucc N : ℤ) ≤ 0) (hi' : (Int.negSucc N + 1 : ℤ) ≤ 0)
    (ahat : (forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (tateProfinite S.X₃ m))
    (α : tateProfinite T.X₃ (Int.negSucc N)) :
    ∃ (W : OpenNormalSubgroup G),
      Stage2Output S T hS hT C φ φ_left φ_right hd₁ hd₂ hd₃ UT hT₁ hT₂ hT₃ m hm hmn N hi hi'
        ahat α W := by
  obtain ⟨W, hWU, hout⟩ := profiniteCup_delta_both_posDisc_neg_stage2a S T hS hT C φ φ_left φ_right
    hleft hright hd₁ hd₂ hd₃ UT hT₁ hT₂ hT₃ m hm hmn N hi ahat α
  obtain ⟨D, z'', hz'', a_lift, a_conn, a'', hga, hfa, y, hy, z, x, hcz, hcx, hlift, hx, hxv,
    b_lift, b_conn, hbg, hbf, hca, haa, hcb, hahat, hyclass, hLid, hCid, hid0⟩ := hout
  refine ⟨W, D, z'', hz'', a_lift, a_conn, a'', hga, hfa, y, hy, z, x, hcz, hcx, hlift, hx, hxv,
    b_lift, b_conn, hbg, hbf, hca, haa, hcb, hWU, ?_, ?_, ?_⟩
  · -- (2c) substitute the two negative factors into the `= 0` class identity.
    have hsubst := hid0
    rw [← hyclass, negConn_eq_tateProfiniteπ_tateProfiniteδ T hT UT hT₁ hT₂ hT₃ N hi hi' W hWU α
      y hy b_lift b_conn hbg hbf hcb hyclass] at hsubst
    exact hsubst
  · -- (2d-i) positive connecting factor identification `ι(POS) = δPosDisc ahat`.
    -- The descend-form cocycle witness required by stage 2d-i, transported from the
    -- `a_conn`-form witness `hca` via the stage-1 descend equality `hCid`.
    have hcaD := descend_forget₂_cocycle_of_a_conn S.X₁ m hm W x hcx.1 hcx.2 a_conn hca hCid
    exact tateProfiniteι_deflLayerClass_a_conn_eq_tateProfiniteδPosDisc S hS hd₁ hd₂ hd₃ m hm hmn
      (show ¬ ((m + 1 : ℤ) ≤ 0) by linarith) W z'' hz'' z hlift x hcx.1 hcx.2 hx hxv hcaD
      a_conn hca hCid ahat hahat
  · -- (2d-ii) deflated positive restriction factor identification `ι(AHAT_W) = ahat`.
    exact tateProfiniteι_deflLayerClass_a''_eq_ahat S hS hd₁ hd₂ hd₃ m hm hmn
      (show ¬ ((m : ℤ) ≤ 0) by linarith) W z'' hz'' z hcz hlift a_lift a'' hga hLid haa ahat hahat

end ContinuousCohomology
