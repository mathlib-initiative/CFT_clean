/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscSeamStage2aChain

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2Pass


/-!
# Seam route-(1): pushforward of the level-`W` heart chain identity to
`tateCohomology` classes at `(p = 1, q = 0)`

blueprint.tex `prop:profinite-cup-compat` (v'-β) proof body (continuous-cochain
route) / `cup:delta-both-tate` (a) / `cup:tate`.

Deliverable **2** of the seam chain-Leibniz building block
`dual-5-2-2-4-3-compat-lc-3-3-1-4-3-1-2`.  It is the seam analog of the `m ≥ 3`
negative-branch stage-2a pushforward
`profiniteCup_delta_both_posDisc_neg_stage2a`
(`CompatDeltaBothPosDiscStage2Pass.lean`), but SIMPLER: all four factors of the
two-term identity are ordinary `deflLayerClass` homology classes — there is NO
`tateNegClass`/`botRelabelNegCochain` machinery, because the seam negative datum
sits at genuine degrees `(0, 1, 0)`.

## What is produced

For the same open normal `W ≤ UT`, the **two-term `= 0` class identity** in
`Ĥ²(G ⧸ W, Rep.quotientToInvariants C W)`:

    eqToHom _ ▸ (tateCupOfDiagonal D (Rep.quotientToInvariants S.X₁ W)
          (Rep.quotientToInvariants T.X₃ W) (Rep.quotientToInvariants C W)
          (fixedTensorPairing S.X₁ T.X₃ C φ_right W) 2 0).hom (POS ⊗ₜ NEGα)
      + (-1 : ℤ) • eqToHom _ ▸ (tateCupOfDiagonal D (Rep.quotientToInvariants S.X₃ W)
          (Rep.quotientToInvariants T.X₁ W) (Rep.quotientToInvariants C W)
          (fixedTensorPairing S.X₃ T.X₁ C φ_left W) 1 1).hom (AHAT_W ⊗ₜ NEGCONN)
      = 0 ,

with
* `POS      = deflLayerClass (Rep.quotientToInvariants S.X₁ W) 2 a_conn hca`,
* `AHAT_W   = deflLayerClass (Rep.quotientToInvariants S.X₃ W) 1 a'' haa`,
* `NEGα     = deflLayerClass (Rep.quotientToInvariants T.X₃ W) 0 b'' hcb''`,
* `NEGCONN  = deflLayerClass (Rep.quotientToInvariants T.X₁ W) 1 b_conn hcb`.

The package (`SeamStage2aPassOutput`, `W` explicit — mirrors `Stage2aOutput`)
also carries the `W ≤ UT` witness, the positive continuous descend datum threaded
so the `m`-generic stage-2b/2d lemmas apply at `m = 1`, the `ahat` identification,
and the two seam class identifications
`class(b'') = (tateProfiniteπ T.X₃ 0 le_rfl W).hom α` and
`class(b_conn) = TateCohomology.δ (layer W) 0 (class b'')`.

## Independence from `…-2-1`

The chain identity produced by `…-2-1` (`exists_seamStage2aChain`) threads only
`z''`/`ahat`; but the `m`-generic stage-2b/2d lemmas that the final assembly
`…-4-3-1-3` needs to identify the positive factors require the continuous descend
datum `z, x, hlift, hx, hxv, hcz, hcx, hLid, hCid` **at the same `W`**.  This
module therefore re-derives the whole common-layer datum (via
`exists_posLayerDatum_bridge_descend`, exposing `hLid`/`hCid`) and re-applies the
degree-generic heart `groupCohomology.cochainCup_delta_both_heart`, so every field lives
at one shared `W`.

The descent-glue helpers of `CompatDeltaBothPosDiscStage2Pass.lean` used here are
`private` there and not importable, so the ones needed are re-derived below as
local `private` lemmas (their proofs are short: mostly `subst h; simp` and
`iCycles`/`cyclesMk` unfoldings).  The public `deflLayerClass`,
`deflLayer_a_conn_cocycle`, `deflLayer_a''_cocycle`, `deflLayer_forget₂_cocycle`,
and `tateCupOfDiagonal_bridgeInv_homologyπ_tmul` are imported and reused.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace ContinuousCohomology

open TateCohomology ContinuousCohomology groupCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## Descent glue: local `private` copies of the non-importable Stage2Pass helpers -/

section DescentGlue

-- `Fintype` out of `[Finite]`: `port-source` carried a section-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` supplies the same `Fintype.ofFinite` datum (idiom of
-- `CompatDeltaBothPosDiscStage2Pass.lean`).
noncomputable local instance instFintypeOfFiniteCDBPSS2aP (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {H : Type} [Group H] [Finite H] [DecidableEq H]

/-- `forget₂ (ModuleCat ℤ) Ab` on a morphism evaluated at an element is the
underlying linear map; local copy of the Stage2Pass `private` helper. -/
private lemma forget₂Ab_apply₃ {M N : ModuleCat ℤ} (f : M ⟶ N) (x : M) :
    (forget₂ (ModuleCat ℤ) Ab).map f x = f.hom x := rfl

omit [DecidableEq H] in
/-- Differential of `homCochainComplex` is precomposition with the resolution
differential; local copy of the Stage2Pass `private` helper. -/
private lemma homCochainComplex_d_hom₃ (A : Rep ℤ H) (i j : ℤ)
    (u : (groupCohomology.homCochainComplex A).X i) :
    ((groupCohomology.homCochainComplex A).d i j).hom u
      = (completeStandardComplex ℤ H).d j i ≫ u := by
  simp only [groupCohomology.homCochainComplex, ChainComplex.linearYonedaObj_d]
  rfl

/-- Degree-reindexing `eqToHom` on homology commutes with `homologyπ`; local
copy of the Stage2Pass `private` helper. -/
private lemma homologyπ_comp_eqToHom_apply₃
    {K : CochainComplex (ModuleCat ℤ) ℤ} {a b : ℤ} (h : a = b) (z : K.cycles a) :
    (eqToHom (congrArg (fun n => K.homology n) h)).hom ((K.homologyπ a).hom z)
      = (K.homologyπ b).hom ((eqToHom (congrArg (fun n => K.cycles n) h)).hom z) := by
  subst h; simp

/-- Degree-reindexing `eqToHom` on cycles commutes with `iCycles`; local copy of
the Stage2Pass `private` helper. -/
private lemma iCycles_comp_eqToHom_apply₃
    {K : CochainComplex (ModuleCat ℤ) ℤ} {a b : ℤ} (h : a = b) (z : K.cycles a) :
    (K.iCycles b).hom ((eqToHom (congrArg (fun n => K.cycles n) h)).hom z)
      = (eqToHom (congrArg (fun n => K.X n) h)).hom ((K.iCycles a).hom z) := by
  subst h; simp

omit [DecidableEq H] in
set_option backward.isDefEq.respectTransparency.types false in
/-- Degree-reindexing `eqToHom` on the `Hom`-cochain object is precomposition;
local copy of the Stage2Pass `private` helper. -/
private lemma homCochainComplex_X_eqToHom_apply₃ {M : Rep ℤ H} {a b : ℤ} (h : a = b)
    (u : (homCochainComplex M).X a) :
    (eqToHom (congrArg (fun n => (homCochainComplex M).X n) h)).hom u
      = eqToHom (congrArg (fun n => (completeStandardComplex ℤ H).X n) h.symm) ≫ u := by
  subst h; simp

omit [DecidableEq H] in
/-- Inverse comparison bridge commutes with degree `eqToHom` bookkeeping; local
copy of the Stage2Pass `private` helper. -/
private lemma bridge_inv_eqToHom_apply₃ (S1 : Rep ℤ H) {a b : ℤ} (h : a = b)
    (x : (homCochainComplex S1).homology a) :
    (eqToHom (congrArg (tateCohomology S1) h)).hom
        ((tateCohomologyIsoLinearYonedaHomology S1 a).inv.hom x)
      = (tateCohomologyIsoLinearYonedaHomology S1 b).inv.hom
          ((eqToHom (congrArg (fun n => (homCochainComplex S1).homology n) h)).hom x) := by
  subst h; simp

omit [DecidableEq H] in
/-- `iCycles` of a cocycle cup is the chain-level cup; local copy of the
Stage2Pass `private` helper, proved by the public `iCycles_cyclesCup_cochainCup`. -/
private lemma iCycles_cyclesCup₃ {A B Cc : Rep ℤ H} (D : DiagonalApprox ℤ H)
    (φ : A ⊗ B ⟶ Cc) (p q : ℤ)
    (za : (homCochainComplex A).cycles p) (zb : (homCochainComplex B).cycles q) :
    ((homCochainComplex Cc).iCycles (p + q)).hom ((cyclesCup D φ p q).hom (za ⊗ₜ[ℤ] zb))
      = cochainCup D φ p q (((homCochainComplex A).iCycles p).hom za)
          (((homCochainComplex B).iCycles q).hom zb) := by
  exact iCycles_cyclesCup_cochainCup D φ p q za zb

omit [DecidableEq H] in
/-- `iCycles` of a `cyclesMk` element recovers the underlying cochain; local copy
of the Stage2Pass `private` helper. -/
private lemma iCycles_cyclesMk₃ {M : Rep ℤ H} (i j : ℤ)
    (hj : (ComplexShape.up ℤ).next i = j)
    (x : (forget₂ (ModuleCat ℤ) Ab).obj ((homCochainComplex M).X i))
    (hx : ((forget₂ (ModuleCat ℤ) Ab).map ((homCochainComplex M).d i j)) x = 0) :
    ((homCochainComplex M).iCycles i).hom ((homCochainComplex M).cyclesMk x j hj hx) = x := by
  have h := (homCochainComplex M).i_cyclesMk x j hj hx
  simpa only [forget₂Ab_apply₃] using h

end DescentGlue

open scoped Classical in
/-- **Seam route-(1) stage-2a pushforward output package** at a fixed open normal
`W ≤ UT`.  Bundles the diagonal approximation, the positive continuous cocycle
`z''` (with the class identification of `ahat`), the positive continuous descend
datum `(z, x, …)` threaded so the `m`-generic stage-2b/2d lemmas apply at
`m = 1`, the positive connecting datum `(a_lift, a_conn, a'')` at degrees
`(1, 2, 1)` with its descend identities `hLid`/`hCid`, the seam negative datum
`(b'', b_lift, b_conn)` at degrees `(0, 1, 0)` with its cocycle witnesses and two
`tateCohomology`-class identifications, the derived positive cocycle witnesses
`hca`/`haa`, and the level-`W` two-term `= 0` `tateCohomology` class identity in
`Ĥ²(G ⧸ W, Rep.quotientToInvariants C W)`.

`@[implicit_reducible]`: a transparent wrapper — a named `Prop` (an `∃ … ∧ …` with no data of
its own, like `Stage2aOutput`/`SeamStage2aChainOutput`), so the producer's anonymous-constructor
proof and the consumers' `obtain` see through it without a transparency seam. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / cup:delta-both-tate (a) / cup:tate
@[implicit_reducible]
def SeamStage2aPassOutput
    (S T : ShortComplex (Rep ℤ G)) (hT : T.ShortExact) (C : Rep ℤ G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C) (φ_left : S.X₃ ⊗ T.X₁ ⟶ C) (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (hd₃ : ContinuousCohomology.IsDiscrete S.X₃)
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (ahat : (forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (tateProfinite S.X₃ 1))
    (α : tateProfinite T.X₃ 0)
    (W : OpenNormalSubgroup G) (hWU : (W : Subgroup G) ≤ (UT : Subgroup G)) : Prop :=
  -- `φ` is part of the uniform stage-2 interface but not of this identity; the `let`
  -- (zeta-reducible) is the use that keeps the binder name of `port-source` (TechDebt §12).
  let _ := φ
  ∃ (D : groupCohomology.DiagonalApprox ℤ (G ⧸ (W : Subgroup G)))
    (z'' : contCochainSubmodule S.X₃ (1 : ℤ).toNat)
    (hz'' : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
        ((contCochainComplex S.X₃).d (1 : ℤ).toNat ((1 : ℤ) + 1).toNat) z'' = 0)
    (z : contCochainSubmodule S.X₂ (1 : ℤ).toNat)
    (x : contCochainSubmodule S.X₁ ((1 : ℤ) + 1).toNat)
    (hlift : ∀ g, S.g.hom (z.val g) = z''.val g)
    (hx : ∀ g, S.f.hom (x.val g) =
        (((contCochainComplex S.X₂).d (1 : ℤ).toNat ((1 : ℤ) + 1).toNat).hom z).val g)
    (hxv : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
        ((contCochainComplex S.X₁).d ((1 : ℤ) + 1).toNat (((1 : ℤ) + 1).toNat + 1)) x = 0)
    (hcz : (∀ (σ u : Fin (1 : ℤ).toNat → G), (∀ i, u i ∈ W) → z.val (σ * u) = z.val σ) ∧
        ∀ (σ : Fin (1 : ℤ).toNat → G) (g : G), g ∈ W → S.X₂.ρ g (z.val σ) = z.val σ)
    (hcx : (∀ (σ u : Fin ((1 : ℤ) + 1).toNat → G), (∀ i, u i ∈ W) → x.val (σ * u) = x.val σ) ∧
        ∀ (σ : Fin ((1 : ℤ) + 1).toNat → G) (g : G), g ∈ W → S.X₁.ρ g (x.val σ) = x.val σ)
    (a_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 1
        ⟶ Rep.quotientToInvariants S.X₂ (W : Subgroup G))
    (a_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (1 + 1)
        ⟶ Rep.quotientToInvariants S.X₁ (W : Subgroup G))
    (a'' : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 1
        ⟶ Rep.quotientToInvariants S.X₃ (W : Subgroup G))
    (hga : a_lift ≫ fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G) = a'')
    (hfa : a_conn ≫ fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d (1 + 1) 1 ≫ a_lift)
    (hLid : a_lift = eqToHom (congrArg (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X
          (Int.toNat_of_nonneg (by norm_num : (0 : ℤ) ≤ 1)).symm)
        ≫ descendContCochainMorphism S.X₂ W (1 : ℤ).toNat z hcz.1 hcz.2)
    (hCid : a_conn = eqToHom (congrArg (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X
          (Int.toNat_of_nonneg (by norm_num : (0 : ℤ) ≤ 1 + 1)).symm)
        ≫ descendContCochainMorphism S.X₁ W ((1 : ℤ) + 1).toNat x hcx.1 hcx.2)
    (b'' : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 0
        ⟶ Rep.quotientToInvariants T.X₃ (W : Subgroup G))
    (hcb'' : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).d 0
            (0 + 1)) b'' = 0)
    (b_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 0
        ⟶ Rep.quotientToInvariants T.X₂ (W : Subgroup G))
    (b_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 1
        ⟶ Rep.quotientToInvariants T.X₁ (W : Subgroup G))
    (hcb : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).d 1
            (1 + 1)) b_conn = 0)
    (hgb : b_lift ≫ fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G) = b'')
    (hfb : b_conn ≫ fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d 1 0 ≫ b_lift)
    (hb''class : deflLayerClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 0 b'' hcb''
        = (tateProfiniteπ T.X₃ 0 le_rfl W).hom α)
    (hbconnclass : deflLayerClass (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) 1 b_conn hcb
        = (TateCohomology.δ (layerShortExact T hT UT hT₁ hT₂ hT₃ W hWU) 0).hom
            (deflLayerClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 0 b'' hcb''))
    (hca : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants S.X₁ (W : Subgroup G))).d 2
            (2 + 1)) a_conn = 0)
    (haa : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants S.X₃ (W : Subgroup G))).d 1
            (1 + 1)) a'' = 0),
    -- positive-factor class identification of `ahat` (`m = 1`)
    ahat = (tateProfiniteContCohomologyIso S.X₃ hd₃ 1 (by norm_num)).inv.hom
              (contClass S.X₃ (1 : ℤ).toNat ((1 : ℤ) + 1).toNat (by decide) z'' hz'') ∧
    -- the level-`W` two-term `= 0` `tateCohomology` class identity in
    -- `Ĥ²(G ⧸ W, Rep.quotientToInvariants C W)`
    (eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
          (show ((2 : ℤ) + 0) = 1 + 0 + 1 by ring))).hom
        ((groupCohomology.tateCupOfDiagonal D (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
            (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (Rep.quotientToInvariants C
                (W : Subgroup G))
            (fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G)) 2 0).hom
          (deflLayerClass (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) 2 a_conn hca ⊗ₜ[ℤ]
            deflLayerClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 0 b'' hcb''))
      + (-1 : ℤ) •
          (eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
              (show ((1 : ℤ) + 1) = 1 + 0 + 1 by ring))).hom
            ((groupCohomology.tateCupOfDiagonal D (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
                (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) (Rep.quotientToInvariants C
                    (W : Subgroup G))
                (fixedTensorPairing S.X₃ T.X₁ C φ_left (W : Subgroup G)) 1 1).hom
              (deflLayerClass (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) 1 a'' haa ⊗ₜ[ℤ]
                deflLayerClass (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) 1 b_conn hcb))
      = 0

set_option backward.isDefEq.respectTransparency.types false in
open scoped Classical in
/-- **Seam route-(1), stage-2a pushforward producer.**  Re-derives the whole
common-layer datum at one open normal `W ≤ UT` (via the same route as
`exists_seamStage2aChain`, but with `exists_posLayerDatum_bridge_descend` so the
descend identities `hLid`/`hCid` are exposed), re-applies the degree-generic heart
`groupCohomology.cochainCup_delta_both_heart` at `(p, q) = (1, 0)` to obtain the level-`W`
chain identity, and pushes it to `tateCohomology` classes — replaying the
stage-2a pushforward `profiniteCup_delta_both_posDisc_neg_stage2a`, but simpler
(all four factors are ordinary `deflLayerClass`). -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) proof body (continuous-cochain route)
-- blueprint.tex profinite-cup:cts-delta / cup:delta-both-tate (a) / cup:tate
theorem exists_seamStage2aPass
    (S T : ShortComplex (Rep ℤ G)) (hSE : S.ShortExact) (hT : T.ShortExact) (C : Rep ℤ G)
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
    (ahat : (forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (tateProfinite S.X₃ 1))
    (α : tateProfinite T.X₃ 0) :
    ∃ (W : OpenNormalSubgroup G) (hWU : (W : Subgroup G) ≤ (UT : Subgroup G)),
      SeamStage2aPassOutput S T hT C φ φ_left φ_right hd₃ UT hT₁ hT₂ hT₃ ahat α W hWU := by
  -- Length (≈ 85 lines): necessary — five producer calls, the two derived cocycle witnesses and
  -- the class pushforward, each spelled at concrete `Rep.quotientToInvariants _ W` coefficients.
  -- The generic cycle-level step exists (`cyclesCup_two_term_eq_toCycles`, Stage2Pass), but it
  -- is `private` there and at `(p, q) = (1, 0)` its degrees read `1 + 1`, `1 + 1 + 1`, not the
  -- `2`, `2 + 1` of `port-source`'s statement, which `rw` cannot match; instead the inline
  -- `have hbd : <25-line restatement>` became the 7-line `hzero` (`homologyπ ∘ toCycles = 0`
  -- applied to the goal's own argument). No construction is at fault (the producers hand over
  -- exactly the needed data); not circular: every step uses only earlier-stage lemmas.
  classical
  -- Step 1: positive-factor continuous cocycle representative bundle (W-free).
  obtain ⟨z'', hz'', z, hlift, x, hx, hxv, hahat⟩ :=
    tateProfinite_posDisc_contRepr S hSE hd₁ hd₂ hd₃ 1 (by norm_num) (by decide) ahat
  -- Step 2: common finer layer `W ≤ UT` making `z, ∂z, x` all `W`-continuous.
  obtain ⟨W, hWU, hcz, hcdz, hcx⟩ :=
    exists_posBundle_commonLayer (S := S) UT z
      (((contCochainComplex S.X₂).d (1 : ℤ).toNat ((1 : ℤ) + 1).toNat).hom z) x
  -- Step 3: bridge the positive continuous datum into
  -- `completeStandardComplex`/`Rep.quotientToInvariants`,
  -- exposing the descend identities `hLid`/`hCid`.
  obtain ⟨a_lift, a_conn, a'', hga, hfa, hLid, hCid⟩ :=
    exists_posLayerDatum_bridge_descend S 1 (by norm_num) W z x hx hcz hcdz hcx
  -- Step 4: read the seam degree-`0` negative representative at the same layer `W`.
  obtain ⟨b'', hcb'', b_lift, b_conn, hcb, hgb, hfb, hb''class, hbconnclass⟩ :=
    exists_seamZeroRepr_layerDescent_at T hT UT hT₁ hT₂ hT₃ W hWU α
  -- Step 5: a diagonal approximation on `completeStandardComplex ℤ (G ⧸ W)`.
  obtain ⟨D⟩ := groupCohomology.exists_diagonalApprox (k := ℤ) (H := G ⧸ (W : Subgroup G))
  -- Derived positive cocycle witnesses.
  have hca : (forget₂ (ModuleCat ℤ) Ab).map
      ((groupCohomology.homCochainComplex (Rep.quotientToInvariants S.X₁ (W : Subgroup G))).d 2
          (2 + 1)) a_conn = 0 :=
    deflLayer_forget₂_cocycle (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) 2 a_conn (by
      have h := deflLayer_a_conn_cocycle S hSE W 1 a_lift a_conn hfa
      rw [show ((2 : ℤ) + 1) = 1 + 2 by ring]; exact h)
  have haa : (forget₂ (ModuleCat ℤ) Ab).map
      ((groupCohomology.homCochainComplex (Rep.quotientToInvariants S.X₃ (W : Subgroup G))).d 1
          (1 + 1)) a'' = 0 :=
    deflLayer_forget₂_cocycle (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) 1 a''
      (deflLayer_a''_cocycle S W 1 a_lift a_conn a'' hga hfa)
  -- Step 6: the degree-generic chain-Leibniz heart at `(p, q) = (1, 0)`.
  have hchainid := groupCohomology.cochainCup_delta_both_heart D
    (fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)) (fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G))
    (fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)) (fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G))
    (fixedTensorPairing S.X₂ T.X₂ C φ (W : Subgroup G))
    (fixedTensorPairing S.X₃ T.X₁ C φ_left (W : Subgroup G))
    (fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G))
    (fixedTensorPairing_sq_both_left S T C φ φ_left hleft (W : Subgroup G))
    (fixedTensorPairing_sq_both_right S T C φ φ_right hright (W : Subgroup G))
    1 0 a_lift a_conn a'' b_lift b_conn b'' hga hfa hgb hfb
  refine ⟨W, hWU, D, z'', hz'', z, x, hlift, hx, hxv, hcz, hcx, a_lift, a_conn, a'', hga, hfa,
    hLid, hCid, b'', hcb'', b_lift, b_conn, hcb, hgb, hfb, hb''class, hbconnclass, hca, haa,
    hahat, ?_⟩
  -- Step 7: push the chain identity to `tateCohomology` classes (stage-2a pushforward replay,
  -- simplified: all four factors are ordinary `deflLayerClass`).
  simp only [deflLayerClass]
  rw [tateCupOfDiagonal_bridgeInv_homologyπ_tmul, tateCupOfDiagonal_bridgeInv_homologyπ_tmul,
    bridge_inv_eqToHom_apply₃ (Rep.quotientToInvariants C (W : Subgroup G))
      (show ((2 : ℤ) + 0) = 1 + 0 + 1 by ring),
    bridge_inv_eqToHom_apply₃ (Rep.quotientToInvariants C (W : Subgroup G))
      (show ((1 : ℤ) + 1) = 1 + 0 + 1 by ring)]
  have hinj : Function.Injective (ModuleCat.Hom.hom
      (tateCohomologyIsoLinearYonedaHomology (Rep.quotientToInvariants C (W : Subgroup G))
        (1 + 0 + 1)).inv) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  rw [← map_zsmul, ← map_add,
    ← map_zero (ModuleCat.Hom.hom (tateCohomologyIsoLinearYonedaHomology
      (Rep.quotientToInvariants C (W : Subgroup G)) (1 + 0 + 1)).inv), hinj.eq_iff,
    homologyπ_comp_eqToHom_apply₃ (show ((2 : ℤ) + 0) = 1 + 0 + 1 by ring),
    homologyπ_comp_eqToHom_apply₃ (show ((1 : ℤ) + 1) = 1 + 0 + 1 by ring),
    ← map_zsmul, ← map_add]
  -- The argument is the coboundary `∂ (cochainCup φ a_lift b_lift)`, killed by `homologyπ`;
  -- the coboundary identity is checked after `iCycles` (a monomorphism).
  have hzero : ∀ y, y = ((homCochainComplex (Rep.quotientToInvariants C (W : Subgroup G))).toCycles
      (1 + 0) (1 + 0 + 1)).hom
        (cochainCup D (fixedTensorPairing S.X₂ T.X₂ C φ (W : Subgroup G)) 1 0 a_lift b_lift) →
      ((homCochainComplex (Rep.quotientToInvariants C (W : Subgroup G))).homologyπ
        (1 + 0 + 1)).hom y = 0 := by
    rintro y rfl
    rw [← ModuleCat.comp_apply, HomologicalComplex.toCycles_comp_homologyπ]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
  refine hzero _ ?_
  apply (ModuleCat.mono_iff_injective
    ((homCochainComplex (Rep.quotientToInvariants C (W : Subgroup G))).iCycles (1 + 0 + 1))).mp
      inferInstance
  rw [map_add, map_zsmul,
    iCycles_comp_eqToHom_apply₃ (show ((2 : ℤ) + 0) = 1 + 0 + 1 by ring),
    iCycles_comp_eqToHom_apply₃ (show ((1 : ℤ) + 1) = 1 + 0 + 1 by ring),
    iCycles_cyclesCup₃, iCycles_cyclesCup₃,
    iCycles_cyclesMk₃, iCycles_cyclesMk₃, iCycles_cyclesMk₃, iCycles_cyclesMk₃,
    homCochainComplex_X_eqToHom_apply₃ (show ((2 : ℤ) + 0) = 1 + 0 + 1 by ring),
    homCochainComplex_X_eqToHom_apply₃ (show ((1 : ℤ) + 1) = 1 + 0 + 1 by ring),
    ← ModuleCat.comp_apply, HomologicalComplex.toCycles_i, homCochainComplex_d_hom₃]
  -- reconcile `(-1 : ℤ) = Int.negOnePow 1` and match the heart chain identity `hchainid`.
  rw [show ((-1 : ℤ)) = (Int.negOnePow 1 : ℤ) by
    rw [Int.negOnePow_one, Units.val_neg, Units.val_one]]
  exact hchainid

end ContinuousCohomology
