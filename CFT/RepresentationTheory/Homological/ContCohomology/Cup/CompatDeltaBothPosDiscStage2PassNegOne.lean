/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage1NegOne

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2PassNegOneBridge


/-!
# Route-(1) final assembly — stage 2a, degree `-1` (`N = 0`) twin

blueprint.tex `prop:profinite-cup-compat` (v'-β) proof body (continuous-cochain
route, L6380–L6500) / `cup:delta-both-tate` (a).

This module is the **`N = 0` twin** of
`ContinuousCohomology.profiniteCup_delta_both_posDisc_neg_stage2a` / `Stage2aOutput`
(`CompatDeltaBothPosDiscStage2Pass.lean`).  It consumes the degree-`-1` stage-1
output `profiniteCup_delta_both_posDisc_neg_stage1_negOne` / `Stage1OutputNegOne`
(`CompatDeltaBothPosDiscStage1NegOne.lean`) and passes its level-`W`
chain-Leibniz `= coboundary` identity `DeflLayerBothChainIdentityNegOne` to
layer-`W` `tateCohomology` classes, producing `Stage2aOutputNegOne … W : Prop`
and `profiniteCup_delta_both_posDisc_neg_stage2a_negOne … : ∃ W (hWU : W ≤ UT),
Stage2aOutputNegOne … W`.

The negative factor sits at Tate degree `-1` (`Int.negSucc 0`) in the
**norm-kernel** model: the negative representative datum is `(a, ha)`
(`a ∈ ₙ(T.X₃^W)`, `ha : N_{G⧸W} a = 0`), the negative-factor cochain over
`completeStandardComplex ℤ (G ⧸ W)` is `nkNegOneCochain (Rep.quotientToInvariants T.X₃ W) a`
(`CompatDeflLayerBothProfiniteNegOne.lean`), and the surviving negative Tate class
is `groupCohomology.tateNegOneClass (Rep.quotientToInvariants T.X₃ W) a ha` — in place of stage 2a's
`[NeZero N]` complete-resolution `y` / `botRelabelNegCochain` / `tateNegClass`.

The pass from the chain-level `= coboundary` identity to the `= 0` class identity
is the same evaluation-pairing annihilation + coboundary-kills-class mechanism as
stage 2a (`tateCupOfDiagonal_bridgeInv_homologyπ_tmul` + the descent-glue
helpers).  The three cocycle lemmas `deflLayer_a_conn_cocycle` /
`deflLayer_a''_cocycle` are reused unchanged, and `deflLayer_b_conn_cocycle` at
`N := 0` for the negative connecting cochain `b_conn : X_0 ⟶ Rep.quotientToInvariants T.X₁ W`
(degree `Int.negSucc 0 + 1 = 0`).  The **only** substituted step is the negative
factor: the `homologyπ_cyclesMk_botRelabelNegCochain` rewrite is replaced by the
bridge `homologyπ_cyclesMk_nkNegOneCochain`
(`CompatDeltaBothPosDiscStage2PassNegOneBridge.lean`, task
`dual-5-2-2-4-3-compat-lc-3-3-1-4-3-2-1-2-1`).

## `Int.negSucc 0`-vs-`-1` bookkeeping

`nkNegOneCochain` / its cocycle / the `homCochainComplex` `cyclesMk`/`homologyπ`
are all typed at `Int.negSucc 0`, whereas the Tate class machinery
(`tateNegOneClass`, the bridge lemma's comparison iso) is typed at `-1`.  These
are defeq (`(-1 : ℤ) = Int.negSucc 0` by `rfl`) but `rw`/`apply` re-typecheck at
`instances` transparency, at which the mixed goal is not type-correct.  As in the
bridge module, the single reconciliation step (`hneg`) is discharged in **term
mode** (default transparency accepts the defeq), keeping the whole class-identity
computation uniformly at `Int.negSucc 0` so `tateCupOfDiagonal_bridgeInv_homologyπ_tmul`
matches on both factors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace ContinuousCohomology

open TateCohomology ContinuousCohomology groupCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## Descent glue: local copies of the `private` helpers of Stage2Pass

These are the `private` comparison-bridge / cycle helpers of
`CompatDeltaBothPosDiscStage2Pass.lean` (not importable), re-copied verbatim.
The public helpers (`deflLayerClass`, `deflLayer_forget₂_cocycle`, the three
cocycle lemmas, `tateCupOfDiagonal_bridgeInv_homologyπ_tmul`) are imported. -/

section DescentGlue

-- Route P (p15-finite-refactor-7): hypothesis binder [Fintype _] -> [Finite _];
-- enumerations required by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- `Fintype` out of `[Finite]`: `port-source` carried a section-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` supplies the same `Fintype.ofFinite` datum (idiom of
-- `CFT/ProfiniteCup/DeflationFiberSum.lean`).
noncomputable local instance instFintypeOfFiniteCDBPS2PNO (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {H : Type} [Group H] [Finite H]

/-- Applying `forget₂ (ModuleCat ℤ) Ab` to a `ModuleCat ℤ` morphism and evaluating
at an element is evaluating the underlying linear map; local copy of the `private`
helper `forget₂Ab_apply₂` in `CompatDeltaBothPosDiscStage2Pass.lean`. -/
private lemma forget₂Ab_apply₃ {M N : ModuleCat ℤ} (f : M ⟶ N) (x : M) :
    (forget₂ (ModuleCat ℤ) Ab).map f x = f.hom x := rfl

/-- The differential of `homCochainComplex` is precomposition with the resolution
differential; local copy of the `private` helper `homCochainComplex_d_hom₂`. -/
private lemma homCochainComplex_d_hom₃ (A : Rep ℤ H) (i j : ℤ)
    (u : (groupCohomology.homCochainComplex A).X i) :
    ((groupCohomology.homCochainComplex A).d i j).hom u
      = (completeStandardComplex ℤ H).d j i ≫ u := by
  simp only [groupCohomology.homCochainComplex, ChainComplex.linearYonedaObj_d]
  rfl

/-- Degree-reindexing `eqToHom` on homology commutes with `homologyπ` (element
form); local copy of the `private` helper `homologyπ_comp_eqToHom_apply'`. -/
private lemma homologyπ_comp_eqToHom_apply₃
    {K : CochainComplex (ModuleCat ℤ) ℤ} {a b : ℤ} (h : a = b) (z : K.cycles a) :
    (eqToHom (congrArg (fun n => K.homology n) h)).hom ((K.homologyπ a).hom z)
      = (K.homologyπ b).hom ((eqToHom (congrArg (fun n => K.cycles n) h)).hom z) := by
  subst h; simp

/-- Degree-reindexing `eqToHom` on cycles commutes with `iCycles` (element form);
local copy of the `private` helper `iCycles_comp_eqToHom_apply'`. -/
private lemma iCycles_comp_eqToHom_apply₃
    {K : CochainComplex (ModuleCat ℤ) ℤ} {a b : ℤ} (h : a = b) (z : K.cycles a) :
    (K.iCycles b).hom ((eqToHom (congrArg (fun n => K.cycles n) h)).hom z)
      = (eqToHom (congrArg (fun n => K.X n) h)).hom ((K.iCycles a).hom z) := by
  subst h; simp

-- BUMP: A.1 `homCochainComplex` `linearYonedaObj` carrier seam (BUMP.md A.1 translation 5).
set_option backward.isDefEq.respectTransparency.types false in
/-- Degree-reindexing `eqToHom` on the `Hom`-cochain object is precomposition by
the resolution's degree-`eqToHom`; local copy of the `private` helper
`homCochainComplex_X_eqToHom_apply'`. -/
private lemma homCochainComplex_X_eqToHom_apply₃ {M : Rep ℤ H} {a b : ℤ} (h : a = b)
    (u : (homCochainComplex M).X a) :
    (eqToHom (congrArg (fun n => (homCochainComplex M).X n) h)).hom u
      = eqToHom (congrArg (fun n => (completeStandardComplex ℤ H).X n) h.symm) ≫ u := by
  subst h; simp

/-- The inverse comparison bridge commutes with the degree `eqToHom` bookkeeping
(element form); local copy of the `private` helper `bridge_inv_eqToHom_apply'`. -/
private lemma bridge_inv_eqToHom_apply₃ (S1 : Rep ℤ H) {a b : ℤ} (h : a = b)
    (x : (homCochainComplex S1).homology a) :
    (eqToHom (congrArg (tateCohomology S1) h)).hom
        ((tateCohomologyIsoLinearYonedaHomology S1 a).inv.hom x)
      = (tateCohomologyIsoLinearYonedaHomology S1 b).inv.hom
          ((eqToHom (congrArg (fun n => (homCochainComplex S1).homology n) h)).hom x) := by
  subst h; simp

/-- `iCycles` of a cocycle cup is the chain-level cup on the underlying cochains;
local copy of the `private` helper `iCycles_cyclesCup'`. -/
private lemma iCycles_cyclesCup₃ {A B Cc : Rep ℤ H} (D : DiagonalApprox ℤ H)
    (φ : A ⊗ B ⟶ Cc) (p q : ℤ)
    (za : (homCochainComplex A).cycles p) (zb : (homCochainComplex B).cycles q) :
    ((homCochainComplex Cc).iCycles (p + q)).hom ((cyclesCup D φ p q).hom (za ⊗ₜ[ℤ] zb))
      = cochainCup D φ p q (((homCochainComplex A).iCycles p).hom za)
          (((homCochainComplex B).iCycles q).hom zb) :=
  iCycles_cyclesCup_cochainCup D φ p q za zb

/-- `iCycles` (in `.hom` form) of a `cyclesMk` element recovers the underlying
cochain; local copy of the `private` helper `iCycles_cyclesMk'`. -/
private lemma iCycles_cyclesMk₃ {M : Rep ℤ H} (i j : ℤ)
    (hj : (ComplexShape.up ℤ).next i = j)
    (x : (forget₂ (ModuleCat ℤ) Ab).obj ((homCochainComplex M).X i))
    (hx : ((forget₂ (ModuleCat ℤ) Ab).map ((homCochainComplex M).d i j)) x = 0) :
    ((homCochainComplex M).iCycles i).hom ((homCochainComplex M).cyclesMk x j hj hx) = x := by
  have h := (homCochainComplex M).i_cyclesMk x j hj hx
  simpa only [forget₂Ab_apply₃] using h

/-- The norm-kernel class `tateNegOneClass A a ha` is the bridge-inverse image of the
homology class of the norm-kernel cochain `nkNegOneCochain A a`, with the comparison iso and
`homologyπ`/`cyclesMk` all at the index `Int.negSucc 0` (the second degree of
`tateCupOfDiagonal` in the stage-2a identity); the `Int.negSucc 0`-vs-`-1` reconciliation
against `homologyπ_cyclesMk_nkNegOneCochain` (typed at `-1`) is discharged in term mode. -/
private lemma tateNegOneClass_eq_bridgeInv_homologyπ [DecidableEq H] (A : Rep ℤ H) (a : A)
    (ha : (TateCohomology.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk ℤ H).app A).hom a) = 0) :
    groupCohomology.tateNegOneClass A a ha
      = (tateCohomologyIsoLinearYonedaHomology A (Int.negSucc 0)).inv.hom
          (((homCochainComplex A).homologyπ (Int.negSucc 0)).hom
            ((homCochainComplex A).cyclesMk (nkNegOneCochain A a) (Int.negSucc 0 + 1) (by simp)
              (deflLayer_forget₂_cocycle A (Int.negSucc 0) (nkNegOneCochain A a)
                (nkNegOneCochain_comp_d A a ha)))) :=
  Eq.trans (ModuleCat.inv_hom_apply (tateCohomologyIsoLinearYonedaHomology A (-1))
      (groupCohomology.tateNegOneClass A a ha)).symm
    (congrArg (fun w => (tateCohomologyIsoLinearYonedaHomology A (Int.negSucc 0)).inv.hom w)
      (homologyπ_cyclesMk_nkNegOneCochain A a ha).symm)

-- `linearYonedaObj` carrier seam: the cochains are morphisms `X_n ⟶ A` fed to
-- `cyclesMk` on `(homCochainComplex A).X n` (BUMP.md A.1 translation 5).
set_option backward.isDefEq.respectTransparency.types false in
/-- **A two-term cochain identity lifts to cycles.**  If the chain-level identity
`a₁ ∪ b₃ + (-1)^p • a₃ ∪ b₁ = ∂ (a₂ ∪ b₂)` holds (degree bookkeeping by `eqToHom`), then
the cocycle cups of the four cocycles `a₁, b₃, a₃, b₁` (`cyclesCup` of their `cyclesMk`)
add up to the boundary `toCycles (a₂ ∪ b₂)` in the cycles of degree `p + q + 1`.  Both sides
are compared after `iCycles` (a monomorphism), where they are the two sides of the
hypothesis.  This is the cycle-level step of every two-term connecting-class identity; local
copy of the `private` helper `cyclesCup_two_term_eq_toCycles` of
`CompatDeltaBothPosDiscStage2Pass.lean`. -/
-- blueprint.tex cup:delta-both-tate (a) — the coboundary dies on classes
private lemma cyclesCup_two_term_eq_toCycles₃ (D : DiagonalApprox ℤ H)
    {A₁ A₂ A₃ B₁ B₂ B₃ Cc : Rep ℤ H}
    (ψr : A₁ ⊗ B₃ ⟶ Cc) (ψl : A₃ ⊗ B₁ ⟶ Cc) (ψ : A₂ ⊗ B₂ ⟶ Cc) (p q : ℤ)
    (a₁ : (completeStandardComplex ℤ H).X (p + 1) ⟶ A₁)
    (b₃ : (completeStandardComplex ℤ H).X q ⟶ B₃)
    (a₃ : (completeStandardComplex ℤ H).X p ⟶ A₃)
    (b₁ : (completeStandardComplex ℤ H).X (q + 1) ⟶ B₁)
    (a₂ : (completeStandardComplex ℤ H).X p ⟶ A₂)
    (b₂ : (completeStandardComplex ℤ H).X q ⟶ B₂)
    (ha₁ : (forget₂ (ModuleCat ℤ) Ab).map ((homCochainComplex A₁).d (p + 1) (p + 1 + 1)) a₁ = 0)
    (hb₃ : (forget₂ (ModuleCat ℤ) Ab).map ((homCochainComplex B₃).d q (q + 1)) b₃ = 0)
    (ha₃ : (forget₂ (ModuleCat ℤ) Ab).map ((homCochainComplex A₃).d p (p + 1)) a₃ = 0)
    (hb₁ : (forget₂ (ModuleCat ℤ) Ab).map ((homCochainComplex B₁).d (q + 1) (q + 1 + 1)) b₁ = 0)
    (hchain : (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫
          cochainCup D ψr (p + 1) q a₁ b₃)
        + (Int.negOnePow p : ℤ) •
          (eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫
            cochainCup D ψl p (q + 1) a₃ b₁)
        = (completeStandardComplex ℤ H).d (p + q + 1) (p + q) ≫ cochainCup D ψ p q a₂ b₂) :
    (eqToHom (congrArg (fun n => (homCochainComplex Cc).cycles n)
          (show ((p + 1) + q : ℤ) = p + q + 1 by ring))).hom
        ((cyclesCup D ψr (p + 1) q).hom
          ((homCochainComplex A₁).cyclesMk a₁ (p + 1 + 1) (by simp) ha₁ ⊗ₜ[ℤ]
            (homCochainComplex B₃).cyclesMk b₃ (q + 1) (by simp) hb₃))
      + (-1 : ℤ) ^ p.natAbs •
          (eqToHom (congrArg (fun n => (homCochainComplex Cc).cycles n)
              (show (p + (q + 1) : ℤ) = p + q + 1 by ring))).hom
            ((cyclesCup D ψl p (q + 1)).hom
              ((homCochainComplex A₃).cyclesMk a₃ (p + 1) (by simp) ha₃ ⊗ₜ[ℤ]
                (homCochainComplex B₁).cyclesMk b₁ (q + 1 + 1) (by simp) hb₁))
      = ((homCochainComplex Cc).toCycles (p + q) (p + q + 1)).hom
          (cochainCup D ψ p q a₂ b₂) := by
  apply (ModuleCat.mono_iff_injective ((homCochainComplex Cc).iCycles (p + q + 1))).mp
    inferInstance
  rw [map_add, map_zsmul,
    iCycles_comp_eqToHom_apply₃ (show ((p + 1) + q : ℤ) = p + q + 1 by ring),
    iCycles_comp_eqToHom_apply₃ (show (p + (q + 1) : ℤ) = p + q + 1 by ring),
    iCycles_cyclesCup₃, iCycles_cyclesCup₃,
    iCycles_cyclesMk₃, iCycles_cyclesMk₃, iCycles_cyclesMk₃, iCycles_cyclesMk₃,
    homCochainComplex_X_eqToHom_apply₃ (show ((p + 1) + q : ℤ) = p + q + 1 by ring),
    homCochainComplex_X_eqToHom_apply₃ (show (p + (q + 1) : ℤ) = p + q + 1 by ring),
    ← ModuleCat.comp_apply, HomologicalComplex.toCycles_i, homCochainComplex_d_hom₃,
    ← Int.coe_negOnePow ℤ p]
  exact hchain

end DescentGlue

/-! ## Stage-2a output package and existence theorem (degree `-1`) -/

open scoped Classical in
/-- **Stage-2a output package at a fixed open normal `W`, degree `-1` (`N = 0`).**
The `N = 0` / norm-kernel twin of `Stage2aOutput`
(`CompatDeltaBothPosDiscStage2Pass.lean`), with `W` **explicit** and `[NeZero N]`
dropped.  Extends `Stage1OutputNegOne` with the derived cocycle witnesses for the
three connecting cochains and the **level-`W` two-term `tateCupOfDiagonal … = 0`
class identity** obtained by passing `DeflLayerBothChainIdentityNegOne` to
layer-`W` `tateCohomology` classes.  The four connecting homology classes are

* `POS      = deflLayerClass (Rep.quotientToInvariants S.X₁ W) (m+1) a_conn`,
* `AHAT_W   = deflLayerClass (Rep.quotientToInvariants S.X₃ W) m a''`,
* `NEGCONN  = deflLayerClass (Rep.quotientToInvariants T.X₁ W) (Int.negSucc 0 + 1) b_conn`,
* `NEGα     = tateNegOneClass (Rep.quotientToInvariants T.X₃ W) a ha`   (at Tate degree `-1`),

spelled out so stage 2b/2c can identify them with the whole-module connecting
classes.  The negative representative `(a, ha)` is the norm-kernel datum, and its
connecting cochain is `nkNegOneCochain (Rep.quotientToInvariants T.X₃ W) a`.

`@[implicit_reducible]`: a transparent wrapper — a named `Prop` (an `∃ … ∧ …` with no data of
its own, the degree `-1` twin of the tagged `Stage2aOutput`), so the producer's
anonymous-constructor proof sees through it without a transparency seam. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) proof body / cup:delta-both-tate (a), degree -1
@[implicit_reducible]
def Stage2aOutputNegOne
    (S T : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C) (φ_left : S.X₃ ⊗ T.X₁ ⟶ C) (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (hd₃ : ContinuousCohomology.IsDiscrete S.X₃)
    (m : ℤ) (hm : 1 ≤ m) (hmn : m.toNat + 1 = (m + 1).toNat)
    (hi : (-1 : ℤ) ≤ 0)
    (ahat : (forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (tateProfinite S.X₃ m))
    (α : tateProfinite T.X₃ (-1))
    (W : OpenNormalSubgroup G) : Prop :=
  -- `φ` is part of the uniform stage-1/2 interface but not of this identity; the `let`
  -- (zeta-reducible) is the use that keeps the binder name of `port-source` (TechDebt §12).
  let _ := φ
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
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants S.X₃ (W : Subgroup G))).d
            m (m + 1))
        a'' = 0)
    (hcb : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).d
          (Int.negSucc 0 + 1) (Int.negSucc 0 + 1 + 1)) b_conn = 0),
    ahat = (tateProfiniteContCohomologyIso S.X₃ hd₃ m hm).inv.hom
              (contClass S.X₃ m.toNat (m + 1).toNat hmn z'' hz'') ∧
    (tateProfiniteπ T.X₃ (-1) hi W).hom α
        = groupCohomology.tateNegOneClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a ha ∧
    a_lift = eqToHom (congrArg (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X
          (Int.toNat_of_nonneg (le_trans zero_le_one hm)).symm)
        ≫ descendContCochainMorphism S.X₂ W m.toNat z hcz.1 hcz.2 ∧
    a_conn = eqToHom (congrArg (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X
          (Int.toNat_of_nonneg (by linarith : (0 : ℤ) ≤ m + 1)).symm)
        ≫ descendContCochainMorphism S.X₁ W (m + 1).toNat x hcx.1 hcx.2 ∧
    -- the level-`W` two-term `tateCupOfDiagonal … = 0` class identity
    (eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
          (show ((m + 1) + Int.negSucc 0 : ℤ) = m + Int.negSucc 0 + 1 by ring))).hom
        ((groupCohomology.tateCupOfDiagonal D (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
            (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (Rep.quotientToInvariants C
                (W : Subgroup G))
            (fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G)) (m + 1)
            (Int.negSucc 0)).hom
          (deflLayerClass (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (m + 1) a_conn hca ⊗ₜ[ℤ]
            groupCohomology.tateNegOneClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a ha))
      + ((-1 : ℤ) ^ m.natAbs) •
          (eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
              (show (m + (Int.negSucc 0 + 1) : ℤ) = m + Int.negSucc 0 + 1 by ring))).hom
            ((groupCohomology.tateCupOfDiagonal D (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
                (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) (Rep.quotientToInvariants C
                    (W : Subgroup G))
                (fixedTensorPairing S.X₃ T.X₁ C φ_left (W : Subgroup G)) m
                (Int.negSucc 0 + 1)).hom
              (deflLayerClass (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m a'' haa ⊗ₜ[ℤ]
                deflLayerClass (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) (Int.negSucc 0 + 1)
                  b_conn hcb))
      = 0

open scoped Classical in
-- BUMP: A.1 `homCochainComplex` `linearYonedaObj` carrier seam (BUMP.md A.1 translation 5).
attribute [local implicit_reducible] CategoryTheory.linearYoneda ChainComplex.linearYonedaObj in
/-- **Route-(1) final assembly, stage 2a — degree `-1` (`N = 0`) twin.**  Passing
the stage-1 level-`W` `DeflLayerBothChainIdentityNegOne` cochain identity to
layer-`W` `tateCohomology` classes yields, for the same open normal `W`, the
`Stage2aOutputNegOne` package: the RHS coboundary vanishes on classes and each
surviving `cochainCup` class is re-expressed as `tateCupOfDiagonal` of the
connecting-datum homology classes, with the negative factor represented as the
norm-kernel `tateNegOneClass` at degree `-1`.  Consumes
`profiniteCup_delta_both_posDisc_neg_stage1_negOne`; the only substituted step vs
stage 2a is the negative-factor bridge `homologyπ_cyclesMk_nkNegOneCochain`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) proof body (continuous-cochain route, L6380–L6500)
-- blueprint.tex profinite-cup:cts-delta / cup:delta-both-tate (a), degree -1
theorem profiniteCup_delta_both_posDisc_neg_stage2a_negOne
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
    (hi : (-1 : ℤ) ≤ 0)
    (ahat : (forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (tateProfinite S.X₃ m))
    (α : tateProfinite T.X₃ (-1)) :
    ∃ (W : OpenNormalSubgroup G) (_hWU : (W : Subgroup G) ≤ (UT : Subgroup G)),
      Stage2aOutputNegOne S T C φ φ_left φ_right hd₃ m hm hmn hi ahat α W := by
  -- Length (≈ 80 lines): necessary — the bookkeeping of the three cocycle witnesses and the
  -- bridge / `eqToHom` rewrites at concrete `Rep.quotientToInvariants _ W` coefficients, whose
  -- spelled-out types make each step several lines. The two reusable steps are extracted: the
  -- cycle-level two-term identity is `cyclesCup_two_term_eq_toCycles₃` (the local copy of the
  -- `N ≥ 1` twin's helper; it replaced a 55-line inline `have`) and the norm-kernel bridge is
  -- `tateNegOneClass_eq_bridgeInv_homologyπ`. No construction is at fault (stage 1 hands over
  -- exactly the needed data); not circular: both lemmas are generic and use no stage-2 fact.
  obtain ⟨W, hWU, hout⟩ := profiniteCup_delta_both_posDisc_neg_stage1_negOne S T hS hT C φ
    φ_left φ_right hleft hright hd₁ hd₂ hd₃ UT hT₁ hT₂ hT₃ m hm hmn hi ahat α
  obtain ⟨D, z'', hz'', a_lift, a_conn, a'', hga, hfa, a, ha,
    z, x, hcz, hcx, hlift, hx, hxv, hahat, hyclass, hLid, hCid, hE⟩ := hout
  obtain ⟨b_lift, b_conn, hbg, hbf, hchainid⟩ := hE
  -- derived cocycle witnesses via the three cocycle lemmas of Stage2Pass (N := 0).
  have hca : (forget₂ (ModuleCat ℤ) Ab).map
      ((homCochainComplex (Rep.quotientToInvariants S.X₁ (W : Subgroup G))).d (m + 1) (m + 1 + 1))
      a_conn = 0 :=
    deflLayer_forget₂_cocycle (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (m + 1) a_conn (by
      have h := deflLayer_a_conn_cocycle S hS W m a_lift a_conn hfa
      rwa [show (m + 1 + 1 : ℤ) = m + 2 by ring])
  have haa : (forget₂ (ModuleCat ℤ) Ab).map
      ((groupCohomology.homCochainComplex (Rep.quotientToInvariants S.X₃ (W : Subgroup G))).d
        m (m + 1))
      a'' = 0 :=
    deflLayer_forget₂_cocycle (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m a''
      (deflLayer_a''_cocycle S W m a_lift a_conn a'' hga hfa)
  have hcb : (forget₂ (ModuleCat ℤ) Ab).map
      ((groupCohomology.homCochainComplex (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).d
        (Int.negSucc 0 + 1) (Int.negSucc 0 + 1 + 1)) b_conn = 0 := by
    -- Inline `deflLayer_forget₂_cocycle`'s body (`rw`-matching keeps `b_conn` in place,
    -- avoiding the stuck `↑(homCochainComplex.X (Int.negSucc 0 + 1))` defeq check that an
    -- explicit-argument application triggers at the closed index `Int.negSucc 0 + 1`).
    rw [forget₂Ab_apply₃, homCochainComplex_d_hom₃]
    have h := deflLayer_b_conn_cocycle T hT W 0 b_lift b_conn hbf
    rwa [show (Int.negSucc 0 + 1 + 1 : ℤ) = Int.negSucc 0 + 2 by ring]
  refine ⟨W, hWU, D, z'', hz'', a_lift, a_conn, a'', hga, hfa, a, ha,
    z, x, hcz, hcx, hlift, hx, hxv, b_lift, b_conn, hbg, hbf,
    hca, haa, hcb, hahat, hyclass, hLid, hCid, ?_⟩
  -- The two-term `tateCupOfDiagonal … = 0` class identity: replay the abstract
  -- descent at the stage-1 cochains (`DeflLayerBothChainIdentityNegOne`), killing
  -- the RHS coboundary on classes and re-expressing each surviving `cochainCup`
  -- class via `tateCupOfDiagonal_bridgeInv_homologyπ_tmul` + the `iCycles_cyclesCup₃`
  -- bridge.  The ONLY change from stage 2a is the negative-factor bridge.
  simp only [deflLayerClass]
  -- Rewrite the negative Tate class factor as a bridge-inverse homology class of
  -- the norm-kernel negative cochain (whose class is `tateNegOneClass`).  The
  -- comparison iso and the `homologyπ`/`cyclesMk` are both forced to `Int.negSucc 0`
  -- here (matching `tateCupOfDiagonal`'s second degree); the `Int.negSucc 0`-vs-`-1`
  -- reconciliation against the bridge lemma (typed at `-1`) is discharged in term mode.
  rw [tateNegOneClass_eq_bridgeInv_homologyπ (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a ha]
  rw [tateCupOfDiagonal_bridgeInv_homologyπ_tmul, tateCupOfDiagonal_bridgeInv_homologyπ_tmul,
    bridge_inv_eqToHom_apply₃ (Rep.quotientToInvariants C (W : Subgroup G))
      (show ((m + 1) + Int.negSucc 0 : ℤ) = m + Int.negSucc 0 + 1 by ring),
    bridge_inv_eqToHom_apply₃ (Rep.quotientToInvariants C (W : Subgroup G))
      (show (m + (Int.negSucc 0 + 1) : ℤ) = m + Int.negSucc 0 + 1 by ring)]
  have hinj : Function.Injective (ModuleCat.Hom.hom
      (tateCohomologyIsoLinearYonedaHomology (Rep.quotientToInvariants C (W : Subgroup G))
        (m + Int.negSucc 0 + 1)).inv) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  rw [← map_zsmul, ← map_add,
    ← map_zero (ModuleCat.Hom.hom (tateCohomologyIsoLinearYonedaHomology
      (Rep.quotientToInvariants C (W : Subgroup G)) (m + Int.negSucc 0 + 1)).inv), hinj.eq_iff,
    homologyπ_comp_eqToHom_apply₃
      (show ((m + 1) + Int.negSucc 0 : ℤ) = m + Int.negSucc 0 + 1 by ring),
    homologyπ_comp_eqToHom_apply₃
      (show (m + (Int.negSucc 0 + 1) : ℤ) = m + Int.negSucc 0 + 1 by ring),
    ← map_zsmul, ← map_add]
  -- the argument is the coboundary `∂ (cochainCup φ a_lift b_lift)`, killed by
  -- `homologyπ`; the boundary identity is exactly the stage-1 `hchainid` after
  -- reconciling the sign `(-1)^m.natAbs = m.negOnePow`.
  have hbd := cyclesCup_two_term_eq_toCycles₃ D
    (fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G))
    (fixedTensorPairing S.X₃ T.X₁ C φ_left (W : Subgroup G))
    (fixedTensorPairing S.X₂ T.X₂ C φ (W : Subgroup G)) m (Int.negSucc 0)
    a_conn (nkNegOneCochain (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a)
    a'' b_conn a_lift b_lift hca
    (deflLayer_forget₂_cocycle (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (Int.negSucc 0)
      (nkNegOneCochain (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a)
      (nkNegOneCochain_comp_d (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a ha))
    haa hcb hchainid
  rw [hbd]
  -- Generalise the boundary cochain (whose `completeStandardComplex.X (m + Int.negSucc 0)`
  -- type is not reducibly the expected `homCochainComplex.X (…)` at this closed index) so
  -- the final `homologyπ ∘ toCycles = 0` closure does not re-check that coercion.
  generalize (cochainCup D (fixedTensorPairing S.X₂ T.X₂ C φ (W : Subgroup G)) m (Int.negSucc 0)
      a_lift b_lift) = w
  rw [← ModuleCat.comp_apply, HomologicalComplex.toCycles_comp_homologyπ]
  rfl

end ContinuousCohomology
