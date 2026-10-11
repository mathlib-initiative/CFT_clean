/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscSeamZeroReprAt

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatPosDiscRepr

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatPosLayerDatumBridge


/-!
# Seam route-(1): common-layer positive `S`-datum + seam negative datum + level-`W`
chain-Leibniz heart at `(p = 1, q = 0)`

blueprint.tex `prop:profinite-cup-compat` (v'-β) proof body (continuous-cochain
route) / `profinite-cup:cts-delta` / `cup:delta-both` (Prop. 2.20)(a) / `cup:tate`.

Deliverable **1** of the seam chain-Leibniz building block
`dual-5-2-2-4-3-compat-lc-3-3-1-4-3-1-2`.  It is the seam analog of stage 1 for
the positive-discrete dual route (`CompatDeltaBothPosDiscStage1.lean`) at Tate
degree `m = 1`, but the *negative* factor is not the `Int.negSucc` complete-
resolution deflation cochain: it is the **ordinary degree-`0`/`1` seam
representative** produced by `exists_seamZeroRepr_layerDescent_at`
(`CompatDeltaBothPosDiscSeamZeroReprAt.lean`).  Hence NO layer SES for `S`, NO
`botRelabelNegCochain`/bot-relabel machinery — the negative datum sits at genuine
degrees `(0, 1, 0)` and feeds `groupCohomology.cochainCup_delta_both_heart` directly at
`(p, q) = (1, 0)` (that heart is fully degree-generic in `p q : ℤ`).

## Shape (`SeamStage2aChainOutput`)

The raw level-`W` chain identity `whnf`-times-out under an existentially-bound
`W` during *statement* elaboration, so — mirroring `Stage1Output` — it is wrapped
in a `def`-packaged `Prop` with `W` (and `hWU : W ≤ UT`) an **explicit**
parameter.  The producer theorem's conclusion is
`∃ W (hWU : W ≤ UT), SeamStage2aChainOutput … W hWU`.

The package bundles: the diagonal approximation `D`; the positive `S` continuous
cocycle `z''` (with `ahat = tateProfiniteContCohomologyIso.inv (contClass z'')`);
the level-`W` positive connecting datum `(a_lift, a_conn, a'')` at degrees
`(1, 2, 1)`; the seam negative datum `(b'', b_lift, b_conn)` at degrees
`(0, 1, 0)` with its cocycle witnesses, `Ĥ⁰`-class identity, and finite-layer
descent identity; and the level-`W` signed two-term `= coboundary` chain
identity.

Deliverable 2 (`…-4-3-1-2-2`) pushes this chain identity to the `tateCohomology`
class two-term `= 0` identity in `Ĥ²(G ⧸ W, Rep.quotientToInvariants C W)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace ContinuousCohomology

open TateCohomology ContinuousCohomology groupCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

open scoped Classical in
/-- **Seam route-(1) stage-2a chain output package** at a fixed open normal
`W ≤ UT`.  Bundles the diagonal approximation, the positive continuous cocycle
`z''` (with the class identification of `ahat`), the level-`W` positive
connecting datum `(a_lift, a_conn, a'')` at degrees `(1, 2, 1)`, the seam
negative datum `(b'', b_lift, b_conn)` at degrees `(0, 1, 0)` (with its cocycle
witnesses, `Ĥ⁰`-class identity, and finite-layer descent identity), and the
level-`W` signed two-term `= coboundary` cochain identity of
`groupCohomology.cochainCup_delta_both_heart` at `(p, q) = (1, 0)`.

`W` and `hWU` are explicit parameters so the deflLayer chain identity never
appears under an existential during statement elaboration (mirrors
`Stage1Output`). -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
-- blueprint.tex cup:delta-both (a) / cup:tate
@[implicit_reducible]
def SeamStage2aChainOutput
    (S T : ShortComplex (Rep ℤ G)) (hT : T.ShortExact) (C : Rep ℤ G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C) (φ_left : S.X₃ ⊗ T.X₁ ⟶ C) (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (hd₃ : ContinuousCohomology.IsDiscrete S.X₃)
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (ahat : (forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (tateProfinite S.X₃ 1))
    (α : tateProfinite T.X₃ 0)
    (W : OpenNormalSubgroup G) (hWU : (W : Subgroup G) ≤ (UT : Subgroup G)) : Prop :=
  ∃ (D : groupCohomology.DiagonalApprox ℤ (G ⧸ (W : Subgroup G)))
    (z'' : contCochainSubmodule S.X₃ (1 : ℤ).toNat)
    (hz'' : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
        ((contCochainComplex S.X₃).d (1 : ℤ).toNat ((1 : ℤ) + 1).toNat) z'' = 0)
    (a_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 1
        ⟶ Rep.quotientToInvariants S.X₂ (W : Subgroup G))
    (a_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (1 + 1)
        ⟶ Rep.quotientToInvariants S.X₁ (W : Subgroup G))
    (a'' : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 1
        ⟶ Rep.quotientToInvariants S.X₃ (W : Subgroup G))
    (_hga : a_lift ≫ fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G) = a'')
    (_hfa : a_conn ≫ fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d (1 + 1) 1 ≫ a_lift)
    (b'' : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 0
        ⟶ Rep.quotientToInvariants T.X₃ (W : Subgroup G))
    (hcb'' : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex
            (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).d 0 (0 + 1))
          b'' = 0)
    (b_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 0
        ⟶ Rep.quotientToInvariants T.X₂ (W : Subgroup G))
    (b_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 1
        ⟶ Rep.quotientToInvariants T.X₁ (W : Subgroup G))
    (hcb : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex
            (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).d 1 (1 + 1))
          b_conn = 0)
    (_hgb : b_lift ≫ fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G) = b'')
    (_hfb : b_conn ≫ fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d 1 0 ≫ b_lift)
    (_hb''class : deflLayerClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 0 b'' hcb''
        = (tateProfiniteπ T.X₃ 0 le_rfl W).hom α)
    (_hbconnclass : deflLayerClass (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) 1 b_conn hcb
        = (TateCohomology.δ (layerShortExact T hT UT hT₁ hT₂ hT₃ W hWU) 0).hom
            (deflLayerClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 0 b'' hcb'')),
    -- the positive-factor class identification of `ahat` (`m = 1`)
    ahat = (tateProfiniteContCohomologyIso S.X₃ hd₃ 1 (by norm_num)).inv.hom
              (contClass S.X₃ (1 : ℤ).toNat ((1 : ℤ) + 1).toNat (by decide) z'' hz'') ∧
    -- the level-`W` signed two-term `= coboundary` chain identity at `(p, q) = (1, 0)`
    (eqToHom (by rw [show ((1 : ℤ) + 0 + 1 : ℤ) = ((1 : ℤ) + 1) + 0 by ring]) ≫
        groupCohomology.cochainCup D
          (fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G))
          (1 + 1) 0 a_conn b'')
      + (Int.negOnePow 1 : ℤ) •
        (eqToHom (by rw [show ((1 : ℤ) + 0 + 1 : ℤ) = 1 + 1 by ring]) ≫
          groupCohomology.cochainCup D
            (fixedTensorPairing S.X₃ T.X₁ C φ_left (W : Subgroup G))
            1 1 a'' b_conn)
      = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d (1 + 0 + 1) (1 + 0) ≫
          groupCohomology.cochainCup D
            (fixedTensorPairing S.X₂ T.X₂ C φ (W : Subgroup G))
            1 0 a_lift b_lift

open scoped Classical in
/-- **Seam route-(1), stage-2a chain producer.**  For `S T` short exact, the
ambient evaluation pairings `φ`/`φ_left`/`φ_right` with the two compatibility
squares `hleft`/`hright`, `S`-discreteness `hd₁/hd₂/hd₃`, a trivializing open
normal `UT` for `T`, and connecting-class data `ahat : tateProfinite S.X₃ 1`,
`α : tateProfinite T.X₃ 0`, there is a common open normal `W ≤ UT` for which the
`SeamStage2aChainOutput` package holds.

The single common layer `W ≤ UT` is refined so that the positive `S`-side
continuous cochains `z, ∂z, x` are all `W`-continuous
(`exists_posBundle_commonLayer`); the seam degree-`0` negative representative is
then read at that *same* layer via `exists_seamZeroRepr_layerDescent_at`.  The
level-`W` chain identity is the degree-generic heart
`groupCohomology.cochainCup_delta_both_heart` fed at `(p, q) = (1, 0)` with the fixed
pairings and the two level-`W` both-heart squares
`fixedTensorPairing_sq_both_left/right`.

Deliverable 2 (`…-4-3-1-2-2`) consumes this to pass to `tateCohomology` classes. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) proof body (continuous-cochain route)
-- blueprint.tex profinite-cup:cts-delta / cup:delta-both (a) / cup:tate
theorem exists_seamStage2aChain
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
      SeamStage2aChainOutput S T hT C φ φ_left φ_right hd₃ UT hT₁ hT₂ hT₃ ahat α W hWU := by
  classical
  -- Step 1: positive-factor continuous cocycle representative bundle (W-free).
  obtain ⟨z'', hz'', z, hlift, x, hx, hxv, hahat⟩ :=
    tateProfinite_posDisc_contRepr S hSE hd₁ hd₂ hd₃ 1 (by norm_num) (by decide) ahat
  -- Step 2: common finer layer `W ≤ UT` making `z, ∂z, x` all `W`-continuous.
  obtain ⟨W, hWU, hcz, hcdz, hcx⟩ :=
    exists_posBundle_commonLayer (S := S) UT z
      (((contCochainComplex S.X₂).d (1 : ℤ).toNat ((1 : ℤ) + 1).toNat).hom z) x
  -- Step 3: bridge the positive continuous datum into `completeStandardComplex`/`fixedRep`.
  obtain ⟨a_lift, a_conn, a'', hga, hfa⟩ :=
    exists_posLayerDatum_bridge S 1 W z'' z hlift x hx hcz hcdz hcx
  -- Step 4: read the seam degree-`0` negative representative at the same layer `W`.
  obtain ⟨b'', hcb'', b_lift, b_conn, hcb, hgb, hfb, hb''class, hbconnclass⟩ :=
    exists_seamZeroRepr_layerDescent_at T hT UT hT₁ hT₂ hT₃ W hWU α
  -- Step 5: a diagonal approximation on `completeStandardComplex ℤ (G ⧸ W)`.
  obtain ⟨D⟩ := groupCohomology.exists_diagonalApprox (k := ℤ) (H := G ⧸ (W : Subgroup G))
  refine ⟨W, hWU, D, z'', hz'', a_lift, a_conn, a'', hga, hfa, b'', hcb'', b_lift, b_conn, hcb,
    hgb, hfb, hb''class, hbconnclass, hahat, ?_⟩
  -- Step 6: the degree-generic chain-Leibniz heart at `(p, q) = (1, 0)`.
  exact groupCohomology.cochainCup_delta_both_heart D
    (fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)) (fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G))
    (fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)) (fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G))
    (fixedTensorPairing S.X₂ T.X₂ C φ (W : Subgroup G))
    (fixedTensorPairing S.X₃ T.X₁ C φ_left (W : Subgroup G))
    (fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G))
    (fixedTensorPairing_sq_both_left S T C φ φ_left hleft (W : Subgroup G))
    (fixedTensorPairing_sq_both_right S T C φ φ_right hright (W : Subgroup G))
    1 0 a_lift a_conn a'' b_lift b_conn b'' hga hfa hgb hfb

end ContinuousCohomology
