/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeflLayerBothProfinite

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeflLayerBothProfiniteNegOne

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatPosLayerDatumBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatCommonLayerNegOne

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerShortExact

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalChain


/-!
# Route-(1) final assembly — stage 1, degree `-1` (`N = 0`) twin

blueprint.tex `prop:profinite-cup-compat` (v'-β) proof body (continuous-cochain
route (1), L6380–L6500) / `profinite-cup:cts-delta`.

This module is the **`N = 0` twin** of `CompatDeltaBothPosDiscStage1.lean`
(`profiniteCup_delta_both_posDisc_neg_stage1` / `Stage1Output`); it is stage 1 of
the degree-`-1` route-(1) final assembly for `profiniteCup_delta_both_posDisc_neg`
in the `m = 2` branch, where the first `T`-factor
`α : tateProfinite T.X₃ (q - 1)` sits at Tate degree `q - 1 = -1 = Int.negSucc 0`.

At degree `-1` the negative factor is represented in the **norm-kernel** model
(`groupCohomology.tateNegOneClass`): a norm-kernel element `a ∈ ₙ(T.X₃^W)`
(`ha : N_{G⧸W} a = 0` via `normCoinvariantsToInvariants`) rather than the
`[NeZero N]` complete-resolution value function `y` / `groupCohomology.tateNegClass`
(which is invalid at `N = 0`; see `CFT/Foundations/TateNegModel.lean:707-713`).
Accordingly the negative-factor cochain over `completeStandardComplex ℤ (G ⧸ W)`
at degree `Int.negSucc 0` is the **landed** `nkNegOneCochain (Rep.quotientToInvariants T.X₃ W) a`
(`CompatDeflLayerBothProfiniteNegOne.lean`, task
`dual-5-2-2-4-3-compat-lc-3-3-1-4-3-2-1-1-1`), in place of
`botRelabelNegCochain (Rep.quotientToInvariants T.X₃ W) N y`.

## Producers wired here

* `exists_Brepr_commonLayer_negOne` (`CompatCommonLayerNegOne.lean`) — the degree-`-1`
  norm-kernel common-layer bundle: `z''`, the `W`-continuous positive cochains
  `z, ∂z, x`, and the negative norm-kernel datum `(a, ha)` at a single open normal
  `W ≤ UT` (the layer is refined below the trivializing layer `UT` of `T`).
* `layerShortExact` (`LayerShortExact.lean`) — level-`W` short exactness of `T`.
* `exists_diagonalApprox` (`DiagonalChain.lean`) — a diagonal approximation.
* `exists_posLayerDatum_bridge_descend` (`CompatPosLayerDatumBridge.lean`) — the
  positive layer datum bridge (reused verbatim from stage 1; the positive factor
  lives at degree `1 ≤ m`, independent of the negative Tate degree).
* `deflLayer_chainLeibniz_both_profinite_negOne` — the degree-`-1` / norm-kernel
  analog of `deflLayer_chainLeibniz_both_profinite`, producing the level-`W`
  signed two-term `= coboundary` chain identity `DeflLayerBothChainIdentityNegOne`
  (landed, task `dual-5-2-2-4-3-compat-lc-3-3-1-4-3-2-1-1-1-1`); its conclusion is
  defeq `DeflLayerBothChainIdentityNegOne` and discharges the final step directly.

## Elaboration note

As in stage 1, the raw level-`W` deflLayer identity under an existentially-bound
`W` `whnf`-times-out during *statement* elaboration; it is wrapped in the `def`s
`DeflLayerBothChainIdentityNegOne` / `Stage1OutputNegOne` with `W` an **explicit**
parameter, and the theorem conclusion is the single application
`∃ W (hWU : W ≤ UT), Stage1OutputNegOne … W`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace ContinuousCohomology

open TateCohomology ContinuousCohomology groupCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

open scoped Classical in
/-- The level-`W` **signed two-term `= coboundary`** chain identity at Tate degree
`-1` (`Int.negSucc 0`, `N = 0`), packaged as a `Prop` with `W` an explicit
parameter.  This is the degree-`-1` / norm-kernel analog of
`DeflLayerBothChainIdentity` (`CompatDeltaBothPosDiscStage1.lean`), with the
negative factor cochain the **landed** `nkNegOneCochain (Rep.quotientToInvariants T.X₃ W) a`
(built from the norm-kernel element `a`) in place of
`botRelabelNegCochain (Rep.quotientToInvariants T.X₃ W) N y`, and the connecting cochain
`b_conn : X_0 ⟶ Rep.quotientToInvariants T.X₁ W` at `Int.negSucc 0 + 1 = 0`.

It is exactly the conclusion of `deflLayer_chainLeibniz_both_profinite_negOne`
(task `dual-5-2-2-4-3-compat-lc-3-3-1-4-3-2-1-1-1-1`).

`@[implicit_reducible]`: a transparent wrapper — a named `Prop` (an `∃ … ∧ …` with no data of
its own), so the producer's anonymous-constructor proof and the consumers' `obtain` see through
it without a transparency seam. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta (degree -1)
@[implicit_reducible]
def DeflLayerBothChainIdentityNegOne
    (S T : ShortComplex (Rep ℤ G)) (C : Rep ℤ G) (W : OpenNormalSubgroup G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C) (φ_left : S.X₃ ⊗ T.X₁ ⟶ C) (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (D : groupCohomology.DiagonalApprox ℤ (G ⧸ (W : Subgroup G)))
    (a : Rep.quotientToInvariants T.X₃ (W : Subgroup G))
    (m : ℤ)
    (a_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X m
        ⟶ Rep.quotientToInvariants S.X₂ (W : Subgroup G))
    (a_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (m + 1)
        ⟶ Rep.quotientToInvariants S.X₁ (W : Subgroup G))
    (a'' : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X m
        ⟶ Rep.quotientToInvariants S.X₃ (W : Subgroup G)) : Prop :=
  ∃ (b_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (Int.negSucc 0)
        ⟶ Rep.quotientToInvariants T.X₂ (W : Subgroup G))
    (b_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (Int.negSucc 0 + 1)
        ⟶ Rep.quotientToInvariants T.X₁ (W : Subgroup G)),
    b_lift ≫ fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G)
        = nkNegOneCochain (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a ∧
    b_conn ≫ fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d
            (Int.negSucc 0 + 1) (Int.negSucc 0) ≫ b_lift ∧
    (eqToHom (by rw [show (m + Int.negSucc 0 + 1 : ℤ) = (m + 1) + Int.negSucc 0 by ring]) ≫
        groupCohomology.cochainCup D
          (fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G))
          (m + 1) (Int.negSucc 0) a_conn
          (nkNegOneCochain (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a))
      + (Int.negOnePow m : ℤ) •
        (eqToHom (by rw [show (m + Int.negSucc 0 + 1 : ℤ) = m + (Int.negSucc 0 + 1) by ring]) ≫
          groupCohomology.cochainCup D
            (fixedTensorPairing S.X₃ T.X₁ C φ_left (W : Subgroup G))
            m (Int.negSucc 0 + 1) a'' b_conn)
      = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d
            (m + Int.negSucc 0 + 1) (m + Int.negSucc 0) ≫
          groupCohomology.cochainCup D
            (fixedTensorPairing S.X₂ T.X₂ C φ (W : Subgroup G))
            m (Int.negSucc 0) a_lift b_lift

open scoped Classical in
/-- **Stage-1 output package at a fixed open normal `W`, degree `-1` (`N = 0`).**
The degree-`-1` / norm-kernel analog of `Stage1Output`
(`CompatDeltaBothPosDiscStage1.lean`).  Bundles the diagonal approximation, the
positive continuous cocycle `z''` (with the class identification of `ahat`), the
level-`W` connecting datum `(a_lift, a_conn, a'', hga, hfa)`, the negative
**norm-kernel** representative `(a, ha)` (with the class identity through
`groupCohomology.tateNegOneClass`), and the level-`W` two-term `= coboundary` cochain
identity `DeflLayerBothChainIdentityNegOne`.

`W` is an explicit parameter to keep the deflLayer identity out from under an
existential during statement elaboration.

`@[implicit_reducible]`: a transparent wrapper — a named `Prop` (an `∃ … ∧ …` with no data of
its own), so the producer's anonymous-constructor proof and the consumers' `obtain` see through
it without a transparency seam. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta (degree -1)
@[implicit_reducible]
def Stage1OutputNegOne
    (S T : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C) (φ_left : S.X₃ ⊗ T.X₁ ⟶ C) (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (hd₃ : ContinuousCohomology.IsDiscrete S.X₃)
    (m : ℤ) (hm : 1 ≤ m) (hmn : m.toNat + 1 = (m + 1).toNat)
    (hi : (-1 : ℤ) ≤ 0)
    (ahat : (forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (tateProfinite S.X₃ m))
    (α : tateProfinite T.X₃ (-1))
    (W : OpenNormalSubgroup G) : Prop :=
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
    (_hfa : a_conn ≫ fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d (m + 1) m ≫ a_lift)
    -- Negative representative in the **norm-kernel** model (in place of `(y, hy)`).
    (a : Rep.quotientToInvariants T.X₃ (W : Subgroup G))
    (ha : (TateCohomology.normCoinvariantsToInvariants
            (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).hom
            (((Rep.coinvariantsMk ℤ (G ⧸ (W : Subgroup G))).app
                (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).hom a) = 0)
    -- the positive **continuous** datum carried by the B-repr bundle, exposed
    -- so stage 2b can rewrite `a_conn` to the descend of the continuous cochain `x`.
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
        ((contCochainComplex S.X₁).d (m + 1).toNat ((m + 1).toNat + 1)) x = 0),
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
    DeflLayerBothChainIdentityNegOne S T C W φ φ_left φ_right D a m a_lift a_conn a''

open scoped Classical in
/-- **Route-(1) final assembly, stage 1 — degree `-1` (`N = 0`) twin.**  For the
concrete data of `profiniteCup_delta_both_posDisc_neg` in the `m = 2` branch —
the negative factor at Tate degree `q - 1 = -1 = Int.negSucc 0` — there exists an
open normal `W ≤ UT` for which the `Stage1OutputNegOne` package holds: the bridged
level-`W` connecting datum, the class identifications of `ahat` and `α` (the latter
in the norm-kernel model `groupCohomology.tateNegOneClass`), and the level-`W` signed
two-term `= coboundary` cochain identity of
`deflLayer_chainLeibniz_both_profinite_negOne`.

The final deflLayer-identity step consumes
`deflLayer_chainLeibniz_both_profinite_negOne` (open task
`dual-5-2-2-4-3-compat-lc-3-3-1-4-3-2-1-1-1-1`); everything else — the norm-kernel
common layer, the diagonal approximation, and the positive bridge datum — is wired
here. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) proof body (continuous-cochain route, L6380–L6500)
-- blueprint.tex profinite-cup:cts-delta / cup:delta-both-tate (b), degree -1
theorem profiniteCup_delta_both_posDisc_neg_stage1_negOne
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
      Stage1OutputNegOne S T C φ φ_left φ_right hd₃ m hm hmn hi ahat α W := by
  -- Producer 1: the degree-`-1` norm-kernel common-layer bundle (positive continuous
  -- cochains + negative norm-kernel datum) at a single open normal `W ≤ UT`.
  obtain ⟨W, hWU, z'', hz'', z, hlift, x, hx, hxv, hahat, hcz, hcdz, hcx, a, ha, hyclass⟩ :=
    exists_Brepr_commonLayer_negOne S hS hd₁ hd₂ hd₃ m hm hmn ahat T hi UT α
  -- Level-`W` short-exactness for the trivializing `T`.
  have hTW := layerShortExact T hT UT hT₁ hT₂ hT₃ W hWU
  -- Producer 2: a diagonal approximation on `completeStandardComplex ℤ (G ⧸ W)`.
  obtain ⟨D⟩ := groupCohomology.exists_diagonalApprox (k := ℤ) (H := G ⧸ (W : Subgroup G))
  -- Producer 3: the positive layer datum bridge (descend-explicit form).  The
  -- positive factor lives at degree `1 ≤ m`, so this is reused verbatim from stage 1.
  obtain ⟨a_lift, a_conn, a'', hga, hfa, hLid, hCid⟩ :=
    exists_posLayerDatum_bridge_descend S m (le_trans zero_le_one hm) W z x hx hcz hcdz hcx
  -- Producer 4: the level-`W` degree-`-1` signed two-term `= coboundary` chain
  -- identity `deflLayer_chainLeibniz_both_profinite_negOne` (landed, task `…-1-1-1-1`).
  -- Its conclusion is defeq `DeflLayerBothChainIdentityNegOne`.
  have hE : DeflLayerBothChainIdentityNegOne S T C W φ φ_left φ_right D a m a_lift a_conn a'' :=
    deflLayer_chainLeibniz_both_profinite_negOne S T C W hTW φ φ_left φ_right
      hleft hright D a ha m a_lift a_conn a'' hga hfa
  exact ⟨W, hWU, D, z'', hz'', a_lift, a_conn, a'', hga, hfa, a, ha,
    z, x, hcz, hcx, hlift, hx, hxv, hahat, hyclass, hLid, hCid, hE⟩

end ContinuousCohomology
