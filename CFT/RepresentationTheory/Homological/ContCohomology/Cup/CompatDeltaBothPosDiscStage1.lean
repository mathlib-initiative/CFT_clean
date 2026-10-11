/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeflLayerBothProfinite

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatPosLayerDatumBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatCommonLayer

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerShortExact

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalChain


/-!
# Route-(1) final assembly — stage 1: datum bridge → level-`W` cochain identity

blueprint.tex `prop:profinite-cup-compat` (v'-β) proof body (continuous-cochain
route, L6380–L6500) / `profinite-cup:cts-delta`.

This module is **stage 1** of the route-(1) final assembly for
`profiniteCup_delta_both_posDisc_neg` (`CompatDeltaBothPosDisc.lean`); it feeds the
descent node `dual-5-2-2-4-3-compat-lc-3-3-1-4` via the stage-2 task
`dual-5-2-2-4-3-compat-lc-3-3-1-4-2`.

Given the concrete data of `profiniteCup_delta_both_posDisc_neg` (with the negative
degree written as `Int.negSucc N`, i.e. the `m ≥ 3` sub-case `q - 1 ≤ -1`), it
produces a single open normal `W ≤ UT` together with:

* a diagonal approximation `D : DiagonalApprox ℤ (G ⧸ W)`;
* the positive continuous cocycle `z''` representing `ahat` (via the bundle
  identification `ahat = tateProfiniteContCohomologyIso.inv (contClass z'')`);
* the level-`W` connecting datum `(a_lift, a_conn, a'', hga, hfa)` obtained by
  bridging the `W`-continuous continuous-cochain data `(z, x)` into
  `completeStandardComplex`/`Rep.quotientToInvariants` form (producer
  `exists_posLayerDatum_bridge`);
* the deflation-thread negative representative `(y, hy)` with the class identity
  `tateProfiniteπ T.X₃ (Int.negSucc N) hi W α = tateNegClass … y hy`;
* the resulting **level-`W` signed two-term `= coboundary`** cochain identity, the
  output of `deflLayer_chainLeibniz_both_profinite`, packaged as
  `DeflLayerBothChainIdentity`.

## Producers wired here (all complete)

* `exists_Brepr_commonLayer` (`CompatCommonLayer.lean`) — the B-repr common-layer
  bundle: `z''`, the `W`-continuous positive cochains `z, ∂z, x`, and the negative
  deflation datum `(N, y, hy)` at a single open normal `W ≤ UT`.
* `layerShortExact` (`LayerShortExact.lean`) — level-`W` short exactness of the
  trivializing `T`.
* `exists_diagonalApprox` (`DiagonalChain.lean`) — a diagonal approximation on
  `completeStandardComplex ℤ (G ⧸ W)`.
* `exists_posLayerDatum_bridge` (`CompatPosLayerDatumBridge.lean`) — the positive
  layer datum bridge into `completeStandardComplex`/`Rep.quotientToInvariants`.
* `deflLayer_chainLeibniz_both_profinite` (`CompatDeflLayerBothProfinite.lean`) —
  the level-`W` signed two-term `= coboundary` chain identity.

## Elaboration note

The raw level-`W` deflLayer identity under an existentially-bound `W`
`whnf`-times-out during *statement* elaboration.  It is therefore wrapped in the
`def`s `DeflLayerBothChainIdentity` / `Stage1Output` with `W` an **explicit**
parameter, and the theorem conclusion is stated as the single application
`∃ W (hWU : W ≤ UT), Stage1Output … W` (the `W ≤ UT` witness is exposed so
that stage-2c's negative-factor identification can use it).  The application boundary of
`deflLayer_chainLeibniz_both_profinite` was made `whnf`-cheap in task
`dual-5-2-2-4-3-compat-lc-3-3-1-4-1-3` (see
`CompatDeflLayerBothProfiniteApply.lean`), so the whole assembly elaborates at the
default heartbeat budget.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace ContinuousCohomology

open TateCohomology ContinuousCohomology groupCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

open scoped Classical in
/-- The level-`W` **signed two-term `= coboundary`** chain identity produced by
`deflLayer_chainLeibniz_both_profinite`, packaged as a `Prop` with `W` an explicit
parameter (so it never appears under an existential during statement elaboration).

This is exactly the conclusion of `deflLayer_chainLeibniz_both_profinite` for the
concrete `S,T,C`, the fixed pairings, the diagonal approximation `D`, the negative
deflation cochain `y`, and the positive connecting datum `(a_lift, a_conn, a'')`.

`@[implicit_reducible]`: a transparent wrapper — a named `Prop` (an `∃ … ∧ …` with no data of
its own), so the producer's anonymous-constructor proof and the consumers' `obtain` see through
it without a transparency seam. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
@[implicit_reducible]
def DeflLayerBothChainIdentity
    (S T : ShortComplex (Rep ℤ G)) (C : Rep ℤ G) (W : OpenNormalSubgroup G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C) (φ_left : S.X₃ ⊗ T.X₁ ⟶ C) (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (D : groupCohomology.DiagonalApprox ℤ (G ⧸ (W : Subgroup G))) (N : ℕ) [NeZero N]
    (y : Rep.EquivariantValueFun (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
        (Fin (N + 1) → G ⧸ (W : Subgroup G)))
    (m : ℤ)
    (a_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X m
        ⟶ Rep.quotientToInvariants S.X₂ (W : Subgroup G))
    (a_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (m + 1)
        ⟶ Rep.quotientToInvariants S.X₁ (W : Subgroup G))
    (a'' : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X m
        ⟶ Rep.quotientToInvariants S.X₃ (W : Subgroup G)) : Prop :=
  ∃ (b_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (Int.negSucc N)
        ⟶ Rep.quotientToInvariants T.X₂ (W : Subgroup G))
    (b_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (Int.negSucc N + 1)
        ⟶ Rep.quotientToInvariants T.X₁ (W : Subgroup G)),
    b_lift ≫ fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G)
        = botRelabelNegCochain (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y ∧
    b_conn ≫ fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d
            (Int.negSucc N + 1) (Int.negSucc N) ≫ b_lift ∧
    (eqToHom (by rw [show (m + Int.negSucc N + 1 : ℤ) = (m + 1) + Int.negSucc N by ring]) ≫
        groupCohomology.cochainCup D
          (fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G))
          (m + 1) (Int.negSucc N) a_conn
          (botRelabelNegCochain (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y))
      + (Int.negOnePow m : ℤ) •
        (eqToHom (by rw [show (m + Int.negSucc N + 1 : ℤ) = m + (Int.negSucc N + 1) by ring]) ≫
          groupCohomology.cochainCup D
            (fixedTensorPairing S.X₃ T.X₁ C φ_left (W : Subgroup G))
            m (Int.negSucc N + 1) a'' b_conn)
      = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d
            (m + Int.negSucc N + 1) (m + Int.negSucc N) ≫
          groupCohomology.cochainCup D
            (fixedTensorPairing S.X₂ T.X₂ C φ (W : Subgroup G))
            m (Int.negSucc N) a_lift b_lift

open scoped Classical in
/-- **Stage-1 output package** at a fixed open normal `W`.  Bundles the diagonal
approximation, the positive continuous cocycle `z''` (with the class
identification of `ahat`), the level-`W` connecting datum
`(a_lift, a_conn, a'', hga, hfa)`, the negative deflation representative `(y, hy)`
(with its class identity), and the level-`W` two-term `= coboundary` cochain
identity `DeflLayerBothChainIdentity`.  Stage 2
(`dual-5-2-2-4-3-compat-lc-3-3-1-4-2`) passes these to cohomology classes.

`W` is an explicit parameter to keep the deflLayer identity out from under an
existential during statement elaboration; the conclusion of the stage-1 theorem is
`∃ W (hWU : W ≤ UT), Stage1Output … W`.

`@[implicit_reducible]`: a transparent wrapper — a named `Prop` (an `∃ … ∧ …` with no data of
its own), so the producer's anonymous-constructor proof and the consumers' `obtain` see through
it without a transparency seam. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
@[implicit_reducible]
def Stage1Output
    (S T : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C) (φ_left : S.X₃ ⊗ T.X₁ ⟶ C) (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (hd₃ : ContinuousCohomology.IsDiscrete S.X₃)
    (m : ℤ) (hm : 1 ≤ m) (hmn : m.toNat + 1 = (m + 1).toNat)
    (N : ℕ) [NeZero N] (hi : (Int.negSucc N : ℤ) ≤ 0)
    (ahat : (forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (tateProfinite S.X₃ m))
    (α : tateProfinite T.X₃ (Int.negSucc N))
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
    (y : Rep.EquivariantValueFun (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
        (Fin (N + 1) → G ⧸ (W : Subgroup G)))
    (hy : TateCohomology.IsCompleteResolutionCocycle
        (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y)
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
    (tateProfiniteπ T.X₃ (Int.negSucc N) hi W).hom α
        = groupCohomology.tateNegClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y hy ∧
    a_lift = eqToHom (congrArg (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X
          (Int.toNat_of_nonneg (le_trans zero_le_one hm)).symm)
        ≫ descendContCochainMorphism S.X₂ W m.toNat z hcz.1 hcz.2 ∧
    a_conn = eqToHom (congrArg (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X
          (Int.toNat_of_nonneg (by linarith : (0 : ℤ) ≤ m + 1)).symm)
        ≫ descendContCochainMorphism S.X₁ W (m + 1).toNat x hcx.1 hcx.2 ∧
    DeflLayerBothChainIdentity S T C W φ φ_left φ_right D N y m a_lift a_conn a''

open scoped Classical in
/-- **Route-(1) final assembly, stage 1.**  For the concrete data of
`profiniteCup_delta_both_posDisc_neg` — with the negative degree written as
`Int.negSucc N` (the `m ≥ 3` sub-case `q - 1 ≤ -1`) — there exists an open normal
`W ≤ UT` for which the `Stage1Output` package holds: the bridged level-`W`
connecting datum, the class identifications of `ahat` and `α`, and the level-`W`
signed two-term `= coboundary` cochain identity of
`deflLayer_chainLeibniz_both_profinite`.

Stage 2 (`dual-5-2-2-4-3-compat-lc-3-3-1-4-2`) consumes this to pass to cohomology
classes and identify the two connecting factors. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) proof body (continuous-cochain route, L6380–L6500)
-- blueprint.tex profinite-cup:cts-delta / cup:delta-both-tate (b)
theorem profiniteCup_delta_both_posDisc_neg_stage1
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
    (N : ℕ) [NeZero N] (hi : (Int.negSucc N : ℤ) ≤ 0)
    (ahat : (forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (tateProfinite S.X₃ m))
    (α : tateProfinite T.X₃ (Int.negSucc N)) :
    ∃ (W : OpenNormalSubgroup G) (_hWU : (W : Subgroup G) ≤ (UT : Subgroup G)),
      Stage1Output S T C φ φ_left φ_right hd₃ m hm hmn N hi ahat α W := by
  -- Producer 1: the B-repr common-layer bundle (continuous cochains + negative datum).
  obtain ⟨W, hWU, z'', hz'', z, hlift, x, hx, hxv, hahat, hcz, hcdz, hcx, y, hy, hyclass⟩ :=
    exists_Brepr_commonLayer S hS hd₁ hd₂ hd₃ m hm hmn ahat T N hi UT α
  -- Level-`W` short-exactness for the trivializing `T`.
  have hTW := layerShortExact T hT UT hT₁ hT₂ hT₃ W hWU
  -- Producer 2: a diagonal approximation on `completeStandardComplex ℤ (G ⧸ W)`.
  obtain ⟨D⟩ := groupCohomology.exists_diagonalApprox (k := ℤ) (H := G ⧸ (W : Subgroup G))
  -- Producer 3: the positive layer datum bridge into
  -- `completeStandardComplex`/`Rep.quotientToInvariants`,
  -- descend-explicit form exposing the two descend identities.
  obtain ⟨a_lift, a_conn, a'', hga, hfa, hLid, hCid⟩ :=
    exists_posLayerDatum_bridge_descend S m (le_trans zero_le_one hm) W z x hx hcz hcdz hcx
  -- The level-`W` signed two-term `= coboundary` cochain identity (whnf-cheap boundary).
  have hE := deflLayer_chainLeibniz_both_profinite S T C W hTW φ φ_left φ_right
    hleft hright D N y hy m a_lift a_conn a'' hga hfa
  exact ⟨W, hWU, D, z'', hz'', a_lift, a_conn, a'', hga, hfa, y, hy,
    z, x, hcz, hcx, hlift, hx, hxv, hahat, hyclass, hLid, hCid, hE⟩

end ContinuousCohomology
