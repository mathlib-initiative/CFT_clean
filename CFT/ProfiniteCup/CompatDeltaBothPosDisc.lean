/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCup.Compat
import CFT.ProfiniteCup.CompatDeltaBothPosDiscStage2
import CFT.ProfiniteCup.CompatDeltaBothPosDiscStage2NegOne
import CFT.ProfiniteCup.CompatDeltaBothPosDiscSeamStage2aPass
import CFT.ProfiniteCohomology.TatePositiveExact

/-!
# Route-(1) whole-module two-sided δ-Leibniz identity, `δ_S` UD-free discrete
positive / `δ_T` integral (blueprint `prop:profinite-cup-compat` (v'-β)).

This is the **UD-free** analog of
`CFT.ProfiniteCup.profiniteCup_delta_both_pos_neg` (`Compat.lean`): the
first-factor connecting map is the *discreteness-only* positive-degree Tate
connecting map `CFT.ProfiniteCohomology.tateProfiniteδPosDisc S hS hd₁ hd₂ hd₃ m`
(no trivializing subgroup `US`, only `IsDiscrete` of the three objects of `S`),
computed on **continuous cochains** via `CFT.ProfiniteCup.cts_delta`, while the
second factor is the ordinary integral profinite Tate connecting map
`tateProfiniteδ T` (degree `q - 1 ≤ 0`).

## Why this is a *new* theorem (not a specialization of the layer template)

`profiniteCup_delta_both_pos_neg` peels its first-factor `tateProfiniteδPos` via
the finite-layer invariants SES (`tateProfiniteι_comp_δPos`), which needs a
trivializing subgroup `US` with all three objects of `S` fixed by it.  The
motivating instance `S := Cup.dualSC SA C` (with `A'' = SA.X₃` torsion) has **no**
such `US` — forcing `ρ_C(u)` to fix all of `C` — and its dual invariants layer
SES is non-exact at every finite layer (`epi_g` fails).  Both refutations were
verified over two prior sessions of `dual-5-2-2-4-3-compat-lc-3-3-1`.  Hence the
positive-degree dual side must be handled by the **continuous-cochain route (1)**
of the blueprint proof body (blueprint.tex L6380–L6500), which uses no `U`-invariant
SES:

1. `α` is a deflation-thread class at degree `q - 1 ≤ 0`; fix an open normal `U₀`
   through which its cocycle representative factors.
2. `cts_delta` (a): lift the continuous cocycle `z''` representing `ahat` (degree
   `m ≥ 1`, colimit-represented) to a continuous cochain `z` of `S.X₂` along
   `S.g`; choose an open normal `W ⊆ U₀` fixing the finitely many values of `z`
   and `∂z`, so `z` is `W`-valued and `∂z` is `S.X₁`-valued — with **no**
   `W`-invariant SES being exact.
3. `cts_delta` (b): `tateProfiniteδPosDisc S … ahat` is represented by the
   continuous cocycle `i⁻¹ ∂z` valued in `(S.X₁)^W`.
4. Chain-level Leibniz at level `W` via
   `CFT.Cup.cochainCup_delta_both_heart`; the evaluation pairing annihilates the
   middle term (`hann` + `S.zero`), giving the two-term `= 0` identity on
   continuous cochains.
5. Descend to classes / colimit to obtain the whole-module identity.

The abstract evaluation cups are supplied as `IsProfiniteEvalCupPairing` data,
exactly as in `profiniteCup_delta_both_pos_neg`, so the descent node
`dual-5-2-2-4-3-compat-lc-3-3-2` can instantiate this against the concrete lc-3
cups (`cupHat`/`cupAlpha`) verbatim.

## Status

The **statement** below is committed and elaborates; the proof is deferred to the
route-(1) discharge of `dual-5-2-2-4-3-compat-lc-3-3-1` (see its `notes:` for the
step-by-step route and the building-block lemma names).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CFT.Foundations CFT.Cup CFT.ProfiniteCohomology

namespace CFT.ProfiniteCup

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **`profiniteLayerCup` → `tateCupOfDiagonal` bridge** (shared building block
(B) of the abstract-cup connection lemmas `hE1`/`hE2`; children
`dual-5-2-2-4-3-compat-lc-3-3-1-4-3-3-1` and `…-4-3-3-2`).

At a level `W`, the finite-layer cup `profiniteLayerCup A B C φ i m` is the
descended concrete Tate cup `tateCupOfDiagonal D` on the fixed layers for the
level-`W` restriction `fixedTensorPairing A B C φ W` of the pairing, read on the
two positive/target slots through the comparison isomorphism `Ĥ = H` in degrees
`≥ 1` (`tateCohomologyIsoGroupCohomology`). Holds for **any** diagonal
approximation `D` on `G ⧸ W` because `tateCup = tateCupOfDiagonal D` for every `D`
(`CFT.Cup.tateCup_eq_tateCupOfDiagonal`). Reusable verbatim (both sides) by the
cup-connection children of `prop:profinite-cup-compat` (v'-β): they consume this
to rewrite the `IsProfiniteEvalCupPairing`/`profiniteCupSwapped` layer peel
(building block (A)) into the stage-2 `Stage2Output` `tateCupOfDiagonal D` terms
(same `D`). -/
-- blueprint.tex profinite-cup:deflation-cup (finite-layer cup `x_U ∪ y_U`,
-- cor:profinite-cup-pairing)
-- blueprint.tex cup:tate (Prop. 2.13): uniqueness `tateCup = tateCupOfDiagonal D`
theorem profiniteLayerCup_eq_tateCupOfDiagonal
    (A B C : Rep ℤ G) (φ : A ⊗ B ⟶ C) (i m : ℤ) (hm : 1 ≤ m) (hq : 1 ≤ i + m)
    (W : OpenNormalSubgroup G)
    (D : CFT.Cup.DiagonalApprox ℤ (G ⧸ (W : Subgroup G)))
    [NeZero m.toNat] [NeZero (i + m).toNat] :
    profiniteLayerCup A B C φ i m hm hq W =
      MonoidalCategory.tensorHom
          (𝟙 (tateCohomology (Rep.quotientToInvariants A (W : Subgroup G)) i))
          ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants B (W : Subgroup G))
              m.toNat).inv ≫
            eqToHom (show tateCohomology (Rep.quotientToInvariants B (W : Subgroup G))
                  ((m.toNat : ℤ)) = tateCohomology (Rep.quotientToInvariants B (W : Subgroup G)) m
                from by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m)])) ≫
        CFT.Cup.tateCupOfDiagonal D (Rep.quotientToInvariants A (W : Subgroup G))
            (Rep.quotientToInvariants B (W : Subgroup G))
            (Rep.quotientToInvariants C (W : Subgroup G))
                (fixedTensorPairing A B C φ (W : Subgroup G)) i m ≫
          eqToHom (show tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (i + m)
                = tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (((i + m).toNat : ℤ))
              from by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i + m)]) ≫
            (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                (i + m).toNat).hom := by
  have : NeZero m.toNat := ⟨by omega⟩
  have : NeZero (i + m).toNat := ⟨by omega⟩
  have : (W : Subgroup G).Normal := W.isNormal'
  rw [profiniteLayerCup, CFT.Cup.tateCup_eq_tateCupOfDiagonal D]
  rfl

/-- **`m = 2` (`q - 1 = -1`) branch of `profiniteCup_delta_both_posDisc_neg`.**

Degree-(-1) twin of the `m ≥ 3` assembly, extracted to its own declaration for the
elaboration budget.  Consumes the degree-(-1) route-(1) stage-2 producer
`profiniteCup_delta_both_posDisc_neg_stage2_negOne` (norm-kernel model at Tate
degree `q - 1 = -1 = Int.negSucc 0`, no `[NeZero N]`); the connection +
colimit-descent glue mirrors the `m ≥ 3` sibling verbatim, only the negative
factor switches to the degree-(-1) model. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) proof body (continuous-cochain route, L6380–L6500)
-- Length (~330 lines; > 200, parked for review): stage-2 package + level-`W` lift `Ψ` + the two
-- abstract-cup connections `hE1` (~120 lines) and `hE2` (~170 lines). Necessary content, but
-- `hE1`/`hE2` are the same connection argument as the `m = 1` and `m ≥ 3` branches of
-- `profiniteCup_delta_both_posDisc_neg` up to the degree model of the negative factor: the
-- general lemma to extract is that connection, stated over the stage-2 package data
-- (follow-up filed in the task notes). Strategy not circular (stage-2 producers only).
theorem profiniteCup_delta_both_posDisc_neg_m2
    (S T : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (hT : T.ShortExact) (C : Rep ℤ G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C) (φ_left : S.X₃ ⊗ T.X₁ ⟶ C) (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (hleft : MonoidalCategory.tensorHom (𝟙 S.X₂) T.f ≫ φ =
      MonoidalCategory.tensorHom S.g (𝟙 T.X₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom S.f (𝟙 T.X₂) ≫ φ =
      MonoidalCategory.tensorHom (𝟙 S.X₁) T.g ≫ φ_right)
    (hd₁ : ProfiniteCohomology.IsDiscrete S.X₁) (hd₂ : ProfiniteCohomology.IsDiscrete S.X₂)
    (hd₃ : ProfiniteCohomology.IsDiscrete S.X₃)
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (cupRight : tateProfinite S.X₁ (2 + 1) ⊗ tateProfinite T.X₃ ((2 - 2) - 1) ⟶
        tateProfinite C ((2 + 1) + ((2 - 2) - 1)))
    (cupLeft : tateProfinite S.X₃ 2 ⊗ tateProfinite T.X₁ (2 - 2) ⟶ tateProfinite C (2 + (2 - 2)))
    (hcupRight : IsProfiniteEvalCupPairing S.X₁ T.X₃ C φ_right (2 + 1) ((2 - 2) - 1) cupRight)
    (hcupLeft : IsProfiniteEvalCupPairing S.X₃ T.X₁ C φ_left 2 (2 - 2) cupLeft)
    (ahat : tateProfinite S.X₃ 2)
    (α : tateProfinite T.X₃ ((2 - 2) - 1)) (hm : (1 : ℤ) ≤ 2) :
    (eqToHom (congrArg (tateProfinite C)
          (show (2 + 1) + ((2 - 2) - 1) = 2 + (2 - 2) from by ring))).hom
        (cupRight.hom
          (((tateProfiniteδPosDisc S hS hd₁ hd₂ hd₃ 2 hm).hom ahat) ⊗ₜ[ℤ] α))
      + ((-1 : ℤ) ^ (2 : ℤ).natAbs) •
          cupLeft.hom
            (ahat ⊗ₜ[ℤ]
              (eqToHom (congrArg (tateProfinite T.X₁)
                    (show ((2 - 2) - 1) + 1 = 2 - 2 from by ring))).hom
                ((tateProfiniteδ T hT UT hT₁ hT₂ hT₃ ((2 - 2) - 1)).hom α)) = 0 := by
  classical
  have hmn : (2 : ℤ).toNat + 1 = ((2 : ℤ) + 1).toNat := by decide
  have : NeZero (2 : ℤ).toNat := ⟨by decide⟩
  have : NeZero ((2 : ℤ) + 1).toNat := ⟨by decide⟩
  have hi : (-1 : ℤ) ≤ 0 := by norm_num
  have hi' : (-1 + 1 : ℤ) ≤ 0 := by norm_num
  have hpos : ¬ ((2 : ℤ) + (2 - 2)) ≤ 0 := by norm_num
  have : NeZero ((2 : ℤ) + (2 - 2)).toNat := ⟨by decide⟩
  have hα1 : (2 - 2) - 1 = (-1 : ℤ) := by norm_num
  -- cast `α` to the degree `-1` used by the degree-(-1) stage-2 package.
  set α' : tateProfinite T.X₃ (-1) :=
    (eqToHom (congrArg (tateProfinite T.X₃) hα1)).hom α with hα'def
  -- **Obtain the degree-(-1) stage-2 package** at the existential level `W`.
  obtain ⟨W, hstage⟩ := profiniteCup_delta_both_posDisc_neg_stage2_negOne S T hS hT C φ
    φ_left φ_right hleft hright hd₁ hd₂ hd₃ UT hT₁ hT₂ hT₃ 2 hm hmn hi hi' ahat α'
  obtain ⟨D, z'', hz'', a_lift, a_conn, a'', hga, hfa, a, ha, z, x, hcz, hcx, hlift, hx, hxv,
    b_lift, b_conn, hbg, hbf, hca, haa, hcb, hWU, hzero, hPOS, hAHAT⟩ := hstage
  -- **Combined layer → whole lift** `Ψ` at level `W` and degree `m + q = 2`.
  have hcast : ((2 : ℤ) + Int.negSucc 0 + 1) = (((2 : ℤ) + (2 - 2)).toNat : ℤ) := by decide
  set Ψ :
      tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (2 + Int.negSucc 0 + 1)
        ⟶ tateProfinite C (2 + (2 - 2)) :=
    eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G))) hcast)
      ≫ (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (W : Subgroup G))
            ((2 : ℤ) + (2 - 2)).toNat).hom
      ≫ tateProfiniteι C (2 + (2 - 2)) hpos W with hΨ
  -- **(E1) cupRight connection** — abstract `cupRight.hom (δ⁺ᴰ_S ahat ⊗ α)` is the `ι_C`
  -- image of the degree-(-1) stage-2 RIGHT `tateCupOfDiagonal` term (child `…-4-3-2-2`).
  have hE1 :
      (eqToHom (congrArg (tateProfinite C)
            (show (2 + 1) + ((2 - 2) - 1) = 2 + (2 - 2) from by ring))).hom
          (cupRight.hom
            (((tateProfiniteδPosDisc S hS hd₁ hd₂ hd₃ 2 hm).hom ahat) ⊗ₜ[ℤ] α))
        = Ψ.hom
            ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
                  (show ((2 + 1) + Int.negSucc 0 : ℤ) = 2 + Int.negSucc 0 + 1 by ring))).hom
              ((CFT.Cup.tateCupOfDiagonal D (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
                  (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
                      (Rep.quotientToInvariants C (W : Subgroup G))
                  (fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G)) (2 + 1)
                  (Int.negSucc 0)).hom
                (deflLayerClass (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (2 + 1) a_conn hca
                    ⊗ₜ[ℤ]
                  (tateProfiniteπ T.X₃ (-1) hi W).hom α'))) := by
    -- Degree-(-1) twin of the m ≥ 3 sibling `hE1`.  The negative Tate factor at
    -- `q - 1 = (2 - 2) - 1` is written three ways that must be reconciled:
    --   `(2 - 2) - 1` (profinite/goal side), `-1` (π/α' cast, via `hα1`),
    --   and `Int.negSucc 0` (the `tateCupOfDiagonal` sign, via `hqN0`);
    -- `(-1 : ℤ) = Int.negSucc 0` holds by `rfl`.
    have hqN0 : (2 - 2) - 1 = Int.negSucc 0 := by decide
    obtain ⟨bswR, hbswR⟩ := exists_profiniteCupPairing T.X₃ S.X₁ C
      ((β_ T.X₃ S.X₁).hom ≫ φ_right) ((2 - 2) - 1) (2 + 1)
      (by omega) (by omega) (by omega)
    rw [hcupRight.2.1 (by omega) (by omega) (by omega)]
    rw [profiniteCupSwapped_graded_comm S.X₁ T.X₃ C φ_right (2 + 1) ((2 - 2) - 1)
      (by omega) (by omega) (by omega) bswR hbswR]
    -- STEP 3: braiding swap + `hbswR` finite-layer peel at `W`, positive slot via `hPOS`.
    have key : ∀ p, (ModuleCat.Hom.hom bswR)
          (α ⊗ₜ[ℤ] (ModuleCat.Hom.hom (tateProfiniteι S.X₁ (2 + 1) (by omega) W)) p)
        = (ModuleCat.Hom.hom (tateProfiniteι C (((2 - 2) - 1) + (2 + 1)) (by omega) W))
            ((ModuleCat.Hom.hom (profiniteLayerCup T.X₃ S.X₁ C
                  ((β_ T.X₃ S.X₁).hom ≫ φ_right) ((2 - 2) - 1) (2 + 1)
                  (by omega) (by omega) W))
              ((ModuleCat.Hom.hom (tateProfiniteπ T.X₃ ((2 - 2) - 1) (by omega) W)) α ⊗ₜ[ℤ]
                p)) := by
      intro p
      have h := congrArg (fun f => ModuleCat.Hom.hom f (α ⊗ₜ[ℤ] p)) (hbswR W)
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply] using h
    rw [← hPOS]
    simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_comp,
      LinearMap.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply]
    rw [key]
    -- STEP 4-6 (residual, finite-layer): `profiniteLayerCup → tateCupOfDiagonal`
    -- graded-comm bridge into `Ψ`.
    have hpair :
        (β_ (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
            (Rep.quotientToInvariants S.X₁ (W : Subgroup G))).hom ≫
            fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G)
          = fixedTensorPairing T.X₃ S.X₁ C ((β_ T.X₃ S.X₁).hom ≫ φ_right)
              (W : Subgroup G) := by
      rw [fixedTensorPairing, fixedTensorPairing]
      exact tensorCoeff_braiding_fixedRepMap S.X₁ T.X₃ C φ_right (W : Subgroup G)
    rw [profiniteLayerCup, hΨ, ← CFT.Cup.tateCup_eq_tateCupOfDiagonal D,
      CFT.Cup.tateCup_graded_comm (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
        (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
            (Rep.quotientToInvariants C (W : Subgroup G))
        (fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G)) (2 + 1) (Int.negSucc 0),
      hpair]
    have hee : ∀ {X Y Z : ModuleCat.{0} ℤ} (h1 : X = Y) (h2 : Y = Z) (x : X),
        (ModuleCat.Hom.hom (eqToHom h2)) ((ModuleCat.Hom.hom (eqToHom h1)) x)
          = (ModuleCat.Hom.hom (eqToHom (h1.trans h2))) x := by
      intro X Y Z h1 h2 x; subst h1; subst h2; simp
    have hπnat : ∀ {a b : ℤ} (h : a = b) (ha : a ≤ 0) (hb : b ≤ 0)
        (w : tateProfinite T.X₃ a),
        (ModuleCat.Hom.hom (tateProfiniteπ T.X₃ b hb W))
            ((ModuleCat.Hom.hom (eqToHom (congrArg (tateProfinite T.X₃) h))) w)
          = (ModuleCat.Hom.hom (eqToHom (congrArg
              (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G))) h)))
              ((ModuleCat.Hom.hom (tateProfiniteπ T.X₃ a ha W)) w) := by
      intro a b h ha hb w; subst h; simp
    -- Degree-transport bridge: the negative degree is written two ways — `Int.negSucc 0`
    -- (the `tateCup` index, from graded-comm) and `-1` (the π/α' eqToHom target).  Both
    -- equal `(2 - 2) - 1` and are defeq, so the whole identity holds by `rfl`.
    have htcast :
        (ModuleCat.Hom.hom (CFT.Cup.tateCup (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
            (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
                (Rep.quotientToInvariants C (W : Subgroup G))
            (tensorCoeff T.X₃ S.X₁ (W : Subgroup G) ≫
              fixedRepMap (T.X₃ ⊗ S.X₁) C ((β_ T.X₃ S.X₁).hom ≫ φ_right) (W : Subgroup G))
            (Int.negSucc 0) (2 + 1)))
            ((ModuleCat.Hom.hom (eqToHom (congrArg
                (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G))) hα1)))
                ((ModuleCat.Hom.hom (tateProfiniteπ T.X₃ (2 - 2 - 1) (by omega) W)) α) ⊗ₜ[ℤ]
              deflLayerClass (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (2 + 1) a_conn hca)
          = (ModuleCat.Hom.hom (eqToHom (congrArg
              (fun d : ℤ => tateCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                  (d + (2 + 1))) hqN0)))
              ((ModuleCat.Hom.hom (CFT.Cup.tateCup (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
                  (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
                      (Rep.quotientToInvariants C (W : Subgroup G))
                  (tensorCoeff T.X₃ S.X₁ (W : Subgroup G) ≫
                    fixedRepMap (T.X₃ ⊗ S.X₁) C ((β_ T.X₃ S.X₁).hom ≫ φ_right) (W : Subgroup G))
                  (2 - 2 - 1) (2 + 1)))
                ((ModuleCat.Hom.hom (tateProfiniteπ T.X₃ (2 - 2 - 1) (by omega) W)) α ⊗ₜ[ℤ]
                  deflLayerClass (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (2 + 1) a_conn
                      hca)) := by
      rfl
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul,
      LinearMap.smul_apply, ModuleCat.MonoidalCategory.braiding_hom_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply,
      ModuleCat.inv_hom_apply, eqToHom_refl]
    rw [fixedTensorPairing, hα'def, hπnat hα1 (by omega) hi α, htcast]
    -- Both sides now share the identical finite-layer tateCup value `E`.
    set E := (ModuleCat.Hom.hom (CFT.Cup.tateCup (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
        (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
            (Rep.quotientToInvariants C (W : Subgroup G))
        (tensorCoeff T.X₃ S.X₁ (W : Subgroup G) ≫
          fixedRepMap (T.X₃ ⊗ S.X₁) C ((β_ T.X₃ S.X₁).hom ≫ φ_right) (W : Subgroup G))
        (2 - 2 - 1) (2 + 1)))
        ((ModuleCat.Hom.hom (tateProfiniteπ T.X₃ (2 - 2 - 1) (by omega) W)) α ⊗ₜ[ℤ]
          deflLayerClass (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (2 + 1) a_conn hca) with
              hEdef
    -- Equate the two graded-comm signs `(2+1)(2-2-1) = (2+1)(negSucc 0)`.
    rw [show ((2 + 1 : ℤ) * (2 - 2 - 1)).natAbs = ((2 + 1 : ℤ) * Int.negSucc 0).natAbs from by
        decide]
    simp only [LinearMap.map_smul]
    -- At `m = 2` all residual degree transports (`hcombo` envelope + `hee` fusions)
    -- collapse definitionally, so the sign-matched cup values are closed by `congr 1`.
    congr 1
  -- **(E2) cupLeft connection** — abstract `cupLeft.hom (ahat ⊗ δ_T α)` is the `ι_C`
  -- image of the degree-(-1) stage-2 LEFT `tateCupOfDiagonal` term (child `…-4-3-2-3`).
  have hE2 :
      cupLeft.hom
          (ahat ⊗ₜ[ℤ]
            (eqToHom (congrArg (tateProfinite T.X₁)
                  (show ((2 - 2) - 1) + 1 = 2 - 2 from by ring))).hom
              ((tateProfiniteδ T hT UT hT₁ hT₂ hT₃ ((2 - 2) - 1)).hom α))
        = Ψ.hom
            ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
                  (show (2 + (Int.negSucc 0 + 1) : ℤ) = 2 + Int.negSucc 0 + 1 by ring))).hom
              ((CFT.Cup.tateCupOfDiagonal D (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
                  (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                      (Rep.quotientToInvariants C (W : Subgroup G))
                  (fixedTensorPairing S.X₃ T.X₁ C φ_left (W : Subgroup G)) 2
                  (Int.negSucc 0 + 1)).hom
                (deflLayerClass (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) 2 a'' haa ⊗ₜ[ℤ]
                  (tateProfiniteπ T.X₁ (-1 + 1) hi' W).hom
                    ((tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (-1)).hom α')))) := by
    -- Degree-(-1) twin of the m ≥ 3 inline `hE2`.  Same route: swap the abstract
    -- cup into `T.X₁`-first orientation (`hcupLeft.2.1` + `profiniteCupSwapped_graded_comm`),
    -- peel the finite layer at `W` (`hbswL`/`key`, using `hAHAT` for the positive slot,
    -- NO layer SES for `S`), bridge `profiniteLayerCup → tateCupOfDiagonal` into `Ψ`
    -- (`tateCup_graded_comm`), and reconcile the three spellings of the negative Tate
    -- degree: `(2-2)-1` (goal/π/δ, via `hα1 : (2-2)-1 = -1`), `-1`/`-1+1` (producer
    -- δ/π), and `Int.negSucc 0`/`Int.negSucc 0 + 1` (tateCup); `(-1:ℤ) = Int.negSucc 0`
    -- is `rfl`.
    -- The tateCupOfDiagonal side is spelled `Int.negSucc 0 + 1` while the δ/π slots use
    -- `-1`/`-1 + 1`.  `(-1:ℤ) = Int.negSucc 0` is `rfl`, but `rw` will not bridge the two
    -- spellings on function arguments, so the RHS tateCup transport uses the bespoke
    -- `htcastR` below (tateCup pinned at `Int.negSucc 0 + 1`, cast argument at `-1 + 1`).
    obtain ⟨bswL, hbswL⟩ := exists_profiniteCupPairing T.X₁ S.X₃ C
      ((β_ T.X₁ S.X₃).hom ≫ φ_left) (2 - 2) 2
      (by omega) (by omega) (by omega)
    rw [hcupLeft.2.1 (by omega) (by omega) (by omega)]
    rw [profiniteCupSwapped_graded_comm S.X₃ T.X₁ C φ_left 2 (2 - 2)
      (by omega) (by omega) (by omega) bswL hbswL]
    -- Fold the Tate second slot `δ_T α` (recast to degree `2 - 2`) as `bW`.
    set bW : tateProfinite T.X₁ (2 - 2) :=
      (eqToHom (congrArg (tateProfinite T.X₁)
            (show ((2 - 2) - 1) + 1 = 2 - 2 from by ring))).hom
        ((tateProfiniteδ T hT UT hT₁ hT₂ hT₃ ((2 - 2) - 1)).hom α) with hbW
    -- STEP 3: braiding swap + `hbswL` finite-layer peel at `W`, using `hAHAT` for the
    -- positive slot (NO S layer SES).
    have key : ∀ p, (ModuleCat.Hom.hom bswL)
          (bW ⊗ₜ[ℤ] (ModuleCat.Hom.hom (tateProfiniteι S.X₃ 2 (by omega) W)) p)
        = (ModuleCat.Hom.hom (tateProfiniteι C ((2 - 2) + 2) (by omega) W))
            ((ModuleCat.Hom.hom (profiniteLayerCup T.X₁ S.X₃ C
                  ((β_ T.X₁ S.X₃).hom ≫ φ_left) (2 - 2) 2
                  (by omega) (by omega) W))
              ((ModuleCat.Hom.hom (tateProfiniteπ T.X₁ (2 - 2) (by omega) W)) bW ⊗ₜ[ℤ]
                p)) := by
      intro p
      have h := congrArg (fun f => ModuleCat.Hom.hom f (bW ⊗ₜ[ℤ] p)) (hbswL W)
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply] using h
    rw [← hAHAT]
    simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_comp,
      LinearMap.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply]
    rw [key]
    have : (W : Subgroup G).Normal := W.isNormal'
    have : NeZero (((2 : ℤ) - 2) + 2).toNat := ⟨by omega⟩
    -- STEP 4: swap BOTH cups into the SAME (T.X₁-first) orientation with the IDENTICAL
    -- sign, then cancel by `congr 1` (mirror `hE1`), reconciling the swapped braided
    -- pairing via `hpair`.
    have hpair :
        (β_ (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
            (Rep.quotientToInvariants S.X₃ (W : Subgroup G))).hom ≫
            fixedTensorPairing S.X₃ T.X₁ C φ_left (W : Subgroup G)
          = fixedTensorPairing T.X₁ S.X₃ C ((β_ T.X₁ S.X₃).hom ≫ φ_left)
              (W : Subgroup G) := by
      rw [fixedTensorPairing, fixedTensorPairing]
      exact tensorCoeff_braiding_fixedRepMap S.X₃ T.X₁ C φ_left (W : Subgroup G)
    rw [profiniteLayerCup, hΨ, ← CFT.Cup.tateCup_eq_tateCupOfDiagonal D,
      CFT.Cup.tateCup_graded_comm (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
        (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
            (Rep.quotientToInvariants C (W : Subgroup G))
        (fixedTensorPairing S.X₃ T.X₁ C φ_left (W : Subgroup G)) 2 (Int.negSucc 0 + 1),
      hpair]
    have hee : ∀ {X Y Z : ModuleCat.{0} ℤ} (h1 : X = Y) (h2 : Y = Z) (x : X),
        (ModuleCat.Hom.hom (eqToHom h2)) ((ModuleCat.Hom.hom (eqToHom h1)) x)
          = (ModuleCat.Hom.hom (eqToHom (h1.trans h2))) x := by
      intro X Y Z h1 h2 x; subst h1; subst h2; simp
    have hδcast : ∀ {a b : ℤ} (h : a = b) (w : tateProfinite T.X₃ a),
        (ModuleCat.Hom.hom (tateProfiniteδ T hT UT hT₁ hT₂ hT₃ b))
            ((ModuleCat.Hom.hom (eqToHom (congrArg (tateProfinite T.X₃) h))) w)
          = (ModuleCat.Hom.hom (eqToHom (congrArg (tateProfinite T.X₁)
              (show a + 1 = b + 1 by rw [h]))))
              ((ModuleCat.Hom.hom (tateProfiniteδ T hT UT hT₁ hT₂ hT₃ a)) w) := by
      intro a b h w; subst h; simp
    have hπnat : ∀ {a b : ℤ} (h : a = b) (ha : a ≤ 0) (hb : b ≤ 0)
        (w : tateProfinite T.X₁ a),
        (ModuleCat.Hom.hom (tateProfiniteπ T.X₁ b hb W))
            ((ModuleCat.Hom.hom (eqToHom (congrArg (tateProfinite T.X₁) h))) w)
          = (ModuleCat.Hom.hom (eqToHom (congrArg
              (tateCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G))) h)))
              ((ModuleCat.Hom.hom (tateProfiniteπ T.X₁ a ha W)) w) := by
      intro a b h ha hb w; subst h; simp
    have htcast : ∀ {a b : ℤ} (h : a = b)
        (w : tateCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) a),
        (ModuleCat.Hom.hom (CFT.Cup.tateCup (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
            (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
                (Rep.quotientToInvariants C (W : Subgroup G))
            (tensorCoeff T.X₁ S.X₃ (W : Subgroup G) ≫
              fixedRepMap (T.X₁ ⊗ S.X₃) C ((β_ T.X₁ S.X₃).hom ≫ φ_left) (W : Subgroup G)) b 2))
            ((ModuleCat.Hom.hom (eqToHom (congrArg
                (tateCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G))) h))) w ⊗ₜ[ℤ]
              deflLayerClass (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) 2 a'' haa)
          = (ModuleCat.Hom.hom (eqToHom (congrArg
              (fun d : ℤ => tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (d + 2))
                  h)))
              ((ModuleCat.Hom.hom (CFT.Cup.tateCup (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                  (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
                      (Rep.quotientToInvariants C (W : Subgroup G))
                  (tensorCoeff T.X₁ S.X₃ (W : Subgroup G) ≫
                    fixedRepMap (T.X₁ ⊗ S.X₃) C ((β_ T.X₁ S.X₃).hom ≫ φ_left) (W : Subgroup G))
                  a 2))
                (w ⊗ₜ[ℤ] deflLayerClass (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) 2 a''
                    haa)) := by
      intro a b h w; subst h; simp
    -- Decoupled twin of `htcast` for the RHS: the tateCup degree is pinned to the goal's
    -- `Int.negSucc 0 + 1` spelling, while the cast argument `h` targets the `-1 + 1`
    -- spelling produced by `hπnat`; the two are defeq (`(-1:ℤ) = Int.negSucc 0` is `rfl`),
    -- which `subst h; simp` discharges after reducing the residual `eqToHom`s.
    have htcastR : ∀ {a : ℤ} (h : a = -1 + 1)
        (w : tateCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) a),
        (ModuleCat.Hom.hom (CFT.Cup.tateCup (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
            (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
                (Rep.quotientToInvariants C (W : Subgroup G))
            (tensorCoeff T.X₁ S.X₃ (W : Subgroup G) ≫
              fixedRepMap (T.X₁ ⊗ S.X₃) C ((β_ T.X₁ S.X₃).hom ≫ φ_left) (W : Subgroup G))
            (Int.negSucc 0 + 1) 2))
            ((ModuleCat.Hom.hom (eqToHom (congrArg
                (tateCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G))) h))) w ⊗ₜ[ℤ]
              deflLayerClass (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) 2 a'' haa)
          = (ModuleCat.Hom.hom (eqToHom (congrArg
              (fun d : ℤ => tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (d + 2))
                  h)))
              ((ModuleCat.Hom.hom (CFT.Cup.tateCup (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                  (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
                      (Rep.quotientToInvariants C (W : Subgroup G))
                  (tensorCoeff T.X₁ S.X₃ (W : Subgroup G) ≫
                    fixedRepMap (T.X₁ ⊗ S.X₃) C ((β_ T.X₁ S.X₃).hom ≫ φ_left) (W : Subgroup G))
                  a 2))
                (w ⊗ₜ[ℤ] deflLayerClass (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) 2 a''
                    haa)) := by
      intro a h w; subst h
      simp only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_coe, id_eq]
      rfl
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul,
      LinearMap.smul_apply, ModuleCat.MonoidalCategory.braiding_hom_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply,
      ModuleCat.inv_hom_apply, eqToHom_refl]
    -- Unfold `bW`/`α'`, reconcile the negative slot: both `π bW` (LHS) and
    -- `π (δ_T α')` (RHS) reduce to `π ((2-2-1)+1) (δ_T (2-2-1) α)` up to degree casts;
    -- the tateCup casts land on the `Int.negSucc 0 + 1` (RHS) / `2 - 2` (LHS) spellings.
    rw [fixedTensorPairing, hbW, hα'def, hδcast hα1 α,
      hπnat (show (2 - 2 - 1) + 1 = -1 + 1 by norm_num) (by omega) hi'
        ((ModuleCat.Hom.hom (tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (2 - 2 - 1))) α),
      hπnat (show (2 - 2 - 1) + 1 = 2 - 2 by ring) (by omega) (by omega)
        ((ModuleCat.Hom.hom (tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (2 - 2 - 1))) α),
      htcast (show (2 - 2 - 1) + 1 = 2 - 2 by ring),
      htcastR (show (2 - 2 - 1) + 1 = -1 + 1 by norm_num)
        ((ModuleCat.Hom.hom (tateProfiniteπ T.X₁ (2 - 2 - 1 + 1) (by omega) W))
          ((ModuleCat.Hom.hom (tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (2 - 2 - 1))) α))]
    -- Equate the two graded-comm signs `2·(2-2) = 2·(negSucc 0 + 1)` (both `0`).
    rw [show (2 * (Int.negSucc 0 + 1)).natAbs = ((2 : ℤ) * (2 - 2)).natAbs from by decide]
    -- Pull the shared sign out through the linear layers on each side and cancel it with
    -- `congr 1`.  Unlike the m ≥ 3 sibling, at `m = 2` the target degrees collapse to `0`
    -- (`2 - 2 + 2 = 2 + (2 - 2)`), so the coprojection-envelope transport closes by defeq
    -- and no `hcombo` degree-transport step is needed.
    have : NeZero ((2 - 2 + 2 : ℤ)).toNat := ⟨by omega⟩
    simp only [LinearMap.map_smul]
    congr 1
  -- **Glue**: rewrite both abstract summands by the connections, then push `Ψ.hom`
  -- through the sum and discharge with the stage-2 `= 0` class identity `hzero`.
  rw [hE1, hE2, ← map_zsmul, ← map_add, hzero, map_zero]

/-- **UD-free discrete-positive / integral two-sided δ-Leibniz whole-module
identity** (`prop:profinite-cup-compat` (v'-β), continuous-cochain route (1)).

For `S` short exact of **discrete** `Rep ℤ G`-modules (`hd₁/hd₂/hd₃`) and `T`
short exact with trivializing subgroup `UT`, evaluation-shaped pairings
`φ`/`φ_left`/`φ_right` with the annihilation/commuting squares `hann`/`hleft`/
`hright`, abstract profinite evaluation cups `cupRight`/`cupLeft`, and degrees
`1 ≤ m`, `m + q = 2` (so `q - 1 = 1 - m ≤ 0`), the signed sum

    eqToHom … (cupRight.hom ((δ⁺ᴰ_S ahat) ⊗ₜ α))
      + (-1)^m.natAbs • cupLeft.hom (ahat ⊗ₜ eqToHom … (δ_T α)) = 0

vanishes in `H^{m+q}(G, C) = H²(G, C)`, where `δ⁺ᴰ_S := tateProfiniteδPosDisc S`
is the **UD-free** discrete positive connecting map and `δ_T := tateProfiniteδ T`
is the integral profinite Tate connecting map at degree `q - 1`.

This is the UD-free analog of `profiniteCup_delta_both_pos_neg`; unlike that
combinator it consumes only *discreteness* of `S` (no trivializing `US`), which
is essential for the torsion dual instance `S := Cup.dualSC SA C`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) proof body (continuous-cochain route, L6380–L6500)
-- blueprint.tex profinite-cup:cts-delta / cup:delta-both-tate (b)
-- blueprint.tex cf:tate-les-lc (ii)/(iii) (positive range = ordinary LES, Θⁿ = Hⁿ, n ≥ 1)
-- Length (~610 lines; > 200, parked for review): regime split `m = 1` (seam, ~240 lines),
-- `m = 2` (the extracted `_m2` twin), `m ≥ 3` (~275 lines). Each long branch is the same
-- stage-2 / lift `Ψ` / connections `hE1`,`hE2` assembly as `_m2`; extracting the shared
-- connection lemma (see `_m2`) would shrink all three. Not circular.
theorem profiniteCup_delta_both_posDisc_neg
    (S T : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (hT : T.ShortExact) (C : Rep ℤ G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C)
    (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (φ_left : S.X₃ ⊗ T.X₁ ⟶ C)
    (hann : MonoidalCategory.tensorHom S.f T.f ≫ φ = 0)
    (hleft : MonoidalCategory.tensorHom (𝟙 S.X₂) T.f ≫ φ =
      MonoidalCategory.tensorHom S.g (𝟙 T.X₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom S.f (𝟙 T.X₂) ≫ φ =
      MonoidalCategory.tensorHom (𝟙 S.X₁) T.g ≫ φ_right)
    -- discreteness of `S` (in place of a trivializing subgroup `US`)
    (hd₁ : ProfiniteCohomology.IsDiscrete S.X₁) (hd₂ : ProfiniteCohomology.IsDiscrete S.X₂)
    (hd₃ : ProfiniteCohomology.IsDiscrete S.X₃)
    -- trivializing subgroup for `T` (second, negative-degree factor)
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (m q : ℤ) (hmq : m + q = 2) (hm : 1 ≤ m)
    (cupRight : tateProfinite S.X₁ (m + 1) ⊗ tateProfinite T.X₃ (q - 1) ⟶
        tateProfinite C ((m + 1) + (q - 1)))
    (cupLeft : tateProfinite S.X₃ m ⊗ tateProfinite T.X₁ q ⟶ tateProfinite C (m + q))
    (hcupRight : IsProfiniteEvalCupPairing S.X₁ T.X₃ C φ_right (m + 1) (q - 1) cupRight)
    (hcupLeft : IsProfiniteEvalCupPairing S.X₃ T.X₁ C φ_left m q cupLeft)
    (ahat : tateProfinite S.X₃ m)
    (α : tateProfinite T.X₃ (q - 1)) :
    (eqToHom (show tateProfinite C ((m + 1) + (q - 1)) = tateProfinite C (m + q) from by
          rw [show (m + 1) + (q - 1) = m + q from by ring])).hom
        (cupRight.hom
          (((tateProfiniteδPosDisc S hS hd₁ hd₂ hd₃ m hm).hom ahat) ⊗ₜ[ℤ] α))
      + ((-1 : ℤ) ^ m.natAbs) •
          cupLeft.hom
            (ahat ⊗ₜ[ℤ]
              (eqToHom (show tateProfinite T.X₁ ((q - 1) + 1) = tateProfinite T.X₁ q from by
                    rw [show (q - 1) + 1 = q from by ring])).hom
                ((tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (q - 1)).hom α)) = 0 := by
  -- `hann` is part of the `port-source` statement but unused by this proof (TechDebt Part II
  -- §21: an unused hypothesis is silenced by a use, not renamed).
  have _ := hann
  -- **Regime split** (route-(1) discharge, `dual-5-2-2-4-3-compat-lc-3-3-1-4-3`).
  -- The stage-1/stage-2 route-(1) machinery (`CompatDeltaBothPosDiscStage1/2`) is
  -- developed only for the negative degree written as `Int.negSucc N` with
  -- `[NeZero N]` (so `N ≥ 1`), i.e. `q - 1 ≤ -2`, equivalently `m ≥ 3`.  The target
  -- ranges over all `1 ≤ m` — the positive δ-rung `CFT.Duality.TateLESDeltaRungPos`
  -- consumes `m = i - 1 ≥ 1`, so the boundary sub-cases `m = 1` (`i = 2`, seam,
  -- `q - 1 = 0`) and `m = 2` (`i = 3`, `q - 1 = -1 = negSucc 0`, excluded by
  -- `[NeZero N]`) are genuinely required and need their own route-(1) development.
  -- They are split off here as separate obligations; the `m ≥ 3` regime is the one
  -- the existing stage-2 package `profiniteCup_delta_both_posDisc_neg_stage2`
  -- (`Int.negSucc N`, `NeZero N`) supports.
  -- blueprint.tex prop:profinite-cup-compat (v'-β) proof body (continuous-cochain route)
  obtain rfl : q = 2 - m := by omega
  by_cases hle : m ≤ 2
  · interval_cases m
    · -- m = 1 (seam sub-case): q - 1 = 0, no `Int.negSucc` representation.
      -- **Machine-checked reduction** (`dual-5-2-2-4-3-compat-lc-3-3-1-4-3-1-3`): seam
      -- analog of the m ≥ 3 assembly.  The glue below obtains the stage-2a *seam*
      -- package at the existential level `W` (`exists_seamStage2aPass`, …-4-3-1-2-2),
      -- casts `α` to the seam degree `0`, builds the level-`W` → whole-module lift `Ψ`,
      -- and reduces the two-term goal to the two abstract-cup **connection lemmas** `hE1`
      -- (cupRight) and `hE2` (cupLeft), each deferred to its own child task.  Given those
      -- two connections the goal is closed by `Ψ.hom`-additivity (`map_add`/`map_zsmul`)
      -- applied to the seam stage-2a two-term `= 0` class identity `hzero`.
      -- blueprint.tex prop:profinite-cup-compat (v'-β) proof body (continuous-cochain route)
      classical
      -- cast `α` to the seam degree `0` used by the pass package.
      set α₀ : tateProfinite T.X₃ 0 :=
        (eqToHom (congrArg (tateProfinite T.X₃)
          (show ((2 : ℤ) - 1) - 1 = 0 by norm_num))).hom α with hα₀
      -- **Obtain the seam stage-2a package** at the existential level `W`.
      obtain ⟨W, hWU, hpass⟩ := exists_seamStage2aPass S T hS hT C φ φ_left φ_right
        hleft hright hd₁ hd₂ hd₃ UT hT₁ hT₂ hT₃ ahat α₀
      obtain ⟨D, z'', hz'', z, x, hlift, hx, hxv, hcz, hcx, a_lift, a_conn, a'', hga, hfa,
        hLid, hCid, b'', hcb'', b_lift, b_conn, hcb, hgb, hfb, hb''class, hbconnclass, hca, haa,
        hahat, hzero⟩ := hpass
      -- degree bookkeeping for the whole-module lift.
      have hpos : ¬ ((1 + (2 - 1) : ℤ) ≤ 0) := by norm_num
      have : NeZero (1 + (2 - 1) : ℤ).toNat := ⟨by decide⟩
      have hcast : (1 + 0 + 1 : ℤ) = ((1 + (2 - 1) : ℤ).toNat : ℤ) := by decide
      -- **Combined layer → whole lift** `Ψ` at level `W` and degree `m + q = 2`.
      set Ψ :
          tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (1 + 0 + 1)
            ⟶ tateProfinite C (1 + (2 - 1)) :=
        eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G))) hcast)
          ≫ (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                (1 + (2 - 1) : ℤ).toNat).hom
          ≫ tateProfiniteι C (1 + (2 - 1)) hpos W with hΨ
      -- **(E1) cupRight connection** — abstract `cupRight.hom (δ⁺ᴰ_S ahat ⊗ α)` is the `ι_C`
      -- image of the stage-2a seam RIGHT `tateCupOfDiagonal` term (positive factor via the
      -- m-generic stage-2b/2d lemmas at `m = 1`; negative factor `deflLayerClass b'' = π_W α`
      -- via `hb''class`, child `…-4-3-1-3-1`).
      have hE1 :
          (eqToHom (congrArg (tateProfinite C)
              (by norm_num : ((1 : ℤ) + 1) + ((2 - 1) - 1) = 1 + (2 - 1)))).hom
              (cupRight.hom
                (((tateProfiniteδPosDisc S hS hd₁ hd₂ hd₃ 1 hm).hom ahat) ⊗ₜ[ℤ] α))
            = Ψ.hom
                ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
                      (show ((2 : ℤ) + 0) = 1 + 0 + 1 by ring))).hom
                  ((CFT.Cup.tateCupOfDiagonal D (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
                      (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
                          (Rep.quotientToInvariants C (W : Subgroup G))
                      (fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G)) 2 0).hom
                    (deflLayerClass (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) 2 a_conn hca
                        ⊗ₜ[ℤ]
                      deflLayerClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 0 b''
                          hcb''))) := by
        -- Seam analog of the m ≥ 3 `hE1`, at degrees `(m+1, q-1) = (2, 0)`.
        -- Local degree bookkeeping (`Int.negSucc N ↝ 0`, `m ↝ 1`).
        have hq0 : ((2 : ℤ) - 1) - 1 = 0 := by norm_num
        have hmn : (1 : ℤ).toNat + 1 = ((1 : ℤ) + 1).toNat := by decide
        have : NeZero ((1 : ℤ) + 1).toNat := ⟨by decide⟩
        -- Negative RHS slot `deflLayerClass 0 b''` is `π_W α₀` (seam stage-2a `hb''class`).
        rw [hb''class]
        -- Positive whole-group identification `ι(POS) = δ⁺ᴰ ahat` (stage 2d-i at m = 1),
        -- derived HERE from the descend cocycle witness (`descend_forget₂_cocycle_of_a_conn`).
        have hcaD := descend_forget₂_cocycle_of_a_conn S.X₁ 1 hm W x hcx.1 hcx.2 a_conn hca hCid
        have hPOS := tateProfiniteι_deflLayerClass_a_conn_eq_tateProfiniteδPosDisc
          S hS hd₁ hd₂ hd₃ 1 hm hmn (show ¬ ((1 + 1 : ℤ) ≤ 0) by norm_num) W
          z'' hz'' z hlift x hcx.1 hcx.2 hx hxv hcaD a_conn hca hCid ahat hahat
        obtain ⟨bswR, hbswR⟩ := exists_profiniteCupPairing T.X₃ S.X₁ C
          ((β_ T.X₃ S.X₁).hom ≫ φ_right) ((2 - 1) - 1) (1 + 1)
          (by omega) (by omega) (by omega)
        rw [hcupRight.2.1 (by omega) (by omega) (by omega)]
        rw [profiniteCupSwapped_graded_comm S.X₁ T.X₃ C φ_right (1 + 1) ((2 - 1) - 1)
          (by omega) (by omega) (by omega) bswR hbswR]
        -- STEP 3: braiding swap + `hbswR` finite-layer peel at `W`, positive slot via `hPOS`.
        have key : ∀ p, (ModuleCat.Hom.hom bswR)
              (α ⊗ₜ[ℤ] (ModuleCat.Hom.hom (tateProfiniteι S.X₁ (1 + 1) (by omega) W)) p)
            = (ModuleCat.Hom.hom (tateProfiniteι C (((2 - 1) - 1) + (1 + 1)) (by omega) W))
                ((ModuleCat.Hom.hom (profiniteLayerCup T.X₃ S.X₁ C
                      ((β_ T.X₃ S.X₁).hom ≫ φ_right) ((2 - 1) - 1) (1 + 1)
                      (by omega) (by omega) W))
                  ((ModuleCat.Hom.hom (tateProfiniteπ T.X₃ ((2 - 1) - 1) (by omega) W)) α ⊗ₜ[ℤ]
                    p)) := by
          intro p
          have h := congrArg (fun f => ModuleCat.Hom.hom f (α ⊗ₜ[ℤ] p)) (hbswR W)
          simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
            ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply] using h
        rw [← hPOS]
        simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_comp,
          LinearMap.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply]
        rw [key]
        -- STEP 4-6: `profiniteLayerCup → tateCupOfDiagonal` graded-comm bridge into `Ψ`.
        have hpair :
            (β_ (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
                (Rep.quotientToInvariants S.X₁ (W : Subgroup G))).hom ≫
                fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G)
              = fixedTensorPairing T.X₃ S.X₁ C ((β_ T.X₃ S.X₁).hom ≫ φ_right)
                  (W : Subgroup G) := by
          rw [fixedTensorPairing, fixedTensorPairing]
          exact tensorCoeff_braiding_fixedRepMap S.X₁ T.X₃ C φ_right (W : Subgroup G)
        rw [profiniteLayerCup, hΨ, ← CFT.Cup.tateCup_eq_tateCupOfDiagonal D,
          CFT.Cup.tateCup_graded_comm (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
            (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
                (Rep.quotientToInvariants C (W : Subgroup G))
            (fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G)) 2 0,
          hpair]
        have hee : ∀ {X Y Z : ModuleCat.{0} ℤ} (h1 : X = Y) (h2 : Y = Z) (x : X),
            (ModuleCat.Hom.hom (eqToHom h2)) ((ModuleCat.Hom.hom (eqToHom h1)) x)
              = (ModuleCat.Hom.hom (eqToHom (h1.trans h2))) x := by
          intro X Y Z h1 h2 x; subst h1; subst h2; simp
        have hπnat : ∀ {a b : ℤ} (h : a = b) (ha : a ≤ 0) (hb : b ≤ 0)
            (w : tateProfinite T.X₃ a),
            (ModuleCat.Hom.hom (tateProfiniteπ T.X₃ b hb W))
                ((ModuleCat.Hom.hom (eqToHom (congrArg (tateProfinite T.X₃) h))) w)
              = (ModuleCat.Hom.hom (eqToHom (congrArg
                  (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G))) h)))
                  ((ModuleCat.Hom.hom (tateProfiniteπ T.X₃ a ha W)) w) := by
          intro a b h ha hb w; subst h; simp
        have htcast : ∀ {a b : ℤ} (h : a = b)
            (w : tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a),
            (ModuleCat.Hom.hom (CFT.Cup.tateCup (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
                (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
                    (Rep.quotientToInvariants C (W : Subgroup G))
                (tensorCoeff T.X₃ S.X₁ (W : Subgroup G) ≫
                  fixedRepMap (T.X₃ ⊗ S.X₁) C ((β_ T.X₃ S.X₁).hom ≫ φ_right) (W : Subgroup G)) b 2))
                ((ModuleCat.Hom.hom (eqToHom (congrArg
                    (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G))) h))) w ⊗ₜ[ℤ]
                  deflLayerClass (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) 2 a_conn hca)
              = (ModuleCat.Hom.hom (eqToHom (congrArg
                  (fun d : ℤ => tateCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                      (d + 2)) h)))
                  ((ModuleCat.Hom.hom
                      (CFT.Cup.tateCup (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
                      (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
                          (Rep.quotientToInvariants C (W : Subgroup G))
                      (tensorCoeff T.X₃ S.X₁ (W : Subgroup G) ≫
                        fixedRepMap (T.X₃ ⊗ S.X₁) C ((β_ T.X₃ S.X₁).hom ≫ φ_right) (W : Subgroup G))
                      a 2))
                    (w ⊗ₜ[ℤ] deflLayerClass (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) 2
                        a_conn hca)) := by
          intro a b h w; subst h; simp
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul,
          LinearMap.smul_apply, ModuleCat.MonoidalCategory.braiding_hom_apply,
          ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply,
          ModuleCat.inv_hom_apply, eqToHom_refl]
        rw [fixedTensorPairing, hα₀, hπnat hq0 (by omega) le_rfl α, htcast hq0]
        -- Both sides now share the identical finite-layer tateCup value `E`.
        set E := (ModuleCat.Hom.hom
            (CFT.Cup.tateCup (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
            (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
                (Rep.quotientToInvariants C (W : Subgroup G))
            (tensorCoeff T.X₃ S.X₁ (W : Subgroup G) ≫
              fixedRepMap (T.X₃ ⊗ S.X₁) C ((β_ T.X₃ S.X₁).hom ≫ φ_right) (W : Subgroup G))
            (2 - 1 - 1) 2))
            ((ModuleCat.Hom.hom (tateProfiniteπ T.X₃ (2 - 1 - 1) (by omega) W)) α ⊗ₜ[ℤ]
              deflLayerClass (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) 2 a_conn hca) with
                  hEdef
        -- Equate the two graded-comm signs `(1+1)(2-1-1) = 2·0`.
        rw [show ((1 + 1 : ℤ) * (2 - 1 - 1)).natAbs = ((2 : ℤ) * 0).natAbs from by norm_num]
        -- Pull the shared sign out; the `Ĥ≅H` iso / `ι_C` coprojection envelope and the target
        -- degree cast `(2-1-1)+(1+1) = 1+(2-1)` collapse definitionally at `m = 1`.
        simp only [LinearMap.map_smul]
        congr 1
      -- **(E2) cupLeft connection** — abstract `cupLeft.hom (ahat ⊗ δ_T α)` is the `ι_C`
      -- image of the stage-2a seam LEFT `tateCupOfDiagonal` term (positive factor via the
      -- m-generic stage-2b/2d lemmas at `m = 1`; negative factor at the SEAM degree `1` is
      -- the whole-group H¹ identification `ι_W(class b_conn) = δSeam α` of `…-4-3-1-1-3`, via
      -- `tateProfiniteδ_seam`, child `…-4-3-1-3-2`).
      have hE2 :
          cupLeft.hom
              (ahat ⊗ₜ[ℤ]
                (eqToHom (congrArg (tateProfinite T.X₁)
                    (by norm_num : (((2 : ℤ) - 1) - 1) + 1 = 2 - 1))).hom
                  ((tateProfiniteδ T hT UT hT₁ hT₂ hT₃ ((2 - 1) - 1)).hom α))
            = Ψ.hom
                ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
                      (show ((1 : ℤ) + 1) = 1 + 0 + 1 by ring))).hom
                  ((CFT.Cup.tateCupOfDiagonal D (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
                      (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                          (Rep.quotientToInvariants C (W : Subgroup G))
                      (fixedTensorPairing S.X₃ T.X₁ C φ_left (W : Subgroup G)) 1 1).hom
                    (deflLayerClass (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) 1 a'' haa ⊗ₜ[ℤ]
                      deflLayerClass (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) 1 b_conn
                          hcb))) := by
        have hpos_S : ¬ ((1 : ℤ) ≤ 0) := by norm_num
        have hpos_T : ¬ ((1 : ℤ) ≤ 0) := by norm_num
        have hmn1 : (1 : ℤ).toNat + 1 = ((1 : ℤ) + 1).toNat := by decide
        have : NeZero (1 : ℤ).toNat := ⟨by decide⟩
        have : NeZero ((2 - 1 : ℤ)).toNat := ⟨by decide⟩
        have : NeZero ((1 + (2 - 1) : ℤ)).toNat := ⟨by decide⟩
        have : (W : Subgroup G).Normal := W.isNormal'
        -- Positive factor: `ι_{S.X₃}(iso.hom (eqToHom (deflClass a''))) = ahat`.
        have hahat_conn := tateProfiniteι_deflLayerClass_a''_eq_ahat S hS hd₁ hd₂ hd₃ 1 hm hmn1
          hpos_S W z'' hz'' z hcz hlift a_lift a'' hga hLid haa ahat hahat
        -- Negative (seam) factor: whole-group `H¹` identity
        -- `ι_{T.X₁}(iso.hom (deflClass b_conn)) = δSeam α₀`.
        have hb_conn_id :
            (tateProfiniteι T.X₁ (2 - 1) (show ¬ ((2 : ℤ) - 1 ≤ 0) by norm_num) W).hom
                ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                    (2 - 1 : ℤ).toNat).hom.hom
                  (deflLayerClass (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) 1 b_conn hcb))
              = (tateProfiniteδSeam T hT UT hT₁ hT₂ hT₃).hom α₀ := by
          rw [tateProfiniteι, hbconnclass, hb''class,
            tateProfiniteδSeam_peel T hT UT hT₁ hT₂ hT₃ W hWU]
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
          rfl
        -- Fold the T-slot `bW` (recast `δ_T α`) to the seam connecting map `δSeam α₀`.
        have hbW :
            (eqToHom (congrArg (tateProfinite T.X₁)
                (by norm_num : (((2 : ℤ) - 1) - 1) + 1 = 2 - 1))).hom
                ((tateProfiniteδ T hT UT hT₁ hT₂ hT₃ ((2 - 1) - 1)).hom α)
              = (tateProfiniteδSeam T hT UT hT₁ hT₂ hT₃).hom α₀ := by
          rw [hα₀, ← tateProfiniteδ_seam T hT UT hT₁ hT₂ hT₃]
          have key : ∀ {a : ℤ} (hab : a = 0) (h1 : a + 1 = 2 - 1)
              (w : tateProfinite T.X₃ a),
              (eqToHom (congrArg (tateProfinite T.X₁) h1)).hom
                  ((tateProfiniteδ T hT UT hT₁ hT₂ hT₃ a).hom w)
                = (tateProfiniteδ T hT UT hT₁ hT₂ hT₃ 0).hom
                    ((eqToHom (congrArg (tateProfinite T.X₃) hab)).hom w) := by
            intro a hab h1 w; subst hab; rfl
          exact key (by norm_num) (by norm_num) α
        -- Reduce both cup factors to layer coprojections.
        rw [hbW, ← hb_conn_id, ← hahat_conn]
        -- Layer-descent clause (v'-β): `(ι ⊗ ι) ∷ cupLeft = profiniteLayerCupPos ∷ ι_C`.
        have hstep := hcupLeft.2.2 (le_refl (1 : ℤ)) (show (1 : ℤ) ≤ 2 - 1 by norm_num) W
        conv_lhs => rw [← TensorProduct.map_tmul, ← ModuleCat.hom_tensorHom,
          ← ModuleCat.comp_apply, hstep, ModuleCat.comp_apply]
        -- Unfold `profiniteLayerCupPos` into the descended `tateCupOfDiagonal`.
        rw [hΨ, profiniteLayerCupPos,
          profiniteLayerCup_eq_tateCupOfDiagonal S.X₃ T.X₁ C φ_left 1 (2 - 1)
            (by norm_num) (by norm_num) W D]
        -- All residual transports are `eqToHom`/iso conjugations between defeq degrees;
        -- collapse them.
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
          ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.hom_id, LinearMap.id_apply,
          eqToHom_refl, Iso.hom_inv_id_apply]
        rfl
      -- **Glue**: normalize the sign `(-1)^|1| = -1`, rewrite both abstract summands by the
      -- connections, push `Ψ.hom` through the sum, and discharge with the seam stage-2a
      -- `= 0` class identity `hzero`.
      rw [show ((-1 : ℤ) ^ (1 : ℤ).natAbs) = (-1 : ℤ) from by decide]
      rw [hE1, hE2, ← map_zsmul, ← map_add, hzero, map_zero]
    · -- m = 2 sub-case: q - 1 = -1 = negSucc 0, excluded by the stage `[NeZero N]`.
      -- Discharged by the standalone degree-(-1) twin `profiniteCup_delta_both_posDisc_neg_m2`
      -- (`dual-5-2-2-4-3-compat-lc-3-3-1-4-3-2`), extracted to its own declaration for the
      -- elaboration budget (the m = 2 assembly is as heavy as the m ≥ 3 branch).
      -- blueprint.tex prop:profinite-cup-compat (v'-β) proof body (continuous-cochain route)
      exact profiniteCup_delta_both_posDisc_neg_m2 S T hS hT C φ φ_left φ_right hleft hright
        hd₁ hd₂ hd₃ UT hT₁ hT₂ hT₃ cupRight cupLeft hcupRight hcupLeft ahat α hm
  · -- m ≥ 3: q - 1 = 1 - m ≤ -2 = Int.negSucc (m-2) with `NeZero (m-2).toNat`;
    -- consume the stage-2 package + clause-(v'-β) abstract-cup connection + colimit
    -- descent (`tensor_tateProfiniteι_hom_ext`).
    -- **Machine-checked reduction** (`dual-5-2-2-4-3-compat-lc-3-3-1-4-3-3`): the glue
    -- below obtains the stage-2 package at the existential level `W`, casts `α` to the
    -- `Int.negSucc N` degree, and reduces the two-term goal to the two abstract-cup
    -- **connection lemmas** `hE1` (cupRight) and `hE2` (cupLeft), each deferred to its own
    -- child task.  Given those two connections the goal is closed by `ι_C`-additivity
    -- (`map_add`/`map_smul`) applied to the stage-2 `= 0` class identity.
    -- blueprint.tex prop:profinite-cup-compat (v'-β) proof body (continuous-cochain route)
    classical
    -- degree bookkeeping: `q - 1 = (2 - m) - 1 = 1 - m = Int.negSucc N`, `N := (m-2).toNat ≥ 1`.
    set N : ℕ := (m - 2).toNat with hNdef
    have hNval : (N : ℤ) = m - 2 := by rw [hNdef]; exact Int.toNat_of_nonneg (by omega)
    have hNe : NeZero N := ⟨by omega⟩
    have hqN : (2 - m) - 1 = Int.negSucc N := by rw [Int.negSucc_eq, hNval]; ring
    have hmn : m.toNat + 1 = (m + 1).toNat := by omega
    have : NeZero m.toNat := ⟨by omega⟩
    have : NeZero (m + 1).toNat := ⟨by omega⟩
    have hi : (Int.negSucc N : ℤ) ≤ 0 := by rw [Int.negSucc_eq]; omega
    have hi' : (Int.negSucc N + 1 : ℤ) ≤ 0 := by rw [Int.negSucc_eq]; omega
    have hpos : ¬ (m + (2 - m) : ℤ) ≤ 0 := by omega
    have : NeZero (m + (2 - m)).toNat := ⟨by omega⟩
    -- cast `α` to the `Int.negSucc N` degree used by the stage-2 package.
    set α' : tateProfinite T.X₃ (Int.negSucc N) :=
      (eqToHom (congrArg (tateProfinite T.X₃) hqN)).hom α with hα'def
    -- **Obtain the stage-2 package** at the existential level `W`.
    obtain ⟨W, hstage⟩ := profiniteCup_delta_both_posDisc_neg_stage2 S T hS hT C φ φ_left φ_right
      hleft hright hd₁ hd₂ hd₃ UT hT₁ hT₂ hT₃ m hm hmn N hi hi' ahat α'
    obtain ⟨D, z'', hz'', a_lift, a_conn, a'', hga, hfa, y, hy, z, x, hcz, hcx, hlift, hx, hxv,
      b_lift, b_conn, hbg, hbf, hca, haa, hcb, hWU, hzero, hPOS, hAHAT⟩ := hstage
    -- **Combined layer → whole lift** `Ψ` at level `W` and degree `m + q = 2`.
    have hcast : (m + Int.negSucc N + 1 : ℤ) = ((m + (2 - m)).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ m + (2 - m) by omega), ← hqN]; ring
    set Ψ :
        tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (m + Int.negSucc N + 1)
          ⟶ tateProfinite C (m + (2 - m)) :=
      eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G))) hcast)
        ≫ (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (W : Subgroup G))
              (m + (2 - m)).toNat).hom
        ≫ tateProfiniteι C (m + (2 - m)) hpos W with hΨ
    -- **(E1) cupRight connection** — abstract `cupRight.hom (δ⁺ᴰ_S ahat ⊗ α)` is the `ι_C`
    -- image of the stage-2 RIGHT `tateCupOfDiagonal` term (child `…-4-3-3-1`).
    have hE1 :
        (eqToHom (show tateProfinite C ((m + 1) + ((2 - m) - 1)) = tateProfinite C (m + (2 - m))
              from by rw [show (m + 1) + ((2 - m) - 1) = m + (2 - m) from by ring])).hom
            (cupRight.hom
              (((tateProfiniteδPosDisc S hS hd₁ hd₂ hd₃ m hm).hom ahat) ⊗ₜ[ℤ] α))
          = Ψ.hom
              ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
                    (show ((m + 1) + Int.negSucc N : ℤ) = m + Int.negSucc N + 1 by ring))).hom
                ((CFT.Cup.tateCupOfDiagonal D (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
                    (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
                        (Rep.quotientToInvariants C (W : Subgroup G))
                    (fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G)) (m + 1)
                    (Int.negSucc N)).hom
                  (deflLayerClass (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (m + 1) a_conn
                      hca ⊗ₜ[ℤ]
                    (tateProfiniteπ T.X₃ (Int.negSucc N) hi W).hom α'))) := by
      obtain ⟨bswR, hbswR⟩ := exists_profiniteCupPairing T.X₃ S.X₁ C
        ((β_ T.X₃ S.X₁).hom ≫ φ_right) ((2 - m) - 1) (m + 1)
        (by omega) (by omega) (by omega)
      rw [hcupRight.2.1 (by omega) (by omega) (by omega)]
      rw [profiniteCupSwapped_graded_comm S.X₁ T.X₃ C φ_right (m + 1) ((2 - m) - 1)
        (by omega) (by omega) (by omega) bswR hbswR]
      -- STEP 3: braiding swap + `hbswR` finite-layer peel at `W` (mirror
      -- `cupHat_layer_peel_divisiblePos_lc`), using `hPOS` for the positive slot.
      have key : ∀ p, (ModuleCat.Hom.hom bswR)
            (α ⊗ₜ[ℤ] (ModuleCat.Hom.hom (tateProfiniteι S.X₁ (m + 1) (by omega) W)) p)
          = (ModuleCat.Hom.hom (tateProfiniteι C (((2 - m) - 1) + (m + 1)) (by omega) W))
              ((ModuleCat.Hom.hom (profiniteLayerCup T.X₃ S.X₁ C
                    ((β_ T.X₃ S.X₁).hom ≫ φ_right) ((2 - m) - 1) (m + 1)
                    (by omega) (by omega) W))
                ((ModuleCat.Hom.hom (tateProfiniteπ T.X₃ ((2 - m) - 1) (by omega) W)) α ⊗ₜ[ℤ]
                  p)) := by
        intro p
        have h := congrArg (fun f => ModuleCat.Hom.hom f (α ⊗ₜ[ℤ] p)) (hbswR W)
        simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
          ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply] using h
      rw [← hPOS]
      simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_comp,
        LinearMap.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply]
      rw [key]
      -- STEP 4-6 (residual, finite-layer): `profiniteLayerCup → tateCupOfDiagonal`
      -- graded-comm bridge into `Ψ`.  Profinite descent above
      -- (clause 2 + graded_comm + braiding + `hbswR` peel) is complete.
      -- Braiding-pairing bridge (`tensorCoeff_braiding_fixedRepMap`): the swapped
      -- pairing of the RHS graded-comm equals the braided pairing of the LHS layer cup.
      have hpair :
          (β_ (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
              (Rep.quotientToInvariants S.X₁ (W : Subgroup G))).hom ≫
              fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G)
            = fixedTensorPairing T.X₃ S.X₁ C ((β_ T.X₃ S.X₁).hom ≫ φ_right)
                (W : Subgroup G) := by
        rw [fixedTensorPairing, fixedTensorPairing]
        exact tensorCoeff_braiding_fixedRepMap S.X₁ T.X₃ C φ_right (W : Subgroup G)
      rw [profiniteLayerCup, hΨ, ← CFT.Cup.tateCup_eq_tateCupOfDiagonal D,
        CFT.Cup.tateCup_graded_comm (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
          (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
              (Rep.quotientToInvariants C (W : Subgroup G))
          (fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G)) (m + 1) (Int.negSucc N),
        hpair]
      -- Fuse two applied degree `eqToHom`s (the `Ĥ≅H` positive-slot envelope collapsed
      -- to identity), and reconcile degree/π/α' transports on the negative factor.
      have hee : ∀ {X Y Z : ModuleCat.{0} ℤ} (h1 : X = Y) (h2 : Y = Z) (x : X),
          (ModuleCat.Hom.hom (eqToHom h2)) ((ModuleCat.Hom.hom (eqToHom h1)) x)
            = (ModuleCat.Hom.hom (eqToHom (h1.trans h2))) x := by
        intro X Y Z h1 h2 x; subst h1; subst h2; simp
      have hπnat : ∀ {a b : ℤ} (h : a = b) (ha : a ≤ 0) (hb : b ≤ 0)
          (w : tateProfinite T.X₃ a),
          (ModuleCat.Hom.hom (tateProfiniteπ T.X₃ b hb W))
              ((ModuleCat.Hom.hom (eqToHom (congrArg (tateProfinite T.X₃) h))) w)
            = (ModuleCat.Hom.hom (eqToHom (congrArg
                (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G))) h)))
                ((ModuleCat.Hom.hom (tateProfiniteπ T.X₃ a ha W)) w) := by
        intro a b h ha hb w; subst h; simp
      have htcast : ∀ {a b : ℤ} (h : a = b)
          (w : tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a),
          (ModuleCat.Hom.hom (CFT.Cup.tateCup (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
              (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
                  (Rep.quotientToInvariants C (W : Subgroup G))
              (tensorCoeff T.X₃ S.X₁ (W : Subgroup G) ≫
                fixedRepMap (T.X₃ ⊗ S.X₁) C ((β_ T.X₃ S.X₁).hom ≫ φ_right) (W : Subgroup G)) b
                    (m + 1)))
              ((ModuleCat.Hom.hom (eqToHom (congrArg
                  (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G))) h))) w ⊗ₜ[ℤ]
                deflLayerClass (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (m + 1) a_conn hca)
            = (ModuleCat.Hom.hom (eqToHom (congrArg
                (fun d : ℤ => tateCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                    (d + (m + 1))) h)))
                ((ModuleCat.Hom.hom
                    (CFT.Cup.tateCup (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
                    (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
                        (Rep.quotientToInvariants C (W : Subgroup G))
                    (tensorCoeff T.X₃ S.X₁ (W : Subgroup G) ≫
                      fixedRepMap (T.X₃ ⊗ S.X₁) C ((β_ T.X₃ S.X₁).hom ≫ φ_right) (W : Subgroup G))
                    a (m + 1)))
                  (w ⊗ₜ[ℤ] deflLayerClass (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (m + 1)
                      a_conn hca)) := by
        intro a b h w; subst h; simp
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul,
        LinearMap.smul_apply, ModuleCat.MonoidalCategory.braiding_hom_apply,
        ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply,
        ModuleCat.inv_hom_apply, hee, eqToHom_refl]
      rw [fixedTensorPairing, hα'def, hπnat hqN (by omega) hi α, htcast hqN]
      -- Both sides now share the identical finite-layer tateCup value `E`.
      set E := (ModuleCat.Hom.hom (CFT.Cup.tateCup (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
          (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
              (Rep.quotientToInvariants C (W : Subgroup G))
          (tensorCoeff T.X₃ S.X₁ (W : Subgroup G) ≫
            fixedRepMap (T.X₃ ⊗ S.X₁) C ((β_ T.X₃ S.X₁).hom ≫ φ_right) (W : Subgroup G))
          (2 - m - 1) (m + 1)))
          ((ModuleCat.Hom.hom (tateProfiniteπ T.X₃ (2 - m - 1) (by omega) W)) α ⊗ₜ[ℤ]
            deflLayerClass (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (m + 1) a_conn hca) with
                hEdef
      -- Equate the two graded-comm signs `(m+1)(2-m-1) = (m+1)(negSucc N)`.
      rw [show ((m + 1) * (2 - m - 1)).natAbs = ((m + 1) * Int.negSucc N).natAbs from by rw [hqN]]
      -- Degree-transport of the `Ĥ≅H` iso / `ι_C` coprojection envelope past the target
      -- degree cast `(2-m-1)+(m+1) = m+(2-m)`.
      have hcombo : ∀ {p q : ℤ} (hpq : p = q) (hp : ¬ p ≤ 0) (hq : ¬ q ≤ 0)
          [NeZero p.toNat] [NeZero q.toNat]
          (F : tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)) p.toNat),
          (ModuleCat.Hom.hom (eqToHom (congrArg (tateProfinite C) hpq)))
              ((ModuleCat.Hom.hom (tateProfiniteι C p hp W))
                ((ModuleCat.Hom.hom (tateCohomologyIsoGroupCohomology
                    (Rep.quotientToInvariants C (W : Subgroup G)) p.toNat).hom) F))
            = (ModuleCat.Hom.hom (tateProfiniteι C q hq W))
                ((ModuleCat.Hom.hom (tateCohomologyIsoGroupCohomology
                    (Rep.quotientToInvariants C (W : Subgroup G)) q.toNat).hom)
                  ((ModuleCat.Hom.hom (eqToHom (congrArg
                      (fun d : ℤ => tateCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                          d.toNat)
                      hpq))) F)) := by
        intro p q hpq hp hq _ _ F; subst hpq; simp
      -- Pull the shared sign out and cancel it, then transport the coprojection envelope.
      have : NeZero (2 - m - 1 + (m + 1)).toNat := ⟨by omega⟩
      rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
      congr 1
      simp only [hee]
      rw [hcombo (show (2 - m - 1 + (m + 1) : ℤ) = m + (2 - m) by ring) (by omega) hpos]
      simp only [hee]
    -- **(E2) cupLeft connection** — abstract `cupLeft.hom (ahat ⊗ δ_T α)` is the `ι_C`
    -- image of the stage-2 LEFT `tateCupOfDiagonal` term (child `…-4-3-3-2`).
    have hE2 :
        cupLeft.hom
            (ahat ⊗ₜ[ℤ]
              (eqToHom (show tateProfinite T.X₁ (((2 - m) - 1) + 1) = tateProfinite T.X₁ (2 - m)
                    from by rw [show ((2 - m) - 1) + 1 = 2 - m from by ring])).hom
                ((tateProfiniteδ T hT UT hT₁ hT₂ hT₃ ((2 - m) - 1)).hom α))
          = Ψ.hom
              ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
                    (show (m + (Int.negSucc N + 1) : ℤ) = m + Int.negSucc N + 1 by ring))).hom
                ((CFT.Cup.tateCupOfDiagonal D (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
                    (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                        (Rep.quotientToInvariants C (W : Subgroup G))
                    (fixedTensorPairing S.X₃ T.X₁ C φ_left (W : Subgroup G)) m
                    (Int.negSucc N + 1)).hom
                  (deflLayerClass (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m a'' haa ⊗ₜ[ℤ]
                    (tateProfiniteπ T.X₁ (Int.negSucc N + 1) hi' W).hom
                      ((tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (Int.negSucc N)).hom α')))) := by
      obtain ⟨bswL, hbswL⟩ := exists_profiniteCupPairing T.X₁ S.X₃ C
        ((β_ T.X₁ S.X₃).hom ≫ φ_left) (2 - m) m
        (by omega) (by omega) (by omega)
      rw [hcupLeft.2.1 (by omega) (by omega) (by omega)]
      rw [profiniteCupSwapped_graded_comm S.X₃ T.X₁ C φ_left m (2 - m)
        (by omega) (by omega) (by omega) bswL hbswL]
      -- Fold the Tate second slot `δ_T α` (recast to degree `2 - m`) as `bW`.
      set bW : tateProfinite T.X₁ (2 - m) :=
        (eqToHom (show tateProfinite T.X₁ (((2 - m) - 1) + 1) = tateProfinite T.X₁ (2 - m)
              from by rw [show ((2 - m) - 1) + 1 = 2 - m from by ring])).hom
          ((tateProfiniteδ T hT UT hT₁ hT₂ hT₃ ((2 - m) - 1)).hom α) with hbW
      -- STEP 3: braiding swap + `hbswL` finite-layer peel at `W` (mirror the
      -- sibling cupRight `key`), using `hAHAT` for the positive slot (NO S layer SES).
      have key : ∀ p, (ModuleCat.Hom.hom bswL)
            (bW ⊗ₜ[ℤ] (ModuleCat.Hom.hom (tateProfiniteι S.X₃ m (by omega) W)) p)
          = (ModuleCat.Hom.hom (tateProfiniteι C ((2 - m) + m) (by omega) W))
              ((ModuleCat.Hom.hom (profiniteLayerCup T.X₁ S.X₃ C
                    ((β_ T.X₁ S.X₃).hom ≫ φ_left) (2 - m) m
                    (by omega) (by omega) W))
                ((ModuleCat.Hom.hom (tateProfiniteπ T.X₁ (2 - m) (by omega) W)) bW ⊗ₜ[ℤ]
                  p)) := by
        intro p
        have h := congrArg (fun f => ModuleCat.Hom.hom f (bW ⊗ₜ[ℤ] p)) (hbswL W)
        simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
          ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply] using h
      rw [← hAHAT]
      simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_comp,
        LinearMap.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply]
      rw [key]
      have : (W : Subgroup G).Normal := W.isNormal'
      have : NeZero ((2 - m) + m).toNat := ⟨by omega⟩
      -- STEP 4 (rework, mirror `hE1`): swap BOTH cups into the SAME (T.X₁-first)
      -- orientation, each carrying the IDENTICAL sign `(-1)^(m·(2-m))`, so the final
      -- cancellation is a `congr 1` matching a bit-identical sign on both sides —
      -- sidestepping the ℤ-module `smul` diamond (Session 3 root cause).
      -- LHS: unfold `profiniteLayerCup` → `tateCup T.X₁ S.X₃`.  RHS: unfold `Ψ`,
      -- convert the stage-2 `tateCupOfDiagonal D` (S.X₃-first) → `tateCup` and
      -- graded-comm it into T.X₁-first (matching sign), reconciling the swapped
      -- braided pairing with `hpair`.
      have hpair :
          (β_ (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
              (Rep.quotientToInvariants S.X₃ (W : Subgroup G))).hom ≫
              fixedTensorPairing S.X₃ T.X₁ C φ_left (W : Subgroup G)
            = fixedTensorPairing T.X₁ S.X₃ C ((β_ T.X₁ S.X₃).hom ≫ φ_left)
                (W : Subgroup G) := by
        rw [fixedTensorPairing, fixedTensorPairing]
        exact tensorCoeff_braiding_fixedRepMap S.X₃ T.X₁ C φ_left (W : Subgroup G)
      rw [profiniteLayerCup, hΨ, ← CFT.Cup.tateCup_eq_tateCupOfDiagonal D,
        CFT.Cup.tateCup_graded_comm (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
          (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
              (Rep.quotientToInvariants C (W : Subgroup G))
          (fixedTensorPairing S.X₃ T.X₁ C φ_left (W : Subgroup G)) m (Int.negSucc N + 1),
        hpair]
      have hee : ∀ {X Y Z : ModuleCat.{0} ℤ} (h1 : X = Y) (h2 : Y = Z) (x : X),
          (ModuleCat.Hom.hom (eqToHom h2)) ((ModuleCat.Hom.hom (eqToHom h1)) x)
            = (ModuleCat.Hom.hom (eqToHom (h1.trans h2))) x := by
        intro X Y Z h1 h2 x; subst h1; subst h2; simp
      have hδcast : ∀ {a b : ℤ} (h : a = b) (w : tateProfinite T.X₃ a),
          (ModuleCat.Hom.hom (tateProfiniteδ T hT UT hT₁ hT₂ hT₃ b))
              ((ModuleCat.Hom.hom (eqToHom (congrArg (tateProfinite T.X₃) h))) w)
            = (ModuleCat.Hom.hom (eqToHom (congrArg (tateProfinite T.X₁)
                (show a + 1 = b + 1 by rw [h]))))
                ((ModuleCat.Hom.hom (tateProfiniteδ T hT UT hT₁ hT₂ hT₃ a)) w) := by
        intro a b h w; subst h; simp
      have hπnat : ∀ {a b : ℤ} (h : a = b) (ha : a ≤ 0) (hb : b ≤ 0)
          (w : tateProfinite T.X₁ a),
          (ModuleCat.Hom.hom (tateProfiniteπ T.X₁ b hb W))
              ((ModuleCat.Hom.hom (eqToHom (congrArg (tateProfinite T.X₁) h))) w)
            = (ModuleCat.Hom.hom (eqToHom (congrArg
                (tateCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G))) h)))
                ((ModuleCat.Hom.hom (tateProfiniteπ T.X₁ a ha W)) w) := by
        intro a b h ha hb w; subst h; simp
      have htcast : ∀ {a b : ℤ} (h : a = b)
          (w : tateCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) a),
          (ModuleCat.Hom.hom (CFT.Cup.tateCup (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
              (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
                  (Rep.quotientToInvariants C (W : Subgroup G))
              (tensorCoeff T.X₁ S.X₃ (W : Subgroup G) ≫
                fixedRepMap (T.X₁ ⊗ S.X₃) C ((β_ T.X₁ S.X₃).hom ≫ φ_left) (W : Subgroup G)) b m))
              ((ModuleCat.Hom.hom (eqToHom (congrArg
                  (tateCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G))) h))) w ⊗ₜ[ℤ]
                deflLayerClass (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m a'' haa)
            = (ModuleCat.Hom.hom (eqToHom (congrArg
                (fun d : ℤ => tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (d + m))
                    h)))
                ((ModuleCat.Hom.hom
                    (CFT.Cup.tateCup (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                    (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
                        (Rep.quotientToInvariants C (W : Subgroup G))
                    (tensorCoeff T.X₁ S.X₃ (W : Subgroup G) ≫
                      fixedRepMap (T.X₁ ⊗ S.X₃) C ((β_ T.X₁ S.X₃).hom ≫ φ_left) (W : Subgroup G))
                    a m))
                  (w ⊗ₜ[ℤ] deflLayerClass (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m a''
                      haa)) := by
        intro a b h w; subst h; simp
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul,
        LinearMap.smul_apply, ModuleCat.MonoidalCategory.braiding_hom_apply,
        ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply,
        ModuleCat.inv_hom_apply, hee, eqToHom_refl]
      -- Unfold the RHS braided pairing to the LHS `tensorCoeff ≫ fixedRepMap` form,
      -- unfold `bW`/`α'`, and reconcile the negative slot: both `π bW` (LHS) and
      -- `π (δ_T α')` (RHS) reduce to `π ((2-m-1)+1) (δ_T (2-m-1) α)` up to degree casts.
      rw [fixedTensorPairing, hbW, hα'def, hδcast hqN α,
        hπnat (show (2 - m - 1) + 1 = Int.negSucc N + 1 by rw [hqN]) (by omega) hi'
          ((ModuleCat.Hom.hom (tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (2 - m - 1))) α),
        hπnat (show (2 - m - 1) + 1 = 2 - m by ring) (by omega) (by omega)
          ((ModuleCat.Hom.hom (tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (2 - m - 1))) α),
        htcast (show (2 - m - 1) + 1 = 2 - m by ring),
        htcast (show (2 - m - 1) + 1 = Int.negSucc N + 1 by rw [hqN])]
      -- Equate the two graded-comm signs `m·(2-m) = m·(negSucc N + 1)`.
      rw [show (m * (Int.negSucc N + 1)).natAbs = (m * (2 - m)).natAbs from by
        rw [show (Int.negSucc N + 1 : ℤ) = 2 - m from by rw [← hqN]; ring]]
      -- Degree-transport of the `Ĥ≅H` iso / `ι_C` coprojection envelope past the
      -- target degree cast `(2-m)+m = m+(2-m)` (mirror `hE1`).
      have hcombo : ∀ {p q : ℤ} (hpq : p = q) (hp : ¬ p ≤ 0) (hq : ¬ q ≤ 0)
          [NeZero p.toNat] [NeZero q.toNat]
          (F : tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)) p.toNat),
          (ModuleCat.Hom.hom (eqToHom (congrArg (tateProfinite C) hpq)))
              ((ModuleCat.Hom.hom (tateProfiniteι C p hp W))
                ((ModuleCat.Hom.hom (tateCohomologyIsoGroupCohomology
                    (Rep.quotientToInvariants C (W : Subgroup G)) p.toNat).hom) F))
            = (ModuleCat.Hom.hom (tateProfiniteι C q hq W))
                ((ModuleCat.Hom.hom (tateCohomologyIsoGroupCohomology
                    (Rep.quotientToInvariants C (W : Subgroup G)) q.toNat).hom)
                  ((ModuleCat.Hom.hom (eqToHom (congrArg
                      (fun d : ℤ => tateCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                          d.toNat)
                      hpq))) F)) := by
        intro p q hpq hp hq _ _ F; subst hpq; simp
      have : NeZero (2 - m + m).toNat := ⟨by omega⟩
      -- Pull the shared sign out through the four linear layers on each side and
      -- cancel it with `congr 1` (bit-identical sign, no `smul` combine), then
      -- transport the coprojection envelope with `hcombo`.
      rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
      congr 1
      simp only [hee]
      rw [hcombo (show (2 - m + m : ℤ) = m + (2 - m) by ring) (by omega) hpos]
      simp only [hee]
    -- **Glue**: rewrite both abstract summands by the connections, then push `Ψ.hom`
    -- through the sum and discharge with the stage-2 `= 0` class identity `hzero`.
    rw [hE1, hE2, ← map_zsmul, ← map_add, hzero, map_zero]

end CFT.ProfiniteCup


