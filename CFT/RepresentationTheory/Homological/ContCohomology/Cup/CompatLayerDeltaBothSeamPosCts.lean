/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatLayerDeltaBothSeamPosLC

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateDeltaZeroConcrete

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.SeamCtsEngineInputS

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.SeamCtsEngineInputT

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerCupToDiagonal

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalChain


/-!
# SES-free (continuous-cochain) `m = 0` seam finite-layer two-sided δ-Leibniz

This module provides the **short-exact-sequence-free** (SES-free), element-wise
finite-layer (single trivializing layer `W`), `m = 0` seam two-sided cup
δ-Leibniz combinator — the mathematical heart of route (A) of the dual seam
δ-engine refactor (`dual-5-3-1-1-6-1-1-2-3-2-route`).

## Why a new (SES-free) node

The existing finite-layer seam combinator
`profiniteLayerCup_delta_both_seam_pos_ses`
(`CFT/ProfiniteCup/CompatLayerDeltaBothSeamPosLC.lean`) takes the S-side seam
connecting factor in **short-exact** form `tateδ hSWe 0 ≫ eqToHom ≫ (Ĥ¹ ≅ H¹).hom`,
where `hSWe : (S.map (Rep.quotientToInvariantsFunctor W)).ShortExact` is the
per-layer **invariants-layer short-exactness** of the `S`-sequence.  For a torsion
dual object `S.X₃` that right-exactness (`X₂^W ↠ X₃^W`) cofinally forces the
suspect/likely-false `H¹(W, C[d]) = 0`, so `hSWe` is itself unattainable — the seam
engine is built on a hypothesis that can never be instantiated with true premises.
This is exactly the "compute layer by layer via the invariants connecting map"
recipe the blueprint forbids (`blueprint.tex profinite-cup:cts-delta`: "the
connecting map of an inflated short exact sequence is *not* the colimit of the
connecting maps of the U-invariant sequences, because `(-)^U` is only left-exact").

## What this node states instead

The combinator here takes the S-side seam factor as the **SES-free**
continuous-cochain seam class `seamLayerClass S.f S.g … W mlift hmW hfix`
(`CFT/ClassFormations/TateDeltaZeroConcrete.lean`), built purely from a lift datum
`(mlift, hmW, hfix)` via `seamLayerCocycle` (the coboundary `d(lift)` of the chosen
cochain lift, i.e. `σ ↦ σ • mlift − mlift`) + `H1π` — **no invariants
short-exactness is used to construct it**.  The `hSWe` hypothesis is DROPPED
entirely.  The degree-`0` S-side `H⁰`-class of the same datum
(`seamConnectingInvariant S.g W mlift hmW hfix`, the `G`-fixed image `S.g(mlift)`)
feeds the second summand.

The identity is the seam Leibniz
`(seam ∪ βfin) + (-1)^0 • ([j m]-class ∪ δ_T βfin) = 0`
in `groupCohomology (Rep.quotientToInvariants C W) 2`, with:

* right cup `profiniteLayerCupPos S.X₁ T.X₃ C φ_right` at bidegree `(m+1, q-1) = (1, 1)`
  (the both-positive finite-layer cup) on the seam class;
* left cup `profiniteLayerCup S.X₃ T.X₁ C φ_left` at bidegree `(m, q) = (0, 2)`
  (the Tate-first finite-layer cup) on the degree-`0` seam class and the positive
  `T`-factor connecting map `finiteLayerConnectingNatTrans T … (q-1) = 1`.

## Proof route

`blueprint.tex profinite-cup:cts-delta` / `cup:delta-both-tate`(a) at a single
layer, proved on **cochains**: the seam cocycle for `S.X₁` is the coboundary
`d(lift)` (`seamPre_spec`/`seamCocycleFun`), so `d(lift ∪ β) = (d lift) ∪ β ±
lift ∪ (dβ)` yields the Leibniz identity WITHOUT any invariants short-exactness
(the connecting map is the coboundary of a cochain lift, not the SES connecting
morphism).  `route-1-2` rewires the seam engine onto this node.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TateCohomology groupCohomology ContinuousCohomology
open Representation

namespace ContinuousCohomology

section CompatLayerDeltaBothSeamPosCts

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- `respectTransparency false`: the final `exact engineG` matches the transported engine
-- instance against the goal across closed-integer degree casts (`(0+1)+(2-1)`/`0+2`,
-- `(2-1)`/`1`, `1+1`/`2`, `.toNat`) carried by `eqToHom`s and the comparison isos
-- `tateCohomologyIsoGroupCohomology` at those degrees; `Int.add`/`Int.toNat` do not reduce at
-- `.implicit`, exactly as in the `_ses` sibling `profiniteLayerCup_delta_both_ses`.
set_option backward.isDefEq.respectTransparency false in
omit [TotallyDisconnectedSpace G] in
/-- **SES-free element-wise finite-layer `m = 0` seam two-sided cup δ-Leibniz**
(`blueprint.tex profinite-cup:cts-delta`, `cup:delta-both-tate`(a) at one layer,
`cf:tate-les-lc`(ii)), at a single trivializing layer `W`.

This is the SES-free sibling of `profiniteLayerCup_delta_both_seam_pos_ses`: the
S-side seam factor is the continuous-cochain seam class
`(Ĥ¹ ≅ H¹).hom (seamLayerClass S.f S.g … W mlift hmW hfix)` (built from the lift
datum, NOT from `tateδ hSWe`), and the invariants-layer short-exactness `hSWe` is
dropped entirely.  The degree-`0` S-side class of the second summand is the
`H⁰`-class `[S.g mlift]` (`seamConnectingInvariant`), read into Tate degree `0` via
`tateH0ToTateZero ∘ (H0Iso).inv`.

Proved by the continuous-cochain (cts-delta) Leibniz on cochains — no invariants
short-exactness is invoked. -/
-- blueprint.tex profinite-cup:cts-delta / cup:delta-both-tate (Prop. 2.20)(a) (m = 0 seam,
-- SES-free continuous-cochain connecting map; cf:tate-les-lc(ii))
-- Length (~45 lines): necessary — five degree `NeZero` instances, the pairing squares
-- (`layer_pairing_squares`, extracted), the two engine-input data, the engine instance with its
-- 25 arguments, and the transport across `Ĥ ≅ H`. No further lemma to extract (each step is a
-- single call into the S-/T-side engine-input modules); not circular.
theorem profiniteLayerCup_delta_both_seam_pos_cts
    (S T : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (hT : T.ShortExact)
    (C : Rep ℤ G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C)
    (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (φ_left : S.X₃ ⊗ T.X₁ ⟶ C)
    (hann : MonoidalCategory.tensorHom S.f T.f ≫ φ = 0)
    (hleft : MonoidalCategory.tensorHom (𝟙 S.X₂) T.f ≫ φ =
      MonoidalCategory.tensorHom S.g (𝟙 T.X₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom S.f (𝟙 T.X₂) ≫ φ =
      MonoidalCategory.tensorHom (𝟙 S.X₁) T.g ≫ φ_right)
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (W : OpenNormalSubgroup G) (hWT : W ≤ UT)
    [NeZero ((0 : ℤ) + 1).toNat]
    (mlift : S.X₂.V)
    -- The lift datum's `W`-invariance, stated in the *unfolded* `∀`-form of
    -- `mlift ∈ Representation.invariants (S.X₂.ρ.comp (W).subtype)` (defeq to it) to
    -- dodge the ℤ-module `toIntModule` diamond on the concrete object `S.X₂.V`.
    (hmW : ∀ g : (W : Subgroup G),
      (S.X₂.ρ.comp (W : Subgroup G).subtype) g mlift = mlift)
    (hfix : ∀ g : G, S.X₃.ρ g (S.g.hom mlift) = S.g.hom mlift)
    (βfin : groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) ((2 : ℤ) - 1).toNat) :
    (eqToHom (congrArg
          (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
          (show ((0 : ℤ) + 1) + ((2 : ℤ) - 1) = (0 : ℤ) + 2 by ring))).hom
        ((profiniteLayerCupPos S.X₁ T.X₃ C φ_right ((0 : ℤ) + 1) ((2 : ℤ) - 1)
            (by norm_num) (by norm_num) W).hom
          (((TateCohomology.tateCohomologyIsoGroupCohomology
                  (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) ((0 : ℤ) + 1).toNat).hom
              ((eqToHom (congrArg
                    (tateCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G)))
                  (show (1 : ℤ) = (((0 : ℤ) + 1).toNat : ℤ) by omega))).hom
                (ClassFieldTheory.seamLayerClass S.f S.g
                  (TateCohomology.shortExact_function_exact hS)
                  ((Rep.mono_iff_injective _).1 hS.mono_f) W mlift hmW hfix)))
            ⊗ₜ[ℤ] βfin))
      + ((-1 : ℤ) ^ (0 : ℤ).natAbs) •
          (profiniteLayerCup S.X₃ T.X₁ C φ_left 0 2 (by norm_num) (by norm_num) W).hom
            ((TateCohomology.tateH0ToTateZero (Rep.quotientToInvariants S.X₃ (W : Subgroup G))).hom
                ((groupCohomology.H0Iso (Rep.quotientToInvariants S.X₃ (W : Subgroup G))).inv.hom
                  (ClassFieldTheory.seamConnectingInvariant S.g W mlift hmW hfix))
              ⊗ₜ[ℤ]
              (eqToHom (congrArg
                  (fun d : ℤ =>
                    groupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) d.toNat)
                  (show ((2 : ℤ) - 1) + 1 = (2 : ℤ) by ring))).hom
                ((finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ ((2 : ℤ) - 1)
                    (by norm_num)).app (Opposite.op ⟨W, hWT⟩) |>.hom βfin))
      = 0 := by
  classical
  have : (W : Subgroup G).Normal := W.isNormal'
  have : NeZero ((2 : ℤ) - 1).toNat := ⟨by norm_num⟩
  have : NeZero (((0 : ℤ) + 1) + ((2 : ℤ) - 1)).toNat := ⟨by norm_num⟩
  have : NeZero ((0 : ℤ) + 2).toNat := ⟨by norm_num⟩
  have : NeZero (2 : ℤ).toNat := ⟨by norm_num⟩
  -- Diagonal approximation on the finite layer `G ⧸ W`.
  obtain ⟨D⟩ := groupCohomology.exists_diagonalApprox (k := ℤ) (H := G ⧸ (W : Subgroup G))
  -- Finite-layer coefficient pairing squares (the annihilation square is not needed here).
  obtain ⟨-, hleft_fin, hright_fin⟩ := layer_pairing_squares hann hleft hright (W : Subgroup G)
  -- S-side engine-input datum (kept as a `let` so its fields stay defeq-transparent).
  let dS := seamEngineInputS S hS W mlift hmW hfix
  -- T-side engine-input datum.
  obtain ⟨b_lift, b_conn, b'', hb'', hb_conn, hgb, hfb, hclB'', hclB_conn⟩ :=
    seamCtsEngineInputT T hT UT hT₁ hT₂ hT₃ W hWT βfin
  -- SES-free class-level two-sided δ-Leibniz engine at `p = 0`, `q = 1`.
  have engine := groupCohomology.tateCupOfDiagonal_delta_both_heart_class D
    (fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G))
    (fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G))
    (fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G))
    (fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G))
    (tensorCoeff S.X₂ T.X₂ (W : Subgroup G) ≫ fixedRepMap (S.X₂ ⊗ T.X₂) C φ (W : Subgroup G))
    (tensorCoeff S.X₃ T.X₁ (W : Subgroup G) ≫
      fixedRepMap (S.X₃ ⊗ T.X₁) C φ_left (W : Subgroup G))
    (tensorCoeff S.X₁ T.X₃ (W : Subgroup G) ≫
      fixedRepMap (S.X₁ ⊗ T.X₃) C φ_right (W : Subgroup G))
    hleft_fin hright_fin 0 1
    dS.aLift dS.aConn dS.aDoublePrime b_lift b_conn b''
    dS.hga dS.hfa hgb hfb
    dS.haConn hb'' dS.haDoublePrime hb_conn
    dS.clConn _ dS.clDoublePrime _
    dS.hclConn hclB'' dS.hclDoublePrime hclB_conn
  -- Rewrite the two profinite-layer cups into `tateCupOfDiagonal D` shape.
  rw [profiniteLayerCupPos_tmul_eq_tateCupOfDiagonal S.X₁ T.X₃ C φ_right
        ((0 : ℤ) + 1) ((2 : ℤ) - 1) (by norm_num) (by norm_num) W D _ βfin,
      profiniteLayerCup_tmul_eq_tateCupOfDiagonal S.X₃ T.X₁ C φ_left 0 2
        (by norm_num) (by norm_num) W D _ _]
  -- Cancel the comparison-iso round trip on the S-side seam factor; the sign
  -- `(-1)^|0| = 1` disappears (both `p`-degrees are `0`).
  simp only [ModuleCat.inv_hom_apply, Int.natAbs_zero, pow_zero, one_smul]
  -- Transport the engine equation across the comparison iso `Ĥ ≅ H` on `C`.
  have engineG := congrArg
    (ModuleCat.Hom.hom (TateCohomology.tateCohomologyIsoGroupCohomology
      (Rep.quotientToInvariants C (W : Subgroup G)) ((0 : ℤ) + 2).toNat).hom) engine
  simp only [map_add, map_zero, Int.natAbs_zero, pow_zero, one_smul] at engineG
  exact engineG

end CompatLayerDeltaBothSeamPosCts

end ContinuousCohomology
