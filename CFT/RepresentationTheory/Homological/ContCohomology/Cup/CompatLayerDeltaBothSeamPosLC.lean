/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Compat


/-!
# UD-free port of the `m = 0` seam/pos finite two-sided δ-Leibniz combinator

This module provides a **PUBLIC, universal-descent-free (UD-free)** variant of the
private `m = 0` seam-regime finite two-sided δ-Leibniz `profiniteLayerCup`
combinator `profiniteLayerCup_delta_both_seam_pos` (`CFT/ProfiniteCup/Compat.lean`),
together with the underlying neg/pos workhorse `profiniteLayerCup_delta_both` it
reduces to.

The private originals take the `S`-side (dual) finite-layer short-exact sequence
*indirectly*, by deriving it from a **global** trivializing `US` with
`IsFixedBy S.Xᵢ US` (via `layerShortExact S hS US … W hWS`).  For the downstream
dual-layer application the `S`-side sequence is `S := groupCohomology.dualSC SA C` (the dual
sequence built from `Hom(-, C)`), for which **no** such global trivializing `US`
exists (ranging `φ` over all of `Hom(A,C)` forces `ρ_C(u)` to fix all of `C`).

The variants here therefore take the `S`-side layer short-exact sequence
`hSWe : (S.map (Rep.quotientToInvariantsFunctor W)).ShortExact` **directly** as a
hypothesis, and state the `S`-side seam connecting factor as
`TateCohomology.δ hSWe 0 ≫ eqToHom ≫ (Ĥ¹ ≅ H¹).hom` (no `layerShortExact`, no `US`).

The `T`-side global-trivializing data `UT`, `hT₁/₂/₃`, `hWT : W ≤ UT` is kept: the
`T` sequence is `SA`, which does have a global trivializing `UA`, so
`hTWe := layerShortExact T hT UT hT₁ hT₂ hT₃ W hWT` is derived as before.

Role mapping for the downstream application (`dual-5-3-1-1-6-1-1-2` assembly):
`S := groupCohomology.dualSC SA C` (the dual sequence — no global `US`), `T := SA` (has global
`UA`).  First summand = seam side (dual-δ `TateCohomology.δ hSWe 0` on `(dualSC).X₁ = Hom(A',C)`,
`SA.X₃` factor `T.X₃` at degree `q - 1 = 1`); second summand = the positive
`T`-factor connecting map `finiteLayerConnectingNatTrans T … (q-1)` on `T.X₁ = SA.X₁`.

The `S`-side layer SES `hSWe` is supplied by `dual-5-3-1-1-6-1-1-2-1-1`
(`ClassFieldTheory.layerShortExactLC`); the seam class read off at layer `W` in
`seamLayerClass`/`layerInfl` form by child `dual-5-3-1-1-6-1-1-1` is rewritten into
the `TateCohomology.δ hSWe 0` shape by `seamLayerClass_eq_layerConnectingLC` in the assembly.

Both `_ses` bodies are byte-exact ports of the private originals with every
`layerShortExact S hS US hS₁ hS₂ hS₃ W hWS` replaced by the direct hypothesis
`hSWe`, so no hypothesis is strengthened.

Faithful to blueprint `cup:delta-both-tate` (a) (Prop. 2.20), `cf:tate-les-lc` (ii).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TateCohomology groupCohomology ContinuousCohomology

namespace ContinuousCohomology

section CompatLayerDeltaBothSeamPosLC

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- `respectTransparency false`: the two-sided assembly composes the `profiniteLayerCup` unfolds,
-- the finite-layer-connecting↔`TateCohomology.δ` bridge and the finite two-sided
-- `groupCohomology.tateCup_delta_both` under `respectTransparency false`; the per-step
-- `isDefEq` on the giant `Rep.quotientToInvariants`/layer-SES morphism types exceeds the default.
-- No transport-API route applies (the bridge straddles the finite-layer defeq
-- boundary, as in `profiniteLayerCup_delta_snd`/`_fst`).
set_option backward.isDefEq.respectTransparency false in
omit [TotallyDisconnectedSpace G] in
/-- **Single-layer finite two-sided Tate δ-Leibniz for `profiniteLayerCup`**
(`cup:delta-both-tate`(a), neg/pos regime `m ≤ 0`, at one trivializing layer `W`).

The regime is `m ≤ 0` (so `q = 2 - m ≥ 2`, `q - 1 ≥ 1`): the `S` factor of the right
cup is the Tate connecting map `TateCohomology.δ` at degree `m ≤ 0` (negative for `m < 0`, the
`Ĥ⁰ → H¹` *seam* at `m = 0`) and the `T` factor of the left cup is the positive layer
connecting map at degree `q - 1 ≥ 1`.  `hmreg` is not used in the proof (the finite
driver `groupCohomology.tateCup_delta_both` holds for arbitrary bidegrees); it records the
regime and keeps `q - 1 ≥ 1` so the positive `T`-factor bridge applies.

The finite-layer (L2) bridge feeding the neg/pos regime combinator
`profiniteCup_delta_both_neg_pos` (`profinite-cup-9-1-1`).  Unlike the one-sided
`profiniteLayerCup_delta_snd`/`_fst`, this is the *two-sided* δ-Leibniz: δ on the
`S` factor of the right cup (negative, `TateCohomology.δ` of the layer SES at degree `m ≤ -1`)
and δ on the `T` factor of the left cup (positive, the layer connecting map
`finiteLayerConnectingNatTrans … (q-1)`), coupled by the sign `(-1)^{|m|}`.  Proved
from the sorry-free finite two-sided `groupCohomology.tateCup_delta_both` applied to the
layer sequences `S.map (quotientToInvariantsFunctor W)` / `T.map …` on `G/W`,
unfolding both `profiniteLayerCup`s and bridging the positive `T` connecting map
to `TateCohomology.δ` through `finiteLayerConnecting_isoGroupCohomology`. -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(a) (finite-layer two-sided δ-Leibniz, m ≤ 0)
-- UD-free port: the `S`-side layer SES `hSWe` is taken directly (no global `US`).
-- Length (~80 lines, down from ~195): necessary — the `tateCup_delta_both` instance, the
-- `T`-side connecting map in Tate degrees (`hconn`) and its whiskered form (`hB`, which crosses the
-- layer-SES/`Rep.quotientToInvariants` object boundary once). The two object bridges are gone:
-- `key` is conjugated by `tateIsoGroupCohomologyOfPos` and the goal is put in the same form by
-- `profiniteLayerCup_eq_tateCup`/`tateIsoGroupCohomologyOfPos_hom_eqToHom` (degree-cast API,
-- `Compat.lean`). Not circular.
lemma profiniteLayerCup_delta_both_ses
    (S T : ShortComplex (Rep ℤ G)) (hT : T.ShortExact)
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
    (m q : ℤ) (hmq : m + q = 2) (hmreg : m ≤ 0)
    (W : OpenNormalSubgroup G) (hWT : W ≤ UT)
    (hSWe : (S.map (Rep.quotientToInvariantsFunctor (k := ℤ) (W : Subgroup G))).ShortExact) :
    (MonoidalCategory.tensorHom
          (TateCohomology.δ hSWe m)
          (𝟙 (groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1).toNat)) ≫
        profiniteLayerCup S.X₁ T.X₃ C φ_right (m + 1) (q - 1) (by omega) (by omega) W ≫
          eqToHom (congrArg
            (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
            (show (m + 1) + (q - 1) = m + q by ring)) :
        tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m ⊗
            groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1).toNat ⟶
          groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (m + q).toNat)
      + ((-1 : ℤ) ^ m.natAbs) •
          (MonoidalCategory.tensorHom
              (𝟙 (tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m))
              ((finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega)).app
                  (Opposite.op ⟨W, hWT⟩) ≫
                eqToHom (congrArg
                  (fun d : ℤ => groupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                      d.toNat)
                  (show (q - 1) + 1 = q by ring))) ≫
            profiniteLayerCup S.X₃ T.X₁ C φ_left m q (by omega) (by omega) W :
        tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m ⊗
            groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1).toNat ⟶
          groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (m + q).toNat)
      = 0 := by
  have : (W : Subgroup G).Normal := W.isNormal'
  have hTWe := layerShortExact T hT UT hT₁ hT₂ hT₃ W hWT
  have hTn : (1 : ℤ) ≤ q - 1 := by omega
  have he : (q - 1) + 1 = q := by ring
  -- Finite-layer coefficient pairing squares for the two-sided finite δ-Leibniz.
  obtain ⟨hann_fin, hleft_fin, hright_fin⟩ :=
    layer_pairing_squares hann hleft hright (W : Subgroup G)
  -- The sorry-free finite two-sided δ-Leibniz on `G/W` (`groupCohomology.tateCup_delta_both`).
  have key := groupCohomology.tateCup_delta_both hSWe hTWe
    (Rep.quotientToInvariants C (W : Subgroup G))
    (tensorCoeff S.X₂ T.X₂ (W : Subgroup G) ≫ fixedRepMap (S.X₂ ⊗ T.X₂) C φ (W : Subgroup G))
    (tensorCoeff S.X₃ T.X₁ (W : Subgroup G) ≫ fixedRepMap (S.X₃ ⊗ T.X₁) C φ_left (W : Subgroup G))
    (tensorCoeff S.X₁ T.X₃ (W : Subgroup G) ≫ fixedRepMap (S.X₁ ⊗ T.X₃) C φ_right (W : Subgroup G))
    hann_fin hleft_fin hright_fin m (q - 1)
  -- The `T`-side layer connecting map (with its degree cast) in Tate degrees.
  have hconn :
      (finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ (q - 1) hTn).app (Opposite.op ⟨W, hWT⟩) ≫
          eqToHom (congrArg
            (fun d : ℤ => groupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) d.toNat)
            he) ≫
        (tateIsoGroupCohomologyOfPos (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) q
          (by omega)).inv =
      (tateIsoGroupCohomologyOfPos (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1)
          hTn).inv ≫
        TateCohomology.δ hTWe (q - 1) ≫
          tateDegCast (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) he := by
    rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
      reassoc_of% (tateIsoGroupCohomologyOfPos_hom_finiteLayerConnecting T hT UT hT₁ hT₂ hT₃
        (q - 1) hTn W hWT),
      tateIsoGroupCohomologyOfPos_hom_eqToHom _ he _ (by omega), Category.assoc]
  -- Conjugate `key` by the packaged comparison isos (`Ĥ = H` on the shared `T.X₃` input and on
  -- the `C` output), then put both summands in the shape of the goal.
  have keyPC := congrArg (fun f =>
    (𝟙 _ ⊗ₘ (tateIsoGroupCohomologyOfPos
        (T.map (Rep.quotientToInvariantsFunctor (k := ℤ) (W : Subgroup G))).X₃ (q - 1)
        hTn).inv) ≫ f ≫
      tateDegCast (Rep.quotientToInvariants C (W : Subgroup G))
          (show m + ((q - 1) + 1) = m + q by ring) ≫
        (tateIsoGroupCohomologyOfPos (Rep.quotientToInvariants C (W : Subgroup G)) (m + q)
          (by omega)).hom) key
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, Limits.comp_zero,
    Limits.zero_comp] at keyPC
  rw [moduleCat_comp_smul_comp] at keyPC
  simp only [Category.assoc] at keyPC
  have hB : (𝟙 (tateCohomology
          (S.map (Rep.quotientToInvariantsFunctor (k := ℤ) (W : Subgroup G))).X₃ m) ⊗ₘ
        (tateIsoGroupCohomologyOfPos
          (T.map (Rep.quotientToInvariantsFunctor (k := ℤ) (W : Subgroup G))).X₃ (q - 1)
          hTn).inv) ≫
      (𝟙 _ ⊗ₘ TateCohomology.δ hTWe (q - 1)) ≫
        (𝟙 _ ⊗ₘ tateDegCast
          (T.map (Rep.quotientToInvariantsFunctor (k := ℤ) (W : Subgroup G))).X₁ he) =
      (𝟙 _ ⊗ₘ ((finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ (q - 1) hTn).app
            (Opposite.op ⟨W, hWT⟩) ≫
          eqToHom (congrArg
            (fun d : ℤ => groupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) d.toNat)
            he))) ≫
        (𝟙 _ ⊗ₘ (tateIsoGroupCohomologyOfPos
          (T.map (Rep.quotientToInvariantsFunctor (k := ℤ) (W : Subgroup G))).X₁ q
          (by omega)).inv) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom]
    exact congrArg (fun f => 𝟙 _ ⊗ₘ f) hconn.symm
  rw [← reassoc_of% (tateCup_degCast_right
      (S.map (Rep.quotientToInvariantsFunctor (k := ℤ) (W : Subgroup G))).X₃
      (T.map (Rep.quotientToInvariantsFunctor (k := ℤ) (W : Subgroup G))).X₁
      (Rep.quotientToInvariants C (W : Subgroup G))
      (tensorCoeff S.X₃ T.X₁ (W : Subgroup G) ≫ fixedRepMap (S.X₃ ⊗ T.X₁) C φ_left (W : Subgroup G))
      m he),
    reassoc_of% hB, ← tensorHom_id_comp_id_tensorHom_assoc, tateDegCast_eq_eqToHom] at keyPC
  simp only [eqToHom_trans_assoc] at keyPC
  rw [profiniteLayerCup_eq_tateCup, profiniteLayerCup_eq_tateCup]
  simp only [Category.assoc]
  rw [tateIsoGroupCohomologyOfPos_hom_eqToHom _ (show (m + 1) + (q - 1) = m + q by ring) _
      (by omega)]
  simp only [tateDegCast_eq_eqToHom]
  refine (congrArg₂ (· + ·) rfl ?_).trans keyPC
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  simp only [ModuleCat.hom_smul, LinearMap.smul_apply]
  exact (int_smul_eq_zsmul _ _ _).symm

-- No `respectTransparency` flag: the statement itself composes `TateCohomology.δ hSWe m` (codomain
-- spelled `(S.map (quotientToInvariantsFunctor W)).X₁`) with an `eqToHom` on
-- `Rep.quotientToInvariants S.X₁ W`, a Mathlib `ShortComplex.map`/`quotientToInvariantsFunctor`
-- object clash that no rewrite can cross at `.instances`. The proof therefore performs the
-- comparison-iso cancellation through the object-generic `aux` (instantiated by `exact`), so the
-- only seam is that upstream one (annotated `upstream` in `dashboard/annotations.json`).
omit [TotallyDisconnectedSpace G] in
/-- **Single-layer finite two-sided Tate δ-Leibniz for `profiniteLayerCup`, seam/pos
regime** (`cup:delta-both-tate`(a), `Ĥ⁰ → H¹` seam, `m = 0`, so `q = 2`), at one
trivializing layer `W`.

The finite-layer (L2) bridge feeding the `m = 0` seam combinator
`profiniteCup_delta_both_seam_pos` (`profinite-cup-9-1-2`).  It is the seam-shaped
sibling of `profiniteLayerCup_delta_both`: the `S` factor of the right cup carries the
degree-`0` seam connecting map `TateCohomology.δ (layer S) 0 : Ĥ⁰(S.X₃) ⟶ Ĥ¹(S.X₁)`, but — unlike
the neg/pos template, whose right cup keeps that factor in *Tate* form —
here it is post-composed with the comparison isomorphism `(Ĥ¹ ≅ H¹).hom` so the factor
lands in ordinary `groupCohomology`, exactly the shape the profinite seam peel
`tateProfiniteδSeam_peel` (`profinite-cup-9-1-5`) produces.  Accordingly the right cup
is the **both-positive** finite-layer cup `profiniteLayerCupPos S.X₁ T.X₃ C φ_right`
(bidegree `(1, 1)`), while the left cup stays the Tate-first `profiniteLayerCup S.X₃ T.X₁
C φ_left` (bidegree `(0, 2)`).  The `T` factor of the left cup carries the positive
layer connecting map `finiteLayerConnectingNatTrans T … (q-1)` at degree `q - 1 = 1`,
and the sign is `(-1)^{|m|} = 1`.

Proved by reduction to `profiniteLayerCup_delta_both` (`m ≤ 0` regime): the extra
`(Ĥ¹ ≅ H¹).hom` on the seam factor cancels against the `(Ĥ¹ ≅ H¹).inv` inside
`profiniteLayerCupPos`, collapsing the right cup back to the template's Tate-first
`profiniteLayerCup`; the left summands are literally identical. -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(a) (finite-layer two-sided δ-Leibniz, m = 0 seam)
-- UD-free port: the `S`-side layer SES `hSWe` is taken directly (no global `US`); the
-- `S`-side seam connecting factor is `TateCohomology.δ hSWe 0 ≫ eqToHom ≫ (Ĥ¹ ≅ H¹).hom`.
lemma profiniteLayerCup_delta_both_seam_pos_ses
    (S T : ShortComplex (Rep ℤ G)) (hT : T.ShortExact)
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
    (m q : ℤ) (hmq : m + q = 2) (hmreg : m = 0) [NeZero (m + 1).toNat]
    (W : OpenNormalSubgroup G) (hWT : W ≤ UT)
    (hSWe : (S.map (Rep.quotientToInvariantsFunctor (k := ℤ) (W : Subgroup G))).ShortExact) :
    (MonoidalCategory.tensorHom
          (TateCohomology.δ hSWe m ≫
            eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G)))
              (show (m + 1) = ((m + 1).toNat : ℤ) by
                rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m + 1)])) ≫
            (TateCohomology.tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
              (m + 1).toNat).hom)
          (𝟙 (groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1).toNat)) ≫
        profiniteLayerCupPos S.X₁ T.X₃ C φ_right (m + 1) (q - 1) (by omega) (by omega) W ≫
          eqToHom (congrArg
            (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
            (show (m + 1) + (q - 1) = m + q by ring)) :
        tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m ⊗
            groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1).toNat ⟶
          groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (m + q).toNat)
      + ((-1 : ℤ) ^ m.natAbs) •
          (MonoidalCategory.tensorHom
              (𝟙 (tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m))
              ((finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega)).app
                  (Opposite.op ⟨W, hWT⟩) ≫
                eqToHom (congrArg
                  (fun d : ℤ => groupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                      d.toNat)
                  (show (q - 1) + 1 = q by ring))) ≫
            profiniteLayerCup S.X₃ T.X₁ C φ_left m q (by omega) (by omega) W :
        tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m ⊗
            groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1).toNat ⟶
          groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (m + q).toNat)
      = 0 := by
  have : NeZero (m + 1).toNat := ⟨by omega⟩
  -- The seam factor's trailing `(Ĥ¹ ≅ H¹).hom` cancels the `(Ĥ¹ ≅ H¹).inv` inside
  -- `profiniteLayerCupPos`, collapsing the right cup to the neg/pos template shape.
  have key := profiniteLayerCup_delta_both_ses S T hT C φ φ_right φ_left hann hleft hright
    UT hT₁ hT₂ hT₃ m q hmq (by omega) W hWT hSWe
  -- The two second summands are literally identical; reduce to matching the first.
  refine Eq.trans ?_ key
  congr 1
  -- First summand: unfold `profiniteLayerCupPos`, fold the two leading `tensorHom`s, and
  -- cancel the comparison-iso round trip and its degree casts on the seam `S` factor. The
  -- cancellation is stated object-generically (`aux`): `rw`/`simp` cannot rewrite `δ ≫ eqToHom`,
  -- whose middle object is spelled two ways (layer-SES vs `Rep.quotientToInvariants`).
  simp only [profiniteLayerCupPos]
  simp only [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.comp_id]
  refine congrArg (fun f : tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m ⟶
      tateCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (m + 1) =>
    (f ⊗ₘ 𝟙 _) ≫ profiniteLayerCup S.X₁ T.X₃ C φ_right (m + 1) (q - 1) (by omega) (by omega) W ≫
      eqToHom (congrArg
        (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
        (show (m + 1) + (q - 1) = m + q by ring))) ?_
  have aux : ∀ {X Y Y' Z : ModuleCat ℤ} (f : X ⟶ Y) (hY : Y = Y') (i : Y' ≅ Z),
      ((f ≫ eqToHom hY ≫ i.hom) ≫ i.inv) ≫ eqToHom hY.symm = f := by
    intros; simp
  exact aux _ _ _

end CompatLayerDeltaBothSeamPosLC

end ContinuousCohomology
