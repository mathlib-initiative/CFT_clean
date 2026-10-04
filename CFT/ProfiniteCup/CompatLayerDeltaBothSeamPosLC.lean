/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCup.Compat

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
dual-layer application the `S`-side sequence is `S := Cup.dualSC SA C` (the dual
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
`S := Cup.dualSC SA C` (the dual sequence — no global `US`), `T := SA` (has global
`UA`).  First summand = seam side (dual-δ `TateCohomology.δ hSWe 0` on `(dualSC).X₁ = Hom(A',C)`,
`SA.X₃` factor `T.X₃` at degree `q - 1 = 1`); second summand = the positive
`T`-factor connecting map `finiteLayerConnectingNatTrans T … (q-1)` on `T.X₁ = SA.X₁`.

The `S`-side layer SES `hSWe` is supplied by `dual-5-3-1-1-6-1-1-2-1-1`
(`CFT.ClassFormations.layerShortExactLC`); the seam class read off at layer `W` in
`seamLayerClass`/`layerInfl` form by child `dual-5-3-1-1-6-1-1-1` is rewritten into
the `TateCohomology.δ hSWe 0` shape by `seamLayerClass_eq_layerConnectingLC` in the assembly.

Both `_ses` bodies are byte-exact ports of the private originals with every
`layerShortExact S hS US hS₁ hS₂ hS₃ W hWS` replaced by the direct hypothesis
`hSWe`, so no hypothesis is strengthened.

Faithful to blueprint `cup:delta-both-tate` (a) (Prop. 2.20), `cf:tate-les-lc` (ii).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CFT.Foundations CFT.Cup CFT.ProfiniteCohomology

namespace CFT.ProfiniteCup

section CompatLayerDeltaBothSeamPosLC

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- PORT_DELTA_BOTH_HERE
set_option maxHeartbeats 800000 in
-- `maxHeartbeats`: the two-sided assembly composes the `profiniteLayerCup` unfolds,
-- the finite-layer-connecting↔`TateCohomology.δ` bridge and the finite two-sided
-- `CFT.Cup.tateCup_delta_both` under `respectTransparency false`; the per-step
-- `isDefEq` on the giant `Rep.quotientToInvariants`/layer-SES morphism types exceeds the default.
-- No transport-API route applies (the bridge straddles the finite-layer defeq
-- boundary, as in `profiniteLayerCup_delta_snd`/`_fst`).
set_option backward.isDefEq.respectTransparency false in
/-- **Single-layer finite two-sided Tate δ-Leibniz for `profiniteLayerCup`**
(`cup:delta-both-tate`(a), neg/pos regime `m ≤ 0`, at one trivializing layer `W`).

The regime is `m ≤ 0` (so `q = 2 - m ≥ 2`, `q - 1 ≥ 1`): the `S` factor of the right
cup is the Tate connecting map `TateCohomology.δ` at degree `m ≤ 0` (negative for `m < 0`, the
`Ĥ⁰ → H¹` *seam* at `m = 0`) and the `T` factor of the left cup is the positive layer
connecting map at degree `q - 1 ≥ 1`.  `hmreg` is not used in the proof (the finite
driver `CFT.Cup.tateCup_delta_both` holds for arbitrary bidegrees); it records the
regime and keeps `q - 1 ≥ 1` so the positive `T`-factor bridge applies.

The finite-layer (L2) bridge feeding the neg/pos regime combinator
`profiniteCup_delta_both_neg_pos` (`profinite-cup-9-1-1`).  Unlike the one-sided
`profiniteLayerCup_delta_snd`/`_fst`, this is the *two-sided* δ-Leibniz: δ on the
`S` factor of the right cup (negative, `TateCohomology.δ` of the layer SES at degree `m ≤ -1`)
and δ on the `T` factor of the left cup (positive, the layer connecting map
`finiteLayerConnectingNatTrans … (q-1)`), coupled by the sign `(-1)^{|m|}`.  Proved
from the sorry-free finite two-sided `CFT.Cup.tateCup_delta_both` applied to the
layer sequences `S.map (quotientToInvariantsFunctor W)` / `T.map …` on `G/W`,
unfolding both `profiniteLayerCup`s and bridging the positive `T` connecting map
to `TateCohomology.δ` through `finiteLayerConnecting_isoGroupCohomology`. -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(a) (finite-layer two-sided δ-Leibniz, m ≤ 0)
-- UD-free port: the `S`-side layer SES `hSWe` is taken directly (no global `US`).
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
                  (fun d : ℤ => groupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) d.toNat)
                  (show (q - 1) + 1 = q by ring))) ≫
            profiniteLayerCup S.X₃ T.X₁ C φ_left m q (by omega) (by omega) W :
        tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m ⊗
            groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1).toNat ⟶
          groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (m + q).toNat)
      = 0 := by
  haveI : NeZero (q - 1).toNat := ⟨by omega⟩
  haveI : NeZero q.toNat := ⟨by omega⟩
  haveI : NeZero (m + q).toNat := ⟨by omega⟩
  haveI : NeZero ((m + 1) + (q - 1)).toNat := ⟨by omega⟩
  haveI : NeZero ((q - 1) + 1).toNat := ⟨by omega⟩
  haveI : (W : Subgroup G).Normal := W.isNormal'
  have hTWe := layerShortExact T hT UT hT₁ hT₂ hT₃ W hWT
  -- Finite-layer coefficient pairing squares for the two-sided finite δ-Leibniz.
  have hann_fin :
      MonoidalCategory.tensorHom (fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G))
          (fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)) ≫
        (tensorCoeff S.X₂ T.X₂ (W : Subgroup G) ≫
          fixedRepMap (S.X₂ ⊗ T.X₂) C φ (W : Subgroup G)) = 0 := by
    rw [← Category.assoc, tensorCoeff_naturality, Category.assoc, ← fixedRepMap_comp,
      hann, fixedRepMap_zero, Limits.comp_zero]
  have hleft_fin :
      MonoidalCategory.tensorHom (𝟙 (Rep.quotientToInvariants S.X₂ (W : Subgroup G)))
          (fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)) ≫
        (tensorCoeff S.X₂ T.X₂ (W : Subgroup G) ≫
          fixedRepMap (S.X₂ ⊗ T.X₂) C φ (W : Subgroup G))
      = MonoidalCategory.tensorHom (fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G))
          (𝟙 (Rep.quotientToInvariants T.X₁ (W : Subgroup G))) ≫
        (tensorCoeff S.X₃ T.X₁ (W : Subgroup G) ≫
          fixedRepMap (S.X₃ ⊗ T.X₁) C φ_left (W : Subgroup G)) := by
    rw [show (𝟙 (Rep.quotientToInvariants S.X₂ (W : Subgroup G)))
          = fixedRepMap S.X₂ S.X₂ (𝟙 S.X₂) (W : Subgroup G) from (fixedRepMap_id _ _).symm,
      ← Category.assoc, tensorCoeff_naturality, Category.assoc, ← fixedRepMap_comp, hleft,
      show (𝟙 (Rep.quotientToInvariants T.X₁ (W : Subgroup G)))
          = fixedRepMap T.X₁ T.X₁ (𝟙 T.X₁) (W : Subgroup G) from (fixedRepMap_id _ _).symm,
      fixedRepMap_comp, ← Category.assoc, ← tensorCoeff_naturality, Category.assoc]
  have hright_fin :
      MonoidalCategory.tensorHom (fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G))
          (𝟙 (Rep.quotientToInvariants T.X₂ (W : Subgroup G))) ≫
        (tensorCoeff S.X₂ T.X₂ (W : Subgroup G) ≫
          fixedRepMap (S.X₂ ⊗ T.X₂) C φ (W : Subgroup G))
      = MonoidalCategory.tensorHom (𝟙 (Rep.quotientToInvariants S.X₁ (W : Subgroup G)))
          (fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G)) ≫
        (tensorCoeff S.X₁ T.X₃ (W : Subgroup G) ≫
          fixedRepMap (S.X₁ ⊗ T.X₃) C φ_right (W : Subgroup G)) := by
    rw [show (𝟙 (Rep.quotientToInvariants T.X₂ (W : Subgroup G)))
          = fixedRepMap T.X₂ T.X₂ (𝟙 T.X₂) (W : Subgroup G) from (fixedRepMap_id _ _).symm,
      ← Category.assoc, tensorCoeff_naturality, Category.assoc, ← fixedRepMap_comp, hright,
      show (𝟙 (Rep.quotientToInvariants S.X₁ (W : Subgroup G)))
          = fixedRepMap S.X₁ S.X₁ (𝟙 S.X₁) (W : Subgroup G) from (fixedRepMap_id _ _).symm,
      fixedRepMap_comp, ← Category.assoc, ← tensorCoeff_naturality, Category.assoc]
  -- The sorry-free finite two-sided δ-Leibniz on `G/W` (`CFT.Cup.tateCup_delta_both`).
  have key := CFT.Cup.tateCup_delta_both hSWe hTWe (Rep.quotientToInvariants C (W : Subgroup G))
    (tensorCoeff S.X₂ T.X₂ (W : Subgroup G) ≫ fixedRepMap (S.X₂ ⊗ T.X₂) C φ (W : Subgroup G))
    (tensorCoeff S.X₃ T.X₁ (W : Subgroup G) ≫ fixedRepMap (S.X₃ ⊗ T.X₁) C φ_left (W : Subgroup G))
    (tensorCoeff S.X₁ T.X₃ (W : Subgroup G) ≫ fixedRepMap (S.X₁ ⊗ T.X₃) C φ_right (W : Subgroup G))
    hann_fin hleft_fin hright_fin m (q - 1)
  -- Pre/post-composition bridging the profinite-layer shape to the finite `key`:
  -- `preT` converts the shared `T.X₃` input factor `H → Ĥ` (comparison iso);
  -- `postC` converts the `C` output factor `Ĥ → H` and reconciles the degree cast.
  set preT := MonoidalCategory.tensorHom
      (𝟙 (tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m))
      ((CFT.Foundations.tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
            (q - 1).toNat).inv ≫
        eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)))
          (Int.toNat_of_nonneg (show (0 : ℤ) ≤ q - 1 by omega)))) with hpreT
  set postC := eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
        (show m + ((q - 1) + 1) = ((m + q).toNat : ℤ) by
          rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ m + q by omega)]; ring)) ≫
      (CFT.Foundations.tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (W : Subgroup G))
        (m + q).toNat).hom with hpostC
  have hgoal1 :
      MonoidalCategory.tensorHom
          (TateCohomology.δ hSWe m)
          (𝟙 (groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1).toNat)) ≫
        profiniteLayerCup S.X₁ T.X₃ C φ_right (m + 1) (q - 1) (by omega) (by omega) W ≫
          eqToHom (congrArg
            (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
            (show (m + 1) + (q - 1) = m + q by ring))
      = preT ≫
          (MonoidalCategory.tensorHom (TateCohomology.δ hSWe m)
              (𝟙 (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1))) ≫
            tateCup (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
                (Rep.quotientToInvariants C (W : Subgroup G))
                (tensorCoeff S.X₁ T.X₃ (W : Subgroup G) ≫
                  fixedRepMap (S.X₁ ⊗ T.X₃) C φ_right (W : Subgroup G)) (m + 1) (q - 1) ≫
              eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
                (show (m + 1) + (q - 1) = m + ((q - 1) + 1) by ring))) ≫
          postC := by
    -- Object bridge (no δ-Leibniz content): unfold `profiniteLayerCup` (`rfl`), fold
    -- the leading `tensorHom` interchange (both sides collapse to
    -- `TateCohomology.δ ⊗ (iso₃.inv ≫ eqToHom)`), then reconcile the trailing degree-cast
    -- `eqToHom`s and the comparison-iso label `((m+1)+(q-1)).toNat` vs `(m+q).toNat`.
    have ePLC : profiniteLayerCup S.X₁ T.X₃ C φ_right (m + 1) (q - 1) (by omega) (by omega) W =
        MonoidalCategory.tensorHom
            (𝟙 (tateCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (m + 1)))
            ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
                (q - 1).toNat).inv ≫
              eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ q - 1)])) ≫
          tateCup (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
              (Rep.quotientToInvariants C (W : Subgroup G))
              (tensorCoeff S.X₁ T.X₃ (W : Subgroup G) ≫
                fixedRepMap (S.X₁ ⊗ T.X₃) C φ_right (W : Subgroup G)) (m + 1) (q - 1) ≫
            eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ (m + 1) + (q - 1))]) ≫
              (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                ((m + 1) + (q - 1)).toNat).hom :=
      rfl
    rw [ePLC, hpreT, hpostC]
    -- Fold the two leading `tensorHom`s on each side to `TateCohomology.δ ⊗ (iso₃.inv ≫ eqToHom)`.
    simp only [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
    simp only [Category.assoc]
    -- Peel the shared leading `tensorHom` and the shared `tateCup`.
    congr 1
    congr 1
    -- Residual: `eqB ≫ isoC'.hom ≫ eqFinal = eqCast ≫ eqPostC1 ≫ isoC.hom`, pure degree
    -- bookkeeping.  Recast the trailing `groupCohomology` degree-cast into the canonical
    -- `congrArg (groupCohomology …)` shape so the comparison-iso naturality lemma fires.
    rw [show eqToHom (congrArg
              (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
              (show (m + 1) + (q - 1) = m + q by ring))
          = eqToHom (congrArg (groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
              (show ((m + 1) + (q - 1)).toNat = (m + q).toNat by omega)) from rfl,
      isoGroupCohomology_hom_eqToHom_congr (Rep.quotientToInvariants C (W : Subgroup G))
        (show ((m + 1) + (q - 1)).toNat = (m + q).toNat by omega)]
    simp only [eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Category.comp_id, Category.assoc]
  have hgoal2 :
      MonoidalCategory.tensorHom
          (𝟙 (tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m))
          ((finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega)).app
              (Opposite.op ⟨W, hWT⟩) ≫
            eqToHom (congrArg
              (fun d : ℤ => groupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) d.toNat)
              (show (q - 1) + 1 = q by ring))) ≫
          profiniteLayerCup S.X₃ T.X₁ C φ_left m q (by omega) (by omega) W
      = preT ≫
          (MonoidalCategory.tensorHom
              (𝟙 (tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m))
              (TateCohomology.δ hTWe (q - 1)) ≫
            tateCup (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                (Rep.quotientToInvariants C (W : Subgroup G))
                (tensorCoeff S.X₃ T.X₁ (W : Subgroup G) ≫
                  fixedRepMap (S.X₃ ⊗ T.X₁) C φ_left (W : Subgroup G)) m ((q - 1) + 1)) ≫
          postC := by
    have hn : (1 : ℤ) ≤ q - 1 := by omega
    -- Unfold the finite-layer cup (`profiniteLayerCup`) to the `tensorHom ≫ tateCup ≫
    -- eqToHom ≫ isoGC.hom` normal form.
    have ePLC : profiniteLayerCup S.X₃ T.X₁ C φ_left m q (by omega) (by omega) W =
        MonoidalCategory.tensorHom
            (𝟙 (tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m))
            ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) q.toNat).inv ≫
              eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ q)])) ≫
          tateCup (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
              (Rep.quotientToInvariants C (W : Subgroup G))
              (tensorCoeff S.X₃ T.X₁ (W : Subgroup G) ≫
                fixedRepMap (S.X₃ ⊗ T.X₁) C φ_left (W : Subgroup G)) m q ≫
            eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m + q)]) ≫
              (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (m + q).toNat).hom :=
      rfl
    -- Connecting-map ↔ Tate-δ bridge on the (positive) `T` factor, solved for the
    -- layer connecting map.
    have brT := finiteLayerConnecting_isoGroupCohomology T hT UT hT₁ hT₂ hT₃ (q - 1) hn W hWT
    have appT_eq :
        (finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega)).app
              (Opposite.op ⟨W, hWT⟩)
          = (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1).toNat).inv ≫
              eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)))
                (Int.toNat_of_nonneg (show (0 : ℤ) ≤ q - 1 by omega))) ≫
                TateCohomology.δ hTWe (q - 1) ≫
                  eqToHom (show tateCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                        ((q - 1) + 1)
                      = tateCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                          ((((q - 1) + 1).toNat : ℤ)) by
                    rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ (q - 1) + 1 by omega)]) ≫
                    (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                      ((q - 1) + 1).toNat).hom := by
      rw [Iso.eq_inv_comp, ← brT]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    rw [ePLC, hpreT, hpostC, appT_eq]
    simp only [MonoidalCategory.id_tensorHom]
    simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [show (eqToHom (congrArg
              (fun d : ℤ => groupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) d.toNat)
              (show (q - 1) + 1 = q by ring)))
          = eqToHom (congrArg (groupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)))
              (show ((q - 1) + 1).toNat = q.toNat by omega)) from rfl]
    rw [reassoc_of% (isoGroupCohomology_hom_eqToHom_congr (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
        (show ((q - 1) + 1).toNat = q.toNat by omega))]
    simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, eqToHom_trans,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
    -- Residual: the shared `iso₃T.inv ≫ eqToHom ≫ TateCohomology.δ` prefix, then the second-slot
    -- degree cast `(q-1)+1 = q` pushed across `tateCup` (`tateCup_degCast_right`) and
    -- absorbed into the `C`-side degree cast.
    have he : (q - 1) + 1 = q := by omega
    have hmove := tateCup_degCast_right (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
      (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) (Rep.quotientToInvariants C (W : Subgroup G))
      (tensorCoeff S.X₃ T.X₁ (W : Subgroup G) ≫
        fixedRepMap (S.X₃ ⊗ T.X₁) C φ_left (W : Subgroup G)) m he
    have hfin :
        (tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m) ◁
              tateDegCast (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) he ≫
            tateCup (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                (Rep.quotientToInvariants C (W : Subgroup G))
                (tensorCoeff S.X₃ T.X₁ (W : Subgroup G) ≫
                  fixedRepMap (S.X₃ ⊗ T.X₁) C φ_left (W : Subgroup G)) m q ≫
              eqToHom (show tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (m + q)
                  = tateCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                      ((m + q).toNat : ℤ) by
                rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m + q)]) ≫
                (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (m + q).toNat).hom
          = tateCup (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                (Rep.quotientToInvariants C (W : Subgroup G))
                (tensorCoeff S.X₃ T.X₁ (W : Subgroup G) ≫
                  fixedRepMap (S.X₃ ⊗ T.X₁) C φ_left (W : Subgroup G)) m ((q - 1) + 1) ≫
              eqToHom (show tateCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                    (m + ((q - 1) + 1))
                  = tateCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                      ((m + q).toNat : ℤ) by
                  rw [show m + ((q - 1) + 1) = m + q by ring,
                    Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m + q)]) ≫
                (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                  (m + q).toNat).hom := by
      rw [← MonoidalCategory.id_tensorHom, reassoc_of% hmove]
      simp only [tateDegCast, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    exact congrArg (fun z => _ ≫ z) (congrArg (fun z => _ ≫ z)
      (congrArg (fun z => _ ≫ z) hfin))
  -- Transport `key` through the pre/post-composition and assemble, working pointwise
  -- on the underlying `ℤ`-linear maps so the two definitionally-compatible scalar
  -- actions (the `Linear ℤ` action of the goal vs. `ModuleCat.instSMulHom` of `key`)
  -- both normalise to the canonical `ℤ`-module action.
  have keyPC := congrArg (fun f => preT ≫ f ≫ postC) key
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
    Limits.comp_zero, Limits.zero_comp] at keyPC
  rw [hgoal1, hgoal2]
  rw [← Linear.comp_smul, ← Linear.smul_comp]
  -- The only residual gap is the placement-matched scalar action: the goal's `Linear ℤ`
  -- action vs. the `ModuleCat.instSMulHom` action of `key`.  Both are the canonical
  -- ℤ-module action (`int_smul_eq_zsmul`); objects match up to the `Rep.quotientToInvariants`/layer defeq.
  convert keyPC using 2
  · -- First summand: endpoints agree up to reassociation and the `Rep.quotientToInvariants`/layer defeq.
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rfl
  · -- Second summand: reconcile the two ℤ-scalar actions pointwise.
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_smul, LinearMap.comp_apply, LinearMap.smul_apply]
    congr 1
    exact (int_smul_eq_zsmul _ _ _).symm

-- PORT_SEAM_POS_HERE
set_option maxHeartbeats 400000 in
-- `respectTransparency false`: the finite-layer defeq bridge to `profiniteLayerCup_delta_both`
-- (the `Ĥ = H` comparison-iso cancellation on the seam `S` factor) exceeds the default
-- `isDefEq` budget on the giant `Rep.quotientToInvariants`/layer-SES morphism types, exactly as in the
-- template it reduces to.  No transport-API route applies (finite-layer defeq boundary).
set_option backward.isDefEq.respectTransparency false in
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
            (CFT.Foundations.tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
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
                  (fun d : ℤ => groupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) d.toNat)
                  (show (q - 1) + 1 = q by ring))) ≫
            profiniteLayerCup S.X₃ T.X₁ C φ_left m q (by omega) (by omega) W :
        tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m ⊗
            groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1).toNat ⟶
          groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (m + q).toNat)
      = 0 := by
  haveI : NeZero (m + 1).toNat := ⟨by omega⟩
  -- The seam factor's trailing `(Ĥ¹ ≅ H¹).hom` cancels the `(Ĥ¹ ≅ H¹).inv` inside
  -- `profiniteLayerCupPos`, collapsing the right cup to the neg/pos template shape.
  have key := profiniteLayerCup_delta_both_ses S T hT C φ φ_right φ_left hann hleft hright
    UT hT₁ hT₂ hT₃ m q hmq (by omega) W hWT hSWe
  -- The two second summands are literally identical; reduce to matching the first.
  refine Eq.trans ?_ key
  congr 1
  -- First summand: unfold `profiniteLayerCupPos`, fold the two leading `tensorHom`s, and
  -- cancel the comparison-iso round trip and its degree casts on the seam `S` factor.
  simp only [profiniteLayerCupPos]
  simp only [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id]
  simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, eqToHom_trans,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

end CompatLayerDeltaBothSeamPosLC

end CFT.ProfiniteCup
