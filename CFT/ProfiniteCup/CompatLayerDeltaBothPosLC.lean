/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCup.Compat

/-!
# UD-free ports of the positive/seam finite two-sided δ-Leibniz combinators

This module provides **PUBLIC, universal-descent-free (UD-free)** variants of the
two private positive-regime finite two-sided δ-Leibniz `profiniteLayerCup`
combinators of `CFT/ProfiniteCup/Compat.lean`:

* `profiniteLayerCup_delta_both_pos_neg` (`Compat.lean`, `1 ≤ m`), and
* `profiniteLayerCup_delta_both_pos_seam` (`Compat.lean`, `m = 1` seam).

The private originals take the `S`-side (dual) finite-layer short-exact sequence
*indirectly*, by deriving it from a **global** trivializing `US` with
`IsFixedBy S.Xᵢ US` (via `layerShortExact S hS US … W hWS`).  For the downstream
dual-layer application the `S`-side sequence is `S := Cup.dualSC SA C` (the dual
sequence built from `Hom(-, C)`), for which **no** such global trivializing `US`
exists.  The variants here therefore take the `S`-side layer short-exact sequence
`hSWe : (S.map (Rep.quotientToInvariantsFunctor W)).ShortExact` **directly** as a
hypothesis, and state the `S`-side positive layer connecting factor as
`groupCohomology.δ hSWe m.toNat (m + 1).toNat` (no `finiteLayerConnectingNatTrans`,
no `US`).

The `T`-side global-trivializing data `UT`, `hT₁/₂/₃`, `hWT : W ≤ UT` is kept: the
`T` sequence is `SA`, which does have a global trivializing `UA`, so
`hTWe := layerShortExact T hT UT hT₁ hT₂ hT₃ W hWT` is derived as before.

Role mapping for the downstream application (recorded so consumers do not
re-derive it): `S := Cup.dualSC SA C` (the dual sequence — no global `US`),
`T := SA` (has global `UA`).  First summand = cupAlpha side (SA-δ on `SA.X₁`,
dual object `(dualSC).X₃` at degree `m`); second summand = cupHat side (dual-δ
`groupCohomology.δ` on `(dualSC).X₁`, `SA.X₃` factor).

Faithful to blueprint `cup:delta-both-tate` (a) (Prop. 2.20).  The direct
hypothesis `hSWe` is exactly the sequence `layerShortExact` produced in the
private originals, merely abstracted, so no hypothesis is strengthened.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CFT.Foundations CFT.Cup CFT.ProfiniteCohomology

namespace CFT.ProfiniteCup

section CompatLayerDeltaBothPosLC

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **UD-free positive-degree bridge for the layer ordinary connecting map.**
Given the layer short-exact sequence `hSWe : (S.map (quotientToInvariantsFunctor W)).ShortExact`
directly (no global trivializing `US`), the ordinary layer connecting map
`groupCohomology.δ hSWe n.toNat (n + 1).toNat` agrees, through the positive-degree
comparison isomorphism `Ĥⁿ ≅ Hⁿ` (`tateCohomologyIsoGroupCohomology`, `n ≥ 1`),
with the Tate connecting map `TateCohomology.δ hSWe n` of the same layer SES.

This is the abstract-`hSWe` reconciliation helper: it mirrors the body of
`finiteLayerConnecting_isoGroupCohomology` (`Compat.lean`) verbatim but on the
abstract layer SES `hSWe`, i.e. it is `tateδ_comp_isoGroupCohomology hSWe`
(`CFT/Foundations/TateGroupCohomologyDelta.lean`) plus the degree/index transports
`groupCohomologyδ_index_transport`, `tateδ_eqToHom_congr`,
`isoGroupCohomology_hom_eqToHom_congr` (`Compat.lean`). -/
-- blueprint.tex profinite-cohom:tate-les (i ≥ 1) (Ĥ = H intertwines the layer connecting maps)
lemma finiteLayerConnecting_isoGroupCohomology_ses
    (S : ShortComplex (Rep ℤ G)) (W : OpenNormalSubgroup G)
    (hSWe : (S.map (Rep.quotientToInvariantsFunctor (k := ℤ) (W : Subgroup G))).ShortExact)
    (n : ℤ) (hn : 1 ≤ n) [NeZero n.toNat] [NeZero (n + 1).toNat] :
    eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ n)] :
          tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) n =
            tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) (n.toNat : ℤ)) ≫
        (CFT.Foundations.tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
            n.toNat).hom ≫
          groupCohomology.δ hSWe n.toNat (n + 1).toNat (by omega) =
      TateCohomology.δ hSWe n ≫
        eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ n + 1)] :
            tateCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (n + 1) =
              tateCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
                ((n + 1).toNat : ℤ)) ≫
          (CFT.Foundations.tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
            (n + 1).toNat).hom := by
  have hj : n.toNat + 1 = (n + 1).toNat := by omega
  have hnn : ((n.toNat : ℤ)) = n := Int.toNat_of_nonneg (by omega)
  set SW := S.map (Rep.quotientToInvariantsFunctor (k := ℤ) (W : Subgroup G)) with hSWdef
  -- Restate in the canonical layer-SES (`SW`) form (definitionally equal), then apply
  -- the finite-group Tate↔ordinary connecting-map bridge on `G/W`.
  show eqToHom (by rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ n by omega)] :
        tateCohomology SW.X₃ n =
          tateCohomology SW.X₃ (n.toNat : ℤ)) ≫
      (CFT.Foundations.tateCohomologyIsoGroupCohomology SW.X₃ n.toNat).hom ≫
        groupCohomology.δ hSWe n.toNat (n + 1).toNat (by omega) =
      TateCohomology.δ hSWe n ≫
        eqToHom (by rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ n + 1 by omega)] :
            tateCohomology SW.X₁ (n + 1) =
              tateCohomology SW.X₁ ((n + 1).toNat : ℤ)) ≫
          (CFT.Foundations.tateCohomologyIsoGroupCohomology SW.X₁ (n + 1).toNat).hom
  rw [groupCohomologyδ_index_transport hSWe n.toNat (n + 1).toNat hj]
  have hbridge := CFT.Foundations.tateδ_comp_isoGroupCohomology hSWe n.toNat
  rw [reassoc_of% hbridge]
  rw [reassoc_of% (tateδ_eqToHom_congr hSWe hnn.symm)]
  rw [isoGroupCohomology_hom_eqToHom_congr SW.X₁ hj]
  simp only [eqToHom_trans_assoc]

set_option maxHeartbeats 800000 in
-- `maxHeartbeats 800000` + `respectTransparency false`: mirrors the neg/pos template
-- `profiniteLayerCup_delta_both`.  The eventual proof composes `reassoc_of%` rewrites
-- over the giant `Rep.quotientToInvariants`/layer-SES morphism types (comparison-iso `Ĥ = H` casts,
-- the finite-layer-connecting defeq bridge, and the braiding-naturality steps for the
-- swapped pairings), whose per-step `isDefEq` exceeds the default budget; no transport-API
-- route applies (the bridge straddles the finite-layer defeq boundary).
set_option backward.isDefEq.respectTransparency false in
/-- **Single-layer finite two-sided Tate δ-Leibniz for `profiniteLayerCup`, pos/neg
regime** (`cup:delta-both-tate`(a), `2 ≤ m`, so `q = 2 - m ≤ 0`, `q - 1 = 1 - m ≤ -1`),
at one trivializing layer `W`.

The finite-layer (L2) bridge feeding the pos/neg regime combinator
`profiniteCup_delta_both_pos_neg` (`profinite-cup-9-1-4`).  This is the **mirror** of the
neg/pos bridge `profiniteLayerCup_delta_both`, with the roles of the positive and
negative connecting maps **swapped** between the two factors:

* δ on the `S` factor of the right cup is **positive** — the layer connecting map
  `finiteLayerConnectingNatTrans S … m` (ordinary `groupCohomology.δ`, degree `m`),
  the shape produced downstream by `tateProfiniteι_comp_δPos`;
* δ on the `T` factor of the left cup is **negative** — `TateCohomology.δ` of the layer SES at
  degree `q - 1 ≤ -1`, the shape produced downstream by `tateProfiniteδNeg_comp_π`.

Because both natural-order cups in this regime have a Tate (degree `≤ 0`) *second*
factor, neither is expressible in the Tate-first `profiniteLayerCup` form directly;
the finite cups here are therefore the **braided** cups `profiniteLayerCup T.Xⱼ S.Xₖ C
((β_ _ _).hom ≫ φ_·) …`, in Tate-first form — exactly what the swapped-cup
characterization `profiniteCupSwapped_graded_comm` (Basic.lean) produces when the
descent `profinite-cup-9-1-4` unfolds `cupRight`/`cupLeft`.

Proof route (deferred to `profinite-cup-9-1-4-1`): drive the sorry-free finite
two-sided `CFT.Cup.tateCup_delta_both` on the layer sequences with the SES roles
**swapped** vs the template (`SA := T`-layer carrying the negative factors, `SB :=
S`-layer; `p := q - 1`, `q_param := m`), which yields the Tate-first braided cups
automatically; the negative `T` factor is already `TateCohomology.δ`, the positive `S` factor
bridges ordinary → Tate via `finiteLayerConnecting_isoGroupCohomology`.  The sign is
the native driver sign `(-1)^{|q-1|} = (-1)^{m-1}`; the descent `profinite-cup-9-1-4`
reconciles this against its coupled `(-1)^{|m|}` using the two swapped-cup
graded-commutativity signs it introduces via `profiniteCupSwapped_graded_comm`. -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(a) (finite-layer two-sided δ-Leibniz, m ≥ 2)
-- UD-free port: the `S`-side layer SES `hSWe` is taken directly (no global `US`); the
-- `S`-side positive layer connecting factor is `groupCohomology.δ hSWe m.toNat (m+1).toNat`.
lemma profiniteLayerCup_delta_both_pos_neg_ses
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
    -- `hmreg : 1 ≤ m` (widened from `2 ≤ m`, exactly as `profiniteLayerCup_delta_both`
    -- was widened from `m ≤ -1` to `m ≤ 0`): the proof never uses `hmreg`, and every
    -- omega side-condition holds down to `m = 1` (`q = 1`, `q - 1 = 0` the seam), so
    -- the seam reduction `profiniteLayerCup_delta_both_pos_seam_ses` can consume it at `m = 1`.
    (m q : ℤ) (hmq : m + q = 2) (hmreg : 1 ≤ m)
    (W : OpenNormalSubgroup G) (hWT : W ≤ UT)
    (hSWe : (S.map (Rep.quotientToInvariantsFunctor (k := ℤ) (W : Subgroup G))).ShortExact) :
    (MonoidalCategory.tensorHom
          (TateCohomology.δ (layerShortExact T hT UT hT₁ hT₂ hT₃ W hWT) (q - 1))
          (𝟙 (groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m.toNat)) ≫
        profiniteLayerCup T.X₁ S.X₃ C ((β_ T.X₁ S.X₃).hom ≫ φ_left)
            ((q - 1) + 1) m (by omega) (by omega) W ≫
          eqToHom (congrArg
            (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
            (show ((q - 1) + 1) + m = m + q by ring)) :
        tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1) ⊗
            groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m.toNat ⟶
          groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (m + q).toNat)
      + ((-1 : ℤ) ^ (q - 1).natAbs) •
          (MonoidalCategory.tensorHom
              (𝟙 (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1)))
              (groupCohomology.δ hSWe m.toNat (m + 1).toNat (by omega)) ≫
            profiniteLayerCup T.X₃ S.X₁ C ((β_ T.X₃ S.X₁).hom ≫ φ_right)
                (q - 1) (m + 1) (by omega) (by omega) W ≫
              eqToHom (congrArg
                (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
                (show (q - 1) + (m + 1) = m + q by ring)) :
        tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1) ⊗
            groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m.toNat ⟶
          groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (m + q).toNat)
      = 0 := by
  haveI : NeZero m.toNat := ⟨by omega⟩
  haveI : NeZero (m + 1).toNat := ⟨by omega⟩
  haveI : NeZero (m + q).toNat := ⟨by omega⟩
  haveI : NeZero (((q - 1) + 1) + m).toNat := ⟨by omega⟩
  haveI : NeZero ((q - 1) + (m + 1)).toNat := ⟨by omega⟩
  haveI : (W : Subgroup G).Normal := W.isNormal'
  have hTWe := layerShortExact T hT UT hT₁ hT₂ hT₃ W hWT
  -- The finite-layer coefficient pairings for the SWAPPED driver (`SA := T`, `SB := S`),
  -- braided so the profinite descent's swapped cups appear in Tate-first form.
  -- Each square threads `braiding_naturality` to move the braid past the `S`/`T` maps so
  -- the original (unbraided) hypotheses `hann`/`hleft`/`hright` apply.
  have hann_fin :
      MonoidalCategory.tensorHom (fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G))
          (fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)) ≫
        (tensorCoeff T.X₂ S.X₂ (W : Subgroup G) ≫
          fixedRepMap (T.X₂ ⊗ S.X₂) C ((β_ T.X₂ S.X₂).hom ≫ φ) (W : Subgroup G)) = 0 := by
    have hargann' :
        MonoidalCategory.tensorHom T.f S.f ≫ ((β_ T.X₂ S.X₂).hom ≫ φ) = 0 := by
      rw [← Category.assoc, BraidedCategory.braiding_naturality, Category.assoc, hann,
        Limits.comp_zero]
    rw [← Category.assoc, tensorCoeff_naturality, Category.assoc, ← fixedRepMap_comp,
      hargann', fixedRepMap_zero, Limits.comp_zero]
  have hleft_fin :
      MonoidalCategory.tensorHom (𝟙 (Rep.quotientToInvariants T.X₂ (W : Subgroup G)))
          (fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)) ≫
        (tensorCoeff T.X₂ S.X₂ (W : Subgroup G) ≫
          fixedRepMap (T.X₂ ⊗ S.X₂) C ((β_ T.X₂ S.X₂).hom ≫ φ) (W : Subgroup G))
      = MonoidalCategory.tensorHom (fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G))
          (𝟙 (Rep.quotientToInvariants S.X₁ (W : Subgroup G))) ≫
        (tensorCoeff T.X₃ S.X₁ (W : Subgroup G) ≫
          fixedRepMap (T.X₃ ⊗ S.X₁) C ((β_ T.X₃ S.X₁).hom ≫ φ_right) (W : Subgroup G)) := by
    have hargleft :
        MonoidalCategory.tensorHom (𝟙 T.X₂) S.f ≫ ((β_ T.X₂ S.X₂).hom ≫ φ)
          = MonoidalCategory.tensorHom T.g (𝟙 S.X₁) ≫ ((β_ T.X₃ S.X₁).hom ≫ φ_right) := by
      rw [← Category.assoc, BraidedCategory.braiding_naturality, Category.assoc, hright,
        ← Category.assoc (MonoidalCategory.tensorHom T.g (𝟙 S.X₁)),
        BraidedCategory.braiding_naturality, Category.assoc]
    rw [show (𝟙 (Rep.quotientToInvariants T.X₂ (W : Subgroup G)))
          = fixedRepMap T.X₂ T.X₂ (𝟙 T.X₂) (W : Subgroup G) from (fixedRepMap_id _ _).symm,
      ← Category.assoc, tensorCoeff_naturality, Category.assoc, ← fixedRepMap_comp, hargleft,
      show (𝟙 (Rep.quotientToInvariants S.X₁ (W : Subgroup G)))
          = fixedRepMap S.X₁ S.X₁ (𝟙 S.X₁) (W : Subgroup G) from (fixedRepMap_id _ _).symm,
      fixedRepMap_comp, ← Category.assoc, ← tensorCoeff_naturality, Category.assoc]
  have hright_fin :
      MonoidalCategory.tensorHom (fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G))
          (𝟙 (Rep.quotientToInvariants S.X₂ (W : Subgroup G))) ≫
        (tensorCoeff T.X₂ S.X₂ (W : Subgroup G) ≫
          fixedRepMap (T.X₂ ⊗ S.X₂) C ((β_ T.X₂ S.X₂).hom ≫ φ) (W : Subgroup G))
      = MonoidalCategory.tensorHom (𝟙 (Rep.quotientToInvariants T.X₁ (W : Subgroup G)))
          (fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G)) ≫
        (tensorCoeff T.X₁ S.X₃ (W : Subgroup G) ≫
          fixedRepMap (T.X₁ ⊗ S.X₃) C ((β_ T.X₁ S.X₃).hom ≫ φ_left) (W : Subgroup G)) := by
    have hargright :
        MonoidalCategory.tensorHom T.f (𝟙 S.X₂) ≫ ((β_ T.X₂ S.X₂).hom ≫ φ)
          = MonoidalCategory.tensorHom (𝟙 T.X₁) S.g ≫ ((β_ T.X₁ S.X₃).hom ≫ φ_left) := by
      rw [← Category.assoc, BraidedCategory.braiding_naturality, Category.assoc, hleft,
        ← Category.assoc (MonoidalCategory.tensorHom (𝟙 T.X₁) S.g),
        BraidedCategory.braiding_naturality, Category.assoc]
    rw [show (𝟙 (Rep.quotientToInvariants S.X₂ (W : Subgroup G)))
          = fixedRepMap S.X₂ S.X₂ (𝟙 S.X₂) (W : Subgroup G) from (fixedRepMap_id _ _).symm,
      ← Category.assoc, tensorCoeff_naturality, Category.assoc, ← fixedRepMap_comp, hargright,
      show (𝟙 (Rep.quotientToInvariants T.X₁ (W : Subgroup G)))
          = fixedRepMap T.X₁ T.X₁ (𝟙 T.X₁) (W : Subgroup G) from (fixedRepMap_id _ _).symm,
      fixedRepMap_comp, ← Category.assoc, ← tensorCoeff_naturality, Category.assoc]
  -- The sorry-free finite two-sided δ-Leibniz on `G/W`, driven with the SES roles
  -- SWAPPED (`SA := T`-layer carrying the negative factors, `SB := S`-layer;
  -- `p := q - 1`, `q_param := m`), yielding the braided Tate-first cups automatically.
  have key := CFT.Cup.tateCup_delta_both hTWe hSWe (Rep.quotientToInvariants C (W : Subgroup G))
    (tensorCoeff T.X₂ S.X₂ (W : Subgroup G) ≫
      fixedRepMap (T.X₂ ⊗ S.X₂) C ((β_ T.X₂ S.X₂).hom ≫ φ) (W : Subgroup G))
    (tensorCoeff T.X₃ S.X₁ (W : Subgroup G) ≫
      fixedRepMap (T.X₃ ⊗ S.X₁) C ((β_ T.X₃ S.X₁).hom ≫ φ_right) (W : Subgroup G))
    (tensorCoeff T.X₁ S.X₃ (W : Subgroup G) ≫
      fixedRepMap (T.X₁ ⊗ S.X₃) C ((β_ T.X₁ S.X₃).hom ≫ φ_left) (W : Subgroup G))
    hann_fin hleft_fin hright_fin (q - 1) m
  -- Pre/post-composition bridging the profinite-layer shape to the finite `key`:
  -- `preS` converts the shared `S.X₃` input factor (positive, `H = Ĥ`); `postC`
  -- converts the `C` output factor and reconciles the degree cast.
  set preS := MonoidalCategory.tensorHom
      (𝟙 (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1)))
      ((CFT.Foundations.tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
            m.toNat).inv ≫
        eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)))
          (Int.toNat_of_nonneg (show (0 : ℤ) ≤ m by omega)))) with hpreS
  set postC := eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
        (show (q - 1) + (m + 1) = ((m + q).toNat : ℤ) by
          rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ m + q by omega)]; ring)) ≫
      (CFT.Foundations.tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (W : Subgroup G))
        (m + q).toNat).hom with hpostC
  have hgoal1 :
      MonoidalCategory.tensorHom
          (TateCohomology.δ (layerShortExact T hT UT hT₁ hT₂ hT₃ W hWT) (q - 1))
          (𝟙 (groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m.toNat)) ≫
        profiniteLayerCup T.X₁ S.X₃ C ((β_ T.X₁ S.X₃).hom ≫ φ_left)
            ((q - 1) + 1) m (by omega) (by omega) W ≫
          eqToHom (congrArg
            (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
            (show ((q - 1) + 1) + m = m + q by ring))
      = preS ≫
          (MonoidalCategory.tensorHom
              (TateCohomology.δ hTWe (q - 1))
              (𝟙 (tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m)) ≫
            tateCup (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
                (Rep.quotientToInvariants C (W : Subgroup G))
                (tensorCoeff T.X₁ S.X₃ (W : Subgroup G) ≫
                  fixedRepMap (T.X₁ ⊗ S.X₃) C ((β_ T.X₁ S.X₃).hom ≫ φ_left) (W : Subgroup G))
                ((q - 1) + 1) m ≫
              eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
                (show ((q - 1) + 1) + m = (q - 1) + (m + 1) by ring))) ≫
          postC := by
    have ePLC :
        profiniteLayerCup T.X₁ S.X₃ C ((β_ T.X₁ S.X₃).hom ≫ φ_left)
            ((q - 1) + 1) m (by omega) (by omega) W =
        MonoidalCategory.tensorHom
            (𝟙 (tateCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) ((q - 1) + 1)))
            ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
                m.toNat).inv ≫
              eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m)])) ≫
          tateCup (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
              (Rep.quotientToInvariants C (W : Subgroup G))
              (tensorCoeff T.X₁ S.X₃ (W : Subgroup G) ≫
                fixedRepMap (T.X₁ ⊗ S.X₃) C ((β_ T.X₁ S.X₃).hom ≫ φ_left) (W : Subgroup G))
              ((q - 1) + 1) m ≫
            eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ ((q - 1) + 1) + m)]) ≫
              (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                (((q - 1) + 1) + m).toNat).hom :=
      rfl
    rw [ePLC, hpreS, hpostC]
    simp only [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
    simp only [Category.assoc]
    congr 1
    congr 1
    rw [show eqToHom (congrArg
              (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
              (show ((q - 1) + 1) + m = m + q by ring))
          = eqToHom (congrArg (groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
              (show (((q - 1) + 1) + m).toNat = (m + q).toNat by omega)) from rfl,
      isoGroupCohomology_hom_eqToHom_congr (Rep.quotientToInvariants C (W : Subgroup G))
        (show (((q - 1) + 1) + m).toNat = (m + q).toNat by omega)]
    simp only [eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Category.comp_id, Category.assoc]
  have hgoal2 :
      MonoidalCategory.tensorHom
          (𝟙 (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1)))
          (groupCohomology.δ hSWe m.toNat (m + 1).toNat (by omega)) ≫
        profiniteLayerCup T.X₃ S.X₁ C ((β_ T.X₃ S.X₁).hom ≫ φ_right)
            (q - 1) (m + 1) (by omega) (by omega) W ≫
          eqToHom (congrArg
            (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
            (show (q - 1) + (m + 1) = m + q by ring))
      = preS ≫
          (MonoidalCategory.tensorHom
              (𝟙 (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1)))
              (TateCohomology.δ hSWe m) ≫
            tateCup (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
                (Rep.quotientToInvariants C (W : Subgroup G))
                (tensorCoeff T.X₃ S.X₁ (W : Subgroup G) ≫
                  fixedRepMap (T.X₃ ⊗ S.X₁) C ((β_ T.X₃ S.X₁).hom ≫ φ_right) (W : Subgroup G))
                (q - 1) (m + 1)) ≫
          postC := by
    have ePLC :
        profiniteLayerCup T.X₃ S.X₁ C ((β_ T.X₃ S.X₁).hom ≫ φ_right)
            (q - 1) (m + 1) (by omega) (by omega) W =
        MonoidalCategory.tensorHom
            (𝟙 (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1)))
            ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
                (m + 1).toNat).inv ≫
              eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m + 1)])) ≫
          tateCup (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
              (Rep.quotientToInvariants C (W : Subgroup G))
              (tensorCoeff T.X₃ S.X₁ (W : Subgroup G) ≫
                fixedRepMap (T.X₃ ⊗ S.X₁) C ((β_ T.X₃ S.X₁).hom ≫ φ_right) (W : Subgroup G))
              (q - 1) (m + 1) ≫
            eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ (q - 1) + (m + 1))]) ≫
              (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                ((q - 1) + (m + 1)).toNat).hom :=
      rfl
    have brS := finiteLayerConnecting_isoGroupCohomology_ses S W hSWe m
      (by omega : (1 : ℤ) ≤ m)
    have appS_eq :
        groupCohomology.δ hSWe m.toNat (m + 1).toNat (by omega)
          = (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m.toNat).inv ≫
              eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)))
                (Int.toNat_of_nonneg (show (0 : ℤ) ≤ m by omega))) ≫
                TateCohomology.δ hSWe m ≫
                  eqToHom (show tateCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
                        (m + 1)
                      = tateCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
                          (((m + 1).toNat : ℤ)) by
                    rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ m + 1 by omega)]) ≫
                    (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
                      (m + 1).toNat).hom := by
      rw [Iso.eq_inv_comp, ← brS]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    rw [ePLC, hpreS, hpostC, appS_eq]
    simp only [MonoidalCategory.id_tensorHom]
    simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    simp only [Iso.hom_inv_id, Iso.hom_inv_id_assoc, eqToHom_trans, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, Category.comp_id]
    -- Reconcile the `C`-side comparison iso label `((q-1)+(m+1)).toNat` vs `(m+q).toNat`.
    rw [show eqToHom (congrArg
              (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
              (show (q - 1) + (m + 1) = m + q by ring))
          = eqToHom (congrArg (groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
              (show ((q - 1) + (m + 1)).toNat = (m + q).toNat by omega)) from rfl,
      isoGroupCohomology_hom_eqToHom_congr (Rep.quotientToInvariants C (W : Subgroup G))
        (show ((q - 1) + (m + 1)).toNat = (m + q).toNat by omega)]
    simp only [eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Category.comp_id, Category.assoc]
  -- Transport `key` through the pre/post-composition and assemble.
  have keyPC := congrArg (fun f => preS ≫ f ≫ postC) key
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
    Limits.comp_zero, Limits.zero_comp] at keyPC
  rw [hgoal1, hgoal2]
  rw [← Linear.comp_smul, ← Linear.smul_comp]
  convert keyPC using 2
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rfl
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_smul, LinearMap.comp_apply, LinearMap.smul_apply]
    congr 1
    exact (int_smul_eq_zsmul _ _ _).symm
set_option maxHeartbeats 400000 in
-- `respectTransparency false`: the finite-layer defeq bridge to
-- `profiniteLayerCup_delta_both_pos_neg` (the `Ĥ = H` comparison-iso cancellation on the
-- seam `T` factor) exceeds the default `isDefEq` budget on the giant `Rep.quotientToInvariants`/layer-SES
-- morphism types, exactly as in the mirror `profiniteLayerCup_delta_both_seam_pos`.
-- No transport-API route applies (finite-layer defeq boundary).
set_option backward.isDefEq.respectTransparency false in
/-- **Single-layer finite two-sided Tate δ-Leibniz for `profiniteLayerCup`, pos/seam
regime** (`cup:delta-both-tate`(a), `Ĥ⁰ → H¹` seam on the `T` factor, `m = 1`, so `q = 1`),
at one trivializing layer `W`.

The finite-layer (L2) bridge feeding the `m = 1` seam combinator
`profiniteCup_delta_both_pos_seam` (`profinite-cup-9-1-3`).  It is the **mirror** of the
`m = 0` seam bridge `profiniteLayerCup_delta_both_seam_pos` with the roles of `S` and `T`
swapped, in the braided Tate-first form of the pos/neg template
`profiniteLayerCup_delta_both_pos_neg`:

* the `S` factor of the right cup carries the **positive** layer connecting map
  `finiteLayerConnectingNatTrans S … m` at degree `m = 1` (shape of
  `tateProfiniteι_comp_δPos`), kept in ordinary form as in the template;
* the `T` factor of the left cup carries the degree-`0` **seam** connecting map
  `TateCohomology.δ (layer T) (q-1) : Ĥ⁰(T.X₃) ⟶ Ĥ¹(T.X₁)` — but, unlike the template whose left cup
  keeps that factor in *Tate* form — here it is post-composed with the comparison
  isomorphism `(Ĥ¹ ≅ H¹).hom` so the factor lands in ordinary `groupCohomology`, exactly
  the shape the profinite seam peel `tateProfiniteδSeam_peel` (`profinite-cup-9-1-5`)
  produces on the `T` factor.  Accordingly the left cup is the **both-positive**
  braided finite-layer cup `profiniteLayerCupPos T.X₁ S.X₃ C ((β_ _ _).hom ≫ φ_left)`
  (bidegree `((q-1)+1, m) = (1, 1)`), while the right cup stays the Tate-first braided
  `profiniteLayerCup T.X₃ S.X₁ C ((β_ _ _).hom ≫ φ_right)` (bidegree `(q-1, m+1) = (0, 2)`).

Proved by reduction to `profiniteLayerCup_delta_both_pos_neg` (`1 ≤ m` regime, widened
from `2 ≤ m` precisely for this reduction): the extra `(Ĥ¹ ≅ H¹).hom` on the seam `T`
factor cancels against the `(Ĥ¹ ≅ H¹).inv` inside `profiniteLayerCupPos`, collapsing the
left cup back to the template's Tate-first `profiniteLayerCup`; the right summands are
literally identical. -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(a) (finite-layer two-sided δ-Leibniz, m = 1 seam)
-- UD-free port: the `S`-side layer SES `hSWe` is taken directly (no global `US`); the
-- `S`-side positive layer connecting factor is `groupCohomology.δ hSWe m.toNat (m+1).toNat`.
lemma profiniteLayerCup_delta_both_pos_seam_ses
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
    -- `NeZero ((q-1)+1).toNat` is required for *signature* elaboration: the
    -- `tateCohomologyIsoGroupCohomology ... ((q-1)+1).toNat` iso appearing in the
    -- statement type needs the instance, so it cannot be moved to a body `haveI`.
    (m q : ℤ) (hmq : m + q = 2) (hmreg : m = 1) [NeZero ((q - 1) + 1).toNat]
    (W : OpenNormalSubgroup G) (hWT : W ≤ UT)
    (hSWe : (S.map (Rep.quotientToInvariantsFunctor (k := ℤ) (W : Subgroup G))).ShortExact) :
    (MonoidalCategory.tensorHom
          (TateCohomology.δ (layerShortExact T hT UT hT₁ hT₂ hT₃ W hWT) (q - 1) ≫
            eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)))
              (show ((q - 1) + 1) = ((((q - 1) + 1).toNat) : ℤ) by
                rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ (q - 1) + 1)])) ≫
            (CFT.Foundations.tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
              ((q - 1) + 1).toNat).hom)
          (𝟙 (groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m.toNat)) ≫
        profiniteLayerCupPos T.X₁ S.X₃ C ((β_ T.X₁ S.X₃).hom ≫ φ_left)
            ((q - 1) + 1) m (by omega) (by omega) W ≫
          eqToHom (congrArg
            (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
            (show ((q - 1) + 1) + m = m + q by ring)) :
        tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1) ⊗
            groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m.toNat ⟶
          groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (m + q).toNat)
      + ((-1 : ℤ) ^ (q - 1).natAbs) •
          (MonoidalCategory.tensorHom
              (𝟙 (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1)))
              (groupCohomology.δ hSWe m.toNat (m + 1).toNat (by omega)) ≫
            profiniteLayerCup T.X₃ S.X₁ C ((β_ T.X₃ S.X₁).hom ≫ φ_right)
                (q - 1) (m + 1) (by omega) (by omega) W ≫
              eqToHom (congrArg
                (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
                (show (q - 1) + (m + 1) = m + q by ring)) :
        tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1) ⊗
            groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m.toNat ⟶
          groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (m + q).toNat)
      = 0 := by
  haveI : NeZero ((q - 1) + 1).toNat := ⟨by omega⟩
  -- The seam factor's trailing `(Ĥ¹ ≅ H¹).hom` cancels the `(Ĥ¹ ≅ H¹).inv` inside
  -- `profiniteLayerCupPos`, collapsing the left cup to the pos/neg template shape.
  have key := profiniteLayerCup_delta_both_pos_neg_ses S T hT C φ φ_right φ_left hann hleft hright
    UT hT₁ hT₂ hT₃ m q hmq (by omega) W hWT hSWe
  -- The two second summands are literally identical; reduce to matching the first.
  refine Eq.trans ?_ key
  congr 1
  -- First summand: unfold `profiniteLayerCupPos`, fold the two leading `tensorHom`s, and
  -- cancel the comparison-iso round trip and its degree casts on the seam `T` factor.
  simp only [profiniteLayerCupPos]
  simp only [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id]
  simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, eqToHom_trans,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
end CompatLayerDeltaBothPosLC

end CFT.ProfiniteCup
