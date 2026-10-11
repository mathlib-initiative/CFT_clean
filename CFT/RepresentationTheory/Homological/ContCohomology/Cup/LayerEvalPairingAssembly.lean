/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerEvalPairingBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerEvalPairingBridgeTorsionDelta

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupCohomologyDelta


/-!
# Part 10/5/3/3/3: assembly of the two finite `profiniteLayerCup` evaluation terms

This module delivers the named lemma of `profinite-cup-10-5-3-3-3` (the final
sub-step of the finite per-layer two-cup identity `profinite-cup-10-5-3-3`,
blueprint.tex `prop:profinite-cup-compat` (ii), LAYER route; consumed by
`profinite-cup-10-5-3-4`).

For the profinite short exact `SA` (mapped terms `X₁, X₂` finitely generated
`ℤ`-free, kernel end `X₃` possibly torsion), a target `C` with divisible per-layer
universal norms, `m ≤ -1`, `m + q = 2`, and an open normal `V` fixing `X₁, X₂`,
the two finite-layer evaluation cups produced by the peels
`profinite-cup-10-5-3-1/2` sum to `0` in `groupCohomology (Rep.quotientToInvariants C V) 2`.

## Route

The two `profiniteLayerCup` terms are translated to block-10-5-2's finite `tateCup`
form by the two single-term bridges:

* **term2** (second factor `M = SA.X₁`, free): the free-side
  `profiniteLayerCup_evalPairing_bridge` (`profinite-cup-10-5-3-3-2`).
* **term1** (kernel end `A'' = SA.X₃`, possibly torsion): the torsion-side
  `profiniteLayerCup_evalPairing_bridge_torsion_delta`
  (`profinite-cup-10-5-3-3-3-1-2`), stated at the `unSurjColumnδFlex'` connecting-map
  input level, with an extra `map cruxHom.τ₃` prefactor (the `jHom_{X₁}` free-leg
  carrier bridge that relocates the layer class from `cruxLeft.X₃` onto
  block-10-5-2's dual-column kernel end `cruxRight.X₃`).

After the two rewrites, both terms are evaluations of the two summands of
`groupCohomology.tateCup_layerUniversalNorms_delta_both_eval_pushC` (block 10-5-2, at the
finite layer SES `SA_V`, with `p := m`, `q := q - 1`) at the **shared** first
factor `ŷ₀ = (map cruxHom.τ₃).hom ahat`, whose LHS `M₁ + (-1)^m • M₂ = 0`.  The
residual reconciliation of the second-factor group-`δ` against the `isoGC`-conjugated
Tate `δ` (`tateδ_comp_isoGroupCohomology`), the sign, and the degree `eqToHom`s is
isolated as `profinite-cup-10-5-3-3-3-3`.

blueprint.tex prop:profinite-cup-compat (ii), cup:delta-both-tate (b),
rem:profinite-cup-fingen
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open TateCohomology (homRep)
open ClassFieldTheory

namespace ContinuousCohomology

-- `Fintype` out of `[Finite]`: `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` supplies the same `Fintype.ofFinite` datum (idiom of
-- `CFT/ProfiniteCup/CompatDeflLayerBothProfinite.lean`).
noncomputable local instance instFintypeOfFiniteLEPA (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

-- Route P (p15-finite-refactor-7): hypothesis binder [Fintype _] -> [Finite _];
-- enumerations required by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).


/-- Index transport for the ordinary connecting map (local copy). -/
private lemma gcδ_idx' {H : Type} [Group H] {T : ShortComplex (Rep ℤ H)}
    (hT : T.ShortExact) (a b : ℕ) (hj : a + 1 = b) :
    groupCohomology.δ hT a b hj =
      groupCohomology.δ hT a (a + 1) rfl ≫
        eqToHom (congrArg (groupCohomology T.X₁) hj) := by
  subst hj; simp

/-- Degree-cast naturality of `TateCohomology.δ` (local copy). -/
private lemma tateδ_cast' {H : Type} [Group H] [Finite H] {T : ShortComplex (Rep ℤ H)}
    (hT : T.ShortExact) {a b : ℤ} (hab : a = b) :
    eqToHom (congrArg (tateCohomology T.X₃) hab) ≫
        TateCohomology.δ hT b =
      TateCohomology.δ hT a ≫
        eqToHom (congrArg (tateCohomology T.X₁)
          (show a + 1 = b + 1 by rw [hab])) := by
  subst hab; simp

/-- Degree-cast naturality of the comparison iso `Ĥⁿ ≅ Hⁿ` (local copy). -/
private lemma isoGC_cast' {H : Type} [Group H] [Finite H] (A : Rep ℤ H)
    {a b : ℕ} (hab : a = b) [NeZero a] [NeZero b] :
    (TateCohomology.tateCohomologyIsoGroupCohomology A a).hom ≫
        eqToHom (congrArg (groupCohomology A) hab) =
      eqToHom (congrArg (fun j : ℕ => tateCohomology A (j : ℤ)) hab) ≫
        (TateCohomology.tateCohomologyIsoGroupCohomology A b).hom := by
  subst hab; simp

/-- **Second-slot fold** of the free summand (extracted from
`profiniteLayerCup_evalDelta_two_term_sum_eq_zero`, PORT_STANDARD rule 7).  For a short
exact `T` over a finite group, the group `δ` in the second slot of a Tate cup, conjugated by
the comparison isos `Ĥⁿ ≅ Hⁿ`, is the isoGC-adapted Tate `δ` followed by the
`(q - 1) + 1 = q` degree cast, which the cup absorbs into the trailing degree casts. -/
-- Length (~43 lines): necessary. Two named sub-identities (`hSlot`: the group/Tate `δ`
-- comparison through `tateδ_comp_isoGroupCohomology` and the local degree-cast lemmas; `htail`:
-- `groupCohomology.tateCup_degCast_right`) and a four-line whisker assembly. Not circular: it
-- uses only the private cast lemmas above and landed API.
private lemma tateCup_groupδ_slot_fold {H : Type} [Group H] [Finite H]
    {T : ShortComplex (Rep ℤ H)} (hT : T.ShortExact) (X Z : Rep ℤ H) (φ : X ⊗ T.X₁ ⟶ Z)
    (m q : ℤ) (hq : 1 ≤ q) (hmq : 0 ≤ m + q)
    [NeZero (q - 1).toNat] [NeZero q.toNat] [NeZero (m + q).toNat] :
    MonoidalCategory.tensorHom (𝟙 (tateCohomology X m))
        (groupCohomology.δ hT (q - 1).toNat q.toNat (by omega))
      ≫ MonoidalCategory.tensorHom (𝟙 _)
          ((TateCohomology.tateCohomologyIsoGroupCohomology T.X₁ q.toNat).inv ≫
            eqToHom (congrArg (tateCohomology T.X₁) (Int.toNat_of_nonneg (by omega))))
      ≫ groupCohomology.tateCup X T.X₁ Z φ m q
      ≫ eqToHom (congrArg (tateCohomology Z) (Int.toNat_of_nonneg hmq).symm)
      ≫ (TateCohomology.tateCohomologyIsoGroupCohomology Z (m + q).toNat).hom
    = MonoidalCategory.tensorHom (𝟙 _)
          ((TateCohomology.tateCohomologyIsoGroupCohomology T.X₃ (q - 1).toNat).inv ≫
            eqToHom (congrArg (tateCohomology T.X₃) (Int.toNat_of_nonneg (by omega))))
      ≫ MonoidalCategory.tensorHom (𝟙 _) (TateCohomology.δ hT (q - 1))
      ≫ groupCohomology.tateCup X T.X₁ Z φ m ((q - 1) + 1)
      ≫ eqToHom (congrArg (tateCohomology Z)
          (show m + (q - 1 + 1) = ((m + q).toNat : ℤ) by omega))
      ≫ (TateCohomology.tateCohomologyIsoGroupCohomology Z (m + q).toNat).hom := by
  have he : (q - 1) + 1 = q := by omega
  have hnn : ((q - 1).toNat : ℤ) = q - 1 := Int.toNat_of_nonneg (by omega)
  have hj : (q - 1).toNat + 1 = q.toNat := by omega
  -- Group `δ` conjugated by `isoGC` on the target = `isoGC`-adapted Tate `δ` on the source,
  -- up to the `(q - 1) + 1 = q` degree cast.
  have hSlot : groupCohomology.δ hT (q - 1).toNat q.toNat hj ≫
        (TateCohomology.tateCohomologyIsoGroupCohomology T.X₁ q.toNat).inv ≫
          eqToHom (congrArg (tateCohomology T.X₁) (Int.toNat_of_nonneg (by omega)))
      = (TateCohomology.tateCohomologyIsoGroupCohomology T.X₃ (q - 1).toNat).inv ≫
          eqToHom (congrArg (tateCohomology T.X₃) hnn) ≫
          TateCohomology.δ hT (q - 1) ≫ groupCohomology.tateDegCast T.X₁ he := by
    rw [Iso.eq_inv_comp, gcδ_idx' hT (q - 1).toNat q.toNat hj]
    simp only [Category.assoc]
    rw [reassoc_of% (TateCohomology.tateδ_comp_isoGroupCohomology hT (q - 1).toNat),
      reassoc_of% (isoGC_cast' _ hj)]
    simp only [Iso.hom_inv_id_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    rw [reassoc_of% (tateδ_cast' hT hnn)]
    simp only [groupCohomology.tateDegCast, eqToHom_trans]
  -- The degree cast crosses the cup's second slot and fuses with the trailing casts.
  have htail : MonoidalCategory.tensorHom (𝟙 (tateCohomology X m))
        (groupCohomology.tateDegCast T.X₁ he) ≫
        groupCohomology.tateCup X T.X₁ Z φ m q ≫
          eqToHom (congrArg (tateCohomology Z) (Int.toNat_of_nonneg hmq).symm) ≫
          (TateCohomology.tateCohomologyIsoGroupCohomology Z (m + q).toNat).hom
      = groupCohomology.tateCup X T.X₁ Z φ m ((q - 1) + 1) ≫
          eqToHom (congrArg (tateCohomology Z)
            (show m + (q - 1 + 1) = ((m + q).toNat : ℤ) by omega)) ≫
          (TateCohomology.tateCohomologyIsoGroupCohomology Z (m + q).toNat).hom := by
    rw [← Category.assoc (MonoidalCategory.tensorHom _ _),
      groupCohomology.tateCup_degCast_right X T.X₁ Z φ m he]
    simp only [groupCohomology.tateDegCast, Category.assoc, eqToHom_trans_assoc]
  simp only [MonoidalCategory.id_tensorHom] at htail ⊢
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hSlot]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at htail ⊢
  rw [htail]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable {SA : ShortComplex (Rep ℤ G)} {C : Rep ℤ G} {V : OpenNormalSubgroup G}
  (hVfix1 : ∀ (m : ↑SA.X₁) (g : (V.toSubgroup : Subgroup G)), SA.X₁.ρ g m = m)
  (hVfix2 : ∀ (m : ↑SA.X₂) (g : (V.toSubgroup : Subgroup G)), SA.X₂.ρ g m = m)
  [Module.Finite ℤ SA.X₁] [Module.Free ℤ SA.X₁]
  [Module.Finite ℤ SA.X₂] [Module.Free ℤ SA.X₂]
  [Module.Finite ℤ SA.X₃]

-- BUMP (bump-final-green-16): the `show … from by simp only` recast and `rw [← key]` no longer
-- unify across the `tateCohomologyFunctor.obj ≡ tateCohomology` / degree-`eqToHom` seams
-- (BUMP.md A.1, translation 5).
set_option backward.isDefEq.respectTransparency.types false in
omit [TotallyDisconnectedSpace G] in
/-- **Assembly of the two `profiniteLayerCup` finite evaluation terms**
(`profinite-cup-10-5-3-3-3`, the deliverable of `profinite-cup-10-5-3-3`).

For the profinite short exact `SA` with free mapped terms `X₁, X₂` and possibly
torsion kernel end `X₃`, `C` with divisible per-layer universal norms, `m ≤ -1`,
`m + q = 2`, and an open normal `V` fixing `X₁, X₂`, the two finite-layer
evaluation cups — term1 read through the dual-over-`C` universal-norm column
connecting map `unSurjColumnδFlex'` + residual inclusion (its first factor
`ahat ∈ Ĥ^m(cruxLeft.X₃)`), and term2 read through the free carrier bridge
`jHom_{X₁}` applied to `(map cruxHom.τ₃) ahat`, with second factor the layer
connecting map `δα_V` — sum to `0` in
`groupCohomology (Rep.quotientToInvariants C V) (m+q).toNat = H²(G ⧸ V, C^V)`, up to the degree
`eqToHom` `(m+1)+(q-1) = m+q` on term1.

This is the element-level combine of the two single-term bridges
(`profinite-cup-10-5-3-3-2`, `profinite-cup-10-5-3-3-3-1-2`) with block 10-5-2
(`groupCohomology.tateCup_layerUniversalNorms_delta_both_eval_pushC`, `p := m`,
`q := q - 1`, LHS `= 0`). -/
-- blueprint.tex prop:profinite-cup-compat (ii) (finite per-layer two-cup identity, LAYER route)
-- blueprint.tex cup:delta-both-tate (b) (block-10-5-2 two-sided δ-cup identity)
-- blueprint.tex rem:profinite-cup-fingen (first-factor carrier re-reading; free/torsion split)
-- Length (~175 lines; 375 at `port-source`). Extraction done: the free summand's second-slot
-- reconciliation (`hSlot`/`htail`/`hfin`, ~155 lines in the source) is the generic
-- `tateCup_groupδ_slot_fold` above (any finite group, any short exact `T`, any pairing), and the
-- source's inline `hiso_nat` was a duplicate of `isoGC_cast'`, now reused. What remains is
-- intrinsic to this statement: the two bridge applications (`hb1`/`hb2`, with the `rfl` recast of
-- term 2 into the `⊗ₘ 𝟙` composite the free bridge rewrites), the block-10-5-2 vanishing `hpush`
-- pushed through the `ℤ`-linear comparison `Φ`, and the dualiser-slot reconciliation `hmor`,
-- whose morphism identity is stated in the `cruxRight`/`cruxHom` presentation and is consumed
-- only here. Most of the remaining lines are the restated objects of those identities, not
-- steps. Not circular (the bridges and `hpush` are landed lemmas of earlier modules); no
-- construction problem identified beyond the declared seam (see `dashboard/annotations.json`).
theorem profiniteLayerCup_evalDelta_two_term_sum_eq_zero
    (hSD : groupCohomology.DualLeftExact SA C)
    (hV : UNNormImageSurjAt (groupCohomology.dualSC SA C).X₂
      (groupCohomology.dualSC SA C).X₃ (groupCohomology.dualSC SA C).g V)
    (hSA_V : (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
      (V.toSubgroup : Subgroup G))).ShortExact)
    (hdiv : LayerUniversalNormsDivisible C)
    (m q : ℤ) (hmq : m + q = 2) (hm : m ≤ -1)
    (ahat : tateCohomology
      ((unUnivNormFamily (groupCohomology.dualSC SA C).X₃).residualRep V) m)
    (α_V : groupCohomology (Rep.quotientToInvariants SA.X₃ V.toSubgroup) (q - 1).toNat) :
    (eqToHom (show groupCohomology (Rep.quotientToInvariants C V.toSubgroup)
        ((m + 1) + (q - 1)).toNat
          = groupCohomology (Rep.quotientToInvariants C V.toSubgroup) (m + q).toNat from by
          rw [show (m + 1) + (q - 1) = m + q from by ring]))
        ((profiniteLayerCup (groupCohomology.dualSC SA C).X₁ SA.X₃ C
            (groupCohomology.evalPairing SA.X₃ C)
            (m + 1) (q - 1) (by omega) (by omega) V)
          ((unSurjColumnδFlex' (groupCohomology.dualSC SA C).X₁
                (groupCohomology.dualSC SA C).X₂ (groupCohomology.dualSC SA C).X₃
                (groupCohomology.dualSC SA C).f (groupCohomology.dualSC SA C).g
                (groupCohomology.dualSC SA C).zero
                (hSD.exact)
                ((Rep.mono_iff_injective _).1 hSD.mono_f) V hV m
              ≫ (tateCohomologyFunctor (m + 1)).map
                  ((flexibleFamilyResidual (groupCohomology.dualSC SA C).X₁
                      (groupCohomology.dualSC SA C).X₂
                      (groupCohomology.dualSC SA C).X₃ (groupCohomology.dualSC SA C).f
                      (groupCohomology.dualSC SA C).g
                      (groupCohomology.dualSC SA C).zero (hSD.exact)
                      ((Rep.mono_iff_injective _).1 hSD.mono_f)).inclusion V)) ahat
            ⊗ₜ[ℤ] α_V))
      + ((-1 : ℤ) ^ m.natAbs) •
          (profiniteLayerCup (homRep SA.X₁ C) SA.X₁ C (groupCohomology.evalPairing SA.X₁ C)
              m q (by omega) (by omega) V)
            (((tateCohomologyFunctor m).map
                  ((layerHomFixedRepIso SA.X₁ C V hVfix1).hom ≫
                    layerUniversalNormsSubtype (homRep SA.X₁ C) V))
                (((tateCohomologyFunctor m).map
                    (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₃) ahat)
              ⊗ₜ[ℤ] (groupCohomology.δ hSA_V (q - 1).toNat q.toNat (by omega)) α_V)
      = 0 := by
  have : NeZero (q - 1).toNat := ⟨by omega⟩
  have : NeZero q.toNat := ⟨by omega⟩
  have : NeZero (m + q).toNat := ⟨by omega⟩
  have : NeZero ((m + 1) + (q - 1)).toNat := ⟨by omega⟩
  -- Translate term1 (torsion end) to block-10-5-2's first summand via the
  -- torsion-side bridge (`profinite-cup-10-5-3-3-3-1-2`), at `n := m`, `m := q - 1`.
  have hb1 := profiniteLayerCup_evalPairing_bridge_torsion_delta hVfix1 hVfix2 hSD hV hSA_V hdiv
    m (q - 1) (by omega) (by omega)
  have e1 := ConcreteCategory.congr_hom hb1 (ahat ⊗ₜ[ℤ] α_V)
  -- Translate term2 (free second factor `SA.X₁`) to block-10-5-2's second summand
  -- via the free-side bridge (`profinite-cup-10-5-3-3-2`), at `i := m`, `m := q`.
  have hb2 := profiniteLayerCup_evalPairing_bridge SA.X₁ C V hVfix1 m q (by omega) (by omega)
  have e2 := ConcreteCategory.congr_hom hb2
    (((tateCohomologyFunctor m).map
        (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₃) ahat
      ⊗ₜ[ℤ] (groupCohomology.δ hSA_V (q - 1).toNat q.toNat (by omega)) α_V)
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at e1 e2 ⊢
  rw [e1]
  -- `e2` from `congr_hom` keeps the `⊗ₘ 𝟙` composite unsplit; recast the (already
  -- split) term2 of the goal into the composite `(jHom ⊗ₘ 𝟙) ≫ plc2` form (`rfl`) so
  -- the free bridge `hb2` rewrites it.
  rw [show (profiniteLayerCup (homRep SA.X₁ C) SA.X₁ C (groupCohomology.evalPairing SA.X₁ C)
            m q (by omega) (by omega) V)
          (((tateCohomologyFunctor m).map
              ((layerHomFixedRepIso SA.X₁ C V hVfix1).hom ≫
                layerUniversalNormsSubtype (homRep SA.X₁ C) V))
            (((tateCohomologyFunctor m).map
                (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₃) ahat)
          ⊗ₜ[ℤ] (groupCohomology.δ hSA_V (q - 1).toNat q.toNat (by omega)) α_V)
        = (MonoidalCategory.tensorHom
              ((tateCohomologyFunctor m).map
                ((layerHomFixedRepIso SA.X₁ C V hVfix1).hom ≫
                  layerUniversalNormsSubtype (homRep SA.X₁ C) V))
              (𝟙 (groupCohomology (Rep.quotientToInvariants SA.X₁ V.toSubgroup) q.toNat))
            ≫ profiniteLayerCup (homRep SA.X₁ C) SA.X₁ C (groupCohomology.evalPairing SA.X₁ C)
                m q (by omega) (by omega) V)
          (((tateCohomologyFunctor m).map
              (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₃ ahat)
            ⊗ₜ[ℤ] (groupCohomology.δ hSA_V (q - 1).toNat q.toNat (by omega)) α_V)
      from by
        simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
          ModuleCat.id_apply]]
  rw [hb2]
  -- Residual: the two block-10-5-2 finite `tateCup` summands (LHS of
  -- `groupCohomology.tateCup_layerUniversalNorms_delta_both_eval_pushC` at `p := m`, `q := q - 1`,
  -- shared first factor `(map cruxHom.τ₃) ahat`) sum to `0`, after reconciling the
  -- second-factor group-`δ` with the `isoGC`-conjugated Tate `δ`
  -- (`tateδ_comp_isoGroupCohomology`), the sign `(-1)^m.natAbs`, and the degree
  -- `eqToHom`s.  Isolated as `profinite-cup-10-5-3-3-3-3`.
  -- pushC block-10-5-2 (p := m, q := q-1), LHS = 0.
  have hpush :=
    groupCohomology.tateCup_layerUniversalNorms_delta_both_eval_pushC V hSA_V C hdiv m (q - 1)
  set y0 := (ConcreteCategory.hom ((tateCohomologyFunctor m).map
      (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₃)) ahat with hy0
  set αV' := (ConcreteCategory.hom ((TateCohomology.tateCohomologyIsoGroupCohomology
        (Rep.quotientToInvariants SA.X₃ V.toSubgroup) (q - 1).toNat).inv ≫
      eqToHom (show tateCohomology (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
          ((q - 1).toNat : ℤ)
        = tateCohomology (Rep.quotientToInvariants SA.X₃ V.toSubgroup) (q - 1) from by
        rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ q - 1)]))) α_V with hαV'
  have hsum := ConcreteCategory.congr_hom hpush (y0 ⊗ₜ[ℤ] αV')
  simp only [ModuleCat.comp_apply, ModuleCat.hom_add, ModuleCat.hom_smul, LinearMap.add_apply,
    LinearMap.smul_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at hsum
  -- Post-compose with the degree-fold + isoGC comparison `Φ`.
  have hed : (m + (q - 1 + 1) : ℤ) = ((m + q).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m + q)]; ring
  set Φ := eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C V.toSubgroup)) hed)
      ≫ (TateCohomology.tateCohomologyIsoGroupCohomology
          (Rep.quotientToInvariants C V.toSubgroup) (m + q).toNat).hom
    with hΦ
  have key := congrArg (ConcreteCategory.hom Φ) hsum
  rw [map_add, map_zero] at key
  rw [← key]
  -- Reduce to reconciling each summand: the LHS term `Tᵢ` equals `Φ` applied to the
  -- corresponding block-10-5-2 pushC summand `tᵢ` evaluated at `ŷ₀ ⊗ α'_V`.  The
  -- glue above is machine-checked (it consumes the vanishing `hpush` and the
  -- ℤ-linearity of `Φ`); the two residual bookkeeping reconciliations remain.
  congr 1
  · -- blueprint.tex cup:delta-both-tate (b): dualiser-slot degree/isoGC reconciliation.
    -- This branch is a pure degree/isoGC-index bookkeeping reconciliation of the
    -- first (dualiser) summand: NO `groupCohomology.δ` is involved.  We fold the
    -- input adaptation `y0 ⊗ αV' = (τ₃map ⊗ₘ (isoGC.inv ≫ eqToHom)) (ahat ⊗ α_V)`,
    -- then discharge the residual morphism identity by `tensorHom` interchange
    -- (`hsplit`) plus the `isoGC` degree-naturality swap (`hiso_nat`).
    have hab : ((m + 1) + (q - 1)).toNat = (m + q).toNat := by omega
    -- Named degree-equality proofs (proof-irrelevant; endpoints are what matter).
    have hE1 : tateCohomology (Rep.quotientToInvariants SA.X₃ V.toSubgroup) ((q - 1).toNat : ℤ)
        = tateCohomology (Rep.quotientToInvariants SA.X₃ V.toSubgroup) (q - 1) := by
      congr 1; omega
    have hE2 : tateCohomology (Rep.quotientToInvariants C V.toSubgroup) ((m + 1) + (q - 1))
        = tateCohomology (Rep.quotientToInvariants C V.toSubgroup)
            (((m + 1) + (q - 1)).toNat : ℤ) := by
      congr 1; omega
    have hE3 : groupCohomology (Rep.quotientToInvariants C V.toSubgroup) ((m + 1) + (q - 1)).toNat
        = groupCohomology (Rep.quotientToInvariants C V.toSubgroup) (m + q).toNat :=
      congrArg (groupCohomology (Rep.quotientToInvariants C V.toSubgroup)) hab
    have hE4 : tateCohomology (Rep.quotientToInvariants C V.toSubgroup) ((m + 1) + (q - 1))
        = tateCohomology (Rep.quotientToInvariants C V.toSubgroup) (m + (q - 1 + 1)) := by
      congr 1; omega
    -- Splitting `tensorHom (a ≫ b) g` (interchange with `𝟙` on the second slot).
    have hsplit : ∀ {P Q R S T : ModuleCat ℤ} (a : P ⟶ Q) (b : Q ⟶ R) (g : S ⟶ T),
        MonoidalCategory.tensorHom (a ≫ b) g
          = MonoidalCategory.tensorHom a g ≫ MonoidalCategory.tensorHom b (𝟙 T) := by
      intro P Q R S T a b g
      rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
    -- The residual morphism identity (stated wholly in the `cruxRight` presentation;
    -- the final `exact` bridges the defeq `cruxRight ≡ dualSC SA_V (N_V C)`).
    have hmor :
        (MonoidalCategory.tensorHom
              ((tateCohomologyFunctor m).map (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₃
                ≫ TateCohomology.δ (cruxRight_shortExact hSA_V hdiv) m)
              ((TateCohomology.tateCohomologyIsoGroupCohomology
                    (Rep.quotientToInvariants SA.X₃ V.toSubgroup) (q - 1).toNat).inv ≫ eqToHom hE1)
            ≫ groupCohomology.tateCup (cruxRight SA C V).X₁
                  (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
                  (Rep.quotientToInvariants C V.toSubgroup)
                  (groupCohomology.evalPairing (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
                      (layerUniversalNormsRep C V)
                    ≫ layerUniversalNormsSubtype C V) (m + 1) (q - 1)
              ≫ eqToHom hE2
                ≫ (TateCohomology.tateCohomologyIsoGroupCohomology
                    (Rep.quotientToInvariants C V.toSubgroup) ((m + 1) + (q - 1)).toNat).hom)
          ≫ eqToHom hE3
        = MonoidalCategory.tensorHom
              ((tateCohomologyFunctor m).map
                (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₃)
              ((TateCohomology.tateCohomologyIsoGroupCohomology
                    (Rep.quotientToInvariants SA.X₃ V.toSubgroup) (q - 1).toNat).inv ≫ eqToHom hE1)
            ≫ MonoidalCategory.tensorHom
                (TateCohomology.δ (cruxRight_shortExact hSA_V hdiv) m)
                (𝟙 (tateCohomology (Rep.quotientToInvariants SA.X₃ V.toSubgroup) (q - 1)))
              ≫ groupCohomology.tateCup (cruxRight SA C V).X₁
                    (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
                    (Rep.quotientToInvariants C V.toSubgroup)
                    (groupCohomology.evalPairing (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
                        (layerUniversalNormsRep C V)
                      ≫ layerUniversalNormsSubtype C V) (m + 1) (q - 1)
                ≫ eqToHom hE4 ≫ Φ := by
      rw [hsplit ((tateCohomologyFunctor m).map
              (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₃)
            (TateCohomology.δ (cruxRight_shortExact hSA_V hdiv) m)
            ((TateCohomology.tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants SA.X₃ V.toSubgroup) (q - 1).toNat).inv ≫ eqToHom hE1)]
      simp only [Category.assoc]
      congr 1
      congr 1
      congr 1
      rw [hΦ, isoGC_cast' _ hab, ← Category.assoc, ← Category.assoc, eqToHom_trans,
        eqToHom_trans]
    rw [show (y0 ⊗ₜ[ℤ] αV')
          = (ConcreteCategory.hom
              (MonoidalCategory.tensorHom
                ((tateCohomologyFunctor m).map
                  (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₃)
                ((TateCohomology.tateCohomologyIsoGroupCohomology
                      (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
                          (q - 1).toNat).inv ≫ eqToHom hE1)))
              (ahat ⊗ₜ[ℤ] α_V)
        from by rw [hy0, hαV', ← ModuleCat.MonoidalCategory.tensorHom_tmul]]
    exact ConcreteCategory.congr_hom hmor (ahat ⊗ₜ[ℤ] α_V)
  · rw [map_zsmul]
    congr 1
    -- blueprint.tex prop:profinite-cup-compat (ii): group-δ ↔ conjugated Tate δ slot.
    have hfin := tateCup_groupδ_slot_fold hSA_V
      (groupCohomology.dualSC (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
        (V.toSubgroup : Subgroup G))) (layerUniversalNormsRep C V)).X₃
      (Rep.quotientToInvariants C V.toSubgroup)
      (groupCohomology.evalPairing (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
          (V.toSubgroup : Subgroup G))).X₁ (layerUniversalNormsRep C V) ≫
        layerUniversalNormsSubtype C V) m q (by omega) (by omega)
    -- The final `exact` bridges the residual `Rep.quotientToInvariants`/`(SA.map quot)`-object
    -- and `δ`-proof defeq to the goal (the declared `.types` seam of this theorem).
    have happ := ConcreteCategory.congr_hom hfin (y0 ⊗ₜ[ℤ] α_V)
    simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      ModuleCat.id_apply] at happ ⊢
    exact happ

end ContinuousCohomology
