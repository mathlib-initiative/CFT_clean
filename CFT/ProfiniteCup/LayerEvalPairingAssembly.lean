/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCup.LayerEvalPairingBridge
import CFT.ProfiniteCup.LayerEvalPairingBridgeTorsionDelta
import CFT.Foundations.TateGroupCohomologyDelta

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
`CFT.Cup.tateCup_layerUniversalNorms_delta_both_eval_pushC` (block 10-5-2, at the
finite layer SES `SA_V`, with `p := m`, `q := q - 1`) at the **shared** first
factor `ŷ₀ = (map cruxHom.τ₃).hom ahat`, whose LHS `M₁ + (-1)^m • M₂ = 0`.  The
residual reconciliation of the second-factor group-`δ` against the `isoGC`-conjugated
Tate `δ` (`tateδ_comp_isoGroupCohomology`), the sign, and the degree `eqToHom`s is
isolated as `profinite-cup-10-5-3-3-3-3`.

blueprint.tex prop:profinite-cup-compat (ii), cup:delta-both-tate (b),
rem:profinite-cup-fingen
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open CFT.Duality (homRep)
open CFT.ClassFormations

namespace CFT.ProfiniteCup

-- `Fintype` out of `[Finite]`: `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` supplies the same `Fintype.ofFinite` datum (idiom of
-- `CFT/ProfiniteCup/CompatDeflLayerBothProfinite.lean`).
private noncomputable local instance instFintypeOfFiniteLEPA (α : Type*) [Finite α] :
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
    (CFT.Foundations.tateCohomologyIsoGroupCohomology A a).hom ≫
        eqToHom (congrArg (groupCohomology A) hab) =
      eqToHom (congrArg (fun j : ℕ => tateCohomology A (j : ℤ)) hab) ≫
        (CFT.Foundations.tateCohomologyIsoGroupCohomology A b).hom := by
  subst hab; simp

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
(`CFT.Cup.tateCup_layerUniversalNorms_delta_both_eval_pushC`, `p := m`,
`q := q - 1`, LHS `= 0`). -/
-- blueprint.tex prop:profinite-cup-compat (ii) (finite per-layer two-cup identity, LAYER route)
-- blueprint.tex cup:delta-both-tate (b) (block-10-5-2 two-sided δ-cup identity)
-- blueprint.tex rem:profinite-cup-fingen (first-factor carrier re-reading; free/torsion split)
theorem profiniteLayerCup_evalDelta_two_term_sum_eq_zero
    (hSD : Cup.DualLeftExact SA C)
    (hV : UNNormImageSurjAt (Cup.dualSC SA C).X₂ (Cup.dualSC SA C).X₃ (Cup.dualSC SA C).g V)
    (hSA_V : (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
      (V.toSubgroup : Subgroup G))).ShortExact)
    (hdiv : LayerUniversalNormsDivisible C)
    (m q : ℤ) (hmq : m + q = 2) (hm : m ≤ -1)
    (ahat : tateCohomology
      ((unUnivNormFamily (Cup.dualSC SA C).X₃).residualRep V) m)
    (α_V : groupCohomology (Rep.quotientToInvariants SA.X₃ V.toSubgroup) (q - 1).toNat) :
    (eqToHom (show groupCohomology (Rep.quotientToInvariants C V.toSubgroup) ((m + 1) + (q - 1)).toNat
          = groupCohomology (Rep.quotientToInvariants C V.toSubgroup) (m + q).toNat from by
          rw [show (m + 1) + (q - 1) = m + q from by ring]))
        ((profiniteLayerCup (Cup.dualSC SA C).X₁ SA.X₃ C (Cup.evalPairing SA.X₃ C)
            (m + 1) (q - 1) (by omega) (by omega) V)
          ((unSurjColumnδFlex' (Cup.dualSC SA C).X₁ (Cup.dualSC SA C).X₂ (Cup.dualSC SA C).X₃
                (Cup.dualSC SA C).f (Cup.dualSC SA C).g (Cup.dualSC SA C).zero
                (hSD.exact)
                ((Rep.mono_iff_injective _).1 hSD.mono_f) V hV m
              ≫ (tateCohomologyFunctor (m + 1)).map
                  ((flexibleFamilyResidual (Cup.dualSC SA C).X₁ (Cup.dualSC SA C).X₂
                      (Cup.dualSC SA C).X₃ (Cup.dualSC SA C).f (Cup.dualSC SA C).g
                      (Cup.dualSC SA C).zero (hSD.exact)
                      ((Rep.mono_iff_injective _).1 hSD.mono_f)).inclusion V)) ahat
            ⊗ₜ[ℤ] α_V))
      + ((-1 : ℤ) ^ m.natAbs) •
          (profiniteLayerCup (homRep SA.X₁ C) SA.X₁ C (Cup.evalPairing SA.X₁ C)
              m q (by omega) (by omega) V)
            (((tateCohomologyFunctor m).map
                  ((layerHomFixedRepIso SA.X₁ C V hVfix1).hom ≫
                    layerUniversalNormsSubtype (homRep SA.X₁ C) V))
                (((tateCohomologyFunctor m).map
                    (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₃) ahat)
              ⊗ₜ[ℤ] (groupCohomology.δ hSA_V (q - 1).toNat q.toNat (by omega)) α_V)
      = 0 := by
  haveI : NeZero (q - 1).toNat := ⟨by omega⟩
  haveI : NeZero q.toNat := ⟨by omega⟩
  haveI : NeZero (m + q).toNat := ⟨by omega⟩
  haveI : NeZero ((m + 1) + (q - 1)).toNat := ⟨by omega⟩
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
  rw [show (profiniteLayerCup (homRep SA.X₁ C) SA.X₁ C (Cup.evalPairing SA.X₁ C)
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
            ≫ profiniteLayerCup (homRep SA.X₁ C) SA.X₁ C (Cup.evalPairing SA.X₁ C)
                m q (by omega) (by omega) V)
          (((tateCohomologyFunctor m).map
              (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₃ ahat)
            ⊗ₜ[ℤ] (groupCohomology.δ hSA_V (q - 1).toNat q.toNat (by omega)) α_V)
      from by
        simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
          ModuleCat.id_apply]]
  rw [hb2]
  -- Residual: the two block-10-5-2 finite `tateCup` summands (LHS of
  -- `Cup.tateCup_layerUniversalNorms_delta_both_eval_pushC` at `p := m`, `q := q - 1`,
  -- shared first factor `(map cruxHom.τ₃) ahat`) sum to `0`, after reconciling the
  -- second-factor group-`δ` with the `isoGC`-conjugated Tate `δ`
  -- (`tateδ_comp_isoGroupCohomology`), the sign `(-1)^m.natAbs`, and the degree
  -- `eqToHom`s.  Isolated as `profinite-cup-10-5-3-3-3-3`.
  -- pushC block-10-5-2 (p := m, q := q-1), LHS = 0.
  have hpush := Cup.tateCup_layerUniversalNorms_delta_both_eval_pushC V hSA_V C hdiv m (q - 1)
  set y0 := (ConcreteCategory.hom ((tateCohomologyFunctor m).map
      (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₃)) ahat with hy0
  set αV' := (ConcreteCategory.hom ((CFT.Foundations.tateCohomologyIsoGroupCohomology
        (Rep.quotientToInvariants SA.X₃ V.toSubgroup) (q - 1).toNat).inv ≫
      eqToHom (show tateCohomology (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
          ((q - 1).toNat : ℤ)
        = tateCohomology (Rep.quotientToInvariants SA.X₃ V.toSubgroup) (q - 1) from by
        rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ q - 1)]))) α_V with hαV'
  have hsum := ConcreteCategory.congr_hom hpush (y0 ⊗ₜ[ℤ] αV')
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply, ModuleCat.hom_add, ModuleCat.hom_smul, LinearMap.add_apply,
    LinearMap.smul_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at hsum
  -- Post-compose with the degree-fold + isoGC comparison `Φ`.
  have hed : (m + (q - 1 + 1) : ℤ) = ((m + q).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m + q)]; ring
  set Φ := eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C V.toSubgroup)) hed)
      ≫ (CFT.Foundations.tateCohomologyIsoGroupCohomology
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
    have hET : tateCohomology (Rep.quotientToInvariants C V.toSubgroup)
          (((m + 1) + (q - 1)).toNat : ℤ)
        = tateCohomology (Rep.quotientToInvariants C V.toSubgroup) ((m + q).toNat : ℤ) := by
      congr 1; omega
    -- `isoGC` degree-naturality: for `a = b : ℕ` the iso commutes past the casts.
    have hiso_nat : ∀ {a b : ℕ} (h : a = b) [NeZero a] [NeZero b]
        (eG : groupCohomology (Rep.quotientToInvariants C V.toSubgroup) a
            = groupCohomology (Rep.quotientToInvariants C V.toSubgroup) b)
        (eT : tateCohomology (Rep.quotientToInvariants C V.toSubgroup) (a : ℤ)
            = tateCohomology (Rep.quotientToInvariants C V.toSubgroup) (b : ℤ)),
        (CFT.Foundations.tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C V.toSubgroup) a).hom
              ≫ eqToHom eG
          = eqToHom eT
              ≫ (CFT.Foundations.tateCohomologyIsoGroupCohomology
                  (Rep.quotientToInvariants C V.toSubgroup) b).hom := by
      intro a b h
      subst h
      intro _ _ eG eT
      simp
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
              ((CFT.Foundations.tateCohomologyIsoGroupCohomology
                    (Rep.quotientToInvariants SA.X₃ V.toSubgroup) (q - 1).toNat).inv ≫ eqToHom hE1)
            ≫ Cup.tateCup (cruxRight SA C V).X₁ (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
                  (Rep.quotientToInvariants C V.toSubgroup)
                  (Cup.evalPairing (Rep.quotientToInvariants SA.X₃ V.toSubgroup) (layerUniversalNormsRep C V)
                    ≫ layerUniversalNormsSubtype C V) (m + 1) (q - 1)
              ≫ eqToHom hE2
                ≫ (CFT.Foundations.tateCohomologyIsoGroupCohomology
                    (Rep.quotientToInvariants C V.toSubgroup) ((m + 1) + (q - 1)).toNat).hom)
          ≫ eqToHom hE3
        = MonoidalCategory.tensorHom
              ((tateCohomologyFunctor m).map
                (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₃)
              ((CFT.Foundations.tateCohomologyIsoGroupCohomology
                    (Rep.quotientToInvariants SA.X₃ V.toSubgroup) (q - 1).toNat).inv ≫ eqToHom hE1)
            ≫ MonoidalCategory.tensorHom
                (TateCohomology.δ (cruxRight_shortExact hSA_V hdiv) m)
                (𝟙 (tateCohomology (Rep.quotientToInvariants SA.X₃ V.toSubgroup) (q - 1)))
              ≫ Cup.tateCup (cruxRight SA C V).X₁ (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
                    (Rep.quotientToInvariants C V.toSubgroup)
                    (Cup.evalPairing (Rep.quotientToInvariants SA.X₃ V.toSubgroup) (layerUniversalNormsRep C V)
                      ≫ layerUniversalNormsSubtype C V) (m + 1) (q - 1)
                ≫ eqToHom hE4 ≫ Φ := by
      rw [hsplit ((tateCohomologyFunctor m).map
              (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₃)
            (TateCohomology.δ (cruxRight_shortExact hSA_V hdiv) m)
            ((CFT.Foundations.tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants SA.X₃ V.toSubgroup) (q - 1).toNat).inv ≫ eqToHom hE1)]
      simp only [Category.assoc]
      congr 1
      congr 1
      congr 1
      rw [hΦ, hiso_nat hab hE3 hET, ← Category.assoc, ← Category.assoc, eqToHom_trans,
        eqToHom_trans]
    rw [show (y0 ⊗ₜ[ℤ] αV')
          = (ConcreteCategory.hom
              (MonoidalCategory.tensorHom
                ((tateCohomologyFunctor m).map
                  (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₃)
                ((CFT.Foundations.tateCohomologyIsoGroupCohomology
                      (Rep.quotientToInvariants SA.X₃ V.toSubgroup) (q - 1).toNat).inv ≫ eqToHom hE1)))
              (ahat ⊗ₜ[ℤ] α_V)
        from by rw [hy0, hαV', ← ModuleCat.MonoidalCategory.tensorHom_tmul]]
    exact ConcreteCategory.congr_hom hmor (ahat ⊗ₜ[ℤ] α_V)
  · rw [map_zsmul]
    congr 1
    -- blueprint.tex prop:profinite-cup-compat (ii): group-δ ↔ conjugated TateCohomology.δ slot.
    have he : (q - 1) + 1 = q := by omega
    have hnn : ((q - 1).toNat : ℤ) = q - 1 := Int.toNat_of_nonneg (by omega)
    have hj : (q - 1).toNat + 1 = q.toNat := by omega
    have hcast1 : tateCohomology (Rep.quotientToInvariants SA.X₁ V.toSubgroup) (q.toNat : ℤ)
        = tateCohomology (Rep.quotientToInvariants SA.X₁ V.toSubgroup) q := by
      rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ q)]
    have hcast2 : tateCohomology (Rep.quotientToInvariants C V.toSubgroup) (m + q)
        = tateCohomology (Rep.quotientToInvariants C V.toSubgroup) ((m + q).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m + q)]
    have hαV : tateCohomology (Rep.quotientToInvariants SA.X₃ V.toSubgroup) ((q - 1).toNat : ℤ)
        = tateCohomology (Rep.quotientToInvariants SA.X₃ V.toSubgroup) (q - 1) := by
      rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ q - 1)]
    -- (SA.map quot)-form degree casts.  Stating `hSlot`/`htail` uniformly in the
    -- `(SA.map quot).X₁`/`.X₃` and `dualSC (SA.map quot)` object presentation keeps
    -- every `TateCohomology.δ`/`isoGC`/`tateDegCast`/`tateCup` composition junction
    -- syntactically homogeneous, so element-level `comp_apply`/`tensorHom_tmul`
    -- normalise fully across it (they stall on the `Rep.quotientToInvariants`≡`(SA.map quot)` defeq
    -- junction).  The residual `Rep.quotientToInvariants`/`(SA.map quot)` defeq is discharged only
    -- at the final `exact` (as in sibling `-1`).
    have hcast1S : tateCohomology
          (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
            (V.toSubgroup : Subgroup G))).X₁ (q.toNat : ℤ)
        = tateCohomology
          (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
            (V.toSubgroup : Subgroup G))).X₁ q := by
      rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ q)]
    have hαVS : tateCohomology
          (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
            (V.toSubgroup : Subgroup G))).X₃ ((q - 1).toNat : ℤ)
        = tateCohomology
          (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
            (V.toSubgroup : Subgroup G))).X₃ (q - 1) := by
      rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ q - 1)]
    -- Second-slot reconciliation: group-δ conjugated by `isoGC` on the target equals
    -- `isoGC`-adapted `TateCohomology.δ` on the source, up to the `(q-1)+1 = q` degree cast.
    have hSlot :
        groupCohomology.δ hSA_V (q - 1).toNat q.toNat hj ≫
            (CFT.Foundations.tateCohomologyIsoGroupCohomology
              (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                (V.toSubgroup : Subgroup G))).X₁ q.toNat).inv ≫
            eqToHom hcast1S
          = (CFT.Foundations.tateCohomologyIsoGroupCohomology
              (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                (V.toSubgroup : Subgroup G))).X₃ (q - 1).toNat).inv ≫
            eqToHom hαVS ≫
            TateCohomology.δ hSA_V (q - 1) ≫
            Cup.tateDegCast
              (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                (V.toSubgroup : Subgroup G))).X₁ he := by
      rw [Iso.eq_inv_comp]
      rw [gcδ_idx' hSA_V (q - 1).toNat q.toNat hj]
      simp only [Category.assoc]
      rw [reassoc_of% (CFT.Foundations.tateδ_comp_isoGroupCohomology hSA_V (q - 1).toNat)]
      rw [reassoc_of% (isoGC_cast' _ hj)]
      simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, eqToHom_trans,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
      rw [reassoc_of% (tateδ_cast' hSA_V hnn)]
      simp only [Cup.tateDegCast, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp, Category.comp_id]
    -- Tail: the `(q-1)+1 = q` degree cast crosses the free cup's second slot and fuses
    -- with the trailing degree casts to reproduce `Φ`.
    have htail :
        MonoidalCategory.tensorHom
            (𝟙 (tateCohomology
              (Cup.dualSC (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                (V.toSubgroup : Subgroup G))) (layerUniversalNormsRep C V)).X₃ m))
            (Cup.tateDegCast
              (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                (V.toSubgroup : Subgroup G))).X₁ he) ≫
          Cup.tateCup
              (Cup.dualSC (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                (V.toSubgroup : Subgroup G))) (layerUniversalNormsRep C V)).X₃
              (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                (V.toSubgroup : Subgroup G))).X₁ (Rep.quotientToInvariants C V.toSubgroup)
              (Cup.evalPairing
                (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                  (V.toSubgroup : Subgroup G))).X₁ (layerUniversalNormsRep C V) ≫
                layerUniversalNormsSubtype C V) m q ≫
            eqToHom hcast2 ≫
              (CFT.Foundations.tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C V.toSubgroup)
                (m + q).toNat).hom
          = Cup.tateCup
              (Cup.dualSC (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                (V.toSubgroup : Subgroup G))) (layerUniversalNormsRep C V)).X₃
              (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                (V.toSubgroup : Subgroup G))).X₁ (Rep.quotientToInvariants C V.toSubgroup)
              (Cup.evalPairing
                (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                  (V.toSubgroup : Subgroup G))).X₁ (layerUniversalNormsRep C V) ≫
                layerUniversalNormsSubtype C V) m ((q - 1) + 1) ≫ Φ := by
      rw [← Category.assoc (MonoidalCategory.tensorHom _ _),
        Cup.tateCup_degCast_right
          (Cup.dualSC (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
            (V.toSubgroup : Subgroup G))) (layerUniversalNormsRep C V)).X₃
          (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
            (V.toSubgroup : Subgroup G))).X₁ (Rep.quotientToInvariants C V.toSubgroup)
          (Cup.evalPairing
            (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
              (V.toSubgroup : Subgroup G))).X₁ (layerUniversalNormsRep C V) ≫
            layerUniversalNormsSubtype C V) m he]
      rw [hΦ]
      simp only [Cup.tateDegCast, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp, Category.comp_id]
    -- Assemble the full free-slot morphism identity `hfin` (both sides wholly in
    -- the `(SA.map quot)`/`dualSC` object presentation, keeping every junction
    -- syntactic), then apply once at `y0 ⊗ α_V`.  The final `exact` bridges the
    -- residual `Rep.quotientToInvariants`/`(SA.map quot)`-object and `δ`-proof defeq to the goal
    -- (whose LHS is the `Rep.quotientToInvariants` `Mfree` presentation), as in sibling `-1`.
    have hfin :
        MonoidalCategory.tensorHom
            (𝟙 (tateCohomology
              (Cup.dualSC (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                (V.toSubgroup : Subgroup G))) (layerUniversalNormsRep C V)).X₃ m))
            (groupCohomology.δ hSA_V (q - 1).toNat q.toNat hj)
          ≫ MonoidalCategory.tensorHom (𝟙 _)
              ((CFT.Foundations.tateCohomologyIsoGroupCohomology
                (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                  (V.toSubgroup : Subgroup G))).X₁ q.toNat).inv ≫ eqToHom hcast1S)
            ≫ Cup.tateCup
                (Cup.dualSC (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                  (V.toSubgroup : Subgroup G))) (layerUniversalNormsRep C V)).X₃
                (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                  (V.toSubgroup : Subgroup G))).X₁ (Rep.quotientToInvariants C V.toSubgroup)
                (Cup.evalPairing
                  (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                    (V.toSubgroup : Subgroup G))).X₁ (layerUniversalNormsRep C V) ≫
                  layerUniversalNormsSubtype C V) m q
              ≫ eqToHom hcast2
                ≫ (CFT.Foundations.tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C V.toSubgroup)
                    (m + q).toNat).hom
        = MonoidalCategory.tensorHom (𝟙 _)
              ((CFT.Foundations.tateCohomologyIsoGroupCohomology
                (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                  (V.toSubgroup : Subgroup G))).X₃ (q - 1).toNat).inv ≫ eqToHom hαVS)
            ≫ MonoidalCategory.tensorHom (𝟙 _) (TateCohomology.δ hSA_V (q - 1))
              ≫ Cup.tateCup
                  (Cup.dualSC (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                    (V.toSubgroup : Subgroup G))) (layerUniversalNormsRep C V)).X₃
                  (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                    (V.toSubgroup : Subgroup G))).X₁ (Rep.quotientToInvariants C V.toSubgroup)
                  (Cup.evalPairing
                    (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                      (V.toSubgroup : Subgroup G))).X₁ (layerUniversalNormsRep C V) ≫
                    layerUniversalNormsSubtype C V) m ((q - 1) + 1)
                ≫ Φ := by
      -- Combine the two `𝟙`-whiskered second-slot maps and fold via the crux `hSlot`.
      rw [← Category.assoc (MonoidalCategory.tensorHom (𝟙 _) (groupCohomology.δ _ _ _ hj)),
        MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, hSlot]
      -- Peel the trailing `tateDegCast` off the (now `(SA.map quot)`-uniform) second
      -- slot, reassociate, and fuse `(𝟙 ⊗ tateDegCast) ≫ tcL ≫ …` via `htail`.
      rw [show MonoidalCategory.tensorHom
              (𝟙 (tateCohomology
                (Cup.dualSC (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                  (V.toSubgroup : Subgroup G))) (layerUniversalNormsRep C V)).X₃ m))
              ((CFT.Foundations.tateCohomologyIsoGroupCohomology
                  (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                    (V.toSubgroup : Subgroup G))).X₃ (q - 1).toNat).inv ≫
                eqToHom hαVS ≫ TateCohomology.δ hSA_V (q - 1) ≫
                Cup.tateDegCast (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                  (V.toSubgroup : Subgroup G))).X₁ he)
            = MonoidalCategory.tensorHom (𝟙 _)
                ((CFT.Foundations.tateCohomologyIsoGroupCohomology
                    (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                      (V.toSubgroup : Subgroup G))).X₃ (q - 1).toNat).inv ≫
                  eqToHom hαVS ≫ TateCohomology.δ hSA_V (q - 1))
              ≫ MonoidalCategory.tensorHom (𝟙 _)
                  (Cup.tateDegCast (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                    (V.toSubgroup : Subgroup G))).X₁ he)
          from by
            rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
            simp only [Category.assoc]]
      simp only [Category.assoc]
      rw [htail]
      -- Split the remaining `𝟙`-whiskered `isoGC₃ ≫ TateCohomology.δ` to match the RHS.
      rw [show MonoidalCategory.tensorHom
              (𝟙 (tateCohomology
                (Cup.dualSC (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                  (V.toSubgroup : Subgroup G))) (layerUniversalNormsRep C V)).X₃ m))
              ((CFT.Foundations.tateCohomologyIsoGroupCohomology
                  (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                    (V.toSubgroup : Subgroup G))).X₃ (q - 1).toNat).inv ≫
                eqToHom hαVS ≫ TateCohomology.δ hSA_V (q - 1))
            = MonoidalCategory.tensorHom (𝟙 _)
                ((CFT.Foundations.tateCohomologyIsoGroupCohomology
                    (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                      (V.toSubgroup : Subgroup G))).X₃ (q - 1).toNat).inv ≫ eqToHom hαVS)
              ≫ MonoidalCategory.tensorHom (𝟙 _) (TateCohomology.δ hSA_V (q - 1))
          from by
            rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
            simp only [Category.assoc]]
      simp only [Category.assoc]
    have happ := ConcreteCategory.congr_hom hfin (y0 ⊗ₜ[ℤ] α_V)
    simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      ModuleCat.id_apply] at happ ⊢
    exact happ

end CFT.ProfiniteCup
