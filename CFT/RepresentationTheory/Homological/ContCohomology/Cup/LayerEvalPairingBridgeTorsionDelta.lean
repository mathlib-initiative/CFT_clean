/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerEvalPairingBridgeTorsion


/-!
# Part 10/5/3/3/3/1/2: the torsion-side term1 bridge, at the `unSurjColumnδFlex'` input level

This module assembles the deliverable of the parent task
`profinite-cup-10-5-3-3-3-1` (the term1, torsion `A'' = SA.X₃`, analogue of the
free-side `profiniteLayerCup_evalPairing_bridge`), stated at the
`unSurjColumnδFlex'` connecting-map input level that the consumer
`profinite-cup-10-5-3-3-3` actually feeds (via
`cupHat_layer_peel_divisible_neg_strict`, `CFT/ProfiniteCup/Compat.lean`).

## Route (three landed ingredients, composed here)

The `profiniteLayerCup` term1 first factor in the consumer is
`unSurjColumnδFlex' … n ≫ (tateCohomologyFunctor (n+1)).map (residual inclusion)`.

1. `unSurjColumnδFlex'_comp_inclusion_eq_tateδ'`
   (`CFT/ClassFormations/UNSurjectivityColumnFiniteLayerBridge.lean`) rewrites that
   into `tateδ (cruxLeft_shortExact hV) n ≫ (tateCohomologyFunctor (n+1)).map
   (residualBridge …)`, exposing the LEFT column's Tate connecting map.
2. `profiniteLayerCup_evalPairing_bridge_torsion`
   (`CFT/ProfiniteCup/LayerEvalPairingBridgeTorsion.lean`, `-1-2-1`) moves the
   `map (residualBridge …) ⊗ 𝟙 ≫ profiniteLayerCup` block into block-10-5-2's first
   `tateCup` term, whose first factor is read through the lift `cruxHom.τ₁`.
3. `crux_tateδ_naturality`
   (`CFT/ProfiniteCup/LayerDualColumnDeltaNaturality.lean`, `-1-1`) commutes the
   connecting map past `cruxHom.τ₁`, turning
   `tateδ (cruxLeft) n ≫ map cruxHom.τ₁` into
   `map cruxHom.τ₃ ≫ tateδ (cruxRight_shortExact hSA_V hdiv) n`, whose `tateδ` is
   exactly block-10-5-2's first connecting map
   `tateδ (dualSC_layerUniversalNorms_shortExact V hSA_V C hdiv) n`
   (`cruxRight_shortExact = dualSC_layerUniversalNorms_shortExact`).

The remaining `MonoidalCategory.tensorHom_comp_tensorHom` interchange and the
`isoGC`/degree `eqToHom` folds carry over verbatim from the `-1-2-1` bridge.

The `cruxHom.τ₃` prefactor on the first tensor leg is genuine and unavoidable: the
consumer's first-factor layer class lives over `cruxLeft.X₃` (the dual-over-`C`
column kernel end), whereas block-10-5-2's connecting map reads from
`cruxRight.X₃`; `cruxHom.τ₃` (`= jHom_{X₁}`) is the free-leg carrier bridge between
them. **No** freeness is assumed on the torsion end `SA.X₃`.

blueprint.tex prop:profinite-cup-compat (ii), prop:profinite-cup-compat-divisible-neg,
cup:delta-both-tate (b), rem:profinite-cup-fingen (freeness on A, A', never A'')
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open TateCohomology (homRep)
open ClassFieldTheory

namespace ContinuousCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
variable {SA : ShortComplex (Rep ℤ G)} {C : Rep ℤ G} {V : OpenNormalSubgroup G}
  (hVfix1 : ∀ (m : ↑SA.X₁) (g : (V.toSubgroup : Subgroup G)), SA.X₁.ρ g m = m)
  (hVfix2 : ∀ (m : ↑SA.X₂) (g : (V.toSubgroup : Subgroup G)), SA.X₂.ρ g m = m)
  [Module.Finite ℤ SA.X₁] [Module.Free ℤ SA.X₁]
  [Module.Finite ℤ SA.X₂] [Module.Free ℤ SA.X₂]

set_option backward.isDefEq.respectTransparency false in
/-- **The torsion-side term1 bridge at the `unSurjColumnδFlex'` input level**
(the deliverable of `profinite-cup-10-5-3-3-3-1`, torsion analogue of
`profiniteLayerCup_evalPairing_bridge`; valid with `SA.X₃ = A''` only
`Module.Finite ℤ`, NOT `Module.Free ℤ`).

The finite/layer `profiniteLayerCup` term1 — with its first (internal-Hom) factor
fed through the dual-over-`C` universal-norm column connecting map
`unSurjColumnδFlex'` followed by the residual layer inclusion — equals
block-10-5-2's first `tateCup` term
(`tateCup_layerUniversalNorms_delta_both_eval_pushC`'s first summand), whose first
factor is read through `cruxHom.τ₃` (the `jHom_{X₁}` free-leg carrier bridge) into
block-10-5-2's connecting map `tateδ (dualSC_layerUniversalNorms_shortExact …)`
(`= tateδ (cruxRight_shortExact hSA_V hdiv)`), with the same
`tateCohomologyIsoGroupCohomology`/degree `eqToHom` folds the free bridge carries.

Assembled from `unSurjColumnδFlex'_comp_inclusion_eq_tateδ'`,
`profiniteLayerCup_evalPairing_bridge_torsion` (`-1-2-1`) and
`crux_tateδ_naturality` (`-1-1`). No freeness on the torsion end `SA.X₃`. -/
-- blueprint.tex prop:profinite-cup-compat (ii) (torsion-end term1 identification)
-- blueprint.tex prop:profinite-cup-compat-divisible-neg
-- blueprint.tex cup:delta-both-tate (b)
-- blueprint.tex rem:profinite-cup-fingen (first-factor carrier re-reading, torsion end)
theorem profiniteLayerCup_evalPairing_bridge_torsion_delta
    (hSD : groupCohomology.DualLeftExact SA C)
    (hV : UNNormImageSurjAt (groupCohomology.dualSC SA C).X₂
      (groupCohomology.dualSC SA C).X₃ (groupCohomology.dualSC SA C).g V)
    (hSA_V : (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
      (V.toSubgroup : Subgroup G))).ShortExact)
    (hdiv : LayerUniversalNormsDivisible C)
    [Module.Finite ℤ SA.X₃]
    (n m : ℤ) (hm : 1 ≤ m) (hq : 1 ≤ (n + 1) + m)
    [NeZero m.toNat] [NeZero ((n + 1) + m).toNat] :
    MonoidalCategory.tensorHom
          (unSurjColumnδFlex' (groupCohomology.dualSC SA C).X₁
              (groupCohomology.dualSC SA C).X₂ (groupCohomology.dualSC SA C).X₃
              (groupCohomology.dualSC SA C).f (groupCohomology.dualSC SA C).g
              (groupCohomology.dualSC SA C).zero
              (hSD.exact)
              ((Rep.mono_iff_injective _).1 hSD.mono_f) V hV n
            ≫ (tateCohomologyFunctor (n + 1)).map
                ((flexibleFamilyResidual (groupCohomology.dualSC SA C).X₁
                    (groupCohomology.dualSC SA C).X₂
                    (groupCohomology.dualSC SA C).X₃ (groupCohomology.dualSC SA C).f
                    (groupCohomology.dualSC SA C).g
                    (groupCohomology.dualSC SA C).zero (hSD.exact)
                    ((Rep.mono_iff_injective _).1 hSD.mono_f)).inclusion V))
          (𝟙 (groupCohomology (Rep.quotientToInvariants SA.X₃ V.toSubgroup) m.toNat)) ≫
        profiniteLayerCup (groupCohomology.dualSC SA C).X₁ SA.X₃ C
          (groupCohomology.evalPairing SA.X₃ C)
          (n + 1) m hm hq V
      = MonoidalCategory.tensorHom
            ((tateCohomologyFunctor n).map
                (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₃ ≫
              TateCohomology.δ (cruxRight_shortExact hSA_V hdiv) n)
            ((TateCohomology.tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants SA.X₃ V.toSubgroup) m.toNat).inv ≫
              eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m)])) ≫
          groupCohomology.tateCup (cruxRight SA C V).X₁
              (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
              (Rep.quotientToInvariants C V.toSubgroup)
              (groupCohomology.evalPairing (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
                  (layerUniversalNormsRep C V) ≫
                layerUniversalNormsSubtype C V) (n + 1) m ≫
            eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ (n + 1) + m)]) ≫
              (TateCohomology.tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants C V.toSubgroup) ((n + 1) + m).toNat).hom := by
  -- (1) Rewrite the LHS first factor into `tateδ (cruxLeft) n ≫ map (residualBridge …)`.
  have hrw :
      unSurjColumnδFlex' (groupCohomology.dualSC SA C).X₁
          (groupCohomology.dualSC SA C).X₂ (groupCohomology.dualSC SA C).X₃
          (groupCohomology.dualSC SA C).f (groupCohomology.dualSC SA C).g
          (groupCohomology.dualSC SA C).zero
          (hSD.exact)
          ((Rep.mono_iff_injective _).1 hSD.mono_f) V hV n
        ≫ (tateCohomologyFunctor (n + 1)).map
            ((flexibleFamilyResidual (groupCohomology.dualSC SA C).X₁
                (groupCohomology.dualSC SA C).X₂
                (groupCohomology.dualSC SA C).X₃ (groupCohomology.dualSC SA C).f
                (groupCohomology.dualSC SA C).g
                (groupCohomology.dualSC SA C).zero (hSD.exact)
                ((Rep.mono_iff_injective _).1 hSD.mono_f)).inclusion V)
      = TateCohomology.δ (cruxLeft_shortExact hV) n
          ≫ (tateCohomologyFunctor (n + 1)).map (residualBridge SA C V hSD) :=
    unSurjColumnδFlex'_comp_inclusion_eq_tateδ' (groupCohomology.dualSC SA C).X₁
      (groupCohomology.dualSC SA C).X₂
      (groupCohomology.dualSC SA C).X₃ (groupCohomology.dualSC SA C).f
      (groupCohomology.dualSC SA C).g (groupCohomology.dualSC SA C).zero
      (hSD.exact)
      ((Rep.mono_iff_injective _).1 hSD.mono_f) V hV n
  -- (2) The landed `-1-2-1` single-term torsion bridge (with `i := n + 1`).
  have hbridge := profiniteLayerCup_evalPairing_bridge_torsion hVfix1 hVfix2 hSD hSA_V hdiv
    (n + 1) m hm hq
  -- (3) The crux naturality square (`-1-1`), moving `tateδ` past `cruxHom.τ₁`.
  have hδ := crux_tateδ_naturality hVfix1 hVfix2 hV hSA_V hdiv n
  -- Splitting a `tensorHom (a ≫ b) 𝟙` into two tensored composites.
  have hsplit : ∀ {P Q R S T : ModuleCat ℤ} (a : P ⟶ Q) (b : Q ⟶ R) (g : S ⟶ T),
      MonoidalCategory.tensorHom (a ≫ b) g
        = MonoidalCategory.tensorHom a g ≫ MonoidalCategory.tensorHom b (𝟙 T) := by
    intro P Q R S T a b g
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  -- Assemble.
  rw [hrw, hsplit _ _ (𝟙 _), Category.assoc, hbridge, ← Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, hδ]

end ContinuousCohomology
