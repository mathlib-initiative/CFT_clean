/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerEvalPairingBridgeTorsionDelta


/-!
# Part 10/5/3/3/3/1/2 (generic): degree-generic, `tateCup`-level torsion-delta bridge

This module supplies the **arbitrary-integer-degree**, `tateCup`-level analogue of
`profiniteLayerCup_evalPairing_bridge_torsion_delta`
(`CFT/ProfiniteCup/LayerEvalPairingBridgeTorsionDelta.lean`), dropping the
`1 ≤ m` structural constraint that `profiniteLayerCup` imposes on its second
(module) factor (`CFT/ProfiniteCup/Basic.lean:1174`).

## Why this is needed

The existing torsion-delta bridge is stated over
`profiniteLayerCup (dualSC).X₁ SA.X₃ C (evalPairing SA.X₃ C) (n+1) m hm hq`, whose
module factor `SA.X₃` sits at a POSITIVE degree (`hm : 1 ≤ m`).  The swapped
positive-lc cupHat bridge (`dual-5-2-2-4-3-compat-lc-3-3-2-bridgehat`) needs the
same identification with the module factor at `m = q - 1 ≤ 0` (a non-positive Tate
degree), which `profiniteLayerCup` cannot express (its second factor is read as
ordinary `groupCohomology (Rep.quotientToInvariants B V) m.toNat`, `1 ≤ m`).

## Why it holds at every integer degree

Every ingredient of the existing bridge's proof is already degree-generic — only
the `profiniteLayerCup` wrapper on the LHS second factor forces `1 ≤ m`:

1. `unSurjColumnδFlex'_comp_inclusion_eq_tateδ'`
   (`CFT/ClassFormations/UNSurjectivityColumnFiniteLayerBridge.lean`) — arbitrary `n`;
2. the coefficient-cup interchange (`IsTateCup.functorial`, `TateBase.lean`) and the
   value-level compat square `residualBridge_apply_eq_tau1`
   (`CFT/ProfiniteCup/LayerEvalPairingBridgeTorsion.lean`) — both arbitrary `i m`;
3. `crux_tateδ_naturality`
   (`CFT/ProfiniteCup/LayerDualColumnDeltaNaturality.lean`) — arbitrary `p`.

We therefore restate the middle step (`profiniteLayerCup_evalPairing_bridge_torsion`)
at the bare `tateCup` level — reading the module SECOND factor as
`tateCohomology (Rep.quotientToInvariants SA.X₃ V) m` (Tate, valid at ALL integers), NOT
`groupCohomology (Rep.quotientToInvariants SA.X₃ V) m.toNat`, and the target as
`tateCohomology (Rep.quotientToInvariants C V) ((n+1)+m)` — so no `tateCohomologyIsoGroupCohomology`
/ degree `eqToHom` folds appear.  At `1 ≤ m` this coincides with the existing
`profiniteLayerCup`-level bridge after `profiniteLayerCup_eq_map` /
`profiniteLayerCup_evalPairing_bridge_torsion` (the module fold there is exactly the
`isoGC.inv ≫ eqToHom` that this Tate reading absorbs); at `m ≤ 0` it is directly
consumable by `dual-5-2-2-4-3-compat-lc-3-3-2-bridgehat` after a
`tateCup_graded_comm` swap.

blueprint.tex prop:profinite-cup-compat (ii), prop:profinite-cup-compat-divisible-neg,
cup:delta-both-tate (b), rem:profinite-cup-fingen (freeness on A, A', never A'')
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open TateCohomology (homRep)
open ContinuousCohomology (tensorCoeff fixedRepMap)
open ClassFieldTheory

namespace ContinuousCohomology


variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
variable {SA : ShortComplex (Rep ℤ G)} {C : Rep ℤ G} {V : OpenNormalSubgroup G}
  (hVfix1 : ∀ (m : ↑SA.X₁) (g : (V.toSubgroup : Subgroup G)), SA.X₁.ρ g m = m)
  (hVfix2 : ∀ (m : ↑SA.X₂) (g : (V.toSubgroup : Subgroup G)), SA.X₂.ρ g m = m)
  [Module.Finite ℤ SA.X₁] [Module.Free ℤ SA.X₁]
  [Module.Finite ℤ SA.X₂] [Module.Free ℤ SA.X₂]

/-- **The torsion-end coefficient-cup bridge, at the bare `tateCup` level**
(degree-generic analogue of `profiniteLayerCup_evalPairing_bridge_torsion`, valid at
ALL integers `i m`).

Identical content to `profiniteLayerCup_evalPairing_bridge_torsion` but with the
module SECOND factor read as `tateCohomology (Rep.quotientToInvariants SA.X₃ V) m` (Tate) and the
target as `tateCohomology (Rep.quotientToInvariants C V) (i + m)`, so no `profiniteLayerCup` wrapper
and no `tateCohomologyIsoGroupCohomology` / degree `eqToHom` folds appear — hence no
`1 ≤ m` structural constraint.  The proof is exactly the middle of
`profiniteLayerCup_evalPairing_bridge_torsion`: the two `IsTateCup.functorial` folds
reduce both sides to the common `cruxLeft.X₁` cup, closed by the value-level compat
square (`residualBridge_apply_eq_tau1`).  No freeness on the torsion end `SA.X₃`. -/
-- blueprint.tex prop:profinite-cup-compat (ii) (torsion-end single-term identification)
-- blueprint.tex prop:profinite-cup-compat-divisible-neg
-- blueprint.tex cup:delta-both-tate (b)
-- blueprint.tex rem:profinite-cup-fingen (first-factor carrier re-reading, torsion end)
theorem tateCup_evalPairing_bridge_torsion
    (hSD : groupCohomology.DualLeftExact SA C)
    (hSA_V : (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
      (V.toSubgroup : Subgroup G))).ShortExact)
    (hdiv : LayerUniversalNormsDivisible C)
    [Module.Finite ℤ SA.X₃]
    (i m : ℤ) :
    MonoidalCategory.tensorHom
          ((tateCohomologyFunctor i).map (residualBridge SA C V hSD))
          (𝟙 (tateCohomology (Rep.quotientToInvariants SA.X₃ V.toSubgroup) m)) ≫
        groupCohomology.tateCup (Rep.quotientToInvariants (homRep SA.X₃ C) V.toSubgroup)
            (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
            (Rep.quotientToInvariants C V.toSubgroup)
            (tensorCoeff (homRep SA.X₃ C) SA.X₃ V.toSubgroup ≫
              fixedRepMap ((homRep SA.X₃ C) ⊗ SA.X₃) C (groupCohomology.evalPairing SA.X₃ C)
                V.toSubgroup) i m
      = MonoidalCategory.tensorHom
            ((tateCohomologyFunctor i).map
              (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₁)
            (𝟙 (tateCohomology (Rep.quotientToInvariants SA.X₃ V.toSubgroup) m)) ≫
          groupCohomology.tateCup (cruxRight SA C V).X₁
              (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
              (Rep.quotientToInvariants C V.toSubgroup)
              (groupCohomology.evalPairing (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
                  (layerUniversalNormsRep C V) ≫
                layerUniversalNormsSubtype C V) i m := by
  -- **Value-level compat square** (torsion analogue of the free-side value square);
  -- routes through `residualBridge_apply_eq_tau1`, no carrier iso, no freeness on `SA.X₃`.
  have hφ := residualBridge_tensorCoeff_compat hVfix1 hVfix2 hSD hSA_V hdiv
  -- Fold `residualBridge` into the cup's first factor (functoriality of the Tate cup).
  have hres := (groupCohomology.tateCup_isTateCup (k := ℤ) (G := G ⧸ V.toSubgroup)).functorial
      (residualBridge SA C V hSD) (𝟙 (Rep.quotientToInvariants SA.X₃ V.toSubgroup))
      (𝟙 (Rep.quotientToInvariants C V.toSubgroup))
      (MonoidalCategory.tensorHom (residualBridge SA C V hSD)
          (𝟙 (Rep.quotientToInvariants SA.X₃ V.toSubgroup)) ≫
        (tensorCoeff (homRep SA.X₃ C) SA.X₃ V.toSubgroup ≫
          fixedRepMap ((homRep SA.X₃ C) ⊗ SA.X₃) C (groupCohomology.evalPairing SA.X₃ C)
            V.toSubgroup))
      (tensorCoeff (homRep SA.X₃ C) SA.X₃ V.toSubgroup ≫
        fixedRepMap ((homRep SA.X₃ C) ⊗ SA.X₃) C (groupCohomology.evalPairing SA.X₃ C) V.toSubgroup)
      (by rw [Category.comp_id]) i m
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.comp_id] at hres
  -- Fold `cruxHom.τ₁` into block-10-5-2's cup (functoriality of the Tate cup).
  have hres_tau := (groupCohomology.tateCup_isTateCup (k := ℤ) (G := G ⧸ V.toSubgroup)).functorial
      (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₁ (𝟙 (Rep.quotientToInvariants SA.X₃ V.toSubgroup))
      (𝟙 (Rep.quotientToInvariants C V.toSubgroup))
      (MonoidalCategory.tensorHom (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₁
          (𝟙 (Rep.quotientToInvariants SA.X₃ V.toSubgroup)) ≫
        (groupCohomology.evalPairing (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
            (layerUniversalNormsRep C V) ≫
          layerUniversalNormsSubtype C V))
      (groupCohomology.evalPairing (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
          (layerUniversalNormsRep C V) ≫
        layerUniversalNormsSubtype C V)
      (by rw [Category.comp_id]) i m
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.comp_id] at hres_tau
  -- Reduce both sides to the common `cruxLeft.X₁` cup, then close by the compat square.
  rw [hres, hres_tau, hφ]

set_option backward.isDefEq.respectTransparency false in
/-- **Degree-generic, `tateCup`-level torsion-delta bridge** (the deliverable of
`dual-5-2-2-4-3-compat-lc-3-3-2-bridgehat-1`): the arbitrary-integer-degree
analogue of `profiniteLayerCup_evalPairing_bridge_torsion_delta`, with the dualiser
`(dualSC).X₁` FIRST factor at Tate degree `n+1` carrying the universal-norm-column
dual `δ` and the module `SA.X₃` SECOND factor at an ARBITRARY integer degree `m`
(no `1 ≤ m`).

The finite/layer Tate cup — with its first (internal-Hom) factor fed through the
dual-over-`C` universal-norm column connecting map `unSurjColumnδFlex'` followed by
the residual layer inclusion — equals block-10-5-2's first `tateCup` term, whose
first factor is read through `cruxHom.τ₃` (the `jHom_{X₁}` free-leg carrier bridge)
into block-10-5-2's connecting map `TateCohomology.δ (dualSC_layerUniversalNorms_shortExact …)`
(`= TateCohomology.δ (cruxRight_shortExact hSA_V hdiv)`).  Both sides read the module factor as
`tateCohomology (Rep.quotientToInvariants SA.X₃ V) m` and the target as
`tateCohomology (Rep.quotientToInvariants C V) ((n+1)+m)`; no `tateCohomologyIsoGroupCohomology` /
degree `eqToHom` folds appear.

Assembled from `unSurjColumnδFlex'_comp_inclusion_eq_tateδ'`,
`tateCup_evalPairing_bridge_torsion` and `crux_tateδ_naturality` — exactly the
assembly of `profiniteLayerCup_evalPairing_bridge_torsion_delta` with the middle step
taken at the bare `tateCup` level.  No freeness on the torsion end `SA.X₃`. -/
-- blueprint.tex prop:profinite-cup-compat (ii) (torsion-end term1 identification, degree-generic)
-- blueprint.tex prop:profinite-cup-compat-divisible-neg
-- blueprint.tex cup:delta-both-tate (b)
-- blueprint.tex rem:profinite-cup-fingen (first-factor carrier re-reading, torsion end)
theorem tateCup_evalPairing_bridge_torsion_delta
    (hSD : groupCohomology.DualLeftExact SA C)
    (hV : UNNormImageSurjAt (groupCohomology.dualSC SA C).X₂ (groupCohomology.dualSC SA C).X₃
      (groupCohomology.dualSC SA C).g V)
    (hSA_V : (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
      (V.toSubgroup : Subgroup G))).ShortExact)
    (hdiv : LayerUniversalNormsDivisible C)
    [Module.Finite ℤ SA.X₃]
    (n m : ℤ) :
    MonoidalCategory.tensorHom
          (unSurjColumnδFlex' (groupCohomology.dualSC SA C).X₁ (groupCohomology.dualSC SA C).X₂
              (groupCohomology.dualSC SA C).X₃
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
          (𝟙 (tateCohomology (Rep.quotientToInvariants SA.X₃ V.toSubgroup) m)) ≫
        groupCohomology.tateCup (Rep.quotientToInvariants (homRep SA.X₃ C) V.toSubgroup)
            (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
            (Rep.quotientToInvariants C V.toSubgroup)
            (tensorCoeff (homRep SA.X₃ C) SA.X₃ V.toSubgroup ≫
              fixedRepMap ((homRep SA.X₃ C) ⊗ SA.X₃) C (groupCohomology.evalPairing SA.X₃ C)
                V.toSubgroup) (n + 1) m
      = MonoidalCategory.tensorHom
            ((tateCohomologyFunctor n).map
                (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₃ ≫
              TateCohomology.δ (cruxRight_shortExact hSA_V hdiv) n)
            (𝟙 (tateCohomology (Rep.quotientToInvariants SA.X₃ V.toSubgroup) m)) ≫
          groupCohomology.tateCup (cruxRight SA C V).X₁
              (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
              (Rep.quotientToInvariants C V.toSubgroup)
              (groupCohomology.evalPairing (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
                  (layerUniversalNormsRep C V) ≫
                layerUniversalNormsSubtype C V) (n + 1) m := by
  -- (1) Rewrite the LHS first factor into `TateCohomology.δ (cruxLeft) n ≫ map (residualBridge …)`.
  have hrw :
      unSurjColumnδFlex' (groupCohomology.dualSC SA C).X₁ (groupCohomology.dualSC SA C).X₂
          (groupCohomology.dualSC SA C).X₃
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
  -- (2) The bare `tateCup`-level single-term torsion bridge (with `i := n + 1`).
  have hbridge := tateCup_evalPairing_bridge_torsion hVfix1 hVfix2 hSD hSA_V hdiv (n + 1) m
  -- (3) The crux naturality square, moving `TateCohomology.δ` past `cruxHom.τ₁`.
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
