/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateCorCoinvariants

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyIndIsoCoinf

public import CFT.RepresentationTheory.Homological.ContCohomology.ShapiroHomologyIsoNegBridge


/-!
# Coinvariants-side coinflation/Shapiro compatibility square (route B)

This module proves the **coind/`shapiroHomologyIsoNeg`-side** analogue of the
Ind-side square `indIso_coinflation_corLayer_compat`
(`HomologyIndIsoCoinf.lean`).  For a finite group `Q`, subgroups `K N : Subgroup Q`
with `N` normal and `N ≤ K`, coefficients `B : Rep k Q`, degree `n ≥ 1` and
`i = -(n+1)`, it establishes that `coinflationHomology` intertwines the
negative-degree homology Shapiro iso `shapiroHomologyIsoNeg` on the two ambient
groups (`Q` on the coind side, `K` on the res side) across the `corLayerEquiv K N`
relabel and the `coindCoinvIso` coefficient identification.

This is sub-square **(B)** of the negative-degree deflation/Shapiro square.  The
proof transports the already-proven Ind-side square along the finite-index
identification `Rep.indCoindIso : ind ≅ coind`, using:

* the Shapiro homology bridge `shapiroHomologyIsoNeg_hom_eq_indIso`
  (`ShapiroHomologyIsoNegBridge.lean`) — rewrites each Tate-duality Shapiro iso
  as the classical `groupHomology.indIso` transported by `indCoindIso`;
* coefficient naturality of `coinflationHomology` (`coinflationHomology_naturality`);
* coefficient naturality of `groupHomology.indIso` (`groupHomology.indIso_naturality`)
  and of `Rep.indCoindIso` (`Rep.indCoindNatIso`);
* the definition of `coindCoinvIso` as the `indCoindIso`-conjugate of the Ind-side
  base-change iso `quotientToCoinvariantsIndCorLayerIso`.

-- blueprint.tex profinite-cohom:functor-limit (c)
-/

@[expose] public section

open CategoryTheory Rep Representation TateCohomology

namespace ContinuousCohomology

universe u

-- Route P (p15-finite-refactor-6-4): hypothesis binder [Fintype Q] -> [Finite Q];
-- enumerations are supplied by the proof-internal Fintype.ofFinite local instances below.
variable {k Q : Type u} [CommRing k] [Group Q] [Finite Q]
  (B : Rep k Q) (K N : Subgroup Q) [N.Normal]

-- The Ind-side square, restated in `indIso.inv` normal form.  Declared *before* the
-- `Fintype.ofFinite` local instances below: this Ind-side statement needs no `Fintype`, and
-- keeping the noncomputable `Fintype.ofFinite` instances out of scope stops the elaborator
-- from unfolding them while `whnf`-reconciling the `coinflation`/`quotientToCoinvariants (Ind _)`
-- seam.  MEASURED (`#count_heartbeats in`): 718 heartbeats -- the iso-lemma rearrangement plus
-- `exact E` is cheap, so no `maxHeartbeats` override is needed (default 200000 suffices),
-- and the default `maxRecDepth` suffices too (re-measured 2026-10).
-- blueprint.tex profinite-cohom:functor-limit (c) (Ind-side square, `indIso.inv` normal form)
omit [Finite Q] in
/-- The Ind-side square `indIso_coinflation_corLayer_compat` rearranged into the
`indIso.inv` normal form consumed (via `reassoc`) by the coind-side square.  Uses opaque
`DecidableEq` binders (rather than `open Classical`) so the elaborator does not unfold a
`Classical.propDecidable` instance while `whnf`-reconciling the coinflation seam. -/
theorem indIso_coinflation_corLayer_compat_invForm [DecidableEq Q] [DecidableEq (Q ⧸ N)]
    (n : ℕ) :
    (groupHomology.indIso K (Rep.res K.subtype B) n).inv
        ≫ coinflationHomology (Rep.ind.{_, _, _, u} K.subtype (Rep.res K.subtype B)) N n
        ≫ groupHomology.map (MonoidHom.id (Q ⧸ N))
            (quotientToCoinvariantsIndCorLayerIso B N K).hom n
      = coinflationHomology (Rep.res K.subtype B) (N.subgroupOf K) n
        ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K N)
            (corLayerCoinvCompatIso B N K) n).hom
        ≫ (groupHomology.indIso (corLayerSubgroup K N) (corLayerCoinvCoeff B N K) n).inv := by
  have E := indIso_coinflation_corLayer_compat B N K n
  rw [Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, Iso.eq_comp_inv,
    Category.assoc, Category.assoc]
  exact E

noncomputable local instance instFintypeKCoindIsoCoinf : Fintype ↥K := Fintype.ofFinite _
noncomputable local instance instFintypeQuotNCoindIsoCoinf : Fintype (Q ⧸ N) := Fintype.ofFinite _
noncomputable local instance instFintypeCorLayerCoindIsoCoinf :
    Fintype ↥(corLayerSubgroup K N) := Fintype.ofFinite _

/-- The compatible coefficient iso feeding the `K`-side relabel on the
coinvariants/coind route: `Rep.res (corLayerEquiv K N) (Res(B_N)) ≅ (Res_K B)_{N∩K}`.

It is `corLayerCoinvCompatIso` (which lands on the Ind-side coefficient
`corLayerCoinvCoeff B N K`) precomposed with the coefficient identification
`corLayerCoinvCoeffIso : corLayerCoinvCoeff B N K ≅ Res(B_N)`, so its codomain
matches the input of `shapiroHomologyIsoNeg` on the layer side. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (corLayerEquiv relabel, coind route)
@[implicit_reducible]
noncomputable def corLayerCoinvShapiroCompatIso (hNK : N ≤ K) :
    Rep.res (corLayerEquiv K N).toMonoidHom
        (Rep.res (corLayerSubgroup K N).subtype (quotientToCoinvariants B N))
      ≅ quotientToCoinvariants (Rep.res K.subtype B) (N.subgroupOf K) :=
  (Rep.resFunctor (corLayerEquiv K N).toMonoidHom).mapIso (corLayerCoinvCoeffIso hNK).symm
    ≪≫ corLayerCoinvCompatIso B N K

-- blueprint.tex profinite-cohom:functor-limit (c) (coindCoinvIso hom normal form)
set_option maxHeartbeats 400000 in
-- MEASURED (`#count_heartbeats in`): 326146 heartbeats.  The cost is the *statement*, not the
-- `rfl`: elaborating just the first composite `(quotientToCoinvariantsFunctor k N).map _ ≫
-- (quotientToCoinvariantsIndCorLayerIso B N K).hom` costs 238164 heartbeats on its own, because
-- Mathlib's `(quotientToCoinvariantsFunctor k N).obj X` only meets `X.quotientToCoinvariants N`
-- after unfolding the functor (no `_obj` simp lemma upstream).  A structural
-- `simp only [coindCoinvIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]` does not help.
open Classical in
/-- Unfolded description of `(coindCoinvIso hNK).hom` into its four `groupHomology`-free
`Rep`-level factors. -/
theorem coindCoinvIso_hom (hNK : N ≤ K) :
    (coindCoinvIso B K N hNK).hom
      = (quotientToCoinvariantsFunctor k N).map (Rep.indCoindIso (Rep.res K.subtype B)).inv
        ≫ (quotientToCoinvariantsIndCorLayerIso B N K).hom
        ≫ (Rep.indCoindIso (corLayerCoinvCoeff B N K)).hom
        ≫ (coindFunctor k (corLayerSubgroup K N).subtype).map (corLayerCoinvCoeffIso hNK).hom := by
  rfl

/-! ### Coefficient-level naturality helpers (extracted so each has its own budget). -/

-- blueprint.tex profinite-cohom:functor-limit (c) (compatible-pair relabel, `φ_sh` vs `φ_ind`)
omit [Finite Q] in
/-- The Shapiro-side compatible-pair relabel iso `φ_sh` factors `φ_ind` through the
coefficient iso `corLayerCoinvCoeffIso` (`J`); on homology the two relabels differ by
`groupHomology.map (id) J.hom`. -/
theorem groupHomologyIsoOfCompatiblePair_corLayerCoinvShapiro_hom (hNK : N ≤ K) (n : ℕ) :
    (groupHomologyIsoOfCompatiblePair (corLayerEquiv K N)
          (corLayerCoinvShapiroCompatIso B K N hNK) n).hom
      = (groupHomologyIsoOfCompatiblePair (corLayerEquiv K N)
          (corLayerCoinvCompatIso B N K) n).hom
        ≫ groupHomology.map (MonoidHom.id (corLayerSubgroup K N))
            (corLayerCoinvCoeffIso hNK).hom n := by
  have hcompat : (corLayerCoinvCompatIso B N K).inv
        ≫ (Rep.resFunctor (corLayerEquiv K N).toMonoidHom).map (corLayerCoinvCoeffIso hNK).hom
      = (𝟙 (quotientToCoinvariants (Rep.res K.subtype B) (N.subgroupOf K)))
        ≫ (corLayerCoinvShapiroCompatIso B K N hNK).inv := by
    rw [Category.id_comp, corLayerCoinvShapiroCompatIso]
    simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv]
  have h := groupHomologyIsoOfCompatiblePair_hom_naturality (corLayerEquiv K N)
      (corLayerCoinvCompatIso B N K) (corLayerCoinvShapiroCompatIso B K N hNK)
      (corLayerCoinvCoeffIso (B := B) (K := K) (N := N) hNK).hom (𝟙 _) hcompat n
  simp only [groupHomology.map_id, Category.id_comp] at h
  exact h.symm


open Classical in
/-- `Rep.indCoindIso` coefficient naturality (naturality of Mathlib's `Rep.indCoindNatIso`) for
the corestriction-layer coefficient iso `J = corLayerCoinvCoeffIso`: `Ind J` followed by the
`Ind ≅ Coind` identification equals the identification followed by `Coind J`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (coind side: `indCoindIso` naturality in `J`)
theorem indMap_corLayerCoinvCoeffIso_comp_indCoindIso (hNK : N ≤ K) :
    Rep.indMap (corLayerSubgroup K N).subtype
          (corLayerCoinvCoeffIso (B := B) (N := N) (K := K) hNK).hom
        ≫ (Rep.indCoindIso
            (Rep.res (corLayerSubgroup K N).subtype (B.quotientToCoinvariants N))).hom
      = (Rep.indCoindIso (corLayerCoinvCoeff B N K)).hom
        ≫ (coindFunctor k (corLayerSubgroup K N).subtype).map
            (corLayerCoinvCoeffIso (B := B) (N := N) (K := K) hNK).hom := by
  have hn := (Rep.indCoindNatIso k (corLayerSubgroup K N)).hom.naturality
    (corLayerCoinvCoeffIso (B := B) (N := N) (K := K) hNK).hom
  simpa only [Rep.indCoindNatIso_hom_app, Rep.indFunctor_map] using hn

-- The `Ind`/coind coinvariants coefficient objects make the composition seams in this
-- statement genuinely expensive; disabling backward transparency-respecting defeq
-- (as in the Ind-side square `indIso_coinflation_corLayer_compat`) keeps these seam checks
-- cheap.  MEASURED (`#count_heartbeats in`): 482790 heartbeats -- genuine statement-size
-- cost (stable across builds; unchanged when the tail `convert` became `exact`), exceeding
-- 400000, so the 400000 ceiling fails and the next `2^k*200000` step (800000) is required.
-- Without `respectTransparency false` the first `groupHomology.map_id_comp` rewrite already
-- fails: the intermediate object `(quotientToCoinvariantsFunctor k N).obj (Rep.ind …)` matches
-- `quotientToCoinvariants (Rep.ind …)` only by unfolding Mathlib's functor.  This is a
-- Shapiro/coinflation defeq, not a cup degree-cast/seam pattern, so the TRANSPORT-API
-- operations do not apply.
set_option maxHeartbeats 800000 in
-- measured 482790 heartbeats (see the comment above): statement-size cost, not a loop
set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- **Coinvariants-side coinflation/Shapiro compatibility square (route B).**

`coinflationHomology` intertwines `shapiroHomologyIsoNeg` on the two ambient
groups via the `corLayerEquiv K N` relabel and the `coindCoinvIso` coefficient
identification.  The coind/`shapiroHomologyIsoNeg`-side analogue of the Ind-side
square `indIso_coinflation_corLayer_compat`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (coinflation-Shapiro square, coind side)
-- Length (~60 lines, about half comments; ~30 tactic lines). Necessary? Yes: the square has
-- three factors per side and each of the three steps (Shapiro via `indIso`, the Ind-side
-- square, the coind-side coefficient naturality) is one rewrite group. Extracted: the
-- Ind-side square (`indIso_coinflation_corLayer_compat_invForm`), the relabel factorisation
-- (`groupHomologyIsoOfCompatiblePair_corLayerCoinvShapiro_hom`) and the `indCoindIso`
-- naturality (`indMap_corLayerCoinvCoeffIso_comp_indCoindIso`); what is left is assembly.
-- Construction: no CFT definition is at fault (the declared seam is upstream, the
-- `DecidableEq (Q ⧸ N)` presentations of Mathlib's `indIso`). Strategy: not circular.
theorem coindCoinvIso_coinflation_shapiro_compat (hNK : N ≤ K)
    (i : ℤ) (n : ℕ) (hmn : i = -(n + 1)) [NeZero n] :
    (shapiroHomologyIsoNeg (Rep.res K.subtype B) i n hmn).hom
      ≫ coinflationHomology (Rep.coind K.subtype (Rep.res K.subtype B)) N n
      ≫ groupHomology.map (MonoidHom.id (Q ⧸ N)) (coindCoinvIso B K N hNK).hom n
    = coinflationHomology (Rep.res K.subtype B) (N.subgroupOf K) n
      ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K N)
          (corLayerCoinvShapiroCompatIso B K N hNK) n).hom
      ≫ (shapiroHomologyIsoNeg
          (Rep.res (corLayerSubgroup K N).subtype (quotientToCoinvariants B N)) i n hmn).hom := by
  -- NOTE: we deliberately do NOT invoke the `classical` tactic here.  The enclosing
  -- `open Classical in` already supplies the *global* `Classical.propDecidable`-derived
  -- `DecidableEq (Q ⧸ N)`, which is exactly the instance baked into the `indIso` occurrences
  -- produced by `shapiroHomologyIsoNeg_hom_eq_indIso`, `indIso_coinflation_corLayer_compat_invForm`
  -- and `groupHomology.indIso_naturality` (all `open Classical`).  Adding `classical` would
  -- introduce a *local* instance that shadows the global one for the `invForm` application,
  -- leaving two defeq-but-syntactically-distinct `DecidableEq` representations that make the
  -- final `indIso`-naturality `exact` whnf-loop past the heartbeat budget.
  -- (0) rewrite both Shapiro isos via the classical `indIso` bridge, and unfold `coindCoinvIso`.
  rw [shapiroHomologyIsoNeg_hom_eq_indIso B K i n hmn,
    shapiroHomologyIsoNeg_hom_eq_indIso (quotientToCoinvariants B N) (corLayerSubgroup K N) i n hmn,
    coindCoinvIso_hom B K N hNK]
  -- Homology-level cancellation of the `indCoindIso.hom`/`.inv` pair over `Q`.
  have hcanc : groupHomology.map (MonoidHom.id Q) (Rep.indCoindIso (Rep.res K.subtype B)).hom n
        ≫ groupHomology.map (MonoidHom.id Q) (Rep.indCoindIso (Rep.res K.subtype B)).inv n
      = 𝟙 (groupHomology (Rep.ind K.subtype (Rep.res K.subtype B)) n) := by
    rw [← groupHomology.map_id_comp, Iso.hom_inv_id, groupHomology.map_id]
  -- (1) peel `F1`, slide `coinflation` past `map (id) (indCoindIso C).inv`, then cancel.
  simp only [Category.assoc]
  rw [groupHomology.map_id_comp]
  rw [reassoc_of% coinflationHomology_naturality N n
      (Rep.indCoindIso (Rep.res K.subtype B)).inv]
  rw [reassoc_of% hcanc]
  -- (2) split `F2`, then apply the Ind-side square (`invForm`) to collapse the ind prefix.
  rw [groupHomology.map_id_comp]
  rw [reassoc_of% indIso_coinflation_corLayer_compat_invForm B K N n]
  -- (3) rewrite the coind-side relabel/Shapiro via the coefficient naturalities.
  rw [groupHomologyIsoOfCompatiblePair_corLayerCoinvShapiro_hom B K N hNK n]
  simp only [Category.assoc]
  -- Remaining: the coind-side coefficient-naturality reconciliation.  Both goal sides are now
  -- `coinfl ≫ gHIoCP φ_ind ≫ …`; what remains is to slide `map J` across `(indIso _ RQ).inv`
  -- (Shapiro `indIso` inverse coefficient naturality) and then across `(indCoindIso RQ).hom`
  -- (`indCoindIso` coefficient naturality, `hcoind`), landing `J` on the coind coefficient.
  -- The two `indIso`s met here (from the `coindCoinvIso_hom`-unfolded goal and from
  -- `groupHomology.indIso_naturality`) are defeq but carry different `DecidableEq (Q ⧸ N)`
  -- representations, reconciled at the end by a `Subsingleton.elim` instance rewrite.
  -- Peel the two common prefix factors (`coinflationHomology`, `gHIoCP φ_ind`).
  refine congrArg (coinflationHomology (Rep.res K.subtype B) (N.subgroupOf K) n ≫ ·) ?_
  refine congrArg
    ((groupHomologyIsoOfCompatiblePair (corLayerEquiv K N)
        (corLayerCoinvCompatIso B N K) n).hom ≫ ·) ?_
  -- Shapiro `indIso` coefficient naturality (Mathlib-free objectwise `indIso`, proved as
  -- `groupHomology.indIso_naturality`).
  have h := groupHomology.indIso_naturality (corLayerSubgroup K N)
    (corLayerCoinvCoeffIso (B := B) (N := N) (K := K) hNK).hom n
  -- (hcoind) `Rep.indCoindIso` coefficient naturality (naturality of `indCoindNatIso`).
  have hcoind := indMap_corLayerCoinvCoeffIso_comp_indCoindIso B K N hNK
  -- Assemble: replace the coind coefficient `F3 ≫ F4` by `indMap J ≫ (indCoindIso RQ).hom`
  -- (`hcoind`, keeping the `map` argument a concrete composite so no res-target metavariable
  -- appears), split via `map_id_comp`, and reduce the leading two-factor `indIso` slide to
  -- exactly `groupHomology.indIso_naturality` by iso cancellation.
  rw [← hcoind, groupHomology.map_id_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  -- The goal carries Mathlib's `QuotientGroup` `DecidableEq (Q ⧸ N)` instance where `h` (from
  -- `groupHomology.indIso_naturality`) carries `Classical.propDecidable`; unify the two by a
  -- genuine `Subsingleton.elim` rewrite (TechDebt §8) so the tail is a plain `exact h`.
  rw [show (QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem N :
      DecidableEq (Q ⧸ N)) = fun a b => Classical.propDecidable (a = b) from Subsingleton.elim _ _]
  exact h

end ContinuousCohomology
