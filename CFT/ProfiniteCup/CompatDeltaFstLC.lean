/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCup.CompatDeltaFstLCCore
import CFT.ClassFormations.FlexibilityProjectionNaturality
import CFT.ClassFormations.TateLESBoundaryPeel
import CFT.ClassFormations.TateLESBoundaryPeelZero

/-!
# `prop:profinite-cup-compat` (iv), first variable — level-compact branch

This module hosts the level-compact branch of the first-variable δ-compatibility
of the profinite cup, `profiniteCup_compat_delta_fst_lc` and its two per-layer
kernels (`…_lc_perU`, `…_lc_perU_fine`).  It is separated out of
`CFT/ProfiniteCup/Compat.lean` because the residual negative-connecting-map core
of the fine-level kernel is discharged by the single-cofinal-`V` core
`profiniteLayerCup_delta_fst_lc_core` (`CompatDeltaFstLCCore.lean`), which is
*downstream* of `Compat.lean`: `Compat.lean` cannot consume it, so the fine-level
kernel and its callers live here instead.

The three theorems mirror the finitely-generated branch
`profiniteCup_compat_delta_fst_fg(_perU)(_fine)` verbatim, with the f.g.
connecting map `tateProfiniteδNeg SA …` replaced by the level-compact
universal-norm connecting map `CFT.ClassFormations.tateδLES SA.X₁ … (i-1) …`.

* `…_lc_perU_fine` — the same per-`U` identity with `U ≤ UC` (the target SES
  `SC` trivialized).  Its residual negative-connecting-map core is descended over
  the cofinal `unNormImageSurjProperty` subcategory to the single-cofinal-`V`
  core.
* `…_lc_perU` — the general per-`U` identity, reduced to `…_fine` by refining `U`
  to `W = U ⊓ UC` (`colimit.w`).
* `…_lc` — the SES statement, obtained by joint-epi descent over the positive
  factor (`tensor_tateProfiniteι_hom_ext`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CFT.Foundations CFT.Cup CFT.ProfiniteCohomology
open CFT.ClassFormations

namespace CFT.ProfiniteCup

section CompatDelta

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Degree-cast coherence for the positive-degree coprojection** (local copy of
the `Compat.lean`/`Basic.lean` `tateProfiniteι_deg_cast`, which is `private` to
those modules): `tateProfiniteι` intertwines the `groupCohomology`-level and
`tateProfinite`-level degree-reindexing `eqToHom`s. -/
private lemma tateProfiniteι_deg_cast (X : Rep ℤ G) {a b : ℤ} (hab : a = b)
    (ha : ¬ a ≤ 0) (hb : ¬ b ≤ 0) (W : OpenNormalSubgroup G) :
    tateProfiniteι X a ha W ≫ eqToHom (congrArg (tateProfinite X) hab)
      = eqToHom (congrArg
            (fun d : ℤ => groupCohomology (Rep.quotientToInvariants X (W : Subgroup G))
                d.toNat) hab)
          ≫ tateProfiniteι X b hb W := by
  subst hab
  simp

/-- **LHS negative-source descent through the universal-norm layer.**

Resolves the domain-mismatch that obstructs the level-compact first-variable
δ-Leibniz descent (the residual `sorry` of
`profiniteCup_compat_delta_fst_lc_perU_fine`): the profinite Tate-limit
projection `tateProfiniteπ A i U` (landing in `Ĥⁱ(G/U, A^U)`) factors, at any
level `V ≤ U`, through the universal-norm layer `\UN_V(A)` — via the flexibility
isomorphism (`cf:flexibility`) and the layerwise inclusion
`layerUniversalNormsSubtype A V : \UN_V(A) ↪ A^V` — followed by the deflation
transition `V → U`.

This is the canonical, choice-free bridge that lets the descent land the LHS
negative source on the same `Ĥⁱ(\UN_V(A))`-domain as the single-cofinal-`V` core
`profiniteLayerCup_delta_fst_lc_core`, whose LHS coefficient is exactly
`(tateCohomologyFunctor i).map (layerUniversalNormsSubtype A V)`.  It combines
`flexibility_hom_comp_flexibilityLimitπ_comp_inclusion` (the `cf:flexibility`
projection-naturality identity `flexibility.hom ≫ flexibilityLimitπ V ≫
map (inclusion V) = tateProfiniteπ A V`, which recovers the projection *exactly* —
no injectivity of the layer inclusion is needed) with the limit-cone
compatibility `tateProfiniteπ_comp_transition` (`π V ≫ transition = π U`).  The
`(univNormFamily A).inclusion V = layerUniversalNormsSubtype A V` identification
is definitional (`Rep.subtype` on `layerUniversalNorms A V`). -/
-- blueprint.tex cf:flexibility (projection naturality recovers `tateProfiniteπ`),
--   threaded with prop:profinite-cup-compat (iv) (LHS negative-source UN-layer descent)
theorem tateProfiniteπ_eq_flexibility_univNormLayer_transition
    (A : Rep ℤ G) (hlc : CFT.ClassFormations.IsLevelCompact A) (i : ℤ) (hi : i ≤ -1)
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    ((CFT.ClassFormations.flexibility hlc (CFT.ClassFormations.univNormFamily A)
            (fun W => CFT.ClassFormations.layerUniversalNorms_isClosed hlc W) hi).hom
        ≫ (CFT.ClassFormations.univNormFamily A).flexibilityLimitπ i hi V
        ≫ (tateCohomologyFunctor i).map
            (CFT.ClassFormations.layerUniversalNormsSubtype A V))
        ≫ tateProfiniteTransition A hVU i (by omega)
      = tateProfiniteπ A i (by omega) U := by
  have hincl : (CFT.ClassFormations.univNormFamily A).inclusion V
      = CFT.ClassFormations.layerUniversalNormsSubtype A V := rfl
  rw [← hincl,
    CFT.ClassFormations.flexibility_hom_comp_flexibilityLimitπ_comp_inclusion
      hlc (CFT.ClassFormations.univNormFamily A)
      (fun W => CFT.ClassFormations.layerUniversalNorms_isClosed hlc W) hi V,
    tateProfiniteπ_comp_transition A i (by omega) hVU]

omit [TotallyDisconnectedSpace G] in
/-- **Degree-cast coherence for the profinite Tate-limit projection.**  For a
degree cast `a = b`, the layer projection `tateProfiniteπ A a V` commutes past the
`eqToHom` degree casts on its source (`tateProfinite A a = tateProfinite A b`) and
target (`Ĥᵃ(G/V,A^V) = Ĥᵇ(G/V,A^V)`).  Used to reconcile the `(i-1)+1` vs `i` degree
bookkeeping between the `tateδLESNeg`-peel target layer and the goal's `tateδLES`
target layer. -/
-- blueprint.tex profinite-cohom:tate-profinite (limit projection, degree-cast coherence)
theorem tateProfiniteπ_cast (A : Rep ℤ G) {a b : ℤ} (hab : a = b)
    (ha : a ≤ 0) (hb : b ≤ 0) (V : OpenNormalSubgroup G) :
    tateProfiniteπ A a ha V ≫ eqToHom (by rw [hab])
      = eqToHom (by rw [hab]) ≫ tateProfiniteπ A b hb V := by
  subst hab; simp

-- **Connecting-map peel+bridge core (`hπR`) of the RHS one-sided cofinal descent**
-- (task `profinite-cup-8-6-1-1-2-6-1`).  The negative descent prefix `descentNeg`
-- (flexibility iso ≫ universal-norm flexibility-limit projection at `V`), post-composed
-- with the core negative representative `negRep` (the finite-layer `tateδ` of the
-- `\UN`-column bridged to the fixed-point layer) and the `SA.X₁`-transition `V → U`,
-- recovers the goal's peeled negative side `tateδLES ≫ e ≫ π_{SA.X₁ i} U`.
--
-- The proof branches on `i` (both `set` sides written out explicitly here so the
-- result can be applied by `exact` against the `set` abbreviations of the caller):
-- * `i ≤ -1` (`n = i-1 ≤ -2`): `tateδLES_of_lt` then the negative peel
--   `tateδLESNeg_comp_π`, folded through the `-2-1` finite-layer bridge
--   `unSurjColumnδFlex'_comp_inclusion_eq_tateδ'` and the `tateProfiniteπ_cast`
--   degree-cast coherence into `negRep`;
-- * `i = 0` (`n = -1`): the terminal peel `tateδLESZero_comp_π`, folded through the
--   `-2-4` zero bridge `unSnakeδFactored_zero_bridge_eq_tateδ` into the SAME `negRep`.
-- Both branches use that `(univNormFamily A).flexibilityLimitπ` is defeq
-- `(unUnivNormFamily A).flexibilityLimitπ`, and that the cofinal-subcategory object
-- `⟨V, hVsurj⟩` deflates to `V`.
-- blueprint.tex cf:tate-les-lc(i) (level-U peel of the connecting map δⁱ⁻¹, RHS descent core)
-- Length (~120 lines): intrinsic -- two branches (`i < 0`, `i = 0`), each one cited peel lemma
-- (`tateδLESNeg_comp_π` / `tateδLESZero_comp_π`) and one cited finite-layer bridge
-- (`unSurjColumnδFlex'_comp_inclusion_eq_tateδ'` / `unSnakeδFactored_zero_bridge_eq_tateδ`).
-- Most of the length is the explicit types of `hpeel'`, `hpeelZ`, `hbridgeZ`: they restate the
-- cited lemmas at the plain level `V`, where the lemmas are stated at the cofinal object
-- `(unNormImageSurjProperty …).ι.obj ⟨V, hVsurj⟩` over `unUnivNormFamily`; dropping the ascriptions
-- breaks the next `rw` ("did not find an occurrence of the pattern", checked). Extraction: the
-- fix is plain-`V` corollaries of those ClassFormations lemmas (task `port-profinitecup-l48-1-1`),
-- not a lemma local to this proof. Strategy direct, not circular.
theorem profiniteCup_hπR_core
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact)
    (hA' : CFT.ClassFormations.IsLevelCompact SA.X₁)
    (hAmid : CFT.ClassFormations.IsLevelCompact SA.X₂)
    (hA'' : CFT.ClassFormations.IsLevelCompact SA.X₃)
    (hcf : CFT.ClassFormations.IsContinuousFixedMap hA' hAmid SA.f)
    (hcg : CFT.ClassFormations.IsContinuousFixedMap hAmid hA'' SA.g)
    (hLC : CFT.ClassFormations.UNSurjHyp SA.X₂ SA.X₃ SA.g)
    (i : ℤ) (hi : i ≤ 0)
    (V U : OpenNormalSubgroup G)
    (hVsurj : CFT.ClassFormations.UNNormImageSurjAt SA.X₂ SA.X₃ SA.g V)
    (hVUsub : (V : Subgroup G) ≤ (U : Subgroup G)) :
    ((CFT.ClassFormations.flexibility hA'' (CFT.ClassFormations.univNormFamily SA.X₃)
            (fun W => CFT.ClassFormations.layerUniversalNorms_isClosed hA'' W)
            (show (i - 1) ≤ -1 by omega)).hom
          ≫ (CFT.ClassFormations.univNormFamily SA.X₃).flexibilityLimitπ (i - 1) (by omega) V)
        ≫ (TateCohomology.δ
                (CFT.ClassFormations.unSurjColumn_shortExact SA.X₂ SA.X₃ SA.g V hVsurj) (i - 1)
              ≫ (tateCohomologyFunctor ((i - 1) + 1)).map
                  ((CFT.ClassFormations.unSurjColumnResidualLayerRepIso SA.X₁ SA.X₂ SA.X₃
                      SA.f SA.g SA.zero (CFT.Foundations.shortExact_function_exact hSA)
                      ((Rep.mono_iff_injective _).1 hSA.mono_f) V).inv
                    ≫ (CFT.ClassFormations.flexibleFamilyResidual SA.X₁ SA.X₂ SA.X₃ SA.f SA.g
                        SA.zero (CFT.Foundations.shortExact_function_exact hSA)
                        ((Rep.mono_iff_injective _).1 hSA.mono_f)).inclusion V)
              ≫ eqToHom (show
                  tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) ((i - 1) + 1)
                    = tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) i by
                  rw [show (i - 1) + 1 = i from by ring]))
        ≫ tateProfiniteTransition SA.X₁ hVUsub i hi
      = CFT.ClassFormations.tateδLES SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
            (CFT.Foundations.shortExact_function_exact hSA)
            ((Rep.mono_iff_injective SA.f).1 hSA.mono_f)
            hA' hAmid hA'' hcf hcg hLC (i - 1) (by omega)
          ≫ eqToHom (by rw [show (i - 1) + 1 = i from by ring])
          ≫ tateProfiniteπ SA.X₁ i hi U := by
  set descentNeg :
      tateProfinite SA.X₃ (i - 1) ⟶
        (tateCohomologyFunctor (i - 1)).obj
          (CFT.ClassFormations.layerUniversalNormsRep SA.X₃ V) :=
    (CFT.ClassFormations.flexibility hA'' (CFT.ClassFormations.univNormFamily SA.X₃)
          (fun W => CFT.ClassFormations.layerUniversalNorms_isClosed hA'' W)
          (show (i - 1) ≤ -1 by omega)).hom
      ≫ (CFT.ClassFormations.univNormFamily SA.X₃).flexibilityLimitπ (i - 1) (by omega) V
    with hdN
  set negRep :
      (tateCohomologyFunctor (i - 1)).obj
          (CFT.ClassFormations.layerUniversalNormsRep SA.X₃ V) ⟶
        tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) i :=
    TateCohomology.δ
          (CFT.ClassFormations.unSurjColumn_shortExact SA.X₂ SA.X₃ SA.g V hVsurj) (i - 1)
        ≫ (tateCohomologyFunctor ((i - 1) + 1)).map
            ((CFT.ClassFormations.unSurjColumnResidualLayerRepIso SA.X₁ SA.X₂ SA.X₃
                SA.f SA.g SA.zero (CFT.Foundations.shortExact_function_exact hSA)
                ((Rep.mono_iff_injective _).1 hSA.mono_f) V).inv
              ≫ (CFT.ClassFormations.flexibleFamilyResidual SA.X₁ SA.X₂ SA.X₃ SA.f SA.g
                  SA.zero (CFT.Foundations.shortExact_function_exact hSA)
                  ((Rep.mono_iff_injective _).1 hSA.mono_f)).inclusion V)
        ≫ eqToHom (show
            tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) ((i - 1) + 1)
              = tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) i by
            rw [show (i - 1) + 1 = i from by ring]) with hnR
  -- Core (level-V) identity, then post-compose the transition V → U.
  have hcore :
      descentNeg ≫ negRep
        = CFT.ClassFormations.tateδLES SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
              (CFT.Foundations.shortExact_function_exact hSA)
              ((Rep.mono_iff_injective SA.f).1 hSA.mono_f)
              hA' hAmid hA'' hcf hcg hLC (i - 1) (by omega)
            ≫ eqToHom (by rw [show (i - 1) + 1 = i from by ring])
            ≫ tateProfiniteπ SA.X₁ i hi V := by
    rcases lt_or_eq_of_le hi with hlt | rfl
    · -- Negative branch: i < 0, so i - 1 ≤ -2.
      have hpeel' :
          CFT.ClassFormations.tateδLESNeg SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
                (CFT.Foundations.shortExact_function_exact hSA)
                ((Rep.mono_iff_injective _).1 hSA.mono_f)
                hA' hAmid hA'' hcf hcg hLC (i - 1) (by omega) (by omega)
              ≫ tateProfiniteπ SA.X₁ ((i - 1) + 1) (by omega) V
            = (CFT.ClassFormations.flexibility hA'' (CFT.ClassFormations.univNormFamily SA.X₃)
                  (fun W => CFT.ClassFormations.layerUniversalNorms_isClosed hA'' W)
                  (show (i - 1) ≤ -1 by omega)).hom
              ≫ (CFT.ClassFormations.univNormFamily SA.X₃).flexibilityLimitπ (i - 1) (by omega) V
              ≫ CFT.ClassFormations.unSurjColumnδFlex' SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
                  (CFT.Foundations.shortExact_function_exact hSA)
                  ((Rep.mono_iff_injective _).1 hSA.mono_f) V hVsurj (i - 1)
              ≫ (tateCohomologyFunctor ((i - 1) + 1)).map
                  ((CFT.ClassFormations.flexibleFamilyResidual SA.X₁ SA.X₂ SA.X₃ SA.f SA.g
                      SA.zero (CFT.Foundations.shortExact_function_exact hSA)
                      ((Rep.mono_iff_injective _).1 hSA.mono_f)).inclusion V) :=
        CFT.ClassFormations.tateδLESNeg_comp_π SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
          (CFT.Foundations.shortExact_function_exact hSA)
          ((Rep.mono_iff_injective _).1 hSA.mono_f)
          hA' hAmid hA'' hcf hcg hLC (i - 1) (by omega) (by omega) ⟨V, hVsurj⟩
      have hcoh :=
        tateProfiniteπ_cast SA.X₁ (show (i - 1) + 1 = i from by ring) (by omega) hi V
      rw [hdN, hnR,
        CFT.ClassFormations.tateδLES_of_lt SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
          (CFT.Foundations.shortExact_function_exact hSA)
          ((Rep.mono_iff_injective _).1 hSA.mono_f) hA' hAmid hA'' hcf hcg hLC (i - 1)
          (by omega) (by omega)]
      simp only [Category.assoc]
      rw [← reassoc_of% (CFT.ClassFormations.unSurjColumnδFlex'_comp_inclusion_eq_tateδ'
          SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero (CFT.Foundations.shortExact_function_exact hSA)
          ((Rep.mono_iff_injective _).1 hSA.mono_f) V hVsurj (i - 1)),
        ← reassoc_of% hpeel', hcoh]
    · -- Zero branch: i = 0.
      have hpeelZ :
          CFT.ClassFormations.tateδLES SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
                (CFT.Foundations.shortExact_function_exact hSA)
                ((Rep.mono_iff_injective SA.f).1 hSA.mono_f)
                hA' hAmid hA'' hcf hcg hLC (0 - 1) (by omega)
              ≫ eqToHom (by rw [show (0 - 1 : ℤ) + 1 = 0 from by ring])
              ≫ tateProfiniteπ SA.X₁ 0 hi V
            = (CFT.ClassFormations.flexibility hA'' (CFT.ClassFormations.univNormFamily SA.X₃)
                  (fun W => CFT.ClassFormations.layerUniversalNorms_isClosed hA'' W)
                  (show (0 - 1 : ℤ) ≤ -1 by omega)).hom
              ≫ (CFT.ClassFormations.univNormFamily SA.X₃).flexibilityLimitπ (0 - 1) (by omega) V
              ≫ CFT.ClassFormations.unSnakeδFactored_U SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
                  (CFT.Foundations.shortExact_function_exact hSA)
                  ((Rep.mono_iff_injective SA.f).1 hSA.mono_f) V hVsurj
              ≫ CFT.ClassFormations.unSnakeTargetLayerToTateZero SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
                  (CFT.Foundations.shortExact_function_exact hSA)
                  ((Rep.mono_iff_injective SA.f).1 hSA.mono_f) V
              ≫ (CFT.ClassFormations.profiniteLayerTateZeroIso SA.X₁ V).inv :=
        CFT.ClassFormations.tateδLESZero_comp_π SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
          (CFT.Foundations.shortExact_function_exact hSA)
          ((Rep.mono_iff_injective SA.f).1 hSA.mono_f)
          hA' hAmid hA'' hcf hcg hLC (by norm_num) ⟨V, hVsurj⟩
      have hbridgeZ :
          CFT.ClassFormations.unSnakeδFactored_U SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
                (CFT.Foundations.shortExact_function_exact hSA)
                ((Rep.mono_iff_injective SA.f).1 hSA.mono_f) V hVsurj
              ≫ CFT.ClassFormations.unSnakeTargetLayerToTateZero SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
                  (CFT.Foundations.shortExact_function_exact hSA)
                  ((Rep.mono_iff_injective SA.f).1 hSA.mono_f) V
              ≫ (CFT.ClassFormations.profiniteLayerTateZeroIso SA.X₁ V).inv
            = TateCohomology.δ
                  (CFT.ClassFormations.unSurjColumn_shortExact SA.X₂ SA.X₃ SA.g V hVsurj) (0 - 1)
              ≫ (tateCohomologyFunctor ((0 - 1) + 1)).map
                  ((CFT.ClassFormations.unSurjColumnResidualLayerRepIso SA.X₁ SA.X₂ SA.X₃
                      SA.f SA.g SA.zero (CFT.Foundations.shortExact_function_exact hSA)
                      ((Rep.mono_iff_injective SA.f).1 hSA.mono_f) V).inv
                    ≫ (CFT.ClassFormations.flexibleFamilyResidual SA.X₁ SA.X₂ SA.X₃ SA.f SA.g
                        SA.zero (CFT.Foundations.shortExact_function_exact hSA)
                        ((Rep.mono_iff_injective SA.f).1 hSA.mono_f)).inclusion V) :=
        CFT.ClassFormations.unSnakeδFactored_zero_bridge_eq_tateδ SA.X₁ SA.X₂ SA.X₃ SA.f SA.g
          SA.zero (CFT.Foundations.shortExact_function_exact hSA)
          ((Rep.mono_iff_injective SA.f).1 hSA.mono_f) V hVsurj
      rw [hdN, hnR]
      simp only [Category.assoc]
      rw [← reassoc_of% hbridgeZ, ← reassoc_of% hpeelZ]
      -- Remaining: π 0 V ≫ (degree-cast eqToHom) = π 0 V (eqToHom over defeq objects).
      simp
  rw [← tateProfiniteπ_comp_transition SA.X₁ i hi hVUsub, reassoc_of% hcore]

omit [TotallyDisconnectedSpace G] in
/-- **Coprojection collapse along an inflation** (the colimit cocone law for the
positive-degree coprojections): for `V ≤ U`, the finite-layer inflation `U → V` followed by the
level-`V` coprojection `tateProfiniteι X n hn V` is the level-`U` coprojection. -/
-- blueprint.tex profinite-cohom:colim (cocone law of the inflation direct system)
private lemma inflationMap_comp_tateProfiniteι (X : Rep ℤ G) (n : ℤ) (hn : ¬ n ≤ 0)
    {V U : OpenNormalSubgroup G} (hVU : V ≤ U) (hVUsub : (V : Subgroup G) ≤ (U : Subgroup G)) :
    inflationMap (A := X) hVUsub n.toNat ≫ tateProfiniteι X n hn V = tateProfiniteι X n hn U := by
  rw [show inflationMap (A := X) hVUsub n.toNat
        = (finiteLayerSystem X n.toNat).map (homOfLE hVU).op from rfl,
    tateProfiniteι, tateProfiniteι]
  exact colimit.w_assoc (finiteLayerSystem X n.toNat) (homOfLE hVU).op _

/-- **LHS one-sided descent** of `profiniteCup_compat_delta_fst_lc_perU_fine` (extracted
from its proof): the goal's LHS descends through the prefix
`descentNeg ⊗ inflationMap` to the core's LHS composite at the cofinal level `V`,
post-composed with the target coprojection `tateProfiniteι SC.X₁ (i+m) V`.  Content:
flexibility-projection factorization of `tateProfiniteπ SA.X₃ (i-1) U`, the cup-`U→V`
deflation square on `φ''`, `finiteLayerConnectingNatTrans` `U↔V` naturality, and the
`inflationMap ≫ ι_U = ι_V` colimit collapse. -/
-- blueprint.tex prop:profinite-cup-compat (iv) (LHS cofinal descent, level-compact branch)
-- Length (~110 lines, 85 of code): extracted, with `…_descentR`, from the 336-line proof of
-- `profiniteCup_compat_delta_fst_lc_perU_fine`; the shared coprojection collapse became
-- `inflationMap_comp_tateProfiniteι`. What remains is four route steps (flexibility
-- factorization `hπ`, deflation square `hdefl`, connecting-map naturality `hconn`, target tail
-- `htail`), each a cited lemma plus the explicit intermediate equality the next `rw` needs; none
-- recurs elsewhere. Not circular (the core `profiniteLayerCup_delta_fst_lc_core` is not used here).
private lemma profiniteCup_compat_delta_fst_lc_perU_fine_descentL
    (B : Rep ℤ G) (SA SC : ShortComplex (Rep ℤ G)) (hSC : SC.ShortExact)
    (φ'' : SA.X₃ ⊗ B ⟶ SC.X₃) (hA'' : CFT.ClassFormations.IsLevelCompact SA.X₃)
    (UC : OpenNormalSubgroup G)
    (hC₁ : IsFixedBy SC.X₁ (UC : Subgroup G)) (hC₂ : IsFixedBy SC.X₂ (UC : Subgroup G))
    (hC₃ : IsFixedBy SC.X₃ (UC : Subgroup G))
    (i m : ℤ) (hi : i ≤ 0) (hm : 1 ≤ m) (hq : 1 ≤ (i - 1) + m)
    (U V : OpenNormalSubgroup G) (hUC : U ≤ UC) (hVU : V ≤ U) (hVC : V ≤ UC)
    (hVUsub : (V : Subgroup G) ≤ (U : Subgroup G)) :
    MonoidalCategory.tensorHom (tateProfiniteπ SA.X₃ (i - 1) (by omega) U)
          (𝟙 (groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m.toNat)) ≫
        profiniteLayerCup SA.X₃ B SC.X₃ φ'' (i - 1) m hm hq U ≫
          ((finiteLayerConnectingNatTrans SC hSC UC hC₁ hC₂ hC₃ ((i - 1) + m) hq).app
                (Opposite.op ⟨U, hUC⟩) ≫
              tateProfiniteι SC.X₁ ((i - 1) + m + 1) (by omega) U) ≫
            eqToHom (by rw [show ((i - 1) + m) + 1 = i + m from by ring])
      = (MonoidalCategory.tensorHom
            ((CFT.ClassFormations.flexibility hA'' (CFT.ClassFormations.univNormFamily SA.X₃)
                  (fun W => CFT.ClassFormations.layerUniversalNorms_isClosed hA'' W)
                  (show (i - 1) ≤ -1 by omega)).hom
              ≫ (CFT.ClassFormations.univNormFamily SA.X₃).flexibilityLimitπ (i - 1) (by omega) V)
            (inflationMap (A := B) hVUsub m.toNat)) ≫
          (MonoidalCategory.tensorHom
              ((tateCohomologyFunctor (i - 1)).map
                (CFT.ClassFormations.layerUniversalNormsSubtype SA.X₃ V))
              (𝟙 (groupCohomology (Rep.quotientToInvariants B (V : Subgroup G)) m.toNat)) ≫
            profiniteLayerCup SA.X₃ B SC.X₃ φ'' (i - 1) m hm hq V ≫
              (finiteLayerConnectingNatTrans SC hSC UC hC₁ hC₂ hC₃ ((i - 1) + m) hq).app
                  (Opposite.op ⟨V, hVC⟩) ≫
                eqToHom (congrArg
                  (fun d : ℤ => groupCohomology (Rep.quotientToInvariants SC.X₁ (V : Subgroup G))
                      d.toNat)
                  (show ((i - 1) + m) + 1 = i + m by ring))) ≫
            tateProfiniteι SC.X₁ (i + m) (by omega) V := by
  set descentNeg :
      tateProfinite SA.X₃ (i - 1) ⟶
        (tateCohomologyFunctor (i - 1)).obj
          (CFT.ClassFormations.layerUniversalNormsRep SA.X₃ V) :=
    (CFT.ClassFormations.flexibility hA'' (CFT.ClassFormations.univNormFamily SA.X₃)
          (fun W => CFT.ClassFormations.layerUniversalNorms_isClosed hA'' W)
          (show (i - 1) ≤ -1 by omega)).hom
      ≫ (CFT.ClassFormations.univNormFamily SA.X₃).flexibilityLimitπ (i - 1)
          (by omega) V with hdescentNeg
  set pref :
      tateProfinite SA.X₃ (i - 1) ⊗
          groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m.toNat ⟶
        (tateCohomologyFunctor (i - 1)).obj
            (CFT.ClassFormations.layerUniversalNormsRep SA.X₃ V) ⊗
          groupCohomology (Rep.quotientToInvariants B (V : Subgroup G)) m.toNat :=
    MonoidalCategory.tensorHom descentNeg (inflationMap (A := B) hVUsub m.toNat)
    with hpref
  -- ROUTE step 1 (negative-source flexibility factorization): the session-10
  -- in-file helper `tateProfiniteπ_eq_flexibility_univNormLayer_transition`
  -- recovers `tateProfiniteπ SA.X₃ (i-1) U` from `descentNeg`, the layer
  -- inclusion `map(subtype)` and the `SA.X₃`-transition `V → U`.
  have hπ :
      (descentNeg ≫ (tateCohomologyFunctor (i - 1)).map
            (CFT.ClassFormations.layerUniversalNormsSubtype SA.X₃ V)) ≫
          tateProfiniteTransition SA.X₃ hVUsub (i - 1) (by omega)
        = tateProfiniteπ SA.X₃ (i - 1) (by omega) U := by
    have h := tateProfiniteπ_eq_flexibility_univNormLayer_transition SA.X₃ hA'' (i - 1)
      (by omega) hVUsub
    simp only [Category.assoc] at h
    rw [hdescentNeg]
    simp only [Category.assoc]
    exact h
  -- ROUTE step 2 (cup `U→V` deflation on `φ''`): the finite-layer deflation–cup
  -- square relates `(𝟙 ⊗ inflationMap) ≫ cup'' V` and
  -- `(transition ⊗ 𝟙) ≫ cup'' U ≫ inflationMap`.
  have hdefl := profiniteLayerCup_deflation_square (A := SA.X₃) (B := B) SC.X₃ φ''
    (i - 1) m (by omega) hm hq hVUsub
  -- Coefficient-side descent (steps 1+2 combined): the negative-source prefix
  -- `pref` post-composed with `(map(subtype) ⊗ 𝟙) ≫ cup'' V` descends to the
  -- level-`U` composite `(π ⊗ 𝟙) ≫ cup'' U ≫ inflationMap(SC.X₃)`.
  have hstep :
      MonoidalCategory.tensorHom descentNeg (inflationMap (A := B) hVUsub m.toNat) ≫
          MonoidalCategory.tensorHom
            ((tateCohomologyFunctor (i - 1)).map
              (CFT.ClassFormations.layerUniversalNormsSubtype SA.X₃ V))
            (𝟙 (groupCohomology (Rep.quotientToInvariants B (V : Subgroup G)) m.toNat)) ≫
          profiniteLayerCup SA.X₃ B SC.X₃ φ'' (i - 1) m hm hq V
        = MonoidalCategory.tensorHom (tateProfiniteπ SA.X₃ (i - 1) (by omega) U)
            (𝟙 (groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m.toNat)) ≫
          profiniteLayerCup SA.X₃ B SC.X₃ φ'' (i - 1) m hm hq U ≫
            inflationMap (A := SC.X₃) hVUsub ((i - 1) + m).toNat := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id]
    rw [show MonoidalCategory.tensorHom
            (descentNeg ≫ (tateCohomologyFunctor (i - 1)).map
              (CFT.ClassFormations.layerUniversalNormsSubtype SA.X₃ V))
            (inflationMap (A := B) hVUsub m.toNat)
          = MonoidalCategory.tensorHom
              (descentNeg ≫ (tateCohomologyFunctor (i - 1)).map
                (CFT.ClassFormations.layerUniversalNormsSubtype SA.X₃ V))
              (𝟙 (groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m.toNat))
            ≫ MonoidalCategory.tensorHom
                (𝟙 (tateCohomology (Rep.quotientToInvariants SA.X₃ (V : Subgroup G)) (i - 1)))
                (inflationMap (A := B) hVUsub m.toNat) from by
        rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]]
    rw [Category.assoc, hdefl, ← Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, hπ]
  -- ROUTE step 3 (target `finiteLayerConnectingNatTrans` `U ↔ V` naturality):
  -- the connecting nat. transf. commutes with the `SC.X₃`/`SC.X₁` inflations.
  have hconn :
      inflationMap (A := SC.X₃) hVUsub ((i - 1) + m).toNat ≫
          (finiteLayerConnectingNatTrans SC hSC UC hC₁ hC₂ hC₃ ((i - 1) + m) hq).app
            (Opposite.op ⟨V, hVC⟩)
        = (finiteLayerConnectingNatTrans SC hSC UC hC₁ hC₂ hC₃ ((i - 1) + m) hq).app
            (Opposite.op ⟨U, hUC⟩) ≫
          inflationMap (A := SC.X₁) hVUsub ((i - 1) + m + 1).toNat := by
    exact (finiteLayerConnectingNatTrans SC hSC UC hC₁ hC₂ hC₃ ((i - 1) + m) hq).naturality
      (homOfLE (show (⟨V, hVC⟩ : {W : OpenNormalSubgroup G // W ≤ UC}) ≤ ⟨U, hUC⟩
        from hVU)).op
  -- ROUTE step 4 (target coprojection collapse): `inflationMap ≫ ι_V = ι_U`
  -- (colimit cocone law), `inflationMap_comp_tateProfiniteι`.
  have hιcollapse :=
    inflationMap_comp_tateProfiniteι SC.X₁ ((i - 1) + m + 1) (by omega) hVU hVUsub
  -- Target-tail identity (canonical `congrArg`-form `eqToHom`s so that the
  -- coprojection degree cast matches the `by rw` casts in the goal, as in the
  -- f.g. mirror): expand the `U`-coprojection through the inflation (`← hιcollapse`),
  -- reassociate, and slide the `((i-1)+m)+1 = i+m` degree cast past the
  -- `V`-coprojection (`tateProfiniteι_deg_cast`, forward).
  have htail :
      tateProfiniteι SC.X₁ ((i - 1) + m + 1) (by omega) U ≫
          eqToHom (congrArg (tateProfinite SC.X₁)
            (show ((i - 1) + m) + 1 = i + m by ring))
        = inflationMap (A := SC.X₁) hVUsub ((i - 1) + m + 1).toNat ≫
            eqToHom (congrArg
              (fun d : ℤ => groupCohomology (Rep.quotientToInvariants SC.X₁ (V : Subgroup G))
                  d.toNat)
              (show ((i - 1) + m) + 1 = i + m by ring)) ≫
            tateProfiniteι SC.X₁ (i + m) (by omega) V := by
    rw [← hιcollapse, Category.assoc,
      tateProfiniteι_deg_cast SC.X₁ (show ((i - 1) + m) + 1 = i + m from by ring)
        (by omega) (by omega) V]
  -- Assemble: unfold `pref`, descend the coefficient side (`hstep`), commute the
  -- target connecting map (`hconn`), and close with the target-tail identity.
  rw [hpref]
  simp only [Category.assoc]
  rw [reassoc_of% hstep, reassoc_of% hconn]
  -- Reassociate the `(conn_U ≫ inflationMap) ≫ …` seam produced by `reassoc_of%`
  -- through the `restrictedFiniteLayerSystem`–`groupCohomology` object defeq, then
  -- rewrite the target tail (`← htail`); the residual `eqToHom` recast closes by proof irrelevance.
  rw [← htail]

/-- **RHS one-sided descent** of `profiniteCup_compat_delta_fst_lc_perU_fine` (extracted
from its proof): the goal's RHS descends through the same prefix
`descentNeg ⊗ inflationMap` to the core's RHS composite at `V`, post-composed with
`tateProfiniteι SC.X₁ (i+m) V`.  Content: the negative peel of
`tateδLES ≫ tateProfiniteπ SA.X₁ i U` to the cofinal `V` (`profiniteCup_hπR_core`) and
the cup-`U→V` deflation square on `φ'`. -/
-- blueprint.tex prop:profinite-cup-compat (iv) (RHS cofinal descent, level-compact branch)
-- Length (~90 lines): extracted from `profiniteCup_compat_delta_fst_lc_perU_fine` (see
-- `…_descentL`); the peel/bridge core is `profiniteCup_hπR_core`, the rest is the deflation
-- square on `φ'` and the coprojection collapse, each cited. Necessary; not circular.
private lemma profiniteCup_compat_delta_fst_lc_perU_fine_descentR
    (B : Rep ℤ G) (SA SC : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact)
    (φ' : SA.X₁ ⊗ B ⟶ SC.X₁)
    (hA' : CFT.ClassFormations.IsLevelCompact SA.X₁)
    (hAmid : CFT.ClassFormations.IsLevelCompact SA.X₂)
    (hA'' : CFT.ClassFormations.IsLevelCompact SA.X₃)
    (hcf : CFT.ClassFormations.IsContinuousFixedMap hA' hAmid SA.f)
    (hcg : CFT.ClassFormations.IsContinuousFixedMap hAmid hA'' SA.g)
    (hLC : CFT.ClassFormations.UNSurjHyp SA.X₂ SA.X₃ SA.g)
    (i m : ℤ) (hi : i ≤ 0) (hm : 1 ≤ m) (hq : 1 ≤ (i - 1) + m)
    (U V : OpenNormalSubgroup G) (hVU : V ≤ U)
    (hVsurj : CFT.ClassFormations.UNNormImageSurjAt SA.X₂ SA.X₃ SA.g V)
    (hVUsub : (V : Subgroup G) ≤ (U : Subgroup G)) :
    MonoidalCategory.tensorHom
          (CFT.ClassFormations.tateδLES SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
              (CFT.Foundations.shortExact_function_exact hSA)
              ((Rep.mono_iff_injective SA.f).1 hSA.mono_f)
              hA' hAmid hA'' hcf hcg hLC (i - 1) (by omega) ≫
            eqToHom (by rw [show (i - 1) + 1 = i from by ring]) ≫
              tateProfiniteπ SA.X₁ i hi U)
          (𝟙 (groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m.toNat)) ≫
        profiniteLayerCup SA.X₁ B SC.X₁ φ' i m hm (by omega) U ≫
          tateProfiniteι SC.X₁ (i + m) (by omega) U
      = (MonoidalCategory.tensorHom
            ((CFT.ClassFormations.flexibility hA'' (CFT.ClassFormations.univNormFamily SA.X₃)
                  (fun W => CFT.ClassFormations.layerUniversalNorms_isClosed hA'' W)
                  (show (i - 1) ≤ -1 by omega)).hom
              ≫ (CFT.ClassFormations.univNormFamily SA.X₃).flexibilityLimitπ (i - 1) (by omega) V)
            (inflationMap (A := B) hVUsub m.toNat)) ≫
          (MonoidalCategory.tensorHom
              (TateCohomology.δ
                    (CFT.ClassFormations.unSurjColumn_shortExact SA.X₂ SA.X₃ SA.g V hVsurj)
                    (i - 1) ≫
                  (tateCohomologyFunctor ((i - 1) + 1)).map
                    ((CFT.ClassFormations.unSurjColumnResidualLayerRepIso SA.X₁ SA.X₂ SA.X₃
                        SA.f SA.g SA.zero (CFT.Foundations.shortExact_function_exact hSA)
                        ((Rep.mono_iff_injective _).1 hSA.mono_f) V).inv ≫
                      (CFT.ClassFormations.flexibleFamilyResidual SA.X₁ SA.X₂ SA.X₃ SA.f SA.g
                        SA.zero (CFT.Foundations.shortExact_function_exact hSA)
                        ((Rep.mono_iff_injective _).1 hSA.mono_f)).inclusion V) ≫
                  eqToHom (show
                      tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G))
                          ((i - 1) + 1)
                        = tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) i by
                      rw [show (i - 1) + 1 = i from by ring]))
              (𝟙 (groupCohomology (Rep.quotientToInvariants B (V : Subgroup G)) m.toNat)) ≫
            profiniteLayerCup SA.X₁ B SC.X₁ φ' i m hm (by omega) V) ≫
            tateProfiniteι SC.X₁ (i + m) (by omega) V := by
  set descentNeg :
      tateProfinite SA.X₃ (i - 1) ⟶
        (tateCohomologyFunctor (i - 1)).obj
          (CFT.ClassFormations.layerUniversalNormsRep SA.X₃ V) :=
    (CFT.ClassFormations.flexibility hA'' (CFT.ClassFormations.univNormFamily SA.X₃)
          (fun W => CFT.ClassFormations.layerUniversalNorms_isClosed hA'' W)
          (show (i - 1) ≤ -1 by omega)).hom
      ≫ (CFT.ClassFormations.univNormFamily SA.X₃).flexibilityLimitπ (i - 1)
          (by omega) V with hdescentNeg
  set pref :
      tateProfinite SA.X₃ (i - 1) ⊗
          groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m.toNat ⟶
        (tateCohomologyFunctor (i - 1)).obj
            (CFT.ClassFormations.layerUniversalNormsRep SA.X₃ V) ⊗
          groupCohomology (Rep.quotientToInvariants B (V : Subgroup G)) m.toNat :=
    MonoidalCategory.tensorHom descentNeg (inflationMap (A := B) hVUsub m.toNat)
    with hpref
  -- Fold the RHS negative-connecting-map representative at `V` (the core's neg rep).
  set negRep :
      (tateCohomologyFunctor (i - 1)).obj
          (CFT.ClassFormations.layerUniversalNormsRep SA.X₃ V) ⟶
        tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) i :=
    TateCohomology.δ
          (CFT.ClassFormations.unSurjColumn_shortExact SA.X₂ SA.X₃ SA.g V hVsurj)
          (i - 1) ≫
        (tateCohomologyFunctor ((i - 1) + 1)).map
          ((CFT.ClassFormations.unSurjColumnResidualLayerRepIso SA.X₁ SA.X₂ SA.X₃
              SA.f SA.g SA.zero (CFT.Foundations.shortExact_function_exact hSA)
              ((Rep.mono_iff_injective _).1 hSA.mono_f) V).inv ≫
            (CFT.ClassFormations.flexibleFamilyResidual SA.X₁ SA.X₂ SA.X₃ SA.f SA.g
              SA.zero (CFT.Foundations.shortExact_function_exact hSA)
              ((Rep.mono_iff_injective _).1 hSA.mono_f)).inclusion V) ≫
        eqToHom (show
            tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G))
                ((i - 1) + 1)
              = tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) i by
            rw [show (i - 1) + 1 = i from by ring]) with hnegRep
  -- ROUTE steps 1–3 (connecting-map peel + finite-layer bridge + descentNeg
  -- reconciliation) — deferred to the child `-2-6-1`.  The negative descent
  -- prefix `descentNeg`, post-composed with the core neg representative `negRep`
  -- and the `SA.X₁`-transition `V → U`, recovers the goal's peeled negative side
  -- `tateδLES ≫ e ≫ π_{SA.X₁ i} U`.  This is the genuine peel/bridge core: on
  -- `i ≤ -1` via `tateδLESNeg_comp_π` + the `-2-1` bridge, on `i = 0` via
  -- `tateδLESZero_comp_π` + the `-2-4` bridge; both fold into the SAME `negRep`.
  have hπR :
      descentNeg ≫ negRep ≫ tateProfiniteTransition SA.X₁ hVUsub i hi
        = CFT.ClassFormations.tateδLES SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
              (CFT.Foundations.shortExact_function_exact hSA)
              ((Rep.mono_iff_injective SA.f).1 hSA.mono_f)
              hA' hAmid hA'' hcf hcg hLC (i - 1) (by omega) ≫
            eqToHom (by rw [show (i - 1) + 1 = i from by ring]) ≫
              tateProfiniteπ SA.X₁ i hi U := by
    exact profiniteCup_hπR_core SA hSA hA' hAmid hA'' hcf hcg hLC i hi V U hVsurj hVUsub
  -- ROUTE step 4 (cup `U→V` deflation square on `φ'`).
  have hdefl := profiniteLayerCup_deflation_square (A := SA.X₁) (B := B) SC.X₁ φ'
    i m hi hm (by omega) hVUsub
  -- Coefficient descent (steps 1–4 combined): `pref ≫ (negRep ⊗ 𝟙_V) ≫ cup' V`
  -- descends to the level-`U` composite
  -- `((tateδLES ≫ e ≫ π_U) ⊗ 𝟙_U) ≫ cup' U ≫ inflationMap(SC.X₁)`.
  have hstep :
      pref ≫
          MonoidalCategory.tensorHom negRep
            (𝟙 (groupCohomology (Rep.quotientToInvariants B (V : Subgroup G)) m.toNat)) ≫
          profiniteLayerCup SA.X₁ B SC.X₁ φ' i m hm (by omega) V
        = MonoidalCategory.tensorHom
            (CFT.ClassFormations.tateδLES SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
                (CFT.Foundations.shortExact_function_exact hSA)
                ((Rep.mono_iff_injective SA.f).1 hSA.mono_f)
                hA' hAmid hA'' hcf hcg hLC (i - 1) (by omega) ≫
              eqToHom (by rw [show (i - 1) + 1 = i from by ring]) ≫
                tateProfiniteπ SA.X₁ i hi U)
            (𝟙 (groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m.toNat)) ≫
          profiniteLayerCup SA.X₁ B SC.X₁ φ' i m hm (by omega) U ≫
            inflationMap (A := SC.X₁) hVUsub (i + m).toNat := by
    rw [hpref, MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id]
    rw [show MonoidalCategory.tensorHom (descentNeg ≫ negRep)
            (inflationMap (A := B) hVUsub m.toNat)
          = MonoidalCategory.tensorHom (descentNeg ≫ negRep)
              (𝟙 (groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m.toNat))
            ≫ MonoidalCategory.tensorHom
                (𝟙 (tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) i))
                (inflationMap (A := B) hVUsub m.toNat) from by
        rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]]
    rw [Category.assoc, hdefl, ← Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.assoc, hπR]
  -- ROUTE step 4 (target coprojection collapse): `inflationMap ≫ ι_V = ι_U`
  -- (colimit cocone law), as in `…_descentL`.
  have hιcollapse := inflationMap_comp_tateProfiniteι SC.X₁ (i + m) (by omega) hVU hVUsub
  -- Assemble: descend the coefficient side (`hstep`), then collapse the target
  -- inflation against the `SC.X₁` coprojection (`hιcollapse`).
  simp only [Category.assoc]
  rw [reassoc_of% hstep, hιcollapse]

-- blueprint.tex prop:profinite-cup-compat (iv)
-- (first-variable δ-compatibility, level-compact LES; q ≥ 2)
-- **Per-layer kernel** of `profiniteCup_compat_delta_fst_lc`: the same identity
-- precomposed with a single level-`U` inflation coprojection `𝟙 ⊗ tateProfiniteι B m U`
-- on the positive (`B`) factor.  This is the target of the joint-epi descent
-- (`tensor_tateProfiniteι_hom_ext`) below.  It mirrors
-- `profiniteCup_compat_delta_fst_fg_perU` verbatim with the finitely-generated
-- connecting map `tateProfiniteδNeg SA …` replaced by the level-compact
-- universal-norm connecting map `CFT.ClassFormations.tateδLES SA.X₁ … (i-1) …`.
-- The remaining content (deflation-thread representation of the negative Tate
-- class furnished by `tateδLES`, application of the level-`W` chain-Leibniz core
-- `deflLayer_chainLeibniz_left`, and the `W → limit` passage) is deferred to
-- `profinite-cup-8-6-1`, the level-compact analogue of `profinite-cup-8-5-2-1`.
-- **Fine-level kernel** of `profiniteCup_compat_delta_fst_lc_perU`: the same
-- per-`U` identity, but with `U` assumed to trivialize the *target* short exact
-- sequence `SC` (`U ≤ UC`).  At such a trivializing level the positive
-- connecting-map peel `tateProfiniteι_comp_δPos` applies directly (it needs
-- `U ≤ UC`), so this is the level at which the remaining route content
-- (deflation-thread representation of the negative Tate class furnished by the
-- level-compact `tateδLES`, the level-`W` chain-Leibniz core
-- `deflLayer_chainLeibniz_left`, and the `W → limit` passage) is carried out.
-- The general per-`U` form is reduced to this one below by refining `U` to
-- `W = U ⊓ UC` and factoring the level-`U` coprojection `ι_B U` through `ι_B W`
-- via the inflation transition (`colimit.w`).  This mirrors the f.g. reduction
-- `profiniteCup_compat_delta_fst_fg_perU ↝ …_perU_fine` verbatim, with the
-- finitely-generated `tateProfiniteδNeg` replaced by `CFT.ClassFormations.tateδLES`
-- (there is no `UA` here: the negative side is the level-compact universal-norm
-- sequence, whose finite-layer representative is threaded internally by the
-- fine-level proof rather than read off at a fixed trivializing level).
-- Length (~70 lines, 33 of code): the pairing/δ peels on both sides, the choice of the cofinal
-- `V`, then the two extracted one-sided descents and the core. Was 336 lines; the descents
-- (`…_descentL`, `…_descentR`) and `inflationMap_comp_tateProfiniteι` were extracted. Necessary.
theorem profiniteCup_compat_delta_fst_lc_perU_fine
    (B : Rep ℤ G) (SA SC : ShortComplex (Rep ℤ G))
    (hSA : SA.ShortExact) (hSC : SC.ShortExact)
    -- The middle pairing `φ_mid : A ⊗ B ⟶ C` inducing the target SES `SC` from `SA`
    -- (blueprint.tex prop:profinite-cup-compat (iv): "0 → A' → A → A'' → 0 induces
    -- 0 → C' → C → C'' → 0 via the pairing"; `φ'`, `φ''` are its restrictions to the
    -- SES ends, compatible with the SES maps (`hφ'`, `hφ''`)).  These are the
    -- load-bearing "inducing" hypotheses of the blueprint clause — without them the
    -- first-variable δ-Leibniz identity is false (`φ'` and `φ''` would be
    -- independent), exactly as in the finitely-generated branch
    -- `profiniteCup_compat_delta_fst_fg_perU_fine`.
    (φ_mid : SA.X₂ ⊗ B ⟶ SC.X₂)
    (φ' : SA.X₁ ⊗ B ⟶ SC.X₁) (φ'' : SA.X₃ ⊗ B ⟶ SC.X₃)
    (hφ' : MonoidalCategory.tensorHom SA.f (𝟙 B) ≫ φ_mid = φ' ≫ SC.f)
    (hφ'' : φ_mid ≫ SC.g = MonoidalCategory.tensorHom SA.g (𝟙 B) ≫ φ'')
    (hA' : CFT.ClassFormations.IsLevelCompact SA.X₁)
    (hAmid : CFT.ClassFormations.IsLevelCompact SA.X₂)
    (hA'' : CFT.ClassFormations.IsLevelCompact SA.X₃)
    (hcf : CFT.ClassFormations.IsContinuousFixedMap hA' hAmid SA.f)
    (hcg : CFT.ClassFormations.IsContinuousFixedMap hAmid hA'' SA.g)
    (hLC : CFT.ClassFormations.UNSurjHyp SA.X₂ SA.X₃ SA.g)
    (UC : OpenNormalSubgroup G)
    (hC₁ : IsFixedBy SC.X₁ (UC : Subgroup G)) (hC₂ : IsFixedBy SC.X₂ (UC : Subgroup G))
    (hC₃ : IsFixedBy SC.X₃ (UC : Subgroup G))
    (i m : ℤ) (hi : i ≤ 0) (hm : 1 ≤ m) (hq : 1 ≤ (i - 1) + m)
    (pairing'' : tateProfinite SA.X₃ (i - 1) ⊗ tateProfinite B m ⟶
        tateProfinite SC.X₃ ((i - 1) + m))
    (pairing' : tateProfinite SA.X₁ i ⊗ tateProfinite B m ⟶ tateProfinite SC.X₁ (i + m))
    (hpairing'' : IsProfiniteCupPairing SA.X₃ B SC.X₃ φ'' (i - 1) m (by omega) hm hq pairing'')
    (hpairing' : IsProfiniteCupPairing SA.X₁ B SC.X₁ φ' i m hi hm (by omega) pairing')
    (U : OpenNormalSubgroup G) (hUC : U ≤ UC) :
    MonoidalCategory.tensorHom (𝟙 (tateProfinite SA.X₃ (i - 1)))
          (tateProfiniteι B m (by omega) U) ≫
        pairing'' ≫ tateProfiniteδPos SC hSC UC hC₁ hC₂ hC₃ ((i - 1) + m) hq
          ≫ eqToHom (by rw [show ((i - 1) + m) + 1 = i + m from by ring]) =
      MonoidalCategory.tensorHom (𝟙 (tateProfinite SA.X₃ (i - 1)))
          (tateProfiniteι B m (by omega) U) ≫
        (MonoidalCategory.tensorHom
            (CFT.ClassFormations.tateδLES SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
                (CFT.Foundations.shortExact_function_exact hSA)
                ((Rep.mono_iff_injective SA.f).1 hSA.mono_f)
                hA' hAmid hA'' hcf hcg hLC (i - 1) (by omega)
              ≫ eqToHom (by rw [show (i - 1) + 1 = i from by ring]))
            (𝟙 (tateProfinite B m)) ≫ pairing') := by
  have : (U : Subgroup G).Normal := U.isNormal'
  -- === LHS ===: apply the `φ''` pairing characterization at `U`, then peel the
  -- target connecting map `tateProfiniteδPos SC` with the positive colimit-peel L1
  -- (`tateProfiniteι_comp_δPos`, needs `U ≤ UC` = `hUC`).  Identical to the f.g.
  -- fine kernel: the target `SC` side is the same finitely-generated Tate LES.
  rw [reassoc_of% (hpairing'' U),
    reassoc_of% (tateProfiniteι_comp_δPos SC hSC UC hC₁ hC₂ hC₃ ((i - 1) + m) hq U hUC)]
  -- === RHS ===: interchange `(𝟙 ⊗ ι_B) ≫ ((tateδLES ≫ e) ⊗ 𝟙)` to expose the
  -- level-`U` coprojection on the positive factor, apply the `φ'` pairing
  -- characterization, then combine the two whiskered first-factor maps.  These
  -- steps treat the negative connecting map opaquely, so they transfer verbatim
  -- from the f.g. fine kernel with `tateProfiniteδNeg SA …` replaced by the
  -- level-compact `CFT.ClassFormations.tateδLES SA.X₁ …`.
  rw [reassoc_of% (id_tensorHom_comp_tensorHom_id
      (CFT.ClassFormations.tateδLES SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
          (CFT.Foundations.shortExact_function_exact hSA)
          ((Rep.mono_iff_injective SA.f).1 hSA.mono_f)
          hA' hAmid hA'' hcf hcg hLC (i - 1) (by omega)
        ≫ eqToHom (by rw [show (i - 1) + 1 = i from by ring]))
      (tateProfiniteι B m (by omega) U)),
    hpairing' U]
  -- Combine the two whiskered first-factor maps `((tateδLES ≫ e) ⊗ 𝟙) ≫ (π ⊗ 𝟙)`.
  rw [← Category.assoc
      (MonoidalCategory.tensorHom
        (CFT.ClassFormations.tateδLES SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
            (CFT.Foundations.shortExact_function_exact hSA)
            ((Rep.mono_iff_injective SA.f).1 hSA.mono_f)
            hA' hAmid hA'' hcf hcg hLC (i - 1) (by omega)
          ≫ eqToHom (by rw [show (i - 1) + 1 = i from by ring]))
        (𝟙 (groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m.toNat))),
    MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  -- === RESIDUAL CORE ===: after the target δ-peel and both pairing peels, the
  -- surviving obligation is the level-compact negative-connecting-map identity at
  -- the fixed level `U`.  The single-cofinal-`V` endpoint of the descent,
  -- `profiniteLayerCup_delta_fst_lc_core` (`CompatDeltaFstLCCore.lean`), is now
  -- available in this module (it is downstream of `Compat.lean`, which is why the
  -- whole `_lc` chain was relocated here — `Compat.lean` cannot import it).  The
  -- remaining glue (session-6 recipe steps 1,2,4,5) is: choose a cofinal `V ≤ U`
  -- (`≤ UC`) with `UNNormImageSurjAt SA.X₂ SA.X₃ SA.g V`
  -- (`exists_cofinal_unNormImageSurj`); peel the negative side
  -- `tateδLES ≫ π_{SA.X₁ i} U` down to `V` via `tateProfiniteπ_comp_transition`
  -- then `tateδLESNeg_comp_π` (or `tateδLESZero_comp_π` on the `i-1 = -1` branch)
  -- and the `-2-1` bridge `unSurjColumnδFlex'_comp_inclusion_eq_tateδ'`; descend
  -- both cups `U → V` via `profiniteLayerCup_deflation_square`, collapsing the
  -- target inflation against the `SC.X₁` coprojection
  -- (`inflationMap ≫ tateProfiniteι SC.X₁ U = tateProfiniteι SC.X₁ V`); reconcile
  -- the target `finiteLayerConnectingNatTrans SC` `U ↔ V` via its `.naturality`;
  -- then close with `profiniteLayerCup_delta_fst_lc_core` at `V`.
  -- === COFINAL DESCENT + CORE (machine-checked reduction) ===
  -- Choose a cofinal `V ≤ U` at which `N_V(SA.g)` is `\UN`-surjective, so the
  -- genuinely-exact universal-norm column `unSurjColumn SA.X₂ SA.X₃ SA.g V` is
  -- short exact and the single-cofinal-`V` core `profiniteLayerCup_delta_fst_lc_core`
  -- applies.  `V ≤ U ≤ UC` gives `hVC : V ≤ UC`.
  obtain ⟨S, hcof, hsurj⟩ :=
    CFT.ClassFormations.exists_cofinal_unNormImageSurj SA.X₂ SA.X₃ SA.g hLC
  obtain ⟨V, hVS, hVU⟩ := hcof U
  have hVsurj : CFT.ClassFormations.UNNormImageSurjAt SA.X₂ SA.X₃ SA.g V := hsurj V hVS
  have hVUsub : (V : Subgroup G) ≤ (U : Subgroup G) := by exact_mod_cast hVU
  have hVC : V ≤ UC := le_trans hVU hUC
  have : (V : Subgroup G).Normal := V.isNormal'
  -- One-sided descents through the common prefix `descentNeg ⊗ inflationMap`
  -- (`…_descentL`, `…_descentR`), then the finite-group first-variable δ-Leibniz core at
  -- `V` (post-composed with `ι_{SC.X₁} (i+m) V`).
  refine (profiniteCup_compat_delta_fst_lc_perU_fine_descentL B SA SC hSC φ'' hA'' UC
      hC₁ hC₂ hC₃ i m hi hm hq U V hUC hVU hVC hVUsub).trans
    (Eq.trans ?_ (profiniteCup_compat_delta_fst_lc_perU_fine_descentR B SA SC hSA φ' hA'
      hAmid hA'' hcf hcg hLC i m hi hm hq U V hVU hVsurj hVUsub).symm)
  rw [profiniteLayerCup_delta_fst_lc_core B hSA hSC φ_mid φ' φ'' hφ' hφ'' UC hC₁ hC₂ hC₃
    i m hi hm hq V hVC hVsurj]

theorem profiniteCup_compat_delta_fst_lc_perU
    (B : Rep ℤ G) (SA SC : ShortComplex (Rep ℤ G))
    (hSA : SA.ShortExact) (hSC : SC.ShortExact)
    -- Inducing data (see `profiniteCup_compat_delta_fst_lc_perU_fine`): the middle
    -- pairing `φ_mid` restricting to `φ'`, `φ''` on the SES ends.
    (φ_mid : SA.X₂ ⊗ B ⟶ SC.X₂)
    (φ' : SA.X₁ ⊗ B ⟶ SC.X₁) (φ'' : SA.X₃ ⊗ B ⟶ SC.X₃)
    (hφ' : MonoidalCategory.tensorHom SA.f (𝟙 B) ≫ φ_mid = φ' ≫ SC.f)
    (hφ'' : φ_mid ≫ SC.g = MonoidalCategory.tensorHom SA.g (𝟙 B) ≫ φ'')
    (hA' : CFT.ClassFormations.IsLevelCompact SA.X₁)
    (hAmid : CFT.ClassFormations.IsLevelCompact SA.X₂)
    (hA'' : CFT.ClassFormations.IsLevelCompact SA.X₃)
    (hcf : CFT.ClassFormations.IsContinuousFixedMap hA' hAmid SA.f)
    (hcg : CFT.ClassFormations.IsContinuousFixedMap hAmid hA'' SA.g)
    (hLC : CFT.ClassFormations.UNSurjHyp SA.X₂ SA.X₃ SA.g)
    (UC : OpenNormalSubgroup G)
    (hC₁ : IsFixedBy SC.X₁ (UC : Subgroup G)) (hC₂ : IsFixedBy SC.X₂ (UC : Subgroup G))
    (hC₃ : IsFixedBy SC.X₃ (UC : Subgroup G))
    (i m : ℤ) (hi : i ≤ 0) (hm : 1 ≤ m) (hq : 1 ≤ (i - 1) + m)
    (pairing'' : tateProfinite SA.X₃ (i - 1) ⊗ tateProfinite B m ⟶
        tateProfinite SC.X₃ ((i - 1) + m))
    (pairing' : tateProfinite SA.X₁ i ⊗ tateProfinite B m ⟶ tateProfinite SC.X₁ (i + m))
    (hpairing'' : IsProfiniteCupPairing SA.X₃ B SC.X₃ φ'' (i - 1) m (by omega) hm hq pairing'')
    (hpairing' : IsProfiniteCupPairing SA.X₁ B SC.X₁ φ' i m hi hm (by omega) pairing')
    (U : OpenNormalSubgroup G) :
    MonoidalCategory.tensorHom (𝟙 (tateProfinite SA.X₃ (i - 1)))
          (tateProfiniteι B m (by omega) U) ≫
        pairing'' ≫ tateProfiniteδPos SC hSC UC hC₁ hC₂ hC₃ ((i - 1) + m) hq
          ≫ eqToHom (by rw [show ((i - 1) + m) + 1 = i + m from by ring]) =
      MonoidalCategory.tensorHom (𝟙 (tateProfinite SA.X₃ (i - 1)))
          (tateProfiniteι B m (by omega) U) ≫
        (MonoidalCategory.tensorHom
            (CFT.ClassFormations.tateδLES SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
                (CFT.Foundations.shortExact_function_exact hSA)
                ((Rep.mono_iff_injective SA.f).1 hSA.mono_f)
                hA' hAmid hA'' hcf hcg hLC (i - 1) (by omega)
              ≫ eqToHom (by rw [show (i - 1) + 1 = i from by ring]))
            (𝟙 (tateProfinite B m)) ≫ pairing') := by
  -- **Refine to a trivializing level** `W = U ⊓ UC ≤ U, UC` (route step 2).
  -- `tateProfinite B m` is the inflation colimit, so the level-`U` coprojection
  -- `ι_B U` factors through `ι_B W` via the finite-layer inflation transition
  -- (`colimit.w`).  Precomposing both sides of the fine-level kernel
  -- `profiniteCup_compat_delta_fst_lc_perU_fine` (at `W ≤ UC`, which trivializes
  -- the target SES) with `𝟙 ⊗ inflationMap` therefore yields the general per-`U`
  -- identity.  This mirrors `profiniteCup_compat_delta_fst_fg_perU` verbatim;
  -- only `UC` enters here (there is no `UA` on the level-compact negative side).
  set W : OpenNormalSubgroup G := U ⊓ UC with hWdef
  have hWU : W ≤ U := inf_le_left
  have hWUC : W ≤ UC := inf_le_right
  have hWUsub : (W : Subgroup G) ≤ (U : Subgroup G) := by exact_mod_cast hWU
  -- Factor `ι_B U` through `ι_B W` via the `groupCohomology`-typed inflation
  -- transition (definitionally the `finiteLayerSystem` transition map).
  have hfact := (inflationMap_comp_tateProfiniteι B m (by omega) hWU hWUsub).symm
  rw [hfact,
    tensorHom_comp_id_snd (𝟙 (tateProfinite SA.X₃ (i - 1)))
      (inflationMap (A := B) hWUsub m.toNat) (tateProfiniteι B m (by omega) W)]
  simp only [Category.assoc]
  rw [profiniteCup_compat_delta_fst_lc_perU_fine B SA SC hSA hSC φ_mid φ' φ'' hφ' hφ''
    hA' hAmid hA'' hcf hcg hLC UC hC₁ hC₂ hC₃ i m hi hm hq pairing'' pairing'
    hpairing'' hpairing' W hWUC]

/-
**`prop:profinite-cup-compat` (iv), first-variable SES — level-compact branch**
(`q = i + m + 1 ≥ 2`).

The same identity as `profiniteCup_compat_delta_fst_fg`, but with the
first-variable connecting map `δ : Ĥ^{i-1}(G, A'') ⟶ Ĥⁱ(G, A')` furnished by the
level-compact universal-norm sequence `cf:tate-les-lc`
(`CFT.ClassFormations.tateδLES`, under `IsLevelCompact` and `LevelCompactSurjHyp`)
instead of the finitely-generated one.

The `Module ℤ` instance diamond that blocked the naive statement (standalone
`Function.Exact`/`Function.Injective` hypotheses elaborate with
`AddCommGroup.toIntModule`, whereas `tateδLES` expects the `Rep ℤ G`
coefficient-module instance) is resolved by taking the moved sequence as
`SA : ShortComplex (Rep ℤ G)` with `hSA : SA.ShortExact` and *deriving* the
left-exactness data for `tateδLES` from `hSA` in a `Rep ℤ G`-consistent way:
`SA.zero` for `i ≫ j = 0`, `Rep.mono_iff_injective` on `hSA.mono_f` for
injectivity, and `CFT.Foundations.shortExact_function_exact hSA` for exactness —
all of which produce the `Module ℤ` instance through the same `Rep ℤ G` path that
`tateδLES` uses. -/
-- blueprint.tex prop:profinite-cup-compat (iv)
-- (first-variable δ-compatibility, level-compact LES; q ≥ 2)
-- blueprint.tex cf:tate-les-lc (level-compact connecting map under UNSurjHyp)
theorem profiniteCup_compat_delta_fst_lc
    (B : Rep ℤ G) (SA SC : ShortComplex (Rep ℤ G))
    (hSA : SA.ShortExact) (hSC : SC.ShortExact)
    -- Inducing data (blueprint.tex prop:profinite-cup-compat (iv), "0 → A' → A →
    -- A'' → 0 induces 0 → C' → C → C'' → 0 via the pairing"): the middle pairing
    -- `φ_mid` restricting to `φ'`, `φ''` on the SES ends.  Load-bearing — the
    -- first-variable δ-Leibniz is false without it (`φ'`, `φ''` independent),
    -- matching the finitely-generated branch `profiniteCup_compat_delta_fst_fg`.
    (φ_mid : SA.X₂ ⊗ B ⟶ SC.X₂)
    (φ' : SA.X₁ ⊗ B ⟶ SC.X₁) (φ'' : SA.X₃ ⊗ B ⟶ SC.X₃)
    (hφ' : MonoidalCategory.tensorHom SA.f (𝟙 B) ≫ φ_mid = φ' ≫ SC.f)
    (hφ'' : φ_mid ≫ SC.g = MonoidalCategory.tensorHom SA.g (𝟙 B) ≫ φ'')
    -- level-compactness of the moved sequence + its level-compact surjectivity hypothesis
    (hA' : CFT.ClassFormations.IsLevelCompact SA.X₁)
    (hAmid : CFT.ClassFormations.IsLevelCompact SA.X₂)
    (hA'' : CFT.ClassFormations.IsLevelCompact SA.X₃)
    (hcf : CFT.ClassFormations.IsContinuousFixedMap hA' hAmid SA.f)
    (hcg : CFT.ClassFormations.IsContinuousFixedMap hAmid hA'' SA.g)
    (hLC : CFT.ClassFormations.UNSurjHyp SA.X₂ SA.X₃ SA.g)
    (UC : OpenNormalSubgroup G)
    (hC₁ : IsFixedBy SC.X₁ (UC : Subgroup G)) (hC₂ : IsFixedBy SC.X₂ (UC : Subgroup G))
    (hC₃ : IsFixedBy SC.X₃ (UC : Subgroup G))
    (i m : ℤ) (hi : i ≤ 0) (hm : 1 ≤ m) (hq : 1 ≤ (i - 1) + m)
    (pairing'' : tateProfinite SA.X₃ (i - 1) ⊗ tateProfinite B m ⟶
        tateProfinite SC.X₃ ((i - 1) + m))
    (pairing' : tateProfinite SA.X₁ i ⊗ tateProfinite B m ⟶ tateProfinite SC.X₁ (i + m))
    (hpairing'' : IsProfiniteCupPairing SA.X₃ B SC.X₃ φ'' (i - 1) m (by omega) hm hq pairing'')
    (hpairing' : IsProfiniteCupPairing SA.X₁ B SC.X₁ φ' i m hi hm (by omega) pairing') :
    pairing'' ≫ tateProfiniteδPos SC hSC UC hC₁ hC₂ hC₃ ((i - 1) + m) hq
        ≫ eqToHom (by rw [show ((i - 1) + m) + 1 = i + m from by ring]) =
      MonoidalCategory.tensorHom
          (CFT.ClassFormations.tateδLES SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
              (CFT.Foundations.shortExact_function_exact hSA)
              ((Rep.mono_iff_injective SA.f).1 hSA.mono_f)
              hA' hAmid hA'' hcf hcg hLC (i - 1) (by omega)
            ≫ eqToHom (by rw [show (i - 1) + 1 = i from by ring]))
          (𝟙 (tateProfinite B m)) ≫ pairing' := by
  -- **Joint-epi descent over the positive factor** (mirrors
  -- `profiniteCup_compat_delta_fst_fg`). `tateProfinite B m` (m ≥ 1) is the
  -- inflation colimit and `tensorLeft _` preserves colimits, so the level-`U`
  -- coprojections `𝟙 ⊗ tateProfiniteι B m U` are jointly epic
  -- (`tensor_tateProfiniteι_hom_ext`); the identity reduces to the per-layer
  -- kernel `profiniteCup_compat_delta_fst_lc_perU`.
  refine tensor_tateProfiniteι_hom_ext (A := B) m (by omega) _ _ ?_
  intro U
  exact profiniteCup_compat_delta_fst_lc_perU B SA SC hSA hSC φ_mid φ' φ'' hφ' hφ''
    hA' hAmid hA'' hcf hcg hLC UC hC₁ hC₂ hC₃ i m hi hm hq pairing'' pairing'
    hpairing'' hpairing' U

end CompatDelta

end CFT.ProfiniteCup
