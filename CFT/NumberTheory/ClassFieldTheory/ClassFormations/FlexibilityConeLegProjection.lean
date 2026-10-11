/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityCoeffNaturality


/-!
# Part 9: cone-leg-shape projection naturality of `tateProfiniteMap`

Task `class-formations-6-1-3`.  This module records the **cone-leg-shape**
projection-naturality bridges of `tateProfiniteMap` in the coordinates the
`δⁿ` cone leg of `class-formations-6-1` actually consumes — the
`flexibilityLimitπ`-only forms (no trailing `map (inclusion U)` factor),
landing directly in the universal-norm layer `unLayerRep _ U =
(unSurjColumn _ _ j U).X₃` so they compose on the nose with the UN-column
boundary flex map `unSurjColumnδFlex'`.

Unlike the `map (inclusion U)`-shaped lemmas of
`class-formations-6-1-2-1` (`FlexibilityProjectionNaturality.lean`), which land
in `Θⁿ(fixedRep _ U)` via `tateProfiniteπ`, these bridges land in the
universal-norm layer directly, threaded through the layer coefficient maps
`(unSurjColumn A A'' j U).g = unNormImageRepHom` (source `j`-side) and
`unSurjColumnResidualCoeff` (residual `i`-side).

## Proof route

The genuine content is entirely supplied by `class-formations-6-1-3-1` and
`class-formations-6-1-3-2`:

* the *projection compatibility* of the induced flexibility-limit coefficient
  maps (`unFlexibilityLimitCoeffMap_π` / `unFlexibilityLimitCoeffMapResidual_π`,
  `UNFlexibilityLimitCoeffMap.lean`);
* the *coefficient-naturality of the flexibility iso*
  (`flexibility_hom_comp_unFlexibilityLimitCoeffMap` /
  `flexibility_hom_comp_unFlexibilityLimitCoeffMapResidual`,
  `FlexibilityCoeffNaturality.lean`).

Given these, each bridge is a two-rewrite reassociation: rewrite the trailing
`flexibilityLimitπ ≫ (layer coeff map)` block via projection compatibility into
`(induced coeff map) ≫ flexibilityLimitπ`, then rewrite the leading
`flexibility.hom ≫ (induced coeff map)` block via the iso naturality into
`tateProfiniteMap ≫ flexibility.hom`.

## Main results

* `tateProfiniteMap_comp_flexibilityLimitπ_bridge` — source `j`-side (`n ≤ -1`).
* `tateProfiniteMap_comp_flexibilityLimitπ_bridgeResidual` — residual `i`-side
  (target degree `n + 1 ≤ -1`).

## Reuse

`tateProfiniteMap` (`TateFunctor.lean`); `flexibility` (`TateLES.lean`);
`unUnivNormFamily` / `unResidualFamily` / `.flexibilityLimitπ`
(`UNFlexibleFamily.lean`); `unSurjColumn` / `unNormImageRepHom`
(`UNSurjectivityColumn.lean`); `unFlexibilityLimitCoeffMap_π` /
`unFlexibilityLimitCoeffMapResidual_π` / `unSurjColumnResidualCoeff`
(`UNFlexibilityLimitCoeffMap.lean`);
`flexibility_hom_comp_unFlexibilityLimitCoeffMap` /
`flexibility_hom_comp_unFlexibilityLimitCoeffMapResidual`
(`FlexibilityCoeffNaturality.lean`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology
  TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## Generic reassociation combinator

Both bridges are the *same* elementary reassociation of a projection-compatibility
square (`P`) against a coefficient-naturality square of the flexibility iso (`N`).
We isolate that content in a combinator proved over abstract morphisms.  This is
essential: the concrete goals contain `flexibility …` applications whose closedness
certificate is only definitionally the family's `sub`-closedness, so a direct `rw`
fails the `instances`-transparency motive re-check; applying this combinator by
`exact` unifies at default transparency instead. -/

/-- **Reassociation of a projection square against a coefficient-naturality square.**
Given `P : π ≫ h = C ≫ π''` and `N : f ≫ C = tp ≫ f''`, we get
`tp ≫ f'' ≫ π'' = f ≫ π ≫ h`. -/
theorem coneLegBridge_of {𝒞 : Type*} [Category 𝒞] {W X L L'' M M'' : 𝒞}
    (tp : W ⟶ X) (fpp : X ⟶ L'') (pipp : L'' ⟶ M'')
    (f : W ⟶ L) (pi : L ⟶ M) (h : M ⟶ M'') (C : L ⟶ L'')
    (P : pi ≫ h = C ≫ pipp) (N : f ≫ C = tp ≫ fpp) :
    tp ≫ fpp ≫ pipp = f ≫ pi ≫ h := by
  calc tp ≫ fpp ≫ pipp
      = (tp ≫ fpp) ≫ pipp := by rw [Category.assoc]
    _ = (f ≫ C) ≫ pipp := by rw [N]
    _ = f ≫ C ≫ pipp := by rw [Category.assoc]
    _ = f ≫ pi ≫ h := by rw [← P]

/-! ## Source `j`-side (`A → A''`), degree `n ≤ -1` -/

/-- **Cone-leg-shape projection naturality of `tateProfiniteMap`, source side**
(blueprint `\label{cf:flexibility}` / `cf:tate-les-lc`(i)).  For `j : A ⟶ A''`,
`n ≤ -1`, and a layer `U`, the `flexibilityLimitπ`-only bridge — with no trailing
`map (inclusion U)` factor — lands directly in the universal-norm layer
`unLayerRep A'' U = (unSurjColumn A A'' j U).X₃`, via the layer `g`-map
`(unSurjColumn A A'' j U).g = unNormImageRepHom A A'' j U`:

  `tateProfiniteMap A A'' j n ≫ flexA''.hom ≫ (unUnivNormFamily A'').flexibilityLimitπ n hn U`
    `= flexA.hom ≫ (unUnivNormFamily A).flexibilityLimitπ n hn U`
    `    ≫ (tateCohomologyFunctor n).map (unSurjColumn A A'' j U).g`.

This is the exact leading leg the `δⁿ` cone leg of `class-formations-6-1`
consumes: post-composing with `unSurjColumnδFlex' … U` and applying
`unSurjColumnδFlex'_gmap_comp` (`class-formations-6-1-2-2` fact 1) gives `0`. -/
-- blueprint.tex cf:tate-les-lc(i)
--   (cone-leg-shape projection naturality of tateProfiniteMap, source side)
theorem tateProfiniteMap_comp_flexibilityLimitπ_bridge (A A'' : Rep k G) (j : A ⟶ A'')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'') (n : ℤ) (hn : n ≤ -1)
    (U : OpenNormalSubgroup G) :
    tateProfiniteMap A A'' j n
        ≫ (flexibility hA'' (univNormFamily A'')
            (fun V => layerUniversalNorms_isClosed hA'' V) hn).hom
        ≫ (unUnivNormFamily A'').flexibilityLimitπ n hn U
      = (flexibility hA (univNormFamily A)
            (fun V => layerUniversalNorms_isClosed hA V) hn).hom
        ≫ (unUnivNormFamily A).flexibilityLimitπ n hn U
        ≫ (tateCohomologyFunctor n).map (unSurjColumn A A'' j U).g := by
  -- `(unSurjColumn A A'' j U).g` is definitionally `unNormImageRepHom A A'' j U`, so the
  -- projection-compatibility `P` (stated with `unNormImageRepHom`) unifies with the goal.
  exact coneLegBridge_of _ _ _ _ _ _ _
    (unFlexibilityLimitCoeffMap_π A A'' j n hn U)
    (flexibility_hom_comp_unFlexibilityLimitCoeffMap A A'' j hA hA'' n hn)

/-! ## Residual `i`-side (`A' → A`), target degree `n + 1 ≤ -1` -/

/-- **Cone-leg-shape projection naturality of `tateProfiniteMap`, residual side**
(blueprint `\label{cf:flexibility}` / `cf:tate-les-lc`(i)).  For `A' →ⁱ A →ʲ A''`
and target degree `n + 1 ≤ -1`, the `flexibilityLimitπ`-only bridge for the
residual coefficient map `tateProfiniteMap A' A i (n+1)`, landing in the residual
layer coordinates `unSurjColumnResidualCoeff` that the trailing leg of
`class-formations-6-1-2-2` fact 2 (`unSurjColumnδFlex'_comp_fmap`) consumes:

  `tateProfiniteMap A' A i (n+1) ≫ flexA.hom ≫ (unUnivNormFamily A).flexibilityLimitπ (n+1) hn1 U`
    `= flexA'.hom ≫ (unResidualFamily A' A A'' i j hij).flexibilityLimitπ (n+1) hn1 U`
    `    ≫ unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono U (n+1)`.

The closedness certificate `hcl'` for the residual family is a hypothesis
(matching the flexibility-iso signature). -/
-- blueprint.tex cf:tate-les-lc(i)
--   (cone-leg-shape projection naturality of tateProfiniteMap, residual side)
theorem tateProfiniteMap_comp_flexibilityLimitπ_bridgeResidual (A' A A'' : Rep k G)
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A)
    (hcl' : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hA'.topology V.toOpenSubgroup)
        (SetLike.coe ((flexibleFamilyResidual A' A A'' i j hij hexact hmono).sub V)))
    (m : ℤ) (hm : m ≤ -1) (U : OpenNormalSubgroup G) :
    tateProfiniteMap A' A i m
        ≫ (flexibility hA (univNormFamily A)
            (fun V => layerUniversalNorms_isClosed hA V) hm).hom
        ≫ (unUnivNormFamily A).flexibilityLimitπ m hm U
      = (flexibility hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono) hcl' hm).hom
        ≫ (unResidualFamily A' A A'' i j hij).flexibilityLimitπ m hm U
        ≫ unSurjColumnResidualCoeff A' A A'' i j hij hexact hmono U m := by
  exact coneLegBridge_of _ _ _ _ _ _ _
    (unFlexibilityLimitCoeffMapResidual_π A' A A'' i j hij hexact hmono m hm U)
    (flexibility_hom_comp_unFlexibilityLimitCoeffMapResidual A' A A'' i j hij hexact hmono
      hA' hA hcl' m hm)

end ClassFieldTheory
