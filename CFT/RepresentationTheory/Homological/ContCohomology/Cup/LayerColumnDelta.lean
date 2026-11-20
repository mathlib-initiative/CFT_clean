/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundary

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnCofinal


/-!
# The first-factor snake map as `lim_U` of the layer column connecting maps
(`prop:profinite-cup-compat-divisible-neg`, LAYER route)

Building block `profinite-cup-10-4` for the negative branch of
`prop:profinite-cup-compat` (`profiniteCup_compat_evalDelta_divisible_neg`,
`CFT/ProfiniteCup/Compat.lean`), blueprint.tex ~6790–6826.

The first-factor connecting map of the negative branch is the level-compact
universal-norm snake map `ClassFieldTheory.tateδLES` (blueprint
`cf:tate-les-lc`(i)) of the contravariant dual sequence `groupCohomology.dualSC SA C`.  For
`m ≤ -2` (so both `m ≤ -1` and `m + 1 ≤ -1`) this map is, by construction, the
inverse limit over the open normal subgroups `U` of the finite-layer Tate
connecting maps of the short-exact universal-norm columns
`0 → \UN_U(A'') → \UN_U(A) → \UN_U(A') → 0` at each layer `G/U` — this is exactly
what `tateδLES` is *defined* to be: it is `flexibility` (`cf:flexibility`,
degrees `≤ -1`) at source and target, threaded through `limit.lift` of the
`\UN`-column boundary cone `unSurjColumnδCone` (whose legs are the transported
finite-layer boundaries `unSurjColumnδFlex'` = `unSurjColumnδ`, the finite Tate
connecting maps of the columns) and the cofinality `Functor.Initial.limitIso`.

This module makes that "`= lim_U` of layer column `δ`'s" content into a usable,
machine-checked identity: the **layer-`U` projection compatibility** of
`tateδLESNeg`.  For every open normal `U` at which the `\UN`-norm-image map is
surjective (`U : (unNormImageSurjProperty A A'' j).FullSubcategory`, the cofinal
system where the layer column is short exact and the layer `δ` is defined),

  `tateδLESNeg … n ≫ flexibility_target.hom ≫ (residual limit projection at U)`
    `= flexibility_source.hom ≫ (source limit projection at U) ≫ unSurjColumnδFlex'_U`,

i.e. the `U`-component of `tateδLESNeg` (read through the target flexibility limit)
is precisely the finite-layer column boundary leg `unSurjColumnδFlex'` at `U`,
precomposed with the `U`-component of the source (read through the source
flexibility limit).  Since the source/target profinite Tate groups *are* those
limits (via `cf:flexibility`), this is the statement that `tateδLES` is the
`lim_U` of the layer column connecting maps for `m ≤ -2`.

The remaining endpoint `m = -1` (target degree `m + 1 = 0`) is **not** covered by
this flexibility identity: it is the terminal `Ĥ⁻¹ → Ĥ⁰` segment of
`cf:tate-les-lc`(i), given by `tateδLES_neg_one` (`= tateδZero`), and is consumed
directly in the final assembly (`profinite-cup-10-5`).

## Main result

* `ClassFieldTheory.tateδLESNeg_comp_flexibilityLimitπ` — the layer-`U`
  projection compatibility above (`n ≤ -1`, `n + 1 ≤ -1`).
  -- blueprint.tex cf:tate-les-lc(i), cf:flexibility, cf:universal-norms
* `ClassFieldTheory.tateδLES_comp_flexibilityLimitπ` — the same, restated for
  `tateδLES` in the strict branch `n < -1` via `tateδLES_of_lt`.

## Reuse

`tateδLESNeg` / `tateδLESNeg_eq` / `tateδLES_of_lt`, `unSurjColumnδCone`
(cone legs = `unSurjColumnδFlex'`), `unNormImageSurjProperty_ι_initial`
(cofinality), `flexibility` (`cf:flexibility`), `flexibleFamilyResidual`,
`univNormFamily` / `unUnivNormFamily`, `CategoryTheory.Functor.Initial.limitIso`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **`.hom` cone-leg law of `Functor.Initial.limitIso`.**  For an initial
functor `ι'` and a diagram `F`, the cofinality isomorphism composed with the full
projection at `ι'.obj V` is the restricted projection at `V`.  Local reproof of
the (private) `initial_limitIso_hom_π` of `NakayamaTateNonposLimitLegConeLeg`. -/
private theorem initial_limitIso_hom_π {J K E : Type*} [Category J] [Category K]
    [Category E] (ι' : J ⥤ K) [ι'.Initial] (F : K ⥤ E)
    [HasLimit F] (V : J) :
    (Functor.Initial.limitIso ι' F).hom ≫ limit.π F (ι'.obj V) = limit.π (ι' ⋙ F) V := by
  rw [← Iso.eq_inv_comp, Functor.Initial.limitIso_inv, limit.pre_π]

/-- **Layer-`U` projection compatibility of the negative-range snake map**
(blueprint `cf:tate-les-lc`(i), `cf:flexibility`; blueprint.tex ~6790–6826):
`tateδLESNeg` is the inverse limit over `U` of the finite-layer column boundary
legs `unSurjColumnδFlex'` (the finite Tate connecting maps of the universal-norm
columns `0 → \UN_U(A'') → \UN_U(A) → \UN_U(A') → 0`).  Concretely, its `U`-th
component through the target flexibility limit equals the source `U`-th component
followed by the layer column boundary at `U`, for every `U` in the cofinal
`UNNormImageSurjAt` system.  Proof: unfold `tateδLESNeg` (`tateδLESNeg_eq`),
cancel the inverse-then-forward target flexibility iso, push the cofinality
`Functor.Initial.limitIso` through the projection (`initial_limitIso_hom_π`), and
read off the cone leg via `limit.lift_π` (the leg of `unSurjColumnδCone` is
exactly `flexibilityLimitπ_U ≫ unSurjColumnδFlex'_U`). -/
-- blueprint.tex cf:tate-les-lc(i) (tateδLES = lim_U of layer column δ's, m ≤ -2)
-- blueprint.tex cf:flexibility (source/target profinite Tate = flexibility limits)
-- blueprint.tex cf:universal-norms (the universal-norm columns whose δ's are limited)
theorem tateδLESNeg_comp_flexibilityLimitπ (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1)
    (U : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    tateδLESNeg A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1
        ≫ (flexibility hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
            (flexibleFamilyResidual_isClosed hij hexact hmono hA' hA hA'' hi hj) hn1).hom
        ≫ limit.π ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1) U.obj
      = (flexibility hA'' (univNormFamily A'')
            (fun V => layerUniversalNorms_isClosed hA'' V) hn).hom
        ≫ (unUnivNormFamily A'').flexibilityLimitπ n hn U.obj
        ≫ unSurjColumnδFlex' A' A A'' i j hij hexact hmono U.obj U.property n := by
  have := unNormImageSurjProperty_ι_initial A A'' j h
  -- Unfold to the explicit flexibility/`limit.lift`/cofinality composite, then
  -- name the target-side legs so the core rewrites never touch the source
  -- flexibility iso (and its `univNormFamily`/`unUnivNormFamily` defeq).
  rw [tateδLESNeg_eq A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1]
  set diag := (unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1 with hdiag
  set cone := unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1 with hcone
  set cofinal := Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι diag with hcofinal
  set flexTgt := flexibility hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
    (flexibleFamilyResidual_isClosed hij hexact hmono hA' hA hA'' hi hj) hn1 with hflexTgt
  -- Clean core identity (both flexibility isos removed): push the cofinality iso
  -- through the full projection at `U.obj = ι.obj U` (`initial_limitIso_hom_π`),
  -- then read off the cone leg of `unSurjColumnδCone` (`limit.lift_π`).
  have key : limit.lift ((unNormImageSurjProperty A A'' j).ι ⋙ diag) cone
        ≫ cofinal.hom ≫ limit.π diag U.obj
      = (unUnivNormFamily A'').flexibilityLimitπ n hn U.obj
        ≫ unSurjColumnδFlex' A' A A'' i j hij hexact hmono U.obj U.property n :=
    (congrArg (limit.lift ((unNormImageSurjProperty A A'' j).ι ⋙ diag) cone ≫ ·)
        (initial_limitIso_hom_π (unNormImageSurjProperty A A'' j).ι diag U)).trans
      (limit.lift_π cone U)
  -- Cancel `flexTgt.inv ≫ flexTgt.hom` in term mode (full-transparency defeq
  -- absorbs the `limit diag` vs `flexTgt.flexibilityLimit` wall a `rw` motive
  -- rejects) and combine with `key`.
  have tail : limit.lift ((unNormImageSurjProperty A A'' j).ι ⋙ diag) cone
        ≫ cofinal.hom ≫ flexTgt.inv ≫ flexTgt.hom ≫ limit.π diag U.obj
      = (unUnivNormFamily A'').flexibilityLimitπ n hn U.obj
        ≫ unSurjColumnδFlex' A' A A'' i j hij hexact hmono U.obj U.property n :=
    (congrArg (limit.lift ((unNormImageSurjProperty A A'' j).ι ⋙ diag) cone
        ≫ cofinal.hom ≫ ·)
      (Iso.inv_hom_id_assoc flexTgt (limit.π diag U.obj))).trans key
  -- Whisker `tail` by the (shared) source flexibility iso; `congrArg` elaborates at
  -- full transparency (with zeta), absorbing both the source `univNormFamily`
  -- defeq and the `set`-fold of the raw `limit.lift`/`limit.π` positions.
  simp only [Category.assoc]
  exact congrArg
    ((flexibility hA'' (univNormFamily A'')
        (fun V => layerUniversalNorms_isClosed hA'' V) hn).hom ≫ ·) tail

/-- **Layer-`U` projection compatibility of `tateδLES` (strict negative branch)**
(blueprint `cf:tate-les-lc`(i), `cf:flexibility`): the same identity as
`tateδLESNeg_comp_flexibilityLimitπ`, phrased for the connecting map `tateδLES`
itself in the strict branch `n < -1` (where `tateδLES = tateδLESNeg` by
`tateδLES_of_lt`).  This is the form directly consumed by the final assembly
(`profinite-cup-10-5`) for the first (`Hom(-,C)`) factor at degrees `m ≤ -2`; the
`m = -1` endpoint is handled separately by `tateδLES_neg_one`. -/
-- blueprint.tex cf:tate-les-lc(i) (tateδLES = lim_U of layer column δ's, m ≤ -2)
theorem tateδLES_comp_flexibilityLimitπ (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1)
    (U : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    tateδLES A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn
        ≫ (flexibility hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
            (flexibleFamilyResidual_isClosed hij hexact hmono hA' hA hA'' hi hj) hn1).hom
        ≫ limit.π ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1) U.obj
      = (flexibility hA'' (univNormFamily A'')
            (fun V => layerUniversalNorms_isClosed hA'' V) hn).hom
        ≫ (unUnivNormFamily A'').flexibilityLimitπ n hn U.obj
        ≫ unSurjColumnδFlex' A' A A'' i j hij hexact hmono U.obj U.property n := by
  rw [tateδLES_of_lt A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1]
  exact tateδLESNeg_comp_flexibilityLimitπ A' A A'' i j hij hexact hmono
    hA' hA hA'' hi hj h n hn hn1 U

end ClassFieldTheory
