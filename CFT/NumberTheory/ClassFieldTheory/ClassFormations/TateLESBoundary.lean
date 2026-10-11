/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZero

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnBoundaryCone

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnCofinal


/-!
# Part 9: the negative-range boundary `δⁱ` of the level-compact Tate LES

Task `class-formations-2-1-3-1` (blueprint `\label{cf:tate-les-lc}`(i),
`\label{cf:universal-norms-limit}` / `\label{cf:universal-norms-lc}`,
blueprint.tex ~7250–7356).  For a left-exact sequence `0 → A' →ⁱ A →ʲ A''` of
level-compact `G`-modules and `i ≤ -1`, this module assembles the connecting map

  `δⁱ : tateProfinite A'' i ⟶ tateProfinite A' (i+1)`

of the level-compact Tate long exact sequence, carrying the explicit
level-compact surjectivity hypothesis `UNSurjHyp A A'' j`.

## Assembly

The construction splits on the position of `i` in `i ≤ -1`:

* **`i ≤ -2`** (so both `i ≤ -1` and `i+1 ≤ -1`): the connecting map is the
  composite of

    - the `flexibility` isomorphism at the source
      `tateProfinite A'' i ≅ (univNormFamily A'').flexibilityLimit i`,
    - `limit.lift` of the negative-range boundary cone `unSurjColumnδCone`
      (whose legs are the transported finite-layer boundaries
      `surjColumnδFlex`, precomposed with the source flexibility projections),
      landing in the **restricted** limit over the cofinal `NormImageSurjAt`
      subcategory,
    - the cofinality limit isomorphism (`Functor.Initial.limitIso` from
      `unNormImageSurjProperty_ι_initial`) identifying that restricted limit with
      the **full** `(flexibleFamilyResidual …).flexibilityLimit (i+1)`,
    - the inverse of the target `flexibility` isomorphism
      `tateProfinite A' (i+1) ≅ (flexibleFamilyResidual …).flexibilityLimit (i+1)`.

* **`i = -1`** (target degree `0`): the terminal connecting map `δ⁻¹` supplied
  by `tateδZero` (`class-formations-2-1-3-1-5`), whose target is
  `tateProfinite A' 0`.  This is the boundary of the terminal segment
  `… → Θ⁻¹(G,A'') →ᵟ Θ⁰(G,A') → …` of `cf:tate-les-lc`(i), which the
  negative-range `flexibility` machinery (target degree `≤ -1`) does not cover.

The two branches are combined by a case split on `i ≤ -1`, giving `δⁱ` faithfully
for the **whole** range `i ≤ -1`.  The left-exactness data `(hij, hexact, hmono)`
and `UNSurjHyp A A'' j` are carried throughout and never strengthened
or dropped.

## Reuse

`flexibility` (`TateLES.lean`), `unSurjColumnδCone`
(`UNSurjectivityColumnBoundaryCone.lean`), `unNormImageSurjProperty_ι_initial` /
cofinality (`SurjectivityColumnCofinal.lean`), `tateδZero`
(`TateLESBoundaryZero.lean`), `CategoryTheory.Functor.Initial.limitIso`,
`univNormFamily`, `flexibleFamilyResidual`, `unSurjColumnδCone`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The negative-range (`n ≤ -2`, so `hn1 : n + 1 ≤ -1`) flexibility composite
underlying the connecting map `tateδLES`, split out as an auxiliary definition so
that the cofinality `Functor.Initial.limitIso` instance can be supplied locally.
Exposed to downstream code via `tateδLES_of_lt`. -/
-- blueprint.tex cf:tate-les-lc(i) (negative-range flexibility route, n ≤ -2)
noncomputable def tateδLESNeg (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1) :
    tateProfinite A'' n ⟶ tateProfinite A' (n + 1) :=
  haveI := unNormImageSurjProperty_ι_initial A A'' j h
  (flexibility hA'' (univNormFamily A'')
      (fun V => layerUniversalNorms_isClosed hA'' V) hn).hom
    ≫ limit.lift _ (unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1)
    ≫ (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
        ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)).hom
    ≫ (flexibility hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
        (flexibleFamilyResidual_isClosed hij hexact hmono hA' hA hA'' hi hj) hn1).inv

/-- **The negative-range boundary `δⁱ` of the level-compact Tate LES**
(blueprint `\label{cf:tate-les-lc}`(i), blueprint.tex ~7250–7356): for a
left-exact sequence `0 → A' →ⁱ A →ʲ A''` of level-compact `G`-modules with
`UNSurjHyp A A'' j` and `i ≤ -1`, the connecting map

  `δⁱ : tateProfinite A'' i ⟶ tateProfinite A' (i+1)`.

For `i ≤ -2` it is the flexibility-threaded composite of the source flexibility
iso, `limit.lift` of the boundary cone `unSurjColumnδCone`, the cofinality
`limitIso`, and the inverse target flexibility iso.  For `i = -1` (target degree
`0`) it is the terminal map `tateδZero`. -/
-- blueprint.tex cf:tate-les-lc(i) (the connecting map δⁱ, i ≤ -1)
-- blueprint.tex cf:universal-norms-limit (universal-norm columns feeding tateδ)
noncomputable def tateδLES (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) (n : ℤ) (hn : n ≤ -1) :
    tateProfinite A'' n ⟶ tateProfinite A' (n + 1) :=
  if hne : n = -1 then
    -- `n = -1`: terminal connecting map `δ⁻¹` at target degree `0`, transported
    -- along `n = -1` (source) and `n + 1 = 0` (target).
    eqToHom (by rw [hne]) ≫ tateδZero A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h
      ≫ eqToHom (by rw [hne]; norm_num)
  else
    -- `n < -1`, i.e. `n ≤ -2`, so also `n + 1 ≤ -1`: negative-range flexibility route.
    have hn1 : n + 1 ≤ -1 := by
      have : n < -1 := lt_of_le_of_ne hn hne
      omega
    tateδLESNeg A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1

/-- Characterization of `tateδLES` in the `n = -1` branch: it is the terminal
connecting map `tateδZero` transported along `n = -1` (source) and `(-1)+1 = 0`
(target) via `eqToHom`. Proved directly from the `dite` definition (`dite_eq_left`). -/
-- blueprint.tex cf:tate-les-lc(i) (δ⁻¹ branch, target degree 0)
theorem tateδLES_neg_one (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) (hn : (-1 : ℤ) ≤ -1) :
    tateδLES A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h (-1) hn
      = eqToHom (by norm_num) ≫ tateδZero A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h
        ≫ eqToHom (by norm_num) := by
  rw [tateδLES, dite_eq_left rfl]

/-- Characterization of `tateδLES` in the strict branch `n < -1` (so
`hn1 : n + 1 ≤ -1`): it is the explicit flexibility/`limit.lift`/cofinality
composite. Proved directly from the `dite` definition (`dite_eq_right`). -/
-- blueprint.tex cf:tate-les-lc(i) (negative-range flexibility route, n ≤ -2)
theorem tateδLES_of_lt (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1) :
    tateδLES A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn
      = tateδLESNeg A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1 := by
  have hne : n ≠ -1 := by omega
  rw [tateδLES, dite_eq_right hne]

/-- Explicit-composite unfolding of the negative-range branch `tateδLESNeg`. -/
-- blueprint.tex cf:tate-les-lc(i) (negative-range flexibility route, n ≤ -2)
theorem tateδLESNeg_eq (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1) :
    haveI := unNormImageSurjProperty_ι_initial A A'' j h
    tateδLESNeg A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1
      = (flexibility hA'' (univNormFamily A'')
          (fun V => layerUniversalNorms_isClosed hA'' V) hn).hom
        ≫ limit.lift _ (unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1)
        ≫ (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
            ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)).hom
        ≫ (flexibility hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
            (flexibleFamilyResidual_isClosed hij hexact hmono hA' hA hA'' hi hj) hn1).inv :=
  rfl

end ClassFieldTheory
