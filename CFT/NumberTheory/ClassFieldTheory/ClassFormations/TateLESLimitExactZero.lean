/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESLimitExactInputZero

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESLimitExact

-- `IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful` (Mathlib.CategoryTheory.Filtered.Final)
-- is not pulled in transitively by CFT's import closure; import it directly.
public import Mathlib.CategoryTheory.Filtered.Final

/-!
# Part 9: the degree-`0` UN-column limit middle-exactness of the Tate LES

Task `…-elbridge-2-1-1-2-3-1-1-1-limitexactzero`.  This module composes the
already-assembled degree-`0` per-object middle-exactness input
(`TateLESLimitExactInputZero.lean`) with the finite-layer Mittag-Leffler /
Kőnig cofiltered-limit exactness combinator
`ClassFieldTheory.shortComplex_limit_exact_of_finite`
(`TateLESLimitExact.lean`) into the missing **top-level** degree-`0` limit
middle-exactness of the UN-column

  `F₁Zero →(ιZero) F₂Zero →(jZero) F₃Zero`

over the cofinal `unNormImageSurjProperty` subcategory
`J := (unNormImageSurjProperty A A'' j).FullSubcategory`, for a left-exact
sequence `0 → A' →ⁱ A →ʲ A''` (`i ≫ j = 0`, `i` mono, `i`/`j` exact).

This is the degree-`0` analogue of the negative-range middle-node limit exactness
`unTateMiddleLimitExact` (`TateLESAMiddleLimitCompact.lean`), but built with the
**finite** combinator rather than the compact engine.  The Mittag-Leffler /
topological Kőnig hypotheses of the general compact engine are discharged from
finiteness of the leading layers `F₁Zero.obj V = Θ⁰(G/V, A'(V))` by
`shortComplex_limit_exact_of_finite`; **no per-layer continuity data is needed**,
and — crucially — the argument uses only the cofinal UN-surjectivity hypothesis
`UNSurjHyp A A'' j` (which supplies cofilteredness of `J` via the initiality of
the cofinal inclusion `unNormImageSurjProperty_ι_initial`).  In particular
**`LayerUniversalNormsDivisible A` (`hdiv`) is not assumed**: blueprint
`cf:tate-les-lc`(i) exactness holds under the cofinal UN-surjectivity hypothesis
alone.

The finiteness of the leading layers is carried as the explicit hypothesis
`hfin : ∀ V, Finite (F₁Zero.obj V)`.  At `k = ℤ` with `Module.Finite ℤ A'` this is
discharged directly by
`ClassFieldTheory.unTateMiddleF₁Zero_finite A' A A'' i j hij`
(`TateLESLimitExactInputZero.lean`), i.e.
`fun V => unTateMiddleF₁Zero_finite A' A A'' i j hij V`.  (The statement is kept
`k`-polymorphic rather than specialised to `Rep ℤ G` precisely to avoid the
spurious `Module ℤ`-instance diamond on the `Rep` carriers — `A'.hV2` vs
`AddCommGroup.toIntModule` — that a literal `Rep ℤ G` binder of
`Function.Exact i.hom.toLinearMap j.hom.toLinearMap` triggers; the caller passes
the finiteness witness in and never needs to restate the exactness hypotheses at
`ℤ`.)

## What this delivers

* `unTateMiddleLimitExactZero` — the **middle exactness** of the degree-`0`
  UN-column limit short complex
  `varprojlim_V Θ⁰(G/V, A'(V)) → varprojlim_V Θ⁰(G/V, \UN_V A)
    → varprojlim_V Θ⁰(G/V, \UN_V A'')`, i.e.
  `(ShortComplex.mk (limMap ιZero) (limMap jZero) …).Exact`; the general
  degree-`0` `Θ⁰`-limit exact sequence.
* `unTateMiddleLimitExactZero_range` — the element-level read-off directly
  consumable downstream: an element `m` of the `F₂Zero`-limit (the middle
  `varprojlim_V \UN_V(A)`) whose `jZero`-limit image vanishes lies in the image
  of the `F₁Zero`-limit map `limMap ιZero` from `varprojlim_V A'(V)`.

Both are **general** (independent of any particular class `ã`); the residual
read-off `flexTateZeroDiag_ker = residualDenomLimit`
(`UNDegreeZeroFlexibilityCompareAlg.lean`) is applied by the *consumer*, not
here.

-- blueprint.tex cf:tate-les-lc (i) (degree-0 UN-column limit middle-exactness)
-- blueprint.tex foundations:tate-les (Thm. 1.12) (per-layer middle exactness at degree 0)
-- blueprint.tex cf:universal-norms-lean (Mittag-Leffler via finiteness)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- Cofilteredness of the cofinal `unNormImageSurjProperty` index category `J`,
from the initiality of the cofinal inclusion `unNormImageSurjProperty_ι_initial`
(needs the cofinal UN-surjectivity hypothesis `h : UNSurjHyp A A'' j`). -/
theorem isCofiltered_unNormImageSurjProperty (A A'' : Rep k G) (j : A ⟶ A'')
    (h : UNSurjHyp A A'' j) :
    IsCofiltered (unNormImageSurjProperty A A'' j).FullSubcategory := by
  have : Nonempty (OpenNormalSubgroup G) := ⟨topOpenNormal⟩
  have : IsCofiltered (OpenNormalSubgroup G) :=
    { __ := (inferInstance : IsCofilteredOrEmpty (OpenNormalSubgroup G))
      nonempty := ⟨topOpenNormal⟩ }
  have hinit : (unNormImageSurjProperty A A'' j).ι.Initial :=
    unNormImageSurjProperty_ι_initial A A'' j h
  have hex : ∀ d : OpenNormalSubgroup G,
      ∃ c, Nonempty ((unNormImageSurjProperty A A'' j).ι.obj c ⟶ d) := by
    intro d
    obtain ⟨c⟩ := (inferInstance :
      Nonempty (CostructuredArrow (unNormImageSurjProperty A A'' j).ι d))
    exact ⟨c.left, ⟨c.hom⟩⟩
  exact IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful _ hex

/-- **Degree-`0` UN-column limit middle-exactness** (blueprint.tex
`cf:tate-les-lc`(i), degree `0`).

For a left-exact sequence `0 → A' →ⁱ A →ʲ A''` satisfying the cofinal
UN-surjectivity hypothesis `h : UNSurjHyp A A'' j`, and with the leading
degree-`0` layers `F₁Zero.obj V = Θ⁰(G/V, A'(V))` **finite** (`hfin`), the
degree-`0` UN-column limit short complex

  `varprojlim_V Θ⁰(G/V, A'(V)) → varprojlim_V Θ⁰(G/V, \UN_V A)
      → varprojlim_V Θ⁰(G/V, \UN_V A'')`

is exact at the middle.

Proof: apply the finite-layer cofiltered-limit exactness combinator
`shortComplex_limit_exact_of_finite` to the assembled degree-`0` input — the
composite-zero `unTateMiddle_comp_zeroZero`, the per-object middle-exactness
`unTateMiddleExactZero`, and the leading-layer finiteness `hfin`.
Cofilteredness of the index category `J` comes from
`isCofiltered_unNormImageSurjProperty` (supplied by `h`).
`LayerUniversalNormsDivisible A` (`hdiv`) is **not** used.

At `k = ℤ` with `Module.Finite ℤ A'` the finiteness hypothesis `hfin` is
discharged by `fun V => unTateMiddleF₁Zero_finite A' A A'' i j hij V`. -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 UN-column limit middle-exactness)
theorem unTateMiddleLimitExactZero (A' A A'' : Rep k G)
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (h : UNSurjHyp A A'' j)
    (hfin : ∀ V : (unNormImageSurjProperty A A'' j).FullSubcategory,
      Finite ((unTateMiddleF₁Zero A' A A'' i j hij).obj V)) :
    (ShortComplex.mk
      (limMap (unTateMiddleιZero A' A A'' i j hij hexact hmono))
      (limMap (unTateMiddlejZero A A'' j))
      (ContinuousCohomology.limMap_comp_eq_zero' _ _
        (unTateMiddle_comp_zeroZero A' A A'' i j hij hexact hmono))).Exact := by
  have : IsCofiltered (unNormImageSurjProperty A A'' j).FullSubcategory :=
    isCofiltered_unNormImageSurjProperty A A'' j h
  have : ∀ V : (unNormImageSurjProperty A A'' j).FullSubcategory,
      Finite ((unTateMiddleF₁Zero A' A A'' i j hij).obj V) := hfin
  exact shortComplex_limit_exact_of_finite _ _
    (unTateMiddle_comp_zeroZero A' A A'' i j hij hexact hmono)
    (unTateMiddleExactZero A' A A'' i j hij hexact hmono)

/-- **Element-level read-off of the degree-`0` limit middle-exactness.**  This is
the form directly consumable by the residual finite-Tate read-off downstream: an
element `m` of the `F₂Zero`-limit `varprojlim_V \UN_V(A)` whose `jZero`-limit
image in `varprojlim_V \UN_V(A'')` vanishes lies in the image of the `F₁Zero`-limit
map `limMap ιZero` from `varprojlim_V A'(V)`.

General in `m` (independent of any particular class): it is the elementwise
`ker ⊆ range` extracted from `unTateMiddleLimitExactZero` via
`ShortComplex.moduleCat_exact_iff`. -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 limit exactness, element read-off)
theorem unTateMiddleLimitExactZero_range (A' A A'' : Rep k G)
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (h : UNSurjHyp A A'' j)
    (hfin : ∀ V : (unNormImageSurjProperty A A'' j).FullSubcategory,
      Finite ((unTateMiddleF₁Zero A' A A'' i j hij).obj V))
    (m : (limit (unTateMiddleF₂Zero A A'' j) : ModuleCat.{u} k))
    (hm : (limMap (unTateMiddlejZero A A'' j)) m = 0) :
    ∃ a, (limMap (unTateMiddleιZero A' A A'' i j hij hexact hmono)) a = m :=
  (ShortComplex.moduleCat_exact_iff _).1
    (unTateMiddleLimitExactZero A' A A'' i j hij hexact hmono h hfin) m hm

end ClassFieldTheory
