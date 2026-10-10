/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESLimitExactInput

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESLimitExact

-- BUMP: `IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful`
-- (Mathlib.CategoryTheory.Filtered.Final)
-- is no longer pulled in transitively by CFT's import closure at `b0df0c4b`; import it directly.
public import Mathlib.CategoryTheory.Filtered.Final

/-!
# Part 9: hdiv-free finite-level `ker(N_U j)` layer diagram + limit middle-exactness

Task `…-deltavanish-…-1` (piece (A)).  This module delivers the load-bearing,
**hdiv-free**, finite-layer half of the degree-`(n ≤ -1)` surjectivity descent
`cf:tate-les-lc-surj`: the middle-exactness of the *limit* of the negative-range
universal-norm column short complex

  `0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0`,

built with the **finite** cofiltered-limit exactness combinator
`ClassFieldTheory.shortComplex_limit_exact_of_finite`
(`TateLESLimitExact.lean`) — so **no per-layer continuity data and no
`LayerUniversalNormsDivisible A` (`hdiv`) hypothesis** appears in its signature.
It is the exact negative-range analogue of the degree-`0`
`unTateMiddleLimitExactZero` (`TateLESLimitExactZero.lean`), and the finite
counterpart of the general-`k` compact-engine `unTateMiddleLimitExact`
(`TateLESAMiddleLimitCompact.lean`) — but built with the finite combinator, which
discharges the (otherwise large) continuity obligation `class-formations-6-2-2-1-1-1`
purely from layer finiteness.

## The realized objects (implementation note)

Piece (A) is the SES-of-Tate-layers `0 → A'(U) → \UN_U(A) → \UN_U(A'')` at each
level `U`.  The task's conceptual description names the left term `ker(N_U j)`
("the `A'(U)` term") and the middle/right terms `\UN_U(A)` / `\UN_U(A'')`.  The
established finiteness-supporting realization of these is the **flexibility Tate
layer** route `unTateMiddleF₁/F₂/F₃` (`TateLESLimitExactInput.lean`):

* `unTateMiddleF₁ = Θⁿ(G/V, A'(V))` — the residual `A'(V)` layer (the `A'(U)`
  term / the norm-kernel `Ĥⁿ` numerator);
* `unTateMiddleF₂ = Θⁿ(G/V, \UN_V(A))`, `unTateMiddleF₃ = Θⁿ(G/V, \UN_V(A''))`.

This is the *only* realization on which the finite combinator applies: the finite
Tate cohomology layers `Θⁿ(G/V, ·(V))` are finite (`unTateMiddleF₁_finite`, the
finite case of `foundations:annihilation` — `Θⁿ` of a finite group with a f.g.
`ℤ`-coefficient is `|G/V|`-torsion and f.g., hence finite), whereas the *raw*
submodule `ker(N_U j) ⊆ layerUniversalNorms A U ⊆ A` is **not** a `Finite` type
in general (e.g. `A = ℤ`), so the raw-submodule reading of the task text cannot
feed `shortComplex_limit_exact_of_finite`.  The layer maps `unTateMiddleι` (the
`.f` inclusion `α`) and `unTateMiddlej` (the norm `N_U(j)`, the `.g` map `β`) with
`α ≫ β = 0` (`unTateMiddle_comp_zero`) and per-level middle-exactness
(`unTateMiddleExact`) are exactly the natural transformations and layer exactness
the task asks for.

## What this delivers

* `unTateMiddleLimitExactFinite` — the negative-range (`n ≤ -1`) **middle
  exactness** of the UN-column *limit* short complex
  `varprojlim_V Θⁿ(G/V, A'(V)) → varprojlim_V Θⁿ(G/V, \UN_V A)
    → varprojlim_V Θⁿ(G/V, \UN_V A'')`, i.e.
  `(ShortComplex.mk (limMap α) (limMap β) …).Exact`, hdiv-free.
* `unTateMiddleLimitExactFinite_range` — the element-level `ker ⊆ range` read-off.

-- blueprint.tex cf:tate-les-lc (i) (negative-range UN-column limit middle-exactness)
-- blueprint.tex foundations:tate-les (Thm. 1.12) (per-layer middle exactness, n ≤ -1)
-- blueprint.tex cf:universal-norms-lean (Mittag-Leffler via finiteness)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- Cofilteredness of the cofinal `unNormImageSurjProperty` index category `J`,
from the initiality of the cofinal inclusion `unNormImageSurjProperty_ι_initial`
(needs the cofinal UN-surjectivity hypothesis `h : UNSurjHyp A A'' j`).  Mirrors
`isCofiltered_unNormImageSurjProperty` of the degree-`0` module. -/
theorem isCofiltered_unNormImageSurjProperty' (A A'' : Rep k G) (j : A ⟶ A'')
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

omit [TotallyDisconnectedSpace G] in
/-- **Negative-range UN-column limit middle-exactness** (blueprint.tex
`cf:tate-les-lc`(i), degree `n ≤ -1`), hdiv-free.

For a left-exact sequence `0 → A' →ⁱ A →ʲ A''` satisfying the cofinal
UN-surjectivity hypothesis `h : UNSurjHyp A A'' j`, and with the leading layers
`unTateMiddleF₁.obj V = Θⁿ(G/V, A'(V))` **finite** (`hfin`), the UN-column limit
short complex

  `varprojlim_V Θⁿ(G/V, A'(V)) → varprojlim_V Θⁿ(G/V, \UN_V A)
      → varprojlim_V Θⁿ(G/V, \UN_V A'')`

is exact at the middle.

Proof: apply the finite-layer cofiltered-limit exactness combinator
`shortComplex_limit_exact_of_finite` to the assembled negative-range input — the
composite-zero `unTateMiddle_comp_zero`, the per-object middle-exactness
`unTateMiddleExact`, and the leading-layer finiteness `hfin`.  Cofilteredness of
`J` comes from `isCofiltered_unNormImageSurjProperty'` (supplied by `h`).
`LayerUniversalNormsDivisible A` (`hdiv`) is **not** used, and no per-layer
continuity data is needed.

At `k = ℤ` with `Module.Finite ℤ A'` the finiteness hypothesis `hfin` is
discharged by `fun V => unTateMiddleF₁_finite A' A A'' i j hij n hn V`. -/
-- blueprint.tex cf:tate-les-lc (i) (negative-range UN-column limit middle-exactness)
theorem unTateMiddleLimitExactFinite (A' A A'' : Rep k G)
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (n : ℤ) (hn : n ≤ -1)
    (h : UNSurjHyp A A'' j)
    (hfin : ∀ V : (unNormImageSurjProperty A A'' j).FullSubcategory,
      Finite ((unTateMiddleF₁ A' A A'' i j hij n hn).obj V)) :
    (ShortComplex.mk
      (limMap (unTateMiddleι A' A A'' i j hij hexact hmono n hn))
      (limMap (unTateMiddlej A A'' j n hn))
      (ContinuousCohomology.limMap_comp_eq_zero' _ _
        (unTateMiddle_comp_zero A' A A'' i j hij hexact hmono n hn))).Exact := by
  have : IsCofiltered (unNormImageSurjProperty A A'' j).FullSubcategory :=
    isCofiltered_unNormImageSurjProperty' A A'' j h
  have : ∀ V : (unNormImageSurjProperty A A'' j).FullSubcategory,
      Finite ((unTateMiddleF₁ A' A A'' i j hij n hn).obj V) := hfin
  exact shortComplex_limit_exact_of_finite _ _
    (unTateMiddle_comp_zero A' A A'' i j hij hexact hmono n hn)
    (unTateMiddleExact A' A A'' i j hij hexact hmono n hn)

omit [TotallyDisconnectedSpace G] in
/-- **Element-level read-off of the negative-range limit middle-exactness.**  An
element `m` of the `F₂`-limit `varprojlim_V Θⁿ(G/V, \UN_V A)` whose `β`-limit image
vanishes lies in the image of the `α`-limit map `limMap (unTateMiddleι …)` from
`varprojlim_V Θⁿ(G/V, A'(V))`.  This is the elementwise `ker ⊆ range` extracted
from `unTateMiddleLimitExactFinite` via `ShortComplex.moduleCat_exact_iff`. -/
-- blueprint.tex cf:tate-les-lc (i) (negative-range limit exactness, element read-off)
theorem unTateMiddleLimitExactFinite_range (A' A A'' : Rep k G)
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (n : ℤ) (hn : n ≤ -1)
    (h : UNSurjHyp A A'' j)
    (hfin : ∀ V : (unNormImageSurjProperty A A'' j).FullSubcategory,
      Finite ((unTateMiddleF₁ A' A A'' i j hij n hn).obj V))
    (m : (limit (unTateMiddleF₂ A A'' j n hn) : ModuleCat.{u} k))
    (hm : (limMap (unTateMiddlej A A'' j n hn)) m = 0) :
    ∃ a, (limMap (unTateMiddleι A' A A'' i j hij hexact hmono n hn)) a = m :=
  (ShortComplex.moduleCat_exact_iff _).1
    (unTateMiddleLimitExactFinite A' A A'' i j hij hexact hmono n hn h hfin) m hm

end ClassFieldTheory
