/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyColimit


/-!
# Part 7: filtered-colimit exactness bridge

This module supplies the reusable exactness bridge consumed by the `i ≥ 1`
p-adic (and integral) Tate exactness proofs in `TateLES.lean`
(`profinite-cohom-16-6-3`, `profinite-cohom-16-5-4`, and their integral
analogues).

The mathematical content is Grothendieck's axiom **AB5**: filtered colimits are
*exact* in `ModuleCat k`. Concretely, `colim : (J ⥤ ModuleCat k) ⥤ ModuleCat k`
for filtered `J` preserves homology (`colim_preservesHomology`, established in
`HomologyColimit.lean`), hence sends exact short complexes to exact short
complexes (`ShortComplex.Exact.map`).

The other ingredient is that exactness in the functor category `J ⥤ ModuleCat k`
is detected pointwise: a short complex `S` of `J`-diagrams is exact as soon as
each of its evaluations `S.map ((evaluation J _).obj j)` is exact. This holds
because homology in `J ⥤ ModuleCat k` is computed pointwise (each evaluation
functor preserves finite (co)limits, hence homology, via `S.mapHomologyIso`).

## Main statements

* `ContinuousCohomology.shortComplex_exact_of_eval` — a short complex of
  `J`-diagrams that is levelwise exact is exact in `J ⥤ ModuleCat k`.
* `ContinuousCohomology.colim_mapShortComplex_exact` — the colimit short
  complex `S.map colim` of a levelwise-exact short complex `S` of `J`-diagrams is
  exact. This is the reusable AB5 exactness bridge: `colimMap`-built short
  complexes inherit exactness from the finite-layer (finite-group) exactness at
  each layer.

## Reuse

Filtered-colimit exactness is `AB5 (ModuleCat k)` from Mathlib
(`HasExactColimitsOfShape J (ModuleCat k)`); we do not reprove it. It is exposed
here through `colim_preservesHomology` and `ShortComplex.Exact.map`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ContinuousCohomology

universe u

variable {k : Type u} [CommRing k]

section

variable {J : Type u} [SmallCategory J] [IsFiltered J]

-- blueprint.tex profinite-cohom:colim (exactness in `J ⥤ ModuleCat k` is pointwise)
omit [IsFiltered J] in
/-- **Pointwise detection of exactness in `J ⥤ ModuleCat k`.**

A short complex `S` of `J`-diagrams is exact whenever each of its evaluations at
`j` is exact. Homology in the functor category `J ⥤ ModuleCat k` is computed
pointwise — every evaluation functor `(evaluation J _).obj j` preserves finite
limits and colimits, hence homology (`S.mapHomologyIso`), so `S.homology` is zero
iff each `(S.map (eval j)).homology` is. -/
lemma shortComplex_exact_of_eval (S : ShortComplex (J ⥤ ModuleCat.{u} k))
    (h : ∀ j, (S.map ((evaluation J (ModuleCat.{u} k)).obj j)).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology, Functor.isZero_iff]
  intro j
  have hj := h j
  rw [ShortComplex.exact_iff_isZero_homology] at hj
  exact IsZero.of_iso hj (S.mapHomologyIso ((evaluation J (ModuleCat.{u} k)).obj j)).symm

-- blueprint.tex profinite-cohom:colim (AB5: filtered colimits preserve exactness)
/-- **Filtered-colimit exactness bridge (AB5).**

If a short complex `S` of `J`-diagrams over a filtered index category `J` is
levelwise exact, then its colimit short complex `S.map colim` is exact.

This is the reusable input for the `i ≥ 1` Tate exactness proofs: the
`colimMap`-built connecting short complexes inherit exactness from the
finite-layer (finite-group) ordinary/Tate cohomology long-exact-sequence
exactness at each layer `G ⧸ V`, which supplies the levelwise hypothesis. -/
lemma colim_mapShortComplex_exact (S : ShortComplex (J ⥤ ModuleCat.{u} k))
    (h : ∀ j, (S.map ((evaluation J (ModuleCat.{u} k)).obj j)).Exact) :
    (S.map (colim (J := J) (C := ModuleCat.{u} k))).Exact :=
  (shortComplex_exact_of_eval S h).map _

end

end ContinuousCohomology
