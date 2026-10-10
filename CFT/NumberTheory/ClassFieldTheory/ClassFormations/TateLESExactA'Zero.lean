/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESStatement

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESExactA'

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeExact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeCoeffCompZero


/-!
# Part 9: terminal (`n = -1`) profinite ↔ snake-model identification at the `A'` node

Task `class-formations-6-2-4-3-2`.  This module builds the terminal
(`n = -1`, target degree `0`) `ShortComplex` isomorphism identifying the profinite
terminal segment of the level-compact Tate LES (`\label{cf:tate-les-lc}`(i)) with
the TRUE degree-`0` finite-layer limit short complex whose exactness is
`unSnakeZeroLimitExact` (`class-formations-6-2-4-3-2-3`, the identity/quotient-
transition *snake* model, NOT the deflation-diagram complex that collapses — see
`class-formations-6-2-4-3-2-2`), and transports exactness back to the profinite
complex via `ShortComplex.exact_of_iso`.

## The identification iso `tateLESComplexA'ZeroIso`

The profinite terminal segment `tateLESComplexA' … (-1)` is
`Θ⁻¹(G,A'') →ᵟ Θ⁰(G,A') →ⁱ Θ⁰(G,A)` with
`δ = tateδLES … (-1)` and `ι = tateLESMapι A' A i 0` (at the represented target
degree `(-1)+1`).  The snake-model complex of `unSnakeZeroLimitExact` is
`flexibilityLimit(-1) →ᵟ unSnakeTargetLimit →ⁱ limit (layerTateZeroDiagram A)`
with `δ = unSnakeδFactoredLimit` and `ι = unSnakeTargetιLimit`.

The three term isomorphisms are all already-proven, sorry-free:

* source `tateProfinite A'' (-1) ≅ (univNormFamily A'').flexibilityLimit (-1) …`
  — `tateδZeroSnakeSourceIso A'' hA''` (`TateLESBoundaryZeroSnake.lean`);
* middle `tateProfinite A' ((-1)+1) ≅ unSnakeTargetLimit …` — the degree cast
  `eqToIso` composed with `(tateδZeroSnakeTargetIso …).symm`
  (`TateLESBoundaryZeroSnake.lean`);
* target `tateProfinite A ((-1)+1) ≅ limit (layerTateZeroDiagram A)` — the degree
  cast `eqToIso` composed with `(layerTateZeroLimitTateIso A).symm`
  (`TateLESBoundaryZeroSnakeCoeff.lean`).

The two square commutations are essentially formal once the connecting map is
unfolded through `tateδLES_neg_one` / `tateδZero = tateδZeroSnake`:

* the δ-square collapses because
  `tateδZeroSnake = tateδZeroSnakeSourceIso.hom ≫ unSnakeδFactoredLimit ≫
  tateδZeroSnakeTargetIso.hom`, so the flanking target iso cancels the term iso;
* the ι-square uses `unSnakeTargetιTate_eq`
  (`unSnakeTargetιTate = tateδZeroSnakeTargetIso.hom ≫ tateProfiniteMap A' A i 0`,
  `TateLESBoundaryZeroSnakeCoeffCompZero.lean`) and the degree-cast naturality
  `tateProfiniteMap_eqToHom_deg`.

Then `tateLES_exact_at_A'_zero := ShortComplex.exact_of_iso iso.symm
unSnakeZeroLimitExact` discharges the terminal `n = -1` branch of
`tateLES_exact_at_A'` (consumed by `class-formations-6-2-4-3`).

-- blueprint.tex cf:tate-les-lc (i) (terminal `n = -1` profinite/snake-model identification)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Terminal (`n = -1`) profinite ↔ snake-model identification at the `A'` node**
(blueprint `\label{cf:tate-les-lc}`(i), target degree `0`).  The profinite
terminal short complex `tateLESComplexA' … (-1)`
(`Θ⁻¹(G,A'') →ᵟ Θ⁰(G,A') →ⁱ Θ⁰(G,A)`) is isomorphic to the TRUE degree-`0`
finite-layer snake-model short complex of `unSnakeZeroLimitExact`. -/
-- blueprint.tex cf:tate-les-lc (i) (terminal `n = -1` profinite/snake-model iso)
noncomputable def tateLESComplexA'ZeroIso (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) :
    tateLESComplexA' i j hij hexact hmono hA' hA hA'' hi hj h (-1) (by norm_num)
      ≅ ShortComplex.mk
          (unSnakeδFactoredLimit A' A A'' i j hij hexact hmono h)
          (unSnakeTargetιLimit A' A A'' i j hij hexact hmono hA' hA hA'' hi hj)
          (unSnakeδFactoredLimit_comp_unSnakeTargetιLimit_zero A' A A'' i j hij hexact hmono
            hA' hA hA'' hi hj h) := by
  refine ShortComplex.isoMk
    (tateδZeroSnakeSourceIso A'' hA'')
    (eqToIso (show tateProfinite A' (-1 + 1) = tateProfinite A' 0 by norm_num)
      ≪≫ (tateδZeroSnakeTargetIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).symm)
    (eqToIso (show tateProfinite A (-1 + 1) = tateProfinite A 0 by norm_num)
      ≪≫ (layerTateZeroLimitTateIso A).symm)
    ?_ ?_
  · -- δ-square: collapses through `tateδLES_neg_one` and `tateδZero = tateδZeroSnake`.
    change (tateδZeroSnakeSourceIso A'' hA'').hom
          ≫ unSnakeδFactoredLimit A' A A'' i j hij hexact hmono h
        = tateδLES A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h (-1) (by norm_num)
          ≫ ((eqToIso (show tateProfinite A' (-1 + 1) = tateProfinite A' 0 by norm_num)).hom
            ≫ (tateδZeroSnakeTargetIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).symm.hom)
    rw [tateδLES_neg_one A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h (by norm_num)]
    simp only [eqToIso.hom, Iso.symm_hom, tateδZero, tateδZeroSnake, Category.assoc,
      eqToHom_refl, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
  · -- ι-square: `unSnakeTargetιTate_eq` + degree-cast naturality.
    change ((eqToIso (show tateProfinite A' (-1 + 1) = tateProfinite A' 0 by norm_num)).hom
        ≫ (tateδZeroSnakeTargetIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).symm.hom)
        ≫ unSnakeTargetιLimit A' A A'' i j hij hexact hmono hA' hA hA'' hi hj
      = tateLESMapι A' A i (-1 + 1)
        ≫ ((eqToIso (show tateProfinite A (-1 + 1) = tateProfinite A 0 by norm_num)).hom
          ≫ (layerTateZeroLimitTateIso A).symm.hom)
    simp only [eqToIso.hom, Iso.symm_hom, tateLESMapι]
    -- `T.inv ≫ unSnakeTargetιLimit = tateProfiniteMap A' A i 0 ≫ L.inv`.
    have key : (tateδZeroSnakeTargetIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).inv
          ≫ unSnakeTargetιLimit A' A A'' i j hij hexact hmono hA' hA hA'' hi hj
        = tateProfiniteMap A' A i 0 ≫ (layerTateZeroLimitTateIso A).inv := by
      have e := unSnakeTargetιTate_eq A' A A'' i j hij hexact hmono hA' hA hA'' hi hj
      rw [unSnakeTargetιTate] at e
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact e
    rw [Category.assoc, key, ← Category.assoc,
      tateProfiniteMap_eqToHom_deg A' A i (show (-1 : ℤ) + 1 = 0 by norm_num),
      Category.assoc]

/-- **Level-compact Tate LES, exactness at `Θ⁰(G,A')` — terminal branch `n = -1`**
(blueprint `\label{cf:tate-les-lc}`(i)).  The terminal profinite short complex
`Θ⁻¹(G,A'') →ᵟ Θ⁰(G,A') →ⁱ Θ⁰(G,A)` is exact at `Θ⁰(G,A')`.

The profinite complex `tateLESComplexA' … (-1)` is identified
(`tateLESComplexA'ZeroIso`) with the TRUE degree-`0` snake-model limit complex
whose exactness is `unSnakeZeroLimitExact` (`class-formations-6-2-4-3-2-3`), and
exactness transports back via `ShortComplex.exact_of_iso`. -/
-- blueprint.tex cf:tate-les-lc (Prop.): exactness at Θ⁰(A'), terminal branch n = -1
theorem tateLES_exact_at_A'_zero (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) :
    (tateLESComplexA' i j hij hexact hmono hA' hA hA'' hi hj h (-1) (by norm_num)).Exact :=
  ShortComplex.exact_of_iso
    (tateLESComplexA'ZeroIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h).symm
    (unSnakeZeroLimitExact A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h)

/-- **Level-compact Tate LES, exactness at `Θⁿ⁺¹(G,A')`** (blueprint
`\label{cf:tate-les-lc}`(i), `class-formations-6-2-4`).  For `n ≤ -1`, the sequence
`Θⁿ(G,A'') →ᵟ Θⁿ⁺¹(G,A') → Θⁿ⁺¹(G,A)` is exact at `Θⁿ⁺¹(G,A')`.  Case split on
the terminal degree `n = -1` (target degree `0`, terminal-snake route,
`tateLES_exact_at_A'_zero`) versus the generic negative range `n ≤ -2`
(flexibility-limit route, `tateLES_exact_at_A'_neg`); the two branches use
different machinery.

This assembled theorem lives here rather than in `TateLESStatement.lean` (where
its sibling nodes `tateLES_exact_at_A` / `tateLES_exact_at_A''` are stated): both
branch isos (`tateLESA'Iso`, `tateLESComplexA'ZeroIso`) reference
`tateLESComplexA'` and therefore import `TateLESStatement`, so assembling the
theorem upstream would create an import cycle. -/
-- blueprint.tex cf:tate-les-lc (Prop., long exact Tate sequence): exactness at Θⁿ⁺¹(A')
theorem tateLES_exact_at_A' (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (n : ℤ) (hn : n ≤ -1) :
    (tateLESComplexA' i j hij hexact hmono hA' hA hA'' hi hj h n hn).Exact := by
  rcases eq_or_lt_of_le hn with heq | hlt
  · -- terminal branch `n = -1` (target degree `0`, terminal snake)
    subst heq
    exact tateLES_exact_at_A'_zero A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h
  · -- generic branch `n ≤ -2`, so `n + 1 ≤ -1` (flexibility-limit route)
    exact tateLES_exact_at_A'_neg A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn
      (by omega)

end ClassFieldTheory
