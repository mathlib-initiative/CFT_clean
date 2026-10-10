/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryNegContinuity

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeContinuity


/-!
# Continuity of the negative-range boundary `tateδLES` (both branches assembled)

Task `class-formations-6-5-5-5-3-4-3-4` (final step of
`class-formations-6-5-5-5-3-4-3`, blueprint `\label{cf:tate-les-lc}`(i),
blueprint.tex ~7250–7356).

This module assembles the full continuity statement for the negative-range
connecting map

  `tateδLES : tateProfinite A'' n ⟶ tateProfinite A' (n + 1)`  (`n ≤ -1`)

for the transported profinite topologies `tateProfiniteTopologyLC` on source and
target.  The proof is the case split of the *definition* of `tateδLES`:

* `n = -1` (`tateδLES_neg_one`): the map is the terminal snake connecting map
  `tateδZero` (continuity from `class-formations-6-5-5-5-3-4-3-2`,
  `tateδZero_continuous`) conjugated by two `eqToHom` degree identifications.
  Each `eqToHom` is a homeomorphism for the transported topologies
  (`continuous_tateProfinite_eqToHom` below: it identifies the topology at two
  numerically-equal degrees), so the conjugation preserves continuity.
* `n < -1` (`tateδLES_of_lt`): the map is the negative-range flexibility
  composite `tateδLESNeg` (continuity from `class-formations-6-5-5-5-3-4-3-3`,
  `tateδLESNeg_continuous`).

## Reuse

`tateδZero_continuous`, `tateδLESNeg_continuous`, `tateδLES_neg_one`,
`tateδLES_of_lt`, `tateProfiniteTopologyLC`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology
  TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- An `eqToHom` degree identification `tateProfinite C m ⟶ tateProfinite C m'`
between two *numerically equal* degrees `m = m'` (both `≤ 0`) is continuous for
the transported profinite topologies `tateProfiniteTopologyLC` on source and
target.  After `subst` the two topology instances coincide by proof irrelevance
of `hm`/`hm'`, and `eqToHom` of a reflexive equality is the identity. -/
-- blueprint.tex cf:tate-les-lc(i) (eqToHom conjugation is a homeomorphism)
lemma continuous_tateProfinite_eqToHom (C : Rep k G) (hlc : IsLevelCompact C)
    (m m' : ℤ) (hm : m ≤ 0) (hm' : m' ≤ 0) (hmm : m = m')
    (heq : tateProfinite C m = tateProfinite C m') :
    @Continuous _ _ (tateProfiniteTopologyLC C hlc m hm)
      (tateProfiniteTopologyLC C hlc m' hm') ⇑(eqToHom heq) := by
  subst hmm
  rw [eqToHom_refl]
  exact @continuous_id _ (tateProfiniteTopologyLC C hlc m hm)

/-- **Continuity of the negative-range Tate connecting map `tateδLES`** for the
transported profinite topologies (`class-formations-6-5-5-5-3-4-3`).  For
level-compact `A A' A''`, a left-exact `0 → A' →ⁱ A →ʲ A''`, the
`IsContinuousFixedMap` continuity data, `UNSurjHyp A A'' j`, and `n ≤ -1`, the
connecting map `tateδLES : tateProfinite A'' n ⟶ tateProfinite A' (n + 1)` is
continuous from `tateProfiniteTopologyLC A'' hA'' n` to
`tateProfiniteTopologyLC A' hA' (n + 1)`. -/
-- blueprint.tex cf:tate-les-lc(i) (δⁱ continuous, i ≤ -1, level-compact)
theorem tateδLES_continuous (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) (n : ℤ) (hn : n ≤ -1) :
    @Continuous _ _ (tateProfiniteTopologyLC A'' hA'' n (hn.trans (by norm_num)))
      (tateProfiniteTopologyLC A' hA' (n + 1) (by omega))
      ⇑(tateδLES A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn) := by
  by_cases hne : n = -1
  · -- `n = -1`: terminal snake map `tateδZero` conjugated by two `eqToHom`.
    subst hne
    rw [tateδLES_neg_one A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h hn]
    -- `⇑(e₁ ≫ tateδZero ≫ e₂) = ⇑e₂ ∘ ⇑tateδZero ∘ ⇑e₁` definitionally; chain the
    -- three legs with explicit intermediate topologies (they are not instances).
    have ce1 := continuous_tateProfinite_eqToHom A'' hA'' (-1) (-1)
      (by norm_num) (by norm_num) rfl
      (rfl : tateProfinite A'' (-1) = tateProfinite A'' (-1))
    have cz := tateδZero_continuous A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h
    have ce2 := continuous_tateProfinite_eqToHom A' hA' 0 ((-1 : ℤ) + 1)
      (le_refl (0 : ℤ)) (by norm_num) (by norm_num)
      (by norm_num : tateProfinite A' 0 = tateProfinite A' ((-1 : ℤ) + 1))
    have c21 := @Continuous.comp _ _ _
      (tateProfiniteTopologyLC A'' hA'' (-1) (by norm_num))
      (tateProfiniteTopologyLC A'' hA'' (-1) (by norm_num))
      (tateProfiniteTopologyLC A' hA' 0 (le_refl (0 : ℤ))) _ _ cz ce1
    have c321 := @Continuous.comp _ _ _
      (tateProfiniteTopologyLC A'' hA'' (-1) (by norm_num))
      (tateProfiniteTopologyLC A' hA' 0 (le_refl (0 : ℤ)))
      (tateProfiniteTopologyLC A' hA' ((-1 : ℤ) + 1) (by norm_num)) _ _ ce2 c21
    exact c321
  · -- `n < -1`: negative-range flexibility composite `tateδLESNeg`.
    have hlt : n < -1 := lt_of_le_of_ne hn hne
    have hn1 : n + 1 ≤ -1 := by omega
    rw [tateδLES_of_lt A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1]
    exact tateδLESNeg_continuous A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1

end ClassFieldTheory
