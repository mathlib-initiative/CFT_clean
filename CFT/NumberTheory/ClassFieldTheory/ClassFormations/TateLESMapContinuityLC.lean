/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteGrpMapLC

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESDefs


/-!
# Continuity of `tateLESMapι`, `tateLESMapj` for the transported topology (`n ≤ 0`)

Final step of `class-formations-6-5-5-5-3-4-2` (blueprint `cf:universal-norms-lc`,
blueprint.tex 7268–7302; "with continuous maps" clause `cf:tate-les-lc`).

For level-compact `A' A A'' : Rep k G`, a coefficient morphism whose induced layer
maps are continuous (`IsContinuousFixedMap`), and `n ≤ 0`, the LES structure maps

* `tateLESMapι A' A i n` (`CFT/ClassFormations/TateLESDefs.lean`), and
* `tateLESMapj A A'' j n`

are continuous for the transported profinite topology `tateProfiniteTopologyLC`
(`class-formations-6-5-5-5-3-4-1`).  Both are `tateProfiniteMap`; transporting
across the transport homeomorphisms `tateProfiniteHomeomorphProfiniteGrpLC`
reduces their continuity to continuity of the induced `ProfiniteGrp`-limit
morphism `tateProfiniteProfiniteGrpMapLC` (`class-formations-6-5-5-5-3-4-2-2`),
which is a `ProfiniteGrp` morphism and hence continuous.  The identification of
the two functions is the carrier compatibility
`tateProfiniteProfiniteGrpMapLC_carrier`.

The `IsContinuousFixedMap` hypothesis is the blueprint's "with continuous maps"
clause (`cf:tate-les-lc`): it is genuine data, not derivable from level-compactness
alone.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **The underlying function of the induced `tateProfiniteMap` factors through
the induced `ProfiniteGrp` morphism** (`cf:tate-les-lc`, blueprint.tex 7268–7302).

For level-compact `A B` and a continuous coefficient map `f` (`hf`), `n ≤ 0`, the
underlying function of `(tateProfiniteMap A B f n).hom` equals

  `(homeomorph B).symm ∘ (ofMul ∘ grpMap ∘ toMul) ∘ (homeomorph A)`,

where `homeomorph = tateProfiniteHomeomorphProfiniteGrpLC` and `grpMap =
tateProfiniteProfiniteGrpMapLC`.  This is the pointwise restatement of the carrier
compatibility `tateProfiniteProfiniteGrpMapLC_carrier`. -/
-- blueprint.tex cf:tate-les-lc (tateProfiniteMap factors through the ProfiniteGrp morphism)
theorem tateProfiniteMap_eq_transport {A B : Rep k G} (hlcA : IsLevelCompact A)
    (hlcB : IsLevelCompact B) {f : A ⟶ B} (hf : IsContinuousFixedMap hlcA hlcB f)
    (n : ℤ) (hn : n ≤ 0) :
    ⇑(tateProfiniteMap A B f n).hom
      = (tateProfiniteEquivProfiniteGrpLC B hlcB n hn).symm
        ∘ (fun w : Additive ↥(tateProfiniteProfiniteGrpLC A hlcA n hn) =>
            Additive.ofMul
              ((tateProfiniteProfiniteGrpMapLC hlcA hlcB hf n hn) (Additive.toMul w)))
        ∘ (tateProfiniteEquivProfiniteGrpLC A hlcA n hn) := by
  funext v
  simp only [Function.comp_apply]
  -- `homeomorph A v = (addEquivA).symm v`, `(homeomorph B).symm x = addEquivB x`.
  have hcarrier := tateProfiniteProfiniteGrpMapLC_carrier hlcA hlcB hf n hn v
  -- both `homeomorph` sides unfold definitionally to the carrier equivs.
  exact hcarrier.symm

omit [TotallyDisconnectedSpace G] in
/-- **Continuity of `tateLESMapι` for the transported topology** (`cf:tate-les-lc`,
blueprint.tex 7268–7302).

For level-compact `A' A` (`hlcA'`, `hlcA`), an injection `i : A' ⟶ A` with
continuous layer maps (`hi : IsContinuousFixedMap hlcA' hlcA i`), and `n ≤ 0`, the
LES map `(tateLESMapι A' A i n).hom` is continuous for the transported profinite
topology `tateProfiniteTopologyLC`.  Being `tateProfiniteMap A' A i n`, it factors
through the induced `ProfiniteGrp` morphism `tateProfiniteProfiniteGrpMapLC`, which
is continuous; the transport homeomorphisms carry that continuity over. -/
-- blueprint.tex cf:tate-les-lc (`tateLESMapι` continuous, level-compact, n ≤ 0)
theorem continuous_tateLESMapι {A' A : Rep k G} (hlcA' : IsLevelCompact A')
    (hlcA : IsLevelCompact A) {i : A' ⟶ A} (hi : IsContinuousFixedMap hlcA' hlcA i)
    (n : ℤ) (hn : n ≤ 0) :
    @Continuous _ _ (tateProfiniteTopologyLC A' hlcA' n hn)
      (tateProfiniteTopologyLC A hlcA n hn) ⇑(tateLESMapι A' A i n).hom := by
  let := tateProfiniteTopologyLC A' hlcA' n hn
  let := tateProfiniteTopologyLC A hlcA n hn
  rw [tateLESMapι,
    tateProfiniteMap_eq_transport hlcA' hlcA hi n hn]
  refine (tateProfiniteHomeomorphProfiniteGrpLC A hlcA n hn).symm.continuous.comp ?_
  refine Continuous.comp ?_ (tateProfiniteHomeomorphProfiniteGrpLC A' hlcA' n hn).continuous
  refine continuous_ofMul.comp ?_
  refine (ProfiniteGrp.Hom.hom
    (tateProfiniteProfiniteGrpMapLC hlcA' hlcA hi n hn)).continuous.comp ?_
  exact continuous_toMul

omit [TotallyDisconnectedSpace G] in
/-- **Continuity of `tateLESMapj` for the transported topology** (`cf:tate-les-lc`,
blueprint.tex 7268–7302).

For level-compact `A A''` (`hlcA`, `hlcA''`), a quotient map `j : A ⟶ A''` with
continuous layer maps (`hj : IsContinuousFixedMap hlcA hlcA'' j`), and `n ≤ 0`, the
LES map `(tateLESMapj A A'' j n).hom` is continuous for the transported profinite
topology `tateProfiniteTopologyLC`.  Same argument as `continuous_tateLESMapι`,
applied to `tateProfiniteMap A A'' j n`. -/
-- blueprint.tex cf:tate-les-lc (`tateLESMapj` continuous, level-compact, n ≤ 0)
theorem continuous_tateLESMapj {A A'' : Rep k G} (hlcA : IsLevelCompact A)
    (hlcA'' : IsLevelCompact A'') {j : A ⟶ A''} (hj : IsContinuousFixedMap hlcA hlcA'' j)
    (n : ℤ) (hn : n ≤ 0) :
    @Continuous _ _ (tateProfiniteTopologyLC A hlcA n hn)
      (tateProfiniteTopologyLC A'' hlcA'' n hn) ⇑(tateLESMapj A A'' j n).hom := by
  let := tateProfiniteTopologyLC A hlcA n hn
  let := tateProfiniteTopologyLC A'' hlcA'' n hn
  rw [tateLESMapj,
    tateProfiniteMap_eq_transport hlcA hlcA'' hj n hn]
  refine (tateProfiniteHomeomorphProfiniteGrpLC A'' hlcA'' n hn).symm.continuous.comp ?_
  refine Continuous.comp ?_ (tateProfiniteHomeomorphProfiniteGrpLC A hlcA n hn).continuous
  refine continuous_ofMul.comp ?_
  refine (ProfiniteGrp.Hom.hom
    (tateProfiniteProfiniteGrpMapLC hlcA hlcA'' hj n hn)).continuous.comp ?_
  exact continuous_toMul

end ClassFieldTheory
