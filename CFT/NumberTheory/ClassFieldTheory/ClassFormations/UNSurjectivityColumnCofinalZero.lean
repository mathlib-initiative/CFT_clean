/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnCofinal

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNDegreeZeroFlexibility


/-!
# Part 9: the faithful `\UN` degree-`0` (`i = -1`) cofinal restriction iso

Task `class-formations-2-flexfamily-hyp-3-3-4-3` (deliverable (4) of the parent
`class-formations-2-flexfamily-hyp-3-3-4`).  This is the blueprint-faithful,
`\UN`-based degree-`0` analogue of `flexibilityLimitZeroRestrictedIso`
(`SurjectivityColumnBoundaryConeZero.lean`), built on the faithful cofinal
subcategory `unNormImageSurjProperty` and its initiality
`unNormImageSurjProperty_ι_initial` (`UNSurjectivityColumnCofinal.lean`).

## Main results

* `unFlexibilityLimitZeroRestrictedIso` — faithful degree-`0` analogue of
  `flexibilityLimitZeroRestrictedIso`:
  `limit (ι ⋙ F.flexibilityDiagramZero) ≅ F.flexibilityLimitZero`.
* `unFlexibilityLimitZeroRestrictedIso_hom_π` — leg-wise compatibility of that
  iso with the full degree-`0` flexibility projection.

## Reuse

`unNormImageSurjProperty`/`unNormImageSurjProperty_ι_initial`
(`UNSurjectivityColumnCofinal.lean`),
`UNFlexibleFamily.flexibilityDiagramZero`/`flexibilityLimitZero`/
`flexibilityLimitZeroπ` (`UNDegreeZeroFlexibility.lean`),
`CategoryTheory.Functor.Initial.limitIso`, `CategoryTheory.Limits.limit.pre_π`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

variable {A : Rep k G}

/-- **The faithful degree-`0` cofinality limit isomorphism** for a
`UNFlexibleFamily F`: the limit of the degree-`0` flexibility diagram restricted
to the cofinal `UNNormImageSurjAt` subcategory agrees with the full degree-`0`
flexibility limit `F.flexibilityLimitZero = limit F.flexibilityDiagramZero`.
Induced by `Functor.Initial.limitIso` from `unNormImageSurjProperty_ι_initial`,
which is degree-independent.  Faithful degree-`0` analogue of
`flexibilityLimitZeroRestrictedIso`. -/
-- blueprint.tex cf:tate-les-lc (terminal δ⁻¹ boundary cone at Θ⁰; cofinal degree-0 limits)
noncomputable def unFlexibilityLimitZeroRestrictedIso (A'' : Rep k G) (j : A ⟶ A'')
    (h : UNSurjHyp A A'' j) (F : UNFlexibleFamily A) :
    limit ((unNormImageSurjProperty A A'' j).ι ⋙ F.flexibilityDiagramZero)
      ≅ F.flexibilityLimitZero :=
  haveI := unNormImageSurjProperty_ι_initial A A'' j h
  Functor.Initial.limitIso _ F.flexibilityDiagramZero

omit [TotallyDisconnectedSpace G] in
/-- **Leg-wise compatibility of the faithful degree-`0` cofinality iso.**
Composing `unFlexibilityLimitZeroRestrictedIso` with the full degree-`0`
flexibility projection at `U.obj` recovers the restricted degree-`0` limit
projection at `U`.  Faithful degree-`0` analogue of
`flexibilityLimitZeroRestrictedIso_hom_π`; it turns a `limit.lift` into the
*restricted* degree-`0` limit into a morphism into the *full*
`flexibilityLimitZero`. -/
-- blueprint.tex cf:tate-les-lc (terminal δ⁻¹ boundary cone at Θ⁰; degree-0 bridge, leg-wise)
theorem unFlexibilityLimitZeroRestrictedIso_hom_π (A'' : Rep k G) (j : A ⟶ A'')
    (h : UNSurjHyp A A'' j) (F : UNFlexibleFamily A)
    (U : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    (unFlexibilityLimitZeroRestrictedIso A'' j h F).hom
        ≫ F.flexibilityLimitZeroπ U.obj
      = limit.π ((unNormImageSurjProperty A A'' j).ι ⋙ F.flexibilityDiagramZero) U := by
  have := unNormImageSurjProperty_ι_initial A A'' j h
  have hpre : (unFlexibilityLimitZeroRestrictedIso A'' j h F).inv
        ≫ limit.π ((unNormImageSurjProperty A A'' j).ι ⋙ F.flexibilityDiagramZero) U
      = F.flexibilityLimitZeroπ U.obj := by
    rw [unFlexibilityLimitZeroRestrictedIso, Functor.Initial.limitIso_inv]
    exact limit.pre_π F.flexibilityDiagramZero (unNormImageSurjProperty A A'' j).ι U
  exact (Iso.eq_inv_comp _).mp hpre.symm

end ClassFieldTheory
