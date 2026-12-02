/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologyCofork
public import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.ExactColimits
-- v4.37.0-rc1 bump: `ExactColimits` no longer re-exports `ColimitLimit`, so
-- `preservesColimitsOfShape_lim_iff_preservesLimitsOfShape_colim` needs a direct public import.
public import Mathlib.CategoryTheory.Limits.ColimitLimit

/-!
# For Mathlib: the homology functor preserves exact limits

Staged for a Mathlib PR (not yet opened).  Targets: the closure instance
`ObjectProperty.isClosedUnderLimitsOfShape_preservesLimitsOfShape` belongs in
`Mathlib/CategoryTheory/ObjectProperty/FunctorCategory/PreservesLimits.lean`, next to its dual
(functors preserving colimits of shape `K` are closed under colimits); the homology statements are
the duals of the first section of
`Mathlib/CategoryTheory/Abelian/GrothendieckCategory/HomologyFunctorAccessible.lean`, which shows
that `ShortComplex.homologyFunctor C` preserves colimits of shape `J` when they are exact.

Let `C` be an abelian category in which limits of shape `J` exist and are exact
(`HasExactLimitsOfShape J C`, e.g. products in `ModuleCat R`, which satisfies AB4*).  Then
`ShortComplex.opcyclesFunctor C`, `ShortComplex.homologyFunctor C` and
`HomologicalComplex.homologyFunctor C c i` preserve limits of shape `J`; for instance the homology
of a product of complexes of modules is the product of their homologies.

The proof is the dual of Mathlib's: `opcyclesFunctor C` is the cokernel of `π₁Toπ₂`, and the
functors preserving limits of shape `J` are closed under cokernels when `J`-limits commute with
cokernels (`HasExactLimitsOfShape`); `homologyFunctor C` is the kernel of
`fromOpcyclesNatTrans C`, and the functors preserving limits of shape `J` are closed under all
limits, because limits commute with limits.

## Main statements

* `CategoryTheory.ObjectProperty.isClosedUnderLimitsOfShape_preservesLimitsOfShape`: in a functor
  category `J ⥤ C`, the functors preserving limits of shape `K` are closed under limits of
  shape `K'`.
* `CategoryTheory.ShortComplex.preservesLimitsOfShape_homologyFunctor`,
  `HomologicalComplex.preservesLimitsOfShape_homologyFunctor`: homology preserves exact limits.

**Delete this file when the bump containing the PR lands.**
-/

@[expose] public section

open CategoryTheory Limits

namespace CategoryTheory.ObjectProperty

variable {J C : Type*} (K K' : Type*) [Category* K] [Category* K'] [Category* J] [Category* C]

/-- Limits commute with limits: in the functor category `J ⥤ C`, the functors preserving limits
of shape `K` are closed under limits of shape `K'`. (Dual of the closure of
`preservesColimitsOfShape K` under colimits.) -/
instance isClosedUnderLimitsOfShape_preservesLimitsOfShape [HasLimitsOfShape K' C] :
    IsClosedUnderLimitsOfShape (preservesLimitsOfShape K : ObjectProperty (J ⥤ C)) K' where
  limitsOfShape_le := by
    rintro G ⟨p⟩
    have := p.prop_diag_obj
    have : PreservesLimitsOfShape K p.diag.flip := ⟨fun {F} ↦ ⟨fun {c} hc ↦
      ⟨evaluationJointlyReflectsLimits _ (fun k' ↦ isLimitOfPreserves (p.diag.obj k') hc)⟩⟩⟩
    let e : G ≅ p.diag.flip ⋙ lim :=
      NatIso.ofComponents
        (fun j ↦ (isLimitOfPreserves ((evaluation _ _).obj j) p.isLimit).conePointUniqueUpToIso
          (limit.isLimit (p.diag.flip.obj j))) (fun {j₁ j₂} f ↦ by
            dsimp
            ext
            simp [IsLimit.conePointUniqueUpToIso])
    exact preservesLimitsOfShape_of_natIso e.symm

end CategoryTheory.ObjectProperty

namespace CategoryTheory.ShortComplex

variable (J C : Type*) [Category* J] [Category* C] [Abelian C]
  [HasLimitsOfShape J C] [HasExactLimitsOfShape J C]

/-- If limits of shape `J` are exact, the functor `opcyclesFunctor C : ShortComplex C ⥤ C`
preserves them: it is the cokernel of `π₁Toπ₂ : π₁ ⟶ π₂`, and limits of shape `J` commute with
cokernels. -/
instance preservesLimitsOfShape_opcyclesFunctor : PreservesLimitsOfShape J (opcyclesFunctor C) :=
  have : PreservesLimitsOfShape J (colim : (WalkingParallelPair ⥤ C) ⥤ C) :=
    (preservesColimitsOfShape_lim_iff_preservesLimitsOfShape_colim J WalkingParallelPair C).1
      inferInstance
  (ObjectProperty.preservesLimitsOfShape J).prop_of_isColimit
    (isColimitOpcyclesFunctorCofork C) (by
      rintro (_ | _)
      all_goals
        dsimp
        infer_instance)

/-- If limits of shape `J` are exact, the functor `homologyFunctor C : ShortComplex C ⥤ C`
preserves them: it is the kernel of `fromOpcyclesNatTrans C : opcyclesFunctor C ⟶ π₃`. -/
instance preservesLimitsOfShape_homologyFunctor : PreservesLimitsOfShape J (homologyFunctor C) :=
  (ObjectProperty.preservesLimitsOfShape J).prop_of_isLimit
    (isLimitHomologyFunctorFork C) (by
      rintro (_ | _)
      all_goals
        dsimp
        infer_instance)

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {J C ι : Type*} [Category* J] [Category* C] [Abelian C]
  [HasLimitsOfShape J C] [HasExactLimitsOfShape J C] {c : ComplexShape ι}

/-- If limits of shape `J` are exact in the abelian category `C`, the homology functors
`HomologicalComplex C c ⥤ C` preserve them. -/
instance preservesLimitsOfShape_homologyFunctor (i : ι) :
    PreservesLimitsOfShape J (homologyFunctor C c i) :=
  inferInstanceAs (PreservesLimitsOfShape J
    (shortComplexFunctor C c i ⋙ ShortComplex.homologyFunctor C))

end HomologicalComplex
