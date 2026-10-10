/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteGroupCohomology

public import Mathlib.Algebra.Homology.Functor

/-!
# Part 7: finite-biproduct additivity of continuous `H¹` with discrete coefficients

`M ↦ continuousCohomology 1 (discreteModel M)` is additive, so it sends a finite biproduct
whose summands have vanishing `H¹` to an `IsZero` object
(`isZero_continuousCohomology_discreteModel_biproduct`).

Stated on Mathlib's `TopRep` continuous-cohomology API (Mathlib #41144,
`tasks/sources/CONTCOHOM_TOPREP.md` §2): the functor-level `continuousCohomology ℤ H n` of
`port-source` is `ContinuousCohomology.functor ℤ H n`, whose additivity is
`ContinuousCohomology.map_coeff_add`; the `MultiInd`-tower additivity instances of `port-source`
have no object-level counterpart and are gone.
-/

@[expose] public section

open CategoryTheory Rep Representation ContinuousCohomology CategoryTheory.Limits

namespace ContinuousCohomology

universe u w

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- `Rep ℤ H` has finite biproducts (derived from finite products; Mathlib keeps
`HasFiniteBiproducts.of_hasFiniteProducts` a non-instance), needed for the `⨁` in the statement
below. One named local instance instead of a file-level `attribute [local instance]`
(`TechDebt.md` Part II, "Replacing `attribute [local instance] Fintype.ofFinite`"). -/
local instance instHasFiniteBiproductsRepIntLocal_RepresentationTheory_Homological_ContCohomology_ContinuousCohomologyBiproductZero :
    HasFiniteBiproducts (Rep.{w} ℤ H) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- `TopModuleCat ℤ` has finite biproducts (derived from finite products), needed for the
`⨁`-transport across the additive functor in the proof below. -/
local instance instHasFiniteBiproductsTopModuleCatIntLocal :
    HasFiniteBiproducts (TopModuleCat.{w} ℤ) :=
  HasFiniteBiproducts.of_hasFiniteProducts

instance asFunctor_additive {T V : Type*} [Category T] [Category V] [Preadditive T]
    [Preadditive V] {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (T ⥤ V) c) [∀ i, (K.X i).Additive] :
    K.asFunctor.Additive where
  map_add := by
    intro X Y f g
    ext i
    exact (K.X i).map_add

/-- Degree-`n` continuous cohomology `ContinuousCohomology.functor ℤ H n` (the object-level
replacement of `port-source`'s functor-level `continuousCohomology ℤ H n`,
`tasks/sources/CONTCOHOM_TOPREP.md` §2) is additive: Mathlib's `ContinuousCohomology.map` is
additive in the coefficient morphism (`ContinuousCohomology.map_coeff_add`). -/
instance continuousCohomology_additive (n : ℕ) :
    (ContinuousCohomology.functor ℤ H n).Additive where
  map_add {_ _ f g} := ContinuousCohomology.map_coeff_add (ContinuousMonoidHom.id H) f g n

instance discreteModelFunctor_additive :
    (discreteModelFunctor (k := ℤ) (H := H)).Additive where
  map_add := by
    intro X Y f g
    apply TopRep.hom_ext
    rfl

/-- **Finite-biproduct additivity / `IsZero`-preservation of continuous `H¹`.**

The composite functor `M ↦ continuousCohomology 1 (discreteModel M)` is
additive (both `discreteModelFunctor` and `ContinuousCohomology.functor ℤ H 1` are
additive), hence preserves finite biproducts.  Consequently it sends a finite
biproduct `⨁ (Fin r) M` all of whose summand values vanish to an `IsZero`
object: if `continuousCohomology 1 (discreteModel (M i))` is `IsZero`
for every `i`, then so is `continuousCohomology 1 (discreteModel (⨁ M))`.

This is the finite-biproduct additivity input for the free-summand
continuous-`H¹` vanishing lemma.

The coefficients live in `Type` (`Rep.{0}`), as at `port-source`, where the functor-level
`continuousCohomology ℤ H 1` on `Action (TopModuleCat ℤ) H` forced the carrier universe to be
that of `H`; `ContinuousCohomology.functor ℤ H 1` has the same universe constraint. -/
-- blueprint.tex cf:tate-les-lc-surj (additivity of cohomology over the free-part biproduct)
theorem isZero_continuousCohomology_discreteModel_biproduct
    {r : ℕ} (M : Fin r → Rep.{0} ℤ H)
    (hM : ∀ i, IsZero (continuousCohomology 1 (discreteModel (M i)))) :
    IsZero (continuousCohomology 1 (discreteModel (⨁ M))) := by
  classical
  -- The composite functor `Φ = discreteModelFunctor ⋙ ContinuousCohomology.functor ℤ H 1`
  -- is additive, so it preserves the finite biproduct `⨁ M`.
  let Φ := discreteModelFunctor (k := ℤ) (H := H) ⋙ ContinuousCohomology.functor ℤ H 1
  -- A biproduct all of whose summands are `IsZero` is itself `IsZero`.
  have key : IsZero (⨁ fun i => Φ.obj (M i)) := by
    rw [IsZero.iff_id_eq_zero]
    refine biproduct.hom_ext' _ _ (fun j => ?_)
    rw [Category.comp_id, comp_zero]
    refine IsZero.eq_zero_of_src ?_ _
    rw [Functor.comp_obj, ContinuousCohomology.functor_obj, discreteModelFunctor_obj]
    exact hM j
  -- Transport `IsZero` back across the functor's biproduct isomorphism.
  have h := key.of_iso (Φ.mapBiproduct M)
  rwa [Functor.comp_obj, ContinuousCohomology.functor_obj, discreteModelFunctor_obj] at h

end ContinuousCohomology
