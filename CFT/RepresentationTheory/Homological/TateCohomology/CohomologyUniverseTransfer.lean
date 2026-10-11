/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Foundations: cross-universe `IsZero` transfer for homology of `ℤ`-module complexes

The single-universe compatible-pair transports
`TateCohomology.groupCohomologyIsoOfCompatiblePair`
(`CFT/Foundations/CohomologyGroupIso.lean`) and
`TateCohomology.tateCohomologyIsoOfCompatiblePair`
(`CFT/Foundations/TateGroupIso.lean`) are stated over a *single* universe
`{k H₁ H₂ : Type u}`, so they cannot span universes.  This module provides the
universe-agnostic replacement at the level of the *homology objects* themselves.

A `LinearEquiv` (like an `AddEquiv`) *may* span universes, so a degreewise
`LinearEquiv` commuting with the differentials gives a cross-universe comparison
of complexes.  We transfer the **`IsZero`** property of the homology across the
universe gap through Mathlib's `ModuleCat.uliftFunctor`, which is fully faithful,
additive and exact (hence preserves and reflects `IsZero` and preserves
homology): lifting both complexes into a common universe `max a b` turns the
cross-universe `LinearEquiv` into an honest `ShortComplex` isomorphism there.

## Main result

* `TateCohomology.isZero_homology_iff_of_linearEquiv` — the reusable core:
  for `C : HomologicalComplex (ModuleCat.{a} ℤ) c` and
  `C₀ : HomologicalComplex (ModuleCat.{b} ℤ) c` related by a degreewise
  `LinearEquiv` commuting with the differentials,
  `IsZero (C.homology n) ↔ IsZero (C₀.homology n)`.

## Scope note (verified)

The originally intended *group-cohomology* / *Tate-cohomology* specialisations
along a group isomorphism `e : Γ ≃* Γ₀` with `ℤ` coefficients **cannot be
stated in Lean** for groups in different universes: Mathlib's `groupCohomology`
is declared with `variable {k G : Type u}` and `A : Rep.{u} k G`, i.e. the
coefficient ring `k`, the group `G` *and* the module carrier all share a single
universe `u`.  With `k = ℤ : Type 0` this forces `G : Type 0`; consequently
`groupCohomology (A : Rep ℤ Γ) n` (and `Rep.res H.subtype A` for a subgroup)
simply does not type-check for `Γ : Type u`, `u ≠ 0`.  The same holds for
`tateCohomology`.  So for `ℤ` coefficients there are *no two cohomology objects
in different universes to relate* — the cross-universe transfer for
`ℤ`-coefficient group/Tate cohomology is vacuous, and the descent it was meant
to support (`class-formations-un-residual-source-layer-cohtrivial-1-1-2`) should
be reformulated with `Γ : Type` (Type 0) rather than an arbitrary universe.
The lemma below remains the correct cross-universe transfer at the level of
`ModuleCat ℤ` homology objects, for any future consumer that genuinely produces
such objects in distinct universes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace TateCohomology

universe a b

variable {ι : Type*} {c : ComplexShape ι}
  (C : HomologicalComplex (ModuleCat.{a} ℤ) c)
  (C₀ : HomologicalComplex (ModuleCat.{b} ℤ) c)

/-- The universe-lift functor `ModuleCat.{a} ℤ ⥤ ModuleCat.{max a b} ℤ` preserves
and reflects the `IsZero` property (it is additive and fully faithful). -/
lemma isZero_uliftFunctor_obj_iff (X : ModuleCat.{a} ℤ) :
    IsZero ((ModuleCat.uliftFunctor.{b, a} ℤ).obj X) ↔ IsZero X := by
  refine ⟨fun h => ?_, fun h => (ModuleCat.uliftFunctor.{b, a} ℤ).map_isZero h⟩
  have e : (ModuleCat.uliftFunctor.{b, a} ℤ).obj X ≅ (ModuleCat.uliftFunctor.{b, a} ℤ).obj 0 :=
    h.isoZero ≪≫ ((ModuleCat.uliftFunctor.{b, a} ℤ).map_isZero (isZero_zero _)).isoZero.symm
  exact (isZero_zero _).of_iso
    ((Functor.FullyFaithful.ofFullyFaithful (ModuleCat.uliftFunctor.{b, a} ℤ)).preimageIso e)

/-- **Cross-universe `IsZero` transfer for homology.**  Given homological complexes
of `ℤ`-modules `C` and `C₀` (possibly in different universes) sharing a complex
shape `c`, together with a degreewise `ℤ`-linear equivalence
`φ i : C.X i ≃ₗ[ℤ] C₀.X i` commuting with the differentials, the homology objects
have the same `IsZero` status in every degree. -/
theorem isZero_homology_iff_of_linearEquiv
    (φ : ∀ i, (C.X i) ≃ₗ[ℤ] (C₀.X i))
    (hcomm : ∀ i j (x : C.X i), φ j ((C.d i j).hom x) = (C₀.d i j).hom (φ i x))
    (n : ι) :
    IsZero (C.homology n) ↔ IsZero (C₀.homology n) := by
  set F1 := ModuleCat.uliftFunctor.{b, a} ℤ with hF1
  set F2 := ModuleCat.uliftFunctor.{a, b} ℤ with hF2
  -- Component isos at each position `i` of the short complex, in the common
  -- universe `max a b`.
  let comp : ∀ i, F1.obj (C.X i) ≅ F2.obj (C₀.X i) := fun i =>
    (ULift.moduleEquiv.trans ((φ i).trans ULift.moduleEquiv.symm)).toModuleIso
  -- These assemble to a `ShortComplex` isomorphism after lifting both complexes.
  have α : (C.sc n).map F1 ≅ (C₀.sc n).map F2 := by
    refine ShortComplex.isoMk (comp (c.prev n)) (comp n) (comp (c.next n)) ?_ ?_
    · apply ModuleCat.hom_ext
      refine LinearMap.ext fun x => ULift.ext ?_
      exact (hcomm (c.prev n) n x.down).symm
    · apply ModuleCat.hom_ext
      refine LinearMap.ext fun x => ULift.ext ?_
      exact (hcomm n (c.next n) x.down).symm
  -- Assemble the `IsZero` iff via `uliftFunctor` (preserve/reflect `IsZero`) and
  -- the homology-preservation iso, transporting across `α`.
  calc IsZero (C.homology n)
      ↔ IsZero (F1.obj (C.homology n)) := (isZero_uliftFunctor_obj_iff _).symm
    _ ↔ IsZero (((C.sc n).map F1).homology) :=
        (Iso.isZero_iff ((C.sc n).mapHomologyIso F1)).symm
    _ ↔ IsZero (((C₀.sc n).map F2).homology) := Iso.isZero_iff (ShortComplex.homologyMapIso α)
    _ ↔ IsZero (F2.obj (C₀.homology n)) := Iso.isZero_iff ((C₀.sc n).mapHomologyIso F2)
    _ ↔ IsZero (C₀.homology n) := isZero_uliftFunctor_obj_iff _

/-!
## Coefficient-comparison core: restriction of scalars

For a ring hom `f : R →+* S`, the restriction-of-scalars functor
`ModuleCat.restrictScalars f` preserves and reflects the `IsZero` property of
homology, degreewise, of any homological complex of `S`-modules.  This is the
`k → ℤ` half of the combined coefficient+universe reduction: at the call site one
specialises `f := algebraMap ℤ k` to reduce `Rep k Γ`-style coefficients down to
`ModuleCat ℤ`.
-/

section RestrictScalars

universe v

variable {R S : Type*} [Ring R] [Ring S] (f : R →+* S)

/-- Restriction of scalars along `f : R →+* S` preserves and reflects `IsZero`:
the underlying carrier (and hence the `Subsingleton` predicate) is unchanged. -/
lemma isZero_restrictScalars_obj_iff (X : ModuleCat.{v} S) :
    IsZero ((ModuleCat.restrictScalars.{v} f).obj X) ↔ IsZero X := by
  rw [ModuleCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton]
  exact Iff.rfl

/-- **Coefficient-comparison core.**  For a ring hom `f : R →+* S`, the functor
`ModuleCat.restrictScalars f` preserves and reflects the `IsZero` property of
homology, degreewise: for any homological complex `C` of `S`-modules and any
degree `n`, the homology of the restricted complex is zero iff the homology of
`C` is zero. -/
theorem isZero_homology_restrictScalars_iff
    {ι : Type*} {c : ComplexShape ι}
    (C : HomologicalComplex (ModuleCat.{v} S) c) (n : ι) :
    IsZero ((((ModuleCat.restrictScalars.{v} f).mapHomologicalComplex c).obj C).homology n)
      ↔ IsZero (C.homology n) := by
  -- `restrictScalars` preserves finite limits and colimits (it commutes with the
  -- forgetful functor to `AddCommGrpCat`), hence preserves homology.
  have : PreservesFiniteLimits (ModuleCat.restrictScalars.{v} f) :=
    ⟨fun _ _ _ => { preservesLimit := inferInstance }⟩
  have : PreservesFiniteColimits (ModuleCat.restrictScalars.{v} f) :=
    ⟨fun _ _ _ => { preservesColimit := inferInstance }⟩
  have : (ModuleCat.restrictScalars.{v} f).PreservesHomology := inferInstance
  set F := ModuleCat.restrictScalars.{v} f with hF
  -- The short complex at `n` of the mapped complex is the `F`-image of `C.sc n`.
  calc IsZero ((((F).mapHomologicalComplex c).obj C).homology n)
      ↔ IsZero (((C.sc n).map F).homology) := Iff.rfl
    _ ↔ IsZero (F.obj (C.homology n)) := Iso.isZero_iff ((C.sc n).mapHomologyIso F)
    _ ↔ IsZero (C.homology n) := isZero_restrictScalars_obj_iff f _

end RestrictScalars

end TateCohomology
