/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CohomologyUniverseTransfer

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

public import Mathlib.Algebra.Module.Shrink
public import Mathlib.Algebra.Group.Shrink
public import Mathlib.RepresentationTheory.Rep.Res

/-!
# Foundations: the Type-0 `ℤ`-model of a finite `Rep k Γ` (Deliverable A)

For a finite group `Γ : Type u` (any universe) and a representation `A : Rep k Γ`
whose carrier is `Small.{0}`, we build a **Type-0 `ℤ`-model**:

* `Γ₀ := Shrink.{0} Γ`, a `Type 0` finite group, with `e : Γ ≃* Γ₀`;
* `A₀ : Rep ℤ Γ₀` whose carrier is `Shrink.{0} A.V` (a `Type 0` `ℤ`-module) and
  whose `Γ₀`-action is the `k`-linear `A.ρ` (restricted to `ℤ`) transported along
  the cross-universe `ℤ`-linear equivalence `Shrink.linearEquiv ℤ A.V`.

Mathlib's `groupCohomology`/`tateCohomology` bake `Rep.{0,0,0}` into their `ℤ`
instantiations (coefficient ring, group *and* carrier all in `Type 0`); this
model is exactly the object those functors accept.  The `[Small.{0} A.V]`
hypothesis is the size assumption this makes explicit; it is auto-satisfied at
every genuine (`Type 0`) number-theoretic application.

This module provides **Deliverable A** of
`class-formations-un-residual-source-layer-cohtrivial-1-1-3-2`.  The
cross-universe cochain/Tate `LinearEquiv`s (Deliverable B) and the two-way
`IsZero` transfer conclusions (Deliverable C) are provided by its children
`…-1-1-3-2-1` and `…-1-1-3-2-2`.
-/

@[expose] public section

open CategoryTheory

namespace TateCohomology

universe u

section Model

variable {k Γ : Type u} [CommRing k] [Group Γ] [Fintype Γ]

noncomputable instance : Fintype (Shrink.{0} Γ) :=
  Fintype.ofEquiv Γ (Shrink.mulEquiv.{0} (α := Γ)).symm.toEquiv

/-- The model group isomorphism `e : Γ ≃* Γ₀`. -/
noncomputable abbrev modelGroupEquiv (Γ : Type u) [Group Γ] [Fintype Γ] :
    Γ ≃* Shrink.{0} Γ :=
  (Shrink.mulEquiv.{0} (α := Γ)).symm

variable (A : Rep k Γ) [Small.{0} A.V]

/-- Restriction of a `k`-linear endomorphism to a `ℤ`-linear endomorphism, as a
monoid homomorphism of endomorphism monoids (composition and identity are
preserved definitionally). -/
def resℤEnd : Module.End k A.V →* Module.End ℤ A.V where
  toFun f := f.restrictScalars ℤ
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The `Γ₀`-representation of the Type-0 `ℤ`-model: conjugate the `k`-linear
`A.ρ ∘ e.symm` (restricted to `ℤ`) by the cross-universe carrier equivalence
`Shrink.linearEquiv ℤ A.V`.  Assembled from monoid homomorphisms so that
`map_one`/`map_mul` are inherited. -/
noncomputable def modelρ : Representation ℤ (Shrink.{0} Γ) (Shrink.{0} A.V) :=
  ((Shrink.linearEquiv.{0} ℤ A.V).symm.conjRingEquiv.toRingHom.toMonoidHom).comp
    ((resℤEnd A).comp (A.ρ.comp (Shrink.mulEquiv.{0} (α := Γ)).toMonoidHom))

/-- The Type-0 `ℤ`-model `A₀ : Rep ℤ Γ₀` of `A : Rep k Γ`. -/
noncomputable def ModelRep : Rep ℤ (Shrink.{0} Γ) := Rep.of (modelρ A)

-- Transparent wrapper: `Rep.of` of the known representation `modelρ A`.
attribute [implicit_reducible] ModelRep

@[simp] lemma ModelRep_V : (ModelRep A).V = Shrink.{0} A.V := rfl

@[simp] lemma ModelRep_ρ : (ModelRep A).ρ = modelρ A := rfl

/-- The action of the model representation, described via conjugation:
`ρ₀ g₀ = φ.symm (A.ρ (e.symm g₀) (φ x))` where `φ = Shrink.linearEquiv ℤ A.V`. -/
lemma modelρ_apply (g₀ : Shrink.{0} Γ) (x : Shrink.{0} A.V) :
    (modelρ A) g₀ x =
      (Shrink.linearEquiv.{0} ℤ A.V).symm (A.ρ (Shrink.mulEquiv.{0} (α := Γ) g₀)
        ((Shrink.linearEquiv.{0} ℤ A.V) x)) := by
  rfl

end Model

end TateCohomology
