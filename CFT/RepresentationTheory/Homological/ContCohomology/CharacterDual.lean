/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Algebra.Category.Grp.Injective

/-!
# Part 7: The character-module dual `A* = Hom(A, ℚ/ℤ)` as a `G`-representation

This module formalises the algebraic dual `\cdual{A} = Hom(A, ℚ/ℤ)` of a
`G`-module `A` used in the cohomology–homology duality proposition
`profinite-cohom:homology-duality` of the blueprint
(`\label{profinite-cohom:homology-duality}`). There `A*` carries the
*contragredient* `G`-action `(g · f)(a) = f(g⁻¹ · a)`.

## Contents

* `ContinuousCohomology.qmodzRep` — `ℚ/ℤ = AddCircle (1 : ℚ)` as the trivial
  `ℤ`-linear `G`-representation.
* `ContinuousCohomology.charDual` — the dual representation
  `A* = Hom_ℤ(A, ℚ/ℤ)` with the contragredient action, defined as
  `(Rep.ihom A).obj (qmodzRep G)`, i.e.
  `Rep.of (Representation.linHom A.ρ (trivial on ℚ/ℤ))`. Its `@[simp]` action
  lemma is Mathlib's `Rep.ihom_obj_ρ_apply`, reused directly.
* `ContinuousCohomology.charDualEquivCharacterModule` — the identification of
  the underlying `ℤ`-module of `charDual A` with Mathlib's `CharacterModule A`.
* `ContinuousCohomology.baer_addCircle` — injectivity of `ℚ/ℤ` as a
  `ℤ`-module (`Module.Baer`), consumed by the duality proof in
  `profinite-cohom-1-5-3`.

## Reuse

`ℚ/ℤ` is `AddCircle (1 : ℚ)` (as in Mathlib's `CharacterModule`); the
contragredient Hom-representation is `Representation.linHom` (see also
`Rep.ihom`); the trivial action is `Representation.trivial`. We do **not**
redefine `ℚ/ℤ` or the character module. Injectivity of `ℚ/ℤ` is `Module.Baer`
via `Module.Baer.of_divisible`.
-/

@[expose] public section

open CategoryTheory

namespace ContinuousCohomology

universe u

variable {G : Type u} [Group G]

/-- `ℚ/ℤ = AddCircle (1 : ℚ)` as the trivial `ℤ`-linear `G`-representation.
This is the module the algebraic dual `A* = Hom(A, ℚ/ℤ)` maps into. -/
-- blueprint.tex profinite-cohom:homology-duality (the coefficient module ℚ/ℤ)
@[implicit_reducible]
noncomputable def qmodzRep (G : Type u) [Group G] : Rep ℤ G :=
  Rep.trivial ℤ G (AddCircle (1 : ℚ))

/-- The algebraic (character-module) dual `A* = Hom_ℤ(A, ℚ/ℤ)` of a `G`-module
`A`, equipped with the contragredient action `(g · f)(a) = f(g⁻¹ · a)`.

Faithful to the blueprint's `\cdual{A} = Hom(A, ℚ/ℤ)`: the underlying module is
`A →ₗ[ℤ] AddCircle (1 : ℚ)` and the `G`-action is `Representation.linHom` of
`A.ρ` into the trivial representation on `ℚ/ℤ`. -/
-- blueprint.tex profinite-cohom:homology-duality (dual A*)
noncomputable abbrev charDual (A : Rep ℤ G) : Rep ℤ G :=
  (Rep.ihom A).obj (qmodzRep G)

/-- `charDual A` is the internal-Hom representation `Hom_ℤ(A, ℚ/ℤ)`. -/
theorem charDual_def (A : Rep ℤ G) : charDual A = (Rep.ihom A).obj (qmodzRep G) :=
  rfl

/-!
The contragredient action is computed by Mathlib's `@[simp]` lemma
`Rep.ihom_obj_ρ_apply`: since `charDual A` is definitionally
`(Rep.ihom A).obj (qmodzRep G)`, that lemma states `(g · x) = (ℚ/ℤ-triv) g ∘ₗ x ∘ₗ A.ρ g⁻¹`,
i.e. `(g · x)(a) = x(g⁻¹ · a)`, for `x : Hom_ℤ(A, ℚ/ℤ)`. We reuse it directly rather
than restating it. -/

/-- Identification of the underlying `ℤ`-module of `charDual A` with Mathlib's
`CharacterModule A = A →+ ℚ/ℤ`, via the `ℤ`-linear equivalence between additive
homomorphisms and `ℤ`-linear maps into a `ℤ`-module. This is the identification
the duality proof (`profinite-cohom-1-5-3`) consumes to reuse the injective /
divisible `ℚ/ℤ` API of `CharacterModule`. -/
-- blueprint.tex profinite-cohom:homology-duality (dual A* via CharacterModule)
noncomputable def charDualEquivCharacterModule (A : Rep ℤ G) :
    (A →ₗ[ℤ] AddCircle (1 : ℚ)) ≃ₗ[ℤ] CharacterModule (A : Type u) := by
  -- Since Mathlib #44219 `Rep.hV2` outranks `AddCommGroup.toIntModule` in instance search, so the
  -- `ℤ`-module structure on `A` in the statement is `A.hV2`, while `addMonoidHomLequivInt` is
  -- stated for `toIntModule`. All `ℤ`-module structures on an abelian group agree
  -- (`Subsingleton (Module ℤ _)`), so rewrite the instance in the goal type and transport.
  have h : AddCommGroup.toIntModule (A : Type u) = A.hV2 := Subsingleton.elim _ _
  rw [← h]
  exact (addMonoidHomLequivInt (A := (A : Type u)) (B := AddCircle (1 : ℚ)) ℤ).symm

/-- Injectivity of `ℚ/ℤ = AddCircle (1 : ℚ)` as a `ℤ`-module, phrased via
`Module.Baer` (equivalently, `ℚ/ℤ` is an injective `ℤ`-module because it is
divisible). This is the key input the cohomology–homology duality proof
(`profinite-cohom-1-5-3`) consumes. -/
-- blueprint.tex profinite-cohom:homology-duality ("since ℚ/ℤ is divisible, hence injective")
theorem baer_addCircle : Module.Baer ℤ (AddCircle (1 : ℚ)) :=
  Module.Baer.of_divisible _

end ContinuousCohomology
