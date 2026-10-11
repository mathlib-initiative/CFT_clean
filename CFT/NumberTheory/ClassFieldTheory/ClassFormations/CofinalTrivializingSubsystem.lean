/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerShortExact

public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The cofinal trivializing-`U` subsystem (`A^U = A`)

The profinite finite Nakayama–Tate Pontryagin duality
`cf:nakayama-tate-profinite` (blueprint.tex `\label{cf:nakayama-tate-profinite}`)
is assembled as a (co)limit over the **cofinal subsystem of open normal `U` with
`A^U = A`** — i.e. the layers on which `U` acts *trivially* on `A`.  This module
supplies the categorical substrate for that re-indexing:

* `trivializingProperty A` — the `ObjectProperty` on `OpenNormalSubgroup G` cut out
  by `IsFixedBy A U` (`A^U = A`), giving the full subcategory
  `(trivializingProperty A).FullSubcategory` and its inclusion
  `(trivializingProperty A).ι`;
* `trivializingProperty_ι_initial` — the inclusion is
  `CategoryTheory.Functor.Initial` (so precomposition preserves limits), because
  the trivializing subsystem is cofinal (downward) in `OpenNormalSubgroup G`; and
* `trivializingProperty_ι_op_final` — the opposite inclusion
  `(trivializingProperty A).ι.op` is `CategoryTheory.Functor.Final` (so
  precomposition preserves colimits over `(OpenNormalSubgroup G)ᵒᵖ`), obtained from
  the `Initial` witness via `CategoryTheory.Functor.final_op_of_initial`.

Cofinality is a genuine fact for a discrete, `ℤ`-finitely-generated `A`:
`exists_openNormal_isFixedBy` gives a fixed trivializing `W₀`, and for any `U` the
meet `U ⊓ W₀ ≤ U` is again trivializing (`IsFixedBy.mono`); the poset
`OpenNormalSubgroup G` has binary meets, so each `CostructuredArrow ι U` is
nonempty and zigzag-connected.  This is the faithful analogue of
`unNormImageSurjProperty_ι_initial` (`UNSurjectivityColumnCofinal.lean`).

The Initial/Final witnesses are consumed by the assembly re-index
(`class-formations-8-1-1-1-2-1-3-1-2`) on both the positive-degree colimit leg and
the `i ≤ 0` limit leg.

Cycle-safe: `ClassFormations`-local, no `CFT/Duality/` import.  No new axioms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **The trivializing-`U` subsystem** `{ U : OpenNormalSubgroup G | A^U = A }`, as
an `ObjectProperty` on `OpenNormalSubgroup G`.  Its full subcategory
`(trivializingProperty A).FullSubcategory` (with inclusion `(…).ι`) is the cofinal
index over which `cf:nakayama-tate-profinite` computes its profinite (co)limit. -/
-- blueprint.tex cf:nakayama-tate-profinite (cofinal `A^U = A` subsystem)
abbrev trivializingProperty (A : Rep k G) : ObjectProperty (OpenNormalSubgroup G) :=
  fun U => IsFixedBy A (U : Subgroup G)

/-- **The trivializing subsystem is cofinal (initial for limits).**
`(trivializingProperty A).ι : (…).FullSubcategory ⥤ OpenNormalSubgroup G` is
`CategoryTheory.Functor.Initial` — so precomposition by it preserves limits — for a
discrete `A` that is finitely generated over `ℤ`.

Cofinality: `exists_openNormal_isFixedBy` supplies a trivializing `W₀`, and for any
`U` the meet `U ⊓ W₀ ≤ U` is trivializing (`IsFixedBy.mono`), so
`CostructuredArrow ι U` is nonempty; it is zigzag-connected because any two
trivializing `V₁, V₂ ≤ U` have the trivializing common lower bound `V₁ ⊓ V₂ ≤ U`
(again by `IsFixedBy.mono`, using that `OpenNormalSubgroup G` has binary meets),
giving the zigzag `V₁ ← V₁ ⊓ V₂ → V₂`.  Faithful analogue of
`unNormImageSurjProperty_ι_initial`. -/
-- blueprint.tex cf:nakayama-tate-profinite (cofinal `A^U=A` ⇒ initial trivializing index)
theorem trivializingProperty_ι_initial (A : Rep k G) (hA : IsDiscrete A)
    [Module.Finite ℤ A.V] :
    (trivializingProperty A).ι.Initial := by
  obtain ⟨W₀, hW₀⟩ := exists_openNormal_isFixedBy A hA
    (by convert (inferInstance : Module.Finite ℤ A) using 2)
  set P := trivializingProperty A with hP
  refine ⟨fun U => ?_⟩
  -- Build a `CostructuredArrow` object from a trivializing `V ≤ U`.
  let objOf : ∀ {V : OpenNormalSubgroup G}, IsFixedBy A (V : Subgroup G) → V ≤ U →
      CostructuredArrow P.ι U := fun {V} hVfix hVle =>
    CostructuredArrow.mk (Y := ⟨V, hVfix⟩)
      (homOfLE hVle : P.ι.obj (⟨V, hVfix⟩ : P.FullSubcategory) ⟶ U)
  -- Nonempty: `U ⊓ W₀ ≤ U` is trivializing.
  have hV₀fix : IsFixedBy A ((U ⊓ W₀ : OpenNormalSubgroup G) : Subgroup G) :=
    hW₀.mono inf_le_right
  have : Nonempty (CostructuredArrow P.ι U) := ⟨objOf hV₀fix inf_le_left⟩
  refine zigzag_isConnected (fun a b => ?_)
  have hale : a.left.obj ≤ U := leOfHom a.hom
  have hble : b.left.obj ≤ U := leOfHom b.hom
  -- Common trivializing lower bound `a ⊓ b ≤ U`.
  have haf : IsFixedBy A (a.left.obj : Subgroup G) := a.left.property
  have hWfix : IsFixedBy A ((a.left.obj ⊓ b.left.obj : OpenNormalSubgroup G) : Subgroup G) :=
    haf.mono inf_le_left
  let c : CostructuredArrow P.ι U := objOf hWfix (inf_le_left.trans hale)
  have fca : c ⟶ a :=
    CostructuredArrow.homMk
      (InducedCategory.homMk (homOfLE (show c.left.obj ≤ a.left.obj from inf_le_left)))
      (Subsingleton.elim _ _)
  have fcb : c ⟶ b :=
    CostructuredArrow.homMk
      (InducedCategory.homMk (homOfLE (show c.left.obj ≤ b.left.obj from inf_le_right)))
      (Subsingleton.elim _ _)
  exact (Zigzag.of_inv fca).trans (Zigzag.of_hom fcb)

/-- **The opposite trivializing inclusion is final (for colimits).**
`(trivializingProperty A).ι.op` is `CategoryTheory.Functor.Final` — so
precomposition by it preserves colimits over `(OpenNormalSubgroup G)ᵒᵖ` (the index
of the positive-degree colimit leg of `cf:nakayama-tate-profinite`).  Immediate
from `trivializingProperty_ι_initial` via
`CategoryTheory.Functor.final_op_of_initial`. -/
-- blueprint.tex cf:nakayama-tate-profinite (cofinal `A^U=A` ⇒ final opposite index)
theorem trivializingProperty_ι_op_final (A : Rep k G) (hA : IsDiscrete A)
    [Module.Finite ℤ A.V] :
    (trivializingProperty A).ι.op.Final :=
  -- `trivializingProperty_ι_initial` is stated for `Rep k G`, so its finiteness hypothesis is over
  -- `AddCommGroup.toIntModule`; ours is over `A.hV2` (the default since Mathlib #44219).
  haveI : @Module.Finite ℤ (↑A) _ _ (AddCommGroup.toIntModule _) := by
    convert (inferInstance : Module.Finite ℤ A) using 2
  haveI := trivializingProperty_ι_initial A hA
  Functor.final_op_of_initial _

end ClassFieldTheory
