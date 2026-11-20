/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Cofiltered-limit exactness of termwise-finite short complexes of ℤ-modules

This is a self-contained, Tate-independent category-theoretic fact consumed by
`tateProfiniteLES_exact₂` (step 3 of `profinite-cohom-16-1-2`,
blueprint.tex `profinite-cohom:tate-les`).

We prove: a cofiltered limit of short complexes of **finite** `ℤ`-modules that
are termwise exact at the middle is exact at the middle limit term.

The finiteness hypothesis is stated as `[∀ V, Finite (F₁.obj V)]` (finiteness of
the underlying type of each left term of the diagram); this is the only
finiteness genuinely needed, since the surjectivity argument runs the
Mittag-Leffler / cofiltered-system machinery on the (finite) fibers inside `F₁`.

The main input is `nonempty_sections_of_finite_cofiltered_system`
(`Mathlib/CategoryTheory/CofilteredSystem.lean`): a cofiltered system of
finite nonempty types has a nonempty set of sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ContinuousCohomology

universe u

variable {J : Type} [SmallCategory J] [IsCofiltered J]
variable {F₁ F₂ F₃ : J ⥤ ModuleCat.{0} ℤ}
variable (α : F₁ ⟶ F₂) (β : F₂ ⟶ F₃)

omit [IsCofiltered J] in
/-- The composite `limMap α ≫ limMap β` vanishes when `α ≫ β = 0`. -/
theorem limMap_comp_eq_zero (hαβ : α ≫ β = 0) :
    limMap α ≫ limMap β = 0 := by
  refine limit.hom_ext (fun V => ?_)
  have hz : α.app V ≫ β.app V = 0 := by
    rw [← NatTrans.comp_app, hαβ, zero_app]
  rw [Category.assoc, limMap_π, ← Category.assoc, limMap_π, Category.assoc, hz,
    comp_zero, zero_comp]

/-- **Cofiltered-limit exactness** (blueprint.tex `profinite-cohom:tate-les`,
step 3 of `profinite-cohom-16-1-2`).

Given natural transformations `α : F₁ ⟶ F₂`, `β : F₂ ⟶ F₃` between diagrams of
finite `ℤ`-modules over a cofiltered index category `J`, with `α ≫ β = 0`, if
each short complex `ShortComplex.mk (α.app V) (β.app V) …` is exact at the
middle, then the limit short complex `ShortComplex.mk (limMap α) (limMap β) …`
is exact at the middle.

Finiteness is only required of the left diagram `F₁`. -/
-- Length (62 lines, PORT_STANDARD rule 7).  Necessary? Yes: this is the Mittag-Leffler argument —
-- the mathematical content is the auxiliary fibre diagram `G` (the preimages of the given element,
-- finite and nonempty by termwise exactness) that feeds
-- `nonempty_sections_of_finite_cofiltered_system`; building `G` and transporting its section back
-- through `Types.isLimitEquivSections` / `Concrete.limit_ext` is the whole proof.  A general
-- lemma to
-- extract?  The reusable half is already Mathlib's
-- (`nonempty_sections_of_finite_cofiltered_system`);
-- the remaining plumbing is used once, so extracting it would only rename it.  Strategy
-- suboptimal or
-- circular?  Neither — no other route to a limit of exact sequences exists without Mittag-Leffler,
-- and the proof uses only termwise exactness and finiteness of `F₁`.
theorem shortComplex_limit_exact
    [∀ V : J, Finite (F₁.obj V)]
    (hαβ : α ≫ β = 0)
    (hexact : ∀ V : J,
      (ShortComplex.mk (α.app V) (β.app V)
        (by rw [← NatTrans.comp_app, hαβ, zero_app])).Exact) :
    (ShortComplex.mk (limMap α) (limMap β) (limMap_comp_eq_zero α β hαβ)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  -- `hx : limMap β x = 0`; termwise `β.app V (π₂ V x) = 0`.
  have hβV : ∀ V : J, (β.app V) (limit.π F₂ V x) = 0 := by
    intro V
    have := limMap_π_apply β V x
    -- `limit.π F₃ V (limMap β x) = β.app V (limit.π F₂ V x)`
    rw [hx] at this
    simpa using this.symm
  -- The fiber system over `x` inside `F₁`.
  let G : J ⥤ Type := {
    obj := fun V => { y : F₁.obj V // (α.app V) y = limit.π F₂ V x }
    map := fun {V W} f => TypeCat.ofHom
      (fun (y : { y : F₁.obj V // (α.app V) y = limit.π F₂ V x }) =>
        (⟨F₁.map f y.val, by
          have hnat := NatTrans.naturality_apply α f y.val
          -- `α.app W (F₁.map f y.1) = F₂.map f (α.app V y.1)`
          rw [hnat, y.property, limit.w_apply]⟩ :
          { y : F₁.obj W // (α.app W) y = limit.π F₂ W x }))
    map_id := fun V => by
      ext y
      simp
    map_comp := fun {V W X} f g => by
      ext y
      simp }
  -- Each fiber is finite (subtype of finite `F₁.obj V`) and nonempty (termwise exactness).
  have : ∀ V : J, Finite (G.obj V) := fun V => Subtype.finite
  have : ∀ V : J, Nonempty (G.obj V) := by
    intro V
    obtain ⟨y, hy⟩ :=
      (ShortComplex.moduleCat_exact_iff _).1 (hexact V) (limit.π F₂ V x) (hβV V)
    exact ⟨⟨y, hy⟩⟩
  -- Cofiltered system of finite nonempty types has a section.
  obtain ⟨σ, hσ⟩ := nonempty_sections_of_finite_cofiltered_system G
  -- Assemble the section into an element of `limit F₁`.
  let e₁ := Types.isLimitEquivSections
    (isLimitOfPreserves (forget (ModuleCat.{0} ℤ)) (limit.isLimit F₁))
  have hsec : (fun V => (σ V).val) ∈ (F₁ ⋙ forget (ModuleCat.{0} ℤ)).sections := by
    intro V W f
    -- `G.map f (σ V) = σ W`; underlying: `F₁.map f (σ V).1 = (σ W).1`
    have h := congrArg Subtype.val (hσ f)
    simp only [G, TypeCat.ofHom, ConcreteCategory.hom_ofHom] at h
    exact h
  refine ⟨e₁.symm ⟨fun V => (σ V).val, hsec⟩, ?_⟩
  -- Check `limMap α (…) = x` termwise.
  apply Concrete.limit_ext F₂
  intro V
  rw [limMap_π_apply]
  have hπ : limit.π F₁ V (e₁.symm ⟨fun V => (σ V).val, hsec⟩) = (σ V).val :=
    Types.isLimitEquivSections_symm_apply
      (isLimitOfPreserves (forget (ModuleCat.{0} ℤ)) (limit.isLimit F₁))
      ⟨fun V => (σ V).val, hsec⟩ V
  rw [hπ]
  exact (σ V).property

end ContinuousCohomology
