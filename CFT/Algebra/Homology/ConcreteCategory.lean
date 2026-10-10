/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Algebra.Homology.ConcreteCategory

/-!
# For Mathlib: the connecting homomorphism on representatives, witness-producing form

Staged for a Mathlib PR (not yet opened; see `TechDebt.md` Part III §C11).  Target:
`Mathlib/Algebra/Homology/ConcreteCategory.lean`, directly after `ShortExact.δ_apply`.

`ShortExact.δ_apply` *consumes* the witnesses `x₂` (a lift of the cycle `x₃` through `g`)
and `x₁` (with `f x₁ = d x₂`); these lemmas *produce* them.  `exists_δ_apply_of_g_eq`
produces `x₁` from a **chosen** lift `x₂` — the form needed to compute with iterated
connecting maps, where two computations must share one lift — and `exists_δ_apply` is
the fully existential corollary.  As in `δ_apply` itself, the cycle property of `x₁` is
not an extra conjunct: it is baked into `cyclesMk` via `d_eq_zero_of_f_eq_d_apply`.

**Delete this file when the bump containing the PR lands.**
-/

@[expose] public section

universe v u

open CategoryTheory

variable {C : Type u} [Category.{v} C] {FC : C → C → Type*} {CC : C → Type v}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{v} C FC] [HasForget₂ C Ab.{v}]
  [Abelian C] [(forget₂ C Ab).Additive] [(forget₂ C Ab).PreservesHomology]
  {ι : Type*} {c : ComplexShape ι}

namespace CategoryTheory.ShortComplex.ShortExact

variable {S : ShortComplex (HomologicalComplex C c)}
  (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j)

/-- Witness-producing form of `δ_apply`, from a **chosen** lift: given a cycle `x₃` and a
lift `x₂` of it through `g`, there is `x₁` with `f x₁ = d x₂` computing the connecting
homomorphism; `x₁` is a cycle via `d_eq_zero_of_f_eq_d_apply`. -/
lemma exists_δ_apply_of_g_eq (x₃ : (forget₂ C Ab).obj (S.X₃.X i))
    (hx₃ : (forget₂ C Ab).map (S.X₃.d i j) x₃ = 0)
    (x₂ : (forget₂ C Ab).obj (S.X₂.X i)) (hx₂ : (forget₂ C Ab).map (S.g.f i) x₂ = x₃)
    (k : ι) (hk : c.next j = k) :
    ∃ (x₁ : (forget₂ C Ab).obj (S.X₁.X j))
      (hx₁ : (forget₂ C Ab).map (S.f.f j) x₁ = (forget₂ C Ab).map (S.X₂.d i j) x₂),
      (forget₂ C Ab).map (hS.δ i j hij)
        ((forget₂ C Ab).map (S.X₃.homologyπ i) (S.X₃.cyclesMk x₃ j (c.next_eq' hij) hx₃)) =
          (forget₂ C Ab).map (S.X₁.homologyπ j) (S.X₁.cyclesMk x₁ k hk
            (d_eq_zero_of_f_eq_d_apply hS _ _ x₂ x₁ hx₁ _)) := by
  have hd : (forget₂ C Ab).map (S.g.f j) ((forget₂ C Ab).map (S.X₂.d i j) x₂) = 0 := by
    rw [← ConcreteCategory.forget₂_comp_apply, ← HomologicalComplex.Hom.comm,
      ConcreteCategory.forget₂_comp_apply, hx₂, hx₃]
  obtain ⟨x₁, hx₁⟩ := (exact_iff_of_hasForget (S.map (HomologicalComplex.eval C c j))).1
    (hS.map_of_exact (HomologicalComplex.eval C c j)).exact _ hd
  exact ⟨x₁, hx₁, hS.δ_apply i j hij x₃ hx₃ x₂ hx₂ x₁ hx₁ k hk⟩

/-- Witness-producing form of `δ_apply`: the witnesses `x₂` and `x₁` always exist. -/
lemma exists_δ_apply (x₃ : (forget₂ C Ab).obj (S.X₃.X i))
    (hx₃ : (forget₂ C Ab).map (S.X₃.d i j) x₃ = 0) (k : ι) (hk : c.next j = k) :
    ∃ (x₂ : (forget₂ C Ab).obj (S.X₂.X i)) (_hx₂ : (forget₂ C Ab).map (S.g.f i) x₂ = x₃)
      (x₁ : (forget₂ C Ab).obj (S.X₁.X j))
      (hx₁ : (forget₂ C Ab).map (S.f.f j) x₁ = (forget₂ C Ab).map (S.X₂.d i j) x₂),
      (forget₂ C Ab).map (hS.δ i j hij)
        ((forget₂ C Ab).map (S.X₃.homologyπ i) (S.X₃.cyclesMk x₃ j (c.next_eq' hij) hx₃)) =
          (forget₂ C Ab).map (S.X₁.homologyπ j) (S.X₁.cyclesMk x₁ k hk
            (d_eq_zero_of_f_eq_d_apply hS _ _ x₂ x₁ hx₁ _)) := by
  obtain ⟨x₂, hx₂⟩ := (hS.map_of_exact (HomologicalComplex.eval C c i)).surjective_g x₃
  exact ⟨x₂, hx₂, hS.exists_δ_apply_of_g_eq i j hij x₃ hx₃ x₂ hx₂ k hk⟩

end CategoryTheory.ShortComplex.ShortExact
