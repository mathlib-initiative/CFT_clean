/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.ChainComplexConnect

public import CFT.RepresentationTheory.Homological.TateCohomology.HomotopyEquivSingle

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.Single

/-!
# Foundations: contractibility of a `ChainComplex.ConnectData` glued from two
resolutions across an isomorphism seam

blueprint.tex `foundations:tate-def` (Def. 1.11), `foundations:restr-complete`
(Lemma 1.19).

Let `L : ChainComplex C ℕ` and `K : CochainComplex C ℕ` be glued into the
two-sided `ℤ`-indexed complex `h.chainComplex` of `ChainComplex.ConnectData L K`
(see `TateCohomology.ChainComplexConnect`).  Suppose:

* the positive half `L` is homotopy equivalent to `A` concentrated in degree `0`
  (a resolution of `A`, with augmentation `ε = eL.hom.f 0 : L.X 0 ⟶ A`);
* the negative half `K` is homotopy equivalent to `A` concentrated in degree `0`
  (a coresolution of `A`, with coaugmentation `μ = eK.inv.f 0 : A ⟶ K.X 0`);
* the seam differential factors as `h.d₀ = ε ≫ μ` (i.e. the two degree-0 legs
  compose to realize the identity `A → A` glued between the resolution and the
  coresolution).

Then the glued complex `h.chainComplex` is null-homotopic
(`Nonempty (Homotopy (𝟙 h.chainComplex) 0)`): morally, it is the mapping cone
of the identity `A → A`, hence contractible.

This is the general, `Rep`-independent ingredient behind the two-sided
contracting homotopy of `completeStandardComplex` (completeness fact 2 of
`TateCohomology.CompleteResolution`); it must not mention `Rep`,
`standardComplex`, or the norm.
-/

@[expose] public section

universe v u

open CategoryTheory Limits Homotopy

namespace ChainComplex.ConnectData

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
variable {L : ChainComplex C ℕ} {K : CochainComplex C ℕ}

/-- The degreewise contracting homotopy of a `ChainComplex.ConnectData L K` whose
two halves are homotopy equivalent to `A` in degree `0`.  It raises the degree by
one: on the non-negative half it is (minus) the contracting homotopy of the
resolution `L`, on the strictly-negative half (minus) the contracting homotopy of
the coresolution `K`, and across the seam (degrees `-1 → 0`) it is the composite
`section ≫ retraction = eK.hom.f 0 ≫ eL.inv.f 0`.

blueprint.tex `foundations:tate-def` (Def. 1.11), `foundations:restr-complete`
(Lemma 1.19). -/
@[implicit_reducible]
noncomputable def contractingHom {A : C}
    (eL : HomotopyEquiv L ((ChainComplex.single₀ C).obj A))
    (eK : HomotopyEquiv K ((CochainComplex.single₀ C).obj A)) :
    ∀ n m : ℤ, X L K n ⟶ X L K m
  | .ofNat a, .ofNat b => -(eL.homotopyHomInvId.hom a b)
  | .negSucc a, .negSucc b => -(eK.homotopyHomInvId.hom a b)
  | .negSucc a, .ofNat b =>
      match a, b with
      | 0, 0 => eK.hom.f 0 ≫ eL.inv.f 0
      | _, _ => 0
  | .ofNat _, .negSucc _ => 0

@[simp] lemma contractingHom_ofNat {A : C} (eL : HomotopyEquiv L ((ChainComplex.single₀ C).obj A))
    (eK : HomotopyEquiv K ((CochainComplex.single₀ C).obj A)) (a b : ℕ) :
    contractingHom eL eK (Int.ofNat a) (Int.ofNat b) = -(eL.homotopyHomInvId.hom a b) := rfl

@[simp] lemma contractingHom_negSucc {A : C} (eL : HomotopyEquiv L ((ChainComplex.single₀ C).obj A))
    (eK : HomotopyEquiv K ((CochainComplex.single₀ C).obj A)) (a b : ℕ) :
    contractingHom eL eK (Int.negSucc a) (Int.negSucc b) = -(eK.homotopyHomInvId.hom a b) := rfl

@[simp] lemma contractingHom_seam {A : C} (eL : HomotopyEquiv L ((ChainComplex.single₀ C).obj A))
    (eK : HomotopyEquiv K ((CochainComplex.single₀ C).obj A)) :
    contractingHom eL eK (Int.negSucc 0) (Int.ofNat 0) = eK.hom.f 0 ≫ eL.inv.f 0 := rfl

attribute [local implicit_reducible] HomologicalComplex.single in
/-- If both halves of a `ChainComplex.ConnectData L K` are homotopy equivalent to
the same object `A` concentrated in the seam degree `0`, glued so that the seam
differential factors as the composite of the two degree-0 legs
(`h.d₀ = eL.hom.f 0 ≫ eK.inv.f 0`), then the glued two-sided complex is
null-homotopic.

Mathematically: the positive half `L` is a resolution of `A` (homotopy
equivalent to `A` in degree 0, augmentation `eL.hom.f 0 : L.X 0 ⟶ A`), the
negative half `K` is a coresolution of `A` (homotopy equivalent to `A` in degree
0, coaugmentation `eK.inv.f 0 : A ⟶ K.X 0`), and the seam `d₀ = ε ≫ μ` realizes
the identity `A → A`.  The glued complex is then the mapping cone of an
isomorphism (the identity on `A`), hence contractible.

blueprint.tex `foundations:tate-def` (Def. 1.11), `foundations:restr-complete`
(Lemma 1.19). -/
theorem contractible_of_homotopyEquiv
    (h : ChainComplex.ConnectData L K) {A : C}
    (eL : HomotopyEquiv L ((ChainComplex.single₀ C).obj A))
    (eK : HomotopyEquiv K ((CochainComplex.single₀ C).obj A))
    (hseam : h.d₀ = eL.hom.f 0 ≫ eK.inv.f 0) :
    Nonempty (Homotopy (𝟙 h.chainComplex) 0) := by
  refine ⟨{hom := contractingHom eL eK, zero := fun i j hij ↦ ?_, comm := fun i ↦ ?_}⟩
  · obtain i | (_ | _ | i) := i <;> obtain j | (_ | _ | j) := j
    · simp only [chainComplex_X, contractingHom_ofNat eL eK, neg_eq_zero]
      exact eL.homotopyHomInvId.zero _ _ (by simp at hij ⊢; lia)
    all_goals try simp only [contractingHom, ComplexShape.down_Rel, neg_eq_zero] at hij ⊢
    · simp [eq_comm] at hij; simp [hij]
    all_goals exact eK.homotopyHomInvId.zero _ _ (by grind [ComplexShape.up_Rel])
  · simp only [chainComplex_X, HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero]
    obtain (_ | i) | (_ | i) := i
    · -- seam degree `0`: the `L`-leg meets the seam
      rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (Int.ofNat 0) (Int.negSucc 0) by decide),
        prevD_eq _ (show (ComplexShape.down ℤ).Rel (Int.ofNat 1) (Int.ofNat 0) by decide)]
      simp [contractingHom, hseam, reassoc_of% eK.inv_f_comp_hom_f 0, L.hom_inv_f_zero eL]
    · -- positive degrees: purely the resolution `L`
      rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (Int.ofNat (i + 1)) (Int.ofNat i) by
        grind [ComplexShape.down_Rel]), prevD_eq _ (show (ComplexShape.down ℤ).Rel
        (Int.ofNat (i + 2)) (Int.ofNat (i + 1)) by grind [ComplexShape.down_Rel])]
      simp [-Int.natCast_add, contractingHom, ChainComplex.id_eq_of_homotopyHomInvId_succ eL]
    · -- seam degree `-1`: the `K`-leg meets the seam
      rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (Int.negSucc 0) (Int.negSucc 1) by decide),
        prevD_eq _ (show (ComplexShape.down ℤ).Rel (Int.ofNat 0) (Int.negSucc 0) by decide)]
      simp [contractingHom, hseam, reassoc_of% eL.inv_f_comp_hom_f 0, K.hom_inv_f_zero eK]
    · -- negative degrees: purely the coresolution `K`
      rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (Int.negSucc (i + 1)) (Int.negSucc (i + 2)) by
        grind [ComplexShape.down_Rel]), prevD_eq _ (show (ComplexShape.down ℤ).Rel (Int.negSucc i)
        (Int.negSucc (i + 1)) by grind [ComplexShape.down_Rel])]
      simp [K.id_eq_of_homotopyHomInvId_succ eK]

end ChainComplex.ConnectData
