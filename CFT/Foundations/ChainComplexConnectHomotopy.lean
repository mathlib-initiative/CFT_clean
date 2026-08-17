/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.ChainComplexConnect
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.Single

/-!
# Foundations: contractibility of a `ChainComplex.ConnectData` glued from two
resolutions across an isomorphism seam

blueprint.tex `foundations:tate-def` (Def. 1.11), `foundations:restr-complete`
(Lemma 1.19).

Let `L : ChainComplex C ℕ` and `K : CochainComplex C ℕ` be glued into the
two-sided `ℤ`-indexed complex `h.chainComplex` of `ChainComplex.ConnectData L K`
(see `CFT.Foundations.ChainComplexConnect`).  Suppose:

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
`CFT.Foundations.CompleteResolution`); it must not mention `Rep`,
`standardComplex`, or the norm.
-/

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
noncomputable def contractingHom (_h : ConnectData L K) {A : C}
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

@[simp] lemma contractingHom_ofNat (h : ConnectData L K) {A : C}
    (eL : HomotopyEquiv L ((ChainComplex.single₀ C).obj A))
    (eK : HomotopyEquiv K ((CochainComplex.single₀ C).obj A)) (a b : ℕ) :
    contractingHom h eL eK (Int.ofNat a) (Int.ofNat b) = -(eL.homotopyHomInvId.hom a b) := rfl

@[simp] lemma contractingHom_negSucc (h : ConnectData L K) {A : C}
    (eL : HomotopyEquiv L ((ChainComplex.single₀ C).obj A))
    (eK : HomotopyEquiv K ((CochainComplex.single₀ C).obj A)) (a b : ℕ) :
    contractingHom h eL eK (Int.negSucc a) (Int.negSucc b) = -(eK.homotopyHomInvId.hom a b) := rfl

@[simp] lemma contractingHom_seam (h : ConnectData L K) {A : C}
    (eL : HomotopyEquiv L ((ChainComplex.single₀ C).obj A))
    (eK : HomotopyEquiv K ((CochainComplex.single₀ C).obj A)) :
    contractingHom h eL eK (Int.negSucc 0) (Int.ofNat 0) = eK.hom.f 0 ≫ eL.inv.f 0 := rfl

set_option linter.unusedSectionVars false in
@[simp] lemma chainComplex_d_ofNat' (h : ConnectData L K) (a b : ℕ) :
    h.chainComplex.d (Int.ofNat a) (Int.ofNat b) = L.d a b := rfl

set_option linter.unusedSectionVars false in
@[simp] lemma chainComplex_d_negSucc' (h : ConnectData L K) (a b : ℕ) :
    h.chainComplex.d (Int.negSucc a) (Int.negSucc b) = K.d a b := rfl

set_option linter.unusedSectionVars false in
@[simp] lemma chainComplex_d_seam' (h : ConnectData L K) :
    h.chainComplex.d (Int.ofNat 0) (Int.negSucc 0) = h.d₀ := rfl

set_option linter.unusedSectionVars false in
@[simp] lemma chainComplex_X_ofNat' (h : ConnectData L K) (a : ℕ) :
    h.chainComplex.X (Int.ofNat a) = L.X a := rfl

set_option linter.unusedSectionVars false in
@[simp] lemma chainComplex_X_negSucc' (h : ConnectData L K) (a : ℕ) :
    h.chainComplex.X (Int.negSucc a) = K.X a := rfl

set_option backward.isDefEq.respectTransparency false in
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
  -- The two degree-0 legs compose to the identity on `A` (`A` is concentrated in
  -- degree 0, so the single-complex differentials vanish and the round-trips are
  -- honest equalities, not just homotopies).
  have hρε : eL.inv.f 0 ≫ eL.hom.f 0 = 𝟙 A := by
    have hc := eL.homotopyInvHomId.comm 0
    rw [dNext_zero_chainComplex, prevD_chainComplex, HomologicalComplex.id_f,
      HomologicalComplex.comp_f,
      show ((ChainComplex.single₀ C).obj A).d (0 + 1) 0 = 0 from rfl, comp_zero] at hc
    rw [zero_add, zero_add] at hc
    exact hc
  have hμσ : eK.inv.f 0 ≫ eK.hom.f 0 = 𝟙 A := by
    have hc := eK.homotopyInvHomId.comm 0
    rw [dNext_cochainComplex, prevD_zero_cochainComplex, HomologicalComplex.id_f,
      HomologicalComplex.comp_f,
      show ((CochainComplex.single₀ C).obj A).d 0 (0 + 1) = 0 from rfl, zero_comp] at hc
    rw [zero_add, zero_add] at hc
    exact hc
  -- In positive degrees the round-trip through the concentrated complex vanishes.
  have hLpos : ∀ i : ℕ, i ≠ 0 → (eL.hom ≫ eL.inv).f i = 0 := by
    intro i hi
    rw [HomologicalComplex.comp_f,
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 A i hi).eq_of_tgt
        (eL.hom.f i) 0, zero_comp]
  have hKpos : ∀ i : ℕ, i ≠ 0 → (eK.hom ≫ eK.inv).f i = 0 := by
    intro i hi
    rw [HomologicalComplex.comp_f,
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 A i hi).eq_of_tgt
        (eK.hom.f i) 0, zero_comp]
  -- The seam contributions, simplified using the leg identities and `hseam`.
  have legK : h.d₀ ≫ eK.hom.f 0 = eL.hom.f 0 := by
    have e1 : h.d₀ ≫ eK.hom.f 0 = eL.hom.f 0 ≫ (eK.inv.f 0 ≫ eK.hom.f 0) := by
      rw [hseam, Category.assoc]
    have e2 : eL.hom.f 0 ≫ (eK.inv.f 0 ≫ eK.hom.f 0) = eL.hom.f 0 ≫ 𝟙 A :=
      congrArg (fun x => eL.hom.f 0 ≫ x) hμσ
    rw [e1, e2]
    exact Category.comp_id _
  have hseamL : h.d₀ ≫ (eK.hom.f 0 ≫ eL.inv.f 0) = eL.hom.f 0 ≫ eL.inv.f 0 := by
    rw [← Category.assoc]
    exact congrArg (fun x => x ≫ eL.inv.f 0) legK
  have legL : eL.inv.f 0 ≫ h.d₀ = eK.inv.f 0 := by
    have hthis : eL.inv.f 0 ≫ h.d₀ = (eL.inv.f 0 ≫ eL.hom.f 0) ≫ eK.inv.f 0 := by
      rw [hseam, Category.assoc]
    rw [hthis, hρε]
    exact Category.id_comp _
  have hseamK : (eK.hom.f 0 ≫ eL.inv.f 0) ≫ h.d₀ = eK.hom.f 0 ≫ eK.inv.f 0 := by
    rw [Category.assoc]
    exact congrArg (fun x => eK.hom.f 0 ≫ x) legL
  refine ⟨{ hom := contractingHom h eL eK, zero := ?_, comm := ?_ }⟩
  · -- The homotopy raises the degree by exactly one.
    rintro i j hij
    obtain (m | m) := i <;> obtain (n | n) := j
    · -- `L`-block
      change -(eL.homotopyHomInvId.hom m n) = 0
      rw [eL.homotopyHomInvId.zero, neg_zero]
      simp only [ComplexShape.down_Rel, Int.ofNat_eq_natCast] at hij ⊢
      omega
    · rfl
    · -- `K → L` seam block
      match m, n with
      | 0, 0 => exact absurd (by decide) hij
      | 0, n + 1 => rfl
      | m + 1, 0 => rfl
      | m + 1, n + 1 => rfl
    · -- `K`-block
      change -(eK.homotopyHomInvId.hom m n) = 0
      rw [eK.homotopyHomInvId.zero, neg_zero]
      simp only [ComplexShape.down_Rel, ComplexShape.up_Rel, Int.negSucc_eq] at hij ⊢
      omega
  · -- The homotopy condition, degree by degree.
    intro i
    rw [HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero]
    obtain (n | n) := i
    · obtain (_ | a) := n
      · -- seam degree `0`
        rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (Int.ofNat 0) (Int.negSucc 0) by decide),
            prevD_eq _ (show (ComplexShape.down ℤ).Rel (Int.ofNat 1) (Int.ofNat 0) by decide)]
        simp only [contractingHom_ofNat, contractingHom_seam,
          chainComplex_d_ofNat', chainComplex_d_seam', chainComplex_X_ofNat']
        change 𝟙 (L.X 0) = h.d₀ ≫ (eK.hom.f 0 ≫ eL.inv.f 0)
          + (-(eL.homotopyHomInvId.hom 0 1)) ≫ L.d 1 0
        have hc := eL.homotopyHomInvId.comm 0
        rw [dNext_zero_chainComplex, prevD_chainComplex, HomologicalComplex.id_f,
          HomologicalComplex.comp_f] at hc
        simp only [zero_add] at hc
        rw [hseamL, Preadditive.neg_comp, hc]; abel
      · -- positive degree `a + 1`
        rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (Int.ofNat (a + 1)) (Int.ofNat a) by
              simp only [ComplexShape.down_Rel, Int.ofNat_eq_natCast]; push_cast; omega),
            prevD_eq _ (show (ComplexShape.down ℤ).Rel (Int.ofNat (a + 1 + 1)) (Int.ofNat (a + 1))
              by simp only [ComplexShape.down_Rel, Int.ofNat_eq_natCast]; push_cast; omega)]
        simp only [contractingHom_ofNat, chainComplex_d_ofNat', chainComplex_X_ofNat']
        change 𝟙 (L.X (a + 1)) = L.d (a + 1) a ≫ (-(eL.homotopyHomInvId.hom a (a + 1)))
          + (-(eL.homotopyHomInvId.hom (a + 1) (a + 1 + 1))) ≫ L.d (a + 1 + 1) (a + 1)
        have hc := eL.homotopyHomInvId.comm (a + 1)
        rw [dNext_succ_chainComplex, prevD_chainComplex, HomologicalComplex.id_f,
          hLpos (a + 1) (Nat.succ_ne_zero a)] at hc
        rw [Preadditive.comp_neg, Preadditive.neg_comp, ← sub_eq_zero, hc]; abel
    · obtain (_ | a) := n
      · -- seam degree `-1`
        rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (Int.negSucc 0) (Int.negSucc 1) by decide),
            prevD_eq _ (show (ComplexShape.down ℤ).Rel (Int.ofNat 0) (Int.negSucc 0) by decide)]
        simp only [contractingHom_negSucc, contractingHom_seam,
          chainComplex_d_negSucc', chainComplex_d_seam', chainComplex_X_negSucc']
        change 𝟙 (K.X 0) = K.d 0 1 ≫ (-(eK.homotopyHomInvId.hom 1 0))
          + (eK.hom.f 0 ≫ eL.inv.f 0) ≫ h.d₀
        have hc := eK.homotopyHomInvId.comm 0
        rw [dNext_cochainComplex, prevD_zero_cochainComplex, HomologicalComplex.id_f,
          HomologicalComplex.comp_f] at hc
        simp only [add_zero, Nat.reduceAdd] at hc
        rw [hseamK, Preadditive.comp_neg, hc]; abel
      · -- negative degree `-(a + 2)`
        have r1 : (ComplexShape.down ℤ).Rel (Int.negSucc (a + 1)) (Int.negSucc (a + 1 + 1)) := by
          simp only [ComplexShape.down_Rel, Int.negSucc_eq]; push_cast; omega
        have r2 : (ComplexShape.down ℤ).Rel (Int.negSucc a) (Int.negSucc (a + 1)) := by
          simp only [ComplexShape.down_Rel, Int.negSucc_eq]; push_cast; omega
        rw [dNext_eq _ r1, prevD_eq _ r2]
        simp only [contractingHom_negSucc, chainComplex_d_negSucc', chainComplex_X_negSucc']
        change 𝟙 (K.X (a + 1)) = K.d (a + 1) (a + 1 + 1)
            ≫ (-(eK.homotopyHomInvId.hom (a + 1 + 1) (a + 1)))
          + (-(eK.homotopyHomInvId.hom (a + 1) a)) ≫ K.d a (a + 1)
        have hc := eK.homotopyHomInvId.comm (a + 1)
        rw [dNext_cochainComplex, prevD_succ_cochainComplex, HomologicalComplex.id_f,
          hKpos (a + 1) (Nat.succ_ne_zero a)] at hc
        rw [Preadditive.comp_neg, Preadditive.neg_comp, ← sub_eq_zero, hc]; abel

end ChainComplex.ConnectData
