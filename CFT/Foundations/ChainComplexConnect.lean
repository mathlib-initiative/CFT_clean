/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.Embedding.Connect
import Mathlib.Algebra.Homology.Additive

/-!
# Foundations: gluing a chain complex and a cochain complex into a two-sided `ℤ`-complex

blueprint.tex `foundations:tate-def` (Def. 1.11).

The complete standard resolution `X_•(H)` is a doubly-infinite `ℤ`-indexed
*chain* complex glued at the norm seam from the positive half
`Rep.standardComplex k H : ChainComplex (Rep k H) ℕ` and the negative (dual)
half `dualStandardComplex k H : CochainComplex (Rep k H) ℕ`.

Mathlib's `CochainComplex.ConnectData`
(`Mathlib/Algebra/Homology/Embedding/Connect.lean`) performs the *cohomological*
version of this gluing: it connects a `ChainComplex C ℕ` (placed in negative
degrees) with a `CochainComplex C ℕ` (placed in non-negative degrees) into a
`CochainComplex C ℤ`.  The complete standard resolution, however, is a
*homological* (`ChainComplex C ℤ`) object whose differentials **lower** the
degree: `X_n → X_{n-1}`.  This module builds the resolution-level analogue,
`ChainComplex.ConnectData`, mirroring the Mathlib construction with the
differential direction reversed:

  `... ⟶ K.X 1 ⟶ K.X 0 ⟶ L.X 0 ⟶ L.X 1 ⟶ ...`   (Mathlib, cohomological)
  `... ⟶ L.X 1 ⟶ L.X 0 ⟶ K.X 0 ⟶ K.X 1 ⟶ ...`   (here, homological)

with the positive half `L : ChainComplex C ℕ` placed in non-negative degrees
`X (n : ℕ) = L.X n` and the negative half `K : CochainComplex C ℕ` placed in the
strictly-negative degrees `X (-1-n) = K.X n`, connected by a seam
`d₀ : L.X 0 ⟶ K.X 0` (the `H`-norm at the resolution level).

## Main definitions

* `ChainComplex.ConnectData L K` — the seam datum `d₀ : L.X 0 ⟶ K.X 0` with the
  two vanishing conditions ensuring `d ∘ d = 0` across the seam.
* `ChainComplex.ConnectData.chainComplex h : ChainComplex C ℤ` — the glued
  two-sided complex.
* `ChainComplex.ConnectData.isoPos`/`isoNeg` — the degreewise identifications of
  the glued complex with `L` (non-negative degrees) and `K` (negative degrees).
-/

universe v u

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

namespace ChainComplex

variable {L L' : ChainComplex C ℕ} {K K' : CochainComplex C ℕ}

variable (L K) in
/-- Given `L : ChainComplex C ℕ` (the non-negative half, differentials lowering
the degree) and `K : CochainComplex C ℕ` (the strictly-negative half, differentials
raising its `ℕ`-index), this data glues `L` and `K` into a `ChainComplex C ℤ` via
a seam morphism `d₀ : L.X 0 ⟶ K.X 0`; see `ConnectData.chainComplex`.

This is the resolution-level (homological) analogue of Mathlib's
`CochainComplex.ConnectData`. -/
structure ConnectData where
  /-- the differential connecting `L` and `K` at the seam (`X 0 ⟶ X (-1)`). -/
  d₀ : L.X 0 ⟶ K.X 0
  comp_d₀ : L.d 1 0 ≫ d₀ = 0
  d₀_comp : d₀ ≫ K.d 0 1 = 0

namespace ConnectData

attribute [reassoc (attr := simp)] comp_d₀ d₀_comp

variable (h : ConnectData L K)

variable (L K) in
/-- The underlying objects of the glued `ℤ`-indexed complex: `L` in non-negative
degrees, `K` in the strictly-negative degrees `-1-n`. -/
def X : ℤ → C
  | .ofNat n => L.X n
  | .negSucc n => K.X n

@[simp] lemma X_ofNat (n : ℕ) : X L K n = L.X n := rfl
@[simp] lemma X_negSucc (n : ℕ) : X L K (.negSucc n) = K.X n := rfl
@[simp] lemma X_zero : X L K 0 = L.X 0 := rfl
@[simp] lemma X_negOne : X L K (-1) = K.X 0 := rfl

/-- The differentials of the glued `ℤ`-indexed complex (lowering the degree). -/
def d : ∀ (n m : ℤ), X L K n ⟶ X L K m
  | .ofNat n, .ofNat m => L.d n m
  | .negSucc n, .negSucc m => K.d n m
  | .ofNat 0, .negSucc 0 => h.d₀
  | .ofNat _, .negSucc _ => 0
  | .negSucc _, .ofNat _ => 0

@[simp] lemma d_ofNat (n m : ℕ) : h.d n m = L.d n m := rfl
@[simp] lemma d_negSucc (n m : ℕ) : h.d (.negSucc n) (.negSucc m) = K.d n m := rfl
@[simp] lemma d_zero_negOne : h.d 0 (-1) = h.d₀ := rfl
@[simp] lemma d_one_zero : h.d 1 0 = L.d 1 0 := rfl
@[simp] lemma d_negOne_negTwo : h.d (-1) (-2) = K.d 0 1 := rfl

lemma shape (n m : ℤ) (hnm : ¬ (ComplexShape.down ℤ).Rel n m) : h.d n m = 0 := by
  rcases n with n | n
  · rcases m with m | m
    · refine L.shape n m fun hr => hnm ?_
      simp only [ComplexShape.down_Rel, Int.ofNat_eq_natCast] at hr ⊢
      omega
    · -- `.ofNat n, .negSucc m`: split `n` so the matcher on `d` can reduce.
      cases n with
      | zero =>
          cases m with
          | zero => exact absurd (by simp only [ComplexShape.down_Rel]; rfl) hnm
          | succ m => rfl
      | succ n => cases m <;> rfl
  · rcases m with m | m
    · rfl
    · refine K.shape n m ?_
      simp only [ComplexShape.down_Rel, ComplexShape.up_Rel] at hnm ⊢
      omega

@[reassoc (attr := simp)]
lemma d_comp_d (n m p : ℤ) : h.d n m ≫ h.d m p = 0 := by
  by_cases h1 : (ComplexShape.down ℤ).Rel n m
  swap
  · rw [h.shape n m h1, zero_comp]
  by_cases h2 : (ComplexShape.down ℤ).Rel m p
  swap
  · rw [h.shape m p h2, comp_zero]
  simp only [ComplexShape.down_Rel] at h1 h2
  -- `n = m + 1`, `m = p + 1`; case on the middle index `m`.
  rcases m with (_ | j) | (_ | j) <;>
    simp only [Int.ofNat_eq_natCast, Int.negSucc_eq,
      Nat.cast_zero, Nat.cast_succ] at h1 h2
  · obtain rfl : n = 1 := by omega
    obtain rfl : p = -1 := by omega
    rw [show (Int.ofNat 0 : ℤ) = 0 from rfl, d_one_zero, d_zero_negOne]
    exact h.comp_d₀
  · obtain rfl : n = ((j + 2 : ℕ) : ℤ) := by push_cast; omega
    obtain rfl : p = ((j : ℕ) : ℤ) := by omega
    change h.d _ ((j + 1 : ℕ) : ℤ) ≫ h.d ((j + 1 : ℕ) : ℤ) _ = 0
    rw [d_ofNat, d_ofNat]
    exact L.d_comp_d (j + 2) (j + 1) j
  · obtain rfl : n = 0 := by omega
    obtain rfl : p = -2 := by omega
    rw [show (Int.negSucc 0 : ℤ) = -1 from rfl, d_zero_negOne, d_negOne_negTwo]
    exact h.d₀_comp
  · obtain rfl : n = Int.negSucc j := by omega
    obtain rfl : p = Int.negSucc (j + 2) := by omega
    show h.d _ (Int.negSucc (j + 1)) ≫ h.d (Int.negSucc (j + 1)) _ = 0
    rw [d_negSucc, d_negSucc]
    exact K.d_comp_d j (j + 1) (j + 2)

/-- The glued two-sided `ℤ`-indexed chain complex
`... ⟶ L.X 1 ⟶ L.X 0 ⟶ K.X 0 ⟶ K.X 1 ⟶ ...`. -/
@[simps]
def chainComplex : ChainComplex C ℤ where
  X := X L K
  d := h.d
  shape := h.shape
  d_comp_d' _ _ _ _ _ := h.d_comp_d _ _ _

@[simp] lemma chainComplex_X_ofNat (n : ℕ) : h.chainComplex.X n = L.X n := rfl
@[simp] lemma chainComplex_X_negSucc (n : ℕ) : h.chainComplex.X (.negSucc n) = K.X n := rfl

section Map

variable (h' : ConnectData L' K')

/-- **Functoriality of the gluing.**  Given chain maps `fL : L ⟶ L'` and
`fK : K ⟶ K'` of the two halves that agree at the seam
(`fL.f 0 ≫ h'.d₀ = h.d₀ ≫ fK.f 0`), they assemble into a chain map of the glued
two-sided complexes `h.chainComplex ⟶ h'.chainComplex`.  This is the homological
analogue of Mathlib's `CochainComplex.ConnectData.map`. -/
protected def map (fL : L ⟶ L') (fK : K ⟶ K')
    (f_comm : fL.f 0 ≫ h'.d₀ = h.d₀ ≫ fK.f 0) :
    h.chainComplex ⟶ h'.chainComplex where
  f
    | .ofNat n => fL.f n
    | .negSucc n => fK.f n
  comm' i j hij := by
    simp only [ComplexShape.down_Rel] at hij
    rcases i with (a | a) <;> rcases j with (b | b) <;>
      simp only [Int.negSucc_eq, Int.ofNat_eq_natCast] at hij
    · exact fL.comm a b
    · obtain rfl : a = 0 := by omega
      obtain rfl : b = 0 := by omega
      exact f_comm
    · omega
    · exact fK.comm a b

@[simp] lemma map_f_ofNat (fL : L ⟶ L') (fK : K ⟶ K')
    (f_comm : fL.f 0 ≫ h'.d₀ = h.d₀ ≫ fK.f 0) (n : ℕ) :
    (h.map h' fL fK f_comm).f n = fL.f n := rfl

@[simp] lemma map_f_negSucc (fL : L ⟶ L') (fK : K ⟶ K')
    (f_comm : fL.f 0 ≫ h'.d₀ = h.d₀ ≫ fK.f 0) (n : ℕ) :
    (h.map h' fL fK f_comm).f (.negSucc n) = fK.f n := rfl

end Map

end ConnectData

end ChainComplex

