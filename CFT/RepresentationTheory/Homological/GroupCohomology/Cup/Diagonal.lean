/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardComplex

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalPlusMinus

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferentialNeg

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferentialSeam

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferential

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalSeamSubstrate

public import Mathlib.Algebra.Ring.NegOnePow

/-!
# Diagonal approximation on the complete standard resolution (`cup:tate`)

blueprint.tex `\label{cup:tate}` (existence, load-bearing construction).

For a **finite** group `H`, this module states the existence of a *diagonal
approximation*

  `φ_{p,q} : X_{p+q} ⟶ X_p ⊗ X_q`,  `p, q ∈ ℤ`,

on the complete standard resolution `X_•(H)` of `ℤ` (here `k`) over `ℤ[H]`
(`TateCohomology.completeStandardComplex`), satisfying the two blueprint
conditions:

* the **chain identity** `eq:cup-diag-chain`
  `φ_{p,q} ∘ ∂ = (∂ ⊗ 1) φ_{p+1,q} + (-1)^p (1 ⊗ ∂) φ_{p,q+1}`, and
* the **augmentation normalisation** `eq:cup-diag-aug`
  `(ε ⊗ ε) φ_{0,0} = ε`.

Per the blueprint remark, `φ` is the *load-bearing* construction of the whole
Tate cup product: the chain identity is the only nontrivial verification, and
once it holds every downstream property (Leibniz ⇒ descent, dimension shifting
⇒ uniqueness/associativity/graded-commutativity) is formal.

## Main declarations

* `groupCohomology.DiagonalApprox` — the *structure* packaging the family `φ` together
  with the chain identity and augmentation normalisation. This is the faithful
  statement of `eq:cup-diag-chain`–`eq:cup-diag-aug`; it is what the existence
  half `cup-12-2` consumes.
* `groupCohomology.exists_diagonalApprox` — the existence assertion
  `Nonempty (DiagonalApprox k H)`, with the construction (via the explicit
  degree formulas of the blueprint proof) deferred to sub-tasks.

## Modelling choices

* `X := TateCohomology.completeStandardComplex k H : ChainComplex (Rep k H) ℤ`,
  with differential `X.d i (i-1) : X_i ⟶ X_{i-1}` (homological `ComplexShape.down`).
* `X_p ⊗ X_q` is the monoidal tensor product in `Rep k H`; `∂ ⊗ 1` and `1 ⊗ ∂`
  are `MonoidalCategory.tensorHom _ (𝟙 _)` and `tensorHom (𝟙 _) _`.
* The sign `(-1)^p` (`p : ℤ`) is `Int.negOnePow p : ℤˣ`, cast to `ℤ` and acting
  by `zsmul` on the abelian-group `Hom`-space (`Rep k H` is preadditive).
* Because the domains of the three `φ`'s in the chain identity are indexed by
  the *propositionally* (not definitionally) equal integers `p+q+1`,
  `(p+1)+q`, `p+(q+1)`, we insert `eqToHom` reindexing isomorphisms. These are
  pure bookkeeping and do not weaken the statement.
* The augmentation `ε = completeStandardComplex.augmentation` lands in
  `Rep.trivial k H k = 𝟙_ (Rep k H)`, and `(ε ⊗ ε)` is followed by the left
  unitor `λ_ (𝟙_) : 𝟙_ ⊗ 𝟙_ ≅ 𝟙_` to land in the unit, matching `ε`.

## Reuse

`cup:tate` is a `build` node. We consume the complete standard resolution and
its augmentation from `TateCohomology.CompleteStandardComplex` and Mathlib's
monoidal structure on `Rep k H`; nothing is redefined here.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace groupCohomology

universe u

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [Finite H]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/DiagonalBasis.lean` does.
noncomputable local instance fintypeOfFiniteDiagonal : Fintype H := Fintype.ofFinite H

open TateCohomology

/-- The complete standard resolution `X_•(H)` used throughout. Local abbreviation
for readability. -/
local notation3 "X" => completeStandardComplex k H

/-- A **diagonal approximation** on the complete standard resolution: a family of
`H`-module homomorphisms `φ_{p,q} : X_{p+q} ⟶ X_p ⊗ X_q` (`p, q ∈ ℤ`) satisfying
the chain identity `eq:cup-diag-chain` and the augmentation normalisation
`eq:cup-diag-aug`.

blueprint.tex `cup:tate` (eq. `cup-diag-chain`, `cup-diag-aug`). -/
structure DiagonalApprox where
  /-- The diagonal maps `φ_{p,q} : X_{p+q} ⟶ X_p ⊗ X_q`. -/
  φ : ∀ p q : ℤ, (X).X (p + q) ⟶ (X).X p ⊗ (X).X q
  /-- The chain identity `eq:cup-diag-chain`:
  `φ_{p,q} ∘ ∂ = (∂ ⊗ 1) φ_{p+1,q} + (-1)^p (1 ⊗ ∂) φ_{p,q+1}`. -/
  chain : ∀ p q : ℤ,
    (X).d (p + q + 1) (p + q) ≫ φ p q
      = (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫ φ (p + 1) q)
          ≫ MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q))
        + (Int.negOnePow p : ℤ) •
          ((eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫ φ p (q + 1))
            ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q))
  /-- The augmentation normalisation `eq:cup-diag-aug`: `(ε ⊗ ε) φ_{0,0} = ε`. -/
  aug :
    φ 0 0 ≫ MonoidalCategory.tensorHom (completeStandardComplex.augmentation k H)
        (completeStandardComplex.augmentation k H)
      ≫ (λ_ (𝟙_ (Rep k H))).hom
      = completeStandardComplex.augmentation k H

section Assembly

variable [DecidableEq H]

/-- The permutation-basis index type of `X_0 = k[H¹]`, i.e. the degree-0 vertex
type `((classifyingSpaceUniversalCover H).obj (op ⦃₀⦌)).V` of the standard
resolution.  Using this exact type (rather than the definitionally-equal but
syntactically-different `Fin (0+1) → H`) for permutation-basis indices in the
degree-0 computations keeps `rw`/`simp` from stalling on a `whnf` that must
reconcile the two presentations under `instances` transparency. -/
local notation3 "H¹₀" =>
  (((classifyingSpaceUniversalCover H).obj (Opposite.op (SimplexCategory.mk 0))).V)

/-- **Degree-bookkeeping transport** for the diagonal formulas.  Given a map
`f : X_A ⟶ X_B ⊗ X_C` and propositional equalities `A' = A`, `B = B'`, `C = C'`
between the indexing integers, produce the corresponding
`X_{A'} ⟶ X_{B'} ⊗ X_{C'}` by inserting `eqToHom` reindexing isomorphisms.  Pure
bookkeeping (all `eqToHom`s), used to glue the six explicit degree-range
formulas into a single family.

PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]` — transparent wrapper, literally
the composite `eqToHom ≫ f ≫ (eqToHom ⊗ eqToHom)` of known maps (verdict:
`dashboard/definitions/groupCohomology.reindexDiag.json`). -/
@[implicit_reducible]
noncomputable def reindexDiag {A A' B B' C C' : ℤ}
    (hA : A' = A) (hB : B = B') (hC : C = C')
    (f : (X).X A ⟶ (X).X B ⊗ (X).X C) :
    (X).X A' ⟶ (X).X B' ⊗ (X).X C' :=
  eqToHom (by rw [hA]) ≫ f ≫
    MonoidalCategory.tensorHom (eqToHom (by rw [hB])) (eqToHom (by rw [hC]))

/-- **The full diagonal family `φ_{p,q} : X_{p+q} ⟶ X_p ⊗ X_q`** for all integers
`p, q`, assembled from the six explicit degree-range formulas of the blueprint
proof by casing on the signs of `p`, `q` (and, in the mixed ranges, on `p + q`):

* `p, q ≥ 0`               → `phiNonneg`               (`cup-12-1-1-2`);
* `p, q ≤ -1`              → `φneg`                    (`cup-12-1-1-3`);
* `p ≥ 0, q ≤ -1, p+q ≥ 0` → `phiPlusMinus`           (`cup-12-1-1-5`);
* `p ≥ 0, q ≤ -1, p+q < 0` → `phiPosNeg`              (`cup-12-1-1-4`);
* `p ≤ -1, q ≥ 0, p+q ≥ 0` → `phiMinusPlus`           (`cup-12-1-1-5`);
* `p ≤ -1, q ≥ 0, p+q < 0` → `phiNegPos`              (`cup-12-1-1-4`).

Every `(p, q) ∈ ℤ × ℤ` is covered by exactly one branch, with the degree
bookkeeping (`p + (-p-q) = -q`, `(p+q) + (-q) = p`, …) discharged by `omega` and
inserted through `reindexDiag`.  This is precisely the family that the
`DiagonalApprox.φ` field expects.

blueprint.tex `cup:tate` (proof, the six degree-range formulas, lines ~2034–2051). -/
noncomputable def diagonalφ (p q : ℤ) :
    (X).X (p + q) ⟶ (X).X p ⊗ (X).X q := by
  by_cases hp : 0 ≤ p
  · by_cases hq : 0 ≤ q
    · -- `p, q ≥ 0`
      exact reindexDiag k H (by omega) (by omega) (by omega)
        (phiNonneg k H p.toNat q.toNat)
    · by_cases hs : 0 ≤ p + q
      · -- `p ≥ 0, q ≤ -1, p + q ≥ 0`
        exact reindexDiag k H (by omega) (by omega) (by omega)
          (phiPlusMinus k H (p + q).toNat (-q).toNat (by omega))
      · -- `p ≥ 0, q ≤ -1, p + q < 0`
        haveI : NeZero (-(p + q)).toNat := ⟨by omega⟩
        exact reindexDiag k H (by omega) (by omega) (by omega)
          (phiPosNeg k H p.toNat (-(p + q)).toNat)
  · by_cases hq : 0 ≤ q
    · by_cases hs : 0 ≤ p + q
      · -- `p ≤ -1, q ≥ 0, p + q ≥ 0`
        exact reindexDiag k H (by omega) (by omega) (by omega)
          (phiMinusPlus k H (p + q).toNat (-p).toNat (by omega))
      · -- `p ≤ -1, q ≥ 0, p + q < 0`
        haveI : NeZero (-(p + q)).toNat := ⟨by omega⟩
        exact reindexDiag k H (by omega) (by omega) (by omega)
          (phiNegPos k H q.toNat (-(p + q)).toNat)
    · -- `p, q ≤ -1`
      exact reindexDiag k H (by omega) (by omega) (by omega)
        (φneg k H (-p - 1).toNat (-q - 1).toNat)

/-- **Branch reduction of `diagonalφ` on the positive range `p, q ≥ 0`.**  For
non-negative `p, q` the `by_cases` in `diagonalφ` selects the first branch, so
`diagonalφ_{p,q}` is exactly the transported non-negative formula `phiNonneg`.
This is pure `dite` bookkeeping and is the entry point for computing on the
positive branch.

blueprint.tex `cup:tate` (proof, positive degree formula). -/
theorem diagonalφ_pos (p q : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    diagonalφ k H p q
      = reindexDiag k H (by omega) (by omega) (by omega)
          (phiNonneg k H p.toNat q.toNat) := by
  rw [diagonalφ]
  rw [dite_eq_left hp, dite_eq_left hq]

/-- **Branch reduction of `diagonalφ` on the mixed range `p ≥ 0, q ≤ -1, p+q < 0`.**
For this range the `by_cases` in `diagonalφ` selects the `phiPosNeg` branch, so
`diagonalφ_{p,q}` is exactly the transported formula `phiPosNeg`.  Pure `dite`
bookkeeping, the entry point for computing on the `phiPosNeg` branch.

blueprint.tex `cup:tate` (proof, mixed degree formula). -/
theorem diagonalφ_posNeg (p q : ℤ) (hp : 0 ≤ p) (hq : q ≤ -1) (hs : p + q < 0)
    [NeZero (-(p + q)).toNat] :
    diagonalφ k H p q
      = reindexDiag k H (by omega) (by omega) (by omega)
          (phiPosNeg k H p.toNat (-(p + q)).toNat) := by
  rw [diagonalφ]
  rw [dite_eq_left hp, dite_eq_right (show ¬ (0 : ℤ) ≤ q by omega),
      dite_eq_right (show ¬ (0 : ℤ) ≤ p + q by omega)]

/-- **Branch reduction of `diagonalφ` on the mixed range `p ≥ 0, q ≤ -1, p+q ≥ 0`.**
For this range the `by_cases` in `diagonalφ` selects the `phiPlusMinus` branch.
Pure `dite` bookkeeping.

blueprint.tex `cup:tate` (proof, mixed degree formula). -/
theorem diagonalφ_plusMinus (p q : ℤ) (hp : 0 ≤ p) (hq : q ≤ -1) (hs : 0 ≤ p + q) :
    diagonalφ k H p q
      = reindexDiag k H (by omega) (by omega) (by omega)
          (phiPlusMinus k H (p + q).toNat (-q).toNat (by omega)) := by
  rw [diagonalφ]
  rw [dite_eq_left hp, dite_eq_right (show ¬ (0 : ℤ) ≤ q by omega), dite_eq_left hs]

/-- **Branch reduction of `diagonalφ` on the negative range `p, q ≤ -1`.**  For
this range the `by_cases` in `diagonalφ` selects the last (`φneg`) branch, so
`diagonalφ_{p,q}` is exactly the transported negative formula `φneg`.  Pure
`dite` bookkeeping, the entry point for computing on the `φneg` branch.

blueprint.tex `cup:tate` (proof, negative degree formula). -/
theorem diagonalφ_neg (p q : ℤ) (hp : p ≤ -1) (hq : q ≤ -1) :
    diagonalφ k H p q
      = reindexDiag k H (by omega) (by omega) (by omega)
          (φneg k H (-p - 1).toNat (-q - 1).toNat) := by
  rw [diagonalφ]
  rw [dite_eq_right (show ¬ (0 : ℤ) ≤ p by omega), dite_eq_right (show ¬ (0 : ℤ) ≤ q by omega)]

/-- **Branch reduction of `diagonalφ` on the mixed range `p ≤ -1, q ≥ 0,
p + q < 0`.**  Here the `by_cases` in `diagonalφ` selects the `phiNegPos`
branch, so `diagonalφ_{p,q}` is exactly the transported formula `phiNegPos`.
This is pure `dite` bookkeeping (the `NeZero` witnesses for the two occurrences
of `(-(p+q)).toNat` agree by proof irrelevance) and is the entry point for
computing on the `negPos` branch.

blueprint.tex `cup:tate` (proof, mixed degree formula). -/
theorem diagonalφ_negPos (p q : ℤ) (hp : p ≤ -1) (hq : 0 ≤ q) (hs : p + q < 0)
    [NeZero (-(p + q)).toNat] :
    diagonalφ k H p q
      = reindexDiag k H (by omega) (by omega) (by omega)
          (phiNegPos k H q.toNat (-(p + q)).toNat) := by
  rw [diagonalφ]
  rw [dite_eq_right (by omega : ¬ (0 : ℤ) ≤ p), dite_eq_left hq,
    dite_eq_right (by omega : ¬ (0 : ℤ) ≤ p + q)]

/-- **RHS composite `φ_{p+1,q} ≫ (∂ ⊗ 1)` on a basis single.**  Post-composing
the diagonal formula `phiNonneg (p+1) q` with the differential on the *first*
tensor factor computes, on a basis single (through `termIso`), as the
Alexander–Whitney face-drop sum applied to the front truncation, tensored with
the (unchanged) back truncation.  Combines `phiNonneg_hom_termIso_inv_single`
with the differential-on-basis formula `termIso_conj_d_single`.

blueprint.tex `cup:tate` (proof, positive degree formula, ~line 2036). -/
lemma phiNonneg_comp_dTensorOne_termIso_inv_single (p q : ℕ)
    (σ : Fin ((p + 1) + q + 1) → H) :
    (MonoidalCategory.tensorHom ((X).d (↑(p + 1)) (↑p)) (𝟙 ((X).X (↑q)))).hom
        ((phiNonneg k H (p + 1) q).hom
          ((termIso k H (↑((p + 1) + q))).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ((termIso k H (↑p)).inv.hom
            (∑ i : Fin (p + 2), (Int.negOnePow (i : ℤ) : k) •
              MonoidAlgebra.single (faceDrop (H := H) i (phiNonnegBasis (H := H) (p + 1) q σ).1)
                (1 : k)))
          ⊗ₜ[k] ((termIso k H (↑q)).inv.hom
            (MonoidAlgebra.single (phiNonnegBasis (H := H) (p + 1) q σ).2 (1 : k))) := by
  rw [phiNonneg_hom_termIso_inv_single, Rep.hom_tensorHom,
    Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ rfl
  have hd := termIso_conj_d_single k H p (phiNonnegBasis (H := H) (p + 1) q σ).1
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
  have h2 := congrArg (fun x => (termIso k H (↑p)).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  exact h2

/-- **RHS composite `φ_{p,q+1} ≫ (1 ⊗ ∂)` on a basis single.**  Post-composing
the diagonal formula `phiNonneg p (q+1)` with the differential on the *second*
tensor factor computes, on a basis single (through `termIso`), as the (unchanged)
front truncation tensored with the Alexander–Whitney face-drop sum applied to the
back truncation.

blueprint.tex `cup:tate` (proof, positive degree formula, ~line 2036). -/
lemma phiNonneg_comp_oneTensorD_termIso_inv_single (p q : ℕ)
    (σ : Fin (p + (q + 1) + 1) → H) :
    (MonoidalCategory.tensorHom (𝟙 ((X).X (↑p))) ((X).d (↑(q + 1)) (↑q))).hom
        ((phiNonneg k H p (q + 1)).hom
          ((termIso k H (↑(p + (q + 1)))).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ((termIso k H (↑p)).inv.hom
            (MonoidAlgebra.single (phiNonnegBasis (H := H) p (q + 1) σ).1 (1 : k)))
          ⊗ₜ[k] ((termIso k H (↑q)).inv.hom
            (∑ i : Fin (q + 2), (Int.negOnePow (i : ℤ) : k) •
              MonoidAlgebra.single (faceDrop (H := H) i (phiNonnegBasis (H := H) p (q + 1) σ).2)
                (1 : k))) := by
  rw [phiNonneg_hom_termIso_inv_single, Rep.hom_tensorHom,
    Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) rfl ?_
  have hd := termIso_conj_d_single k H q (phiNonnegBasis (H := H) p (q + 1) σ).2
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
  have h2 := congrArg (fun x => (termIso k H (↑q)).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  exact h2

/-- `termIso` in any non-negative degree acts as the identity on the permutation
basis: it is `eqToIso` of the `rfl`-equality `X_ofNat` composed with the identity
iso `Rep.standardComplex.xIso = Iso.refl`, so `.inv.hom (single σ 1) = single σ 1`
by `rfl`.  (Generalises `termIso_zero_inv_single`.) -/
lemma termIso_inv_single (n : ℕ) (σ : Fin (n + 1) → H) :
    (termIso k H (↑n)).inv.hom (MonoidAlgebra.single σ (1 : k))
      = MonoidAlgebra.single σ (1 : k) := rfl

/-- In non-negative degrees `termIso.inv` acts as the identity on the whole
permutation module (not just basis singles): `termIso = eqToIso X_ofNat ≪≫ xIso`
with `X_ofNat` a `rfl`-equality and `xIso = Iso.refl`, so `.inv.hom` is `rfl`. -/
lemma termIso_inv_apply (n : ℕ)
    (y : Rep.ofMulAction k H (Fin (n + 1) → H)) :
    (termIso k H (↑n)).inv.hom y = y := rfl

/-- Dual of `termIso_inv_single`: `termIso.hom` is the identity on the
permutation basis in non-negative degrees. -/
lemma termIso_hom_single (n : ℕ) (σ : Fin (n + 1) → H) :
    (termIso k H (↑n)).hom.hom (MonoidAlgebra.single σ (1 : k))
      = MonoidAlgebra.single σ (1 : k) := rfl

/-- **LHS face-sum basis action of the `phiNonneg` chain identity.**

Precomposing the non-negative differential `X.d (P+Q+1) (P+Q)` onto the positive
diagonal family `phiNonneg P Q`, evaluated on a domain basis single tuple
`single c 1` (transported through `termIso`), is the Alexander–Whitney positive
face sum (`termIso_conj_d_single`) of the core transport
`phiNonneg_hom_termIso_inv_single` applied to the faces `faceDrop i c`.  This is
the left-hand side of `eq:cup-diag-chain` on the positive branch, reduced to a
sum of tensors of transported factor singles.

blueprint.tex `cup:tate` (proof, positive degree formula, LHS face sum). -/
lemma d_comp_phiNonneg_termIso_inv_single (P Q : ℕ) (c : Fin (P + Q + 1 + 1) → H) (r : k) :
    (phiNonneg k H P Q).hom
        (((X).d (((P + Q : ℕ) : ℤ) + 1) (((P + Q : ℕ) : ℤ))).hom
          ((termIso k H (((P + Q : ℕ) : ℤ) + 1)).inv.hom (MonoidAlgebra.single c r)))
      = ∑ i : Fin (P + Q + 1 + 1),
          ((termIso k H (↑P)).inv.hom
              (MonoidAlgebra.single (phiNonnegBasis (H := H) P Q (c ∘ i.succAbove)).1
                (r * (-1 : k) ^ (i : ℕ))))
            ⊗ₜ[k] ((termIso k H (↑Q)).inv.hom
              (MonoidAlgebra.single (phiNonnegBasis (H := H) P Q (c ∘ i.succAbove)).2
                (1 : k))) := by
  have hd := termIso_d_ofNat k H (P + Q) c r
  have h2 := congrArg (fun x => (termIso k H (((P + Q : ℕ) : ℤ))).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  rw [h2, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have key := phiNonneg_hom_termIso_inv_single k H P Q (c ∘ i.succAbove)
  rw [← mul_one (r * (-1 : k) ^ (i : ℕ)), ← smul_eq_mul, ← MonoidAlgebra.smul_single, map_smul,
    map_smul, key, TensorProduct.smul_tmul', ← map_smul, MonoidAlgebra.smul_single]

/-- **Degree-transport bridge for the LHS leg of the positive chain identity.**
For any two ℤ-degrees with `a = b`, the leading `eqToHom : X_a ≅ X_b` inserted by
`reindexDiag` absorbs the differential `X.d (a+1) a` and the term identification
`termIso (a+1)` into the `ℕ`-cast normal form `X.d (b+1) b ∘ termIso (b+1)⁻¹`
expected by `d_comp_phiNonneg_termIso_inv_single`; the domain basis tuple is
relabelled by `Fin.cast`.  Proved by `subst`, sidestepping the `termEntries`
transparency obstruction that blocks `rw`/`simp only [← Nat.cast_add]` at the
morphism level.

blueprint.tex `cup:tate` (proof, positive degree formula, transport bookkeeping). -/
lemma eqToHom_d_termIso_inv_single (a b : ℤ) (h : a = b)
    (c : Fin (termEntries (a + 1)) → H) :
    (eqToHom (show (X).X a = (X).X b by rw [h])).hom
        (((X).d (a + 1) a).hom ((termIso k H (a + 1)).inv.hom (MonoidAlgebra.single c 1)))
      = ((X).d (b + 1) b).hom ((termIso k H (b + 1)).inv.hom
          (MonoidAlgebra.single (fun i => c (Fin.cast (by rw [h]
            : termEntries (b + 1) = termEntries (a + 1)) i)) 1)) := by
  subst h
  simp

/-- **Term-identification transport bridge.**  For ℤ-degrees with `a = b`, the
`reindexDiag`/theorem-statement `eqToHom : X_a ≅ X_b` absorbs the term
identification `termIso a` into `termIso b`, relabelling the basis tuple by
`Fin.cast`.  This normalises the domain single fed into the `phiNonneg` composite
helpers on the RHS legs.  Proved by `subst`.

blueprint.tex `cup:tate` (proof, positive degree formula, transport bookkeeping). -/
lemma eqToHom_termIso_inv_single' (a b : ℤ) (h : a = b)
    (c : Fin (termEntries a) → H) :
    (eqToHom (show (X).X a = (X).X b by rw [h])).hom
        ((termIso k H a).inv.hom (MonoidAlgebra.single c 1))
      = (termIso k H b).inv.hom
          (MonoidAlgebra.single (fun i => c (Fin.cast (by rw [h]
            : termEntries b = termEntries a) i)) 1) := by
  subst h
  simp

/-- Nonneg-literal restatement of `eqToHom_termIso_inv_single'`: the domain tuple
sits at the literal `Fin (m + 1) → H` (matching `phiNonnegBasis`'s output type)
rather than `Fin (termEntries ↑m)`, so a plain `rw` matches a goal whose single is
literal-typed.  Defeq to the primed lemma by `termEntries_ofNat`. -/
lemma eqToHom_termIso_inv_single_ofNat (m : ℕ) (b : ℤ) (h : (m : ℤ) = b)
    (c : Fin (m + 1) → H) :
    (eqToHom (show (X).X (↑m) = (X).X b by rw [h])).hom
        ((termIso k H (↑m)).inv.hom (MonoidAlgebra.single c 1))
      = (termIso k H b).inv.hom
          (MonoidAlgebra.single (fun i => c (Fin.cast (by rw [h]
            : termEntries b = termEntries (↑m)) i)) 1) :=
  eqToHom_termIso_inv_single' k H (↑m) b h c

omit [Finite H] [DecidableEq H] in
/-- **Codomain-transport bridge for the RHS1 leg** (first tensor factor).  The
codomain relabel `eqToHom : X_a ≅ X_b` inserted by `reindexDiag` on the first
tensor factor is absorbed by the outer differential `X.d b c ⊗ 1`, yielding
`X.d a c ⊗ 1` in `ℕ`-cast normal form as expected by
`phiNonneg_comp_dTensorOne_termIso_inv_single`.  Stated as a composition of
intertwining maps (so no ambient tensor element is needed); proved by `subst`.

blueprint.tex `cup:tate` (proof, positive degree formula, transport bookkeeping). -/
lemma dTensorOne_eqToHom_tensor_comp (a b c : ℤ) (h : a = b) (q : ℕ) :
    ((Rep.Hom.hom ((X).d b c)).tensor (Rep.Hom.hom (𝟙 ((X).X (q : ℤ))))).comp
        ((Rep.Hom.hom (eqToHom (show (X).X a = (X).X b by rw [h]))).tensor
          (Rep.Hom.hom (𝟙 ((X).X (q : ℤ)))))
      = (Rep.Hom.hom ((X).d a c)).tensor (Rep.Hom.hom (𝟙 ((X).X (q : ℤ)))) := by
  subst h
  apply Representation.IntertwiningMap.ext
  simp only [eqToHom_refl, Rep.hom_id, Representation.IntertwiningMap.toLinearMap_tensor,
    Representation.IntertwiningMap.comp_toLinearMap, Representation.IntertwiningMap.toLinearMap_id,
    TensorProduct.map_id, LinearMap.comp_id]

omit [Finite H] [DecidableEq H] in
/-- **Codomain-transport bridge for the RHS2 leg** (second tensor factor).  The
codomain relabel `eqToHom : X_a ≅ X_b` inserted by `reindexDiag` on the second
tensor factor is absorbed by the outer differential `1 ⊗ X.d b c`, yielding
`1 ⊗ X.d a c` in `ℕ`-cast normal form as expected by
`phiNonneg_comp_oneTensorD_termIso_inv_single`.  Proved by `subst`.

blueprint.tex `cup:tate` (proof, positive degree formula, transport bookkeeping). -/
lemma oneTensorD_eqToHom_tensorHom_comp (a b c : ℤ) (h : a = b) (p : ℕ) :
    ((MonoidalCategory.tensorHom (𝟙 ((X).X (p : ℤ))) ((X).d b c)).hom).comp
        ((MonoidalCategory.tensorHom (𝟙 ((X).X (p : ℤ)))
          (eqToHom (show (X).X a = (X).X b by rw [h]))).hom)
      = (MonoidalCategory.tensorHom (𝟙 ((X).X (p : ℤ))) ((X).d a c)).hom := by
  subst h
  apply Representation.IntertwiningMap.ext
  simp only [eqToHom_refl, Rep.hom_id, Rep.hom_tensorHom,
    Representation.IntertwiningMap.toLinearMap_tensor,
    Representation.IntertwiningMap.comp_toLinearMap, Representation.IntertwiningMap.toLinearMap_id,
    TensorProduct.map_id, LinearMap.comp_id]

omit [Finite H] [DecidableEq H] in
/-- Applied form of `dTensorOne_eqToHom_tensor_comp` (RHS1 codomain bridge). -/
lemma dTensorOne_eqToHom_tensor_apply (a b c : ℤ) (h : a = b) (q : ℕ)
    (z : ((X).X a ⊗ (X).X (q : ℤ) : Rep k H)) :
    ((Rep.Hom.hom ((X).d b c)).tensor (Rep.Hom.hom (𝟙 ((X).X (q : ℤ)))))
        (((Rep.Hom.hom (eqToHom (show (X).X a = (X).X b by rw [h]))).tensor
          (Rep.Hom.hom (𝟙 ((X).X (q : ℤ))))) z)
      = (MonoidalCategory.tensorHom ((X).d a c) (𝟙 ((X).X (q : ℤ)))).hom z := by
  rw [← Representation.IntertwiningMap.comp_apply, dTensorOne_eqToHom_tensor_comp k H a b c h q,
    Rep.hom_tensorHom]

omit [Finite H] [DecidableEq H] in
/-- Applied form of `oneTensorD_eqToHom_tensorHom_comp` (RHS2 codomain bridge). -/
lemma oneTensorD_eqToHom_tensorHom_apply (a b c : ℤ) (h : a = b) (p : ℕ)
    (z : ((X).X (p : ℤ) ⊗ (X).X a : Rep k H)) :
    (MonoidalCategory.tensorHom (𝟙 ((X).X (p : ℤ))) ((X).d b c)).hom
        ((MonoidalCategory.tensorHom (𝟙 ((X).X (p : ℤ)))
          (eqToHom (show (X).X a = (X).X b by rw [h]))).hom z)
      = (MonoidalCategory.tensorHom (𝟙 ((X).X (p : ℤ))) ((X).d a c)).hom z := by
  rw [← Representation.IntertwiningMap.comp_apply, oneTensorD_eqToHom_tensorHom_comp k H a b c h p]

/-- **Branch reduction of `diagonalφ` on the mixed range `p ≤ -1, q ≥ 0,
p + q ≥ 0`.**  Here the `by_cases` in `diagonalφ` selects the `phiMinusPlus`
branch, so `diagonalφ_{p,q}` is exactly the transported formula `phiMinusPlus`.
Pure `dite` bookkeeping; the neighbour entry point on the `minusPlus` boundary
of the `negPos` chain.

blueprint.tex `cup:tate` (proof, mixed degree formula). -/
theorem diagonalφ_minusPlus (p q : ℤ) (hp : p ≤ -1) (hq : 0 ≤ q) (hs : 0 ≤ p + q) :
    diagonalφ k H p q
      = reindexDiag k H (by omega) (by omega) (by omega)
          (phiMinusPlus k H (p + q).toNat (-p).toNat (by omega)) := by
  rw [diagonalφ]
  rw [dite_eq_right (by omega : ¬ (0 : ℤ) ≤ p), dite_eq_left hq, dite_eq_left hs]

/-- **RHS term 1 composite `φ_{-q,p+q} ≫ (∂ ⊗ 1)` on a basis single, negative
first factor.**  For the interior `p ≤ -2` chain identity the `(p+1,q)` neighbour
is `phiMinusPlus p (q+1)`, whose *first* tensor factor `X_{-(q+1)}` lives in
strictly negative degree.  Post-composing with the differential
`∂ : X_{-(q+1)} → X_{-(q+2)}` on that factor computes, on a domain basis single
(through `termIso`), as the `τ`-sum of the dual **co-face / insertion** boundary
applied to the front (`τ`-block) factor, tensored with the unchanged back factor.

This is the negative-half analogue of
`phiNonneg_comp_dTensorOne_termIso_inv_single`.  Where the positive lemma uses
the face-drop sum `termIso_conj_d_single`, here we use the explicit dual boundary
`termIso_conj_d_negSucc_single` (`groupCohomology.DiagonalDifferentialNeg`), the
`_single` corollary of `termIso_d_negSucc`; the degrees `-(↑(q+1)) = Int.negSucc q`
and `-(↑(q+2)) = Int.negSucc (q+1)` are definitionally equal, so no explicit
reindexing is needed.

blueprint.tex `cup:tate` (proof, mixed degree formula, RHS `∂⊗1`, negative
first factor). -/
lemma phiMinusPlus_comp_dTensorOne_termIso_inv_single (p q : ℕ)
    (c : Fin (termEntries (p : ℤ)) → H) :
    (MonoidalCategory.tensorHom
        ((X).d (-((q + 1 : ℕ) : ℤ)) (-((q + 2 : ℕ) : ℤ)))
        (𝟙 ((X).X ((p : ℤ) + ((q + 1 : ℕ) : ℤ))))).hom
        ((phiMinusPlus k H p (q + 1) (Nat.le_add_left 1 q)).hom
          ((termIso k H (p : ℤ)).inv.hom (MonoidAlgebra.single c (1 : k))))
      = ∑ τ : Fin (q + 1) → H,
          ((termIso k H (-((q + 2 : ℕ) : ℤ))).inv.hom
              (∑ i : Fin (q + 1 + 1), ∑ t : H,
                MonoidAlgebra.single
                  (Fin.insertNth i t
                    (fun j => τ (finCongr
                      (termEntries_neg_arity (q + 1) (Nat.le_add_left 1 q)) j)))
                  ((1 : k) * (-1 : k) ^ (i : ℕ))))
            ⊗ₜ[k] ((termIso k H ((p : ℤ) + ((q + 1 : ℕ) : ℤ))).inv.hom
              (MonoidAlgebra.single (fun i => Fin.append (fun j => τ (Fin.rev j)) c
                  (finCongr (termEntries_add_right_arity p (q + 1)) i)) (1 : k))) := by
  rw [phiMinusPlus_hom_termIso_inv_single, map_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ rfl
  have hd := termIso_conj_d_negSucc_single k H q
    (fun j => τ (finCongr (termEntries_neg_arity (q + 1) (Nat.le_add_left 1 q)) j)) (1 : k)
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
  have h2 := congrArg (fun x => (termIso k H (Int.negSucc (q + 1))).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  exact h2

/-- Restatement of `phiMinusPlus_hom_termIso_inv_single` with the domain basis
tuple typed as `Fin (p + 1) → H` (rather than `Fin (termEntries ↑p) → H`).  The two
types are definitionally equal (`termEntries_ofNat`), but writing the arity as the
literal `p + 1` bakes the *nonnegative* second-factor back block
`Fin.append … c` at length `q + (p + 1)` (matching
`termEntries_add_right_arity`) with **no residual `termEntries`**, which keeps the
later `rw`/`conv` rewrites type-correct under `instances` transparency. -/
lemma phiMinusPlus_hom_termIso_inv_single' (p q : ℕ) (hq : 1 ≤ q) (c : Fin (p + 1) → H) :
    (phiMinusPlus k H p q hq).hom
        ((termIso k H (p : ℤ)).inv.hom (MonoidAlgebra.single c (1 : k)))
      = ∑ τ : Fin q → H,
          ((termIso k H (-(q : ℤ))).inv.hom
              (MonoidAlgebra.single (fun i => τ (finCongr (termEntries_neg_arity q hq) i))
                (1 : k)))
            ⊗ₜ[k] ((termIso k H ((p : ℤ) + q)).inv.hom
              (MonoidAlgebra.single (fun i => Fin.append (fun j => τ (Fin.rev j)) c
                  (finCongr (termEntries_add_right_arity p q) i)) (1 : k))) :=
  phiMinusPlus_hom_termIso_inv_single k H p q hq c

/-- **Core transport strip for the `phiNonneg` branch on a basis single.**
Peels the `reindexDiag`/`eqToHom` frame off `reindexDiag (phiNonneg P Q)` on a
domain basis single `(termIso A').inv (single c r)`, reducing to native
`phiNonneg P Q` on `(termIso ↑(P+Q)).inv (single …)` transported through the two
codomain-factor `eqToHom`s.  Since `phiNonneg`'s own domain iso is already the
plain `termIso ↑(P+Q)`, after `subst` the leading `reindexDiag` `eqToHom`
collapses.  The nonnegative analogue of
`reindexDiag_phiMinusPlus_termIso_inv_single`.

blueprint.tex `cup:tate` (proof, mixed degree formula, transport bookkeeping). -/
lemma reindexDiag_phiNonneg_termIso_inv_single (P Q : ℕ)
    (A' B' C' : ℤ) (hA : A' = ((P + Q : ℕ) : ℤ)) (hB : (P : ℤ) = B') (hC : (Q : ℤ) = C')
    (c : Fin (termEntries A') → H) (r : k) :
    (reindexDiag k H hA hB hC (phiNonneg k H P Q)).hom
        ((termIso k H A').inv.hom (MonoidAlgebra.single c r))
      = (MonoidalCategory.tensorHom
            (eqToHom (congrArg (completeStandardComplex k H).X hB))
            (eqToHom (congrArg (completeStandardComplex k H).X hC))).hom
          ((phiNonneg k H P Q).hom
            ((termIso k H ((P + Q : ℕ) : ℤ)).inv.hom
              (MonoidAlgebra.single
                (fun i : Fin (termEntries ((P + Q : ℕ) : ℤ)) =>
                  c (finCongr (congrArg termEntries hA.symm) i)) r))) := by
  subst hA hB hC
  rw [reindexDiag]
  simp only [eqToHom_refl, Category.id_comp, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply, finCongr_refl, Equiv.refl_apply]

/-- **Abstract-degree norm-seam differential on a basis single.**  For
integers `a = 0`, `b = -1` the seam differential `X.d a b` transported through
`termIso a` sends any basis single `single c r` to the `H`-norm sum through
`termIso b`, independent of the input tuple `c` (the augmentation collapses it).
The degree-relabelled restatement of `termIso_d_seam` via `subst`, needed because
the `p = -1` boundary produces the seam differential at the un-normalised degrees
`X.d (-1+1) (-1)` / `termIso (-1+1)`.

blueprint.tex `cup:tate` (proof, the norm seam `∂₀ = ε ⪰ μ`). -/
lemma termIso_d_seam_inv (a : ℤ) (ha : a = 0)
    (c : Fin (termEntries a) → H) (r : k) :
    (((X).d a (-1)).hom ((termIso k H a).inv.hom (MonoidAlgebra.single c r)))
      = (termIso k H (-1 : ℤ)).inv.hom
          (Finset.univ.sum fun h : H => MonoidAlgebra.single (fun _ : Fin 1 => h) r) := by
  subst ha
  have hd := termIso_d_seam k H c r
  have h2 := congrArg (fun x => (termIso k H (-1 : ℤ)).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  exact h2

/-- **LHS-leg transport strip for the `minusPlus` `p = -1` boundary.**

The left-hand-side leg of the `p = -1`, `q = n + 1` boundary of
`diagonalφ_chain_minusPlus`, once the branch has been reduced to a basis single
`single c 1`, appears as `reindexDiag (phiMinusPlus P 1) ∘ X.d (A'+1) A'` in the
`reindexDiag`/`eqToHom`/`.toNat`-degree frame (abstract degrees `A' B' C'` with
`A' = ↑P`, `-1 = B'`, `↑P + 1 = C'`).  `subst`ing the three degree equalities
collapses every `eqToHom` that `reindexDiag` inserts, after which the composite is
definitionally the clean-ℕ LHS template `phiMinusPlus_dcomp_conj_d_single`
(which lives in the downstream `DiagonalMinusPlusBoundary.lean` and so cannot be
cited here): its short proof — rewrite the positive-degree differential via
`termIso_conj_d_single` into the Alexander–Whitney face-drop sum, then distribute
`phiMinusPlus` over the sum via `phiMinusPlus_hom_termIso_inv_single` on each
dropped face — is reproduced inline.  The output is the positive AW face-drop
`τ`-sum (the LHS of `diagonalφ_chain_minusPlus_AW_match` at `n = P`).

Template: `reindexDiag_phiNegPos_termIso_inv_single` (the abstract-degree
`reindexDiag`-strip idiom).

blueprint.tex `cup:tate` (proof, mixed degree formula, `p = -1` boundary, LHS leg). -/
lemma reindexDiag_phiMinusPlus_dcomp_conj_d_single (P : ℕ)
    (A' B' C' : ℤ) (hA : A' = (P : ℤ)) (hB : -(1 : ℤ) = B') (hC : (P : ℤ) + 1 = C')
    (c : Fin (termEntries (A' + 1)) → H) :
    (reindexDiag k H hA hB hC (phiMinusPlus k H P 1 (le_refl 1))).hom
        (((X).d (A' + 1) A').hom ((termIso k H (A' + 1)).inv.hom (MonoidAlgebra.single c (1 : k))))
      = (MonoidalCategory.tensorHom (eqToHom (congrArg (completeStandardComplex k H).X hB))
            (eqToHom (congrArg (completeStandardComplex k H).X hC))).hom
          (∑ i : Fin (P + 2), (Int.negOnePow (i : ℤ) : k) •
            ∑ τ : Fin 1 → H,
              ((termIso k H (-(1 : ℤ))).inv.hom
                  (MonoidAlgebra.single
                    (fun j => τ (finCongr (termEntries_neg_arity 1 (le_refl 1)) j)) (1 : k)))
                ⊗ₜ[k] ((termIso k H ((P : ℤ) + 1)).inv.hom
                  (MonoidAlgebra.single
                    (fun j => Fin.append (fun j' => τ (Fin.rev j'))
                        (faceDrop (H := H) i
                          (fun j' : Fin (P + 2) =>
                            c (Fin.cast (show P + 2 = termEntries (A' + 1) by rw [hA]; rfl) j')))
                      (finCongr (termEntries_add_right_arity P 1) j)) (1 : k)))) := by
  subst hA hB hC
  simp only [reindexDiag, eqToHom_refl, Category.id_comp, Category.comp_id,
    MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight,
    Rep.hom_id,
    Representation.IntertwiningMap.id_apply]
  -- Now the goal is `phiMinusPlus_dcomp_conj_d_single k H P c`; reproduce its proof.
  -- Rewrite the positive-degree differential on the domain via `termIso_conj_d_single`.
  have hd := termIso_conj_d_single k H P c
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
  have h2 := congrArg (fun x => (termIso k H (↑P : ℤ)).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  have hbridge : ((X).d ((P : ℤ) + 1) (P : ℤ)).hom
        ((termIso k H ((P : ℤ) + 1)).inv.hom (MonoidAlgebra.single c (1 : k)))
      = (termIso k H (↑P : ℤ)).inv.hom
          (∑ i : Fin (P + 2), (Int.negOnePow (i : ℤ) : k) •
            MonoidAlgebra.single
              ((faceDrop (H := H) i c : Fin (termEntries (↑P : ℤ)) → H)) (1 : k)) := h2
  rw [hbridge, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, map_smul,
    phiMinusPlus_hom_termIso_inv_single k H P 1 (le_refl 1) (faceDrop (H := H) i c)]
  rfl

/-- **RHS term-2 composite `φ_{-q,p+q} ≫ (𝟙 ⊗ ∂)` on a basis single — interior
regime (nonnegative second factor).**

Interior case `p ≤ -2` of the mixed chain identity, RHS neighbour `(p, q+1)`:
post-composing the mixed diagonal family `phiMinusPlus p (q+1)`
(`= φ_{-(q+1), p+q+1}`) with the positive-degree differential on its *second*
tensor factor `X_{p+q+1} ⟶ X_{p+q}` evaluates, on a domain basis single
`single c 1` (`c : Fin (termEntries p) → H`, transported through `termIso`), as
the `τ`-sum (`phiMinusPlus_hom_termIso_inv_single`) whose second factor is the
Alexander–Whitney positive face-drop sum `termIso_conj_d_single`
(`termIso_d_ofNat`) applied to the back block
`(τ_{q+1},…,τ₁,c₀,…)`, tensored with the unchanged `τ`-block front factor.

The second tensor factor sits in the NONNEGATIVE degree `p+q+1 ≥ 1` (writing the
second `phiMinusPlus` parameter as `q+1` makes `↑p + ↑(q+1) = ↑(p+q)+1`
definitionally, so the positive face-drop transport `termIso_conj_d_single`
applies with index `p+q`).  This is the direct interior generalisation of the
`p = -1` boundary helper `phiMinusPlus_comp_oneTensorD_termIso_inv_single`
(CFT/Cup/DiagonalMinusPlusBoundary.lean), mirroring the positive-branch
`phiNonneg_comp_oneTensorD_termIso_inv_single`.

blueprint.tex `cup:tate` (proof, mixed degree formula, RHS `1⊗∂`, `p ≤ -2`). -/
lemma phiMinusPlus_comp_oneTensorD_interior_termIso_inv_single (p q : ℕ)
    (c : Fin (p + 1) → H) :
    (MonoidalCategory.tensorHom (𝟙 ((X).X (-(↑(q + 1) : ℤ))))
          ((X).d ((p : ℤ) + ((q + 1 : ℕ) : ℤ)) ((p : ℤ) + q))).hom
        ((phiMinusPlus k H p (q + 1) (Nat.le_add_left 1 q)).hom
          ((termIso k H (p : ℤ)).inv.hom (MonoidAlgebra.single c (1 : k))))
      = ∑ τ : Fin (q + 1) → H,
          ((termIso k H (-(↑(q + 1) : ℤ))).inv.hom
              (MonoidAlgebra.single
                (fun j => τ (finCongr (termEntries_neg_arity (q + 1) (Nat.le_add_left 1 q)) j))
                (1 : k)))
            ⊗ₜ[k] ((termIso k H ((p : ℤ) + q)).inv.hom
              (∑ i : Fin (p + q + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
                MonoidAlgebra.single
                  (faceDrop (H := H) i
                    (fun j => Fin.append (fun j' => τ (Fin.rev j')) c
                      (finCongr (termEntries_add_right_arity p (q + 1)) j))) (1 : k))) := by
  -- Expand the core transport `phiMinusPlus p (q+1)` on the single into its
  -- `τ`-sum, distribute the tensor differential over the sum, and on each
  -- summand apply `tensor_apply`: the left (identity) factor is unchanged and
  -- the right factor is the positive face-drop differential
  -- `termIso_conj_d_single` on the back block `(τ_{q+1},…,τ₁,c₀,…)`.  Mirrors the
  -- `p = -1` boundary helper and `phiNonneg_comp_oneTensorD_termIso_inv_single`.
  rw [phiMinusPlus_hom_termIso_inv_single']
  rw [map_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) rfl ?_
  have hd := termIso_conj_d_single k H (p + q)
    (fun j => Fin.append (fun j' => τ (Fin.rev j')) c
      (finCongr (termEntries_add_right_arity p (q + 1)) j))
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
  have h2 := congrArg (fun x => (termIso k H ((p + q : ℕ) : ℤ)).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  exact h2

omit [Finite H] [DecidableEq H] in
/-- **Output-side (codomain) index bridge for the RHS1 leg** (first tensor
factor).  Restates the outer differential `X.d a b'` in an alternative,
equal-integer spelling `b'` of the codomain degree by absorbing the difference
into a single `eqToHom : X_b ≅ X_b'` on the first tensor factor.  This is the
codomain-side analogue of the domain-side bridge `dTensorOne_eqToHom_tensor_comp`
(which transports the *input* relabel); here the relabel appears on the
*output* of the differential.  Proved by `subst`.

blueprint.tex `cup:tate` (proof, mixed degree formula, index-spelling
reconciliation helper). -/
lemma dTensorOne_codomain_bridge_apply (a b b' : ℤ) (h : b = b') (W : Rep k H)
    (z : ((X).X a ⊗ W : Rep k H)) :
    (MonoidalCategory.tensorHom ((X).d a b') (𝟙 W)).hom z
      = (MonoidalCategory.tensorHom
            (eqToHom (show (X).X b = (X).X b' by rw [h])) (𝟙 W)).hom
          ((MonoidalCategory.tensorHom ((X).d a b) (𝟙 W)).hom z) := by
  subst h
  simp

omit [Finite H] [DecidableEq H] in
/-- **Output-side (codomain) index bridge for the RHS2 leg** (second tensor
factor).  Restates the outer differential `X.d a b'` in an alternative,
equal-integer spelling `b'` of the codomain degree by absorbing the difference
into a single `eqToHom : X_b ≅ X_b'` on the second tensor factor.  The
codomain-side analogue of `oneTensorD_eqToHom_tensorHom_comp`.  Proved by
`subst`.

blueprint.tex `cup:tate` (proof, mixed degree formula, index-spelling
reconciliation helper). -/
lemma oneTensorD_codomain_bridge_apply (a b b' : ℤ) (h : b = b') (V : Rep k H)
    (z : (V ⊗ (X).X a : Rep k H)) :
    (MonoidalCategory.tensorHom (𝟙 V) ((X).d a b')).hom z
      = (MonoidalCategory.tensorHom (𝟙 V)
            (eqToHom (show (X).X b = (X).X b' by rw [h]))).hom
          ((MonoidalCategory.tensorHom (𝟙 V) ((X).d a b)).hom z) := by
  subst h
  simp

/-- **Subtraction-index spelling variant of
`phiMinusPlus_comp_dTensorOne_termIso_inv_single`.**  Identical to that lemma
except the `X.d` *codomain* index is written in the `-1`-subtraction spelling
`-(↑(q+1):ℤ) - 1` (equal as an integer to the successor spelling `-(↑(q+2):ℤ)`)
that the goal of `diagonalφ_minusPlus_interior_awSum_afterLHS`
(CFT/Cup/DiagonalChain.lean) actually emits.  The RHS `τ`/face sum and every
other factor are left in the SAME successor form as the source lemma; the two
codomain spellings differ as *terms* (not definitionally), so the first tensor
factor carries a single `eqToHom : X_{-(q+2)} ≅ X_{-(q+1)-1}` reconciling them.
The codomain-index reconciliation is isolated once in
`dTensorOne_codomain_bridge_apply`, so no `motive is not type correct`
obstruction leaks into the downstream `awSum_afterLHS` glue.

blueprint.tex `cup:tate` (proof, mixed degree formula, RHS `∂⊗1`, index-spelling
reconciliation). -/
lemma phiMinusPlus_comp_dTensorOne_termIso_inv_single_sub (p q : ℕ)
    (c : Fin (termEntries (p : ℤ)) → H) :
    (MonoidalCategory.tensorHom
        ((X).d (-((q + 1 : ℕ) : ℤ)) (-((q + 1 : ℕ) : ℤ) - 1))
        (𝟙 ((X).X ((p : ℤ) + ((q + 1 : ℕ) : ℤ))))).hom
        ((phiMinusPlus k H p (q + 1) (Nat.le_add_left 1 q)).hom
          ((termIso k H (p : ℤ)).inv.hom (MonoidAlgebra.single c (1 : k))))
      = (MonoidalCategory.tensorHom
            (eqToHom (show (X).X (-((q + 2 : ℕ) : ℤ)) = (X).X (-((q + 1 : ℕ) : ℤ) - 1) by
              congr 1))
            (𝟙 ((X).X ((p : ℤ) + ((q + 1 : ℕ) : ℤ))))).hom
          (∑ τ : Fin (q + 1) → H,
            ((termIso k H (-((q + 2 : ℕ) : ℤ))).inv.hom
                (∑ i : Fin (q + 1 + 1), ∑ t : H,
                  MonoidAlgebra.single
                    (Fin.insertNth i t
                      (fun j => τ (finCongr
                        (termEntries_neg_arity (q + 1) (Nat.le_add_left 1 q)) j)))
                    ((1 : k) * (-1 : k) ^ (i : ℕ))))
              ⊗ₜ[k] ((termIso k H ((p : ℤ) + ((q + 1 : ℕ) : ℤ))).inv.hom
                (MonoidAlgebra.single (fun i => Fin.append (fun j => τ (Fin.rev j)) c
                    (finCongr (termEntries_add_right_arity p (q + 1)) i)) (1 : k)))) := by
  rw [dTensorOne_codomain_bridge_apply k H (-((q + 1 : ℕ) : ℤ)) (-((q + 2 : ℕ) : ℤ))
      (-((q + 1 : ℕ) : ℤ) - 1) (by push_cast; ring) _ _,
    phiMinusPlus_comp_dTensorOne_termIso_inv_single k H p q c]

/-- **Subtraction-index spelling variant of
`phiMinusPlus_comp_oneTensorD_interior_termIso_inv_single`.**  Identical to that
lemma except the `X.d` *codomain* index is written in the `-1`-subtraction
spelling `(p:ℤ) + ↑(q+1) - 1` (equal as an integer to `(p:ℤ) + q`) that the goal
of `diagonalφ_minusPlus_interior_awSum_afterLHS` (CFT/Cup/DiagonalChain.lean)
actually emits.  The RHS `τ`/face sum and every other factor are left in the SAME
successor form as the source lemma; the second tensor factor carries a single
`eqToHom : X_{p+q} ≅ X_{p+(q+1)-1}` reconciling the two codomain spellings, with
the reconciliation isolated once in `oneTensorD_codomain_bridge_apply`.

blueprint.tex `cup:tate` (proof, mixed degree formula, RHS `1⊗∂`, `p ≤ -2`,
index-spelling reconciliation). -/
lemma phiMinusPlus_comp_oneTensorD_interior_termIso_inv_single_sub (p q : ℕ)
    (c : Fin (p + 1) → H) :
    (MonoidalCategory.tensorHom (𝟙 ((X).X (-(↑(q + 1) : ℤ))))
          ((X).d ((p : ℤ) + ((q + 1 : ℕ) : ℤ)) ((p : ℤ) + ((q + 1 : ℕ) : ℤ) - 1))).hom
        ((phiMinusPlus k H p (q + 1) (Nat.le_add_left 1 q)).hom
          ((termIso k H (p : ℤ)).inv.hom (MonoidAlgebra.single c (1 : k))))
      = (MonoidalCategory.tensorHom (𝟙 ((X).X (-(↑(q + 1) : ℤ))))
            (eqToHom (show (X).X ((p : ℤ) + q) = (X).X ((p : ℤ) + ((q + 1 : ℕ) : ℤ) - 1) by
              congr 1; omega))).hom
          (∑ τ : Fin (q + 1) → H,
            ((termIso k H (-(↑(q + 1) : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (fun j => τ (finCongr (termEntries_neg_arity (q + 1) (Nat.le_add_left 1 q)) j))
                  (1 : k)))
              ⊗ₜ[k] ((termIso k H ((p : ℤ) + q)).inv.hom
                (∑ i : Fin (p + q + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
                  MonoidAlgebra.single
                    (faceDrop (H := H) i
                      (fun j => Fin.append (fun j' => τ (Fin.rev j')) c
                        (finCongr (termEntries_add_right_arity p (q + 1)) j))) (1 : k)))) := by
  rw [oneTensorD_codomain_bridge_apply k H ((p : ℤ) + ((q + 1 : ℕ) : ℤ)) ((p : ℤ) + q)
      ((p : ℤ) + ((q + 1 : ℕ) : ℤ) - 1) (by push_cast; ring) _ _,
    phiMinusPlus_comp_oneTensorD_interior_termIso_inv_single k H p q c]

/-- **Single-variable-`Q` form of `phiMinusPlus_comp_dTensorOne_termIso_inv_single_sub`.**
Identical content to the `_sub` variant, but the negative arity is carried as a
SINGLE natural variable `Q` (hypothesis `1 ≤ Q`) rather than the successor
spelling `q + 1`.  This lets the `awSum_afterLHS` glue `rw` the RHS leg at
`Q := (-(p+1)).toNat` directly, without any `(-(p+1)).toNat → m+1` rewrite
(which triggers a `motive is not type correct` obstruction).  Proved by
`subst`-ing `Q = q + 1` and delegating to the `_sub` lemma.

blueprint.tex `cup:tate` (proof, mixed degree formula, RHS `∂⊗1`, single-variable-`Q`
composite form). -/
lemma phiMinusPlus_comp_dTensorOne_termIso_inv_single_subQ (P Q : ℕ) (hQ : 1 ≤ Q)
    (c : Fin (termEntries (P : ℤ)) → H) :
    (MonoidalCategory.tensorHom
        ((X).d (-((Q : ℕ) : ℤ)) (-((Q : ℕ) : ℤ) - 1))
        (𝟙 ((X).X ((P : ℤ) + ((Q : ℕ) : ℤ))))).hom
        ((phiMinusPlus k H P Q hQ).hom
          ((termIso k H (P : ℤ)).inv.hom (MonoidAlgebra.single c (1 : k))))
      = (MonoidalCategory.tensorHom
            (eqToHom (show (X).X (-(((Q + 1 : ℕ)) : ℤ)) = (X).X (-((Q : ℕ) : ℤ) - 1) by
              congr 1; omega))
            (𝟙 ((X).X ((P : ℤ) + ((Q : ℕ) : ℤ))))).hom
          (∑ τ : Fin Q → H,
            ((termIso k H (-(((Q + 1 : ℕ)) : ℤ))).inv.hom
                (∑ i : Fin (Q + 1), ∑ t : H,
                  MonoidAlgebra.single
                    (Fin.insertNth i t τ)
                    ((1 : k) * (-1 : k) ^ (i : ℕ))))
              ⊗ₜ[k] ((termIso k H ((P : ℤ) + ((Q : ℕ) : ℤ))).inv.hom
                (MonoidAlgebra.single (fun i => Fin.append (fun j => τ (Fin.rev j)) c
                    (finCongr (termEntries_add_right_arity P Q) i)) (1 : k)))) := by
  obtain ⟨q, rfl⟩ : ∃ q, Q = q + 1 := ⟨Q - 1, by omega⟩
  exact phiMinusPlus_comp_dTensorOne_termIso_inv_single_sub k H P q c

/-- **Single-variable-`Q` form of `phiMinusPlus_comp_oneTensorD_interior_termIso_inv_single_sub`.**
Identical content to the `_sub` variant, but the negative arity is carried as a
SINGLE natural variable `Q` (hypothesis `1 ≤ Q`) rather than the successor
spelling `q + 1`.  Enables the `awSum_afterLHS` glue to `rw` the RHS leg at
`Q := (-p).toNat` directly.  Proved by `subst`-ing `Q = q + 1` and delegating to
the `_sub` lemma.

blueprint.tex `cup:tate` (proof, mixed degree formula, RHS `1⊗∂`, `p ≤ -2`,
single-variable-`Q` composite form). -/
lemma phiMinusPlus_comp_oneTensorD_interior_termIso_inv_single_subQ (P Q : ℕ) (hQ : 1 ≤ Q)
    (c : Fin (P + 1) → H) :
    (MonoidalCategory.tensorHom (𝟙 ((X).X (-((Q : ℕ) : ℤ))))
          ((X).d ((P : ℤ) + ((Q : ℕ) : ℤ)) ((P : ℤ) + ((Q : ℕ) : ℤ) - 1))).hom
        ((phiMinusPlus k H P Q hQ).hom
          ((termIso k H (P : ℤ)).inv.hom (MonoidAlgebra.single c (1 : k))))
      = (MonoidalCategory.tensorHom (𝟙 ((X).X (-((Q : ℕ) : ℤ))))
            (eqToHom (show (X).X ((P : ℤ) + ((Q - 1 : ℕ) : ℤ))
                = (X).X ((P : ℤ) + ((Q : ℕ) : ℤ) - 1) by
              congr 1; omega))).hom
          (∑ τ : Fin Q → H,
            ((termIso k H (-((Q : ℕ) : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (fun j => τ (finCongr (termEntries_neg_arity Q hQ) j))
                  (1 : k)))
              ⊗ₜ[k] ((termIso k H ((P : ℤ) + ((Q - 1 : ℕ) : ℤ))).inv.hom
                (∑ i : Fin (P + (Q - 1) + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
                  MonoidAlgebra.single
                    (faceDrop (H := H) i
                      (fun j => Fin.append (fun j' => τ (Fin.rev j')) c
                        (finCongr (show P + (Q - 1) + 1 + 1 = Q + (P + 1) by omega) j)))
                    (1 : k)))) := by
  obtain ⟨q, rfl⟩ : ∃ q, Q = q + 1 := ⟨Q - 1, by omega⟩
  exact phiMinusPlus_comp_oneTensorD_interior_termIso_inv_single_sub k H P q c

/-- **LHS composite `X.d (p+q+1) (p+q) ≫ φ_{-q,p+q}` on a basis single, interior
`p ≤ -2` branch.**  In `phiMinusPlus`'s own parametrization the interior `(p,q)`
occurrence is `phiMinusPlus P Q` with `P = (p+q).toNat`, `Q = (-p).toNat` (see
`diagonalφ_minusPlus`), whose domain `X_P = X_{p+q}` sits in NON-NEGATIVE degree.
So the differential `X.d (P+1) P : X_{P+1} → X_P` acts through the positive-degree
face-drop sum `termIso_conj_d_single`; distributing `phiMinusPlus` over that sum
via `phiMinusPlus_hom_termIso_inv_single` yields the alternating double sum below.

blueprint.tex `cup:tate` (proof, mixed degree formula, LHS d∘φ). -/
lemma phiMinusPlus_comp_d_termIso_inv_single (P Q : ℕ) (hq : 1 ≤ Q)
    (c : Fin (P + 1 + 1) → H) :
    (phiMinusPlus k H P Q hq).hom
        (((completeStandardComplex k H).d ((P + 1 : ℕ) : ℤ) ((P : ℕ) : ℤ)).hom
          ((termIso k H ((P + 1 : ℕ) : ℤ)).inv.hom (MonoidAlgebra.single c (1 : k))))
      = ∑ i : Fin (P + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
          ∑ τ : Fin Q → H,
            ((termIso k H (-(Q : ℤ))).inv.hom
                (MonoidAlgebra.single (fun j => τ (finCongr (termEntries_neg_arity Q hq) j))
                  (1 : k)))
              ⊗ₜ[k] ((termIso k H ((P : ℤ) + Q)).inv.hom
                (MonoidAlgebra.single (fun j => Fin.append (fun l => τ (Fin.rev l))
                    (faceDrop (H := H) i c)
                    (finCongr (termEntries_add_right_arity P Q) j)) (1 : k))) := by
  have hd := termIso_conj_d_single k H P c
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
  have h2 := congrArg (fun x => (termIso k H (↑P)).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  rw [h2]
  rw [show (∑ i : Fin (P + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
        MonoidAlgebra.single (faceDrop (H := H) i c) (1 : k))
      = ∑ i : Fin (P + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
        MonoidAlgebra.single ((faceDrop (H := H) i c :
          Fin (termEntries ((P : ℕ) : ℤ)) → H)) (1 : k) from rfl]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [phiMinusPlus_hom_termIso_inv_single k H P Q hq (faceDrop (H := H) i c)]

omit [Finite H] [DecidableEq H] in
/-- `reindexDiag` with all three reindexing equalities `rfl` is the identity
transport, i.e. it returns the input map unchanged (`eqToHom rfl = 𝟙`). -/
lemma reindexDiag_rfl {A B C : ℤ} (f : (X).X A ⟶ (X).X B ⊗ (X).X C) :
    reindexDiag k H (rfl : A = A) (rfl : B = B) (rfl : C = C) f = f := by
  simp [reindexDiag]

/-- **Core transport strip for the `phiMinusPlus` interior branch.**  Peels the
`reindexDiag`/`eqToHom` frame off `reindexDiag (phiMinusPlus P Q)` evaluated on a
domain basis single `(termIso A').inv (single c r)`, reducing it to the native
`phiMinusPlus P Q` on `(termIso ↑P).inv (single …)` transported through the two
codomain-factor `eqToHom`s.  Since `phiMinusPlus`'s domain `X_P` sits in
nonnegative degree, the domain identification is the plain `termIso ↑P` (no
`mixedDomainIso`); this is the nonnegative-domain analogue of
`reindexDiag_φneg_termIso_inv_single` /
`reindexDiag_phiNegPos_termIso_inv_single`.

blueprint.tex `cup:tate` (proof, mixed degree formula, transport bookkeeping). -/
lemma reindexDiag_phiMinusPlus_termIso_inv_single (P Q : ℕ) (hq : 1 ≤ Q)
    (A' B' C' : ℤ) (hA : A' = (P : ℤ)) (hB : -(Q : ℤ) = B')
    (hC : (P : ℤ) + (Q : ℤ) = C')
    (c : Fin (termEntries A') → H) (r : k) :
    (reindexDiag k H hA hB hC (phiMinusPlus k H P Q hq)).hom
        ((termIso k H A').inv.hom (MonoidAlgebra.single c r))
      = (MonoidalCategory.tensorHom
            (eqToHom (congrArg (completeStandardComplex k H).X hB))
            (eqToHom (congrArg (completeStandardComplex k H).X hC))).hom
          ((phiMinusPlus k H P Q hq).hom
            ((termIso k H (P : ℤ)).inv.hom
              (MonoidAlgebra.single
                (fun i : Fin (termEntries (P : ℤ)) =>
                  c (finCongr (congrArg termEntries hA.symm) i)) r))) := by
  subst hA hB hC
  rw [reindexDiag]
  simp only [eqToHom_refl, Category.id_comp, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply, finCongr_refl, Equiv.refl_apply]

/-- **LHS-leg frame reconciliation for the `p ≤ -2` interior branch.**  On the
domain basis single `(termIso (p+q+1)).inv (single c 1)`, the left leg
`X.d (p+q+1) (p+q) ⊙ reindexDiag (phiMinusPlus (p+q).toNat (-p).toNat)` of
`diagonalφ_chain_minusPlus` strips its `reindexDiag`/`eqToHom` transports and
rewrites to the interior LHS composite `phiMinusPlus_comp_d_termIso_inv_single`
(the alternating face-drop double sum), transported through the two
codomain-factor `eqToHom`s.  The domain `eqToHom` degree cast is absorbed into
`X.d`/`termIso` by `eqToHom_d_termIso_inv_single`.  The `p ≤ -2` interior analogue
of `reindexDiag_φneg_comp_dcomp_termIso_inv_single`.

blueprint.tex `cup:tate` (proof, mixed degree formula, LHS d∘φ leg). -/
lemma reindexDiag_phiMinusPlus_comp_d_termIso_inv_single (p q : ℤ) (hp : p ≤ -2)
    (hq : 0 ≤ q) (hs : 0 ≤ p + q) (c : Fin (termEntries (p + q + 1)) → H) :
    (reindexDiag k H (show p + q = ((p + q).toNat : ℤ) by omega)
        (show -((((-p).toNat) : ℕ) : ℤ) = p by omega)
        (show (((p + q).toNat : ℕ) : ℤ) + (((-p).toNat : ℕ) : ℤ) = q by omega)
        (phiMinusPlus k H (p + q).toNat (-p).toNat (by omega))).hom
        (((X).d (p + q + 1) (p + q)).hom
          ((termIso k H (p + q + 1)).inv.hom (MonoidAlgebra.single c (1 : k))))
      = (MonoidalCategory.tensorHom
            (eqToHom (show (X).X (-(((-p).toNat : ℕ) : ℤ)) = (X).X p by congr 1; omega))
            (eqToHom (show (X).X ((((p + q).toNat : ℕ) : ℤ) + (((-p).toNat : ℕ) : ℤ))
              = (X).X q by congr 1; omega))).hom
          ((phiMinusPlus k H (p + q).toNat (-p).toNat (by omega)).hom
            (((completeStandardComplex k H).d (((p + q).toNat + 1 : ℕ) : ℤ)
                (((p + q).toNat : ℕ) : ℤ)).hom
              ((termIso k H (((p + q).toNat + 1 : ℕ) : ℤ)).inv.hom
                (MonoidAlgebra.single
                  (fun i => c (Fin.cast (by rw [show ((p + q).toNat + 1 : ℕ) = (p + q + 1)
                    by omega]) i)) (1 : k))))) := by
  -- `hq` is part of the `port-source` statement (callers pass it positionally) but this
  -- leg only needs `hp`/`hs`; reference it so the unused-variables linter is satisfied
  -- without renaming the binder (a statement-text change).
  have _ := hq
  rw [reindexDiag]
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  have hab : p + q = (((p + q).toNat : ℕ) : ℤ) := by omega
  rw [eqToHom_d_termIso_inv_single k H (p + q) (((p + q).toNat : ℕ) : ℤ) hab]
  rfl

/-- **RHS term-1 leg frame reconciliation for the `p ≤ -2` interior branch.**
Strips the `reindexDiag`/`eqToHom` transport off the right-hand-side term-1 leg
`reindexDiag (phiMinusPlus P Q) ≫ (X.d B' Bd' ⊗ 𝟙 X_{C'})` evaluated on a domain
basis single, reducing it — via the core strip
`reindexDiag_phiMinusPlus_termIso_inv_single` and tensor bifunctoriality — to the
native `(X.d (-Q) (-Q-1) ⊗ 𝟙 X_{P+Q}) ∘ phiMinusPlus P Q` on `termIso ↑P`,
transported through the two codomain-factor `eqToHom`s.  The interior `phiMinusPlus`
analogue of `reindexDiag_phiNegPos_comp_dTensorOne_termIso_inv_single`; the native
composite is then expanded by `phiMinusPlus_comp_dTensorOne_termIso_inv_single`.

blueprint.tex `cup:tate` (proof, mixed degree formula, RHS `∂⊗1` frame). -/
lemma reindexDiag_phiMinusPlus_comp_dTensorOne_termIso_inv_single (P Q : ℕ) (hq : 1 ≤ Q)
    (A' B' C' Bd' : ℤ) (hA : A' = (P : ℤ)) (hB : -(Q : ℤ) = B')
    (hC : (P : ℤ) + (Q : ℤ) = C') (hBd : -(Q : ℤ) - 1 = Bd')
    (c : Fin (termEntries A') → H) :
    (reindexDiag k H hA hB hC (phiMinusPlus k H P Q hq)
        ≫ MonoidalCategory.tensorHom ((completeStandardComplex k H).d B' Bd')
            (𝟙 ((completeStandardComplex k H).X C'))).hom
        ((termIso k H A').inv.hom (MonoidAlgebra.single c (1 : k)))
      = (MonoidalCategory.tensorHom (eqToHom (congrArg (completeStandardComplex k H).X hBd))
            (eqToHom (congrArg (completeStandardComplex k H).X hC))).hom
          ((MonoidalCategory.tensorHom
              ((completeStandardComplex k H).d (-(Q : ℤ)) (-(Q : ℤ) - 1))
              (𝟙 ((completeStandardComplex k H).X ((P : ℤ) + (Q : ℤ))))).hom
            ((phiMinusPlus k H P Q hq).hom
              ((termIso k H (P : ℤ)).inv.hom
                (MonoidAlgebra.single
                  (fun i : Fin (termEntries (P : ℤ)) =>
                    c (finCongr (congrArg termEntries hA.symm) i)) (1 : k))))) := by
  subst hB hBd hC
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    reindexDiag_phiMinusPlus_termIso_inv_single k H P Q hq]
  simp only [eqToHom_refl, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_whiskerRight, Rep.hom_id,
    Representation.IntertwiningMap.id_apply]

/-- **RHS term-2 leg frame reconciliation for the `p ≤ -2` interior branch.**
Strips the `reindexDiag`/`eqToHom` transport off the right-hand-side term-2 leg
`reindexDiag (phiMinusPlus P Q) ≫ (𝟙 X_{B'} ⊗ X.d C' Cd')` evaluated on a domain
basis single, reducing it — via `reindexDiag_phiMinusPlus_termIso_inv_single` and
tensor bifunctoriality — to the native `(𝟙 X_{-Q} ⊗ X.d (P+Q) (P+Q-1)) ∘
phiMinusPlus P Q` on `termIso ↑P`, transported through the two codomain-factor
`eqToHom`s.  The interior `phiMinusPlus` analogue of
`reindexDiag_phiNegPos_comp_oneTensorD_termIso_inv_single`; the native composite
is then expanded by `phiMinusPlus_comp_oneTensorD_interior_termIso_inv_single`.

blueprint.tex `cup:tate` (proof, mixed degree formula, RHS `1⊗∂` frame). -/
lemma reindexDiag_phiMinusPlus_comp_oneTensorD_termIso_inv_single (P Q : ℕ) (hq : 1 ≤ Q)
    (A' B' C' Cd' : ℤ) (hA : A' = (P : ℤ)) (hB : -(Q : ℤ) = B')
    (hC : (P : ℤ) + (Q : ℤ) = C') (hCd : (P : ℤ) + (Q : ℤ) - 1 = Cd')
    (c : Fin (termEntries A') → H) :
    (reindexDiag k H hA hB hC (phiMinusPlus k H P Q hq)
        ≫ MonoidalCategory.tensorHom (𝟙 ((completeStandardComplex k H).X B'))
            ((completeStandardComplex k H).d C' Cd')).hom
        ((termIso k H A').inv.hom (MonoidAlgebra.single c (1 : k)))
      = (MonoidalCategory.tensorHom (eqToHom (congrArg (completeStandardComplex k H).X hB))
            (eqToHom (congrArg (completeStandardComplex k H).X hCd))).hom
          ((MonoidalCategory.tensorHom
              (𝟙 ((completeStandardComplex k H).X (-(Q : ℤ))))
              ((completeStandardComplex k H).d ((P : ℤ) + (Q : ℤ)) ((P : ℤ) + (Q : ℤ) - 1))).hom
            ((phiMinusPlus k H P Q hq).hom
              ((termIso k H (P : ℤ)).inv.hom
                (MonoidAlgebra.single
                  (fun i : Fin (termEntries (P : ℤ)) =>
                    c (finCongr (congrArg termEntries hA.symm) i)) (1 : k))))) := by
  subst hB hCd hC
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    reindexDiag_phiMinusPlus_termIso_inv_single k H P Q hq]
  simp only [eqToHom_refl, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_whiskerRight, Rep.hom_id,
    Representation.IntertwiningMap.id_apply]


/-- **RHS term-2 (positive right-face) leg transport for the `p = -1`, `q = n + 1`
boundary of `eq:cup-diag-chain`.**

This discharges the `reindexDiag`/`eqToHom`/`.toNat`-degree transport strip of the
`p = -1` boundary's second RHS leg, *including* the `p.negOnePow = -1` sign.
The degree parameters `D0` (the `termIso`/basis-single degree `p + q + 1`) and
`A1` (the `reindexDiag` domain `p + (q + 1)`) are kept abstract with the two
`= (n + 1 : Nat)` hypotheses so that the leading `eqToHom` and the `reindexDiag`
domain `eqToHom` collapse under `subst` (the proven idiom of
`reindexDiag_phiNegPos_termIso_inv_single`).  After the strip the core composite
is the clean template `phiMinusPlus_comp_oneTensorD_termIso_inv_single k H (n+1)`,
and a final `Nat.cast` bridge lines the codomain `termIso` degree up with the
shared unit `diagonalφ_chain_minusPlus_AW_match` (RHS term 2).

blueprint.tex `cup:tate` (proof, mixed degree formula, `p = -1` boundary, term2
leg transport). -/
theorem diagonalφ_chain_minusPlus_term2_transport (n : ℕ)
    (D0 A1 : ℤ) (hD0 : D0 = ((n + 1 : ℕ) : ℤ)) (hA1 : A1 = ((n + 1 : ℕ) : ℤ))
    (c : Fin (termEntries D0) → H) :
    (↑(Int.negOnePow (-1 : ℤ)) : k) •
      (eqToHom (show (X).X D0 = (X).X A1 by rw [hD0, hA1])
          ≫ reindexDiag k H hA1
              (rfl : -((1 : ℕ) : ℤ) = -((1 : ℕ) : ℤ))
              (rfl : ((n + 1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ))
              (phiMinusPlus k H (n + 1) 1 (le_refl 1))
          ≫ MonoidalCategory.tensorHom (𝟙 ((X).X (-(1 : ℤ))))
              ((X).d (((n + 1 : ℕ) : ℤ) + 1) ((n + 1 : ℕ) : ℤ))).hom
        ((termIso k H D0).inv.hom (MonoidAlgebra.single c (1 : k)))
      = (-1 : k) •
        (∑ τ : Fin 1 → H,
          ((termIso k H (-(1 : ℤ))).inv.hom
              (MonoidAlgebra.single
                (fun j => τ (finCongr (termEntries_neg_arity 1 (le_refl 1)) j)) (1 : k)))
            ⊗ₜ[k] ((termIso k H ((n + 1 : ℕ) : ℤ)).inv.hom
              (∑ i : Fin (n + 1 + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
                MonoidAlgebra.single
                  (faceDrop (H := H) i
                    (fun j => Fin.append (fun j' => τ (Fin.rev j'))
                      (fun l : Fin (n + 1 + 1) =>
                        c (finCongr (show n + 1 + 1 = termEntries D0 by
                          rw [hD0]; exact (termEntries_ofNat (n + 1)).symm) l))
                      (finCongr (termEntries_add_right_arity (n + 1) 1) j))) (1 : k)))) := by
  subst hD0 hA1
  have e : (↑(Int.negOnePow (-1 : ℤ)) : k) = (-1 : k) := by
    rw [show (-1 : ℤ) = -(1 : ℤ) by ring, Int.negOnePow_neg, Int.negOnePow_one]
    simp
  rw [e]
  congr 1
  rw [reindexDiag]
  simp only [eqToHom_refl, Category.id_comp, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_whiskerRight,
    Category.comp_id, Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [phiMinusPlus_comp_oneTensorD_termIso_inv_single k H (n + 1) c]
  rfl

/-- **RHS term-2 (positive right-face) leg transport for the `p = -1, q = 0`
`negPos` corner of `eq:cup-diag-chain`.**

Bundled transport lemma collapsing the `reindexDiag`/`eqToHom` frame on the
second RHS summand (the `(p,q+1) = (-1,1)` `phiMinusPlus` neighbour) of the
`p = -1, q = 0` corner of `groupCohomology.diagonalφ_chain_negPos`
(CFT/Cup/DiagonalChain.lean).  The degree parameters `D0` (the `termIso`/basis
single degree `p + q + 1`), `A'` (the `reindexDiag` domain `p + (q + 1)`) and the
three codomain-frame degrees `B' C' Cd'` are kept abstract with the `= 0`/`= -1`
hypotheses so that the domain `eqToHom` and all three `reindexDiag` `eqToHom`s
collapse under `subst` (every reindexing equality is defeq-`rfl` at the corner).
After the strip the core composite is the clean template
`phiMinusPlus_comp_oneTensorD_termIso_inv_single k H 0 c`, whose RHS is returned
verbatim.

This is the `P = 0` corner analogue of `diagonalφ_chain_minusPlus_term2_transport`
(the `P = n + 1` minusPlus boundary version above); it is placed here beside that
sibling and the interior `reindexDiag_phiMinusPlus_comp_oneTensorD_…` because it
references `reindexDiag`, which is defined in this file (downstream of
`DiagonalSeamSubstrate.lean`, so it cannot live there).  The residual domain
`eqToHom` degree cast (`termIso (-1+0+1)` vs `termIso 0`) is absorbed separately
at the corner by `eqToHom_termIso_inv_single'` before this lemma fires; the
reindexing codomain equalities (`-((1:ℕ):ℤ) = -1`, `((0:ℕ):ℤ)+((1:ℕ):ℤ) =
(0:ℤ)+1`) are defeq, so the whole `reindexDiag` frame collapses definitionally to
the native `(𝟙 ⊗ X.d (0+1) 0) ∘ phiMinusPlus 0 1` composite.

blueprint.tex `cup:tate` (proof, negPos corner, term2 phiMinusPlus AW transport). -/
theorem diagonalφ_chain_negPos_term2_transport
    (c : Fin (termEntries ((0 : ℕ) : ℤ)) → H) :
    (MonoidalCategory.tensorHom (𝟙 ((X).X (-1 : ℤ)))
          ((X).d ((0 : ℤ) + 1) (0 : ℤ))).hom
        ((reindexDiag k H (rfl : ((0 : ℕ) : ℤ) = ((0 : ℕ) : ℤ))
            (show -((1 : ℕ) : ℤ) = (-1 : ℤ) by norm_num)
            (show ((0 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = (0 : ℤ) + 1 by norm_num)
            (phiMinusPlus k H 0 1 (le_refl 1))).hom
          ((termIso k H ((0 : ℕ) : ℤ)).inv.hom (MonoidAlgebra.single c (1 : k))))
      = ∑ τ : Fin 1 → H,
          ((termIso k H (-(1 : ℤ))).inv.hom
              (MonoidAlgebra.single
                (fun j => τ (finCongr (termEntries_neg_arity 1 (le_refl 1)) j)) (1 : k)))
            ⊗ₜ[k] ((termIso k H ((0 : ℕ) : ℤ)).inv.hom
              (∑ i : Fin (0 + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
                MonoidAlgebra.single
                  (faceDrop (H := H) i
                    (fun j => Fin.append (fun j' => τ (Fin.rev j')) c
                      (finCongr (termEntries_add_right_arity 0 1) j))) (1 : k))) := by
  -- Unfold the `reindexDiag` frame; normalising the `Nat.cast` degree literals
  -- turns the codomain reindexing `eqToHom`s into `eqToHom rfl = 𝟙`, collapsing
  -- the frame to the bare native composite `(𝟙 ⊗ X.d (0+1) 0) ∘ phiMinusPlus 0 1`;
  -- the clean template `phiMinusPlus_comp_oneTensorD_termIso_inv_single k H 0 c`
  -- then discharges it.
  rw [reindexDiag]
  simp only [eqToHom_refl,
    Category.id_comp, MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight,
    Category.comp_id]
  exact phiMinusPlus_comp_oneTensorD_termIso_inv_single k H 0 c

/-- `termIso` at degree `0` acts as the identity on the permutation basis (both
sides are `k[H¹]` via the `rfl`-equality `X_ofNat` and `xIso = Iso.refl`). -/
lemma termIso_zero_hom_single (s : Fin (0 + 1) → H) :
    (termIso k H ((0 : ℕ) : ℤ)).hom.hom (MonoidAlgebra.single s (1 : k))
      = MonoidAlgebra.single s (1 : k) := by
  rfl

lemma termIso_zero_inv_single (s : Fin (0 + 1) → H) :
    (termIso k H ((0 : ℕ) : ℤ)).inv.hom (MonoidAlgebra.single s (1 : k))
      = MonoidAlgebra.single s (1 : k) := by
  rfl

omit [Finite H] [DecidableEq H] in
/-- The augmentation `ε = X_0 ⟶ k` sends every permutation-basis element
`single x 1` to `1 : k` (it is `Rep.standardComplex.ε`, `∑ n_i g_i ↦ ∑ n_i`). -/
lemma augmentation_hom_single (x : H¹₀) :
    (completeStandardComplex.augmentation k H).hom (MonoidAlgebra.single x (1 : k)) = 1 := by
  change (Rep.standardComplex.ε k H).hom (MonoidAlgebra.single x (1 : k)) = 1
  simp only [Rep.standardComplex.ε, Rep.hom_ofHom]
  -- BUMP (B.2): `ε` now factors through `MonoidAlgebra.coeffLinearEquiv`.
  change Finsupp.linearCombination k (fun _ => (1 : k)) (MonoidAlgebra.single x (1 : k)).coeff = 1
  rw [MonoidAlgebra.coeff_single, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

/-- The nonnegative diagonal formula at `p = q = 0` on a basis element:
`φ_{0,0}(single σ 1) = single σ 1 ⊗ single σ 1` (the front/back truncations both
return the single-entry tuple `σ`). -/
lemma phiNonneg_zero_zero_hom_single (σ : Fin (0 + 1) → H) :
    (phiNonneg k H 0 0).hom (MonoidAlgebra.single σ (1 : k))
      = MonoidAlgebra.single σ (1 : k) ⊗ₜ[k] MonoidAlgebra.single σ (1 : k) := by
  -- BUMP (A.1): the old `simp only [phiNonneg, Nat.add_zero, …]` rewrote the degree
  -- `↑(0+0)` inside `termIso`, leaving a goal that is not type-correct at `instances`
  -- transparency, so the following `erw`s could not fire.  Instead take the general
  -- basis formula `phiNonneg_hom_termIso_inv_single` at `p = q = 0`, ascribed the
  -- `(0 : ℕ)`-literal type (the degree `↑(0+0)` is `rfl`-equal to `↑0`, and
  -- `termIso` at degree `0` is the identity on the permutation basis).
  have key : (phiNonneg k H 0 0).hom (MonoidAlgebra.single σ (1 : k))
      = ((termIso k H ((0 : ℕ) : ℤ)).inv.hom
            (MonoidAlgebra.single (phiNonnegBasis (H := H) 0 0 σ).1 (1 : k)))
          ⊗ₜ[k] ((termIso k H ((0 : ℕ) : ℤ)).inv.hom
            (MonoidAlgebra.single (phiNonnegBasis (H := H) 0 0 σ).2 (1 : k))) :=
    phiNonneg_hom_termIso_inv_single k H 0 0 σ
  rw [key, termIso_zero_inv_single, termIso_zero_inv_single]
  refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ ?_ <;>
    refine congrArg (MonoidAlgebra.single · (1 : k)) (funext fun i => ?_)
  · exact congrArg σ (Fin.ext rfl)
  · exact congrArg σ (Fin.ext (Nat.zero_add _))

/-- `φ_{0,0}` (the assembled `diagonalφ` at `p = q = 0`) on a basis element:
`diagonalφ 0 0 (single σ 1) = single σ 1 ⊗ single σ 1`.  The degree-bookkeeping
`eqToHom`s of `reindexDiag` are identities on the underlying permutation basis. -/
lemma diagonalφ_zero_zero_hom_single (σ : H¹₀) :
    (diagonalφ k H 0 0).hom (MonoidAlgebra.single σ (1 : k))
      = MonoidAlgebra.single σ (1 : k) ⊗ₜ[k] MonoidAlgebra.single σ (1 : k) := by
  -- BUMP (A.1): the old `simp only [reindexDiag, …]; erw [phiNonneg_zero_zero_hom_single]`
  -- now hits an `isDefEq` timeout while collapsing the three `eqToHom` casts at the
  -- element level.  Collapse them at the morphism level instead: all reindexing
  -- equations are between `rfl`-equal degrees (`0 + 0`, `↑(Int.toNat 0 + Int.toNat 0)`,
  -- `↑(0 + 0)`), so `reindexDiag` is the identity frame and `diagonalφ 0 0 = phiNonneg 0 0`.
  have h1 : diagonalφ k H 0 0 = phiNonneg k H 0 0 := by
    rw [diagonalφ_pos k H 0 0 le_rfl le_rfl]
    exact reindexDiag_rfl k H (phiNonneg k H 0 0)
  rw [h1]
  exact phiNonneg_zero_zero_hom_single k H σ

/- **Augmentation normalisation `eq:cup-diag-aug`** for the explicit family:
`(ε ⊗ ε) φ_{0,0}` followed by the left unitor equals the augmentation `ε`.
This matches the `aug` field of `DiagonalApprox` verbatim (with `φ := diagonalφ`)
and is consumed by `exists_diagonalApprox` to build the structure.

Proof strategy (see task `cup-12-1-3-1` notes): rewrite `ε ⊗ₘ ε` via
`MonoidalCategory.tensorHom_def` + `MonoidalCategory.leftUnitor_naturality` so the
computation lives in `𝟙_ ⊗ X₀` (never `𝟙_ ⊗ 𝟙_`, whose module instances make
`whnf` diverge), then evaluate on the permutation basis.  The evaluation is
`diagonalφ_counit_hom_single`: `diagonalφ_zero_zero_hom_single` (via
`phiNonneg_zero_zero_hom_single`) emits a tmul at *raw `MonoidAlgebra`* module
instances rather than at `↑(X.X 0)`'s Rep-tensor instances, so the generic counit
computation is applied to it as a term, not by `rw`.

blueprint.tex `cup:tate` (eq. `cup-diag-aug`). -/
/- **Counit form of the augmentation normalisation.**  Applying the augmentation
to the *left* tensor factor of `φ_{0,0}` and then the left unitor recovers the
identity of `X_0`.  This avoids ever constructing an element of `𝟙_ ⊗ 𝟙_` (whose
unit-tensor module instances make `whnf` diverge); the full normalisation
`diagonalφ_aug` is obtained from it by pushing the second `ε` through the left
unitor via `leftUnitor_naturality`.

blueprint.tex `cup:tate` (eq. `cup-diag-aug`). -/
/-- The counit composite `φ_{0,0} ≫ (ε ▷ X₀) ≫ λ` evaluated on the
permutation-basis element `single σ 1` returns `single σ 1`.  Indexed by the
degree-0 vertex type `H¹₀` (rather than the defeq `Fin (0+1) → H`) so that the
basis index needs no `whnf` reconciliation.  The categorical `diagonalφ_counit`
consumes this via a single `MonoidAlgebra.lhom_ext'`.

The proof computes the counit tail on a generic pure tensor `a ⊗ₜ b`
(`a b : ↑(X.X 0)`) so `rTensor`/`lid` fire at the Rep-tensor module instances of
`X.X 0`, then feeds `a = b = single σ 1` via `diagonalφ_zero_zero_hom_single`.  That
lemma's tmul lives at the raw `MonoidAlgebra k H¹₀` module, not at `↑(X.X 0)`, so the
generic computation is applied as a term rather than by `rw`. -/
lemma diagonalφ_counit_hom_single (σ : H¹₀) :
    (diagonalφ k H 0 0 ≫ ((completeStandardComplex.augmentation k H) ▷ ((X).X 0))
          ≫ (λ_ ((X).X 0)).hom).hom (MonoidAlgebra.single σ (1 : k))
      = MonoidAlgebra.single σ (1 : k) := by
  -- Route 3 from the task notes: compute the counit tail `(ε ▷ X₀) ≫ λ` on a
  -- *generic* pure tensor `a ⊗ₜ b` with `a b : ↑(X.X 0)`, so every `rTensor`/`lid`
  -- rewrite fires at the Rep-tensor module instances of `X.X 0` (no `whnf`
  -- reconciliation against raw `Finsupp`), then feed `a = b = single σ 1` via
  -- `diagonalφ_zero_zero_hom_single`.
  have hcomp : ∀ a b : ((X).X 0),
      (((completeStandardComplex.augmentation k H) ▷ ((X).X 0))
            ≫ (λ_ ((X).X 0)).hom).hom (a ⊗ₜ[k] b)
        = (completeStandardComplex.augmentation k H).hom a • b := by
    intro a b
    rw [← Representation.IntertwiningMap.toLinearMap_apply,
      Rep.hom_comp_toLinearMap, LinearMap.comp_apply,
      Rep.hom_whiskerRight, Representation.IntertwiningMap.toLinearMap_rTensor,
      LinearMap.rTensor_tmul, Rep.hom_hom_leftUnitor]
    simp only [Representation.IntertwiningMap.toLinearMap_apply,
      Representation.Equiv.coe_toIntertwiningMap]
    rfl
  -- BUMP (A.1): `rw [Representation.IntertwiningMap.comp_apply]` no longer fires across the
  -- `H¹₀` vs `↑(X.X 0)` carrier; state the pointwise composite directly.
  change (((completeStandardComplex.augmentation k H) ▷ ((X).X 0))
        ≫ (λ_ ((X).X 0)).hom).hom ((diagonalφ k H 0 0).hom (MonoidAlgebra.single σ (1 : k)))
      = MonoidAlgebra.single σ (1 : k)
  -- `diagonalφ_zero_zero_hom_single` emits its tmul at the raw `MonoidAlgebra k H¹₀` carrier
  -- (`MonoidAlgebra.instAddCommMonoid`/`instModule`), while `hcomp` is stated at `↑(X.X 0)`; the
  -- two are identified only through Mathlib's `Rep.standardComplex`/`Action.ofMulAction`/
  -- `classifyingSpaceUniversalCover` carrier, which `rw` refuses to cross.  Instantiate `hcomp`
  -- by application instead (the elaborator crosses the carrier), and close `1 • b = b` with
  -- `one_smul` as a term for the same reason.
  rw [diagonalφ_zero_zero_hom_single]
  exact (hcomp _ _).trans (by rw [augmentation_hom_single]; exact one_smul k _)

@[reassoc]
lemma diagonalφ_counit :
    diagonalφ k H 0 0 ≫ ((completeStandardComplex.augmentation k H) ▷ ((X).X 0))
        ≫ (λ_ ((X).X 0)).hom
      = 𝟙 ((X).X 0) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply MonoidAlgebra.lhom_ext'
  intro σ
  apply LinearMap.ext_ring
  change Rep.Hom.hom (diagonalφ k H 0 0 ≫ ((completeStandardComplex.augmentation k H) ▷ ((X).X 0))
        ≫ (λ_ ((X).X 0)).hom) (MonoidAlgebra.single σ (1 : k))
      = Rep.Hom.hom (𝟙 ((X).X 0)) (MonoidAlgebra.single σ (1 : k))
  rw [Rep.hom_id]
  exact diagonalφ_counit_hom_single k H σ

omit [Finite H] [DecidableEq H] in
/-- `leftUnitor_naturality` at a morphism `f : Y ⟶ Rep.trivial k H k` (such as the augmentation),
with the whiskered unit spelled `Rep.trivial k H k` (the codomain of `f`, as `tensorHom_def`
produces it) and the unitor at `𝟙_ (Rep k H)` (as `DiagonalApprox.aug` states it).  The two
spellings are identified by Mathlib's `Rep` monoidal structure (`tensorUnit := Rep.trivial k G k`),
which is what lets `rw` replace the source's `erw` on `leftUnitor_naturality` here. -/
lemma trivial_whiskerLeft_leftUnitor_tensorUnit {Y : Rep k H} (f : Y ⟶ Rep.trivial k H k) :
    Rep.trivial k H k ◁ f ≫ (λ_ (𝟙_ (Rep k H))).hom = (λ_ Y).hom ≫ f :=
  leftUnitor_naturality f

/-- **Augmentation normalisation `eq:cup-diag-aug`** for the explicit family:
`(ε ⊗ ε) φ_{0,0}` followed by the left unitor equals the augmentation `ε`.  This
matches the `aug` field of `DiagonalApprox` verbatim (with `φ := diagonalφ`) and
is consumed by `exists_diagonalApprox`.  Reduced to `diagonalφ_counit` by
rewriting `ε ⊗ₘ ε` with `tensorHom_def` and pushing the second `ε` past the left
unitor via `leftUnitor_naturality`.

blueprint.tex `cup:tate` (eq. `cup-diag-aug`). -/
theorem diagonalφ_aug :
    diagonalφ k H 0 0 ≫ MonoidalCategory.tensorHom
          (completeStandardComplex.augmentation k H)
          (completeStandardComplex.augmentation k H)
        ≫ (λ_ (𝟙_ (Rep k H))).hom
      = completeStandardComplex.augmentation k H := by
  rw [MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]
  rw [trivial_whiskerLeft_leftUnitor_tensorUnit, diagonalφ_counit_assoc]
  -- The statement composes `diagonalφ k H 0 0 : X.X (0 + 0) ⟶ _` with `augmentation : X.X 0 ⟶ _`,
  -- so the remaining `𝟙 (X.X 0) ≫ augmentation` sits in a composite whose source is spelled
  -- `X.X (0 + 0)`; `Category.id_comp` is closed by the elaborator's `0 + 0 = 0` (core `Int`).
  exact Category.id_comp _


-- NOTE (task `cup-12-1-2-6-3-5`): the `q = 0` RHS-term-2 composite
-- `(𝟙 ⊗ X.d 1 0) ∘ φ_{-1,1}` on a basis single is exactly the `q = 0` instance of
-- the general boundary lemma `phiMinusPlus_comp_oneTensorD_termIso_inv_single`
-- (task `cup-12-1-2-5-2-1`, now fully proved in
-- `CFT/Cup/DiagonalMinusPlusBoundary.lean`, which is downstream of this file).
-- No `_zero` specialization is stated here: it would be a duplicate re-proof of
-- an already-proved result, and referencing the general lemma from this upstream
-- file would create an import cycle.  The corner assembly `cup-12-1-2-6-3`
-- should consume `phiMinusPlus_comp_oneTensorD_termIso_inv_single 0` directly
-- (`termEntries 0 = 0 + 1` by `rfl`, so the indexings coincide).
-- blueprint.tex `cup:tate` (proof, negPos corner, RHS term 2 face on right).

/-- **term2 norm-seam RHS composite `φ_{p,0} ≫ (1 ⊗ ∂₀)` on a basis single**
(the `q = -1` boundary crossing of the mixed-range chain identity).

At the boundary `q = -1` the neighbour `(p, q+1) = (p, 0)` uses the *positive*
branch `phiNonneg p 0 : X_p ⟶ X_p ⊗ X_0`, whose back truncation is the single
entry `σ_p` (a tuple `Fin 1 → H`).  Post-composing with the differential on the
*second* factor is here the **norm seam** `X.d 0 (-1) = completeSeam = ε ≫ μ`
(not a positive face sum), so `termIso_d_seam` replaces the back factor with the
`H`-norm sum `∑_{h : H} single (fun _ => h) 1`.  This is the τ-sum source that
matches the LHS and term1 boundary faces in `diagonalφ_chain_plusMinus`.

This is the `q = 0` / seam analogue of `phiNonneg_comp_oneTensorD_termIso_inv_single`.

blueprint.tex `cup:tate` (proof, norm seam `∂₀ = ε ≫ μ`, `q = -1` boundary). -/
lemma phiNonneg_comp_oneTensorDSeam_termIso_inv_single (p : ℕ)
    (σ : Fin (p + 0 + 1) → H) :
    (MonoidalCategory.tensorHom (𝟙 ((X).X (↑p))) ((X).d (0 : ℤ) (-1))).hom
        ((phiNonneg k H p 0).hom
          ((termIso k H (↑(p + 0))).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ((termIso k H (↑p)).inv.hom
            (MonoidAlgebra.single (phiNonnegBasis (H := H) p 0 σ).1 (1 : k)))
          ⊗ₜ[k] ((termIso k H (-1 : ℤ)).inv.hom
            (∑ h : H, MonoidAlgebra.single (fun _ : Fin 1 => h) (1 : k))) := by
  rw [phiNonneg_hom_termIso_inv_single, Rep.hom_tensorHom,
    Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) rfl ?_
  have hd := termIso_d_seam k H (phiNonnegBasis (H := H) p 0 σ).2 (1 : k)
  have h2 := congrArg (fun x => (termIso k H (-1 : ℤ)).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  exact h2

/-- **Seam composite `φ_{-q,0} ≫ (1 ⊗ ∂)` on a basis single, at the boundary
crossing `q → q+1 = 0`.**  Post-composing the mixed diagonal formula
`phiNegPos 0 q` (the `(p, q+1) = (p, 0)` neighbour of the `p ≤ -2, q = -1` chain
case, which lives in the `phiNegPos` branch with `p = 0` on the positive factor)
with the second-factor **seam** differential `∂ : X_0 ⟶ X_{-1}` computes, on a
domain basis single (through `mixedDomainIso`), as the `t`-sum of the (unchanged)
first factor (through `mixedNegIso`) tensored with the norm element `seamNorm`,
independently of the last-factor tuple.

Here `mixedPosIso k H 0 = termIso k H 0` (defeq), so the positive factor lives at
degree `0` and the seam `X.d 0 (-1)` is exactly the boundary crossing computed by
`termIso_seam_hom_single` (cup-12-1-2-2-1-3-1): it collapses the last factor
tuple to `seamNorm = ∑_d single d 1`, transported into `X_{-1}` through
`(termIso (-1)).inv`.  Combines `phiNegPos_hom_mixedDomainIso_inv_single` with
`termIso_seam_hom_single`.  Consumed by the assembly cup-12-1-2-2-6-3.

blueprint.tex `cup:tate` (proof, seam; negative degree formula). -/
lemma phiNegPos_comp_oneTensorSeam_mixedDomainIso_inv_single (q : ℕ) [NeZero q]
    (σ : Fin q → H) :
    (MonoidalCategory.tensorHom (𝟙 ((X).X (-(0 : ℤ) - (q : ℤ)))) ((X).d (0 : ℤ) (-1))).hom
        ((phiNegPos k H 0 q).hom
          ((mixedDomainIso k H q).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ∑ t : Fin 0 → H,
          ((mixedNegIso k H 0 q).inv.hom
              (MonoidAlgebra.single
                (fun i => Fin.append σ t (finCongr (Nat.add_comm 0 q) i)) (1 : k)))
            ⊗ₜ[k] ((termIso k H (-1)).inv.hom (seamNorm k H)) := by
  rw [phiNegPos_hom_mixedDomainIso_inv_single, map_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) rfl ?_
  -- Second factor: the seam `X.d 0 (-1)` on the `mixedPosIso 0 = termIso 0` factor.
  have hd := termIso_seam_hom_single k H (Fin.snoc (fun j : Fin 0 => t j.rev) (sigmaLast q σ))
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
  have h2 := congrArg (fun x => (termIso k H (-1)).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  exact h2


/-- **Abstract-degree RHS term-1 (norm-seam) composite for the `phiNonneg 0 Q`
boundary.**  Strips the leading degree-relabel `eqToHom` and the
`reindexDiag`/`eqToHom` frame off `(X.d B' (-1) ⊗ 𝟙) ∘ reindexDiag(phiNonneg 0 Q)`
on a basis single, and reduces (via `subst`, then
`phiNonneg_hom_termIso_inv_single` + `termIso_d_seam`) to the Alexander–Whitney
norm-seam term1: the `H`-norm sum on the single-entry front block through
`termIso (-1)`, tensored with the unchanged front-truncation back block
`(phiNonnegBasis 0 Q _).2` through `termIso Q`.  This is the abstract
(subst-friendly) reproduction of
`phiNonneg_comp_seamTensorOne_termIso_inv_single`
(CFT/Cup/DiagonalMinusPlusBoundary.lean, downstream), sidestepping the
`termEntries` transparency obstruction that blocks a concrete-degree `rw`.

blueprint.tex `cup:tate` (proof, mixed degree formula, `p = -1` boundary, term1 leg). -/
lemma reindexDiag_phiNonneg_seamTensorOne_termIso_inv_single (Q : ℕ)
    (A' B' C' D' : ℤ)
    (hA : A' = ((0 + Q : ℕ) : ℤ)) (hB : (0 : ℤ) = B') (hC : (Q : ℤ) = C')
    (hD : D' = A') (c : Fin (termEntries D') → H) :
    (MonoidalCategory.tensorHom ((X).d B' (-1)) (𝟙 ((X).X C'))).hom
        ((reindexDiag k H hA hB hC (phiNonneg k H 0 Q)).hom
          ((eqToHom (congrArg (completeStandardComplex k H).X hD)).hom
            ((termIso k H D').inv.hom (MonoidAlgebra.single c (1 : k)))))
      = (MonoidalCategory.tensorHom (eqToHom (rfl : (X).X (-1) = (X).X (-1)))
            (eqToHom (congrArg (completeStandardComplex k H).X hC))).hom
          (((termIso k H (-(1 : ℤ))).inv.hom
              (Finset.univ.sum fun h : H => MonoidAlgebra.single (fun _ : Fin 1 => h) (1 : k)))
            ⊗ₜ[k] ((termIso k H (Q : ℤ)).inv.hom
              (MonoidAlgebra.single
                (phiNonnegBasis (H := H) 0 Q
                  (fun i : Fin (termEntries ((0 + Q : ℕ) : ℤ)) =>
                    c (Fin.cast (by rw [hD, hA]) i))).2 (1 : k)))) := by
  subst hB hC hA hD
  simp only [reindexDiag, eqToHom_refl, Category.id_comp, Category.comp_id,
    Fin.cast_refl, id_eq, MonoidalCategory.id_tensorHom_id,
    Rep.hom_id, Representation.IntertwiningMap.id_apply]
  rw [phiNonneg_hom_termIso_inv_single k H 0 Q c, Rep.hom_tensorHom,
    Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ rfl
  exact termIso_d_seam_inv k H ((0 : ℕ) : ℤ) (by norm_num) _ (1 : k)

/-- **Bundled `negPos` corner term-1 transport (`(p+1,q) = (0,0)` positive
neighbour).**  The RHS first summand of the `p = -1, q = 0` corner of
`diagonalφ_chain_negPos` (`cup-12-1-2-6-3`), read off the goal state after the
leg-distribution simp, is
`(X.d (-1+1) (-1) ⊗ 𝟙 X_0) ∘ reindexDiag(phiNonneg (-1+1).toNat (Int.toNat 0)) ∘ eqToHom`
applied to `(termIso (-1+0+1)).inv (single c 1)`.  This lemma collapses that whole
`reindexDiag`/`eqToHom` frame (all reindexing eqs `rfl` at the corner, the domain
`eqToHom` `termIso (-1+0+1)` vs `termIso 0` degree cast, the `toNat`/numeral
literals) down to the clean RHS of
`phiNonneg00_comp_seamTensorOne_termIso_inv_single_corner k H c`.

Specialises `reindexDiag_phiNonneg_seamTensorOne_termIso_inv_single` at `Q = 0`
(the `phiNonneg 0 0` corner) and discharges the residual identity-defeq codomain
`eqToHom` factors and the identity `Fin.cast` on the back block.  Placed here in
`Diagonal.lean` (not `DiagonalSeamSubstrate.lean`, which is deliberately upstream
of `reindexDiag`/`diagonalφ`) to avoid an import cycle; it is consumed by the
`negPos` corner term-1 refold in `DiagonalChain.lean` (`cup-12-1-2-6-3-7`).

blueprint.tex `cup:tate` (proof, negPos corner, term1 phiNonneg seam transport). -/
lemma reindexDiag_phiNonneg00_comp_seamTensorOne_termIso_inv_single_corner
    (c : Fin (termEntries (0 : ℤ)) → H) :
    (MonoidalCategory.tensorHom ((X).d (-1 + 1) (-1)) (𝟙 ((X).X (0 : ℤ)))).hom
        ((reindexDiag k H
            (show (-1 + 1 : ℤ) + 0
              = (((-1 + 1 : ℤ).toNat + Int.toNat (0 : ℤ) : ℕ) : ℤ) by norm_num)
            (show (((-1 + 1 : ℤ).toNat : ℕ) : ℤ) = -1 + 1 by norm_num)
            (show ((Int.toNat (0 : ℤ) : ℕ) : ℤ) = 0 by norm_num)
            (phiNonneg k H (-1 + 1 : ℤ).toNat (Int.toNat (0 : ℤ)))).hom
          ((eqToHom (show (X).X (-1 + 0 + 1) = (X).X ((-1 + 1 : ℤ) + 0) by norm_num)).hom
            ((termIso k H (-1 + 0 + 1)).inv.hom (MonoidAlgebra.single c (1 : k)))))
      = ((termIso k H (-1 : ℤ)).inv.hom
            (∑ h : H, MonoidAlgebra.single (fun _ : Fin 1 => h) (1 : k)))
          ⊗ₜ[k] ((termIso k H (0 : ℤ)).inv.hom
            (MonoidAlgebra.single (phiNonnegBasis (H := H) 0 0 c).2 (1 : k))) := by
  -- Step 1: the LHS is defeq (numeral/`toNat` reduction, proof-irrelevant frame
  -- eqs, identity `Fin.cast` on the domain tuple) to the general `phiNonneg 0 0`
  -- seam leg, whose transport is
  -- `reindexDiag_phiNonneg_seamTensorOne_termIso_inv_single` at `Q = 0`.
  have h := reindexDiag_phiNonneg_seamTensorOne_termIso_inv_single k H 0
      ((-1 + 1 : ℤ) + 0) (-1 + 1 : ℤ) (0 : ℤ) (-1 + 0 + 1 : ℤ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun i : Fin (termEntries (-1 + 0 + 1 : ℤ)) =>
        c (Fin.cast (by norm_num) i))
  refine h.trans ?_
  -- Step 2: collapse the residual identity-defeq codomain `eqToHom` factors
  -- (both `rfl` at the corner) and the identity `Fin.cast` on the back block;
  -- everything is defeq so `rfl` closes it.
  rfl

end Assembly

end groupCohomology
