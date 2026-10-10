/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Diagonal

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferential

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferentialNeg


/-!
# LHS face-sum basis action for the `phiPlusMinus` chain identity (`cup:tate`)

blueprint.tex `\label{cup:tate}` (proof, mixed degree formula, LHS face sum).

Shared substrate for the mixed-range (`0 ≤ p`, `q ≤ -1`, `0 ≤ p+q`) chain-identity
leaves `diagonalφ_chain_plusMinus` in `CFT/Cup/Diagonal.lean`: the interior
sibling `cup-12-1-2-3-1`, the `q = -1` boundary `cup-12-1-2-3-2`, and the
positive base `cup-12-1-2-1-1`.  All three must expand, on a permutation-module
basis single tuple, the left-hand side of `eq:cup-diag-chain`

    `X.d (p+q+1) (p+q) ≫ (phiPlusMinus …)`.

This file factors out that expansion, mirroring the `phiPosNeg` composite
lemmas of `groupCohomology.DiagonalComposite`.

## Main declarations

* `groupCohomology.plusMinusFront` / `groupCohomology.plusMinusBack` — the two glued basis
  tuples appearing in `phiPlusMinusFun`: the front block
  `(σ₀,…,σ_p,τ₁,…,τ_q)` and the reversed back block `(τ_q,…,τ₁)`.

* `groupCohomology.phiPlusMinus_hom_termIso_inv_single` — the **core transport**:
  evaluates `phiPlusMinus k H p q` on a domain basis single tuple `σ`
  (transported through `termIso`) as the explicit `τ`-sum of tensors of
  transported factor singles.

* `groupCohomology.d_comp_phiPlusMinus_termIso_inv_single` — the **LHS face-sum action**:
  precomposing the positive-half differential `X.d (a+1) a` onto
  `phiPlusMinus a q`, evaluated on a basis single tuple `single c r`, is the
  Alexander–Whitney positive face sum (`termIso_d_ofNat`) of the core transport
  over the faces `c ∘ i.succAbove`.

## Reuse

`cup:tate` is a `build` node.  These lemmas are thin transports over
`phiPlusMinus`/`phiPlusMinusFun` (`groupCohomology.DiagonalPlusMinus`), the tensor
identification `ofMulActionTensorIso`, and the positive-half differential
formula `termIso_d_ofNat` (`groupCohomology.DiagonalDifferential`).
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace groupCohomology

universe u

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [Finite H] [DecidableEq H]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/Diagonal.lean` does.
noncomputable local instance fintypeOfFiniteChainPlusMinus : Fintype H := Fintype.ofFinite H

open TateCohomology

local notation3 "X" => completeStandardComplex k H

variable {k H}

/-- The front block `(σ₀,…,σ_p,τ₁,…,τ_q)` of the `phiPlusMinus` `τ`-sum, indexed
by `Fin (termEntries (↑p+↑q))`.  This is the first component of the basis pair in
`phiPlusMinusFun`. -/
@[implicit_reducible]
def plusMinusFront (p q : ℕ) (σ : Fin (termEntries (p : ℤ)) → H) (τ : Fin q → H) :
    Fin (termEntries ((p : ℤ) + q)) → H :=
  fun i => Fin.append σ τ (finCongr (termEntries_add_left_arity p q) i)

/-- The reversed back block `(τ_q,…,τ₁)` of the `phiPlusMinus` `τ`-sum, indexed
by `Fin (termEntries (-↑q))`.  This is the second component of the basis pair in
`phiPlusMinusFun`. -/
@[implicit_reducible]
def plusMinusBack (q : ℕ) (hq : 1 ≤ q) (τ : Fin q → H) :
    Fin (termEntries (-(q : ℤ))) → H :=
  fun i => τ (Fin.rev (finCongr (termEntries_neg_arity q hq) i))

variable (k)

/-- **Core transport of `phiPlusMinus` on a domain basis single tuple.**

Evaluating the mixed diagonal family `φ_{p+q,-q}` (`p ≥ 0`, `q ≥ 1`) on the basis
single `single σ r` of the domain permutation module `k[H^{p+1}]` — transported
into `X_p` via `termIso` — yields the explicit `τ`-sum

`Σ_{τ : H^q} (σ₀,…,σ_p,τ₁,…,τ_q) ⊗ (τ_q,…,τ₁)`,

with the front block transported into `X_{p+q}` and the reversed back block
transported into `X_{-q}` through `termIso`.  This is the manifest unfolding of
`phiPlusMinus = termIso.hom ≫ freeHom (phiPlusMinusFun) ≫ (tensorIso termIso
termIso ≪≫ ofMulActionTensorIso).inv`, distributing over the `τ`-sum.

blueprint.tex `cup:tate` (proof, `φ_{p+q,-q}` formula, lines ~2045–2047). -/
theorem phiPlusMinus_hom_termIso_inv_single (p q : ℕ) (hq : 1 ≤ q)
    (σ : Fin (termEntries (p : ℤ)) → H) (r : k) :
    (phiPlusMinus k H p q hq).hom ((termIso k H (p : ℤ)).inv.hom (MonoidAlgebra.single σ r))
      = ∑ τ : Fin q → H,
          ((termIso k H ((p : ℤ) + q)).inv.hom
              (MonoidAlgebra.single (plusMinusFront p q σ τ) r))
            ⊗ₜ[k] ((termIso k H (-(q : ℤ))).inv.hom
              (MonoidAlgebra.single (plusMinusBack q hq τ) (1 : k))) := by
  simp only [phiPlusMinus, Iso.trans_inv, tensorIso_inv, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  rw [Rep.hom_inv_apply, freeHom_hom_single, phiPlusMinusFun]
  rw [map_smul, map_smul, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [ofMulActionTensorIso_inv_single, Rep.hom_tensorHom,
    Representation.IntertwiningMap.tensor_apply]
  rw [show (MonoidAlgebra.single (plusMinusFront p q σ τ) r)
        = r • MonoidAlgebra.single (plusMinusFront p q σ τ) (1 : k)
      by rw [MonoidAlgebra.smul_single', mul_one]]
  rw [map_smul, TensorProduct.smul_tmul']
  rfl

/-- **LHS face-sum basis action of the `phiPlusMinus` chain identity.**

Precomposing the positive-half differential `X.d (a+1) a` (domain degree
`a = p + q ≥ 0`) onto the mixed diagonal family `phiPlusMinus a q`, evaluated on a
domain basis single tuple `single c r`, is the Alexander–Whitney positive face
sum (`termIso_d_ofNat`) of the core transport
`phiPlusMinus_hom_termIso_inv_single` applied to the faces `c ∘ i.succAbove`.

blueprint.tex `cup:tate` (proof, mixed degree formula, LHS face sum). -/
theorem d_comp_phiPlusMinus_termIso_inv_single (a q : ℕ) (hq : 1 ≤ q)
    (c : Fin (a + 1 + 1) → H) (r : k) :
    (phiPlusMinus k H a q hq).hom
        (((X).d ((a : ℤ) + 1) (a : ℤ)).hom
          ((termIso k H ((a : ℤ) + 1)).inv.hom (MonoidAlgebra.single c r)))
      = ∑ i : Fin (a + 1 + 1), ∑ τ : Fin q → H,
          ((termIso k H ((a : ℤ) + q)).inv.hom
              (MonoidAlgebra.single (plusMinusFront a q (c ∘ i.succAbove) τ)
                (r * (-1 : k) ^ (i : ℕ))))
            ⊗ₜ[k] ((termIso k H (-(q : ℤ))).inv.hom
              (MonoidAlgebra.single (plusMinusBack q hq τ) (1 : k))) := by
  have hd := termIso_d_ofNat k H a c r
  have h2 := congrArg (fun x => (termIso k H (a : ℤ)).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  rw [h2]
  have hsum : (phiPlusMinus k H a q hq).hom
        ((termIso k H (a : ℤ)).inv.hom
          (∑ i : Fin (a + 1 + 1), MonoidAlgebra.single (c ∘ i.succAbove) (r * (-1 : k) ^ (i : ℕ))))
      = ∑ i : Fin (a + 1 + 1), (phiPlusMinus k H a q hq).hom
          ((termIso k H (a : ℤ)).inv.hom
            (MonoidAlgebra.single (c ∘ i.succAbove) (r * (-1 : k) ^ (i : ℕ)))) := by
    rw [map_sum, map_sum]
  refine hsum.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  exact phiPlusMinus_hom_termIso_inv_single k a q hq (c ∘ i.succAbove) (r * (-1 : k) ^ (i : ℕ))

/-- **term1 basis action** (boundary case `q = 1`): post-composing the mixed
diagonal formula `φ_{P+1,-1}` with the differential `∂ ⊗ 1` on the *first* tensor
factor.  Applying `phiPlusMinus` first (a `τ`-sum over `τ : Fin 1 → H`) and then
letting `X.d (P+1) P ⊗ 𝟙` act on the LEFT factor via `termIso_conj_d_single`,
the result is the `τ`-sum of the alternating face-drop sum of the front block
`plusMinusFront P 1 σ τ` tensored with the (unchanged) reversed back block
`plusMinusBack 1 τ`.

Reusable first right-hand term of the mixed-range chain identity
`eq:cup-diag-chain` on a permutation-module basis tuple.  Consumes the general
core transport `phiPlusMinus_hom_termIso_inv_single` (specialized to `q = 1`,
`r = 1`) rather than re-deriving it.

blueprint.tex `cup:tate` (proof, mixed degree formula, term1). -/
lemma phiPlusMinus_one_comp_dTensorOne_termIso_inv_single (P : ℕ)
    (σ : Fin (termEntries (P : ℤ)) → H) :
    (MonoidalCategory.tensorHom ((X).d ((↑P : ℤ) + ↑(1 : ℕ)) (↑P))
        (𝟙 ((X).X (-(↑(1 : ℕ) : ℤ))))).hom
        ((phiPlusMinus k H P 1 le_rfl).hom
          ((termIso k H (↑P)).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ∑ τ : Fin 1 → H,
          ((termIso k H (↑P)).inv.hom
              (∑ i : Fin (P + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
                MonoidAlgebra.single (faceDrop (H := H) i (plusMinusFront P 1 σ τ))
                  (1 : k)))
            ⊗ₜ[k] ((termIso k H (-(↑(1 : ℕ) : ℤ))).inv.hom
              (MonoidAlgebra.single (plusMinusBack 1 le_rfl τ) (1 : k))) := by
  rw [phiPlusMinus_hom_termIso_inv_single k P 1 le_rfl σ (1 : k), map_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ ?_
  · -- The differential acts on the LEFT factor via `termIso_conj_d_single`
    -- (the degree `↑P + ↑1` is defeq to `↑(P+1)`, and `termEntries (↑P+↑1)` to `P+1+1`).
    have hd := termIso_conj_d_single k H P (plusMinusFront P 1 σ τ)
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
    have h2 := congrArg (fun x => (termIso k H (↑P)).inv.hom x) hd
    rw [Rep.inv_hom_apply] at h2
    exact h2
  · -- `𝟙` leaves the RIGHT factor unchanged.
    rfl

/-- **term1 basis action, general back arity `q = S+1`**: post-composing the mixed
diagonal formula `φ_{P+q,-q}` with the differential `∂ ⊗ 1` on the *front*
(non-negative degree) tensor factor `X_{P+q}` (feeding out into `X_{P+q-1}`).

Applying `phiPlusMinus` first (a `τ`-sum over `τ : Fin (S+1) → H`) and then letting
`X.d (P+q) (P+q-1) ⊗ 𝟙` act on the LEFT factor via `termIso_conj_d_single`, the
result is the `τ`-sum of the alternating simplicial face-drop sum of the front
block `plusMinusFront P (S+1) σ τ` tensored with the (unchanged) reversed back
block `plusMinusBack (S+1) τ`.

Generalises `phiPlusMinus_one_comp_dTensorOne_termIso_inv_single` (the `q = 1`
case) to arbitrary back arity `q = S + 1 ≥ 1`.  The front degree
`(↑P) + ↑(S+1)` is defeq to `↑(P+S+1)`, and `termEntries ((↑P)+↑(S+1))` to
`P+S+2`, so the front block is the `Fin (P+S+2)` tuple consumed by
`termIso_conj_d_single k H (P+S)`.  The differential lands the front factor in
degree `↑(P+S)`.

Reusable first right-hand term of the mixed-range chain identity
`eq:cup-diag-chain` on a permutation-module basis tuple (posNeg chain case B,
where the `(p+1,q)` neighbour crosses to the `phiPlusMinus` branch).  Consumes
the general core transport `phiPlusMinus_hom_termIso_inv_single` (specialized to
`r = 1`) rather than re-deriving it.

blueprint.tex `cup:tate` (proof, mixed degree formula, term1). -/
lemma phiPlusMinus_comp_dTensorOne_termIso_inv_single (P S : ℕ)
    (σ : Fin (termEntries (P : ℤ)) → H) :
    (MonoidalCategory.tensorHom ((X).d ((↑P : ℤ) + ↑(S + 1)) (↑(P + S)))
        (𝟙 ((X).X (-(↑(S + 1) : ℤ))))).hom
        ((phiPlusMinus k H P (S + 1) (Nat.le_add_left 1 S)).hom
          ((termIso k H (↑P)).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ∑ τ : Fin (S + 1) → H,
          ((termIso k H (↑(P + S))).inv.hom
              (∑ i : Fin (P + S + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
                MonoidAlgebra.single (faceDrop (H := H) i (plusMinusFront P (S + 1) σ τ))
                  (1 : k)))
            ⊗ₜ[k] ((termIso k H (-(↑(S + 1) : ℤ))).inv.hom
              (MonoidAlgebra.single (plusMinusBack (S + 1) (Nat.le_add_left 1 S) τ) (1 : k))) := by
  rw [phiPlusMinus_hom_termIso_inv_single k P (S + 1) (Nat.le_add_left 1 S) σ (1 : k), map_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ rfl
  -- The differential acts on the LEFT (non-negative degree) factor via
  -- `termIso_conj_d_single` (positive-degree simplicial face sum).
  have hd := termIso_conj_d_single k H (P + S) (plusMinusFront P (S + 1) σ τ)
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
  have h2 := congrArg (fun x => (termIso k H (↑(P + S))).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  exact h2

/-- **term2 basis action, general back arity `q = R+1`**: post-composing the mixed
diagonal formula `φ_{P+q,-q}` with the differential `1 ⊗ ∂` on the *back*
(strictly negative degree) tensor factor `X_{-q}` (feeding out into `X_{-q-1}`).

Applying `phiPlusMinus` first (a `τ`-sum over `τ : Fin (R+1) → H`) and then letting
`𝟙 ⊗ X.d (-q) (-q-1)` act on the RIGHT factor via
`termIso_conj_d_negSucc_single`, the result is the `τ`-sum of the (unchanged)
front block `plusMinusFront P (R+1) σ τ` tensored with the alternating co-face
insertion sum of the reversed back block `plusMinusBack (R+1) τ`.  The back
factor sits at degree `-q = Int.negSucc R ≤ -1`, so the differential is the
negative-degree co-face insertion sum (never the norm seam, which only issues
from degree `0`).

This is the `phiPlusMinus` back-factor analogue of
`phiPosNeg_comp_oneTensorD_mixedIso_inv_single`
(`CFT/Cup/DiagonalComposite.lean`), mirroring the `φneg`/negative co-face
structure via `termIso` at `Int.negSucc`.  Reusable second right-hand term of the
mixed-range chain identity `eq:cup-diag-chain` on a permutation-module basis
tuple (posNeg chain case B, where the `(p,q+1)` neighbour is `phiPlusMinus`).

blueprint.tex `cup:tate` (proof, mixed degree formula, term2). -/
lemma phiPlusMinus_comp_oneTensorD_termIso_inv_single (P R : ℕ)
    (σ : Fin (termEntries (P : ℤ)) → H) :
    (MonoidalCategory.tensorHom (𝟙 ((X).X ((↑P : ℤ) + ↑(R + 1))))
        ((X).d (-(↑(R + 1) : ℤ)) (-(↑(R + 2) : ℤ)))).hom
        ((phiPlusMinus k H P (R + 1) (Nat.le_add_left 1 R)).hom
          ((termIso k H (↑P)).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ∑ τ : Fin (R + 1) → H,
          ((termIso k H ((↑P : ℤ) + ↑(R + 1))).inv.hom
              (MonoidAlgebra.single (plusMinusFront P (R + 1) σ τ) (1 : k)))
            ⊗ₜ[k] ((termIso k H (-(↑(R + 2) : ℤ))).inv.hom
              (∑ pos : Fin (R + 1 + 1), ∑ ν : H,
                MonoidAlgebra.single
                  (Fin.insertNth pos ν (plusMinusBack (R + 1) (Nat.le_add_left 1 R) τ))
                  ((1 : k) * (-1 : k) ^ (pos : ℕ)))) := by
  rw [phiPlusMinus_hom_termIso_inv_single k P (R + 1) (Nat.le_add_left 1 R) σ (1 : k), map_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) rfl ?_
  -- The differential acts on the RIGHT (strictly negative degree) factor via
  -- `termIso_conj_d_negSucc_single` (co-face insertion sum).  The negative
  -- degrees `-(R+1)`, `-(R+2)` are defeq to `Int.negSucc R`, `Int.negSucc (R+1)`.
  have hd := termIso_conj_d_negSucc_single k H R
    (plusMinusBack (R + 1) (Nat.le_add_left 1 R) τ) (1 : k)
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
  have h2 := congrArg (fun x => (termIso k H (Int.negSucc (R + 1))).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  exact h2

end groupCohomology
