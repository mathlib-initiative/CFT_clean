/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalBasis


/-!
# Mixed diagonal formulas `φ_{p+q,-q}` and `φ_{-q,p+q}` (`cup:tate`)

blueprint.tex `\label{cup:tate}` (proof, the `p≥0, q≥1` second block,
lines ~2045–2049).

For `p : ℕ` (`p ≥ 0`) and `q : ℕ` (`q ≥ 1`), both mixed diagonal homomorphisms
have common domain `X_p` (since `(p+q) + (-q) = p` and `(-q) + (p+q) = p`) and
are the norm-type sums over `τ₁,…,τ_q ∈ H`:

* `φ_{p+q,-q}(σ₀,…,σ_p)
    = Σ_{τ₁,…,τ_q} (σ₀,…,σ_p,τ₁,…,τ_q) ⊗ (τ_q,…,τ₁)`,
* `φ_{-q,p+q}(σ₀,…,σ_p)
    = Σ_{τ₁,…,τ_q} (τ₁,…,τ_q) ⊗ (τ_q,…,τ₁,σ₀,…,σ_p)`.

Both are assembled through the `cup-12-1-1-1` infrastructure (`termIso`,
`ofMulActionTensorIso`, `freeHom`) in `groupCohomology.DiagonalBasis`.

## Main declarations

* `groupCohomology.phiPlusMinus` — `φ_{p+q,-q} : X_p ⟶ X_{p+q} ⊗ X_{-q}`.
* `groupCohomology.phiMinusPlus` — `φ_{-q,p+q} : X_p ⟶ X_{-q} ⊗ X_{p+q}`.

The `H`-equivariance of the underlying basis-tuple maps is a manifest
left-multiplication computation (reindexing the `τ`-sum by `τ ↦ h • τ`); it is
deferred to `cup-12-1-1-5-1`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace groupCohomology

universe u

-- Route P (p15-finite-refactor-2): hypothesis binder [Fintype _] -> [Finite _];
-- enumerations required by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/DiagonalBasis.lean` does.

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [hfinH : Finite H] [DecidableEq H]

include hfinH in
noncomputable local instance fintypeOfFinitePlusMinus : Fintype H := Fintype.ofFinite H

open TateCohomology

local notation3 "X" => completeStandardComplex k H

section MixedNorm

variable {k H}
variable (p q : ℕ)

/-- Arity bookkeeping for the `(p+q)`-degree factor: `termEntries (↑p + ↑q)`
equals `(p+1) + q` (the tuple `(σ₀,…,σ_p,τ₁,…,τ_q)`). -/
lemma termEntries_add_left_arity :
    termEntries ((p : ℤ) + q) = (p + 1) + q := by
  rw [← Nat.cast_add, termEntries_ofNat]; omega

/-- Arity bookkeeping for the `(p+q)`-degree factor written with the `τ`-block
first: `termEntries (↑p + ↑q)` equals `q + (p+1)` (the tuple
`(τ_q,…,τ₁,σ₀,…,σ_p)`). -/
lemma termEntries_add_right_arity :
    termEntries ((p : ℤ) + q) = q + (p + 1) := by
  rw [← Nat.cast_add, termEntries_ofNat]; omega

/-- Arity bookkeeping for the `(-q)`-degree factor: `termEntries (-↑q) = q`
for `q ≥ 1` (the `τ`-block has `q` entries in negative degree). -/
lemma termEntries_neg_arity (hq : 1 ≤ q) :
    termEntries (-(q : ℤ)) = q := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  simp only [Nat.zero_add]
  rw [show (-((q + 1 : ℕ) : ℤ)) = Int.negSucc q by rw [Int.negSucc_eq]; push_cast; ring,
    termEntries_negSucc]

variable (hq : 1 ≤ q)

omit [CommRing k] [Finite H] [DecidableEq H] hq in
/-- Pointwise: the diagonal left-multiplication `H`-action commutes with
`Fin.append` of tuples. -/
private lemma append_smul_apply {m n : ℕ} (h : H) (a : Fin m → H) (b : Fin n → H)
    (j : Fin (m + n)) :
    Fin.append (h • a) (h • b) j = h • Fin.append a b j := by
  refine Fin.addCases ?_ ?_ j <;> intro i <;>
    simp only [Fin.append_left, Fin.append_right, Pi.smul_apply]

/-- The basis-tuple map underlying `φ_{p+q,-q}`:
`(σ₀,…,σ_p) ↦ Σ_{τ} (σ₀,…,σ_p,τ₁,…,τ_q) ⊗ (τ_q,…,τ₁)`, valued in the permutation
module `k[(Fin (termEntries (↑p+↑q)) → H) × (Fin (termEntries (-↑q)) → H)]`.

blueprint.tex `cup:tate` (proof, `φ_{p+q,-q}`, lines ~2045–2047). -/
@[implicit_reducible]
noncomputable def phiPlusMinusFun (σ : Fin (termEntries (p : ℤ)) → H) :
    Rep.ofMulAction k H
      ((Fin (termEntries ((p : ℤ) + q)) → H) × (Fin (termEntries (-(q : ℤ))) → H)) :=
  ∑ τ : Fin q → H,
    MonoidAlgebra.single
      ( (fun i => Fin.append σ τ (finCongr (termEntries_add_left_arity p q) i)),
        (fun i => τ (Fin.rev (finCongr (termEntries_neg_arity q hq) i))) )
      (1 : k)

omit [DecidableEq H] in
/-- `H`-equivariance of `phiPlusMinusFun` (manifest left-multiplication;
reindex the `τ`-sum by `τ ↦ h • τ`). -/
lemma phiPlusMinusFun_equiv (σ : Fin (termEntries (p : ℤ)) → H) (h : H) :
    phiPlusMinusFun p q hq (h • σ)
      = (Rep.ofMulAction k H
          ((Fin (termEntries ((p : ℤ) + q)) → H) ×
            (Fin (termEntries (-(q : ℤ))) → H))).ρ h (phiPlusMinusFun p q hq σ) := by
  -- `h` acts diagonally on every entry; reindex the `τ`-sum by `τ ↦ h⁻¹ • τ`.
  rw [phiPlusMinusFun, phiPlusMinusFun, map_sum]
  refine Fintype.sum_bijective (fun τ : Fin q → H => h⁻¹ • τ)
    (MulAction.bijective h⁻¹) _ _ (fun τ => ?_)
  rw [Representation.ofMulAction_single]
  congr 1
  refine Prod.ext ?_ ?_
  · funext i
    simp only [Prod.smul_fst, Pi.smul_apply]
    -- BUMP (A.1): `rw [← append_smul_apply]` no longer fires (`termEntries ↑p` vs `p + 1`
    -- in the index type at `implicit` transparency); chain the equality as a term.
    refine Eq.trans ?_ (append_smul_apply h σ (h⁻¹ • τ) _)
    rw [smul_inv_smul]
  · funext i
    simp only [Prod.smul_snd, Pi.smul_apply, smul_inv_smul]

/-- The basis-tuple map underlying `φ_{-q,p+q}`:
`(σ₀,…,σ_p) ↦ Σ_{τ} (τ₁,…,τ_q) ⊗ (τ_q,…,τ₁,σ₀,…,σ_p)`, valued in the permutation
module `k[(Fin (termEntries (-↑q)) → H) × (Fin (termEntries (↑p+↑q)) → H)]`.

blueprint.tex `cup:tate` (proof, `φ_{-q,p+q}`, lines ~2048–2049). -/
noncomputable def phiMinusPlusFun (σ : Fin (termEntries (p : ℤ)) → H) :
    Rep.ofMulAction k H
      ((Fin (termEntries (-(q : ℤ))) → H) × (Fin (termEntries ((p : ℤ) + q)) → H)) :=
  ∑ τ : Fin q → H,
    MonoidAlgebra.single
      ( (fun i => τ (finCongr (termEntries_neg_arity q hq) i)),
        (fun i => Fin.append (fun j => τ (Fin.rev j)) σ
          (finCongr (termEntries_add_right_arity p q) i)) )
      (1 : k)

omit [DecidableEq H] in
/-- `H`-equivariance of `phiMinusPlusFun` (manifest left-multiplication;
reindex the `τ`-sum by `τ ↦ h • τ`). -/
lemma phiMinusPlusFun_equiv (σ : Fin (termEntries (p : ℤ)) → H) (h : H) :
    phiMinusPlusFun p q hq (h • σ)
      = (Rep.ofMulAction k H
          ((Fin (termEntries (-(q : ℤ))) → H) ×
            (Fin (termEntries ((p : ℤ) + q)) → H))).ρ h (phiMinusPlusFun p q hq σ) := by
  -- `h` acts diagonally on every entry; reindex the `τ`-sum by `τ ↦ h⁻¹ • τ`.
  rw [phiMinusPlusFun, phiMinusPlusFun, map_sum]
  refine Fintype.sum_bijective (fun τ : Fin q → H => h⁻¹ • τ)
    (MulAction.bijective h⁻¹) _ _ (fun τ => ?_)
  rw [Representation.ofMulAction_single]
  congr 1
  refine Prod.ext ?_ ?_
  · funext i
    simp only [Prod.smul_fst, Pi.smul_apply, smul_inv_smul]
  · funext i
    rw [Prod.smul_snd]
    have hA : (h • fun j : Fin q => (h⁻¹ • τ) (Fin.rev j))
        = (fun j : Fin q => τ (Fin.rev j)) := by
      funext j; simp only [Pi.smul_apply, smul_inv_smul]
    -- BUMP (A.1): as above, `rw [← append_smul_apply]` no longer fires.
    rw [Pi.smul_apply]
    refine Eq.trans ?_ (append_smul_apply h (fun j : Fin q => (h⁻¹ • τ) (Fin.rev j)) σ _)
    rw [hA]

variable (k H)

/-- **Mixed diagonal formula `φ_{p+q,-q}`** (`p ≥ 0`, `q ≥ 1`):
the `H`-module homomorphism `X_p ⟶ X_{p+q} ⊗ X_{-q}` given on basis tuples by
`(σ₀,…,σ_p) ↦ Σ_{τ₁,…,τ_q} (σ₀,…,σ_p,τ₁,…,τ_q) ⊗ (τ_q,…,τ₁)`.

Built by transporting `phiPlusMinusFun` through `termIso` (domain) and the
tensor-of-permutation-modules identification `ofMulActionTensorIso ≫ termIso`
(codomain).

blueprint.tex `cup:tate` (proof, `φ_{p+q,-q}`, lines ~2045–2047). -/
@[implicit_reducible]
noncomputable def phiPlusMinus :
    (X).X (p : ℤ) ⟶ (X).X ((p : ℤ) + q) ⊗ (X).X (-(q : ℤ)) :=
  (termIso k H (p : ℤ)).hom
    ≫ freeHom (k := k) (phiPlusMinusFun p q hq) (fun h s => phiPlusMinusFun_equiv p q hq s h)
    ≫ ((tensorIso (termIso k H ((p : ℤ) + q)) (termIso k H (-(q : ℤ)))
        ≪≫ ofMulActionTensorIso (k := k) (H := H)
            (Fin (termEntries ((p : ℤ) + q)) → H) (Fin (termEntries (-(q : ℤ))) → H))).inv

/-- **Mixed diagonal formula `φ_{-q,p+q}`** (`p ≥ 0`, `q ≥ 1`):
the `H`-module homomorphism `X_p ⟶ X_{-q} ⊗ X_{p+q}` given on basis tuples by
`(σ₀,…,σ_p) ↦ Σ_{τ₁,…,τ_q} (τ₁,…,τ_q) ⊗ (τ_q,…,τ₁,σ₀,…,σ_p)`.

Built by transporting `phiMinusPlusFun` through `termIso` (domain) and the
tensor-of-permutation-modules identification `ofMulActionTensorIso ≫ termIso`
(codomain).

blueprint.tex `cup:tate` (proof, `φ_{-q,p+q}`, lines ~2048–2049). -/
@[implicit_reducible]
noncomputable def phiMinusPlus :
    (X).X (p : ℤ) ⟶ (X).X (-(q : ℤ)) ⊗ (X).X ((p : ℤ) + q) :=
  (termIso k H (p : ℤ)).hom
    ≫ freeHom (k := k) (phiMinusPlusFun p q hq) (fun h s => phiMinusPlusFun_equiv p q hq s h)
    ≫ ((tensorIso (termIso k H (-(q : ℤ))) (termIso k H ((p : ℤ) + q))
        ≪≫ ofMulActionTensorIso (k := k) (H := H)
            (Fin (termEntries (-(q : ℤ))) → H) (Fin (termEntries ((p : ℤ) + q)) → H))).inv

end MixedNorm

end groupCohomology
