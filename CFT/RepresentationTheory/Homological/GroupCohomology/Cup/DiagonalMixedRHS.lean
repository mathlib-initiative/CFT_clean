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
# Tensor-factor differential normal forms (`cup:tate`, interior mixed chain RHS)

blueprint.tex `\label{cup:tate}` (proof, mixed degree formula, RHS ~lines 2045–2049).

Reusable substrate for the two RHS families of the interior branch (`q ≤ -2`) of
`groupCohomology.diagonalφ_chain_plusMinus`.  Both families apply a
complete-standard-complex differential `X.d` to *one* tensor factor of a
norm-type element of `X_a ⊗ X_b`, then re-identify with the permutation module
`k[(Fin (termEntries a) → H) × (Fin (termEntries b) → H)]`.  This file records the
explicit `k`-linear action on a product basis single tuple, transported through
`termIso ⊗ termIso ≪≫ ofMulActionTensorIso`, in the two configurations:

* `groupCohomology.ofMulActionTensorIso_inv_single_left` /
  `ofMulActionTensorIso_inv_single_right` — the scaled inverse of the tensor
  identification, carrying the scalar on the left/right factor.
* `groupCohomology.termIso_d_negSucc_single` — the negative-half differential
  `X.d (negSucc m) (negSucc (m+1))`, transported through `termIso` and written in
  the *decomposed* `hom`/`inv`-application form (rather than the composed
  `termIso_conj_d_negSucc_single` form), acting on a basis single tuple as the
  dual co-face insertion sum.

Together with `groupCohomology.termIso_d_ofNat` (positive half),
`groupCohomology.ofMulActionTensorIso_hom_single`, `Rep.hom_inv_apply`, and the monoidal
`Representation.IntertwiningMap.tensor_apply`, these compute the explicit
tensor-factor differential normal forms of the two RHS families (see the
hand-off note in `tasks/cup-12-1-2-3-1-2.yaml`): the left-factor differential
gives `∑ i, single (Fin.removeNth i a, b) (r · (-1)ⁱ)` and the right-factor
differential gives `∑ p ∑ τ, single (a, Fin.insertNth p τ b) (r · (-1)^p)`.

These are consumed — after unfolding `phiPlusMinus`/`reindexDiag` on the RHS
neighbours `(p+1,q)` / `(p,q+1)` — by the term-by-term matching
`cup-12-1-2-3-1-3`.

## Reuse

`cup:tate` is a `build` node.  These lemmas are thin transports over
`groupCohomology.termIso_d_ofNat` / `groupCohomology.termIso_conj_d_negSucc_single`,
`groupCohomology.ofMulActionTensorIso_inv_single` /
`groupCohomology.ofMulActionTensorIso_hom_single`, and the monoidal `tensor_apply`
comparison of `Rep`.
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
noncomputable local instance fintypeOfFiniteMixedRHS : Fintype H := Fintype.ofFinite H

open TateCohomology

local notation3 "X" => completeStandardComplex k H

omit [Finite H] [DecidableEq H] in
/-- Scaled inverse of the tensor identification, coefficient carried on the
**left** factor: `single (s,t) r ↦ single s r ⊗ single t 1`. -/
lemma ofMulActionTensorIso_inv_single_left {S T : Type u} [MulAction H S] [MulAction H T]
    (s : S) (t : T) (r : k) :
    (ofMulActionTensorIso k H S T).inv.hom (MonoidAlgebra.single (s, t) r)
      = MonoidAlgebra.single s r ⊗ₜ[k] MonoidAlgebra.single t (1 : k) := by
  have hs : (MonoidAlgebra.single (s, t) r : MonoidAlgebra k (S × T))
      = r • MonoidAlgebra.single (s, t) (1 : k) := by
    rw [MonoidAlgebra.smul_single', mul_one]
  rw [hs, map_smul, ofMulActionTensorIso_inv_single, TensorProduct.smul_tmul',
    MonoidAlgebra.smul_single', mul_one]

omit [Finite H] [DecidableEq H] in
/-- Scaled inverse of the tensor identification, coefficient carried on the
**right** factor: `single (s,t) r ↦ single s 1 ⊗ single t r`. -/
lemma ofMulActionTensorIso_inv_single_right {S T : Type u} [MulAction H S] [MulAction H T]
    (s : S) (t : T) (r : k) :
    (ofMulActionTensorIso k H S T).inv.hom (MonoidAlgebra.single (s, t) r)
      = MonoidAlgebra.single s (1 : k) ⊗ₜ[k] MonoidAlgebra.single t r := by
  have hs : (MonoidAlgebra.single (s, t) r : MonoidAlgebra k (S × T))
      = r • MonoidAlgebra.single (s, t) (1 : k) := by
    rw [MonoidAlgebra.smul_single', mul_one]
  rw [hs, map_smul, ofMulActionTensorIso_inv_single, ← TensorProduct.tmul_smul,
    MonoidAlgebra.smul_single', mul_one]

/-- **Decomposed negative-half differential on basis tuples** (explicit form).
The `termIso`-conjugated negative differential `X.d (negSucc m) (negSucc (m+1))`,
written as separate `hom`/`inv` applications (rather than the composed
`termIso_conj_d_negSucc_single` form), acting on a basis single tuple as the
dual co-face insertion sum. -/
theorem termIso_d_negSucc_single (m : ℕ) (b : Fin (m + 1) → H) (r : k) :
    (termIso k H (Int.negSucc (m + 1))).hom.hom
        (((completeStandardComplex k H).d (Int.negSucc m) (Int.negSucc (m + 1))).hom
          ((termIso k H (Int.negSucc m)).inv.hom (MonoidAlgebra.single b r)))
      = ∑ p : Fin (m + 2), ∑ τ : H,
          MonoidAlgebra.single (Fin.insertNth p τ b) (r * (-1 : k) ^ (p : ℕ)) := by
  have h := termIso_conj_d_negSucc_single k H m b r
  rw [Rep.hom_comp, Rep.hom_comp] at h
  simpa only [Representation.IntertwiningMap.comp_apply] using h

/-- **RHS family 1 tensor-factor normal form** (`cup:tate`, `q ≤ -2`):
`(∂⊗1)`-branch of the interior mixed chain, on a product basis single tuple.

For `a : ℕ` and any right-factor degree `d : ℤ`, apply the positive-half
differential `X.d (a+1) a` to the **left** tensor factor of a norm-type element
of `X_{a+1} ⊗ X_d` (identity on the right factor `X_d`), re-identifying source
and target with the product permutation modules via
`tensorIso (termIso, termIso) ≪≫ ofMulActionTensorIso`.  On a basis single tuple
`single (s, t) r` this equals the positive face sum on the left factor:

  `∑_{i} single (s ∘ i.succAbove, t) (r · (-1)ⁱ)`.

Route (verified in the `cup-12-1-2-3-1-2` hand-off note): descend both codomain
isos to their `k`-linear composites (`Iso.trans_hom/inv`, `tensorIso_hom/inv`,
`Rep.hom_comp`, `Rep.hom_tensorHom`, `comp_apply`, `Rep.hom_id`), carry the
scalar on the left factor (`ofMulActionTensorIso_inv_single_left`), split the
tensor action (`tensor_apply`, `id_apply`), rewrite the positive-half
differential (`termIso_d_ofNat`), collapse the untouched right factor
(`Rep.hom_inv_apply`), and distribute the codomain identification over the face
sum (`TensorProduct.sum_tmul`, `map_sum`, `ofMulActionTensorIso_hom_single`).

The left factor `s` is typed in `termEntries` form (`Fin (termEntries (↑a+1))`,
defeq to `Fin (a+1+1)`) so the composite and the product-basis singles remain
type-correct at `instances` transparency throughout the `simp`/`rw` chain.

blueprint.tex `cup:tate` (proof, mixed degree formula, RHS family 1 ~lines
2045–2049). -/
theorem tensorLeftDiff_single (a : ℕ) (d : ℤ)
    (s : Fin (termEntries ((a : ℤ) + 1)) → H) (t : Fin (termEntries d) → H) (r : k) :
    (tensorIso (termIso k H (a : ℤ)) (termIso k H d)
        ≪≫ ofMulActionTensorIso (k := k) (H := H)
            (Fin (termEntries (a : ℤ)) → H) (Fin (termEntries d) → H)).hom.hom
      ((MonoidalCategory.tensorHom ((completeStandardComplex k H).d ((a : ℤ) + 1) (a : ℤ))
          (𝟙 ((completeStandardComplex k H).X d))).hom
        ((tensorIso (termIso k H ((a : ℤ) + 1)) (termIso k H d)
            ≪≫ ofMulActionTensorIso (k := k) (H := H)
                (Fin (termEntries ((a : ℤ) + 1)) → H) (Fin (termEntries d) → H)).inv.hom
          (MonoidAlgebra.single (s, t) r)))
      = ∑ i : Fin (a + 1 + 1),
          MonoidAlgebra.single (s ∘ i.succAbove, t) (r * (-1 : k) ^ (i : ℕ)) := by
  simp only [Iso.trans_hom, Iso.trans_inv, tensorIso_hom, tensorIso_inv,
    Rep.hom_comp, Rep.hom_tensorHom, Representation.IntertwiningMap.comp_apply,
    Rep.hom_id]
  rw [ofMulActionTensorIso_inv_single_left]
  -- `tensor_apply`/`id_apply` are `rfl`; restate the tensor-split goal in its
  -- reduced form via `show` (defeq), sidestepping `simp`/`rw` matching friction.
  change (ofMulActionTensorIso k H (Fin (a + 1) → H) (Fin (termEntries d) → H)).hom.hom
      ((termIso k H (a : ℤ)).hom.hom
          (((completeStandardComplex k H).d ((a : ℤ) + 1) (a : ℤ)).hom
            ((termIso k H ((a : ℤ) + 1)).inv.hom (MonoidAlgebra.single s r)))
        ⊗ₜ[k]
        (termIso k H d).hom.hom ((termIso k H d).inv.hom (MonoidAlgebra.single t 1)))
      = _
  rw [termIso_d_ofNat k H a s r, Rep.hom_inv_apply]
  rw [TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [ofMulActionTensorIso_hom_single, mul_one]

set_option maxRecDepth 8000 in
/-- **RHS family 2 tensor-factor normal form** (`cup:tate`, `q ≤ -2`):
`(1⊗∂)`-branch of the interior mixed chain, on a product basis single tuple.

For any left-factor degree `e : ℤ` and `m : ℕ`, apply the negative-half
differential `X.d (negSucc m) (negSucc (m+1))` to the **right** tensor factor of
a norm-type element of `X_e ⊗ X_{negSucc m}` (identity on the left factor `X_e`),
re-identifying source and target with the product permutation modules via
`tensorIso (termIso, termIso) ≪≫ ofMulActionTensorIso`.  On a basis single tuple
`single (s, t) r` this equals the dual co-face insertion sum on the right factor:

  `∑_{p} ∑_{τ} single (s, Fin.insertNth p τ t) (r · (-1)^p)`.

The outer chain sign `(-1)^p` / `Int.negOnePow p` of RHS family 2 belongs to the
chain-identity wrapper (`cup-12-1-2-3-1-3`), not to this tensor-factor lemma.
The right factor `t` is typed in `termEntries` form (`Fin (termEntries (negSucc m))`,
defeq to `Fin (m+1)`) for the same `instances`-transparency reason as
`tensorLeftDiff_single`.

Route (verified in the `cup-12-1-2-3-1-2` hand-off note): as `tensorLeftDiff_single`,
but carrying the scalar on the right factor
(`ofMulActionTensorIso_inv_single_right`), rewriting the negative-half
differential (`termIso_d_negSucc_single`), collapsing the untouched left factor,
and distributing over the double insertion sum (`TensorProduct.tmul_sum`,
`map_sum`, `ofMulActionTensorIso_hom_single`).

blueprint.tex `cup:tate` (proof, mixed degree formula, RHS family 2 ~lines
2045–2049). -/
theorem tensorRightDiff_single (e : ℤ) (m : ℕ)
    (s : Fin (termEntries e) → H) (t : Fin (termEntries (Int.negSucc m)) → H) (r : k) :
    (tensorIso (termIso k H e) (termIso k H (Int.negSucc (m + 1)))
        ≪≫ ofMulActionTensorIso (k := k) (H := H)
            (Fin (termEntries e) → H) (Fin (termEntries (Int.negSucc (m + 1))) → H)).hom.hom
      ((MonoidalCategory.tensorHom (𝟙 ((completeStandardComplex k H).X e))
          ((completeStandardComplex k H).d (Int.negSucc m) (Int.negSucc (m + 1)))).hom
        ((tensorIso (termIso k H e) (termIso k H (Int.negSucc m))
            ≪≫ ofMulActionTensorIso (k := k) (H := H)
                (Fin (termEntries e) → H) (Fin (termEntries (Int.negSucc m)) → H)).inv.hom
          (MonoidAlgebra.single (s, t) r)))
      = ∑ p : Fin (m + 2), ∑ τ : H,
          MonoidAlgebra.single (s, Fin.insertNth p τ t) (r * (-1 : k) ^ (p : ℕ)) := by
  simp only [Iso.trans_hom, Iso.trans_inv, tensorIso_hom, tensorIso_inv,
    Rep.hom_comp, Rep.hom_tensorHom, Representation.IntertwiningMap.comp_apply,
    Rep.hom_id]
  rw [ofMulActionTensorIso_inv_single_right]
  -- `tensor_apply`/`id_apply` are `rfl`; restate the tensor-split goal in its
  -- reduced form via `show` (defeq), sidestepping `simp`/`rw` matching friction.
  -- The right factor's target module is written `Fin (m+1+1) → H`
  -- (= `Fin (termEntries (negSucc (m+1)))`) so `termIso_d_negSucc_single`'s output
  -- singles stay type-consistent at `instances` transparency.
  change (ofMulActionTensorIso k H (Fin (termEntries e) → H) (Fin (m + 1 + 1) → H)).hom.hom
      ((termIso k H e).hom.hom ((termIso k H e).inv.hom (MonoidAlgebra.single s 1))
        ⊗ₜ[k]
        (termIso k H (Int.negSucc (m + 1))).hom.hom
          (((completeStandardComplex k H).d (Int.negSucc m) (Int.negSucc (m + 1))).hom
            ((termIso k H (Int.negSucc m)).inv.hom (MonoidAlgebra.single t r))))
      = _
  rw [Rep.hom_inv_apply, termIso_d_negSucc_single k H m t r]
  rw [TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [ofMulActionTensorIso_hom_single, one_mul]

end groupCohomology
