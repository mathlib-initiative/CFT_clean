/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual: see gate p15-finite-refactor-1-2-gate (2026-07-25).
module

public import CFT.RepresentationTheory.Homological.TateCohomology.DualStandardComplex

public import CFT.RepresentationTheory.Homological.TateCohomology.IhomShortExact


/-!
# Foundations: the self-dual transpose of `standardComplex.d` under `ofMulActionDualIso`

blueprint.tex `foundations:tate-def` (Def. 1.11).

The `k`-linear dual standard complex `TateCohomology.dualStandardComplex k H`
(the negative half of the complete standard resolution) has differential
`d n (n+1)` equal to the `k`-linear transpose (`MonoidalClosed.pre`) of the
positive-part differential `(Rep.standardComplex k H).d (n+1) n`
(`dualStandardComplex_d`).  Its degreewise term is identified with the
permutation module `k[H^{n+1}]` via `dualStandardComplex_xIso` (built from the
self-duality `Rep.ofMulActionDualIso`).

This file computes the resulting **conjugated transpose differential** as an
explicit `H`-equivariant map between the permutation modules
`k[H^{n+1}] = ofMulAction k H (Fin (n+1) → H)` and
`k[H^{n+2}] = ofMulAction k H (Fin (n+2) → H)`.  On the standard basis vector
`single c 1` it is the *coface* (adjoint) of the alternating `Fin.contractNth`
face description of `standardComplex.d`:

  `single c 1 ↦ ∑ p, ∑ h, single (Fin.insertNth p h c) ((-1)^p)`,

i.e. the transpose of `standardComplex.d`'s "delete coordinate `p`" faces is the
"insert an arbitrary value `h` at coordinate `p`" cofaces (summed over `h ∈ H`),
with the same alternating signs.  This is exactly the identification consumed by
the negative Tate bridge proof `foundations-10-1-3-1-1-2-1-2-2-1`
(`dualHomChainsXIso_symm_comm`).

## Main results

* `TateCohomology.dualStandardComplex_xIso_conj_d` — the explicit coface formula
  for the differential of `dualStandardComplex` transported through
  `dualStandardComplex_xIso`.

Along the way it records reusable underlying-map descriptions:
`Rep.ofMulActionDualIso_inv_hom_apply`, `TateCohomology.pre_app_hom_apply'`,
`TateCohomology.dualStandardComplex_xIso_inv_hom_apply`,
`dualStandardComplex_xIso_hom_hom_apply`, and
`dualStandardComplex_d_hom_apply`.
-/

@[expose] public section

open CategoryTheory MonoidalClosed

universe u

namespace Rep

variable {k : Type u} [CommRing k] {H : Type u} [Group H]

/-- The underlying `k`-linear map of the inverse of the self-duality
`ofMulActionDualIso S` is the inverse dual-basis equivalence
`Finsupp.basisSingleOne.toDualEquiv.symm` (dual to `ofMulActionDualIso_hom_hom_apply`). -/
lemma ofMulActionDualIso_inv_hom_apply (S : Type u) [MulAction H S] [Fintype S] [DecidableEq S]
    (f) :
    (ofMulActionDualIso (k := k) (H := H) S).inv.hom f
      = (MonoidAlgebra.basis S k).toDualEquiv.symm f := rfl

end Rep

namespace TateCohomology

open Rep

variable {k : Type u} [CommRing k] {H : Type u} [Group H]

/-- Underlying-map description of the contravariant precomposition
`MonoidalClosed.pre i` in `Rep k H`: for `i : B ⟶ A` and a functional
`φ ∈ (ihom A).obj X`, `(pre i).app X` sends `φ` to `φ ∘ₗ i`.  Thin wrapper over
`TateCohomology.ihomPrecomp_hom` (which is `(pre i).app X` by definition). -/
lemma pre_app_hom_apply' {A B X : Rep k H} (i : B ⟶ A) (φ) :
    ((MonoidalClosed.pre i).app X).hom φ
      = LinearMap.comp (φ : A.V →ₗ[k] X.V) i.hom.toLinearMap := by
  rw [← ihomPrecomp_eq_app]; exact ihomPrecomp_hom i X φ

/-- Value of the standard dual-basis functional on standard basis vectors:
`e_i^*(e_j) = δ_{ij}`. -/
lemma toDual_single_single {ι : Type u} [DecidableEq ι] (i j : ι) :
    (MonoidAlgebra.basis ι k).toDual (MonoidAlgebra.single i 1)
        (MonoidAlgebra.single j 1) = if i = j then 1 else 0 := by
  have h : ∀ x : ι, (MonoidAlgebra.single x (1 : k)) = MonoidAlgebra.basis ι k x := by
    intro x; rw [MonoidAlgebra.basis_apply]
  rw [h, h, Module.Basis.toDual_apply]

/-- Bilinear version of `toDual_single_single`:
`(r • e_i)^*(s • e_j) = δ_{ij} r s`. -/
lemma toDual_single_single₂ {ι : Type u} [DecidableEq ι] (i j : ι) (r s : k) :
    (MonoidAlgebra.basis ι k).toDual (MonoidAlgebra.single i r)
        (MonoidAlgebra.single j s) = if i = j then r * s else 0 := by
  rw [show MonoidAlgebra.single i r = r • MonoidAlgebra.single i (1 : k) by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
    show MonoidAlgebra.single j s = s • MonoidAlgebra.single j (1 : k) by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]]
  simp only [map_smul, LinearMap.smul_apply, toDual_single_single, smul_eq_mul, mul_ite,
    mul_zero]
  split_ifs <;> ring

variable [Fintype H] [DecidableEq H]

/-- The inverse of `dualStandardComplex_xIso n` is, on underlying `k`-modules, the
dual-basis map `Finsupp.basisSingleOne.toDual` on `k[H^{n+1}]`.  (The `mapIso` of
`standardComplex.xIso = Iso.refl` is the identity, so `dualStandardComplex_xIso n`
reduces to the self-duality `ofMulActionDualIso`.) -/
lemma dualStandardComplex_xIso_inv_hom_apply (n : ℕ) (x) :
    ((dualStandardComplex_xIso k H n).inv.hom x : MonoidAlgebra k (Fin (n + 1) → H) →ₗ[k] k)
      = (MonoidAlgebra.basis (Fin (n + 1) → H) k).toDual x := rfl

/-- The forward map of `dualStandardComplex_xIso n` is, on underlying `k`-modules,
the inverse dual-basis equivalence `Finsupp.basisSingleOne.toDualEquiv.symm`. -/
lemma dualStandardComplex_xIso_hom_hom_apply (n : ℕ) (y) :
    (dualStandardComplex_xIso k H n).hom.hom y
      = (MonoidAlgebra.basis (Fin (n + 1) → H) k).toDualEquiv.symm y := rfl

omit [Fintype H] [DecidableEq H] in
/-- Underlying-map description of the dual-complex differential: `d n (n+1)`
sends a functional `φ` to its precomposition with the (raw) standard-resolution
differential `Rep.standardComplex.d k H (n+1)`, i.e. the `k`-linear transpose of
`standardComplex.d`.  Combines `dualStandardComplex_d`, `pre_app_hom_apply'` and
`Rep.standardComplex.d_eq`. -/
lemma dualStandardComplex_d_hom_apply (n : ℕ) (φ) :
    (((dualStandardComplex k H).d n (n + 1)).hom φ : MonoidAlgebra k (Fin (n + 1 + 1) → H) →ₗ[k] k)
      = LinearMap.comp (φ : MonoidAlgebra k (Fin (n + 1) → H) →ₗ[k] k)
          (standardComplex.d k H (n + 1)) :=
  (pre_app_hom_apply' ((standardComplex k H).d (n + 1) n) φ).trans
    (congrArg (fun g => LinearMap.comp
      (φ : MonoidAlgebra k (Fin (n + 1) → H) →ₗ[k] k) g)
      (standardComplex.d_eq k H n))

omit [Group H] in
/-- The coface formula at the pure `MonoidAlgebra`/`Module.Dual` spelling: the dual-basis
transpose of the standard-resolution differential `Rep.standardComplex.d k H (n+1)`, applied to
the coordinate functional of `single c 1`, is `∑ p, ∑ h, single (Fin.insertNth p h c) ((-1)^p)`.
No `Rep` carrier occurs here, so every rewrite fires at standard transparency; the `Rep`-level
statement `dualStandardComplex_xIso_conj_d` reduces to this. -/
theorem toDualEquiv_symm_toDual_single_comp_d (n : ℕ) (c : Fin (n + 1) → H) :
    (MonoidAlgebra.basis (Fin (n + 1 + 1) → H) k).toDualEquiv.symm
        ((MonoidAlgebra.basis (Fin (n + 1) → H) k).toDual (MonoidAlgebra.single c 1) ∘ₗ
          standardComplex.d k H (n + 1))
      = Finset.univ.sum fun p : Fin (n + 2) =>
          Finset.univ.sum fun h : H =>
            MonoidAlgebra.single (Fin.insertNth p h c) ((-1 : k) ^ (p : ℕ)) := by
  rw [LinearEquiv.symm_apply_eq, Module.Basis.toDualEquiv_apply]
  refine (MonoidAlgebra.basis (Fin (n + 1 + 1) → H) k).ext fun c' => ?_
  rw [MonoidAlgebra.basis_apply, LinearMap.comp_apply, standardComplex.d_of, map_sum]
  -- LHS: reduce the transpose faces `e_c^* ∘ standardComplex.d` on the basis
  rw [Finset.sum_congr rfl (g := fun p : Fin (n + 1 + 1) =>
      if c = c' ∘ p.succAbove then (-1 : k) ^ (p : ℕ) else 0)
    (fun p _ => by rw [toDual_single_single₂, one_mul])]
  -- RHS: expand the coface sum on the basis
  simp only [map_sum, LinearMap.sum_apply, toDual_single_single₂, mul_one]
  -- termwise: deleting coordinate `p` ↔ inserting some `h` at coordinate `p`
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [Fin.insertNth_eq_iff]
  have hrm : Fin.removeNth p c' = c' ∘ p.succAbove := funext (Fin.removeNth_apply p c')
  rw [hrm]
  by_cases hc : c = c' ∘ p.succAbove
  · simp only [hc, and_true, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · simp only [hc, and_false, ite_false, Finset.sum_const_zero]

/-- **Self-dual transpose of `standardComplex.d`** (blueprint.tex `foundations:tate-def`,
Def. 1.11).  The differential of the `k`-linear dual standard complex, transported
through the degreewise permutation-module identification `dualStandardComplex_xIso`
(i.e. conjugated through the self-duality `Rep.ofMulActionDualIso`), is the explicit
`H`-equivariant *coface* map on `k[H^{n+1}]`:

  `single c 1 ↦ ∑ p, ∑ h, single (Fin.insertNth p h c) ((-1)^p)`.

This is the transpose of `standardComplex.d`'s alternating `Fin.contractNth`
(delete-coordinate) faces: deleting coordinate `p` dualizes to inserting an
arbitrary `h ∈ H` at coordinate `p`, summed over `H`, with the same signs
`(-1)^p`.  It is the identification consumed by the negative Tate bridge proof
(`dualHomChainsXIso_symm_comm`, task `foundations-10-1-3-1-1-2-1-2-2-1`). -/
theorem dualStandardComplex_xIso_conj_d (n : ℕ) (c : Fin (n + 1) → H) :
    ((dualStandardComplex_xIso k H n).inv ≫ (dualStandardComplex k H).d n (n + 1)
        ≫ (dualStandardComplex_xIso k H (n + 1)).hom).hom (MonoidAlgebra.single c (1 : k))
      = Finset.univ.sum fun p : Fin (n + 2) =>
          Finset.univ.sum fun h : H =>
            MonoidAlgebra.single (Fin.insertNth p h c) ((-1 : k) ^ (p : ℕ)) := by
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [dualStandardComplex_xIso_hom_hom_apply (k := k) (H := H) (n + 1)]
  refine (congrArg (fun y => (MonoidAlgebra.basis (Fin (n + 1 + 1) → H) k).toDualEquiv.symm
      (((dualStandardComplex k H).d n (n + 1)).hom y))
      (dualStandardComplex_xIso_inv_hom_apply (k := k) (H := H) n _)).trans ?_
  exact (congrArg (MonoidAlgebra.basis (Fin (n + 1 + 1) → H) k).toDualEquiv.symm
    (dualStandardComplex_d_hom_apply (k := k) (H := H) n _)).trans
    (toDualEquiv_symm_toDual_single_comp_d n c)

end TateCohomology
