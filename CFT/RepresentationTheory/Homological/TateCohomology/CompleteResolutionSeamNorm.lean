/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual: see gate p15-finite-refactor-1-2-gate (2026-07-25).
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionSeam

public import CFT.RepresentationTheory.Homological.TateCohomology.DualStandardComplex


/-!
# Foundations: the norm seam is the norm endomorphism of `k[H]`

blueprint.tex `foundations:tate-def` (Def. 1.11).

This module proves that the norm seam `∂₀ = ε ≫ μ` of the complete standard
resolution, postcomposed with the self-duality `dualStandardComplex_xIso k H 0`
(`X_{-1}^* ≅ k[H]`), is — after identifying `X₀ = k[H]` via
`Rep.standardComplex.xIso` — the **norm endomorphism** `Rep.norm` of the
permutation module `ofMulAction k H (Fin 1 → H) = k[H]`, i.e. `x ↦ ∑_{g∈H} g·x`.
This is the seam-equals-norm identity underlying the blueprint's Tate norm
`Rep.tateNorm` (`Rep.tateNorm_eq`).

## Main statement

* `TateCohomology.completeSeam_comp_dualXIso_eq_norm`.

## Implementation notes

The mathematical content is: on the basis vector `single c 1`, the seam sends
`single c 1 ↦ ε ↦ (sum-of-coordinates functional)`, and the self-duality carries
that functional back to `∑_s single s 1`, which is exactly `∑_{g∈H} single (g•c) 1
= Representation.norm _ (single c 1)`.  The supporting computations are recorded
as the private lemmas below.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed

universe u

namespace TateCohomology

open Rep

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [Fintype H] [DecidableEq H]

/-- Counting identity: for `c d : Fin 1 → H` there is exactly one `g ∈ H` with
`g • c = d`, so the "delta" sum over `H` is `1`. -/
private lemma sum_ite_smul_eq (c d : Fin 1 → H) :
    ∑ g : H, (if g • c = d then (1 : k) else 0) = 1 := by
  have hcond : ∀ g : H, (g • c = d) ↔ g = d 0 * (c 0)⁻¹ := by
    intro g
    rw [funext_iff, Fin.forall_fin_one, Pi.smul_apply, smul_eq_mul,
      ← eq_mul_inv_iff_mul_eq]
  simp only [hcond]
  rw [Finset.sum_ite_eq' Finset.univ (d 0 * (c 0)⁻¹) (fun _ => (1 : k))]
  simp

omit [Group H] [Fintype H] in
/-- Value of the dual-basis map on standard basis vectors. -/
private lemma toDual_single (s t : Fin 1 → H) :
    (MonoidAlgebra.basis (Fin 1 → H) k).toDual
        (MonoidAlgebra.single s 1) (MonoidAlgebra.single t 1)
      = if s = t then 1 else 0 := by
  have e : ∀ x : Fin 1 → H,
      (MonoidAlgebra.basis (Fin 1 → H) k) x = MonoidAlgebra.single x 1 := fun _ => rfl
  rw [← e s, ← e t, Module.Basis.toDual_apply]

/- **The norm seam equals the norm endomorphism of `k[H]`.**

Postcomposing `completeSeam k H : X₀ ⟶ (dualStandardComplex k H).X 0` with the
self-duality `dualStandardComplex_xIso k H 0` yields (after identifying
`X₀ = k[H]` via `standardComplex.xIso`) the **norm endomorphism** `Rep.norm` of
`ofMulAction k H (Fin 1 → H) = k[H]`.  This is the seam-equals-norm identity
underlying the blueprint's Tate norm `Rep.tateNorm` (`Rep.tateNorm_eq`).

The supporting helper lemmas below reduce the two sides to functionals on the
standard basis; see the final theorem for the coefficient comparison.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/

omit [Fintype H] [DecidableEq H] in
/-- The underlying `k`-linear map of `completeCoseam` is the flipped curry of the
tensor-level seam.  This rewrites the (internal-hom carrier) value
`μ(a)` into a genuine `k`-linear functional `X₀.V →ₗ[k] k`. -/
private lemma completeCoseam_toLinearMap (a : k) :
    (completeCoseam k H).hom.toLinearMap a
      = (TensorProduct.curry (completeSeamTensor k H).hom.toLinearMap).flip a := by
  rw [completeCoseam, MonoidalClosed.curry, homEquiv_def]
  rfl

omit [Fintype H] [DecidableEq H] in
/-- The underlying `k`-linear map of the norm seam factors as `μ ∘ ε`.  Stated as an
equality of `k`-linear maps into the (defeq) internal-hom carrier; proved by `rfl`
to bridge `(dualStandardComplex k H).X 0 = (ihom X₀).obj (trivial)`. -/
private lemma completeSeam_hom_apply (v : (Rep.standardComplex k H).X 0) :
    (completeSeam k H).hom.toLinearMap v
      = (completeCoseam k H).hom.toLinearMap ((Rep.standardComplex.ε k H).hom.toLinearMap v) :=
  rfl

omit [Fintype H] [DecidableEq H] in
/-- The coaugmentation functional `μ(1)` is the augmentation functional `ε`:
`((curry φ).flip 1) = ε`, since `φ(y ⊗ 1) = ε(y)`. -/
private lemma completeSeam_functional :
    (TensorProduct.curry (completeSeamTensor k H).hom.toLinearMap).flip 1
      = (Rep.standardComplex.ε k H).hom.toLinearMap := by
  ext y
  rw [LinearMap.flip_apply, TensorProduct.curry_apply]
  exact (completeSeamTensor_hom_tmul k H y 1).trans (mul_one _)

omit [Fintype H] [DecidableEq H] in
/-- The augmentation `ε` sends each basis vector `single d 1` to `1`. -/
private lemma augmentation_single (d : Fin 1 → H) :
    (Rep.standardComplex.ε k H).hom.toLinearMap (MonoidAlgebra.single d 1) = 1 := by
  simp [Rep.standardComplex.ε, MonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single]

set_option backward.isDefEq.respectTransparency false in
/-- **The norm seam equals the norm endomorphism of `k[H]`.**

blueprint.tex `foundations:tate-def` (Def. 1.11).

The mathematics is fully reduced by the API lemma `completeSeam_hom_single` and the
private lemmas above (`augmentation_single`, `toDual_single`, `sum_ite_smul_eq`, and
`Rep.ofMulActionDualIso_hom_hom_apply`): on `single c 1`, the seam produces the
augmentation functional `ε`, the self-duality is the dual-basis map
`(MonoidAlgebra.basis _ k).toDual`, and `Rep.norm (single c 1) = ∑_g single (g • c) 1`;
comparing the coefficient at `single d 1` reduces to `1 = ∑_g [g • c = d]`
(`sum_ite_smul_eq`).

Implementation note on the Lean plumbing: the carrier of `(Rep.standardComplex k H).X 0`
is *definitionally* `k[Fin 1 → H]` (`xIso 0 = Iso.refl`) but displays opaquely as
`k[((classifyingSpaceUniversalCover H).obj ⟨0⟩).V]`.  The proof keeps the self-duality
`Rep.ofMulActionDualIso` on the left as `(ofMulActionDualIso _).inv` and reaches it only
through its API: `hφ` identifies the seam on `single c 1` with
`(ofMulActionDualIso _).hom.hom (norm (single c 1))` (via `completeSeam_hom_single` and
`Rep.ofMulActionDualIso_hom_hom_apply`), and Mathlib's `Rep.inv_hom_apply` cancels the
iso; the definition itself is never unfolded (the proof elaborates with
`attribute [local irreducible] Rep.ofMulActionDualIso`).  The scoped
`respectTransparency` flag remains for Mathlib's carrier: the goal feeds
`single c 1 : k[Fin 1 → H]` to maps on the `classifyingSpaceUniversalCover` carrier
(`Rep.standardComplex.X 0`, `Rep.standardComplex.ε`, `Rep.standardComplex.xIso`). -/
theorem completeSeam_comp_dualXIso_eq_norm :
    completeSeam k H ≫ (dualStandardComplex_xIso k H 0).hom
      = (Rep.standardComplex.xIso k H 0).hom
        ≫ (Rep.norm (Rep.ofMulAction k H (Fin 1 → H))).asHom := by
  rw [dualStandardComplex_xIso_hom]
  simp only [Nat.reduceAdd]
  refine Rep.hom_ext (Representation.IntertwiningMap.ext
    (MonoidAlgebra.lhom_ext' fun (c : Fin 1 → H) => LinearMap.ext_ring ?_))
  simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply]
  have hφ : (completeSeam k H).hom.toLinearMap (MonoidAlgebra.single c 1)
      = (Rep.ofMulActionDualIso (k := k) (H := H) (Fin 1 → H)).hom.hom
          (Representation.norm (Representation.ofMulAction k H (Fin 1 → H))
            (MonoidAlgebra.single c 1)) := by
    rw [completeSeam_hom_single, one_smul, Rep.ofMulActionDualIso_hom_hom_apply]
    refine MonoidAlgebra.lhom_ext' fun (d : Fin 1 → H) => LinearMap.ext_ring ?_
    rw [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, LinearMap.comp_apply,
      MonoidAlgebra.lsingle_apply]
    refine (augmentation_single k H d).trans ?_
    rw [Representation.norm, LinearMap.coe_sum,
      Finset.sum_apply, map_sum, LinearMap.coe_sum, Finset.sum_apply]
    simp only [Representation.ofMulAction_single]
    exact (sum_ite_smul_eq k H c d).symm.trans
      (Finset.sum_congr rfl fun g _ => (toDual_single k H (g • c) d).symm)
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply]
  refine (congrArg _ hφ).trans ((Rep.inv_hom_apply
    (e := Rep.ofMulActionDualIso (k := k) (H := H) (Fin 1 → H)) (x := _)).trans ?_)
  -- `xIso 0 = Iso.refl` and `Rep.norm_apply` are `rfl` (Mathlib definitions only).
  rfl

end TateCohomology
