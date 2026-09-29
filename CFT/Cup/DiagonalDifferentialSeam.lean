/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Cup.DiagonalBasis
import CFT.Foundations.CompleteResolutionSeam

/-!
# The seam differential `X.d 0 (-1)` at basis level (`cup:tate`, seam)

blueprint.tex `\label{cup:tate}` (proof, seam); `\label{foundations:tate-def}`
(Def. 1.11).

Deliverable 3 of `cup-12-1-2-2-1`.  The differential of the complete standard
resolution `X := CFT.Foundations.completeStandardComplex k H` (finite `H`) at the
seam degree crossing `0 ↦ -1` is the **norm seam**
`X.d 0 (-1) = completeSeam k H = ε ≫ μ`, where `ε : X₀ ⟶ k` is the augmentation
(sum of coefficients) and `μ : k ⟶ X₋₁` is the coaugmentation (the `H`-norm),
its `k`-linear transpose (`completeStandardComplex.d_zero_negOne` /
`d_zero_negOne_eq`, already `rfl`).

Both `termEntries 0 = 1` and `termEntries (-1) = 1`, so through
`CFT.Cup.termIso` both terms become the permutation module
`k[H^1] = Rep.ofMulAction k H (Fin 1 → H)`.  This file packages the basis-level
action of the seam, transported through `termIso` in degrees `0` and `-1`, into
a reusable formula for the chain-identity proofs at the boundary `p + q = 0`:

  on a basis tuple `MonoidAlgebra.single c 1` (`c : Fin 1 → H`),
    `termIso`-conjugated `X.d 0 (-1)` sends it to the **norm element**
    `∑_{d : Fin 1 → H} single d 1`,

independently of `c`: the augmentation collapses `single c 1 ↦ 1`, and the
coaugmentation `μ` (through `dualStandardComplex_xIso` / `ofMulActionDualIso`,
the dual-basis identification `single s 1 ↦ e_s^*`) sends `1` to the sum of all
basis vectors — the `H`-norm on `k[H^1]`.

## Main declarations

* `CFT.Cup.seamNorm` — the norm element `∑_d single d 1 : k[H^1]`.
* `CFT.Cup.termIso_seam_hom_single` — the seam on a basis tuple.
* `CFT.Cup.termIso_seam_hom` — the general `k`-linear form.

## Reuse

`cup:tate` is a `build` node.  The seam itself is
`CFT.Foundations.completeSeam` (reused, not redefined); everything here is a thin
transport of its known basis action through the existing `termIso`.
-/

open CategoryTheory MonoidalCategory

namespace CFT.Cup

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
noncomputable local instance fintypeOfFiniteDiffSeam : Fintype H := Fintype.ofFinite H

open CFT.Foundations

local notation3 "X" => completeStandardComplex k H

/-- The **norm element** `∑_{d : Fin 1 → H} single d 1` of the permutation module
`k[H^1] = Rep.ofMulAction k H (Fin 1 → H)`: the image of `1 ∈ k` under the
coaugmentation `μ` transported through `termIso` at degree `-1`.

blueprint.tex `foundations:tate-def` (Def. 1.11), the `H`-norm. -/
-- BUMP (B.1): `Rep.ofMulAction k H (Fin 1 → H)` now has carrier `k[Fin 1 → H]`
-- (`MonoidAlgebra`, a one-field structure), so the norm element and its basis vectors are
-- spelled with `MonoidAlgebra.single`.
noncomputable def seamNorm : MonoidAlgebra k (Fin 1 → H) :=
  ∑ d : (Fin 1 → H), MonoidAlgebra.single d (1 : k)

/-- **Basis-level seam differential.**  The `termIso`-conjugated seam
`X.d 0 (-1)` sends a basis tuple `single c 1` (`c : Fin 1 → H`) to the norm
element `∑_d single d 1`, independently of `c`: the augmentation `ε` collapses
`single c 1 ↦ 1`, and the coaugmentation `μ` (the `H`-norm, via
`dualStandardComplex_xIso` / `ofMulActionDualIso`) sends `1` to the sum of all
basis vectors.

blueprint.tex `cup:tate` (proof, seam); `foundations:tate-def` (Def. 1.11). -/
theorem termIso_seam_hom_single (c : Fin 1 → H) :
    ((termIso k H 0).inv ≫ (completeStandardComplex k H).d 0 (-1) ≫ (termIso k H (-1)).hom).hom
        (MonoidAlgebra.single c (1 : k))
      = seamNorm k H := by
  -- All the identifications (`termIso` at `0`/`-1`) are, on the underlying spaces,
  -- the identity together with the self-duality `ofMulActionDualIso`; the composite
  -- is definitionally `μ`-then-dual applied after the augmentation `ε`.
  change (Rep.ofMulActionDualIso (Fin (0 + 1) → H)).inv.hom
      ((completeCoseam k H).hom
        ((completeAugmentation k H).hom (MonoidAlgebra.single c (1 : k))))
      = seamNorm k H
  -- `ε(single c 1) = 1`.
  -- BUMP (B.2): `Rep.standardComplex.ε` now factors through `MonoidAlgebra.coeffLinearEquiv`.
  have haug : (completeAugmentation k H).hom (MonoidAlgebra.single c (1 : k)) = (1 : k) := by
    change (Finsupp.linearCombination k (fun _ => (1 : k)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) (MonoidAlgebra.single c 1) = 1
    simp
  rw [haug]
  -- Reduce to `μ(1) = toDual(seamNorm)`, then cancel the self-duality iso.
  rw [show (completeCoseam k H).hom (1 : k)
        = (Rep.ofMulActionDualIso (Fin (0 + 1) → H)).hom.hom (seamNorm k H) from ?_]
  · rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp, Iso.hom_inv_id,
      Rep.hom_id, Representation.IntertwiningMap.id_apply]
  · -- Both sides are the coordinate-sum functional `x ↦ ∑ᵢ x i` on `k[H¹]`.
    -- BUMP (B.1): `Finsupp.basisSingleOne` → `MonoidAlgebra.basis (Fin (0 + 1) → H) k`.
    apply (MonoidAlgebra.basis (Fin (0 + 1) → H) k).ext
    intro e
    rw [Rep.ofMulActionDualIso_hom_hom_apply]
    -- LHS: `μ(1)` evaluated at the basis vector `single e 1` is `ε(single e 1) = 1`.
    -- BUMP (A.1): the former `change … .flip 1 …; rw [LinearMap.flip_apply,
    -- TensorProduct.curry_apply]` no longer rewrites (the motive mixes the `Fin (0+1) → H`
    -- and `classifyingSpaceUniversalCover` carriers at `implicit` transparency); both lemmas
    -- are `rfl`, so state the curry-unfolded goal directly.
    change (completeSeamTensor k H)
        (TensorProduct.tmul k (MonoidAlgebra.single e (1 : k)) (1 : k))
        = (MonoidAlgebra.basis (Fin (0 + 1) → H) k).toDual (seamNorm k H)
          (MonoidAlgebra.single e (1 : k))
    rw [completeSeamTensor, Rep.comp_apply]
    change (completeAugmentation k H) (MonoidAlgebra.single e (1 : k)) • (1 : k) = _
    have h1 : (completeAugmentation k H) (MonoidAlgebra.single e (1 : k)) = (1 : k) := by
      change (Finsupp.linearCombination k (fun _ => (1 : k)) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) (MonoidAlgebra.single e 1) = 1
      simp
    rw [h1, smul_eq_mul, mul_one]
    -- RHS: `toDual(∑_d single d 1)` at `single e 1` is `∑_d [d = e] = 1`.
    have hcoord : ∀ d : Fin (0 + 1) → H,
        (MonoidAlgebra.basis (Fin (0 + 1) → H) k).toDual
            (MonoidAlgebra.single d (1 : k)) (MonoidAlgebra.single e (1 : k))
          = if d = e then (1 : k) else 0 := by
      intro d
      change (MonoidAlgebra.basis (Fin (0 + 1) → H) k).toDual
          (MonoidAlgebra.basis (Fin (0 + 1) → H) k d) (MonoidAlgebra.basis (Fin (0 + 1) → H) k e)
        = if d = e then (1 : k) else 0
      rw [Module.Basis.toDual_apply]
    rw [seamNorm]
    simp only [map_sum, LinearMap.sum_apply, hcoord, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Basis-level seam differential, general `k`-linear form.**  On an arbitrary
element `f : k[H^1]` the `termIso`-conjugated seam scales the norm element by the
total coefficient sum `ε(f) = ∑ᵢ f i`.

blueprint.tex `cup:tate` (proof, seam); `foundations:tate-def` (Def. 1.11). -/
theorem termIso_seam_hom (f : MonoidAlgebra k (Fin 1 → H)) :
    ((termIso k H 0).inv ≫ (completeStandardComplex k H).d 0 (-1) ≫ (termIso k H (-1)).hom).hom f
      = (∑ i ∈ f.coeff.support, f.coeff i) • seamNorm k H := by
  -- BUMP (B.1): `f : k[Fin 1 → H]` is a `MonoidAlgebra`; coefficients are `f.coeff i`, the
  -- basis vectors `MonoidAlgebra.single`, and the induction principle `MonoidAlgebra.induction`.
  set M := ((termIso k H 0).inv ≫ (completeStandardComplex k H).d 0 (-1)
      ≫ (termIso k H (-1)).hom).hom with hM
  -- Work with the domain typed as `Fin (termEntries 0) → H` (defeq to `Fin 1 → H`) so that
  -- `MonoidAlgebra.single`/`map_add`/`map_smul` match `M`'s domain without transparency friction.
  suffices H2 : ∀ g : MonoidAlgebra k (Fin (termEntries 0) → H),
      M g = (∑ i ∈ g.coeff.support, g.coeff i) • seamNorm k H by
    exact H2 f
  intro g
  induction g using MonoidAlgebra.induction with
  | zero =>
    rw [map_zero, MonoidAlgebra.coeff_zero, Finsupp.support_zero, Finset.sum_empty, zero_smul]
  | single_add a b f' ha hb ih =>
    have hb1 : M (MonoidAlgebra.single a b) = b • seamNorm k H := by
      have e : MonoidAlgebra.single a b = b • MonoidAlgebra.single a (1 : k) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [e, map_smul]
      -- BUMP (A.1): `rw [termIso_seam_hom_single]` cannot match `Fin (termEntries 0) → H`
      -- against `Fin 1 → H` in the motive; apply the lemma as a term instead.
      exact congrArg (b • ·) (termIso_seam_hom_single k H a)
    have hadd : M (MonoidAlgebra.single a b + f') = M (MonoidAlgebra.single a b) + M f' :=
      map_add _ _ _
    have hscal : (∑ i ∈ (MonoidAlgebra.single a b + f').coeff.support,
          (MonoidAlgebra.single a b + f').coeff i)
        = b + ∑ i ∈ f'.coeff.support, f'.coeff i := by
      rw [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single,
        Finsupp.support_single_add ha hb, Finset.sum_cons, Finsupp.add_apply,
        Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp ha, add_zero]
      congr 1
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hne : a ≠ i := by rintro rfl; exact ha hi
      rw [Finsupp.add_apply, Finsupp.single_apply_eq_zero.mpr (fun h => absurd h.symm hne),
        zero_add]
    rw [hadd, hb1, ih, hscal, add_smul]

end CFT.Cup
