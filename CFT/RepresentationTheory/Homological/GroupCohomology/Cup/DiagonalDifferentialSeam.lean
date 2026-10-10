/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalBasis

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferential

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionSeam


/-!
# The seam differential `X.d 0 (-1)` at basis level (`cup:tate`, seam)

blueprint.tex `\label{cup:tate}` (proof, seam); `\label{foundations:tate-def}`
(Def. 1.11).

Deliverable 3 of `cup-12-1-2-2-1`.  The differential of the complete standard
resolution `X := TateCohomology.completeStandardComplex k H` (finite `H`) at the
seam degree crossing `0 ↦ -1` is the **norm seam**
`X.d 0 (-1) = completeSeam k H = ε ≫ μ`, where `ε : X₀ ⟶ k` is the augmentation
(sum of coefficients) and `μ : k ⟶ X₋₁` is the coaugmentation (the `H`-norm),
its `k`-linear transpose (`completeStandardComplex.d_zero_negOne` /
`d_zero_negOne_eq`, already `rfl`).

Both `termEntries 0 = 1` and `termEntries (-1) = 1`, so through
`groupCohomology.termIso` both terms become the permutation module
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

* `groupCohomology.seamNorm` — the norm element `∑_d single d 1 : k[H^1]`.
* `groupCohomology.termIso_seam_hom_single` — the seam on a basis tuple.
* `groupCohomology.termIso_seam_hom` — the general `k`-linear form.

## Reuse

`cup:tate` is a `build` node.  The seam itself is
`TateCohomology.completeSeam` (reused, not redefined); everything here is a thin
transport of its known basis action through the existing `termIso`.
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
noncomputable local instance fintypeOfFiniteDiffSeam : Fintype H := Fintype.ofFinite H

open TateCohomology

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

omit [Group H] [DecidableEq H] in
/-- `seamNorm` is the sum of all basis singles of `k[H^1]`: the API lemma consumers rewrite with
instead of unfolding `seamNorm` by a `rfl` restatement (port-cup-l09-1). -/
lemma seamNorm_eq_sum : seamNorm k H = ∑ d : (Fin 1 → H), MonoidAlgebra.single d (1 : k) := by
  rw [seamNorm]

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
  -- PORT (PORT_STANDARD.md rule 7): `port-source` reproved the seam here in 52 lines, duplicating
  -- `groupCohomology.DiagonalDifferential.termIso_d_seam` (the same computation for a general
  -- coefficient `r`, with the norm sum indexed by `h : H` instead of `d : Fin 1 → H`).  This
  -- module now imports `groupCohomology.DiagonalDifferential` (same import level, no cycle) and
  -- specialises it at `r = 1`, reindexing the sum along `Equiv.funUnique (Fin 1) H`.  Statement
  -- unchanged.
  rw [Rep.comp_apply, Rep.comp_apply, termIso_d_seam k H c (1 : k), seamNorm]
  exact Fintype.sum_bijective (fun h : H => (fun _ : Fin 1 => h))
    (Equiv.funUnique (Fin 1) H).symm.bijective _ _ (fun _ => rfl)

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

end groupCohomology
