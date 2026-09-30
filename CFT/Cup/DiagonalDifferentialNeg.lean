/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Cup.DiagonalBasis
import CFT.Cup.TateComparison
import CFT.ProfiniteCohomology.NegativeStandardComplex

/-!
# Negative (dual) basis-level differential via `termIso` (co-face insertion sum)

blueprint.tex `cup:tate` (proof, `X_{-i} ≅ X_{i-1}` transpose computation);
`foundations:tate-def` (Def. 1.11).

Deliverable 2 of `cup-12-1-2-2-1` (negative/dual part).  This file provides the
reusable basis-level formula for the differential of the complete standard
resolution `X := CFT.Foundations.completeStandardComplex k H` (finite `H`) in
strictly negative degrees, transported through `CFT.Cup.termIso`.

For `n ≥ 0` the differential
`X.d (Int.negSucc n) (Int.negSucc (n+1)) : X_{-1-n} ⟶ X_{-2-n}` equals
`(dualStandardComplex k H).d n (n+1)` (`completeStandardComplex.d_negSucc`), the
`k`-linear transpose (`MonoidalClosed.pre`) of the positive standard differential
`(Rep.standardComplex k H).d (n+1) n`.  Transported through `termIso`
(which on `Int.negSucc n` is
`eqToIso (X_negSucc) ≪≫ CFT.Foundations.dualStandardComplex_xIso k H n`,
i.e. the self-duality `Rep.ofMulActionDualIso`), this transpose becomes the
explicit **co-face / insertion** sum on basis tuples
`k[H^{n+1}] ⟶ k[H^{n+2}]`, dual to the face-map (deletion) sum:

  `(σ₀,…,σ_n) ↦ ∑_p (-1)^p ∑_{τ ∈ H} (σ₀,…,τ,…,σ_n)`  (insert `τ` at position `p`).

## Main results

* `CFT.Cup.termIso_conj_d_negSucc` — the `termIso`-conjugated negative
  differential equals `CFT.ProfiniteCohomology.negDiff (n+1)` (the co-face
  insertion sum, as a morphism of representations).
* `CFT.Cup.termIso_conj_d_negSucc_single` — the `_single` corollary spelling out
  the co-face insertion sum on a basis tuple `Finsupp.single σ r`.

## Reuse

`cup:tate` is a `build` node.  The explicit co-face insertion differential is
*already* built in the foundations/profinite layer as
`CFT.ProfiniteCohomology.negD` / `negDiff` (`Fin.insertNth` summed over `H` with
alternating signs), and the transpose kernel — that the self-duality
`dualStandardComplex_xIso` conjugates the transpose differential
`(dualStandardComplex k H).d n (n+1)` into `negDiff (n+1)` — is
`CFT.Cup.tateComplexIsoLinearYoneda.componentNegEquiv_transposeE`.  This file only
transports that kernel across the identity-up-to-`rfl` gap between
`dualStandardComplex_xIso` and `termIso` (and between `dualStandardComplex.d` and
`X.d` via `completeStandardComplex.d_negSucc`); it introduces no new differential.
-/

open CategoryTheory MonoidalCategory

namespace CFT.Cup

universe u

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [hfinH : Finite H] [DecidableEq H]

include hfinH in
noncomputable local instance fintypeOfFiniteDiffNeg : Fintype H := Fintype.ofFinite H

open CFT.Foundations

local notation3 "X" => completeStandardComplex k H

/-- **Negative (dual) basis-level differential via `termIso`.**  For `n ≥ 0`, the
strictly-negative differential `X.d (Int.negSucc n) (Int.negSucc (n+1))` of the
complete standard resolution `X = completeStandardComplex k H`, conjugated by the
term identifications `termIso`, is the explicit **co-face / insertion** sum
`CFT.ProfiniteCohomology.negDiff (n+1)` on the permutation modules
`k[H^{n+1}] ⟶ k[H^{n+2}]`.

This is the `X_{-i} ≅ X_{i-1}` transpose computation of blueprint `cup:tate`: the
`k`-linear transpose (`MonoidalClosed.pre`) of the alternating deletion faces
becomes insertion at each position, summed over all of `H`, with signs.  Proof by
reuse of the transpose kernel
`tateComplexIsoLinearYoneda.componentNegEquiv_transposeE` across the
`rfl`-identifications `completeStandardComplex.d_negSucc` / `X_negSucc` relating
`termIso` to `dualStandardComplex_xIso`.

blueprint.tex `cup:tate` (proof, `X_{-i} ≅ X_{i-1}`); `foundations:tate-def`
(Def. 1.11). -/
theorem termIso_conj_d_negSucc (n : ℕ) :
    (termIso k H (Int.negSucc n)).inv ≫
        (completeStandardComplex k H).d (Int.negSucc n) (Int.negSucc (n + 1)) ≫
        (termIso k H (Int.negSucc (n + 1))).hom
      = CFT.ProfiniteCohomology.negDiff (k := k) (G := H) (n + 1) := by
  -- `termIso` on `Int.negSucc _` is `dualStandardComplex_xIso` up to `rfl`
  -- (`eqToIso (X_negSucc)`), and `X.d (negSucc n) (negSucc (n+1))` is
  -- `(dualStandardComplex k H).d n (n+1)` (`d_negSucc`, a `rfl` rewrite that
  -- avoids unfolding the `ConnectData` differential); reducing the composite to
  -- the `dualStandardComplex_xIso` conjugate handled by the transpose kernel
  -- `componentNegEquiv_transposeE`.
  have key :
      eqToHom (completeStandardComplex.X_negSucc k H n).symm ≫
          (completeStandardComplex k H).d (Int.negSucc n) (Int.negSucc (n + 1)) ≫
          eqToHom (completeStandardComplex.X_negSucc k H (n + 1))
        = (dualStandardComplex k H).d n (n + 1) := by
    rw [completeStandardComplex.d_negSucc]
    rfl
  have hstep :
      (termIso k H (Int.negSucc n)).inv ≫
          (completeStandardComplex k H).d (Int.negSucc n) (Int.negSucc (n + 1)) ≫
          (termIso k H (Int.negSucc (n + 1))).hom
        = (dualStandardComplex_xIso k H n).inv ≫
            (dualStandardComplex k H).d n (n + 1) ≫
            (dualStandardComplex_xIso k H (n + 1)).hom := by
    simp only [termIso, termEntries_negSucc, Iso.trans_inv, Iso.trans_hom, eqToIso.inv,
      eqToIso.hom, Category.assoc]
    -- (A.3) `rw` now closes the residual `rfl` goal itself.
    rw [reassoc_of% key]
  rw [hstep]
  -- The transpose kernel is stated with `open scoped Classical`; cast across the
  -- `DecidableEq H` instance difference (a `Subsingleton`).
  refine cast ?_ (tateComplexIsoLinearYoneda.componentNegEquiv_transposeE (k := k) (G := H) n)
  rw [Subsingleton.elim (fun a b => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq H)]

/-- **`_single` corollary: the co-face insertion sum on basis tuples.**  On a
permutation-basis tuple `MonoidAlgebra.single σ r` (`σ = (σ₀,…,σ_n) : Fin (n+1) → H`),
the `termIso`-conjugated negative differential is the alternating sum, over each
insertion position `p : Fin (n+2)`, of the tuples obtained by inserting a
summed-over new coordinate `τ ∈ H`:

  `(σ₀,…,σ_n) ↦ ∑_p (-1)^p ∑_{τ ∈ H} (σ₀,…,τ_at_p,…,σ_n)`.

This is the transpose of the face-map (deletion) sum, obtained from
`termIso_conj_d_negSucc` and `CFT.ProfiniteCohomology.negD_single`.

blueprint.tex `cup:tate` (proof, `X_{-i} ≅ X_{i-1}`); `foundations:tate-def`
(Def. 1.11). -/
theorem termIso_conj_d_negSucc_single (n : ℕ) (σ : Fin (n + 1) → H) (r : k) :
    ((termIso k H (Int.negSucc n)).inv ≫
        (completeStandardComplex k H).d (Int.negSucc n) (Int.negSucc (n + 1)) ≫
        (termIso k H (Int.negSucc (n + 1))).hom).hom (MonoidAlgebra.single σ r)
      = ∑ p : Fin (n + 2), ∑ τ : H,
          MonoidAlgebra.single (Fin.insertNth p τ σ) (r * (-1 : k) ^ (p : ℕ)) := by
  rw [termIso_conj_d_negSucc]
  exact CFT.ProfiniteCohomology.negD_single (n + 1) σ r

end CFT.Cup
