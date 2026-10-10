/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferential

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalPlusMinus


/-!
# Interior mixed chain: LHS basis normal form (`φ_{p,q} ∘ ∂`) (`cup:tate`)

blueprint.tex `\label{cup:tate}` (proof, mixed degree formula, LHS ~lines
2045–2049).

The interior branch (`q ≤ -2`) of the mixed-range chain identity
`diagonalφ_chain_plusMinus` (`CFT/Cup/Diagonal.lean`) has left-hand side

  `X.d (p+q+1) (p+q) ≫ reindexDiag(…) (phiPlusMinus k H (p+q) (-q))`.

Writing `a := p+q ≥ 0` and `b := -q ≥ 1` for `phiPlusMinus`'s own arguments,
this file computes the explicit `k`-linear action of that left-hand side on a
basis single tuple `Finsupp.single c r` in `X_{a+1}`, transported into the
permutation module `k[(σ⌢τ) × (τ∘rev)]` via the codomain identification
`tensorIso (termIso, termIso) ≪≫ ofMulActionTensorIso` used to build
`phiPlusMinus`.

The result is the double sum over faces `i` (the positive-half differential
`termIso_d_ofNat`) and the `τ`-block (`phiPlusMinusFun`):

  `∑_i ∑_τ single ((c∘i.succAbove)⌢τ, τ∘rev) (r·(-1)^i)`.

This is the LHS normal form consumed by `cup-12-1-2-3-1-3`.

## Main declarations

* `groupCohomology.phiPlusMinus_d_single` — the LHS basis-tuple normal form above.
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
-- not leak downstream — exactly as the already-ported `CFT/Cup/DiagonalDifferential.lean` does.

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [hfinH : Finite H] [DecidableEq H]

include hfinH in
noncomputable local instance fintypeOfFiniteMixedLHS : Fintype H := Fintype.ofFinite H

open TateCohomology

local notation3 "X" => completeStandardComplex k H

/-- **LHS basis normal form of the interior mixed chain** (`cup:tate`, `q ≤ -2`).

For `a b : ℕ` with `1 ≤ b` (here `a = p+q ≥ 0`, `b = -q ≥ 1`), the left-hand
side of the interior branch of the chain identity, `X.d (a+1) a ≫ φ_{a,b}` with
`φ_{a,b} = phiPlusMinus k H a b`, acts on a basis single tuple
`Finsupp.single c r ∈ X_{a+1}` (transported into the permutation module by the
codomain identification `tensorIso (termIso, termIso) ≪≫ ofMulActionTensorIso`
used to define `phiPlusMinus`) as the explicit double sum over faces `i` and the
`τ`-block:

  `∑_{i} ∑_{τ} single ((c∘i.succAbove)⌢τ, τ∘rev) (r·(-1)^i)`.

Route: descend to the underlying `k`-linear maps (`Rep.hom_comp` /
`Representation.IntertwiningMap.comp_apply`), collapse the codomain iso
(`Rep.hom_inv_apply`), rewrite the positive-half differential
(`termIso_d_ofNat`), and unfold `phiPlusMinus`/`phiPlusMinusFun` +
`freeHom_hom_single`.

blueprint.tex `cup:tate` (proof, mixed degree formula, LHS ~lines 2045–2049). -/
theorem phiPlusMinus_d_single (a b : ℕ) (hb : 1 ≤ b)
    (c : Fin (a + 1 + 1) → H) (r : k) :
    (tensorIso (termIso k H ((a : ℤ) + b)) (termIso k H (-(b : ℤ)))
        ≪≫ ofMulActionTensorIso (k := k) (H := H)
            (Fin (termEntries ((a : ℤ) + b)) → H)
            (Fin (termEntries (-(b : ℤ))) → H)).hom.hom
      ((phiPlusMinus k H a b hb).hom
        (((completeStandardComplex k H).d ((a : ℤ) + 1) (a : ℤ)).hom
          ((termIso k H ((a : ℤ) + 1)).inv.hom (MonoidAlgebra.single c r))))
      = ∑ i : Fin (a + 1 + 1), ∑ τ : Fin b → H,
          MonoidAlgebra.single
            ( (fun j => Fin.append (c ∘ i.succAbove) τ
                (finCongr (termEntries_add_left_arity a b) j)),
              (fun j => τ (Fin.rev (finCongr (termEntries_neg_arity b hb) j))) )
            (r * (-1 : k) ^ (i : ℕ)) := by
  -- BUMP (B.1): the `X_n` / permutation-module carriers are `k[·]` (`MonoidAlgebra`
  -- structure); basis tuples are `MonoidAlgebra.single`.
  -- Descend `phiPlusMinus.hom` to its underlying `k`-linear composite and collapse
  -- the codomain iso against its inverse.
  rw [phiPlusMinus, Rep.hom_comp, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.comp_apply, Rep.hom_inv_apply]
  -- Rewrite the positive-half differential through `termIso` (`n = a`).
  rw [termIso_d_ofNat]
  -- `freeHom` is `k`-linear: push it through the face sum, then evaluate on each
  -- basis single via `freeHom_hom_single` and unfold `phiPlusMinusFun`.
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl (fun i _ => ?_))
  refine (freeHom_hom_single _ _ _ _ _).trans ?_
  unfold phiPlusMinusFun
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [MonoidAlgebra.smul_single', mul_one]

end groupCohomology
