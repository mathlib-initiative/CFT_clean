/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Diagonal

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferential

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferentialNeg

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferentialPos

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferentialSeam


/-!
# Generator-level composite-expansion lemmas for the `minusPlus` `p = -1` boundary

blueprint.tex `\label{cup:tate}` (proof, mixed degree formula, `p = -1` boundary).

Shared substrate for the `p = -1` boundary case of
`groupCohomology.diagonalφ_chain_minusPlus` (`CFT/Cup/Diagonal.lean:363`), scheduled by
the leaf task `cup-12-1-2-5-2`.  On that boundary (`p = -1`, `q = n + 1`) the
`(p,q)` occurrence is the `phiMinusPlus (p+q).toNat 1` branch, the `(p+1,q) =
(0,q)` neighbour crosses to the positive `phiNonneg` branch, and the
`(p,q+1) = (-1,q+1)` neighbour stays `phiMinusPlus q 1`.  The chain identity
`eq:cup-diag-chain` then reads, term by term, as three composites of these
families with the differential; this file *states* their evaluation on a domain
basis single tuple (proofs deferred).

The three composites, specialised to `p = -1`, `q = n + 1` (`σ : Fin (q+1) → H`
a domain basis single of `X_{p+q+1} = X_q`):

* `phiMinusPlus_dcomp_conj_d_single` — the **LHS composite**
  `X.d (p+q+1) (p+q) ≫ φ_{-1,q}` (differential first, on the positive-degree
  domain `X_{p+q+1} = X_{n+1}`): the positive Alexander–Whitney face-drop sum
  `termIso_conj_d_single`, each dropped tuple fed to the core transport
  `phiMinusPlus_hom_termIso_inv_single`.
* `phiNonneg_comp_seamTensorOne_termIso_inv_single` — the **term1 composite**
  `φ_{0,q} ≫ (X.d 0 (-1) ⊗ 𝟙)` (norm-seam differential on the *left* factor
  `X_0 → X_{-1}`): the front block is replaced by the `H`-norm sum of
  `termIso_d_seam`, tensored with the unchanged back block.
* `phiMinusPlus_comp_oneTensorD_termIso_inv_single` — the **term2 composite**
  `φ_{-1,q+1} ≫ (𝟙 ⊗ X.d (q+1) q)` (positive differential on the *right* factor
  `X_{q+1} → X_q`): the positive face-drop sum `termIso_conj_d_single`
  (`termIso_d_ofNat`) on the right tensor factor of the core transport.

## Reuse

`cup:tate` is a `build` node.  These lemmas are thin transports over the already
established evaluated pieces: `phiMinusPlus_hom_termIso_inv_single` /
`phiNonneg_hom_termIso_inv_single` (`groupCohomology.Diagonal`), the tensor
identification `ofMulActionTensorIso`, and the three differential-action
formulas `termIso_conj_d_single` / `termIso_d_seam` / `termIso_d_ofNat` of
`groupCohomology.DiagonalBasis` / `groupCohomology.DiagonalDifferential`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace groupCohomology

universe u

-- Route P (p15-finite-refactor-2): hypothesis binder [Fintype _] -> [Finite _];
-- enumerations required by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [Finite H] [DecidableEq H]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/Diagonal.lean` does.
noncomputable local instance fintypeOfFiniteMinusPlusBoundary : Fintype H := Fintype.ofFinite H

open TateCohomology

local notation3 "X" => completeStandardComplex k H

variable {H}

/-- **LHS composite `X.d (n+1) n ≫ φ_{-1,n+1}` on a domain basis single** (`p = -1`,
`q = n + 1`, so `p + q = n`, `p + q + 1 = n + 1`).

Pre-composing the mixed diagonal family `phiMinusPlus n 1` (`= φ_{-1,n+1}` after
reindexing) with the positive-degree differential on its domain `X_{n+1}` (the
top degree `X_{p+q+1}`) evaluates, on a domain basis single `single σ 1`
(`σ : Fin (n+2) → H`, transported through `termIso`), as the Alexander–Whitney
positive face-drop sum `termIso_conj_d_single`, each dropped tuple fed to the
core transport `phiMinusPlus_hom_termIso_inv_single` and expanded into its
`τ`-sum of pure tensors of the two factor basis tuples.

blueprint.tex `cup:tate` (proof, mixed degree formula, `p = -1` boundary, LHS term). -/
theorem phiMinusPlus_dcomp_conj_d_single (n : ℕ) (σ : Fin (n + 2) → H) :
    (phiMinusPlus k H n 1 (le_refl 1)).hom
        (((X).d ((n : ℤ) + 1) (n : ℤ)).hom
          ((termIso k H ((n : ℤ) + 1)).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ∑ i : Fin (n + 2), (Int.negOnePow (i : ℤ) : k) •
          ∑ τ : Fin 1 → H,
            ((termIso k H (-(1 : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (fun j => τ (finCongr (termEntries_neg_arity 1 (le_refl 1)) j)) (1 : k)))
              ⊗ₜ[k] ((termIso k H ((n : ℤ) + 1)).inv.hom
                (MonoidAlgebra.single
                  (fun j => Fin.append (fun j' => τ (Fin.rev j')) (faceDrop (H := H) i σ)
                    (finCongr (termEntries_add_right_arity n 1) j)) (1 : k))) := by
  -- Rewrite the positive-degree differential on the domain via `termIso_conj_d_single`.
  have hd := termIso_conj_d_single k H n σ
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
  have h2 := congrArg (fun x => (termIso k H (↑n : ℤ)).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  -- Bridge to the target's differential form (`↑(n+1)` and `(n : ℤ)+1` are defeq).
  have hbridge : ((X).d ((n : ℤ) + 1) (n : ℤ)).hom
        ((termIso k H ((n : ℤ) + 1)).inv.hom (MonoidAlgebra.single σ (1 : k)))
      = (termIso k H (↑n : ℤ)).inv.hom
          (∑ i : Fin (n + 2), (Int.negOnePow (i : ℤ) : k) •
            MonoidAlgebra.single
              ((faceDrop (H := H) i σ : Fin (termEntries (↑n : ℤ)) → H)) (1 : k)) := h2
  rw [hbridge]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, map_smul,
    phiMinusPlus_hom_termIso_inv_single k H n 1 (le_refl 1) (faceDrop (H := H) i σ)]
  rfl

/-- **term1 composite `φ_{0,q} ≫ (X.d 0 (-1) ⊗ 𝟙)` on a domain basis single**
(the `(p+1,q) = (0,q)` neighbour, `p = -1`).

Post-composing the positive diagonal family `phiNonneg 0 q` with the **norm-seam**
differential `X.d 0 (-1)` on its *left* (degree-`0`) tensor factor `X_0 → X_{-1}`
evaluates, on a domain basis single `single σ 1` (`σ : Fin (0 + q + 1) → H`,
transported through `termIso`), as the `H`-norm sum `termIso_d_seam` on the front
block (which has a single entry) — spread over the whole `H`-orbit with no
`(-1)^i` sign — tensored with the unchanged back block through `termIso`.

Combines `phiNonneg_hom_termIso_inv_single` with the norm-seam formula
`termIso_d_seam`.

blueprint.tex `cup:tate` (proof, `p = -1` boundary, norm-seam term). -/
theorem phiNonneg_comp_seamTensorOne_termIso_inv_single (q : ℕ)
    (σ : Fin (0 + q + 1) → H) :
    (MonoidalCategory.tensorHom ((X).d (0 : ℤ) (-1)) (𝟙 ((X).X (q : ℤ)))).hom
        ((phiNonneg k H 0 q).hom
          ((termIso k H (↑(0 + q))).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ((termIso k H (-(1 : ℤ))).inv.hom
            (Finset.univ.sum fun h : H => MonoidAlgebra.single (fun _ : Fin 1 => h) (1 : k)))
          ⊗ₜ[k] ((termIso k H (q : ℤ)).inv.hom
            (MonoidAlgebra.single (phiNonnegBasis (H := H) 0 q σ).2 (1 : k))) := by
  rw [phiNonneg_hom_termIso_inv_single, Rep.hom_tensorHom,
    Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ rfl
  have hd := termIso_d_seam k H (phiNonnegBasis (H := H) 0 q σ).1 (1 : k)
  have h2 := congrArg (fun x => (termIso k H (-(1 : ℤ))).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  exact h2

end groupCohomology
