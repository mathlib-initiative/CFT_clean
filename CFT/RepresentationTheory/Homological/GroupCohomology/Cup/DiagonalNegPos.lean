/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Diagonal

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferential

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferentialNeg

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalComposite

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferentialSeam


/-!
# `negPos` interior LHS basis-expansion helpers (`cup:tate`, mixed formula)

blueprint.tex `cup:tate` (proof, mixed degree formula, `negPos` interior).

This file provides the reusable basis-tuple expansion of the mixed diagonal
family `phiNegPos` (blueprint `φ_{-p-q,p}`) and, on top of it, the left-hand
side of the interior `negPos` chain identity

  `X.d (p+q+1) (p+q) ≫ reindexDiag(…) (phiNegPos …)`

evaluated on a single permutation-basis tuple of `X_{p+q+1}` in the
strict-negative regime `p + q ≤ -2`.

The two ingredients are already on `main`:

* the negative-degree differential expands into the dual **co-face / insertion**
  sum `groupCohomology.termIso_conj_d_negSucc_single` (from `cup-12-1-2-2-1`), and
* the diagonal family `phiNegPos` expands into the `τ`-sum
  `phiNegPos_hom_single` below (via `freeHom_hom_single` + `phiNegPos_f`).

## Main declarations

* `groupCohomology.phiNegPos_hom_single` — `phiNegPos` on a single domain basis tuple as
  the `τ`-sum of transported pure tensors.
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
noncomputable local instance fintypeOfFiniteNegPos : Fintype H := Fintype.ofFinite H

open TateCohomology

local notation3 "X" => completeStandardComplex k H

variable (p q : ℕ)

/-- **`φ_{-p-q,p}` on a single domain basis tuple.**  Evaluated on the image of a
permutation-basis tuple `σ = (σ₁,…,σ_q)` under the domain identification
`mixedDomainIso : X_{-q} ≅ k[H^q]`, the mixed diagonal family `phiNegPos`
expands into the finite `τ`-sum over `t : Fin p → H` of pure tensors
`(σ₁,…,σ_q,τ₁,…,τ_p) ⊗ (τ_p,…,τ₁,σ_q)`, transported factorwise through the
codomain identifications `mixedNegIso : X_{-p-q} ≅ k[H^{p+q}]` and
`mixedPosIso : X_p ≅ k[H^{p+1}]`.

This is the basis-tuple expansion of `phiNegPos` obtained by pushing
`freeHom_hom_single` (which turns the `freeHom` layer into `r • phiNegPos_f σ`,
the explicit `τ`-sum) through the tensor identification `ofMulActionTensorIso`
and the two factor transports.  It is the reusable substrate consumed by the
interior `negPos` chain identity (`cup-12-1-2-6-1`) and its LHS/RHS expansion
helpers.

blueprint.tex `cup:tate` (proof, `φ_{-p-q,p}` formula, line ~2043). -/
lemma phiNegPos_hom_single [NeZero q] (σ : Fin q → H) (r : k) :
    (phiNegPos k H p q).hom ((mixedDomainIso k H q).inv.hom (MonoidAlgebra.single σ r))
      = r • ∑ t : Fin p → H,
          ((mixedNegIso k H p q).inv.hom
              (MonoidAlgebra.single
                (fun i => Fin.append σ t (finCongr (Nat.add_comm p q) i)) (1 : k)))
            ⊗ₜ[k] ((mixedPosIso k H p).inv.hom
              (MonoidAlgebra.single (Fin.snoc (fun j => t j.rev) (sigmaLast q σ)) (1 : k))) := by
  simp only [phiNegPos, Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [Rep.hom_inv_apply, freeHom_hom_single, phiNegPos_f]
  rw [map_smul, map_sum, map_smul, map_sum]
  refine congrArg (r • ·) (Finset.sum_congr rfl (fun t _ => ?_))
  rw [ofMulActionTensorIso_inv_single, Rep.hom_tensorHom,
    Representation.IntertwiningMap.tensor_apply]

/-- **Integer-frame differential expansion at the adjacent negative pair.**
For a degree `i = Int.negSucc (n+1)` (so `i ≤ -2` and `i + 1 = Int.negSucc n`
is still in the strict-negative regime), the conjugated differential
`termIso.inv ≫ X.d (i+1) i ≫ termIso.hom` sends a single basis tuple
`c : Fin (n+1) → H` to the dual **co-face / insertion** double sum over insertion
positions `pos : Fin (n+2)` and inserted labels `τ : H`.

This is the integer-index spelling of `termIso_conj_d_negSucc_single`, obtained by
`subst`-ing the `negSucc` witness so that `X.d (i+1) i` and both `termIso` frames
reduce to their `negSucc` forms with **no** `termEntries`/`eqToHom` cast.  It is
the differential half of the interior `negPos` LHS expansion: composing it (via
`map_sum`) with the neighbour map `reindexDiag (phiNegPos …)` reduces the LHS to
an insertion sum of neighbour-`φ` values on basis singles, each of which then
expands by `phiNegPos_hom_single`.

blueprint.tex `cup:tate` (proof, degree bookkeeping). -/
lemma termEntries_pred_of_le (i : ℤ) (hi : i ≤ -2) :
    termEntries i = termEntries (i + 1) + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = Int.negSucc n := ⟨(-i - 1).toNat, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [termEntries_negSucc, show Int.negSucc (m + 1) + 1 = Int.negSucc m by rfl,
    termEntries_negSucc]

set_option maxRecDepth 4000 in
/-- **Integer-frame differential expansion at the adjacent negative pair.**
For a degree `i ≤ -2` (so `i + 1 ≤ -1` is still strict-negative), the conjugated
differential `termIso.inv ≫ X.d (i+1) i ≫ termIso.hom` sends a single basis tuple
`c : Fin (termEntries (i+1)) → H` to the dual co-face / insertion double sum over
insertion positions and inserted labels `τ : H`.  The `finCongr` reconciles the
indexing type `Fin (termEntries i)` of the codomain with the inserted length
`termEntries (i+1) + 1` (equal by `termEntries_pred_of_le`).

This is the integer-index spelling of `termIso_conj_d_negSucc_single`: it is the
differential half of the interior `negPos` LHS expansion, and composing it (via
`map_sum`) with the neighbour map `reindexDiag (phiNegPos …)` reduces the LHS to
an insertion sum of neighbour-`φ` values on basis singles, each of which then
expands by `phiNegPos_hom_single`.

blueprint.tex `cup:tate` (proof, `X_{-i} ≅ X_{i-1}`, negPos interior LHS). -/
lemma termIso_conj_d_negInt_single (i : ℤ) (hi : i ≤ -2)
    (c : Fin (termEntries (i + 1)) → H) (r : k) :
    ((termIso k H (i + 1)).inv ≫ (completeStandardComplex k H).d (i + 1) i
        ≫ (termIso k H i).hom).hom (MonoidAlgebra.single c r)
      = ∑ pos : Fin (termEntries (i + 1) + 1), ∑ τ : H,
          MonoidAlgebra.single
            (fun j : Fin (termEntries i) =>
              Fin.insertNth pos τ c (finCongr (termEntries_pred_of_le i hi) j))
            (r * (-1 : k) ^ (pos : ℕ)) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = Int.negSucc n := ⟨(-i - 1).toNat, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact termIso_conj_d_negSucc_single k H m c r

/-- **Interior `negPos` LHS on a single basis tuple.**  In the strict-negative
interior regime `p ≤ -1`, `0 ≤ q`, `p + q ≤ -2`, the left-hand side of the
interior `negPos` chain identity

  `X.d (p+q+1) (p+q) ≫ reindexDiag (phiNegPos k H q.toNat (-(p+q)).toNat)`

evaluated on a single permutation-basis tuple `c` of `X_{p+q+1}` expands into the
dual co-face / insertion double sum: over insertion positions `pos` and inserted
labels `τ`, the neighbour map `reindexDiag (phiNegPos …)` is applied to the
basis single of the inserted tuple `Fin.insertNth pos τ c` (with the signed
coefficient `r * (-1)^pos`).

This is the reusable LHS helper of `cup-12-1-2-6-1`: it fuses
`termIso_conj_d_negInt_single` (the differential half, integer frame) plus
`map_sum`/`Rep.hom_comp` linearity.  Each summand's inner
`reindexDiag (phiNegPos …)` on a basis single further expands through
`phiNegPos_hom_single` (after the `reindexDiag`/`mixedDomainIso` `eqToHom`
reconciliation), giving the fully explicit `τ`-sum consumed by the combinatorial
matching `cup-12-1-2-6-1-3`.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos interior LHS). -/
lemma diagonalφ_negPos_lhs_single (p q : ℤ) (hq : 0 ≤ q)
    (hs2 : p + q ≤ -2) [NeZero (-(p + q)).toNat]
    (c : Fin (termEntries (p + q + 1)) → H) (r : k) :
    ((completeStandardComplex k H).d (p + q + 1) (p + q) ≫
        reindexDiag k H (by omega) (by omega) (by omega)
          (phiNegPos k H q.toNat (-(p + q)).toNat)).hom
      ((termIso k H (p + q + 1)).inv.hom (MonoidAlgebra.single c r))
      = ∑ pos : Fin (termEntries (p + q + 1) + 1), ∑ τ : H,
          ((reindexDiag k H (by omega) (by omega) (by omega)
              (phiNegPos k H q.toNat (-(p + q)).toNat) :
                (completeStandardComplex k H).X (p + q) ⟶
                  (completeStandardComplex k H).X p ⊗ (completeStandardComplex k H).X q)).hom
            ((termIso k H (p + q)).inv.hom
              (MonoidAlgebra.single
                (fun j : Fin (termEntries (p + q)) =>
                  (Fin.insertNth pos τ c :
                    Fin (termEntries (p + q + 1) + 1) → H)
                    (finCongr (termEntries_pred_of_le (p + q) hs2) j))
                (r * (-1 : k) ^ (pos : ℕ)))) := by
  have hd : ((completeStandardComplex k H).d (p + q + 1) (p + q)).hom
        ((termIso k H (p + q + 1)).inv.hom (MonoidAlgebra.single c r))
      = (termIso k H (p + q)).inv.hom
          (∑ pos : Fin (termEntries (p + q + 1) + 1), ∑ τ : H,
            MonoidAlgebra.single
              (fun j : Fin (termEntries (p + q)) =>
                (Fin.insertNth pos τ c :
                    Fin (termEntries (p + q + 1) + 1) → H)
                    (finCongr (termEntries_pred_of_le (p + q) hs2) j))
              (r * (-1 : k) ^ (pos : ℕ))) := by
    have h := termIso_conj_d_negInt_single k H (p + q) (by omega) c r
    rw [Rep.hom_comp, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
      Representation.IntertwiningMap.comp_apply] at h
    rw [← h, Rep.inv_hom_apply]
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, hd]
  simp only [map_sum]

/-- **Integer-frame seam differential expansion.**  At the norm seam
`p + q + 1 = 0` (i.e. `i + 1 = 0`, `i = -1`), the conjugated differential
`termIso.inv ≫ X.d 0 (-1) ≫ termIso.hom` sends a single basis tuple
`single c r` of `X_0 = k[H^1]` to the norm sum `∑_{d} single d r` over all basis
tuples `d : Fin 1 → H`, independently of the input tuple `c`.

This is the integer-frame spelling of `termIso_seam_hom_single` (the seam
substrate, `cup-12-1-2-7-3`): it is the differential half of the boundary
`negPos` LHS expansion, where the domain differential is the norm seam rather
than `termIso_conj_d_negSucc_single`.  Composing it (via `map_sum`) with the
neighbour map `reindexDiag (phiNegPos …)` reduces the boundary LHS to a norm sum
of neighbour-`φ` values on basis singles.

blueprint.tex `cup:tate` (proof, seam `∂₀ = ε ≫ μ`, negPos boundary LHS). -/
lemma termIso_conj_d_seam_int_single (i : ℤ) (hi : i = -1)
    (c : Fin (termEntries (i + 1)) → H) (r : k) :
    ((termIso k H (i + 1)).inv ≫ (completeStandardComplex k H).d (i + 1) i
        ≫ (termIso k H i).hom).hom (MonoidAlgebra.single c r)
      = ∑ d : Fin (termEntries i) → H, MonoidAlgebra.single d r := by
  subst hi
  have hseam : ((termIso k H (-1 + 1)).inv ≫ (completeStandardComplex k H).d (-1 + 1) (-1)
        ≫ (termIso k H (-1)).hom).hom (MonoidAlgebra.single c (1 : k)) = seamNorm k H :=
    termIso_seam_hom_single k H c
  have key : ((termIso k H (-1 + 1)).inv ≫ (completeStandardComplex k H).d (-1 + 1) (-1)
        ≫ (termIso k H (-1)).hom).hom (MonoidAlgebra.single c r)
      = ∑ d : Fin 1 → H, MonoidAlgebra.single d r := by
    have hnorm : (r • seamNorm k H : MonoidAlgebra k (Fin 1 → H))
        = ∑ d : Fin 1 → H, MonoidAlgebra.single d r := by
      rw [seamNorm, Finset.smul_sum]
      exact Finset.sum_congr rfl fun d _ => by
        rw [MonoidAlgebra.smul_single', mul_one]
    rw [show MonoidAlgebra.single c r = r • MonoidAlgebra.single c (1 : k) by
          rw [MonoidAlgebra.smul_single', mul_one]]
    rw [map_smul, hseam]
    exact hnorm
  exact key

-- `hq` is part of the `port-source` statement (the regime hypothesis) but the proof
-- only needs `hp`, `hb`.
set_option linter.unusedVariables false in
/-- **Boundary `negPos` LHS on a single basis tuple (norm seam).**  In the
boundary regime `0 ≤ q`, `p ≤ -2`, `p + q = -1`, the left-hand side of the
boundary `negPos` chain identity

  `X.d (p+q+1) (p+q) ≫ reindexDiag (phiNegPos k H q.toNat (-(p+q)).toNat)`

evaluated on a single permutation-basis tuple `c` of `X_{p+q+1} = X_0` (the seam
domain) expands into the **norm sum**: over all basis tuples `d` of `X_{p+q}`,
the neighbour map `reindexDiag (phiNegPos …)` is applied to the basis single
`single d r`.

This is the reusable LHS helper of `cup-12-1-2-6-2`: it fuses
`termIso_conj_d_seam_int_single` (the seam differential half, integer frame) with
`map_sum`/`Rep.hom_comp` linearity.  Unlike the interior sibling
`diagonalφ_negPos_lhs_single` (which uses `termIso_conj_d_negInt_single` and a
dual co-face / insertion sum), here the domain differential is the norm seam, so
there is no signed insertion sum — only the plain norm sum over `d`.  Each
summand's inner `reindexDiag (phiNegPos …)` on a basis single further expands
through `phiNegPos_hom_single` (after the `reindexDiag`/`mixedDomainIso`
`eqToHom` reconciliation) in the combinatorial matching `cup-12-1-2-6-2-5`.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos seam LHS). -/
lemma diagonalφ_negPos_seam_lhs_single (p q : ℤ) (hq : 0 ≤ q) (hp : p ≤ -2)
    (hb : p + q = -1) [NeZero (-(p + q)).toNat]
    (c : Fin (termEntries (p + q + 1)) → H) (r : k) :
    ((completeStandardComplex k H).d (p + q + 1) (p + q) ≫
        reindexDiag k H (by omega) (by omega) (by omega)
          (phiNegPos k H q.toNat (-(p + q)).toNat)).hom
      ((termIso k H (p + q + 1)).inv.hom (MonoidAlgebra.single c r))
      = ∑ d : Fin (termEntries (p + q)) → H,
          ((reindexDiag k H (by omega) (by omega) (by omega)
              (phiNegPos k H q.toNat (-(p + q)).toNat) :
                (completeStandardComplex k H).X (p + q) ⟶
                  (completeStandardComplex k H).X p ⊗ (completeStandardComplex k H).X q)).hom
            ((termIso k H (p + q)).inv.hom (MonoidAlgebra.single d r)) := by
  have hd : ((completeStandardComplex k H).d (p + q + 1) (p + q)).hom
        ((termIso k H (p + q + 1)).inv.hom (MonoidAlgebra.single c r))
      = (termIso k H (p + q)).inv.hom
          (∑ d : Fin (termEntries (p + q)) → H, MonoidAlgebra.single d r) := by
    have h := termIso_conj_d_seam_int_single k H (p + q) (by omega) c r
    rw [Rep.hom_comp, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
      Representation.IntertwiningMap.comp_apply] at h
    rw [← h, Rep.inv_hom_apply]
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, hd]
  simp only [map_sum]

/-- **RHS neighbour `φ_{-p-q,p} ≫ (1 ⊗ ∂)` on a basis single** (positive/second
leg).  For `P = P₀ + 1 ≥ 1`, post-composing `phiNegPos` with the differential on
the *positive* (second) tensor factor `X_P` computes, on a basis single, as the
(unchanged, τ-summed) negative front factor tensored with the Alexander–Whitney
face-drop sum applied to the back positive tuple `Fin.snoc (τ.rev) σ_last`.
Combines `phiNegPos_hom_mixedDomainIso_inv_single` with `termIso_conj_d_single`.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos interior RHS). -/
theorem phiNegPos_comp_oneTensorD_mixedDomainIso_inv_single
    (P₀ Q : ℕ) [NeZero Q] (σ : Fin Q → H) :
    (MonoidalCategory.tensorHom
          (𝟙 ((X).X (-(↑(P₀ + 1) : ℤ) - (↑Q : ℤ))))
          ((X).d (↑(P₀ + 1) : ℤ) (↑P₀ : ℤ))).hom
        ((phiNegPos k H (P₀ + 1) Q).hom
          ((mixedDomainIso k H Q).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ∑ t : Fin (P₀ + 1) → H,
          ((mixedNegIso k H (P₀ + 1) Q).inv.hom (MonoidAlgebra.single
              (fun i => Fin.append σ t (finCongr (Nat.add_comm (P₀ + 1) Q) i)) (1 : k)))
            ⊗ₜ[k] ((termIso k H (↑P₀ : ℤ)).inv.hom
              (∑ i : Fin (P₀ + 2), (Int.negOnePow (i : ℤ) : k) •
                MonoidAlgebra.single
                  (faceDrop (H := H) i (Fin.snoc (fun j => t j.rev) (sigmaLast Q σ)))
                  (1 : k))) := by
  rw [phiNegPos_hom_mixedDomainIso_inv_single, map_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) rfl ?_
  -- The second (positive) factor: push the differential through `termIso`
  -- via `termIso_conj_d_single` (mixedPosIso = termIso in nonneg degree).
  change ((X).d (↑(P₀ + 1) : ℤ) (↑P₀ : ℤ)).hom
        ((termIso k H (↑(P₀ + 1) : ℤ)).inv.hom
          (MonoidAlgebra.single (Fin.snoc (fun j => t j.rev) (sigmaLast Q σ)) (1 : k))) = _
  have hd := termIso_conj_d_single k H P₀ (Fin.snoc (fun j => t j.rev) (sigmaLast Q σ))
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
  have h2 := congrArg (fun x => (termIso k H (↑P₀ : ℤ)).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  exact h2

/-- **RHS neighbour `φ_{-p-q,p} ≫ (∂ ⊗ 𝟙)` on a basis single** (negative/first
leg).  For `Q ≥ 1`, post-composing `phiNegPos` with the differential on the
*negative* (first) tensor factor `X_{-P-Q}` computes, on a domain basis single
`single σ 1` (transported through `mixedDomainIso`), as the `τ`-sum whose
*right* (positive) factor is the unchanged back positive tuple
`Fin.snoc (τ.rev) σ_last` (through `mixedPosIso`) and whose *left* factor is the
co-face / insertion sum of `mixedNegIso_conj_d_single` applied to the front
negative tuple `Fin.append σ t` (through `mixedNegIso P (Q+1)`).

This is the negative, first-factor companion of
`phiNegPos_comp_oneTensorD_mixedDomainIso_inv_single`.  Combines the core
transport `phiNegPos_hom_mixedDomainIso_inv_single` with
`mixedNegIso_conj_d_single` (which itself bridges the `mixedNegIso = termIso ≪≫
eqToIso` reindex and the `Int.negSucc` degree conversion, so no fresh `eqToIso`-
on-single bookkeeping is needed here).

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos interior RHS
negative leg). -/
theorem phiNegPos_comp_dTensorOne_mixedDomainIso_inv_single
    (P Q : ℕ) [NeZero Q] (σ : Fin Q → H) :
    (MonoidalCategory.tensorHom
          ((X).d (-(↑P : ℤ) - (↑Q : ℤ)) (-(↑P : ℤ) - ((Q + 1 : ℕ) : ℤ)))
          (𝟙 ((X).X (↑P : ℤ)))).hom
        ((phiNegPos k H P Q).hom
          ((mixedDomainIso k H Q).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ∑ t : Fin P → H,
          ((mixedNegIso k H P (Q + 1)).inv.hom
              (∑ pos : Fin (P + Q + 1), ∑ τ : H,
                MonoidAlgebra.single
                  (Fin.insertNth pos τ
                    (fun i => Fin.append σ t (finCongr (Nat.add_comm P Q) i)))
                  ((1 : k) * (-1 : k) ^ (pos : ℕ))))
            ⊗ₜ[k] ((mixedPosIso k H P).inv.hom
              (MonoidAlgebra.single (Fin.snoc (fun j => t j.rev) (sigmaLast Q σ)) (1 : k))) := by
  rw [phiNegPos_hom_mixedDomainIso_inv_single, map_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ rfl
  -- The first (negative) factor: push the differential through `mixedNegIso`
  -- via `mixedNegIso_conj_d_single` (the co-face insertion sum).
  have hd := mixedNegIso_conj_d_single k P Q
    (fun i => Fin.append σ t (finCongr (Nat.add_comm P Q) i)) (1 : k)
  have h2 := congrArg (fun x => (mixedNegIso k H P (Q + 1)).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  exact h2

/-- **RHS neighbour `φ_{-1,0} ≫ (1 ⊗ ∂)` on a basis single — corner seam regime.**

Corner case `p = q = -1` of the negative chain identity: post-composing
`phiNegPos k H 0 1 : X_{-1} ⟶ X_{-1} ⊗ X_0` with the differential on the
*positive* (second) tensor factor `X_0` computes, on a domain basis single
`single σ 1` (`σ : Fin 1 → H`, transported through `mixedDomainIso`), as the
(unchanged) negative front factor tensored with the **norm seam**
`X.d 0 (-1)` applied to the back factor.  Because the second factor sits at
degree `0`, `X.d 0 (-1)` is the norm seam `termIso_seam_hom_single`, whose value
`seamNorm = ∑_d single d 1` is independent of the input tuple; there is thus no
`(-1)^i` sign and the result is the explicit sum of tensor singles over the whole
`H`-orbit `d : Fin 1 → H` (and the singleton `t : Fin 0 → H`).

This is the second right-hand-side helper feeding the corner case
`cup-12-1-2-2-4` of `diagonalφ_chain_neg`; it mirrors the positive-leg interior
helper `phiNegPos_comp_oneTensorD_mixedDomainIso_inv_single` and the first-leg
seam helper `phiPosNeg_comp_dcomp_seam_single`.

blueprint.tex `cup:tate` (proof, mixed formula `φ_{-p-q,p}`; seam `∂₀ = ε ≫ μ`). -/
theorem phiNegPos_comp_oneTensorD_seam_single (σ : Fin 1 → H) :
    (MonoidalCategory.tensorHom
          (𝟙 ((X).X (-(↑(0 : ℕ) : ℤ) - (↑(1 : ℕ) : ℤ))))
          ((X).d (0 : ℤ) (-1))).hom
        ((phiNegPos k H 0 1).hom
          ((mixedDomainIso k H 1).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ∑ t : Fin 0 → H, ∑ d : Fin 1 → H,
          ((mixedNegIso k H 0 1).inv.hom (MonoidAlgebra.single
              (fun i => Fin.append σ t (finCongr (Nat.add_comm 0 1) i)) (1 : k)))
            ⊗ₜ[k] ((termIso k H (-1 : ℤ)).inv.hom (MonoidAlgebra.single d (1 : k))) := by
  rw [phiNegPos_hom_single, one_smul, map_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  -- The second (positive) factor sits at degree `0`; `X.d 0 (-1)` is the norm seam.
  have hseam : ((X).d (0 : ℤ) (-1)).hom
        ((mixedPosIso k H 0).inv.hom
          (MonoidAlgebra.single (Fin.snoc (fun j : Fin 0 => t j.rev) (sigmaLast 1 σ)) (1 : k)))
      = (termIso k H (-1 : ℤ)).inv.hom (seamNorm k H) := by
    have hd := termIso_seam_hom_single k H
      (Fin.snoc (fun j : Fin 0 => t j.rev) (sigmaLast 1 σ))
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
    have h2 := congrArg (fun x => (termIso k H (-1 : ℤ)).inv.hom x) hd
    rw [Rep.inv_hom_apply] at h2
    exact h2
  have hsum : (termIso k H (-1 : ℤ)).inv.hom (seamNorm k H)
      = ∑ d : Fin 1 → H, (termIso k H (-1 : ℤ)).inv.hom (MonoidAlgebra.single d (1 : k)) := by
    rw [seamNorm]
    exact map_sum ((termIso k H (-1 : ℤ)).inv.hom) (fun d => MonoidAlgebra.single d (1 : k))
      Finset.univ
  rw [hseam, hsum, TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl (fun d _ => rfl)

/-- **RHS term-1 neighbour `φ_{-Q,0} ≫ (X.d ⊗ 𝟙)` on a basis single — negPos
boundary, negative left factor.**

Boundary regime `p ≤ -2`, `0 ≤ q`, `p + q = -1`.  The first (`(p+1,q)`) neighbour
of the `negPos` chain crosses to the `phiMinusPlus` branch as
`phiMinusPlus k H 0 Q` with `Q = -(p+1) = q ≥ 1` (writing `Q = n+1`); its
domain is `X_0` and its codomain is `X_{-Q} ⊗ X_{Q}` (`= X_{p+1} ⊗ X_q` after
reindexing).  The chain post-composes this with the differential on the *left*
tensor factor `X_{p+1} → X_p`, which — since `p ≤ -2` (so `p+1 = -Q ≤ -1`) — is
the strictly-negative differential `X.d (negSucc n) (negSucc (n+1))`.

On a domain basis single `single c 1` (`c : Fin (termEntries 0) → H`,
transported through `termIso`) the composite therefore expands into the `τ`-sum
(`phiMinusPlus_hom_termIso_inv_single`) whose *left* factor is the dual co-face /
insertion double sum `termIso_conj_d_negSucc_single` (over insertion positions
`pos` and inserted labels `ν`) applied to the front `τ`-block, tensored with the
unchanged back block.  Mirrors the boundary-file helper
`phiMinusPlus_comp_oneTensorD_termIso_inv_single` but with the differential on
the negative *left* factor.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos seam RHS, term 1). -/
theorem phiMinusPlus_comp_dTensorOne_termIso_inv_zero_single (n : ℕ)
    (c : Fin (0 + 1) → H) :
    (MonoidalCategory.tensorHom
          ((X).d (-((n + 1 : ℕ) : ℤ)) (Int.negSucc (n + 1)))
          (𝟙 ((X).X (((0 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ))))).hom
        ((phiMinusPlus k H 0 (n + 1) (by omega)).hom
          ((termIso k H ((0 : ℕ) : ℤ)).inv.hom (MonoidAlgebra.single c (1 : k))))
      = ∑ τ : Fin (n + 1) → H,
          ((termIso k H (Int.negSucc (n + 1))).inv.hom
              (∑ pos : Fin (n + 1 + 1), ∑ ν : H,
                MonoidAlgebra.single
                  (Fin.insertNth pos ν
                    (fun i => τ (finCongr (termEntries_neg_arity (n + 1) (by omega)) i)))
                  ((1 : k) * (-1 : k) ^ (pos : ℕ))))
            ⊗ₜ[k] ((termIso k H (((0 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ))).inv.hom
              (MonoidAlgebra.single
                (fun i => Fin.append (fun j => τ (Fin.rev j)) c
                  (finCongr (termEntries_add_right_arity 0 (n + 1)) i)) (1 : k))) := by
  -- The primed restatement types the tuple as `Fin (0 + 1) → H`, so plain `rw` matches
  -- (the unprimed lemma's `Fin (termEntries ↑0) → H` only unifies at `default`).
  rw [phiMinusPlus_hom_termIso_inv_single']
  rw [map_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ rfl
  -- The left (negative-degree) factor: push the differential through `termIso`
  -- via `termIso_conj_d_negSucc_single`.
  have hd := termIso_conj_d_negSucc_single k H n
    (fun i => τ (finCongr (termEntries_neg_arity (n + 1) (by omega)) i)) (1 : k)
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
  have h2 := congrArg (fun x => (termIso k H (Int.negSucc (n + 1))).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  exact h2

/-- **Native-frame positive face-drop transport for `phiMinusPlus 0 (n+1)`.**

The positive right-factor differential produced by `phiMinusPlus 0 (n+1)` has
domain degree the native `↑0 + ↑(n+1)` frame, which is only *propositionally*
(not definitionally) `↑(n+1)`.  This variant of `termIso_conj_d_single` takes the
domain degree `i` and the frame witnesses `hi : i = ↑(n+1)` and
`hh : termEntries i = n+2` as hypotheses, then `subst`s the frame so the positive
face-drop formula applies at the clean `↑(n+1)` frame.  The `finCongr hh` in the
domain tuple is definitionally the identity once `i` is substituted, so the whole
statement reduces to `termIso_conj_d_single k H n σ`.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos seam RHS, term 2). -/
lemma termIso_conj_d_posInt_zero_single (n : ℕ) (i : ℤ) (hi : i = ((n + 1 : ℕ) : ℤ))
    (hh : termEntries i = n + 2) (σ : Fin (n + 2) → H) :
    ((completeStandardComplex k H).d i (n : ℤ)).hom
        ((termIso k H i).inv.hom
          (MonoidAlgebra.single (fun l : Fin (termEntries i) => σ (finCongr hh l)) (1 : k)))
      = (termIso k H (n : ℤ)).inv.hom
          (∑ j : Fin (n + 2), (Int.negOnePow (j : ℤ) : k) •
            MonoidAlgebra.single (faceDrop (H := H) j σ) (1 : k)) := by
  subst hi
  have h := termIso_conj_d_single k H n σ
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at h
  have h2 := congrArg (fun x => (termIso k H (n : ℤ)).inv.hom x) h
  rw [Rep.inv_hom_apply] at h2
  exact h2

/-- **RHS term-2 neighbour `φ_{-(Q),0} ≫ (𝟙 ⊗ X.d)` on a basis single — negPos
boundary, positive right factor.**

Boundary regime `p ≤ -2`, `0 ≤ q`, `p + q = -1` (so in this branch `q ≥ 1`).
The second (`(p,q+1)`) neighbour of the `negPos` chain crosses to the
`phiMinusPlus` branch as `phiMinusPlus k H 0 Q` with `Q = -p = q+1 ≥ 2`
(writing `Q = n+1`, `n = q ≥ 1`); its domain is `X_0` and its codomain is
`X_{-Q} ⊗ X_{Q}` (`= X_p ⊗ X_{q+1}` after reindexing).  The chain post-composes
this with the differential on the *right* tensor factor `X_{q+1} → X_q`, which —
since `q ≥ 1` (so `q+1 ≥ 2`) — is the positive Alexander–Whitney face-drop
differential `X.d (n+1) n`.

On a domain basis single `single c 1` (`c : Fin (termEntries 0) → H`,
transported through `termIso`) the composite expands into the `τ`-sum
(`phiMinusPlus_hom_termIso_inv_single`) whose *right* factor is the positive
face-drop sum `termIso_conj_d_single` (`termIso_d_ofNat`) applied to the back
block `(τ_Q,…,τ₁)`, tensored with the unchanged front `τ`-block.  Mirrors the
boundary-file helper `phiMinusPlus_comp_oneTensorD_termIso_inv_single` but with
the positive family `p`-argument specialised to `0`.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos seam RHS, term 2). -/
theorem phiMinusPlus_comp_oneTensorD_termIso_inv_zero_single (n : ℕ)
    (c : Fin 1 → H) :
    (MonoidalCategory.tensorHom
          (𝟙 ((X).X (-((n + 1 : ℕ) : ℤ))))
          ((X).d (((0 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ)) (n : ℤ))).hom
        ((phiMinusPlus k H 0 (n + 1) (by omega)).hom
          ((termIso k H ((0 : ℕ) : ℤ)).inv.hom (MonoidAlgebra.single c (1 : k))))
      = ∑ τ : Fin (n + 1) → H,
          ((termIso k H (-((n + 1 : ℕ) : ℤ))).inv.hom
              (MonoidAlgebra.single
                (fun i => τ (finCongr (termEntries_neg_arity (n + 1) (by omega)) i)) (1 : k)))
            ⊗ₜ[k] ((termIso k H (n : ℤ)).inv.hom
              (∑ i : Fin (n + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
                MonoidAlgebra.single
                  (faceDrop (H := H) i
                    (Fin.append (fun j' : Fin (n + 1) => τ (Fin.rev j')) c :
                      Fin (n + 1 + 1) → H)) (1 : k))) := by
  -- The primed restatement types the tuple as `Fin (0 + 1) → H`, so plain `rw` matches
  -- (the unprimed lemma's `Fin (termEntries ↑0) → H` only unifies at `default`).
  rw [phiMinusPlus_hom_termIso_inv_single']
  rw [map_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) rfl ?_
  -- The right (positive-degree) factor: push the differential through `termIso`
  -- via `termIso_conj_d_single` on the back block.  The differential's domain
  -- degree is the native `↑0 + ↑(n+1)` frame of `phiMinusPlus 0 (n+1)`, which is
  -- propositionally (but not definitionally) `↑(n+1)`; the frame-carrying variant
  -- `termIso_conj_d_posInt_zero_single` `subst`s the frame witness so the
  -- positive face-drop formula applies at the clean `↑(n+1)` frame, absorbing the
  -- `finCongr` in the domain tuple (definitionally the identity after `subst`).
  exact termIso_conj_d_posInt_zero_single k H n _ (by push_cast; ring)
    (termEntries_add_right_arity 0 (n + 1))
    ((Fin.append (fun j' : Fin (n + 1) => τ (Fin.rev j')) c : Fin (n + 1 + 1) → H))

omit [Finite H] [DecidableEq H] in
/-- **`eqToHom` (degree-arity) transport on a permutation-basis single.**  The
`eqToHom` induced by an equality `a = b` of tuple-arities acts on a basis single
`single σ r` (`σ : Fin a → H`) by reindexing the tuple along `finCongr` into
`k[H^b]`.  Pure `Finsupp`/`eqToHom` bookkeeping, the atom underlying the
`termIso ↔ mixedDomainIso` frame reconciliation.

blueprint.tex `cup:tate` (proof, degree-arity transport, negPos interior frame). -/
lemma eqToHom_ofMulAction_single_smul {a b : ℕ} (h : a = b) (σ : Fin a → H) (r : k) :
    (eqToHom (congrArg (fun n => Rep.ofMulAction k H (Fin n → H)) h)).hom
        (MonoidAlgebra.single σ r)
      = MonoidAlgebra.single (fun i => σ (finCongr h.symm i)) r := by
  subst h
  simp [finCongr]

/-- **Frame reconciliation `reindexDiag(phiNegPos) ↔ phiNegPos` on a basis single.**
The interior `negPos` LHS helper `diagonalφ_negPos_lhs_single` works in the
`reindexDiag`/`termIso` frame, while the RHS neighbour helpers work in the
`mixedDomainIso`/`mixedNegIso`/`mixedPosIso` frame.  This lemma bridges the two:
`reindexDiag (phiNegPos P Q)` evaluated on a `termIso.inv (single c r)` basis
tuple equals `phiNegPos P Q` evaluated on the corresponding
`mixedDomainIso.inv (single c' r)` basis single (`c'` the arity-reindexed tuple),
transported through the two codomain factor `eqToHom`s of `reindexDiag`.  Pure
transport identity, no new mathematics.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos interior frame
reconciliation). -/
lemma reindexDiag_phiNegPos_termIso_inv_single (P Q : ℕ) [NeZero Q]
    (A' B' C' : ℤ) (hA : A' = -(Q : ℤ)) (hB : -(P : ℤ) - (Q : ℤ) = B') (hC : (P : ℤ) = C')
    (c : Fin (termEntries A') → H) (r : k) :
    (reindexDiag k H hA hB hC (phiNegPos k H P Q)).hom
        ((termIso k H A').inv.hom (MonoidAlgebra.single c r))
      = (MonoidalCategory.tensorHom (eqToHom (congrArg (completeStandardComplex k H).X hB))
            (eqToHom (congrArg (completeStandardComplex k H).X hC))).hom
          ((phiNegPos k H P Q).hom
            ((mixedDomainIso k H Q).inv.hom
              (MonoidAlgebra.single
                (fun i : Fin Q =>
                  c (finCongr (show Q = termEntries A' by rw [hA, termEntries_neg]) i))
                r))) := by
  have hh : Q = termEntries A' := by rw [hA, termEntries_neg]
  subst hA hB hC
  have key : (mixedDomainIso k H Q).hom.hom
        ((termIso k H (-(Q : ℤ))).inv.hom (MonoidAlgebra.single c r))
      = MonoidAlgebra.single (fun i => c (finCongr hh i)) r := by
    rw [mixedDomainIso, Iso.trans_hom, Rep.hom_comp,
      Representation.IntertwiningMap.comp_apply, Rep.hom_inv_apply, eqToIso.hom]
    exact eqToHom_ofMulAction_single_smul k H (termEntries_neg Q) c r
  have hbridge : (termIso k H (-(Q : ℤ))).inv.hom (MonoidAlgebra.single c r)
      = (mixedDomainIso k H Q).inv.hom
          (MonoidAlgebra.single (fun i => c (finCongr hh i)) r) := by
    have := congrArg (fun x => (mixedDomainIso k H Q).inv.hom x) key
    rw [Rep.inv_hom_apply] at this
    exact this
  rw [reindexDiag]
  simp only [eqToHom_refl, Category.id_comp, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply, hbridge]

/-- **Interior `negPos` LHS fully expanded into the reconciled `termIso`/mixed
frame on basis singles.**  Starting from the signed Alexander–Whitney insertion
double sum produced by `diagonalφ_negPos_lhs_single`, this lemma rewrites the
inner `reindexDiag (phiNegPos q.toNat (-(p+q)).toNat)` applied to each
`termIso.inv (single (insertNth pos τ c) …)` basis single into the reconciled
frame of `reindexDiag_phiNegPos_termIso_inv_single`: `phiNegPos` applied to the
corresponding `mixedDomainIso.inv` basis single, transported through the two
codomain factor `eqToHom`s.  The abstract-degree `.toNat` casts
(`q.toNat`, `(-(p+q)).toNat`) are reconciled by `omega` inside the frame lemma;
this is the interior sibling of the boundary step at the top of
`diagonalφ_chain_negPos`.

Each inner `phiNegPos (…).hom (mixedDomainIso.inv (single …))` is then further
expanded by `phiNegPos_hom_single` into the explicit `t`-sum of transported pure
tensors (`mixedNegIso`/`mixedPosIso` singles), so the whole interior LHS lands in
the fully expanded mixed-frame insertion sum consumed by the combinatorial
matching.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos interior LHS
termIso-frame transport). -/
lemma diagonalφ_chain_negPos_interior_lhs_termIso_single (p q : ℤ) (hq : 0 ≤ q)
    (hs2 : p + q ≤ -2) [NeZero (-(p + q)).toNat]
    (c : Fin (termEntries (p + q + 1)) → H) (r : k) :
    (∑ pos : Fin (termEntries (p + q + 1) + 1), ∑ τ : H,
        ((reindexDiag k H (by omega) (by omega) (by omega)
            (phiNegPos k H q.toNat (-(p + q)).toNat) :
              (completeStandardComplex k H).X (p + q) ⟶
                (completeStandardComplex k H).X p ⊗ (completeStandardComplex k H).X q)).hom
          ((termIso k H (p + q)).inv.hom
            (MonoidAlgebra.single
              (fun j : Fin (termEntries (p + q)) =>
                (Fin.insertNth pos τ c :
                  Fin (termEntries (p + q + 1) + 1) → H)
                  (finCongr (termEntries_pred_of_le (p + q) hs2) j))
              (r * (-1 : k) ^ (pos : ℕ)))))
      = ∑ pos : Fin (termEntries (p + q + 1) + 1), ∑ τ : H,
          (MonoidalCategory.tensorHom
              (eqToHom (congrArg (completeStandardComplex k H).X
                (show -(q.toNat : ℤ) - ((-(p + q)).toNat : ℤ) = p by omega)))
              (eqToHom (congrArg (completeStandardComplex k H).X
                (show (q.toNat : ℤ) = q by omega)))).hom
            ((r * (-1 : k) ^ (pos : ℕ)) •
              ∑ t : Fin q.toNat → H,
                ((mixedNegIso k H q.toNat (-(p + q)).toNat).inv.hom
                    (MonoidAlgebra.single
                      (fun i => Fin.append
                        (fun i : Fin (-(p + q)).toNat =>
                          (fun j : Fin (termEntries (p + q)) =>
                            (Fin.insertNth pos τ c :
                              Fin (termEntries (p + q + 1) + 1) → H)
                              (finCongr (termEntries_pred_of_le (p + q) hs2) j))
                            (finCongr
                              ((termEntries_neg (-(p + q)).toNat).symm.trans
                                (congrArg termEntries
                                  (show (-((-(p + q)).toNat : ℤ)) = p + q by omega))) i))
                        t (finCongr (Nat.add_comm q.toNat (-(p + q)).toNat) i))
                      (1 : k)))
                  ⊗ₜ[k] ((mixedPosIso k H q.toNat).inv.hom
                    (MonoidAlgebra.single
                      (Fin.snoc (fun j => t j.rev)
                        (sigmaLast (-(p + q)).toNat
                          (fun i : Fin (-(p + q)).toNat =>
                            (fun j : Fin (termEntries (p + q)) =>
                              (Fin.insertNth pos τ c :
                                Fin (termEntries (p + q + 1) + 1) → H)
                                (finCongr (termEntries_pred_of_le (p + q) hs2) j))
                              (finCongr
                                ((termEntries_neg (-(p + q)).toNat).symm.trans
                                  (congrArg termEntries
                                    (show (-((-(p + q)).toNat : ℤ)) = p + q by omega))) i))))
                      (1 : k)))) := by
  refine Finset.sum_congr rfl (fun pos _ => Finset.sum_congr rfl (fun τ _ => ?_))
  rw [reindexDiag_phiNegPos_termIso_inv_single k H q.toNat (-(p + q)).toNat
    (p + q) p q (by omega) (by omega) (by omega), phiNegPos_hom_single]

/-- **Negative-leg neighbour composite in the interior-branch frame.**  The
`(p+1, q)` neighbour term of `diagonalφ_chain_negPos` (interior branch), namely
`reindexDiag (phiNegPos P Q) ≫ (X.d B' Bd' ⊗ 𝟙 X_{C'})` on a
`termIso.inv (single c 1)` basis tuple, equals the negative-leg mixed-frame RHS
helper `phiNegPos_comp_dTensorOne_mixedDomainIso_inv_single` transported through
the codomain factor `eqToHom`s.  Combines
`reindexDiag_phiNegPos_termIso_inv_single` with tensor-bifunctoriality.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos interior RHS
term-1 frame). -/
lemma reindexDiag_phiNegPos_comp_dTensorOne_termIso_inv_single (P Q : ℕ) [NeZero Q]
    (A' B' C' Bd' : ℤ) (hA : A' = -(Q : ℤ)) (hB : -(P : ℤ) - (Q : ℤ) = B')
    (hC : (P : ℤ) = C') (hBd : -(P : ℤ) - ((Q + 1 : ℕ) : ℤ) = Bd')
    (c : Fin (termEntries A') → H) :
    (reindexDiag k H hA hB hC (phiNegPos k H P Q)
        ≫ MonoidalCategory.tensorHom ((completeStandardComplex k H).d B' Bd')
            (𝟙 ((completeStandardComplex k H).X C'))).hom
        ((termIso k H A').inv.hom (MonoidAlgebra.single c (1 : k)))
      = (MonoidalCategory.tensorHom (eqToHom (congrArg (completeStandardComplex k H).X hBd))
            (eqToHom (congrArg (completeStandardComplex k H).X hC))).hom
          ((MonoidalCategory.tensorHom
              ((completeStandardComplex k H).d (-(P : ℤ) - (Q : ℤ))
                (-(P : ℤ) - ((Q + 1 : ℕ) : ℤ)))
              (𝟙 ((completeStandardComplex k H).X (P : ℤ)))).hom
            ((phiNegPos k H P Q).hom
              ((mixedDomainIso k H Q).inv.hom
                (MonoidAlgebra.single
                  (fun i : Fin Q =>
                    c (finCongr (show Q = termEntries A' by rw [hA, termEntries_neg]) i))
                  (1 : k))))) := by
  subst hB hBd hC
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    reindexDiag_phiNegPos_termIso_inv_single k H P Q]
  simp only [eqToHom_refl, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_whiskerRight, Rep.hom_id,
    Representation.IntertwiningMap.id_apply]

/-- **Positive-leg neighbour composite in the interior-branch frame.**  The
`(p, q+1)` neighbour term of `diagonalφ_chain_negPos` (interior branch), namely
`reindexDiag (phiNegPos (P₀+1) Q) ≫ (𝟙 X_{B'} ⊗ X.d C' Cd')` on a
`termIso.inv (single c 1)` basis tuple, equals the positive-leg mixed-frame RHS
helper `phiNegPos_comp_oneTensorD_mixedDomainIso_inv_single` transported through
the codomain factor `eqToHom`s.  Combines
`reindexDiag_phiNegPos_termIso_inv_single` with tensor-bifunctoriality.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos interior RHS
term-2 frame). -/
lemma reindexDiag_phiNegPos_comp_oneTensorD_termIso_inv_single (P₀ Q : ℕ) [NeZero Q]
    (A' B' C' Cd' : ℤ) (hA : A' = -(Q : ℤ)) (hB : -((P₀ + 1 : ℕ) : ℤ) - (Q : ℤ) = B')
    (hC : ((P₀ + 1 : ℕ) : ℤ) = C') (hCd : ((P₀ : ℕ) : ℤ) = Cd')
    (c : Fin (termEntries A') → H) :
    (reindexDiag k H hA hB hC (phiNegPos k H (P₀ + 1) Q)
        ≫ MonoidalCategory.tensorHom (𝟙 ((completeStandardComplex k H).X B'))
            ((completeStandardComplex k H).d C' Cd')).hom
        ((termIso k H A').inv.hom (MonoidAlgebra.single c (1 : k)))
      = (MonoidalCategory.tensorHom (eqToHom (congrArg (completeStandardComplex k H).X hB))
            (eqToHom (congrArg (completeStandardComplex k H).X hCd))).hom
          ((MonoidalCategory.tensorHom
              (𝟙 ((completeStandardComplex k H).X (-((P₀ + 1 : ℕ) : ℤ) - (Q : ℤ))))
              ((completeStandardComplex k H).d ((P₀ + 1 : ℕ) : ℤ) ((P₀ : ℕ) : ℤ))).hom
            ((phiNegPos k H (P₀ + 1) Q).hom
              ((mixedDomainIso k H Q).inv.hom
                (MonoidAlgebra.single
                  (fun i : Fin Q =>
                    c (finCongr (show Q = termEntries A' by rw [hA, termEntries_neg]) i))
                  (1 : k))))) := by
  subst hB hC hCd
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    reindexDiag_phiNegPos_termIso_inv_single k H (P₀ + 1) Q]
  simp only [eqToHom_refl, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_whiskerRight, Rep.hom_id,
    Representation.IntertwiningMap.id_apply]

/-- **Caller-friendly primed positive-leg term-2 frame helper on `phiNegPos P Q`.**
The unprimed `reindexDiag_phiNegPos_comp_oneTensorD_termIso_inv_single` is stated
on `phiNegPos (P₀+1) Q`; the `negPos` interior positive `(p,q+1)` neighbour
arrives with index `(q+1).toNat`, which is not syntactically `q.toNat + 1`.  This
restatement takes `P` as a plain variable with `[NeZero P]` (so `P` unifies with
`(q+1).toNat`) and keeps the positive-factor differential degrees abstract
(`C' Cd' : ℤ`, `hC : (P:ℤ) = C'`, `hCd : (P:ℤ) - 1 = Cd'`) so the caller's
`X.d (q+1) q` matches directly.  Proved by the same core-transport route as the
unprimed lemma via `reindexDiag_phiNegPos_termIso_inv_single k H P Q`, which
already supports a plain `P`.

blueprint.tex `cup:tate` (proof, negPos interior positive leg, index transport). -/
lemma reindexDiag_phiNegPos_comp_oneTensorD_termIso_inv_single' (P Q : ℕ)
    [NeZero P] [NeZero Q]
    (A' B' C' Cd' : ℤ) (hA : A' = -(Q : ℤ)) (hB : -((P : ℕ) : ℤ) - (Q : ℤ) = B')
    (hC : ((P : ℕ) : ℤ) = C') (hCd : ((P : ℤ) - 1) = Cd')
    (c : Fin (termEntries A') → H) :
    (reindexDiag k H hA hB hC (phiNegPos k H P Q)
        ≫ MonoidalCategory.tensorHom (𝟙 ((completeStandardComplex k H).X B'))
            ((completeStandardComplex k H).d C' Cd')).hom
        ((termIso k H A').inv.hom (MonoidAlgebra.single c (1 : k)))
      = (MonoidalCategory.tensorHom (eqToHom (congrArg (completeStandardComplex k H).X hB))
            (eqToHom (congrArg (completeStandardComplex k H).X hCd))).hom
          ((MonoidalCategory.tensorHom
              (𝟙 ((completeStandardComplex k H).X (-((P : ℕ) : ℤ) - (Q : ℤ))))
              ((completeStandardComplex k H).d ((P : ℕ) : ℤ) ((P : ℤ) - 1))).hom
            ((phiNegPos k H P Q).hom
              ((mixedDomainIso k H Q).inv.hom
                (MonoidAlgebra.single
                  (fun i : Fin Q =>
                    c (finCongr (show Q = termEntries A' by rw [hA, termEntries_neg]) i))
                  (1 : k))))) := by
  subst hB hC hCd
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    reindexDiag_phiNegPos_termIso_inv_single k H P Q]
  simp only [eqToHom_refl, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_whiskerRight, Rep.hom_id,
    Representation.IntertwiningMap.id_apply]

/-- **Caller-friendly primed positive-leg mixed-frame RHS helper on `phiNegPos P Q`.**
The unprimed `phiNegPos_comp_oneTensorD_mixedDomainIso_inv_single` is stated on
`phiNegPos (P₀+1) Q`; the `negPos` interior positive `(p,q+1)` neighbour arrives
with index `(q+1).toNat`, which is not syntactically `q.toNat + 1`.  This
restatement takes `P` as a plain variable with `[NeZero P]` (so `P` unifies with
`(q+1).toNat`) and keeps the positive-factor differential degrees abstract
(`C' Cd' : ℤ`, `hC : (P:ℤ) = C'`, `hCd : (P:ℤ) - 1 = Cd'`) so the caller's
`X.d (q+1) q` matches directly.  The face-drop tuple on the second factor is
reindexed through `finCongr` (the arity `termEntries Cd'` of the abstract degree
is not a constructor form).  Proved by reducing `P` to `P₀+1` (`NeZero P`) and
absorbing the residual index identity `Cd' = ↑P₀` by `subst` (proof-irrelevant
`finCongr`), so the goal becomes the unprimed lemma verbatim.

Note on degrees: the *domain* degree `C'` of the second-factor differential is
forced to `↑P` (that is the codomain degree of the positive `phiNegPos P Q`
factor), so it is not a free parameter here — the caller already normalises it to
`↑P` via the primed frame helper `reindexDiag_phiNegPos_comp_oneTensorD_termIso_inv_single'`.
Only the *codomain* degree `Cd'` is kept abstract (`hCd : (P:ℤ) - 1 = Cd'`).

blueprint.tex `cup:tate` (proof, negPos interior positive leg, index transport). -/
lemma phiNegPos_comp_oneTensorD_mixedDomainIso_inv_single' (P Q : ℕ)
    [NeZero P] [NeZero Q] (Cd' : ℤ)
    (hCd : ((P : ℤ) - 1) = Cd') (σ : Fin Q → H) :
    (MonoidalCategory.tensorHom
          (𝟙 ((X).X (-(↑P : ℤ) - (↑Q : ℤ))))
          ((X).d (↑P : ℤ) Cd')).hom
        ((phiNegPos k H P Q).hom
          ((mixedDomainIso k H Q).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ∑ t : Fin P → H,
          ((mixedNegIso k H P Q).inv.hom (MonoidAlgebra.single
              (fun i => Fin.append σ t (finCongr (Nat.add_comm P Q) i)) (1 : k)))
            ⊗ₜ[k] ((termIso k H Cd').inv.hom
              (∑ i : Fin (P + 1), (Int.negOnePow (i : ℤ) : k) •
                MonoidAlgebra.single
                  (fun j => faceDrop (H := H) i (Fin.snoc (fun j => t j.rev) (sigmaLast Q σ))
                    (finCongr
                      (show termEntries Cd' = P by
                        subst hCd
                        obtain ⟨P₀, rfl⟩ : ∃ P₀, P = P₀ + 1 := ⟨P - 1, by
                          have := (NeZero.ne P); omega⟩
                        rw [show ((↑(P₀ + 1) : ℤ) - 1) = (↑P₀ : ℤ) by push_cast; ring,
                          termEntries_ofNat]) j))
                  (1 : k))) := by
  obtain ⟨P₀, rfl⟩ : ∃ P₀, P = P₀ + 1 := ⟨P - 1, by have := (NeZero.ne P); omega⟩
  have he : Cd' = (↑P₀ : ℤ) := by rw [← hCd]; push_cast; ring
  subst he
  exact phiNegPos_comp_oneTensorD_mixedDomainIso_inv_single k H P₀ Q σ

/-- **Seam-arity normalization bridge for the interior positive `phiNegPos` leg.**

In the `negPos` interior branch (`p ≤ -1`, `0 ≤ q`, `p + q ≤ -2`) the positive
`(p, q + 1)` neighbour unfolds (`diagonalφ_negPos`) to
`reindexDiag … (phiNegPos (q + 1).toNat …)`, so every downstream producer
(`…_comp_oneTensorD_termIso_inv_single'` → `…_mixedDomainIso_inv_single'`) emits
its back face-drop sum and front block over the seam arity `(q + 1).toNat` as
`Finset.sum` BINDER types `∑ i : Fin ((q + 1).toNat + 1)` / block `Fin (q + 1).toNat`.
The downstream signed-pair split helper `negPos_AW_back_faceDrop_split_interior`
is stated over `Fin (m + 1 + 1)` / `Fin (m + 1)` (with `m := q.toNat`), i.e. the
`q.toNat + 1` succ-normal form — only *propositionally*, not syntactically, equal
to `(q + 1).toNat`.  Once emitted the arity sits inside a `Finset.sum` binder
type and cannot be rewritten in place (`rw` → "motive is not type correct"), so
the normalization must happen UPSTREAM, at the `phiNegPos` argument.

A producer variant cannot carry the normalization on its own, because the front
tensor factor's object `X_{-P-Q}` is forced to arity `P` by the codomain of
`phiNegPos P Q`, so both sides of the producer equation must share one `P`.  But
`reindexDiag` re-wraps `phiNegPos P Q` to the *fixed* target degrees `A' B' C'`
via `eqToHom`, so its output type does NOT depend on `P`.  Hence at the
`reindexDiag` level the arity `(q + 1).toNat` and `q.toNat + 1` — equal as
naturals — give morphisms of the SAME type, and this bridge rewrites one to the
other (proof-irrelevant `eqToHom` frames collapse after `subst`).  The caller
applies it by `rw` right after the `diagonalφ_negPos` unfold, then runs the
existing producer chain with `P := q.toNat + 1`, landing all post-expansion
binders in `+1`-succ-normal form so the split helper fires with `m := q.toNat`.

blueprint.tex `cup:tate` (proof, negPos interior positive leg, seam arity
succ-normalization). -/
lemma reindexDiag_phiNegPos_arity_congr (P P' Q : ℕ) [NeZero Q] (hPP' : P = P')
    {A' B' C' : ℤ}
    (hA : A' = -(↑Q : ℤ)) (hB : -(↑P : ℤ) - (↑Q : ℤ) = B') (hC : (↑P : ℤ) = C')
    (hA' : A' = -(↑Q : ℤ)) (hB' : -(↑P' : ℤ) - (↑Q : ℤ) = B') (hC' : (↑P' : ℤ) = C') :
    reindexDiag k H hA hB hC (phiNegPos k H P Q)
      = reindexDiag k H hA' hB' hC' (phiNegPos k H P' Q) := by
  subst hPP'
  rfl

/-- **Corner RHS term-2 leg frame reconciliation** (`p = q = -1`).  The corner
case `p = q = -1` of `diagonalφ_chain_neg` assembles its second right-hand-side
term from `reindexDiag (phiNegPos 0 1)` post-composed with the differential on
the *positive* (second) factor `X.d C' (-1)` (with `C' = q + 1 = 0`, the norm
seam `∂₀ = ε ≫ μ`), evaluated on a permutation-basis single
`(termIso A').inv (single c 1)` transported through the `reindexDiag`/`eqToHom`
frame.  This lemma strips those `reindexDiag`/`eqToHom` transports and reduces
the leg to the explicit seam sum supplied by
`phiNegPos_comp_oneTensorD_seam_single` (cup-12-1-2-2-4-3): combines the core
transport `reindexDiag_phiNegPos_termIso_inv_single` (`P = 0, Q = 1`) with the
seam expansion.  All codomain factor `eqToHom`s collapse to identities since
`B' = -(0) - 1 = -1` and `C' = 0` are the native `phiNegPos 0 1` codomain
degrees.  Feeds the corner assembly `cup-12-1-2-2-4-4`.

blueprint.tex `cup:tate` (proof, mixed formula `φ_{-p-q,p}`; seam `∂₀ = ε ≫ μ`). -/
lemma reindexDiag_phiNegPos_comp_oneTensorD_seam_single
    (A' B' C' : ℤ) (hA : A' = -(↑(1 : ℕ) : ℤ))
    (hB : -(↑(0 : ℕ) : ℤ) - (↑(1 : ℕ) : ℤ) = B') (hC : (↑(0 : ℕ) : ℤ) = C')
    (c : Fin (termEntries A') → H) :
    (reindexDiag k H hA hB hC (phiNegPos k H 0 1)
        ≫ MonoidalCategory.tensorHom (𝟙 ((completeStandardComplex k H).X B'))
            ((completeStandardComplex k H).d C' (-1))).hom
        ((termIso k H A').inv.hom (MonoidAlgebra.single c (1 : k)))
      = (MonoidalCategory.tensorHom
            (eqToHom (congrArg (completeStandardComplex k H).X hB))
            (𝟙 ((completeStandardComplex k H).X (-1)))).hom
          (∑ t : Fin 0 → H, ∑ d : Fin 1 → H,
            ((mixedNegIso k H 0 1).inv.hom (MonoidAlgebra.single
                (fun i => Fin.append
                  (fun i' : Fin 1 =>
                    c (finCongr (show (1 : ℕ) = termEntries A' by rw [hA, termEntries_neg]) i'))
                  t (finCongr (Nat.add_comm 0 1) i)) (1 : k)))
              ⊗ₜ[k] ((termIso k H (-1 : ℤ)).inv.hom (MonoidAlgebra.single d (1 : k)))) := by
  subst hA hB hC
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    reindexDiag_phiNegPos_termIso_inv_single k H 0 1]
  simp only [eqToHom_refl, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_whiskerRight, Rep.hom_id,
    Representation.IntertwiningMap.id_apply]
  exact phiNegPos_comp_oneTensorD_seam_single k H _

set_option maxRecDepth 8000 in
/-- **Frame reconciliation for the corner LHS leg `reindexDiag(φneg 0 0) ∘ X.d`.**

The corner case `p = q = -1` of `diagonalφ_chain_neg` (assembly `cup-12-1-2-2-4-4`)
reduces to an element-level identity on the permutation-basis single
`(termIso (-1+-1+1)).inv (single c 1)`, `c : Fin (termEntries (-1+-1+1)) → H`
(`= Fin 1 → H`).  Its LHS leg
`reindexDiag(φneg 0 0) ∘ (X.d (-1+-1+1) (-1+-1))` is wrapped in the
`reindexDiag`/`eqToHom` codomain transports of `diagonalφ_neg` and carries the
numeral-vs-`Int.negSucc` literal mismatch (`-1+-1+1 ≡ negSucc 0`,
`-1+-1 ≡ negSucc 1`, `(- -1 - 1).toNat = 0`).  This lemma strips those transports,
reducing the leg to the raw co-face insertion sum already delivered by
`φneg_zero_comp_d_negSucc_single` (`cup-12-1-2-2-4-1`), transported through the
two codomain-factor `eqToHom`s of `reindexDiag`.

The domain-side `eqToHom` degree-cast is absorbed into `X.d`/`termIso` by
`eqToHom_d_termIso_inv_single`; the residual `φneg`/`X.d`/`termIso` degrees are
defeq to the `Int.negSucc` literals (`- -1 - 1 ⟶ 0` reduces by `rfl`), so the raw
corner lemma closes the inner factor directly.

blueprint.tex `cup:tate` (proof, negative degree formula; `X_{-i} ≅ X_{i-1}`). -/
lemma reindexDiag_φneg_zero_comp_d_termIso_inv_single
    (c : Fin (termEntries (-1 + -1 + 1 : ℤ)) → H) :
    (reindexDiag k H
        (show (-1 + -1 : ℤ)
            = -(((-(-1 : ℤ) - 1).toNat + (-(-1 : ℤ) - 1).toNat + 2 : ℕ) : ℤ) from by decide)
        (show -(((-(-1 : ℤ) - 1).toNat + 1 : ℕ) : ℤ) = (-1 : ℤ) from by decide)
        (show -(((-(-1 : ℤ) - 1).toNat + 1 : ℕ) : ℤ) = (-1 : ℤ) from by decide)
        (φneg k H (-(-1 : ℤ) - 1).toNat (-(-1 : ℤ) - 1).toNat)).hom
        (((completeStandardComplex k H).d (-1 + -1 + 1) (-1 + -1)).hom
          ((termIso k H (-1 + -1 + 1)).inv.hom (MonoidAlgebra.single c 1)))
      = (MonoidalCategory.tensorHom
            (eqToHom (congrArg (completeStandardComplex k H).X
              (show -(((-(-1 : ℤ) - 1).toNat + 1 : ℕ) : ℤ) = (-1 : ℤ) from by decide)))
            (eqToHom (congrArg (completeStandardComplex k H).X
              (show -(((-(-1 : ℤ) - 1).toNat + 1 : ℕ) : ℤ) = (-1 : ℤ) from by decide)))).hom
          (∑ pos : Fin 2, ∑ τ : H,
            (-1 : k) ^ (pos : ℕ) •
              (((termIso k H (Int.negSucc 0)).inv.hom
                  (MonoidAlgebra.single (negSplitFun 0 0 (Fin.insertNth pos τ c)).1 (1 : k)))
                ⊗ₜ[k] ((termIso k H (Int.negSucc 0)).inv.hom
                  (MonoidAlgebra.single (negSplitFun 0 0 (Fin.insertNth pos τ c)).2
                    (1 : k))))) := by
  rw [reindexDiag, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    eqToHom_d_termIso_inv_single k H (-1 + -1)
      (-(((-(-1 : ℤ) - 1).toNat + (-(-1 : ℤ) - 1).toNat + 2 : ℕ) : ℤ))
      (by decide)]
  congr 1
  exact φneg_zero_comp_d_negSucc_single k _

/-- **Bundled transport for the `negPos` corner LHS norm-seam leg**
(`p = -1, q = 0` corner of `diagonalφ_chain_negPos`).

The LHS leg of that corner, read off the goal after the leg-distribution simp, is
`reindexDiag (phiNegPos 0 1) ∘ X.d` evaluated on a domain permutation-basis
single `(termIso (A'+1)).inv (single c 1)`, wrapped in the
`reindexDiag`/`eqToHom` frame produced by `diagonalφ_negPos` at `(-1, 0)`.  This
lemma peels that frame: the domain `eqToHom` bridging `X.d`'s codomain index to
`phiNegPos`'s domain and the two codomain factor `eqToHom`s (`X_{B'}`, `X_{C'}`)
all collapse to identities at the corner (`hA/hB/hC` are `rfl` after `subst`), so
the leg reduces directly to the norm-seam substrate lemma
`phiNegPos_comp_dcomp_seam_single k H 0 c` (`cup-12-1-2-6-3`).  Pure transport
bookkeeping, no Alexander–Whitney combinatorics.

Stated with the domain degree `A'` generic (with `hA : A' = -(↑1)`, so the
corner consumer can instantiate `A' := -1 + 0` and `rw`/`conv`-refold it — up to
defeq / proof irrelevance in the `reindexDiag` / numeral proofs — into the corner
goal) and the two codomain degrees fixed to the native `phiNegPos 0 1` codomain
`X_{-↑0-↑1} ⊗ X_{↑0}` via `rfl`, so all three `reindexDiag` `eqToHom` transports
collapse to identities.  The residual `X.d`/`termIso` degrees (`-(↑1)+1 ⟶ 0`,
`-(↑1) ⟶ -1`, `termEntries (-(↑1)+1) ⟶ 1`) are defeq to the literals in
`phiNegPos_comp_dcomp_seam_single`, so that lemma closes the leg directly.

Home note: placed here in `DiagonalNegPos.lean` (next to the sibling codomain-
differential transport `reindexDiag_phiNegPos_comp_oneTensorD_seam_single`)
rather than in `DiagonalSeamSubstrate.lean` as the task text suggested, because
the LHS mentions `reindexDiag`, which is defined in `Diagonal.lean` — and
`DiagonalSeamSubstrate.lean` sits *upstream* of `Diagonal.lean` (it is imported
by it), so referencing `reindexDiag` there would create an import cycle.

blueprint.tex `cup:tate` (proof, negPos corner, LHS norm seam transport). -/
lemma reindexDiag_phiNegPos_comp_dcomp_seam_single
    (A' : ℤ) (hA : A' = -(↑(1 : ℕ) : ℤ))
    (c : Fin (termEntries (A' + 1)) → H) :
    (reindexDiag k H hA
        (rfl : -(↑(0 : ℕ) : ℤ) - (↑(1 : ℕ) : ℤ) = -(↑(0 : ℕ) : ℤ) - (↑(1 : ℕ) : ℤ))
        (rfl : (↑(0 : ℕ) : ℤ) = (↑(0 : ℕ) : ℤ)) (phiNegPos k H 0 1)).hom
        (((completeStandardComplex k H).d (A' + 1) A').hom
          ((termIso k H (A' + 1)).inv.hom (MonoidAlgebra.single c (1 : k))))
      = ∑ d : Fin 1 → H, ∑ t : Fin 0 → H,
          (((mixedNegIso k H 0 1).inv.hom
              (MonoidAlgebra.single
                (fun i => Fin.append d t (finCongr (Nat.add_comm 0 1) i)) (1 : k)))
            ⊗ₜ[k] ((mixedPosIso k H 0).inv.hom
              (MonoidAlgebra.single (Fin.snoc (fun j => t j.rev) (sigmaLast 1 d)) (1 : k)))) := by
  subst hA
  rw [reindexDiag]
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, eqToHom_refl,
    MonoidalCategory.id_tensorHom_id, Rep.hom_id,
    Representation.IntertwiningMap.id_apply]
  exact phiNegPos_comp_dcomp_seam_single k H 0 c

/-- **Frame reconciliation `reindexDiag(phiPosNeg) ↔ phiPosNeg` on a basis single.**
The positive-first mixed family `phiPosNeg P Q` (domain `X_{-Q}`, codomain
`X_P ⊗ X_{-P-Q}`) appears in the assembled family `diagonalφ` wrapped in a
`reindexDiag`/`termIso` transport (see `diagonalφ_posNeg`), while the RHS
neighbour helpers work in the `mixedDomainIso`/`mixedPosIso`/`mixedNegIso` frame.
This is the `phiPosNeg` analogue of `reindexDiag_phiNegPos_termIso_inv_single`:
`reindexDiag (phiPosNeg P Q)` evaluated on a `termIso.inv (single c r)` basis
tuple equals `phiPosNeg P Q` on the corresponding `mixedDomainIso.inv` single
(`c` arity-reindexed along `Q = termEntries A'`), transported through the two
codomain factor `eqToHom`s of `reindexDiag`.  The domain identification is the
same `mixedDomainIso k H Q` as in the `phiNegPos` case, so the proof is
identical bar the codomain factors.  Pure transport identity, no new mathematics.

blueprint.tex `cup:tate` (proof, mixed formula `φ_{p,-p-q}`; posNeg frame
reconciliation). -/
lemma reindexDiag_phiPosNeg_termIso_inv_single (P Q : ℕ) [NeZero Q]
    (A' B' C' : ℤ) (hA : A' = -(Q : ℤ)) (hB : (P : ℤ) = B')
    (hC : -(P : ℤ) - (Q : ℤ) = C')
    (c : Fin (termEntries A') → H) (r : k) :
    (reindexDiag k H hA hB hC (phiPosNeg k H P Q)).hom
        ((termIso k H A').inv.hom (MonoidAlgebra.single c r))
      = (MonoidalCategory.tensorHom (eqToHom (congrArg (completeStandardComplex k H).X hB))
            (eqToHom (congrArg (completeStandardComplex k H).X hC))).hom
          ((phiPosNeg k H P Q).hom
            ((mixedDomainIso k H Q).inv.hom
              (MonoidAlgebra.single
                (fun i : Fin Q =>
                  c (finCongr (show Q = termEntries A' by rw [hA, termEntries_neg]) i))
                r))) := by
  have hh : Q = termEntries A' := by rw [hA, termEntries_neg]
  subst hA hB hC
  have key : (mixedDomainIso k H Q).hom.hom
        ((termIso k H (-(Q : ℤ))).inv.hom (MonoidAlgebra.single c r))
      = MonoidAlgebra.single (fun i => c (finCongr hh i)) r := by
    rw [mixedDomainIso, Iso.trans_hom, Rep.hom_comp,
      Representation.IntertwiningMap.comp_apply, Rep.hom_inv_apply, eqToIso.hom]
    exact eqToHom_ofMulAction_single_smul k H (termEntries_neg Q) c r
  have hbridge : (termIso k H (-(Q : ℤ))).inv.hom (MonoidAlgebra.single c r)
      = (mixedDomainIso k H Q).inv.hom
          (MonoidAlgebra.single (fun i => c (finCongr hh i)) r) := by
    have := congrArg (fun x => (mixedDomainIso k H Q).inv.hom x) key
    rw [Rep.inv_hom_apply] at this
    exact this
  rw [reindexDiag]
  simp only [eqToHom_refl, Category.id_comp, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply, hbridge]

/-- **Positive-leg neighbour composite in the corner `phiPosNeg` frame.**  The
`(p+1, q)` neighbour term of `diagonalφ_chain_neg` at the corner `p = q = -1`
(where the neighbour has crossed to the `phiPosNeg` branch), namely
`reindexDiag (phiPosNeg P Q) ≫ (X.d B' Bd' ⊗ 𝟙 X_{C'})` on a
`termIso.inv (single c 1)` basis tuple, equals the positive-first RHS helper
`phiPosNeg_comp_dTensorOne_seam_single`/`…_mixedIso_inv_single` transported
through the codomain factor `eqToHom`s.  The differential acts on the *left*
(positive-degree) factor `X_P`, dropping `P → P-1` (at `P = 0` this is the norm
seam `X.d 0 (-1)`).  Combines `reindexDiag_phiPosNeg_termIso_inv_single` with
tensor-bifunctoriality.  Modelled on
`reindexDiag_phiNegPos_comp_dTensorOne_termIso_inv_single`.

blueprint.tex `cup:tate` (proof, mixed formula `φ_{p,-p-q}`; seam `∂₀ = ε ≫ μ`,
corner RHS term-1 frame). -/
lemma reindexDiag_phiPosNeg_comp_dTensorOne_termIso_inv_single (P Q : ℕ) [NeZero Q]
    (A' B' C' Bd' : ℤ) (hA : A' = -(Q : ℤ)) (hB : (P : ℤ) = B')
    (hC : -(P : ℤ) - (Q : ℤ) = C') (hBd : (P : ℤ) - 1 = Bd')
    (c : Fin (termEntries A') → H) :
    (reindexDiag k H hA hB hC (phiPosNeg k H P Q)
        ≫ MonoidalCategory.tensorHom ((completeStandardComplex k H).d B' Bd')
            (𝟙 ((completeStandardComplex k H).X C'))).hom
        ((termIso k H A').inv.hom (MonoidAlgebra.single c (1 : k)))
      = (MonoidalCategory.tensorHom (eqToHom (congrArg (completeStandardComplex k H).X hBd))
            (eqToHom (congrArg (completeStandardComplex k H).X hC))).hom
          ((MonoidalCategory.tensorHom
              ((completeStandardComplex k H).d (P : ℤ) ((P : ℤ) - 1))
              (𝟙 ((completeStandardComplex k H).X (-(P : ℤ) - (Q : ℤ))))).hom
            ((phiPosNeg k H P Q).hom
              ((mixedDomainIso k H Q).inv.hom
                (MonoidAlgebra.single
                  (fun i : Fin Q =>
                    c (finCongr (show Q = termEntries A' by rw [hA, termEntries_neg]) i))
                  (1 : k))))) := by
  subst hB hBd hC
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    reindexDiag_phiPosNeg_termIso_inv_single k H P Q]
  simp only [eqToHom_refl, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_whiskerRight, Rep.hom_id,
    Representation.IntertwiningMap.id_apply]

/-- **`mixedNegIso` → `termIso` frame bridge on a basis single.**  The negative
codomain factor `mixedNegIso P Q = termIso (-P-Q) ≪≫ eqToIso …` evaluated (via its
inverse) on a permutation-basis single `single β r` (`β : Fin (P+Q) → H`) equals
the clean `termIso (-P-Q)` inverse applied to the arity-reindexed single (the
`termEntries_neg_add` `finCongr` bookkeeping).  Generalises the corner `hNeg`
bridge of `diagonalφ_chain_negPos_corner_AW_match` to abstract `P, Q`; the
interior `negPos` glue `rw`s this to move the negative RHS neighbour factor into
the common `termIso` frame of the LHS.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos interior frame). -/
lemma mixedNegIso_inv_single_termIso (P Q : ℕ) [NeZero Q]
    (β : Fin (P + Q) → H) (r : k) :
    (mixedNegIso k H P Q).inv.hom (MonoidAlgebra.single β r)
      = (termIso k H (-(P : ℤ) - (Q : ℤ))).inv.hom
          (MonoidAlgebra.single (fun i => β (finCongr (termEntries_neg_add P Q) i)) r) := by
  rw [mixedNegIso, Iso.trans_inv]
  simp only [eqToIso.inv, Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [eqToHom_ofMulAction_single_smul (k := k) (H := H)
    (termEntries_neg_add P Q).symm β r]

/-- **`mixedPosIso` → `termIso` frame bridge on a basis single.**  The positive
codomain factor `mixedPosIso P` is definitionally `termIso ↑P` (`termEntries ↑P =
P+1`), so its inverse on a permutation-basis single `single f r`
(`f : Fin (P+1) → H`) is literally the `termIso ↑P` inverse on the same single —
no arity reindexing is needed.  Generalises the corner `hPos` bridge of
`diagonalφ_chain_negPos_corner_AW_match` to abstract `P`; the interior `negPos`
glue `rw`s this to move the positive RHS neighbour factor into the common
`termIso` frame of the LHS.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos interior frame). -/
lemma mixedPosIso_inv_single_termIso (P : ℕ) (f : Fin (P + 1) → H) (r : k) :
    (mixedPosIso k H P).inv.hom (MonoidAlgebra.single f r)
      = (termIso k H (P : ℤ)).inv.hom (MonoidAlgebra.single f r) := rfl

end groupCohomology
