/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Cup.Diagonal
import CFT.Cup.DiagonalComposite
import CFT.Cup.DiagonalNegPos
import CFT.Cup.DiagonalDifferentialSeam

/-!
# `reindexDiag` frame helpers for the `p ≤ -2, q = -1` chain legs (`cup:tate`)

blueprint.tex `cup:tate` (proof, negative degree formula; reindexDiag frame).

After `rw [diagonalφ_neg …, diagonalφ_negPos …]` the three legs of the
`p ≤ -2, q = -1` branch of `diagonalφ_chain_neg` carry the standard
`reindexDiag`/`eqToHom` transports.  This file strips those transports on a
domain basis single `(termIso (p+q+1)).inv.hom (single c 1)`, reducing each leg
to the ℕ/negSucc frame consumed by the composite `_single` lemmas
(`φneg_comp_dcomp_negSucc_single`, `φneg_comp_dTensorOne_termIso_inv_single`,
`phiNegPos_comp_oneTensorSeam_mixedDomainIso_inv_single`).  These are the
negative-branch analogues of the negPos-interior frame helpers
`reindexDiag_phiNegPos_comp_dTensorOne_termIso_inv_single` /
`reindexDiag_phiNegPos_comp_oneTensorD_termIso_inv_single` in
`CFT/Cup/DiagonalNegPos.lean`.

## Main declarations

* `CFT.Cup.reindexDiag_phiNegPos_comp_oneTensorSeam_termIso_inv_single` — seam leg
  (`(p, 0)` neighbour, `phiNegPos 0 Q`, second-factor seam `X.d 0 (-1)`).
-/

open CategoryTheory MonoidalCategory

namespace CFT.Cup

universe u

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [Finite H] [DecidableEq H]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/Diagonal.lean` does.
noncomputable local instance fintypeOfFiniteNegNeg : Fintype H := Fintype.ofFinite H

open CFT.Foundations

local notation3 "X" => completeStandardComplex k H

/-- **Seam-leg neighbour composite in the negative-branch frame.**  The
`(p, q+1) = (p, 0)` neighbour term of the `p ≤ -2, q = -1` branch of
`diagonalφ_chain_neg` lives in the `phiNegPos` branch with positive-factor index
`P = 0`; post-composing with the second-factor **seam** differential
`X.d 0 (-1)` (the boundary crossing `q+1 = 0 → q = -1`), evaluated on a
`termIso.inv (single c 1)` basis tuple, equals the seam mixed-frame RHS helper
`phiNegPos_comp_oneTensorSeam_mixedDomainIso_inv_single` transported through the
first codomain factor `eqToHom`.  Combines
`reindexDiag_phiNegPos_termIso_inv_single` (`P = 0`) with tensor-bifunctoriality.

This is the `P₀ = 0`, seam-differential analogue of
`reindexDiag_phiNegPos_comp_oneTensorD_termIso_inv_single`.

blueprint.tex `cup:tate` (proof, negative degree formula, seam leg frame). -/
lemma reindexDiag_phiNegPos_comp_oneTensorSeam_termIso_inv_single (Q : ℕ) [NeZero Q]
    (A' B' C' : ℤ) (hA : A' = -(Q : ℤ)) (hB : -(0 : ℤ) - (Q : ℤ) = B') (hC : (0 : ℤ) = C')
    (c : Fin (termEntries A') → H) :
    (reindexDiag k H hA hB hC (phiNegPos k H 0 Q)
        ≫ MonoidalCategory.tensorHom (𝟙 ((completeStandardComplex k H).X B'))
            ((completeStandardComplex k H).d C' (-1))).hom
        ((termIso k H A').inv.hom (MonoidAlgebra.single c (1 : k)))
      = (MonoidalCategory.tensorHom (eqToHom (congrArg (completeStandardComplex k H).X hB))
            (𝟙 ((completeStandardComplex k H).X (-1 : ℤ)))).hom
          ((MonoidalCategory.tensorHom
              (𝟙 ((completeStandardComplex k H).X (-(0 : ℤ) - (Q : ℤ))))
              ((completeStandardComplex k H).d (0 : ℤ) (-1))).hom
            ((phiNegPos k H 0 Q).hom
              ((mixedDomainIso k H Q).inv.hom
                (MonoidAlgebra.single
                  (fun i : Fin Q =>
                    c (finCongr (show Q = termEntries A' by rw [hA, termEntries_neg]) i))
                  (1 : k))))) := by
  subst hB hC
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    reindexDiag_phiNegPos_termIso_inv_single k H 0 Q]
  simp only [eqToHom_refl, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_whiskerRight, Rep.hom_id,
    Representation.IntertwiningMap.id_apply]

/-- **Frame reconciliation `reindexDiag(φneg) ↔ φneg` on a basis single.**
The fully-negative diagonal family `φneg a' b` already has domain
`termIso k H (-(↑(a'+b+2)))`, so — unlike the `phiNegPos` analogue
`reindexDiag_phiNegPos_termIso_inv_single` — the frame degree `A' = -(↑(a'+b+2))`
coincides with `φneg`'s own domain degree and no `mixedDomainIso` arity reindexing
is needed (`termEntries (-(↑(a'+b+2)))` reduces definitionally to `a'+b+2`).
`reindexDiag (φneg a' b)` evaluated on a `termIso.inv (single c r)` basis tuple
therefore equals `φneg a' b` on the same basis single, transported through the two
codomain factor `eqToHom`s of `reindexDiag`.  Pure transport identity.

The negative-branch analogue (base bridge) of
`reindexDiag_phiNegPos_termIso_inv_single`.

blueprint.tex `cup:tate` (proof, negative degree formula, negneg frame
reconciliation). -/
lemma reindexDiag_φneg_termIso_inv_single (a' b : ℕ)
    (A' B' C' : ℤ) (hA : A' = -(↑(a' + b + 2) : ℤ))
    (hB : -(↑(a' + 1) : ℤ) = B') (hC : -(↑(b + 1) : ℤ) = C')
    (c : Fin (termEntries A') → H) (r : k) :
    (reindexDiag k H hA hB hC (φneg k H a' b)).hom
        ((termIso k H A').inv.hom (MonoidAlgebra.single c r))
      = (MonoidalCategory.tensorHom
            (eqToHom (congrArg (completeStandardComplex k H).X hB))
            (eqToHom (congrArg (completeStandardComplex k H).X hC))).hom
          ((φneg k H a' b).hom
            ((termIso k H (-(↑(a' + b + 2) : ℤ))).inv.hom
              (MonoidAlgebra.single
                (fun i : Fin (termEntries (-(↑(a' + b + 2) : ℤ))) =>
                  c (finCongr (congrArg termEntries hA.symm) i)) r))) := by
  subst hA hB hC
  rw [reindexDiag]
  simp only [eqToHom_refl, Category.id_comp, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply, finCongr_refl, Equiv.refl_apply]

-- The front-leg neighbour composite helper
-- `reindexDiag_φneg_comp_dTensorOne_termIso_inv_single` is provided by
-- `CFT/Cup/DiagonalComposite.lean` (imported above); the previously duplicated
-- local copy was removed to avoid a name collision after that module landed it.

/-- **LHS-leg frame helper for the `p ≤ -2, q = -1` branch of `diagonalφ_chain_neg`.**

After `rw [diagonalφ_neg k H p q hp hq]` the left-hand leg of the `p ≤ -2, q = -1`
branch is, on a domain basis single `(termIso (p+q+1)).inv (single c 1)`,

  `X.d (p+q+1) (p+q) ≫ reindexDiag k H _ _ _ (φneg (-p-1).toNat (-q-1).toNat)`.

This strips the leading `reindexDiag`/`eqToHom`, casts the `X.d` degree to the
`negSucc` frame consumed by `φneg_comp_dcomp_negSucc_single` (via the integer
kernel `φneg_comp_dcomp_negInt_single`), and expands into the explicit `t`-sum,
still wrapped by the trailing `reindexDiag` codomain tensor `eqToHom`s
(`X_{-(a+1)} = X_p`, `X_{-(b+1)} = X_q`).  With `q = -1` the second factor index
`b = (-q-1).toNat = 0`.

This is the `q ≤ -1` companion of the interior helper `diagonalφ_neg_lhs_single`
(`q ≤ -2`) in `CFT/Cup/DiagonalComposite.lean`; the shared proof body works
verbatim for `q = -1` since the integer kernel keys only on the free degree
`i = p+q` and all dependent degrees collapse after `subst`.

blueprint.tex `cup:tate` (proof, negative degree formula, `q = -1` LHS leg). -/
theorem reindexDiag_φneg_comp_dcomp_termIso_inv_single (p q : ℤ) (hp : p ≤ -2)
    (hq : q ≤ -1) (c : Fin (termEntries (p + q + 1)) → H) :
    ((X).d (p + q + 1) (p + q) ≫
        reindexDiag k H (by omega) (by omega) (by omega)
          (φneg k H (-p - 1).toNat (-q - 1).toNat)).hom
      ((termIso k H (p + q + 1)).inv.hom (MonoidAlgebra.single c (1 : k)))
      = (MonoidalCategory.tensorHom
            (eqToHom (show (X).X (-(↑((-p - 1).toNat + 1) : ℤ)) = (X).X p by
              congr 1; omega))
            (eqToHom (show (X).X (-(↑((-q - 1).toNat + 1) : ℤ)) = (X).X q by
              congr 1; omega))).hom
          (∑ pos : Fin (termEntries (p + q + 1) + 1), ∑ t : H,
            (-1 : k) ^ (pos : ℕ) •
              (((termIso k H (-(↑((-p - 1).toNat + 1) : ℤ))).inv.hom
                  (MonoidAlgebra.single
                    (negSplitFun (-p - 1).toNat (-q - 1).toNat
                      (fun x => (Fin.insertNth pos t c :
                          Fin (termEntries (p + q + 1) + 1) → H)
                        (finCongr (show termEntries (p + q + 1) + 1
                            = (-p - 1).toNat + (-q - 1).toNat + 2 by
                          rw [termEntries_add_one_eq (p + q) (by omega)]; omega).symm
                          x))).1
                      (1 : k)))
                ⊗ₜ[k] ((termIso k H (-(↑((-q - 1).toNat + 1) : ℤ))).inv.hom
                  (MonoidAlgebra.single
                    (negSplitFun (-p - 1).toNat (-q - 1).toNat
                      (fun x => (Fin.insertNth pos t c :
                          Fin (termEntries (p + q + 1) + 1) → H)
                        (finCongr (show termEntries (p + q + 1) + 1
                            = (-p - 1).toNat + (-q - 1).toNat + 2 by
                          rw [termEntries_add_one_eq (p + q) (by omega)]; omega).symm
                          x))).2
                      (1 : k))))) := by
  -- Unfold the composite and `reindexDiag`, exposing the leading domain `eqToHom`
  -- and the trailing `tensorHom (eqToHom) (eqToHom)` codomain transports.
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, reindexDiag]
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Rep.hom_tensorHom]
  -- The inner `φneg ∘ eqToHom ∘ X.d ∘ termIso.inv` on the single is exactly the
  -- integer-frame kernel; the trailing tensor transports then coincide on both
  -- sides (proof-irrelevant `eqToHom`s between the same objects).
  rw [φneg_comp_dcomp_negInt_single k (-p - 1).toNat (-q - 1).toNat (p + q) (by omega) c]

/-- Value formula for `Fin.succAbove` (local copy of `DiagonalChain.val_succAbove_eq`,
which is private there). -/
private lemma val_succAbove_eq' {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    ((p.succAbove i : Fin (n + 1)) : ℕ)
      = if (i : ℕ) < (p : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  rcases lt_or_ge (Fin.castSucc i) p with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc, ite_eq_left]
    simpa [Fin.lt_def, Fin.val_castSucc] using h
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.val_succ, ite_eq_right]
    simp only [Fin.le_def, Fin.val_castSucc] at h; omega

/-- **Clean-frame interior Alexander–Whitney match for the negneg seam**
(`p ≤ -2`, `q = -1`, so the back block `b = 0`, no `eqToHom`/`termIso`-index
wrappers).

The pure combinatorial core of the interior co-face branch of
`diagonalφ_neg_seam_matching`: the AW co-face insertion double sum (positions
ranging over the interior `Fin (a+2)`, second factor pinned to `X_{-1} =
X_{Int.negSucc 0}`) equals RHS term1's front insertion sum tensored with the
fixed back leg.  This is the `b = 0` specialisation of the FRONT block of
`diagonalφ_chain_neg_interior_AW_match` (DiagonalChain.lean).

The genuine content is the front-block commutation
`negSplitFun (a+1) 0 (insertNth i.castSucc t c)
  = (insertNth i t (negSplitFun a 0 c).1, (negSplitFun a 0 c).2)`
(the last entry / back leg is fixed because `b = 0` and the inserted position
`i.castSucc ≤ a+1` is interior), plus the `pos ↔ i.castSucc` sum reindex and
`(-1)`-sign match.

blueprint.tex `cup:tate` (proof, negative degree formula; AW interior co-face faces). -/
theorem diagonalφ_neg_seam_interior_AW_match (a : ℕ) (c : Fin (a + 2) → H) :
    (∑ i : Fin (a + 2), ∑ t : H, (-1 : k) ^ (i.castSucc : ℕ) •
        (((termIso k H (Int.negSucc (a + 1))).inv.hom
            (MonoidAlgebra.single (negSplitFun (a + 1) 0 (i.castSucc.insertNth t c)).1 (1 : k)))
          ⊗ₜ[k] ((termIso k H (Int.negSucc 0)).inv.hom
            (MonoidAlgebra.single (negSplitFun (a + 1) 0 (i.castSucc.insertNth t c)).2 (1 : k)))))
      = (((termIso k H (Int.negSucc (a + 1))).inv.hom
            (∑ pos : Fin (a + 2), ∑ τ : H,
              MonoidAlgebra.single (Fin.insertNth pos τ (negSplitFun a 0 c).1)
                ((1 : k) * (-1 : k) ^ (pos : ℕ))))
          ⊗ₜ[k] ((termIso k H (Int.negSucc 0)).inv.hom
            (MonoidAlgebra.single (negSplitFun a 0 c).2 (1 : k)))) := by
  classical
  have hFront : ∀ (i : Fin (a + 2)) (t : H),
      negSplitFun (a + 1) 0 (Fin.insertNth i.castSucc t c)
        = (Fin.insertNth i t (negSplitFun a 0 c).1, (negSplitFun a 0 c).2) := by
    intro i t
    have hi : (i : ℕ) < a + 2 := i.isLt
    set P := i.castSucc with hPdef
    have hPval : (P : ℕ) = (i : ℕ) := by rw [hPdef]; simp
    refine Prod.ext ?_ ?_
    · refine Fin.eq_insertNth_iff.2 ⟨?_, ?_⟩
      · change (Fin.insertNth P t c : Fin (a + 3) → H) ⟨(i : ℕ), by omega⟩ = t
        rw [show (⟨(i : ℕ), by omega⟩ : Fin (a + 3)) = P from
            Fin.ext (by simp [hPval])]
        exact Fin.insertNth_apply_same (α := fun _ => H) P t c
      · funext κ
        have hκ : (κ : ℕ) < a + 1 := κ.isLt
        change (Fin.insertNth P t c : Fin (a + 3) → H) ⟨(i.succAbove κ : ℕ), by omega⟩
            = c ⟨(κ : ℕ), by omega⟩
        rw [show (⟨(i.succAbove κ : ℕ), by omega⟩ : Fin (a + 3))
              = P.succAbove (Fin.castSucc κ) from
            Fin.ext (by simp only [val_succAbove_eq', Fin.val_castSucc, hPval])]
        rw [Fin.insertNth_apply_succAbove]
        exact congrArg c (Fin.ext (by simp))
    · funext l
      have hl : (l : ℕ) < 1 := l.isLt
      change (Fin.insertNth P t c : Fin (a + 3) → H) ⟨a + 1 + 1 + (l : ℕ), by omega⟩
          = c ⟨a + 1 + (l : ℕ), by omega⟩
      rw [show (⟨a + 1 + 1 + (l : ℕ), by omega⟩ : Fin (a + 3))
            = P.succAbove ⟨a + 1 + (l : ℕ), by omega⟩ from
          Fin.ext (by simp only [val_succAbove_eq', hPval]; split_ifs <;> omega)]
      rw [Fin.insertNth_apply_succAbove]
  rw [map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  simp only [hFront i t, Fin.val_castSucc]
  rw [TensorProduct.smul_tmul', ← map_smul, one_mul]
  -- BUMP (B.1): `Finsupp.smul_single_one` no longer applies on the `k[·]` carrier.
  rw [MonoidAlgebra.smul_single', mul_one]

/-!
## Arity/relabel bridge lemmas for the negneg seam interior AW glue

These standalone bridges convert the post-`F`-strip goal of the `refine_1` branch
of `diagonalφ_neg_seam_matching` (whose arities appear in the raw
`(-Int.negSucc (a+1)-1).toNat` / `(-(Int.negSucc (a+1)+1)-1).toNat` spellings and
whose tuples carry composed `finCongr`/`Fin.cast` relabels) into the clean
`Fin (a+2)` / arity-`a+1` frame of `diagonalφ_neg_seam_interior_AW_match`.

They are stated with the arity as a plain bound nat variable so that the
`finCongr`/`Fin.cast` relabels collapse by value-preservation
(`finCongr_apply_coe`, `Fin.coe_cast`, `Fin.ext`) and the arity transport goes
through `subst`, side-stepping the dependent-motive `rw` failures and the
whnf timeouts that block a direct `exact`/`rfl` on the raw goal.  They mirror the
transport bridges used by `diagonalφ_chain_neg`
(`diagonalφ_neg_front_addend_bridge` in `DiagonalChain.lean`).

blueprint.tex `cup:tate` (proof, negative degree formula; AW interior co-face
faces, arity/relabel bridges).
-/

variable {H} in
omit [Group H] [Finite H] [DecidableEq H] in
/-- **(B1) tuple-relabel round-trip, first factor.** Precomposing the argument of
`negSplitFun N 0` with a value-preserving `finCongr` relabel and reindexing the
`.1` output by a value-preserving `Fin.cast` collapses to the clean
`(negSplitFun N 0 g).1`.  Discharged by `funext`/`Fin.ext` + `finCongr` value
lemmas — no dependent-motive rewrite. -/
lemma negSplitFun_relabel_roundtrip_fst (N : ℕ)
    (h : N + 0 + 2 = N + 0 + 2) (h' : N + 1 = N + 1)
    (g : Fin (N + 0 + 2) → H) :
    (fun i => (negSplitFun N 0 (fun x => g (finCongr h x))).1 (Fin.cast h' i))
      = (negSplitFun N 0 g).1 := by
  funext i
  simp only [negSplitFun, finCongr_apply]
  congr 1

variable {H} in
omit [Group H] [Finite H] [DecidableEq H] in
/-- **(B1) tuple-relabel round-trip, second factor.** As
`negSplitFun_relabel_roundtrip_fst`, for the `.2` output (the seam factor,
`Fin 1`). -/
lemma negSplitFun_relabel_roundtrip_snd (N : ℕ)
    (h : N + 0 + 2 = N + 0 + 2) (h' : (1 : ℕ) = 1)
    (g : Fin (N + 0 + 2) → H) :
    (fun i => (negSplitFun N 0 (fun x => g (finCongr h x))).2 (Fin.cast h' i))
      = (negSplitFun N 0 g).2 := by
  funext i
  simp only [negSplitFun, finCongr_apply]
  congr 1

variable {H} in
omit [Group H] [Finite H] [DecidableEq H] in
/-- **(B1) tuple relabel collapses to the identity.** A value-preserving
`Fin.cast ∘ finCongr` round-trip on a tuple's index is the identity. -/
lemma tuple_cast_finCongr_id (N M : ℕ)
    (h : N + 1 = M) (h' : M = N + 1) (c : Fin (N + 1) → H) :
    (fun i => c (Fin.cast h' (finCongr h i))) = c := by
  funext i
  congr 1

variable {H} in
omit [Group H] [Finite H] [DecidableEq H] in
/-- **(B2) arity transport for `negSplitFun`.** A plain nat equation on the front
arity transports `negSplitFun` by `subst`, dodging the non-`rfl`-reducible
`.toNat` arity spellings in dependent positions. -/
lemma negSplitFun_arity_heq (N M : ℕ) (h : N = M)
    (f : Fin (N + 0 + 2) → H) (g : Fin (M + 0 + 2) → H) (hfg : HEq f g) :
    HEq (negSplitFun N 0 f) (negSplitFun M 0 g) := by
  subst h
  rw [eq_of_heq hfg]

/-- **(B2) `termIso`-index congruence.** Two defeq-but-differently-spelled degree
indices give `HEq`-equal `termIso`s, transported by `subst` over the integer
equation (used for the `(-1) = Int.negSucc 0` / `Int.negSucc (- -1-1).toNat`
spellings). -/
lemma termIso_index_heq (p q : ℤ) (h : p = q) :
    HEq (termIso k H p) (termIso k H q) := by
  subst h; rfl

/-- **(B3) sum-keeping RHS `F`-strip.** The RHS of the `refine_1` interior branch
carries a `(eqToHom ⊗ₘ eqToHom)` codomain transport on a *double-`Finset.sum`*
first factor tensored with a fixed `single` second factor.  This strips that
transport factorwise, distributing `F` over both sums, landing in the clean
`termIso a''` / `termIso b''` frame (with the tuple indices reindexed by the
value-preserving `Fin.cast`).  It is the SUM-KEEPING analogue of the local LHS
`hten` primitive; stated STANDALONE (not an in-proof `have`) so `convert`/`whnf`
is not poisoned by a local hypothesis with stuck `.toNat` arities.  Mirrors the
transport bridges of `diagonalφ_chain_neg` in `DiagonalChain.lean`.

blueprint.tex `cup:tate` (proof, negative degree formula; RHS term1 `F`-strip). -/
lemma negneg_seam_Fstrip_sumL {ι κ : Type*} (sι : Finset ι) (sκ : Finset κ)
    (a' a'' b' b'' : ℤ) (ha : a' = a'') (hb : b' = b'')
    (u : ι → κ → Fin (termEntries a') → H) (r : ι → κ → k)
    (w : Fin (termEntries b') → H) (t : k) :
    (Rep.Hom.hom (eqToHom (show (X).X a' = (X).X a'' by rw [ha]) ⊗ₘ
        eqToHom (show (X).X b' = (X).X b'' by rw [hb])))
      ((∑ i ∈ sι, ∑ j ∈ sκ,
          (termIso k H a').inv.hom (MonoidAlgebra.single (u i j) (r i j)))
        ⊗ₜ[k] (termIso k H b').inv.hom (MonoidAlgebra.single w t))
    = ∑ i ∈ sι, ∑ j ∈ sκ,
        ((termIso k H a'').inv.hom
            (MonoidAlgebra.single (fun l => u i j (Fin.cast (by rw [ha]) l)) (r i j))
          ⊗ₜ[k] (termIso k H b'').inv.hom
            (MonoidAlgebra.single (fun l => w (Fin.cast (by rw [hb]) l)) t)) := by
  subst ha hb
  rw [TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- **Coefficient-general `eqToHom` codomain-transport bridge.**  Like
`eqToHom_termIso_inv_single'` (Diagonal.lean) but for an arbitrary scalar `r`
(the RHS term1 co-face sum carries the sign coefficient `1 * (-1)^pos`, not `1`).
Stated STANDALONE so the `refine_1` RHS `F`-strip can consume it factorwise.

blueprint.tex `cup:tate` (proof, negative degree formula; RHS term1 `F`-strip). -/
lemma eqToHom_termIso_inv_single_gen (a b : ℤ) (h : a = b)
    (c : Fin (termEntries a) → H) (r : k) :
    (eqToHom (show (X).X a = (X).X b by rw [h])).hom
        ((termIso k H a).inv.hom (MonoidAlgebra.single c r))
      = (termIso k H b).inv.hom
          (MonoidAlgebra.single (fun i => c (Fin.cast (by rw [h]
            : termEntries b = termEntries a) i)) r) := by
  subst h
  simp

/-- Local `F`-strip primitive of `diagonalφ_neg_seam_matching` (extracted from its proof; a
copy of `eqToHom_tensor_termIso_inv_single` from `DiagonalChain.lean`, which is downstream of
this file so cannot be imported): an `eqToHom ⊗ₘ eqToHom` transport of a tensor of two
`termIso`-frame basis singles reindexes both tuples by `Fin.cast`. -/
private lemma eqToHom_tensor_termIso_inv_single_local (a' a'' b' b'' : ℤ) (ha : a' = a'')
    (hb : b' = b'') (u : Fin (termEntries a') → H) (r : k) (w : Fin (termEntries b') → H)
    (s : k) :
    (Rep.Hom.hom (eqToHom (show (X).X a' = (X).X a'' by rw [ha]) ⊗ₘ
        eqToHom (show (X).X b' = (X).X b'' by rw [hb])))
      ((termIso k H a').inv.hom (MonoidAlgebra.single u r) ⊗ₜ[k]
       (termIso k H b').inv.hom (MonoidAlgebra.single w s))
    = (termIso k H a'').inv.hom
        (MonoidAlgebra.single (fun i => u (Fin.cast (by rw [ha]) i)) r)
      ⊗ₜ[k] (termIso k H b'').inv.hom
        (MonoidAlgebra.single (fun i => w (Fin.cast (by rw [hb]) i)) s) := by
  subst ha hb
  simp

/-- Pure `Fin.insertNth` reindexing helper of `diagonalφ_neg_seam_matching` (extracted from its
proof; mirrors the local `hins` of `diagonalφ_chain_neg` in `DiagonalChain.lean`): two
insertions with `val`-equal position, `val`-equal query index, and `val`-matched tail
functions agree. -/
private lemma insertNth_apply_eq_of_val_eq {α : Type*} {N M : ℕ} (tt : α) (P : Fin (N + 1))
    (P' : Fin (M + 1)) (cc : Fin N → α) (cc' : Fin M → α) (j : Fin (N + 1)) (j' : Fin (M + 1))
    (hP : (P : ℕ) = (P' : ℕ)) (hj : (j : ℕ) = (j' : ℕ))
    (hcc : ∀ (x : Fin N) (x' : Fin M), (x : ℕ) = (x' : ℕ) → cc x = cc' x') :
    (Fin.insertNth P tt cc : Fin (N + 1) → α) j
      = (Fin.insertNth P' tt cc' : Fin (M + 1) → α) j' := by
  by_cases hjp : (j : ℕ) = (P : ℕ)
  · have e1 : j = P := Fin.ext hjp
    have e2 : j' = P' := Fin.ext (by omega)
    subst e1 e2
    rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq (x := j) (y := P)
      (by intro h; exact hjp (by rw [h]))
    obtain ⟨z', hz'⟩ := Fin.exists_succAbove_eq (x := j') (y := P')
      (by intro h; apply hjp; have hv := congrArg Fin.val h; omega)
    rw [← hz', Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    apply hcc
    have hzz : (P.succAbove z : ℕ) = (P'.succAbove z' : ℕ) :=
      hj.trans (congrArg Fin.val hz'.symm)
    simp only [val_succAbove_eq'] at hzz
    split_ifs at hzz <;> omega

/-- Sign reconciliation of `diagonalφ_neg_seam_matching` (extracted from its proof): for
`p < 0`, the sign `(-1)^{last}` of the final co-face position is `p.negOnePow`. -/
private lemma neg_one_pow_last_termEntries_negOnePow (p : ℤ) (hp : p < 0) :
    (-1 : k) ^ (↑(Fin.last (termEntries (p + -1 + 1))) : ℕ) = (↑p.negOnePow : k) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = Int.negSucc n := ⟨(-p - 1).toNat, by omega⟩
  rw [Fin.val_last, show Int.negSucc n + -1 + 1 = Int.negSucc n from by ring,
    termEntries_negSucc, show Int.negSucc n = -((n + 1 : ℕ) : ℤ) from by
      rw [Int.negSucc_eq]; push_cast; ring,
    Int.negOnePow_neg, Int.cast_negOnePow_natCast]

/-- **negneg seam boundary matching identity** (`p ≤ -2`, `q = -1`).  This is the
residual `p ≤ -2, q = -1` branch identity of `diagonalφ_chain_neg`, *after* the
three branch formulas have been substituted: the `(p,q)` occurrence has been
reduced to `reindexDiag (φneg …)` (with `q = -1`, second factor `φneg _ 0`), the
`(p+1,q)` neighbour stays `reindexDiag (φneg …)`, and the `(p,q+1) = (p,0)`
neighbour crosses to `reindexDiag (phiNegPos …)` (via `diagonalφ_negPos`, since
`q+1 = 0 ≥ 0`, `p+(q+1) = p < 0`).

The statement is kept in morphism-composite form (not the fully basis-expanded
`Finset.sum` tensor form).  It is relocated *here* into
`CFT/Cup/DiagonalNegNeg.lean` (downstream of `Diagonal.lean`) so that its proof
can cite the basis-tuple expansion frame helpers landed by
`cup-12-1-2-2-6-3-1{,-1,-2}`
(`reindexDiag_φneg_comp_dcomp_termIso_inv_single`,
`reindexDiag_φneg_comp_dTensorOne_termIso_inv_single`,
`reindexDiag_phiNegPos_comp_oneTensorSeam_termIso_inv_single`) directly — those
helpers `import CFT.Cup.Diagonal`, so hosting the lemma in `Diagonal.lean` would
be an import cycle.  `diagonalφ_chain_neg` (in `CFT/Cup/DiagonalChain.lean`,
which imports this file) cites it.

Proof: basis reduction, substitute the three frame helpers, then verify the
Alexander–Whitney seam identity at `q → q+1 = 0`.

blueprint.tex `cup:tate` (proof, negative degree formula, negneg seam boundary). -/
-- Length (190 lines after extraction; port-cup-l09-1).  Is it necessary?  Mostly: the goal is a
-- three-leg Alexander–Whitney identity whose legs are first collapsed by three frame helpers
-- (proved separately above and in `DiagonalBasis`), then matched summand-by-summand under two
-- nested `Finset.sum`s, where each summand is a tensor of two `termIso`-frame singles whose
-- tuple arities differ by `.toNat`/`negSucc` arithmetic.  Extraction attempt (mandatory at >100):
-- the three self-contained pieces went out as `eqToHom_tensor_termIso_inv_single_local`,
-- `insertNth_apply_eq_of_val_eq` and `neg_one_pow_last_termEntries_negOnePow` (258 → 190 lines).
-- What remains is goal-shaped: the two `convert` residuals `e'_2`/`e'_3` and the seam face are
-- stated only by the elaborated goal (their types are ~15-line `Finset.sum` tensors with
-- dependent `termEntries` arities), so extracting them would restate those types by hand.  The
-- construction to fix is upstream of this file: `termEntries`-indexed tuples force the
-- `Fin.cast`/`finCongr` bookkeeping in every branch (same shape in `DiagonalChain`'s
-- `diagonalφ_chain_neg`).  Not circular: every cited lemma is proved without this theorem.
theorem diagonalφ_neg_seam_matching (p q : ℤ) (hp : p ≤ -2) (hqb : q = -1)
    [NeZero (-(p + (q + 1))).toNat] :
    (X).d (p + q + 1) (p + q) ≫ reindexDiag k H (by omega) (by omega) (by omega)
        (φneg k H (-p - 1).toNat (-q - 1).toNat)
      = (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫
            reindexDiag k H (by omega) (by omega) (by omega)
              (φneg k H (-(p + 1) - 1).toNat (-q - 1).toNat))
          ≫ MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q))
        + (Int.negOnePow p : ℤ) •
          ((eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫
              reindexDiag k H (by omega) (by omega) (by omega)
                (phiNegPos k H (q + 1).toNat (-(p + (q + 1))).toNat))
            ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q)) := by
  subst hqb
  rw [← Iso.cancel_iso_hom_left (termIso k H (p + (-1) + 1)).symm,
    Preadditive.comp_add, Linear.comp_smul]
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply MonoidAlgebra.lhom_ext'
  intro c
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, Iso.symm_hom,
    Rep.add_hom, Representation.IntertwiningMap.coe_add, Pi.add_apply,
    Rep.zsmul_hom, Representation.IntertwiningMap.coe_zsmul, Pi.smul_apply,
    Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.toLinearMap_apply]
  rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp,
    reindexDiag_φneg_comp_dcomp_termIso_inv_single k H p (-1) hp (le_refl _) c]
  -- RHS term1 (front leg `∂⊗1`): strip the leading `eqToHom`, then substitute the
  -- `φneg ∘ (∂⊗1)` frame helper.
  rw [eqToHom_termIso_inv_single' k H (p + -1 + 1) (p + 1 + -1) (by ring) c,
    ← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp,
    reindexDiag_φneg_comp_dTensorOne_termIso_inv_single (k := k) (H := H)
      (hBd := by omega)]
  -- RHS term2 (seam leg `1⊗∂`): strip the leading `eqToHom`, then substitute the
  -- `phiNegPos ∘ (1⊗seam)` frame helper.
  rw [eqToHom_termIso_inv_single' k H (p + -1 + 1) (p + (-1 + 1)) (by ring) c,
    ← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp]
  -- `erw` kept: plain `rw` does not find the pattern (dashboard/tools/sweep_erw.py, 2026-09-30).
  erw [reindexDiag_phiNegPos_comp_oneTensorSeam_termIso_inv_single (k := k) (H := H)
    (Q := (-(p + (-1 + 1))).toNat)]
  -- What remains is the combinatorial Alexander–Whitney seam identity at `q → q+1 = 0`
  -- on the basis single `c`, all three legs in `termIso`-frame `Finset.sum` normal form.
  -- Alexander–Whitney seam split: peel the final co-face insertion position
  -- `pos = Fin.last` off the `φneg` co-face sum.  The interior positions
  -- (`Fin.castSucc`) match RHS term1 (front-leg `∂⊗1` co-face sum); the final
  -- position (the shared boundary vertex at the seam `q → q+1 = 0`) matches RHS
  -- term2 (the `(-1)^p`-scaled `phiNegPos 0 Q` seam norm element).
  rw [Fin.sum_univ_castSucc, map_add]
  refine congr_arg₂ (· + ·) ?_ ?_
  · -- interior co-face faces vs. RHS term1.
    obtain ⟨a, rfl⟩ : ∃ a, p = Int.negSucc (a+1) := ⟨(-p).toNat-2, by omega⟩
    have hc : a + 2 = termEntries (Int.negSucc (a + 1) + -1 + 1) := by
      rw [show (Int.negSucc (a + 1) + -1 + 1 : ℤ) = Int.negSucc (a + 1) by ring,
        termEntries_negSucc]
    convert diagonalφ_neg_seam_interior_AW_match k H a (fun i => c (Fin.cast hc i)) using 1
    -- BUMP (A.1): `convert … using 1` now closes the former `e` residue itself and tags
    -- the two remaining congruence goals `e'_2`/`e'_3` (previously `e'_1`/`e'_2`).
    case e'_2 =>
      -- PERFORMANCE (hygiene-heartbeats-23-1): strip the `eqToHom ⊗ₘ eqToHom` codomain
      -- transport off the whole tensor in ONE `erw [eqToHom_tensor_termIso_inv_single_local …]`
      -- against the already-elaborated generic helper, instead of splitting with
      -- `Rep.hom_tensorHom` and rewriting each factor with `eqToHom_termIso_inv_single'` —
      -- the per-factor `erw` triggered a pathological
      -- `.toNat`/`negSucc` `whnf` costing ~51s (~1.3M heartbeats) on its own
      -- (ELABORATION.md techniques 9 + 11).
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun t _ => ?_
      erw [eqToHom_tensor_termIso_inv_single_local k H
          (-(((-Int.negSucc (a + 1) - 1).toNat + 1 : ℕ) : ℤ)) (Int.negSucc (a + 1))
          (-(((- -1 - 1 : ℤ).toNat + 1 : ℕ) : ℤ)) (Int.negSucc 0) (by omega) (by decide)]
      refine congrArg₂ (· • ·) rfl (congrArg₂ (· ⊗ₜ[k] ·) ?_ ?_)
      · refine congrArg _ (congrArg (fun u => MonoidAlgebra.single u (1 : k)) ?_)
        funext j
        simp only [negSplitFun, Fin.val_cast, finCongr_apply]
        apply insertNth_apply_eq_of_val_eq
        -- BUMP (A.1): the two `Fin.val` sides carry different (default-defeq) bounds, so
        -- `simp`'s closing `rfl` no longer fires; the equalities are definitional.
        · exact rfl
        · exact rfl
        · intro x x' hx
          exact congrArg c (Fin.ext (by simp [hx]))
      · refine congrArg _ (congrArg (fun u => MonoidAlgebra.single u (1 : k)) ?_)
        funext j
        simp only [negSplitFun, Fin.val_cast, finCongr_apply]
        apply insertNth_apply_eq_of_val_eq
        -- BUMP (A.1): the two `Fin.val` sides carry different (default-defeq) bounds, so
        -- `simp`'s closing `rfl` no longer fires; the equalities are definitional.
        · exact rfl
        · simp
        · intro x x' hx
          exact congrArg c (Fin.ext (by simp [hx]))
    case e'_3 =>
      -- RHS bridge (the `e'_2` residual of `cup-12-1-2-2-6-3-2-1-1-1-3`): the RHS
      -- term1 co-face sum (first tensor factor, inside `termIso.inv`) tensored with
      -- the fixed seam leg (second factor), carrying the `(eqToHom ⊗ₘ eqToHom)`
      -- codomain transport.  The analogue of the discharged LHS bridge `e'_1`, but
      -- with the double sum on the first factor and a fixed `single` second factor.
      -- Strip the `(eqToHom ⊗ₘ eqToHom)` codomain transport off the whole
      -- (double-sum first factor) ⊗ (fixed seam leg) using the sum-keeping
      -- `negneg_seam_Fstrip_sumL` (matched via `erw`, whose higher transparency
      -- reduces the dependent `termEntries` arity).  Only THEN reduce the sums
      -- and split each summand tensor factorwise (the per-summand tensor module is
      -- pinned once we are under `Finset.sum_congr`, as in the seam branch).
      have hlen : termEntries (Int.negSucc ((-(Int.negSucc (a + 1) + 1) - 1).toNat + 1))
          = a + 2 := by rw [termEntries_negSucc]; omega
      simp only [map_sum]
      erw [negneg_seam_Fstrip_sumL (k := k) (H := H)
          (a' := Int.negSucc ((-(Int.negSucc (a + 1) + 1) - 1).toNat + 1))
          (a'' := Int.negSucc (a + 1))
          (b' := Int.negSucc ((- -1 - 1 : ℤ).toNat)) (b'' := Int.negSucc 0)
          (ha := by omega) (hb := by decide)]
      simp only [TensorProduct.sum_tmul]
      refine Fintype.sum_equiv (finCongr hlen) _ _ (fun pos => ?_)
      refine Finset.sum_congr rfl (fun t _ => ?_)
      simp only [finCongr_apply, Fin.val_cast]
      refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ ?_
      · -- first factor: front co-face insertion tuple, relabelled.
        refine congrArg _ (congrArg (fun u => MonoidAlgebra.single u (1 * (-1) ^ (pos : ℕ))) ?_)
        funext j
        simp only [negSplitFun]
        apply insertNth_apply_eq_of_val_eq
        -- BUMP (A.1): the two `Fin.val` sides carry different (default-defeq) bounds, so
        -- `simp`'s closing `rfl` no longer fires; the equalities are definitional.
        · exact rfl
        · exact rfl
        · intro x x' hx
          exact congrArg c (Fin.ext (by simp [hx]))
      · -- second factor: the fixed seam leg (`b = 0`), relabelled.
        refine congrArg _ (congrArg (fun u => MonoidAlgebra.single u (1 : k)) ?_)
        funext j
        simp only [negSplitFun, Fin.val_cast]
        exact congrArg c (Fin.ext (by simp))
  · -- seam boundary face (`pos = last`) vs. RHS term2.
    -- Rewrite the RHS seam leg with the norm-collapse helper
    -- `phiNegPos_comp_oneTensorSeam_mixedDomainIso_inv_single`: the seam
    -- differential `X.d 0 (-1)` on the `phiNegPos 0 Q` last factor becomes the
    -- norm element `seamNorm = ∑_d single d 1` through `termIso (-1)`, and the
    -- `∑_{t : Fin 0 → H}` positive τ-sum (`P = 0`) is the single empty term.
    rw [phiNegPos_comp_oneTensorSeam_mixedDomainIso_inv_single]
    conv_rhs => rw [Finset.univ_unique, Finset.sum_singleton]
    -- Split both `eqToHom ⊗ eqToHom` / `eqToHom ⊗ 𝟙` codomain wrappers factorwise
    -- (`Rep.hom_tensorHom` + linearity), exposing the two tensor factors.
    simp only [map_sum, map_smul, Rep.hom_tensorHom]
    -- Sign reconciliation, then the transport-free boundary-face identity: seam-norm
    -- reindex via `Equiv.funUnique`, the first factor is `c` (the `mixedNegIso` front
    -- block, `Fin.snoc_castSucc`), the second is `fun _ => x` (`Fin.snoc_last`).
    rw [neg_one_pow_last_termEntries_negOnePow k p (by omega), ← Finset.smul_sum]
    rw [← Int.cast_smul_eq_zsmul (R := k)]
    refine congrArg (fun y => (((p.negOnePow : ℤ) : k)) • y) ?_
    have hseam : seamNorm k H
        = ∑ d : Fin (termEntries (-1 : ℤ)) → H, MonoidAlgebra.single d (1 : k) := rfl
    rw [Representation.IntertwiningMap.tensor_apply, Rep.hom_id,
        Representation.IntertwiningMap.id_apply, hseam, map_sum,
        TensorProduct.tmul_sum]
    have : Unique (Fin (termEntries (-1 : ℤ))) := inferInstanceAs (Unique (Fin 1))
    refine Fintype.sum_equiv
      (Equiv.funUnique (Fin (termEntries (-1 : ℤ))) H).symm _ _ ?_
    intro x
    rw [Representation.IntertwiningMap.tensor_apply]
    refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ ?_
    · -- first factor: negSplit front block (independent of `x`) vs `mixedNegIso` block
      rw [mixedNegIso, Iso.trans_inv, Rep.hom_comp,
        Representation.IntertwiningMap.comp_apply, eqToIso.inv,
        eqToHom_ofMulAction_single_smul]
      · -- The tuple is typed `Fin ((-p-1).toNat + 1) → H` while the lemma expects
        -- `Fin (termEntries _) → H`; `sweep_erw.py` (2026-09-30) showed the outer rewrite fires as
        -- `rw`, the inner one still needs `erw` (plain `rw` fails to find the pattern).
        rw [eqToHom_termIso_inv_single' (k := k) (H := H)]
        · erw [eqToHom_termIso_inv_single' (k := k) (H := H)]
          · refine congrArg _ (congrArg (MonoidAlgebra.single · (1 : k)) ?_)
            funext i
            obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = Int.negSucc n := ⟨(-p - 1).toNat, by omega⟩
            have hi : (↑i : ℕ) < n + 1 := by have := i.isLt; simpa using this
            simp only [negSplitFun, Fin.insertNth_last']
            trans (c ⟨↑i, hi⟩)
            · rw [← Fin.snoc_castSucc (α := fun _ => H) (x := x) (p := c) (i := ⟨↑i, hi⟩)]
              exact congrArg (Fin.snoc c x) (Fin.ext rfl)
            · symm
              convert Fin.append_left (m := n + 1) (n := 0) _ default ⟨↑i, hi⟩ using 2 <;>
                first
                  | omega
                  | exact heq_of_eq (Fin.ext rfl)
                  | exact Fin.ext rfl
          · omega
        · omega
      · exact (termEntries_neg_add 0 _).symm
    · -- second factor: negSplit seam vertex `= fun _ => x`
      rw [eqToHom_termIso_inv_single' (k := k) (H := H)]
      · refine congrArg _ (congrArg (MonoidAlgebra.single · (1 : k)) ?_)
        funext i
        obtain rfl := Unique.eq_default i
        simp only [negSplitFun, Fin.insertNth_last', Equiv.funUnique_symm_apply,
          uniqueElim_default]
        obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = Int.negSucc n := ⟨(-p - 1).toNat, by omega⟩
        convert Fin.snoc_last (α := fun _ => H) (p := c) (x := x) using 2
        refine Fin.ext ?_
        have ht : termEntries (Int.negSucc n + -1 + 1) = n + 1 := by
          rw [show Int.negSucc n + -1 + 1 = Int.negSucc n from by ring, termEntries_negSucc]
        have hlt : ((default : Fin (termEntries (-1))) : ℕ) < 1 :=
          (default : Fin (termEntries (-1))).isLt
        simp only [finCongr_apply_coe, Fin.val_last, Fin.val_cast, ht]
        omega
      · norm_num



end CFT.Cup
