/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Diagonal

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalComposite

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalNegPos

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferentialSeam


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

* `groupCohomology.reindexDiag_phiNegPos_comp_oneTensorSeam_termIso_inv_single` — seam leg
  (`(p, 0)` neighbour, `phiNegPos 0 Q`, second-factor seam `X.d 0 (-1)`).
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
noncomputable local instance fintypeOfFiniteNegNeg : Fintype H := Fintype.ofFinite H

open TateCohomology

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

/-- **Seam-leg frame at a variable positive-factor index.**  The form of
`reindexDiag_phiNegPos_comp_oneTensorSeam_termIso_inv_single` whose `phiNegPos` index is a
variable `P` with `hP : P = 0`, so consumers that reach the seam leg at another spelling of `0`
(e.g. `(-1 + 1).toNat` after `subst q = -1`) rewrite with plain `rw`; the right-hand side is the
base lemma's, at the literal `0`. -/
lemma reindexDiag_phiNegPos_comp_oneTensorSeam_termIso_inv_single_of (P Q : ℕ) [NeZero Q]
    (hP : P = 0) (A' B' C' : ℤ) (hA : A' = -(Q : ℤ)) (hB : -(P : ℤ) - (Q : ℤ) = B')
    (hC : (P : ℤ) = C') (c : Fin (termEntries A') → H) :
    (reindexDiag k H hA hB hC (phiNegPos k H P Q)
        ≫ MonoidalCategory.tensorHom (𝟙 ((completeStandardComplex k H).X B'))
            ((completeStandardComplex k H).d C' (-1))).hom
        ((termIso k H A').inv.hom (MonoidAlgebra.single c (1 : k)))
      = (MonoidalCategory.tensorHom
            (eqToHom (congrArg (completeStandardComplex k H).X
              (show -(0 : ℤ) - (Q : ℤ) = B' by rw [← hB, hP, Nat.cast_zero])))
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
  subst hP
  exact reindexDiag_phiNegPos_comp_oneTensorSeam_termIso_inv_single k H Q A' B' C' hA hB hC c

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

-- The four private helpers below were extracted from the old 177-line proof of
-- `diagonalφ_neg_seam_matching` (port-cup-l09-1).  Since port-cup-l09-1-1 that proof goes through
-- the explicit-arity frames `negneg_seam_interior_frame` / `negneg_seam_face_frame` and no longer
-- uses them; they are kept because the gate freezes existing statements against the merge base.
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

/-- `insertNth_apply_eq_of_val_eq` for two reindexings `c ∘ f`, `c ∘ f'` of one tuple `c`
(extracted from `diagonalφ_neg_seam_matching`, where all three co-face tuple matches have this
shape): it suffices that the insertion positions, the read positions and the reindexings agree
on values. -/
private lemma insertNth_reindex_apply_eq {α : Type*} {N M L : ℕ} (c : Fin L → α) {tt : α}
    {P : Fin (N + 1)} {P' : Fin (M + 1)} {f : Fin N → Fin L} {f' : Fin M → Fin L}
    {j : Fin (N + 1)} {j' : Fin (M + 1)}
    (hP : (P : ℕ) = (P' : ℕ)) (hj : (j : ℕ) = (j' : ℕ))
    (hf : ∀ (x : Fin N) (x' : Fin M), (x : ℕ) = (x' : ℕ) → (f x : ℕ) = (f' x' : ℕ)) :
    (Fin.insertNth P tt (fun x => c (f x)) : Fin (N + 1) → α) j
      = (Fin.insertNth P' tt (fun x => c (f' x)) : Fin (M + 1) → α) j' :=
  insertNth_apply_eq_of_val_eq tt P P' _ _ j j' hP hj fun x x' hx =>
    congrArg c (Fin.ext (hf x x' hx))

/-- Sign reconciliation of `diagonalφ_neg_seam_matching` (extracted from its proof): for
`p < 0`, the sign `(-1)^{last}` of the final co-face position is `p.negOnePow`. -/
private lemma neg_one_pow_last_termEntries_negOnePow (p : ℤ) (hp : p < 0) :
    (-1 : k) ^ (↑(Fin.last (termEntries (p + -1 + 1))) : ℕ) = (↑p.negOnePow : k) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = Int.negSucc n := ⟨(-p - 1).toNat, by omega⟩
  rw [Fin.val_last, show Int.negSucc n + -1 + 1 = Int.negSucc n from by ring,
    termEntries_negSucc, show Int.negSucc n = -((n + 1 : ℕ) : ℤ) from by
      rw [Int.negSucc_eq]; push_cast; ring,
    Int.negOnePow_neg, Int.cast_negOnePow_natCast]

/-- **Degree transport of a `negSucc`-spelled basis single.**  The `Int.negSucc m` mirror of
`eqToHom_termIso_inv_single_smul`: the `eqToHom` frame starts at the `-(↑(m + 1))` spelling while
the basis single is spelled at `termIso (Int.negSucc m)` (the two degrees agree only through
`Int.neg`).  Stated at that crossed spelling so consumers rewrite with plain `rw`. -/
lemma eqToHom_termIso_negSucc_inv_single_smul (m : ℕ) {b : ℤ} (h : -(↑(m + 1) : ℤ) = b)
    (e : (X).X (-(↑(m + 1) : ℤ)) = (X).X b) (c : Fin (termEntries (Int.negSucc m)) → H)
    (r : k) :
    (eqToHom e).hom ((termIso k H (Int.negSucc m)).inv.hom (MonoidAlgebra.single c r))
      = (termIso k H b).inv.hom
          (MonoidAlgebra.single (fun i => c (finCongr (congrArg termEntries h).symm i)) r) :=
  eqToHom_termIso_inv_single_smul h e c r

/-- **Explicit-arity frame of the interior co-face branch of `diagonalφ_neg_seam_matching`**
(`p ≤ -2`, `q = -1`).  After the three frame helpers, the interior (`Fin.castSucc`) co-face
positions of the LHS leg must match RHS term1.  In the ℤ statement the arities are spelled
`termEntries (p + -1 + 1)`, `(-p - 1).toNat`, `(-(p + 1) - 1).toNat`, `(- -1 - 1).toNat`; here
each is a bound natural (`L`, `N`, `M`, `b`, with `L'` the arity of the recast tuple) tied only
by the equations the `finCongr`/`Fin.cast` relabels already carry, and the `eqToHom` frame
targets are bound degrees `P`, `C`.  `subst` then collapses every relabel to the clean
`Fin (M + 2)` frame of `diagonalφ_neg_seam_interior_AW_match` (task port-cup-l09-1-1), so no
`Fin.cast` bookkeeping survives.  The caller instantiates it by unification.

blueprint.tex `cup:tate` (proof, negative degree formula; AW interior co-face faces). -/
theorem negneg_seam_interior_frame {L L' N M b : ℕ} {P C : ℤ} (c : Fin L → H)
    (e₁ : N + b + 2 = L + 1) (e₂ : L' = L) (e₃ : M + b + 2 = L')
    (h₁ : (X).X (-(↑(N + 1) : ℤ)) = (X).X P) (h₂ : (X).X (-(↑(b + 1) : ℤ)) = (X).X C)
    (h₃ : (X).X (-(↑(M + 2) : ℤ)) = (X).X P) (h₄ : (X).X (-(↑(b + 1) : ℤ)) = (X).X C)
    (hP : -(↑(N + 1) : ℤ) = P) (hb : b = 0) (hC : C = -1) :
    (eqToHom h₁ ⊗ₘ eqToHom h₂).hom
      (∑ i : Fin L, ∑ t : H, (-1 : k) ^ (i.castSucc : ℕ) •
        ((termIso k H (-(↑(N + 1) : ℤ))).inv.hom
            (MonoidAlgebra.single
              (negSplitFun N b fun x =>
                (Fin.insertNth i.castSucc t c : Fin (L + 1) → H) (finCongr e₁ x)).1 1)
          ⊗ₜ[k] (termIso k H (-(↑(b + 1) : ℤ))).inv.hom
            (MonoidAlgebra.single
              (negSplitFun N b fun x =>
                (Fin.insertNth i.castSucc t c : Fin (L + 1) → H) (finCongr e₁ x)).2 1)))
    = (eqToHom h₃ ⊗ₘ eqToHom h₄).hom
      ((termIso k H (Int.negSucc (M + 1))).inv.hom
          (∑ pos : Fin (M + 2), ∑ τ : H,
            MonoidAlgebra.single (Fin.insertNth pos τ
              (negSplitFun M b fun i => c (Fin.cast e₂ (finCongr e₃ i))).1)
              ((1 : k) * (-1) ^ (pos : ℕ)))
        ⊗ₜ[k] (termIso k H (Int.negSucc b)).inv.hom
          (MonoidAlgebra.single
            (negSplitFun M b fun i => c (Fin.cast e₂ (finCongr e₃ i))).2 1)) := by
  subst hb e₂
  obtain rfl : L' = M + 2 := by omega
  obtain rfl : N = M + 1 := by omega
  obtain rfl : P = Int.negSucc (M + 1) := by omega
  obtain rfl : C = Int.negSucc 0 := by omega
  have h0 : -((0 + 1 : ℕ) : ℤ) = Int.negSucc 0 := by omega
  have hM : -((M + 2 : ℕ) : ℤ) = Int.negSucc (M + 1) := by omega
  convert diagonalφ_neg_seam_interior_AW_match k H M c using 1
  · simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
    rw [tensorHom_apply_tmul, eqToHom_termIso_inv_single_smul hP,
      eqToHom_termIso_inv_single_smul h0]
    congr 3
  · simp only [map_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
    rw [tensorHom_apply_tmul]
    rw [eqToHom_termIso_negSucc_inv_single_smul k H (M + 1) hM,
      eqToHom_termIso_negSucc_inv_single_smul k H 0 h0]
    simp only [finCongr_apply, Fin.cast_eq_self]
    rfl

/-- **Explicit-arity frame of the seam face of `diagonalφ_neg_seam_matching`**
(`p ≤ -2`, `q = -1`, co-face position `Fin.last`).  The final co-face insertion of the LHS
leg (the shared boundary vertex at the seam `q → q + 1 = 0`) matches RHS term2, the
`p.negOnePow`-scaled `phiNegPos 0 Q` seam leg.  As in `negneg_seam_interior_frame`, every
arity of the ℤ statement is a bound natural tied by the relabel equations, so after `subst`
the identity is the clean `Fin (N + 1)` one: the seam differential produces the norm element
(`phiNegPos_comp_oneTensorSeam_mixedDomainIso_inv_single`, `seamNorm_eq_sum`), reindexed by
`Equiv.funUnique`; the front block is `c` and the seam vertex is the inserted `t`.

blueprint.tex `cup:tate` (proof, negative degree formula; AW seam face). -/
theorem negneg_seam_face_frame {L L'' N b Q : ℕ} [NeZero Q] {P : ℤ} (c : Fin L → H)
    (e₁ : N + b + 2 = L + 1) (e₂ : L'' = L) (e₄ : Q = L'')
    (h₁ : (X).X (-(↑(N + 1) : ℤ)) = (X).X P) (h₂ : (X).X (-(↑(b + 1) : ℤ)) = (X).X (-1))
    (h₅ : (X).X (-0 - (Q : ℤ)) = (X).X P) (hP : -(↑(N + 1) : ℤ) = P) (hb : b = 0) :
    (eqToHom h₁ ⊗ₘ eqToHom h₂).hom
      (∑ t : H, (-1 : k) ^ (Fin.last L : ℕ) •
        ((termIso k H (-(↑(N + 1) : ℤ))).inv.hom
            (MonoidAlgebra.single (negSplitFun N b fun x =>
              (Fin.insertNth (Fin.last L) t c : Fin (L + 1) → H) (finCongr e₁ x)).1 1)
          ⊗ₜ[k] (termIso k H (-(↑(b + 1) : ℤ))).inv.hom
            (MonoidAlgebra.single (negSplitFun N b fun x =>
              (Fin.insertNth (Fin.last L) t c : Fin (L + 1) → H) (finCongr e₁ x)).2 1)))
    = (P.negOnePow : ℤ) • (eqToHom h₅ ⊗ₘ 𝟙 ((X).X (-1))).hom
      ((𝟙 ((X).X (-0 - (Q : ℤ))) ⊗ₘ (X).d 0 (-1)).hom
        ((phiNegPos k H 0 Q).hom ((mixedDomainIso k H Q).inv.hom
          (MonoidAlgebra.single (fun i => c (Fin.cast e₂ (finCongr e₄ i))) 1)))) := by
  subst hb e₂ e₄
  obtain rfl : Q = N + 1 := by omega
  obtain rfl : P = Int.negSucc N := by omega
  have h0 : -((0 + 1 : ℕ) : ℤ) = -1 := by omega
  have hN : -((0 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ) = Int.negSucc N := by omega
  rw [phiNegPos_comp_oneTensorSeam_mixedDomainIso_inv_single]
  conv_rhs => rw [Finset.univ_unique, Finset.sum_singleton]
  simp only [map_sum, map_smul, tensorHom_apply_tmul, mixedNegIso_inv, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply,
    eqToHom_ofMulAction_single_smul (k := k) (H := H) (h := (termEntries_neg_add 0 (N + 1)).symm),
    eqToHom_termIso_inv_single_smul hN,
    eqToHom_termIso_inv_single_smul hP, eqToHom_termIso_inv_single_smul h0, Rep.hom_id,
    Representation.IntertwiningMap.id_apply, seamNorm_eq_sum, TensorProduct.tmul_sum]
  rw [← Finset.smul_sum, ← Int.cast_smul_eq_zsmul (R := k), Fin.val_last,
    show (Int.negSucc N).negOnePow = ((N + 1 : ℕ) : ℤ).negOnePow by
      rw [show Int.negSucc N = -((N + 1 : ℕ) : ℤ) by omega, Int.negOnePow_neg],
    Int.cast_negOnePow_natCast]
  refine congrArg ((-1 : k) ^ (N + 1) • ·) (Fintype.sum_equiv (Equiv.funUnique (Fin 1) H).symm _ _
    fun x => ?_)
  congr 3 <;> funext i
  · have hi : (i : ℕ) ≤ N := Nat.le_of_lt_succ i.isLt
    simp only [Nat.reduceAdd, negSplitFun, Nat.add_zero, finCongr_refl, Equiv.refl_apply,
      Fin.insertNth_last', Fin.snoc, Order.lt_add_one_iff, Fin.castLT_mk, Fin.eta, cast_eq,
      dite_eq_ite, Fin.val_eq_zero, add_zero, lt_self_iff_false, ↓reduceDIte, termEntries_negSucc,
      Int.natCast_add, Int.cast_ofNat_Int, hi, ↓reduceIte, Fin.append, Fin.addCases, Int.neg_zero,
      finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
    exact congrArg c (Fin.ext rfl)
  · simp [negSplitFun, Fin.insertNth_last', Fin.snoc]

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
helpers `import groupCohomology.Diagonal`, so hosting the lemma in `Diagonal.lean` would
be an import cycle.  `diagonalφ_chain_neg` (in `CFT/Cup/DiagonalChain.lean`,
which imports this file) cites it.

Proof: basis reduction, substitute the three frame helpers, then verify the
Alexander–Whitney seam identity at `q → q+1 = 0`.

blueprint.tex `cup:tate` (proof, negative degree formula, negneg seam boundary). -/
theorem diagonalφ_neg_seam_matching (p q : ℤ) (hp : p ≤ -2) (hqb : q = -1)
    [NeZero (-(p + (q + 1))).toNat] :
    (X).d (p + q + 1) (p + q) ≫ reindexDiag k H (by omega) (by omega) (by omega)
        (φneg k H (-p - 1).toNat (-q - 1).toNat)
      = (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫
            reindexDiag (A' := (p + 1) + q) k H (by omega) (by omega) (by omega)
              (φneg k H (-(p + 1) - 1).toNat (-q - 1).toNat))
          ≫ MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q))
        + (Int.negOnePow p : ℤ) •
          ((eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫
              reindexDiag (A' := p + (q + 1)) k H (by omega) (by omega) (by omega)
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
  rw [reindexDiag_phiNegPos_comp_oneTensorSeam_termIso_inv_single_of k H (-1 + 1 : ℤ).toNat
    (-(p + (-1 + 1))).toNat rfl]
  -- Alexander–Whitney seam split: the interior co-face positions (`Fin.castSucc`) match RHS
  -- term1, the final one (the seam vertex) RHS term2; both in explicit-arity frames.
  rw [Fin.sum_univ_castSucc, map_add]
  refine congr_arg₂ (· + ·) ?_ ?_
  · exact negneg_seam_interior_frame k H c _ _ _ _ _ _ _ (by omega) rfl rfl
  · exact negneg_seam_face_frame k H c _ _ _ _ _ _ (by omega) rfl

end groupCohomology
