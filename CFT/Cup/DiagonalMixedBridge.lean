/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Cup.Diagonal
import CFT.Cup.DiagonalMixedRHS
import CFT.Cup.DiagonalMixedLHS
import CFT.Cup.DiagonalChainPlusMinus
import CFT.Cup.DiagonalComposite


/-!
# `reindexDiag`/`eqToHom` transport bridges for the interior mixed chain (`cup:tate`)

blueprint.tex `\label{cup:tate}` (proof, mixed degree formula RHS, ~lines 2045–2049).

Shared substrate for the interior branch (`0 ≤ p`, `q ≤ -1`, `0 ≤ p+q`, `q ≠ -1`,
so `q ≤ -2`) of `CFT.Cup.diagonalφ_chain_plusMinus` (`CFT/Cup/Diagonal.lean`).

After `diagonalφ_plusMinus` rewrites the three neighbours to their
`reindexDiag (phiPlusMinus …)` normal forms, each of the three families of the
chain-identity goal is a `reindexDiag`/`eqToHom` degree transport wrapped around
an already-completed basis normal form.  This file strips those transports on a
permutation-module basis single tuple, landing on the normal forms of
`DiagonalMixedLHS`/`DiagonalMixedRHS`/`DiagonalChainPlusMinus`, so that the
combinatorial matching (`cup-12-1-2-3-1-3-2`) and final assembly
(`cup-12-1-2-3-1-3-3`) work on clean `Finsupp` sums.

This file collects the three per-family bridges (siblings
`cup-12-1-2-3-1-3-1-1`, `-1-2`, `-1-3`): the LHS bridge, the RHS family 1
(`∂ ⊗ 1`) bridge/core, and the RHS family 2 (`1 ⊗ ∂`) bridge.

## Reuse

`cup:tate` is a `build` node.  These bridges are thin transports over
`CFT.Cup.reindexDiag` (`CFT/Cup/Diagonal.lean`), `CFT.Cup.termIso_eqToIso`
(`CFT/Cup/DiagonalComposite.lean`), and the completed normal forms
`CFT.Cup.phiPlusMinus_hom_termIso_inv_single`,
`CFT.Cup.tensorRightDiff_single`, `CFT.Cup.termIso_d_negSucc_single`.

## Main declarations

* `CFT.Cup.lhs_reindexDiag_single` — the **LHS bridge** (`cup-12-1-2-3-1-3-1-1`):
  evaluates `X.d (p+q+1) (p+q) ≫ reindexDiag(…φ_{p,q})` on a basis single,
  stripping `reindexDiag`, and lands on the LHS normal form
  `CFT.Cup.phiPlusMinus_d_single` (`a = (p+q).toNat`, `b = (-q).toNat`).
* `CFT.Cup.phiPlusMinus_comp_dTensorOne_termIso_inv_single_smul` and
  `CFT.Cup.rhsFamily1_reindexDiag_termIso_inv_single` — the **RHS family 1**
  (`∂ ⊗ 1`) tensor-factor core and its `reindexDiag` transport bridge
  (`cup-12-1-2-3-1-3-1-2`).
* `CFT.Cup.rhsFamily2_reindexDiag_termIso_inv_single` — **RHS family 2** bridge
  (`cup-12-1-2-3-1-3-1-3`).
-/

open CategoryTheory MonoidalCategory

namespace CFT.Cup

universe u

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [Finite H] [DecidableEq H]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/Diagonal.lean` does.
noncomputable local instance fintypeOfFiniteMixedBridge : Fintype H := Fintype.ofFinite H

open CFT.Foundations

local notation3 "X" => completeStandardComplex k H

variable {k H}

/-- **RHS family 1 tensor-factor differential core** (`cup:tate`, interior mixed
chain, `q ≤ -2`): post-composing the mixed diagonal family `phiPlusMinus P (m+1)`
(front degree `↑P + ↑(m+1)`) with the front-factor differential `∂ ⊗ 1` evaluated
on a domain basis single tuple `single σ r`.  Applying `phiPlusMinus` first (a
`τ`-sum over `τ : Fin (m+1) → H`, via `phiPlusMinus_hom_termIso_inv_single`) and
then letting `X.d (↑P+↑(m+1)) (↑(P+m))` act on the LEFT factor
(`termIso_conj_d_single`), the result is the `τ`-sum of the alternating face-drop
sum of the front block `plusMinusFront P (m+1) σ τ` tensored with the (unchanged)
reversed back block.

Generalises `phiPlusMinus_one_comp_dTensorOne_termIso_inv_single` (`m = 0`,
`r = 1`) to arbitrary interior `m` and scalar `r`; the `r = 1` case is
`CFT.Cup.phiPlusMinus_comp_dTensorOne_termIso_inv_single`
(`CFT/Cup/DiagonalChainPlusMinus.lean`), so this scalar-general variant carries
the `_smul` suffix.

blueprint.tex `cup:tate` (proof, mixed degree formula RHS family 1, ~lines
2045–2049). -/
lemma phiPlusMinus_comp_dTensorOne_termIso_inv_single_smul (P m : ℕ)
    (σ : Fin (termEntries (P : ℤ)) → H) (r : k) :
    (MonoidalCategory.tensorHom ((X).d ((↑P : ℤ) + ↑(m + 1)) (↑(P + m)))
        (𝟙 ((X).X (-(↑(m + 1) : ℤ))))).hom
        ((phiPlusMinus k H P (m + 1) (Nat.succ_le_succ (Nat.zero_le _))).hom
          ((termIso k H (↑P)).inv.hom (MonoidAlgebra.single σ r)))
      = ∑ τ : Fin (m + 1) → H,
          ((termIso k H (↑(P + m))).inv.hom
              (∑ i : Fin (P + m + 1 + 1),
                MonoidAlgebra.single (faceDrop (H := H) i (plusMinusFront P (m + 1) σ τ))
                  (r * (-1 : k) ^ (i : ℕ))))
            ⊗ₜ[k] ((termIso k H (-(↑(m + 1) : ℤ))).inv.hom
              (MonoidAlgebra.single (plusMinusBack (m + 1) (Nat.succ_le_succ (Nat.zero_le _)) τ)
                (1 : k))) := by
  rw [phiPlusMinus_hom_termIso_inv_single k P (m + 1) (Nat.succ_le_succ (Nat.zero_le _)) σ r,
    map_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ rfl
  -- The front factor's differential is the Alexander–Whitney positive face sum
  -- (`termIso_d_ofNat`); the front-degree cast `↑P + ↑(m+1) = ↑((P+m)+1)` is defeq.
  have hd := termIso_d_ofNat k H (P + m) (plusMinusFront P (m + 1) σ τ) r
  have h2 := congrArg (fun x => (termIso k H (↑(P + m))).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  exact h2

/-- `termEntries` at a nonnegative integer: `termEntries p = p.toNat + 1`. -/
lemma termEntries_of_nonneg (p : ℤ) (hp : 0 ≤ p) : termEntries p = p.toNat + 1 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
  rw [termEntries_ofNat]; simp

/-- `termEntries` at a strictly negative integer: `termEntries q = (-q).toNat`. -/
lemma termEntries_of_neg (q : ℤ) (hq : q ≤ -1) : termEntries q = (-q).toNat := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = Int.negSucc m := ⟨(-q).toNat - 1, by omega⟩
  rw [termEntries_negSucc]; omega

variable (k H)

/-- Degree-cast congruence for `phiPlusMinus`: at equal natural arguments the
two morphisms differ only by `eqToHom` reindexing of domain and codomain. -/
lemma phiPlusMinus_cast (n m n' m' : ℕ) (hm : 1 ≤ m) (hn : n = n') (hmm : m = m') :
    phiPlusMinus k H n m hm
      = eqToHom (by rw [hn]) ≫ phiPlusMinus k H n' m' (hmm ▸ hm)
          ≫ eqToHom (by rw [hn, hmm]) := by
  subst hn; subst hmm; simp

/-- **LHS `reindexDiag` transport bridge** (`cup:tate`, interior `q ≤ -2`).

For `0 ≤ p`, `q ≤ -1`, `0 ≤ p+q`, the left-hand side of the interior mixed chain
identity `X.d (p+q+1) (p+q) ≫ reindexDiag(…) (phiPlusMinus (p+q).toNat (-q).toNat)`
— the assembled diagonal `diagonalφ_{p,q}` precomposed with the standard
differential — evaluated on a basis single tuple `single c r` (transported through
`termIso (p+q+1)`) and pushed through the codomain permutation-module
identification `tensorIso (termIso p) (termIso q) ≪≫ ofMulActionTensorIso` at the
target degrees `(p, q)`, equals the explicit LHS normal form
`phiPlusMinus_d_single` with `a = (p+q).toNat`, `b = (-q).toNat`:

  `∑_{i} ∑_{τ} single ((c'∘i.succAbove) ⌢ τ, τ∘rev) (r·(-1)^i)`,

where `c' = c ∘ finCongr` is the domain tuple recast to `Fin ((p+q).toNat+1+1)`.

The `reindexDiag` (`eqToHom`) degree transports collapse because, at the target
degrees, `p = ((p+q).toNat + (-q).toNat : ℤ)` and `q = -((-q).toNat : ℤ)`, so the
codomain identification already coincides with the one used by
`phiPlusMinus_d_single`; the residual domain/`X.d` degree cast (`p+q+1` vs
`(p+q).toNat + 1`) is bridged by `termIso_eqToIso`.

blueprint.tex `cup:tate` (proof, mixed degree formula LHS, ~lines 2045–2049). -/
theorem lhs_reindexDiag_single (p q : ℤ) (hp : 0 ≤ p) (hq : q ≤ -1) (hs : 0 ≤ p + q)
    (c : Fin (termEntries (p + q + 1)) → H) (r : k) :
    (tensorIso (termIso k H p) (termIso k H q)
        ≪≫ ofMulActionTensorIso (k := k) (H := H)
            (Fin (termEntries p) → H) (Fin (termEntries q) → H)).hom.hom
      (((X).d (p + q + 1) (p + q)
          ≫ reindexDiag k H (by omega) (by omega) (by omega)
              (phiPlusMinus k H (p + q).toNat (-q).toNat (by omega))).hom
        ((termIso k H (p + q + 1)).inv.hom (MonoidAlgebra.single c r)))
      = ∑ i : Fin ((p + q).toNat + 1 + 1), ∑ τ : Fin (-q).toNat → H,
          MonoidAlgebra.single
            ( (fun j : Fin (termEntries p) => Fin.append
                ((c ∘ finCongr (by
                    rw [termEntries_of_nonneg (p + q + 1) (by omega)]; omega)) ∘ i.succAbove) τ
                (finCongr (by
                    rw [termEntries_of_nonneg p hp]; omega) j)),
              (fun j : Fin (termEntries q) =>
                τ (Fin.rev (finCongr (termEntries_of_neg q hq) j))) )
            (r * (-1 : k) ^ (i : ℕ)) := by
  -- Route (see `tasks/cup-12-1-2-3-1-3-1-1-1.yaml`): subst `q = -↑b`,
  -- `p = ↑A + ↑b` (so `a = (p+q).toNat = A`, `b = (-q).toNat`), then bridge the
  -- residual degree casts `↑A + ↑b + -↑b` ↔ `↑A` in the dependent `X.X`/`termIso`
  -- positions via `termIso_eqToIso` + the `dgen` differential-cast pattern
  -- (template `CFT.Cup.mixedNegIso_conj_d_single`), collapse `reindexDiag`
  -- (`reindexDiag_rfl`, proof-irrelevant `eqToHom`), apply
  -- `CFT.Cup.phiPlusMinus_d_single`, and reconcile the `finCongr` reindexings.
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, q = -(b : ℤ) := ⟨(-q).toNat, by omega⟩
  obtain ⟨A, rfl⟩ : ∃ A : ℕ, p = (A : ℤ) + (b : ℤ) := ⟨(p + -(b : ℤ)).toNat, by omega⟩
  have hb : 1 ≤ b := by omega
  have hgt : ((A:ℤ)+↑b+ -↑b).toNat = A := by omega
  have hbt : (- -(b:ℤ)).toNat = b := by omega
  have dgen : ∀ (x y x' y' : ℤ) (hx : x = x') (hy : y = y'),
      (completeStandardComplex k H).d x y
        = eqToHom (by rw [hx]) ≫ (completeStandardComplex k H).d x' y' ≫ eqToHom (by rw [hy]) := by
    intro x y x' y' hx hy; subst hx; subst hy; simp
  rw [phiPlusMinus_cast k H ((↑A+↑b+ -↑b : ℤ).toNat) ((- -(↑b : ℤ)).toNat) A b
        (by omega) (by omega) (by omega)]
  rw [dgen (↑A+↑b+ -↑b+1) (↑A+↑b+ -↑b) (↑A+1) (↑A) (by ring) (by ring)]
  have tigen : ∀ (D D' : ℤ) (h : D = D'),
      termIso k H D = eqToIso (by rw [h]) ≪≫ termIso k H D' ≪≫ eqToIso (by rw [h]) := by
    intro D D' h; subst h; simp
  rw [tigen (↑A+↑b+ -↑b+1) (↑A+1) (by ring)]
  simp only [reindexDiag, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rw [← Rep.comp_apply, ← Rep.comp_apply]
  simp only [Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  -- Collapse the codomain `eqToHom` transports (all identities at matching degrees).
  have teq : ∀ {W X' Y Z : Rep k H} (h1 : W = Y) (h2 : X' = Z),
      (eqToHom h1 ⊗ₘ eqToHom h2) = eqToHom (by rw [h1, h2]) := by
    intro W X' Y Z h1 h2; subst h1; subst h2; simp
  simp only [teq, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  -- The leading `eqToHom` on the permutation module reindexes the tuple by `finCongr`.
  have eqfree : ∀ {a b : ℕ} (h : a = b) (cc : Fin a → H) (rr : k),
      (eqToHom (show Rep.ofMulAction k H (Fin a → H)
            = Rep.ofMulAction k H (Fin b → H) by rw [h])).hom (MonoidAlgebra.single cc rr)
        = MonoidAlgebra.single (fun i => cc (finCongr h.symm i)) rr := by
    intro a b h cc rr; subst h; simp
  have heq : termEntries ((A : ℤ) + ↑b + -↑b + 1) = termEntries ((A : ℤ) + 1) := by
    rw [show ((A : ℤ) + ↑b + -↑b + 1) = (A : ℤ) + 1 from by ring]
  -- BUMP (A.1, `.types`): feed the core lemma a tuple relabelled by a `finCongr` whose
  -- source is literally `Fin (A + 1 + 1)` (the binder type of `phiPlusMinus_d_single`), not
  -- `Fin (termEntries (↑A + 1))`: otherwise the closing index computation carries a
  -- `finCongr` applied across the `termEntries` `def` seam, which `simp` can no longer see
  -- through at `reducible` (`Fin.coe_cast`/`finCongr_apply` fail to unify the argument type).
  have heq2 : A + 1 + 1 = termEntries ((A : ℤ) + ↑b + -↑b + 1) := by
    rw [heq, termEntries_of_nonneg _ (by omega)]; omega
  have key := phiPlusMinus_d_single k H A b hb (fun i => c (finCongr heq2 i)) r
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Iso.trans_hom,
    eqfree heq] at key ⊢
  refine key.trans ?_
  refine Fintype.sum_equiv
    (finCongr (by omega : A + 1 + 1 = ((A:ℤ) + (b:ℤ) + -(b:ℤ)).toNat + 1 + 1)) _ _ (fun i => ?_)
  refine Fintype.sum_equiv
    (Equiv.arrowCongr (finCongr (by omega : b = (- -(b:ℤ)).toNat)) (Equiv.refl H)) _ _ (fun τ => ?_)
  refine congr_arg₂ MonoidAlgebra.single (Prod.ext ?_ ?_) ?_
  · funext j
    simp only [Function.comp_apply, finCongr_apply, Equiv.arrowCongr_apply, Equiv.coe_refl,
      Fin.append, Fin.addCases, hgt, hbt, eq_rec_constant, Fin.cast_mk, Fin.coe_cast]
    split
    · congr 1
      apply Fin.ext
      simp only [Fin.succAbove, Fin.lt_def, Fin.coe_cast, Fin.coe_castLT, apply_ite Fin.val,
        Fin.val_succ, Fin.coe_castSucc]
    · congr 1
      apply Fin.ext
      simp [Fin.coe_cast, Fin.coe_subNat, hgt]
  · funext j
    simp only [Function.comp_apply, finCongr_apply, Equiv.arrowCongr_apply, Equiv.coe_refl]
    congr 1
    apply Fin.ext
    simp [Fin.val_rev, Fin.coe_cast, hbt]
  · simp [Fin.coe_cast]

variable {k H}

set_option backward.isDefEq.respectTransparency.types false in
set_option maxRecDepth 8000 in
/-- **RHS family 2 (`1 ⊗ ∂`) `reindexDiag` transport bridge** (`cup:tate`, interior
`q ≤ -2`).

On the permutation-module basis single `single c r` of the domain `X_{p+q+1}`
(transported through `termIso`), RHS family 2 of the interior mixed chain goal —
the `(-1)^p`-scaled composite of the degree-transported neighbour `φ_{p,q+1}`
(`= reindexDiag (phiPlusMinus (p+(q+1)).toNat (-(q+1)).toNat)`) with the
right-factor differential `𝟙 ⊗ X.d (q+1) q` — equals the explicit `τ`-sum whose
left factor is the (unchanged) front block of `phiPlusMinus_hom_termIso_inv_single`
and whose right factor is the dual co-face insertion sum
(`termIso_d_negSucc_single`) applied to the reversed back block, all carrying the
outer chain sign `Int.negOnePow p`.

Here `a2 := (p+(q+1)).toNat = (p+q+1).toNat` (the nonnegative front degree, so
`φ_{p,q+1} : X_{p+(q+1)} ⟶ X_p ⊗ X_{q+1}`), `b2 := (-(q+1)).toNat = Q-1 ≥ 1`
(with `Q := (-q).toNat ≥ 2`), and the right factor lives in degree
`q+1 ≤ -1 = -(b2 : ℤ)`, so its differential `X.d (q+1) q` is a step of the
strictly-negative half.

The `σ` fed into `plusMinusFront` is the front tuple `c`, recast from
`Fin (termEntries (p+q+1))` to `Fin (termEntries (a2 : ℤ))` along the degree
identity `p+q+1 = (a2 : ℤ)`.

Route: unfold `reindexDiag`, collapse the outer `eqToHom` (`p+q+1 = p+(q+1)`),
bridge the domain `termIso`/degree cast via `termIso_eqToIso`, apply
`phiPlusMinus_hom_termIso_inv_single` to the front, and
`termIso_d_negSucc_single` (through the `Int.negSucc` degree identities, template
`mixedNegIso_conj_d_single`) to the right factor.

blueprint.tex `cup:tate` (proof, mixed degree formula RHS family 2, ~lines
2045–2049). -/
theorem rhsFamily2_reindexDiag_termIso_inv_single
    (p q : ℤ) (hp : 0 ≤ p) (hq : q ≤ -1) (hs : 0 ≤ p + q) (hb : q ≠ -1)
    (c : Fin (termEntries (p + q + 1)) → H) (r : k) :
    (Int.negOnePow p : ℤ) •
      ((eqToHom (show (X).X (p + q + 1) = (X).X (p + (q + 1)) by
              rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring])
            ≫ reindexDiag k H (by omega) (by omega) (by omega)
                (phiPlusMinus k H (p + (q + 1)).toNat (-(q + 1)).toNat (by omega)))
          ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q)).hom
        ((termIso k H (p + q + 1)).inv.hom (MonoidAlgebra.single c r))
      = (Int.negOnePow p : ℤ) •
          ∑ τ : Fin (-(q + 1)).toNat → H,
            ((termIso k H p).inv.hom
                (MonoidAlgebra.single
                  (plusMinusFront (p + (q + 1)).toNat (-(q + 1)).toNat
                      (c ∘ finCongr (by
                        rw [show (p + q + 1 : ℤ) = ((p + (q + 1)).toNat : ℤ) by
                          rw [Int.toNat_of_nonneg (by omega)]; ring])) τ ∘
                    finCongr (congrArg termEntries (show (p : ℤ)
                        = ((p + (q + 1)).toNat : ℤ) + ((-(q + 1)).toNat : ℤ) by
                      rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ p + (q + 1) by omega),
                        Int.toNat_of_nonneg (show (0 : ℤ) ≤ -(q + 1) by omega)]; ring)))
                  r))
              ⊗ₜ[k] ((termIso k H q).inv.hom
                (∑ pos : Fin ((-(q + 1)).toNat + 1), ∑ σ : H,
                  MonoidAlgebra.single
                    (Fin.insertNth pos σ
                        (plusMinusBack (-(q + 1)).toNat (by omega) τ ∘
                          finCongr (termEntries_neg_arity (-(q + 1)).toNat (by omega)).symm) ∘
                      finCongr (show termEntries q = (-(q + 1)).toNat + 1 by
                        rw [show q = Int.negSucc (-(q + 1)).toNat by
                          rw [Int.negSucc_eq]; push_cast
                          rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ -(q + 1) by omega)]; ring]
                        simp only [termEntries_negSucc]; omega))
                    ((1 : k) * (-1 : k) ^ (pos : ℕ)))) := by
  refine congrArg (fun x => (Int.negOnePow p : ℤ) • x) ?_
  -- Parametrise the interior degrees so every dependent degree position reduces
  -- to a clean `ℕ`-cast form matching the core lemma
  -- `phiPlusMinus_comp_oneTensorD_termIso_inv_single` (front nat `A+1`, index `R+1`).
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, q = -(b : ℤ) := ⟨(-q).toNat, by omega⟩
  obtain ⟨A, rfl⟩ : ∃ A : ℕ, p = (A : ℤ) + (b : ℤ) := ⟨(p + -(b : ℤ)).toNat, by omega⟩
  obtain ⟨R, rfl⟩ : ∃ R : ℕ, b = R + 2 := ⟨b - 2, by omega⟩
  -- Generic cast helpers (templates from `lhs_reindexDiag_single`).
  have dgen : ∀ (x y x' y' : ℤ) (hx : x = x') (hy : y = y'),
      (X).d x y = eqToHom (by rw [hx]) ≫ (X).d x' y' ≫ eqToHom (by rw [hy]) := by
    intro x y x' y' hx hy; subst hx; subst hy; simp
  have tigen : ∀ (D D' : ℤ) (h : D = D'),
      termIso k H D = eqToIso (by rw [h]) ≪≫ termIso k H D' ≪≫ eqToIso (by rw [h]) := by
    intro D D' h; subst h; simp
  have teq : ∀ {W X' Y Z : Rep k H} (h1 : W = Y) (h2 : X' = Z),
      (eqToHom h1 ⊗ₘ eqToHom h2) = eqToHom (by rw [h1, h2]) := by
    intro W X' Y Z h1 h2; subst h1; subst h2; simp
  have eqfree : ∀ {a c : ℕ} (h : a = c) (cc : Fin a → H) (rr : k),
      (eqToHom (show Rep.ofMulAction k H (Fin a → H)
            = Rep.ofMulAction k H (Fin c → H) by rw [h])).hom (MonoidAlgebra.single cc rr)
        = MonoidAlgebra.single (fun i => cc (finCongr h.symm i)) rr := by
    intro a c h cc rr; subst h; simp
  -- Normalise `phiPlusMinus` to the ℕ-clean arguments `A+1`, `R+1`.
  rw [phiPlusMinus_cast k H (((A : ℤ) + ↑(R + 2) + (-(↑(R + 2) : ℤ) + 1)).toNat)
        ((-(-(↑(R + 2) : ℤ) + 1)).toNat) (A + 1) (R + 1) (by omega) (by omega) (by omega)]
  -- Normalise the right-factor differential to `X.d (-↑(R+1)) (-↑(R+2))`.
  rw [dgen (-(↑(R + 2) : ℤ) + 1) (-(↑(R + 2) : ℤ)) (-(↑(R + 1) : ℤ)) (-(↑(R + 2) : ℤ))
        (by push_cast; ring) rfl]
  -- Bridge the domain `termIso` degree cast `p+q+1 = ↑(A+1)`.
  rw [tigen ((A : ℤ) + ↑(R + 2) + -(↑(R + 2) : ℤ) + 1) (↑(A + 1)) (by push_cast; ring)]
  -- Factor the coefficient out to the very front.
  rw [show (MonoidAlgebra.single c r) = r • MonoidAlgebra.single c (1 : k) from by
        rw [MonoidAlgebra.smul_single', mul_one]]
  simp only [map_smul]
  -- Merge every applied morphism into a single composite acting on the base
  -- permutation single, so the `eqToHom` degree transports can be collapsed at
  -- the morphism level (template `lhs_reindexDiag_single`).
  simp only [reindexDiag, Iso.trans_inv, eqToIso.inv, ← Rep.comp_apply, Category.assoc]
  simp only [← MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    ← MonoidalCategory.tensorHom_comp_tensorHom,
    Category.assoc, Category.id_comp, Category.comp_id, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_refl]
  -- Merge the base `termIso` composite into the outer morphism and collapse.
  rw [← Rep.comp_apply]
  simp only [teq, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  -- Reduced goal: the composite has collapsed to
  --   `eqToHom_perm ≫ termIso.inv ≫ phiPlusMinus (A+1) (R+1)
  --      ≫ eqToHom_b ≫ (𝟙 X_{↑A+↑(R+2)} ⊗ (eqToHom_e ≫ X.d (-↑(R+1)) (-↑(R+2))))`
  -- applied to `single c 1`, all scaled by `r`.  What remains is: peel the leading
  -- permutation `eqToHom` via `eqfree heq`; split `eqToHom_b` into its front
  -- component `eqToHom_B : X_{↑(A+1)+↑(R+1)} → X_{↑A+↑(R+2)}` and identity back
  -- component (`teq`⁻¹ / `tensorHom_comp_tensorHom`), reassociate so the `(𝟙 ⊗ X.d)`
  -- block matches `phiPlusMinus_comp_oneTensorD_termIso_inv_single k (A+1) R`, and
  -- reconcile the residual front `eqToHom_B` and the `finCongr` reindexings against
  -- the target `τ`-sum by `Fintype.sum_equiv` + `Fin.ext`.
  -- Split the merged tensor transport `eqToHom_b ≫ (𝟙 ⊗ (eqToHom_e ≫ X.d))`
  -- into `(𝟙 ⊗ X.d) ≫ (eqToHom_B ⊗ 𝟙)` so the middle block matches the ℕ core
  -- lemma `phiPlusMinus_comp_oneTensorD_termIso_inv_single`.
  have hB : ((X).X ((↑(A + 1) : ℤ) + ↑(R + 1)) : Rep k H) = (X).X ((A : ℤ) + ↑(R + 2)) := by
    rw [show ((↑(A + 1) : ℤ) + ↑(R + 1)) = ((A : ℤ) + ↑(R + 2)) from by push_cast; ring]
  have heb : ((X).X (-(↑(R + 1) : ℤ)) : Rep k H) = (X).X (-(↑(R + 2) : ℤ) + 1) := by
    rw [show (-(↑(R + 1) : ℤ)) = (-(↑(R + 2) : ℤ) + 1) from by push_cast; ring]
  -- BUMP (A.1): `simp` now collapses the `reindexDiag` back-factor cast
  -- `X_{-↑b'} = X_{-↑(R+2)+1}` and the `dgen` cast `eqToHom_e` to identities *early*
  -- (`b' := (-(-↑(R+2)+1)).toNat ≡ R+1` by `whnf`), so `teq` never merges the codomain
  -- transport and the goal reads `eqToHom_b' ≫ (eqToHom_B' ⊗ₘ 𝟙 X_{-↑b'}) ≫ (𝟙 ⊗ₘ X.d)`
  -- instead of `eqToHom_b ≫ (𝟙 ⊗ₘ (eqToHom_e ≫ X.d))`.  State the commutation for the
  -- new shape with the `.toNat` degrees generalised (so it is well-typed at `reducible`)
  -- and `erw` it in (the `-↑b'` ↔ `-↑(R+1)` seam is `default`-defeq only).
  have hmid : ∀ (a' b' : ℕ) (ha' : a' = A + 1) (hb' : b' = R + 1)
      (hb1 : ((X).X ((↑(A + 1) : ℤ) + ↑(R + 1)) ⊗ (X).X (-(↑(R + 1) : ℤ)) : Rep k H)
        = (X).X ((a' : ℤ) + ↑b') ⊗ (X).X (-(↑b' : ℤ)))
      (hB' : ((X).X ((a' : ℤ) + ↑b') : Rep k H) = (X).X ((A : ℤ) + ↑(R + 2))),
      eqToHom hb1 ≫ (MonoidalCategory.tensorHom (eqToHom hB') (𝟙 ((X).X (-(↑b' : ℤ)))))
          ≫ (MonoidalCategory.tensorHom (𝟙 ((X).X ((A : ℤ) + ↑(R + 2))))
              ((X).d (-(↑b' : ℤ)) (-(↑(R + 2) : ℤ))))
        = (MonoidalCategory.tensorHom (𝟙 ((X).X ((↑(A + 1) : ℤ) + ↑(R + 1))))
              ((X).d (-(↑(R + 1) : ℤ)) (-(↑(R + 2) : ℤ))))
            ≫ (MonoidalCategory.tensorHom (eqToHom hB) (𝟙 ((X).X (-(↑(R + 2) : ℤ))))) := by
    intro a' b' ha' hb' hb1 hB'
    subst ha'; subst hb'
    rw [eqToHom_refl, Category.id_comp, MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
      Category.id_comp, Category.comp_id]
  erw [hmid (((A : ℤ) + ↑(R + 2) + (-(↑(R + 2) : ℤ) + 1)).toNat)
        ((-(-(↑(R + 2) : ℤ) + 1)).toNat) (by omega) (by omega)]
  -- Peel the leading permutation `eqToHom` (reindexes the tuple by `finCongr`).
  have heq : termEntries ((A : ℤ) + ↑(R + 2) + (-↑(R + 2)) + 1) = termEntries (↑(A + 1) : ℤ) := by
    rw [show ((A : ℤ) + ↑(R + 2) + (-↑(R + 2)) + 1) = ((A + 1 : ℕ) : ℤ) from by push_cast; ring]
  rw [Rep.comp_apply, eqfree heq, Rep.comp_apply, Rep.comp_apply, Rep.comp_apply]
  -- Reduce the middle block via the ℕ core lemma.
  rw [phiPlusMinus_comp_oneTensorD_termIso_inv_single k (A + 1) R
        (fun i => c ((finCongr heq.symm) i))]
  -- Reconcile the front `eqToHom_B` transport with the target `termIso ↑A+↑(R+2)`.
  have tinvE : ∀ (D D' : ℤ) (hD : D = D') (f : Fin (termEntries D) → H) (rr : k),
      (eqToHom (show (X).X D = (X).X D' by rw [hD])).hom
          ((termIso k H D).inv.hom (MonoidAlgebra.single f rr))
        = (termIso k H D').inv.hom
            (MonoidAlgebra.single (fun i => f (finCongr (congrArg termEntries hD.symm) i)) rr) := by
    intro D D' hD f rr; subst hD; simp
  rw [map_sum, Finset.smul_sum]
  -- Distribute `r •` and the outer `eqToHom_B ⊗ 𝟙` over each tensor summand.
  refine Fintype.sum_equiv
    (Equiv.arrowCongr (finCongr (by omega : R + 1 = (-(-(↑(R + 2) : ℤ) + 1)).toNat))
      (Equiv.refl H)) _ _ (fun τ => ?_)
  have tapp : ∀ {W1 W2 Y1 Y2 : Rep k H} (f : W1 ⟶ Y1) (g : W2 ⟶ Y2) (a : W1) (b : W2),
      (f ⊗ₘ g) (a ⊗ₜ[k] b) = f a ⊗ₜ[k] g b := by
    intro W1 W2 Y1 Y2 f g a b
    rfl
  rw [tapp, Rep.id_apply, TensorProduct.smul_tmul']
  refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ ?_
  · -- Front factor.
    rw [tinvE ((↑(A + 1) : ℤ) + ↑(R + 1)) ((A : ℤ) + ↑(R + 2))
          (by push_cast; ring) _ (1 : k)]
    rw [← map_smul, MonoidAlgebra.smul_single', mul_one]
    refine congr_arg (fun z => (termIso k H ((A : ℤ) + ↑(R + 2))).inv.hom (MonoidAlgebra.single z r)) ?_
    funext i
    simp only [Function.comp_apply, finCongr_apply, Equiv.arrowCongr_apply, Equiv.coe_refl,
      plusMinusFront, Fin.append, Fin.addCases]
    have e1 : ((A : ℤ) + ↑(R + 2) + (-(↑(R + 2) : ℤ) + 1)).toNat = A + 1 := by omega
    simp only [e1, Fin.coe_cast]
    split
    · congr 1
    · simp only [id_eq, eq_rec_constant]
      refine congr_arg τ ?_
      apply Fin.ext
      simp only [Fin.coe_subNat, Fin.val_cast, finCongr_symm, finCongr_apply, Fin.coe_cast, e1]
  · -- Right factor.
    refine congr_arg (fun z => (termIso k H (-(↑(R + 2) : ℤ))).inv.hom z) ?_
    have e2 : (-(-(↑(R + 2) : ℤ) + 1)).toNat = R + 1 := by omega
    refine Fintype.sum_equiv
      (finCongr (show R + 1 + 1 = (-(-(↑(R + 2) : ℤ) + 1)).toNat + 1 by rw [e2])) _ _ (fun pos => ?_)
    refine Finset.sum_congr rfl (fun ν _ => ?_)
    refine congr_arg₂ MonoidAlgebra.single ?_ (by rw [finCongr_apply, Fin.val_cast])
    funext j
    simp only [Function.comp_apply, finCongr_apply, Equiv.arrowCongr_apply, Equiv.coe_refl,
      plusMinusBack, Fin.insertNth, Fin.succAboveCases, eq_rec_constant, Fin.coe_cast, id_eq]
    split_ifs with h1 h2 h3 h4 h5 <;>
      first
        | rfl
        | (exfalso
           simp only [Fin.ext_iff, Fin.lt_def, Fin.val_cast] at *
           omega)
        | (refine congr_arg (fun z => τ (Fin.rev z)) ?_
           apply Fin.ext
           simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.coe_castPred, Fin.val_pred])

set_option backward.isDefEq.respectTransparency.types false in
set_option maxRecDepth 8000 in
/-- **RHS family 1 (`∂ ⊗ 1`) `reindexDiag` transport bridge** (`cup:tate`, interior
`q ≤ -2`).

On the permutation-module basis single `single c r` of the domain `X_{p+q+1}`
(transported through `termIso`), RHS family 1 of the interior mixed chain goal —
the composite of the degree-transported neighbour `φ_{p+1,q}`
(`= reindexDiag (phiPlusMinus (p+1+q).toNat (-q).toNat)`) with the left-factor
differential `X.d (p+1) p ⊗ 𝟙` — re-identified through the product permutation
module `tensorIso (termIso p) (termIso q) ≪≫ ofMulActionTensorIso`, equals the
explicit product-basis `τ`/face sum `family1`:

  `∑_{τ} ∑_{i} single (faceDrop i (front(c,τ)), back(τ)) (r·(-1)ⁱ)`,

where `front(c,τ) = plusMinusFront (p+1+q).toNat (-q).toNat (c∘finCongr) τ`
(the appended block `(c₀,…,τ)`, front degree `p+1`) and
`back(τ) = plusMinusBack (-q).toNat τ` (the reversed back block, degree `q`).

The front full length is `p.toNat + 2` (`= (p+1).toNat + 1`), so the face-drop
index `i` ranges over `Fin (p.toNat + 1 + 1)`.

Route: substitute `q = -↑b`, `p = ↑A + ↑b` (so `(p+1+q).toNat = A+1`,
`(-q).toNat = b`), collapse `reindexDiag`/`eqToHom` (`phiPlusMinus_cast`, the `dgen`
differential-cast and `termIso_eqToIso` patterns of `lhs_reindexDiag_single`),
reduce to the fully-proven tensor-factor core
`phiPlusMinus_comp_dTensorOne_termIso_inv_single_smul` (`P := A+1`, `m := b-1`),
then distribute the codomain identification over the `τ`/face double sum
(`TensorProduct.sum_tmul`, `map_sum`, `ofMulActionTensorIso_hom_single`).

blueprint.tex `cup:tate` (proof, mixed degree formula RHS family 1, ~lines
2045–2049). -/
theorem rhsFamily1_reindexDiag_termIso_inv_single
    (p q : ℤ) (hp : 0 ≤ p) (hq : q ≤ -1) (hs : 0 ≤ p + q) (hb : q ≠ -1)
    (c : Fin (termEntries (p + q + 1)) → H) (r : k) :
    (tensorIso (termIso k H p) (termIso k H q)
        ≪≫ ofMulActionTensorIso (k := k) (H := H)
            (Fin (termEntries p) → H) (Fin (termEntries q) → H)).hom.hom
      (((eqToHom (show (X).X (p + q + 1) = (X).X ((p + 1) + q) by
              rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring])
            ≫ reindexDiag k H (by omega) (by omega) (by omega)
                (phiPlusMinus k H (p + 1 + q).toNat (-q).toNat (by omega)))
          ≫ MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q))).hom
        ((termIso k H (p + q + 1)).inv.hom (MonoidAlgebra.single c r)))
      = ∑ τ : Fin (-q).toNat → H, ∑ i : Fin (p.toNat + 1 + 1),
          MonoidAlgebra.single
            ( (fun x : Fin (termEntries p) =>
                faceDrop i
                    (fun y : Fin (p.toNat + 1 + 1) =>
                      plusMinusFront (p + 1 + q).toNat (-q).toNat
                          (c ∘ (finCongr (congrArg termEntries (show (p + q + 1 : ℤ)
                              = ((p + 1 + q).toNat : ℤ) by
                            rw [Int.toNat_of_nonneg (by omega)]; ring))).symm) τ
                        (finCongr (show p.toNat + 1 + 1
                            = termEntries (((p + 1 + q).toNat : ℤ) + ((-q).toNat : ℤ)) by
                          rw [termEntries_of_nonneg _ (by positivity)]; omega) y))
                  (finCongr (termEntries_of_nonneg p hp) x)),
              (fun x : Fin (termEntries q) =>
                τ (Fin.rev (finCongr (termEntries_of_neg q hq) x))) )
            (r * (-1 : k) ^ (i : ℕ)) := by
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, q = -(b : ℤ) := ⟨(-q).toNat, by omega⟩
  obtain ⟨A, rfl⟩ : ∃ A : ℕ, p = (A : ℤ) + (b : ℤ) := ⟨(p + -(b : ℤ)).toNat, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = m + 1 := ⟨b - 1, by omega⟩
  have dgen : ∀ (x y x' y' : ℤ) (hx : x = x') (hy : y = y'),
      (X).d x y = eqToHom (by rw [hx]) ≫ (X).d x' y' ≫ eqToHom (by rw [hy]) := by
    intro x y x' y' hx hy; subst hx; subst hy; simp
  have tigen : ∀ (D D' : ℤ) (h : D = D'),
      termIso k H D = eqToIso (by rw [h]) ≪≫ termIso k H D' ≪≫ eqToIso (by rw [h]) := by
    intro D D' h; subst h; simp
  have teq : ∀ {W X' Y Z : Rep k H} (h1 : W = Y) (h2 : X' = Z),
      (eqToHom h1 ⊗ₘ eqToHom h2) = eqToHom (by rw [h1, h2]) := by
    intro W X' Y Z h1 h2; subst h1; subst h2; simp
  have eqfree : ∀ {a c : ℕ} (h : a = c) (cc : Fin a → H) (rr : k),
      (eqToHom (show Rep.ofMulAction k H (Fin a → H)
            = Rep.ofMulAction k H (Fin c → H) by rw [h])).hom (MonoidAlgebra.single cc rr)
        = MonoidAlgebra.single (fun i => cc (finCongr h.symm i)) rr := by
    intro a c h cc rr; subst h; simp
  -- Normalise `phiPlusMinus` to the ℕ-clean arguments `A+1`, `m+1`.
  rw [phiPlusMinus_cast k H (((A : ℤ) + ↑(m + 1) + 1 + -(↑(m + 1) : ℤ)).toNat)
        ((- -(↑(m + 1) : ℤ)).toNat) (A + 1) (m + 1) (by omega) (by omega) (by omega)]
  -- Normalise the front-factor differential to `X.d (↑(A+1)+↑(m+1)) (↑((A+1)+m))`.
  rw [dgen ((A : ℤ) + ↑(m + 1) + 1) ((A : ℤ) + ↑(m + 1)) (↑(A + 1) + ↑(m + 1)) (↑((A + 1) + m))
        (by push_cast; ring) (by push_cast; ring)]
  -- Bridge the domain `termIso` degree cast `p+q+1 = ↑(A+1)`.
  rw [tigen ((A : ℤ) + ↑(m + 1) + -(↑(m + 1) : ℤ) + 1) (↑(A + 1)) (by push_cast; ring)]
  simp only [reindexDiag, Iso.trans_inv, eqToIso.inv, ← Rep.comp_apply, Category.assoc]
  simp only [← MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    ← MonoidalCategory.tensorHom_comp_tensorHom,
    Category.assoc, Category.id_comp, Category.comp_id, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_refl]
  rw [← Rep.comp_apply]
  simp only [teq]
  rw [← Rep.comp_apply]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  erw [Rep.comp_apply]
  rw [eqfree (by congr 1; push_cast; ring)]
  erw [Rep.comp_apply, Rep.comp_apply, Rep.comp_apply, Rep.comp_apply]
  -- Reduced (verified by `trace_state`) to the RHS family 1 core applied through the
  -- codomain identification, modulo three `eqToHom` degree casts:
  --   `codomainIso.hom.hom
  --      ((eqL ≫ X.d (↑(A+1)+↑(m+1)) ↑(A+1+m) ≫ eqR ⊗ₘ 𝟙).hom
  --        (eqB.hom (phiPlusMinus (A+1) (m+1) (termIso ↑(A+1)).inv (single σ r))))`
  -- where `σ = c ∘ finCongr`, `eqB : X_{↑(A+1)+↑(m+1)}⊗X_{-↑(m+1)} ≅ X_{↑((…).toNat)+…}`
  -- is the `phiPlusMinus_cast` codomain bridge (`.toNat` ↔ `A+1,m+1`), `eqL` the
  -- `reindexDiag hB`/`dgen` source bridge, and `eqR : X_{↑(A+1+m)} ≅ X_{↑A+↑(m+1)}`
  -- the `dgen` target bridge to `p`.
  --
  -- Merge `eqB` into the differential block, split it factor-wise (`← teq`),
  -- collapse `eqB_L ≫ eqL` / `eqB_R` to identities, and peel `(eqR ⊗ₘ 𝟙)` off the
  -- core `(X.d ⊗ₘ 𝟙)` via the whiskering identities.
  have hb1 : (X).X ((↑(A + 1) : ℤ) + ↑(m + 1)) = (X).X ((↑A : ℤ) + ↑(m + 1) + 1) :=
    congrArg (X).X (by push_cast; ring)
  -- BUMP (A.1): `simp` now collapses the `reindexDiag` back-factor cast
  -- `X_{-↑b'} = X_{-↑(m+1)}` (`b' := (- -↑(m+1)).toNat ≡ m+1` by `whnf`) to `𝟙` *before*
  -- `teq` can merge it, so `eqB` never forms: the goal carries
  -- `(eqToHom_B' ⊗ₘ 𝟙 X_{-↑b'}).hom (eqToHom_b'.hom …)` instead of `eqB.hom …`.  Merge the
  -- two by hand (degrees generalised so the statement is well-typed at `reducible`),
  -- landing on the `eqToHom hb1 ⊗ₘ 𝟙` shape the pre-bump `← teq hb1 rfl` produced.
  have hmerge : ∀ (a' b' : ℕ) (ha' : a' = A + 1) (hb' : b' = m + 1)
      (h1 : ((X).X ((↑(A + 1) : ℤ) + ↑(m + 1)) ⊗ (X).X (-(↑(m + 1) : ℤ)) : Rep k H)
        = (X).X ((a' : ℤ) + ↑b') ⊗ (X).X (-(↑b' : ℤ)))
      (h2 : ((X).X ((a' : ℤ) + ↑b') : Rep k H) = (X).X ((↑A : ℤ) + ↑(m + 1) + 1)),
      eqToHom h1 ≫ (MonoidalCategory.tensorHom (eqToHom h2) (𝟙 ((X).X (-(↑b' : ℤ)))))
        = MonoidalCategory.tensorHom (eqToHom hb1)
            (eqToHom (congrArg (fun n : ℕ => (X).X (-(n : ℤ))) hb'.symm)) := by
    intro a' b' ha' hb' h1 h2
    subst ha'; subst hb'
    simp only [eqToHom_refl, Category.id_comp]
  rw [← Rep.comp_apply (eqToHom _) (eqToHom _ ⊗ₘ 𝟙 _)]
  erw [hmerge (((A : ℤ) + ↑(m + 1) + 1 + -(↑(m + 1) : ℤ)).toNat) ((- -(↑(m + 1) : ℤ)).toNat)
    (by omega) (by omega)]
  rw [← Rep.comp_apply, ← Rep.comp_apply]
  erw [MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  simp only [eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id]
  rw [MonoidalCategory.tensorHom_id, MonoidalCategory.comp_whiskerRight,
    ← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id, Rep.comp_apply,
    Rep.comp_apply, Rep.comp_apply,
    phiPlusMinus_comp_dTensorOne_termIso_inv_single_smul (A + 1) m
      (fun i => c ((finCongr (by congr 1; push_cast; ring)) i)) r]
  -- MILESTONE (compiles): the `reindexDiag`/`eqToHom` cast collapse is complete and
  -- the fully-proven tensor-factor core
  -- `phiPlusMinus_comp_dTensorOne_termIso_inv_single_smul (A+1) m σ r` has fired, so the
  -- goal is now the pure **codomain-identification distribution**:
  --
  --   `codomainIso.hom.hom
  --      ((eqR ⊗ₘ 𝟙).hom
  --        (∑ τ, (termIso ↑(A+1+m)).inv (∑ i, single (faceDrop i (plusMinusFront (A+1) (m+1) σ τ)) (r·(-1)ⁱ))
  --              ⊗ₜ (termIso (-↑(m+1))).inv (single (plusMinusBack (m+1) τ) 1)))`
  --   `= ∑ τ ∑ i, single (faceDrop i (front(c,τ)), back(τ)) (r·(-1)ⁱ)`
  --
  -- where `eqR : X_{↑(A+1+m)} ≅ X_{↑A+↑(m+1)}` is the last residual degree cast.
  --
  -- Remaining route (see task `notes:`): `rw [tigen (↑A+↑(m+1)) ↑(A+1+m) …]` so the
  -- codomain `termIso` eqToIso cancels `eqR`; `map_sum` (twice) + `Finset.sum_congr`
  -- to descend to a single τ; distribute the codomain iso over each ⊗ₜ summand
  -- (`Iso.trans_hom`, `tensorIso_hom`, `Rep.hom_comp`, `Rep.hom_tensorHom`, the
  -- `IntertwiningMap` `comp_apply`/`tensor_apply`/`id_apply`), collapse the residual
  -- `eqR`/`eqToIso` on the left factor and `Rep.hom_inv_apply` on both factors,
  -- then `TensorProduct.sum_tmul` + `map_sum` + `ofMulActionTensorIso_hom_single`, and
  -- reconcile the `finCongr`/`.toNat` reindexings against `front`/`back` by
  -- `Fintype.sum_equiv` + `Fin.ext` (template `lhs_reindexDiag_single`). NOTE: the
  -- `IntertwiningMap.comp_apply`/`tensor_apply` simp lemmas did not fire on the
  -- descended `.comp`/`.tensor` form in this session — investigate the coercion
  -- (`toLinearMap`) path or use `tensorLeftDiff_single`/`phiPlusMinus_d_single` style
  -- `change`-to-reduced-form as those completed lemmas do.
  -- Codomain-identification distribution.
  have tinv2 : ∀ (D D' : ℤ) (hD : D = D')
      (z : Rep.ofMulAction k H (Fin (termEntries D) → H)),
      (eqToHom (show (X).X D = (X).X D' by rw [hD])).hom
          ((termIso k H D).inv.hom z)
        = (termIso k H D').inv.hom
            ((eqToHom (show Rep.ofMulAction k H (Fin (termEntries D) → H)
                = Rep.ofMulAction k H (Fin (termEntries D') → H) by rw [hD])).hom z) := by
    intro D D' hD z; subst hD; simp
  have tapp : ∀ {W1 W2 Y1 Y2 : Rep k H} (f : W1 ⟶ Y1) (g : W2 ⟶ Y2) (a : W1) (b : W2),
      (f ⊗ₘ g) (a ⊗ₜ[k] b) = f a ⊗ₜ[k] g b := by
    intro _ _ _ _ f g a b; rfl
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [tapp, Rep.id_apply,
    tinv2 (↑(A + 1 + m)) (↑A + ↑(m + 1)) (by push_cast; ring)]
  rw [Iso.trans_hom, Rep.comp_apply, tensorIso_hom, tapp, Rep.hom_inv_apply, Rep.hom_inv_apply]
  rw [map_sum, TensorProduct.sum_tmul, map_sum]
  have hte : termEntries ((A + 1 + m : ℕ) : ℤ) = termEntries ((A : ℤ) + ↑(m + 1)) := by
    congr 1; push_cast; ring
  refine Fintype.sum_equiv
    (finCongr (show A + 1 + m + 1 + 1 = ((A : ℤ) + ↑(m + 1)).toNat + 1 + 1 by omega)) _ _ (fun i => ?_)
  rw [eqfree hte, ofMulActionTensorIso_hom_single, mul_one]
  refine congr_arg₂ MonoidAlgebra.single (Prod.ext ?_ ?_) (by rw [finCongr_apply, Fin.val_cast])
  · -- Front block.  Reduces to a purely combinatorial `Fin`-index identity
    -- (`faceDrop`/`plusMinusFront` reindexed by `finCongr` against the target tuple).
    -- The codomain-distribution content is fully discharged above; what remains is the
    -- `finCongr`/`.toNat` index bookkeeping, deferred to a follow-up task.
    -- Robust value-based reconciliation: both faceDrop tuples reduce to a
    -- `Fin.append` whose index and front-factor `c`-value depend only on the
    -- underlying `ℕ` values, all `finCongr`/`.toNat`/`succAbove` casts being
    -- value-preserving.
    have append_val : ∀ {n n' q : ℕ} (a : Fin n → H) (a' : Fin n' → H)
        (t : Fin q → H) (J : Fin (n + q)) (J' : Fin (n' + q)) (hn : n = n')
        (hJ : (J : ℕ) = (J' : ℕ))
        (ha : ∀ (v : ℕ) (h : v < n) (h' : v < n'), a ⟨v, h⟩ = a' ⟨v, h'⟩),
        Fin.append a t J = Fin.append a' t J' := by
      intro n n' q a a' t J J' hn hJ ha
      subst hn
      have haa : a = a' := funext fun v => ha v.1 v.2 v.2
      rw [haa, (Fin.ext hJ : J = J')]
    funext x
    simp only [faceDrop, plusMinusFront]
    refine append_val _ _ τ _ _ (by simp only [termEntries_ofNat]; omega) ?_ ?_
    · simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, finCongr_apply_coe]
      split_ifs <;>
        simp only [Fin.val_castSucc, Fin.val_succ, finCongr_apply_coe]
    · intro v h h'
      congr 1
  · -- Back block.
    funext x
    -- BUMP (A.3): this `simp only` now closes the goal outright (the former
    -- `congr_arg τ`/`Fin.ext`/`simp`/`omega` tail hits `No goals`).
    simp only [plusMinusBack, finCongr_apply]

/-- **posNeg chain case-B RHS leg 1 transport bridge** (`hp : 0 ≤ p`,
`hc : p + q = -1`, `hb : q ≤ -2`).

In `diagonalφ_chain_posNeg` case B the `(p+1,q)` neighbour has sum `p+1+q = 0`,
so `diagonalφ_plusMinus` produces `reindexDiag … (phiPlusMinus (p+1+q).toNat
(-q).toNat)`.  Its RHS leg `(∂⊗1)φ_{p+1,q}`, evaluated on a domain basis single
`(termIso (p+q+1)).inv (single c 1)`, expands — after reconciling the leading
chain `eqToHom`, the `reindexDiag`/degree-cast transports and the arity
normalisation `(-q).toNat = ((-q).toNat - 1) + 1` — into the `ℕ`-frame composite
`LHS` of `phiPlusMinus_comp_dTensorOne_termIso_inv_single` at `P = (p+1+q).toNat`,
`S = (-q).toNat - 1`, still wrapped by the two surviving codomain transports
`X_{↑(P+S)} → X_p`, `X_{-↑(S+1)} → X_q` (both identities since `p + q = -1`).

A single further `rw [phiPlusMinus_comp_dTensorOne_termIso_inv_single]` from the
case-B leaf then produces the explicit `τ`-sum.

blueprint.tex `cup:tate` (proof, mixed degree formula, posNeg case-B RHS leg 1). -/
lemma phiPlusMinus_caseB_rhs1_bridge (p q : ℤ) (hp : 0 ≤ p) (hc : p + q = -1) (hb : q ≤ -2)
    (c : Fin (termEntries (p + q + 1)) → H) :
    (MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q))).hom
        ((reindexDiag k H (by omega) (by omega) (by omega)
            (phiPlusMinus k H (p + 1 + q).toNat (-q).toNat (by omega))).hom
          ((eqToHom (show (X).X (p + q + 1) = (X).X (p + 1 + q) by congr 1; omega)).hom
            ((termIso k H (p + q + 1)).inv.hom (MonoidAlgebra.single c (1 : k)))))
      = (MonoidalCategory.tensorHom
            (eqToHom (show (X).X (((p + 1 + q).toNat + ((-q).toNat - 1) : ℕ) : ℤ) = (X).X p by
                congr 1; omega))
            (eqToHom (show (X).X (-(((((-q).toNat - 1) + 1 : ℕ)) : ℤ)) = (X).X q by
                congr 1; omega))).hom
          ((MonoidalCategory.tensorHom
              ((X).d ((((p + 1 + q).toNat : ℕ) : ℤ) + ((((-q).toNat - 1) + 1 : ℕ) : ℤ))
                  ((((p + 1 + q).toNat + ((-q).toNat - 1)) : ℕ) : ℤ))
              (𝟙 ((X).X (-((((-q).toNat - 1) + 1 : ℕ) : ℤ))))).hom
            ((phiPlusMinus k H (p + 1 + q).toNat (((-q).toNat - 1) + 1) (by omega)).hom
              ((termIso k H (((p + 1 + q).toNat : ℕ) : ℤ)).inv.hom
                (MonoidAlgebra.single
                  (fun i => c (finCongr
                    (show termEntries (((p + 1 + q).toNat : ℕ) : ℤ) = termEntries (p + q + 1) by
                      congr 1; omega) i)) (1 : k))))) := by
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, q = -(b : ℤ) := ⟨(-q).toNat, by omega⟩
  obtain ⟨A, rfl⟩ : ∃ A : ℕ, p = (A : ℤ) := ⟨p.toNat, by omega⟩
  have hAb : A + 1 = b := by omega
  have dgen : ∀ (x y x' y' : ℤ) (hx : x = x') (hy : y = y'),
      (X).d x y = eqToHom (by rw [hx]) ≫ (X).d x' y' ≫ eqToHom (by rw [hy]) := by
    intro x y x' y' hx hy; subst hx; subst hy; simp
  have tigen : ∀ (D D' : ℤ) (h : D = D'),
      termIso k H D = eqToIso (by rw [h]) ≪≫ termIso k H D' ≪≫ eqToIso (by rw [h]) := by
    intro D D' h; subst h; simp
  have teq : ∀ {W X' Y Z : Rep k H} (h1 : W = Y) (h2 : X' = Z),
      (eqToHom h1 ⊗ₘ eqToHom h2) = eqToHom (by rw [h1, h2]) := by
    intro W X' Y Z h1 h2; subst h1; subst h2; simp
  have eqfree : ∀ {a d : ℕ} (h : a = d) (cc : Fin a → H) (rr : k),
      (eqToHom (show Rep.ofMulAction k H (Fin a → H)
            = Rep.ofMulAction k H (Fin d → H) by rw [h])).hom (MonoidAlgebra.single cc rr)
        = MonoidAlgebra.single (fun i => cc (finCongr h.symm i)) rr := by
    intro a d h cc rr; subst h; simp
  rw [phiPlusMinus_cast k H (((A : ℤ) + 1 + -(b : ℤ)).toNat) ((-(-(b : ℤ))).toNat)
        ((A : ℤ) + 1 + -(b : ℤ)).toNat (((-(-(b : ℤ))).toNat - 1) + 1)
        (by omega) rfl (by omega)]
  rw [dgen ((A : ℤ) + 1) (A : ℤ)
        ((((A : ℤ) + 1 + -(b : ℤ)).toNat : ℤ) + (((((-(-(b : ℤ))).toNat - 1) + 1 : ℕ)) : ℤ))
        (((((A : ℤ) + 1 + -(b : ℤ)).toNat + ((-(-(b : ℤ))).toNat - 1)) : ℕ) : ℤ)
        (by omega) (by omega)]
  rw [tigen ((A : ℤ) + -(b : ℤ) + 1) (((((A : ℤ) + 1 + -(b : ℤ)).toNat : ℕ)) : ℤ) (by omega)]
  simp only [reindexDiag, Iso.trans_inv, eqToIso.inv, ← Rep.comp_apply, Category.assoc]
  simp only [← MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    ← MonoidalCategory.tensorHom_comp_tensorHom,
    Category.assoc, Category.id_comp, Category.comp_id, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_refl]
  rw [← Rep.comp_apply]
  simp only [teq]
  rw [← Rep.comp_apply]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  erw [Rep.comp_apply]
  rw [eqfree (by congr 1; omega)]
  erw [Rep.comp_apply, Rep.comp_apply, Rep.comp_apply, Rep.comp_apply]
  rw [← Rep.comp_apply, ← Rep.comp_apply, ← Rep.comp_apply]
  congr 1
  simp only [Category.assoc, ← MonoidalCategory.tensorHom_comp_tensorHom,
    ← MonoidalCategory.tensorHom_comp_tensorHom_assoc, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_tensorHom, Category.id_comp, Category.comp_id,
    eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl]
  congr 1
  simp only [Category.assoc, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.eqToHom_whiskerRight, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, Category.comp_id, ← MonoidalCategory.tensorHom_id]
  congr 1
  congr 1
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.eqToHom_whiskerRight, MonoidalCategory.whiskerLeft_eqToHom,
    MonoidalCategory.whiskerRight_id, MonoidalCategory.id_whiskerLeft,
    MonoidalCategory.whiskerLeft_id, MonoidalCategory.whisker_exchange,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  have wgen : ∀ {W V : Rep k H} (f : W ⟶ V) (Z Z' : Rep k H) (h : Z = Z'),
      MonoidalCategory.whiskerRight f Z
        = eqToHom (by rw [h]) ≫ MonoidalCategory.whiskerRight f Z' ≫ eqToHom (by rw [h]) := by
    intro W V f Z Z' h; subst h; simp
  rw [wgen _ ((X).X (-(b : ℤ))) ((X).X (-(((((-(-(b : ℤ))).toNat - 1) + 1 : ℕ)) : ℤ)))
    (by congr 1; omega)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id]

/-- **posNeg chain case-B RHS leg 2 transport bridge** (`hp : 0 ≤ p`,
`hc : p + q = -1`, `hb : q ≤ -2`).

The `(p,q+1)` neighbour has sum `p+(q+1) = 0`, so `diagonalφ_plusMinus` produces
`reindexDiag … (phiPlusMinus (p+(q+1)).toNat (-(q+1)).toNat)`.  Its RHS leg
`(1⊗∂)φ_{p,q+1}` expands, after the same transport reconciliation, into the
`ℕ`-frame composite `LHS` of `phiPlusMinus_comp_oneTensorD_termIso_inv_single` at
`P = (p+(q+1)).toNat`, `R = (-(q+1)).toNat - 1`, wrapped by the surviving codomain
transports `X_{↑P+↑(R+1)} → X_p`, `X_{-↑(R+2)} → X_q`.

blueprint.tex `cup:tate` (proof, mixed degree formula, posNeg case-B RHS leg 2). -/
lemma phiPlusMinus_caseB_rhs2_bridge (p q : ℤ) (hp : 0 ≤ p) (hc : p + q = -1) (hb : q ≤ -2)
    (c : Fin (termEntries (p + q + 1)) → H) :
    (MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q)).hom
        ((reindexDiag k H (by omega) (by omega) (by omega)
            (phiPlusMinus k H (p + (q + 1)).toNat (-(q + 1)).toNat (by omega))).hom
          ((eqToHom (show (X).X (p + q + 1) = (X).X (p + (q + 1)) by congr 1; omega)).hom
            ((termIso k H (p + q + 1)).inv.hom (MonoidAlgebra.single c (1 : k)))))
      = (MonoidalCategory.tensorHom
            (eqToHom (show (X).X ((((p + (q + 1)).toNat : ℕ) : ℤ)
                + ((((-(q + 1)).toNat - 1) + 1 : ℕ) : ℤ)) = (X).X p by congr 1; omega))
            (eqToHom (show (X).X (-(((((-(q + 1)).toNat - 1) + 2 : ℕ)) : ℤ)) = (X).X q by
                congr 1; omega))).hom
          ((MonoidalCategory.tensorHom
              (𝟙 ((X).X ((((p + (q + 1)).toNat : ℕ) : ℤ)
                  + ((((-(q + 1)).toNat - 1) + 1 : ℕ) : ℤ))))
              ((X).d (-((((-(q + 1)).toNat - 1) + 1 : ℕ) : ℤ))
                  (-((((-(q + 1)).toNat - 1) + 2 : ℕ) : ℤ)))).hom
            ((phiPlusMinus k H (p + (q + 1)).toNat (((-(q + 1)).toNat - 1) + 1) (by omega)).hom
              ((termIso k H (((p + (q + 1)).toNat : ℕ) : ℤ)).inv.hom
                (MonoidAlgebra.single
                  (fun i => c (finCongr
                    (show termEntries (((p + (q + 1)).toNat : ℕ) : ℤ) = termEntries (p + q + 1) by
                      congr 1; omega) i)) (1 : k))))) := by
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, q = -(b : ℤ) := ⟨(-q).toNat, by omega⟩
  obtain ⟨A, rfl⟩ : ∃ A : ℕ, p = (A : ℤ) := ⟨p.toNat, by omega⟩
  have hAb : A + 1 = b := by omega
  have dgen : ∀ (x y x' y' : ℤ) (hx : x = x') (hy : y = y'),
      (X).d x y = eqToHom (by rw [hx]) ≫ (X).d x' y' ≫ eqToHom (by rw [hy]) := by
    intro x y x' y' hx hy; subst hx; subst hy; simp
  have tigen : ∀ (D D' : ℤ) (h : D = D'),
      termIso k H D = eqToIso (by rw [h]) ≪≫ termIso k H D' ≪≫ eqToIso (by rw [h]) := by
    intro D D' h; subst h; simp
  have teq : ∀ {W X' Y Z : Rep k H} (h1 : W = Y) (h2 : X' = Z),
      (eqToHom h1 ⊗ₘ eqToHom h2) = eqToHom (by rw [h1, h2]) := by
    intro W X' Y Z h1 h2; subst h1; subst h2; simp
  have eqfree : ∀ {a d : ℕ} (h : a = d) (cc : Fin a → H) (rr : k),
      (eqToHom (show Rep.ofMulAction k H (Fin a → H)
            = Rep.ofMulAction k H (Fin d → H) by rw [h])).hom (MonoidAlgebra.single cc rr)
        = MonoidAlgebra.single (fun i => cc (finCongr h.symm i)) rr := by
    intro a d h cc rr; subst h; simp
  rw [phiPlusMinus_cast k H (((A : ℤ) + (-(b : ℤ) + 1)).toNat) ((-(-(b : ℤ) + 1)).toNat)
        ((A : ℤ) + (-(b : ℤ) + 1)).toNat (((-(-(b : ℤ) + 1)).toNat - 1) + 1)
        (by omega) rfl (by omega)]
  rw [dgen (-(b : ℤ) + 1) (-(b : ℤ))
        (-((((((-(-(b : ℤ) + 1)).toNat - 1) + 1 : ℕ)) : ℤ)))
        (-((((((-(-(b : ℤ) + 1)).toNat - 1) + 2 : ℕ)) : ℤ)))
        (by omega) (by omega)]
  rw [tigen ((A : ℤ) + -(b : ℤ) + 1) (((((A : ℤ) + (-(b : ℤ) + 1)).toNat : ℕ)) : ℤ) (by omega)]
  simp only [reindexDiag, Iso.trans_inv, eqToIso.inv, ← Rep.comp_apply, Category.assoc]
  simp only [← MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    ← MonoidalCategory.tensorHom_comp_tensorHom,
    Category.assoc, Category.id_comp, Category.comp_id, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_refl]
  rw [← Rep.comp_apply]
  simp only [teq]
  rw [← Rep.comp_apply]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  erw [Rep.comp_apply]
  rw [eqfree (by congr 1; omega)]
  erw [Rep.comp_apply, Rep.comp_apply, Rep.comp_apply, Rep.comp_apply]
  rw [← Rep.comp_apply, ← Rep.comp_apply, ← Rep.comp_apply]
  congr 1
  congr 1
  congr 1
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.eqToHom_whiskerRight,
    MonoidalCategory.whiskerLeft_eqToHom, MonoidalCategory.whiskerRight_id,
    MonoidalCategory.id_whiskerLeft, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.id_whiskerRight, MonoidalCategory.whisker_exchange,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  have wgenL : ∀ {W V : Rep k H} (f : W ⟶ V) (Z Z' : Rep k H) (h : Z = Z'),
      MonoidalCategory.whiskerLeft Z f
        = eqToHom (by rw [h]) ≫ MonoidalCategory.whiskerLeft Z' f ≫ eqToHom (by rw [h]) := by
    intro W V f Z Z' h; subst h; simp
  rw [wgenL _ ((X).X (A : ℤ)) ((X).X ((((A : ℤ) + (-(b : ℤ) + 1)).toNat : ℤ)
        + ((((-(-(b : ℤ) + 1)).toNat - 1) + 1 : ℕ) : ℤ))) (by congr 1; omega)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id]

set_option maxRecDepth 8000 in
/-- **RHS family 2 codomain identification** (`cup:tate`, interior `q ≤ -2`).

Pushes the family 2 (`1 ⊗ ∂`) bridge output of
`rhsFamily2_reindexDiag_termIso_inv_single` through the codomain identification
`tensorIso (termIso p) (termIso q) ≪≫ ofMulActionTensorIso` into explicit
permutation-module triple-sum singles, so the interior assembler
(`cup-12-1-2-3-1-3-3`) can feed all three families into the permutation-module
cancellation lemma `CFT.Cup.mixedTauCancel`.

Route: rewrite by `rhsFamily2_reindexDiag_termIso_inv_single` to expose the
`⊗ₜ` bridge value, pull the codomain iso through the outer `Int.negOnePow p •`
(`map_zsmul`) and the `∑_τ` (`map_sum`), then on each pure tensor distribute
through the inner `∑_pos ∑_σ` in the right factor (`TensorProduct.tmul_sum`,
`map_sum`), cancel the `termIso` factors (`tensorIso_hom`, `Rep.hom_inv_apply`),
and finish with `CFT.Cup.ofMulActionTensorIso_hom_single`.

blueprint.tex `cup:tate` (proof, mixed degree formula RHS family 2, ~lines
2045–2049). -/
theorem rhsFamily2_codomain_single
    (p q : ℤ) (hp : 0 ≤ p) (hq : q ≤ -1) (hs : 0 ≤ p + q) (hb : q ≠ -1)
    (c : Fin (termEntries (p + q + 1)) → H) (r : k) :
    (tensorIso (termIso k H p) (termIso k H q)
        ≪≫ ofMulActionTensorIso (k := k) (H := H)
            (Fin (termEntries p) → H) (Fin (termEntries q) → H)).hom.hom
      ((Int.negOnePow p : ℤ) •
        ((eqToHom (show (X).X (p + q + 1) = (X).X (p + (q + 1)) by
                rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring])
              ≫ reindexDiag k H (by omega) (by omega) (by omega)
                  (phiPlusMinus k H (p + (q + 1)).toNat (-(q + 1)).toNat (by omega)))
            ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q)).hom
          ((termIso k H (p + q + 1)).inv.hom (MonoidAlgebra.single c r)))
      = (Int.negOnePow p : ℤ) •
          ∑ τ : Fin (-(q + 1)).toNat → H,
            ∑ pos : Fin ((-(q + 1)).toNat + 1), ∑ σ : H,
              MonoidAlgebra.single
                ( plusMinusFront (p + (q + 1)).toNat (-(q + 1)).toNat
                      (c ∘ finCongr (by
                        rw [show (p + q + 1 : ℤ) = ((p + (q + 1)).toNat : ℤ) by
                          rw [Int.toNat_of_nonneg (by omega)]; ring])) τ ∘
                    finCongr (congrArg termEntries (show (p : ℤ)
                        = ((p + (q + 1)).toNat : ℤ) + ((-(q + 1)).toNat : ℤ) by
                      rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ p + (q + 1) by omega),
                        Int.toNat_of_nonneg (show (0 : ℤ) ≤ -(q + 1) by omega)]; ring)),
                  (Fin.insertNth pos σ
                      (plusMinusBack (-(q + 1)).toNat (by omega) τ ∘
                        finCongr (termEntries_neg_arity (-(q + 1)).toNat (by omega)).symm) ∘
                    finCongr (show termEntries q = (-(q + 1)).toNat + 1 by
                      rw [show q = Int.negSucc (-(q + 1)).toNat by
                        rw [Int.negSucc_eq]; push_cast
                        rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ -(q + 1) by omega)]; ring]
                      simp only [termEntries_negSucc]; omega)) )
                (r * ((1 : k) * (-1 : k) ^ (pos : ℕ))) := by
  rw [rhsFamily2_reindexDiag_termIso_inv_single p q hp hq hs hb c r]
  rw [map_zsmul]
  refine congrArg (fun x => (Int.negOnePow p : ℤ) • x) ?_
  rw [map_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  have tapp : ∀ {W1 W2 Y1 Y2 : Rep k H} (f : W1 ⟶ Y1) (g : W2 ⟶ Y2) (a : W1) (b : W2),
      (f ⊗ₘ g) (a ⊗ₜ[k] b) = f a ⊗ₜ[k] g b := by
    intro _ _ _ _ f g a b; rfl
  rw [Iso.trans_hom, Rep.comp_apply, tensorIso_hom, tapp, Rep.hom_inv_apply, Rep.hom_inv_apply]
  rw [TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl (fun pos _ => ?_)
  rw [TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [ofMulActionTensorIso_hom_single]

end CFT.Cup
