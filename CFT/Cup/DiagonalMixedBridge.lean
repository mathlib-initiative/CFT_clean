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
-- Proof length (PORT_STANDARD rule 7, ~66 lines): necessary — degree-frame transport of the LHS
-- formula.  Extracted: `dgen`/`tigen`/`teq` → the shared DiagonalComposite lemmas.
-- The construction to fix is the degree-frame bookkeeping (`reindexDiag`'s `eqToHom` frames and the
-- `termEntries`/`.toNat` degree casts the bridges must reconcile), filed as task port-cup-l08-1-1.
-- Not circular.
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
  rw [phiPlusMinus_cast k H ((↑A+↑b+ -↑b : ℤ).toNat) ((- -(↑b : ℤ)).toNat) A b
        (by omega) (by omega) (by omega)]
  rw [d_eq_eqToHom_comp_d_comp_eqToHom (X) (a := (↑A+↑b+ -↑b+1)) (b := (↑A+↑b+ -↑b))
      (a' := (↑A+1)) (b' := (↑A)) (by ring) (by ring)]
  rw [termIso_eqToIso k (↑A+↑b+ -↑b+1) (↑A+1) (by ring)]
  simp only [reindexDiag, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  rw [← Rep.comp_apply, ← Rep.comp_apply]
  simp only [Iso.trans_inv, Iso.trans_hom, eqToIso.inv, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  -- Collapse the codomain `eqToHom` transports (all identities at matching degrees).
  simp only [tensorHom_eqToHom_eqToHom, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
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
  -- through at `reducible` (`Fin.val_cast`/`finCongr_apply` fail to unify the argument type).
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
      Fin.append, Fin.addCases, hgt, eq_rec_constant, Fin.val_cast]
    split
    · congr 1
      apply Fin.ext
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_cast, Fin.val_castLT, apply_ite Fin.val,
        Fin.val_succ, Fin.val_castSucc]
    · congr 1
      apply Fin.ext
      simp
  · funext j
    simp only [Function.comp_apply, finCongr_apply, Equiv.arrowCongr_apply, Equiv.coe_refl]
    congr 1
    apply Fin.ext
    simp [Fin.val_rev]
  · simp

variable {k H}

/-- **Degree transport of a basis single.**  An `eqToHom : X_a ⟶ X_b` (any proof `e` of the
object equality, so it matches every `reindexDiag`/degree-cast frame) applied to a `termIso a`
basis single `single c r` is the `termIso b` basis single of the `finCongr`-recast tuple.  The
scalar-general, `ℤ`-degree form of `eqToHom_termIso_inv_single'` (`CFT/Cup/Diagonal.lean`). -/
lemma eqToHom_termIso_inv_single_smul {a b : ℤ} (h : a = b) (e : (X).X a = (X).X b)
    (c : Fin (termEntries a) → H) (r : k) :
    (eqToHom e).hom ((termIso k H a).inv.hom (MonoidAlgebra.single c r))
      = (termIso k H b).inv.hom
          (MonoidAlgebra.single (fun i => c (finCongr (congrArg termEntries h).symm i)) r) := by
  subst h; simp

omit [Finite H] [DecidableEq H] in
/-- A tensor product of `Rep` morphisms on a pure tensor (definitional). -/
lemma tensorHom_apply_tmul {W₁ W₂ Y₁ Y₂ : Rep k H} (f : W₁ ⟶ Y₁) (g : W₂ ⟶ Y₂) (a : W₁)
    (b : W₂) : (f ⊗ₘ g) (a ⊗ₜ[k] b) = f a ⊗ₜ[k] g b :=
  rfl

/-- **The strictly-negative differential on a basis single, at arbitrary `ℤ` degrees.**  For
`a = negSucc (n-1)`, `b = negSucc n` (`1 ≤ n`), `X.d a b` sends the `termIso a` basis single
`single f r` to the `termIso b` image of the co-face insertion sum over `pos : Fin (n+1)`, `σ : H`,
the tuples recast by `finCongr`.  The degree-frame form of `termIso_d_negSucc_single`
(`CFT/Cup/DiagonalMixedRHS.lean`): consumers rewrite with it at their own degrees instead of
first normalising `X.d` by `eqToHom` conjugation. -/
lemma d_termIso_inv_single_of_eq_negSucc {a b : ℤ} (n : ℕ) (hn : 1 ≤ n)
    (ha : a = Int.negSucc (n - 1)) (hb : b = Int.negSucc n)
    (f : Fin (termEntries a) → H) (r : k) :
    ((X).d a b).hom ((termIso k H a).inv.hom (MonoidAlgebra.single f r))
      = (termIso k H b).inv.hom (∑ pos : Fin (n + 1), ∑ σ : H,
          MonoidAlgebra.single
            (Fin.insertNth pos σ (f ∘ finCongr (by rw [ha, termEntries_negSucc]; omega)) ∘
              finCongr (by rw [hb, termEntries_negSucc]))
            (r * (-1 : k) ^ (pos : ℕ))) := by
  obtain ⟨R, rfl⟩ : ∃ R, n = R + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at ha
  subst ha hb
  rw [← Rep.inv_hom_apply (e := termIso k H _) (x := ((X).d _ _).hom _),
    termIso_d_negSucc_single k H R f r]
  rfl

/-- **The nonnegative differential on a basis single, at arbitrary `ℤ` degrees.**  For
`a = ↑n + 1`, `b = ↑n`, `X.d a b` sends the `termIso a` basis single `single f r` to the
`termIso b` image of the alternating face sum over `i : Fin (n+2)`, the tuples recast by
`finCongr`.  The degree-frame form of `termIso_d_ofNat` (`CFT/Cup/DiagonalDifferential.lean`). -/
lemma d_termIso_inv_single_of_eq_ofNat {a b : ℤ} (n : ℕ)
    (ha : a = (n : ℤ) + 1) (hb : b = n)
    (f : Fin (termEntries a) → H) (r : k) :
    ((X).d a b).hom ((termIso k H a).inv.hom (MonoidAlgebra.single f r))
      = (termIso k H b).inv.hom (∑ i : Fin (n + 1 + 1),
          MonoidAlgebra.single
            (fun x => f (finCongr (by rw [ha, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
                termEntries_ofNat]) (i.succAbove (finCongr (by rw [hb, termEntries_ofNat]) x))))
            (r * (-1 : k) ^ (i : ℕ))) := by
  subst ha hb
  rw [← Rep.inv_hom_apply (e := termIso k H _) (x := ((X).d _ _).hom _), termIso_d_ofNat k H n f r]
  rfl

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
-- Element-level transport (task port-cup-l08-1-1): the degree frames are absorbed by
-- `eqToHom_termIso_inv_single_smul` and `d_termIso_inv_single_of_eq_negSucc` at the statement's own
-- `ℤ` degrees, so no `ℕ` reparametrisation or morphism-level `eqToHom` collapse is needed.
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
                          rw [Int.negSucc_eq]
                          rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ -(q + 1) by omega)]; ring]
                        simp only [termEntries_negSucc]; omega))
                    ((1 : k) * (-1 : k) ^ (pos : ℕ)))) := by
  refine congrArg (fun x => (Int.negOnePow p : ℤ) • x) ?_
  -- `hp` is part of the `port-source` statement but implied by `hs`, `hq`; reference it so the
  -- unused-variables linter is satisfied without renaming the binder (a statement-text change).
  have _ := hp
  simp only [reindexDiag, Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [eqToHom_termIso_inv_single_smul (a := p + q + 1) (b := p + (q + 1)) (by ring),
    eqToHom_termIso_inv_single_smul (a := p + (q + 1)) (b := ((p + (q + 1)).toNat : ℤ)) (by omega),
    phiPlusMinus_hom_termIso_inv_single, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [tensorHom_apply_tmul, tensorHom_apply_tmul, Rep.id_apply]
  rw [eqToHom_termIso_inv_single_smul (b := p) (by omega),
    eqToHom_termIso_inv_single_smul (b := q + 1) (by omega),
    d_termIso_inv_single_of_eq_negSucc (-(q + 1)).toNat (by omega)
      (by rw [Int.negSucc_eq]; omega) (by rw [Int.negSucc_eq]; omega)]
  simp only [Function.comp_def, finCongr_apply, Fin.cast_cast]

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
-- Element-level transport as for `rhsFamily2_reindexDiag_termIso_inv_single`, with
-- `d_termIso_inv_single_of_eq_ofNat` for the front-factor differential.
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
  -- `hb` (the interior-branch condition `q ≠ -1`) is part of the `port-source` statement but not
  -- needed by family 1; reference it so the unused-variables linter is satisfied.
  have _ := hb
  simp only [reindexDiag, Iso.trans_hom, tensorIso_hom, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  rw [eqToHom_termIso_inv_single_smul (a := p + q + 1) (b := p + 1 + q) (by ring),
    eqToHom_termIso_inv_single_smul (b := ((p + 1 + q).toNat : ℤ)) (by omega),
    phiPlusMinus_hom_termIso_inv_single]
  simp only [map_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [tensorHom_apply_tmul, tensorHom_apply_tmul, Rep.id_apply,
    eqToHom_termIso_inv_single_smul (b := p + 1) (by omega),
    eqToHom_termIso_inv_single_smul (b := q) (by omega),
    d_termIso_inv_single_of_eq_ofNat p.toNat (by omega) (by omega),
    tensorHom_apply_tmul, Rep.hom_inv_apply, Rep.hom_inv_apply, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [ofMulActionTensorIso_hom_single, mul_one]
  simp only [faceDrop, plusMinusBack, Function.comp_def, finCongr_symm, finCongr_apply, Fin.cast_cast]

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
-- Proof length (PORT_STANDARD rule 7, ~60 lines): necessary — degree-frame transport onto
-- `rhsFamily1_reindexDiag_termIso_inv_single`; shared cast helpers extracted.
-- The construction to fix is the degree-frame bookkeeping (`reindexDiag`'s `eqToHom` frames and the
-- `termEntries`/`.toNat` degree casts the bridges must reconcile), filed as task port-cup-l08-1-1.
-- Not circular.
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
  have eqfree : ∀ {a d : ℕ} (h : a = d) (cc : Fin a → H) (rr : k),
      (eqToHom (show Rep.ofMulAction k H (Fin a → H)
            = Rep.ofMulAction k H (Fin d → H) by rw [h])).hom (MonoidAlgebra.single cc rr)
        = MonoidAlgebra.single (fun i => cc (finCongr h.symm i)) rr := by
    intro a d h cc rr; subst h; simp
  rw [phiPlusMinus_cast k H (((A : ℤ) + 1 + -(b : ℤ)).toNat) ((-(-(b : ℤ))).toNat)
        ((A : ℤ) + 1 + -(b : ℤ)).toNat (((-(-(b : ℤ))).toNat - 1) + 1)
        (by omega) rfl (by omega)]
  rw [d_eq_eqToHom_comp_d_comp_eqToHom (X) (a := ((A : ℤ) + 1)) (b := (A : ℤ))
      (a' := ((((A : ℤ) + 1 + -(b : ℤ)).toNat : ℤ) + (((((-(-(b : ℤ))).toNat - 1) + 1 : ℕ)) : ℤ)))
      (b' := (((((A : ℤ) + 1 + -(b : ℤ)).toNat + ((-(-(b : ℤ))).toNat - 1)) : ℕ) : ℤ))
      (by omega) (by omega)]
  rw [termIso_eqToIso k ((A : ℤ) + -(b : ℤ) + 1) (((((A : ℤ) + 1 + -(b : ℤ)).toNat : ℕ)) : ℤ)
      (by omega)]
  simp only [reindexDiag, Iso.trans_inv, eqToIso.inv, ← Rep.comp_apply, Category.assoc]
  simp only [Category.id_comp, eqToHom_trans_assoc, eqToHom_refl]
  rw [← Rep.comp_apply]
  simp only [tensorHom_eqToHom_eqToHom]
  rw [← Rep.comp_apply]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  rw [Rep.comp_apply]
  rw [eqfree (by congr 1; omega)]
  rw [Rep.comp_apply, Rep.comp_apply, Rep.comp_apply]; erw [Rep.comp_apply]
  rw [← Rep.comp_apply, ← Rep.comp_apply, ← Rep.comp_apply]
  congr 1
  simp only [MonoidalCategory.tensorHom_id]
  congr 1
  simp only [← MonoidalCategory.tensorHom_id]
  congr 1
  congr 1
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.eqToHom_whiskerRight,
    MonoidalCategory.whiskerLeft_id,
    eqToHom_trans_assoc,
    Category.comp_id]
  have wgen : ∀ {W V : Rep k H} (f : W ⟶ V) (Z Z' : Rep k H) (h : Z = Z'),
      MonoidalCategory.whiskerRight f Z
        = eqToHom (by rw [h]) ≫ MonoidalCategory.whiskerRight f Z' ≫ eqToHom (by rw [h]) := by
    intro W V f Z Z' h; subst h; simp
  rw [wgen _ ((X).X (-(b : ℤ))) ((X).X (-(((((-(-(b : ℤ))).toNat - 1) + 1 : ℕ)) : ℤ)))
    (by congr 1; omega)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-- **posNeg chain case-B RHS leg 2 transport bridge** (`hp : 0 ≤ p`,
`hc : p + q = -1`, `hb : q ≤ -2`).

The `(p,q+1)` neighbour has sum `p+(q+1) = 0`, so `diagonalφ_plusMinus` produces
`reindexDiag … (phiPlusMinus (p+(q+1)).toNat (-(q+1)).toNat)`.  Its RHS leg
`(1⊗∂)φ_{p,q+1}` expands, after the same transport reconciliation, into the
`ℕ`-frame composite `LHS` of `phiPlusMinus_comp_oneTensorD_termIso_inv_single` at
`P = (p+(q+1)).toNat`, `R = (-(q+1)).toNat - 1`, wrapped by the surviving codomain
transports `X_{↑P+↑(R+1)} → X_p`, `X_{-↑(R+2)} → X_q`.

blueprint.tex `cup:tate` (proof, mixed degree formula, posNeg case-B RHS leg 2). -/
-- Proof length (PORT_STANDARD rule 7, ~57 lines): necessary — degree-frame transport onto
-- `rhsFamily2_reindexDiag_termIso_inv_single`; shared cast helpers extracted.
-- The construction to fix is the degree-frame bookkeeping (`reindexDiag`'s `eqToHom` frames and the
-- `termEntries`/`.toNat` degree casts the bridges must reconcile), filed as task port-cup-l08-1-1.
-- Not circular.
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
  have eqfree : ∀ {a d : ℕ} (h : a = d) (cc : Fin a → H) (rr : k),
      (eqToHom (show Rep.ofMulAction k H (Fin a → H)
            = Rep.ofMulAction k H (Fin d → H) by rw [h])).hom (MonoidAlgebra.single cc rr)
        = MonoidAlgebra.single (fun i => cc (finCongr h.symm i)) rr := by
    intro a d h cc rr; subst h; simp
  rw [phiPlusMinus_cast k H (((A : ℤ) + (-(b : ℤ) + 1)).toNat) ((-(-(b : ℤ) + 1)).toNat)
        ((A : ℤ) + (-(b : ℤ) + 1)).toNat (((-(-(b : ℤ) + 1)).toNat - 1) + 1)
        (by omega) rfl (by omega)]
  rw [d_eq_eqToHom_comp_d_comp_eqToHom (X) (a := (-(b : ℤ) + 1)) (b := (-(b : ℤ)))
      (a' := (-((((((-(-(b : ℤ) + 1)).toNat - 1) + 1 : ℕ)) : ℤ)))) (b' :=
      (-((((((-(-(b : ℤ) + 1)).toNat - 1) + 2 : ℕ)) : ℤ))))
      (by omega) (by omega)]
  rw [termIso_eqToIso k ((A : ℤ) + -(b : ℤ) + 1) (((((A : ℤ) + (-(b : ℤ) + 1)).toNat : ℕ)) : ℤ)
      (by omega)]
  simp only [reindexDiag, Iso.trans_inv, eqToIso.inv, ← Rep.comp_apply, Category.assoc]
  simp only [Category.id_comp, eqToHom_trans_assoc, eqToHom_refl]
  rw [← Rep.comp_apply]
  simp only [tensorHom_eqToHom_eqToHom]
  rw [← Rep.comp_apply]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  rw [Rep.comp_apply]
  rw [eqfree (by congr 1; omega)]
  rw [Rep.comp_apply, Rep.comp_apply, Rep.comp_apply]; erw [Rep.comp_apply]
  rw [← Rep.comp_apply, ← Rep.comp_apply, ← Rep.comp_apply]
  congr 1
  congr 1
  congr 1
  simp only [MonoidalCategory.tensorHom_def,
    MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_eqToHom,
    MonoidalCategory.id_whiskerRight,
    eqToHom_trans_assoc,
    Category.id_comp]
  have wgenL : ∀ {W V : Rep k H} (f : W ⟶ V) (Z Z' : Rep k H) (h : Z = Z'),
      MonoidalCategory.whiskerLeft Z f
        = eqToHom (by rw [h]) ≫ MonoidalCategory.whiskerLeft Z' f ≫ eqToHom (by rw [h]) := by
    intro W V f Z Z' h; subst h; simp
  rw [wgenL _ ((X).X (A : ℤ)) ((X).X ((((A : ℤ) + (-(b : ℤ) + 1)).toNat : ℤ)
        + ((((-(-(b : ℤ) + 1)).toNat - 1) + 1 : ℕ) : ℤ))) (by congr 1; omega)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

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
                        rw [Int.negSucc_eq]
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
