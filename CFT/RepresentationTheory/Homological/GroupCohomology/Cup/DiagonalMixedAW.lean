/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalComposite


/-!
# The pure combinatorial Alexander–Whitney τ-sum identity (case D core)

blueprint.tex `\label{cup:tate}` (proof, mixed degree formula, posNeg interior).

This file isolates the *pure Finsupp* mathematical core of case D of
`groupCohomology.diagonalφ_chain_posNeg` (CFT/Cup/DiagonalChain.lean), stripped of all
`eqToHom`/`termIso`/`mixedPosIso`/`mixedNegIso` object bookkeeping.

Writing `N := n + 1` (`n ≥ 1`, so `N ≥ 2`), the fronts live in the permutation
module `k[H^{p+1}] = ((Fin (p+1) → H) →₀ k)` and the backs in
`k[H^{p+N}] = ((Fin (p + (n+1)) → H) →₀ k)`.  The identity
(`diagonalAW_finsupp_identity`) is the term-by-term Alexander–Whitney matching:
the domain-differential (co-face) insertion `τ`-sum on the combined tuple splits
along the front/back boundary into exactly the two neighbour contributions — the
`(d ⊗ 1)` positive-face sum on the front block and the `(-1)^p`-signed `(1 ⊗ d)`
back-coface insertion sum on the back block; the interior insertion/deletion
terms cancel in pairs.

This is the identity that the transport-plumbing task `cup-12-1-2-4-4-2-1`
pushes the `(eqToHom ⊗ₘ eqToHom).hom` transports and the
`mixedPosIso`/`mixedNegIso`/`termIso` `.inv` maps down onto, closing the case-D
`sorry` of `diagonalφ_chain_posNeg`.
-/

@[expose] public section

open scoped TensorProduct

namespace groupCohomology

universe u

-- Route P (p15-finite-refactor-2): hypothesis binder [Fintype _] -> [Finite _];
-- enumerations required by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).

variable (k : Type u) [CommRing k] {H : Type u} [Group H] [Finite H] [DecidableEq H]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/Diagonal.lean` does.
noncomputable local instance fintypeOfFiniteMixedAW : Fintype H := Fintype.ofFinite H

/-! ### Pure `Fin` combinatorial building blocks (verified, no sorry)

These are the KEY SUBLEMMAS A/B/C flagged in the case-D roadmap: the
`insertNth`/`append`/`cons` index arithmetic underlying the front/back split of
the Alexander–Whitney identity.  They are proved directly from the `Fin.insertNth`
API and are consumed by the (still `sorry`d) assembly of
`diagonalAW_finsupp_identity`. -/

section FinCombinatorics

variable {A : Type u}

/-- Shift lemma: `natAdd p` commutes with `succAbove`, moving the deleted/inserted
vertex forward by the left arity `p`. -/
theorem aw_natAdd_succAbove (p n : ℕ) (pos : Fin (n + 1)) (k : Fin n) :
    (Fin.natAdd p (pos.succAbove k) : Fin (p + (n + 1)))
      = (Fin.natAdd p pos : Fin (p + (n + 1))).succAbove (Fin.natAdd p k) := by
  rcases lt_or_ge (k.castSucc) pos with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_castSucc_lt]
    · ext; simp
    · apply Fin.lt_def.2; simp [Fin.lt_def] at h ⊢; omega
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.succAbove_of_le_castSucc]
    · ext; simp; omega
    · apply Fin.le_def.2; simp [Fin.le_def] at h ⊢; omega

/-- **Key Lemma A.**  A right-block `insertNth` pushed through `Fin.append`
becomes an `insertNth` on the combined tuple at position shifted by the left
arity `p` (types agree definitionally: `p + (n+1) = (p+n) + 1`). -/
theorem aw_append_insertNth (p n : ℕ) (f : Fin p → A) (g : Fin n → A)
    (pos : Fin (n + 1)) (τ : A) :
    (Fin.append f (Fin.insertNth pos τ g) : Fin (p + (n + 1)) → A)
      = Fin.insertNth (n := p + n) (Fin.natAdd p pos : Fin (p + (n + 1))) τ
          (Fin.append f g) := by
  funext x
  refine Fin.addCases ?_ ?_ x
  · intro i
    simp only [Fin.append_left]
    rw [show (Fin.castAdd (n + 1) i : Fin (p + (n + 1)))
          = (Fin.natAdd p pos : Fin (p + (n + 1))).succAbove (Fin.castAdd n i) from ?_]
    · rw [Fin.insertNth_apply_succAbove]; simp [Fin.append_left]
    · rw [Fin.succAbove_of_castSucc_lt]
      · ext; simp
      · apply Fin.lt_def.2; simp; omega
  · intro j
    simp only [Fin.append_right]
    refine pos.succAboveCases ?_ ?_ j
    · simp only [Fin.insertNth_apply_same]
    · intro k
      rw [Fin.insertNth_apply_succAbove, aw_natAdd_succAbove,
          Fin.insertNth_apply_succAbove, Fin.append_right]

/-- **Key Lemma B.**  The `pos = 0` seam special case of `aw_append_insertNth`
(`Fin.cons = Fin.insertNth 0`): appending `cons τ g` inserts `τ` at the seam
vertex `p`. -/
theorem aw_append_cons (p n : ℕ) (f : Fin p → A) (g : Fin n → A) (τ : A) :
    (Fin.append f (Fin.cons τ g) : Fin (p + (n + 1)) → A)
      = Fin.insertNth (n := p + n) (Fin.natAdd p (0 : Fin (n + 1)) : Fin (p + (n + 1)))
          τ (Fin.append f g) := by
  rw [← Fin.insertNth_zero']
  exact aw_append_insertNth p n f g 0 τ

/-- **Key Lemma C (interior).**  For an interior insertion position `pos'.succ`
(so the insertion misses vertex `0`), evaluating at `0` is unaffected. -/
theorem aw_insertNth_succ_apply_zero (n : ℕ) (pos' : Fin (n + 1)) (τ : A)
    (c : Fin (n + 1) → A) :
    ((Fin.insertNth pos'.succ τ c : Fin (n + 2) → A)) 0 = c 0 := by
  have h0 : (0 : Fin (n + 2)) = pos'.succ.succAbove 0 := by simp [Fin.succAbove]
  rw [h0, Fin.insertNth_apply_succAbove]

/-- **Key Lemma C (seam).**  For the seam insertion position `0`, evaluating at
`0` returns the inserted value `τ`. -/
theorem aw_insertNth_zero_apply_zero (n : ℕ) [NeZero n] (τ : A) (c : Fin n → A) :
    ((Fin.insertNth (0 : Fin (n + 1)) τ c : Fin (n + 1) → A)) 0 = τ := by
  simp

end FinCombinatorics

section AWSeamHelpers

variable {A : Type u}

/-- **Front-face combinatorics.**  Deleting an interior vertex `i.succ` from
`cons a t` keeps vertex `0 = a` and deletes the `i`-th entry of `t`. -/
theorem aw_cons_comp_succ_succAbove (p : ℕ) (a : A) (t : Fin (p + 1) → A)
    (i : Fin (p + 1)) :
    (Fin.cons a t : Fin (p + 2) → A) ∘ (i.succ).succAbove
      = Fin.cons a (t ∘ i.succAbove) := by
  funext x
  refine Fin.cases ?_ (fun y => ?_) x
  · simp
  · rw [Function.comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ, Fin.cons_succ,
      Function.comp_apply]

/-- The `ℕ`-value of `Fin.succAbove q i`. -/
theorem aw_val_succAbove' {m : ℕ} (q : Fin (m + 1)) (i : Fin m) :
    (q.succAbove i : ℕ) = if (i : ℕ) < (q : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  rcases lt_or_ge (Fin.castSucc i) q with h | h
  · have h' : (i : ℕ) < (q : ℕ) := by simpa [Fin.lt_def] using h
    rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc, ite_eq_left h']
  · have h' : (q : ℕ) ≤ (i : ℕ) := by simpa [Fin.le_def] using h
    rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.val_succ, ite_eq_right (by omega)]

/-- **Key Lemma D (left block).**  A left-block `insertNth` pushed through
`Fin.append` becomes an `insertNth` on the combined tuple at the (un-shifted)
position `castLE P` (types agree via `finCongr`). -/
theorem aw_append_insertNth_left (p n : ℕ) (P : Fin (p + 1)) (τ : A)
    (R' : Fin p → A) (c : Fin n → A) :
    (fun x : Fin (p + (n + 1)) =>
        Fin.append (Fin.insertNth P τ R') c
          (finCongr (show p + (n + 1) = (p + 1) + n by omega) x))
      = Fin.insertNth (Fin.castLE (show p + 1 ≤ p + (n + 1) by omega) P) τ
          (Fin.append R' c) := by
  funext x
  refine Fin.succAboveCases (Fin.castLE (show p + 1 ≤ p + (n + 1) by omega) P) ?_ ?_ x
  · rw [Fin.insertNth_apply_same]
    have hidx : finCongr (show p + (n + 1) = (p + 1) + n by omega)
          (Fin.castLE (show p + 1 ≤ p + (n + 1) by omega) P)
        = Fin.castAdd n P := by
      apply Fin.ext
      simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_castLE]
    rw [hidx, Fin.append_left, Fin.insertNth_apply_same]
  · intro y
    rw [Fin.insertNth_apply_succAbove]
    refine Fin.addCases ?_ ?_ y
    · intro a
      rw [Fin.append_left]
      have hidx : finCongr (show p + (n + 1) = (p + 1) + n by omega)
            ((Fin.castLE (show p + 1 ≤ p + (n + 1) by omega) P).succAbove
              (Fin.castAdd n a))
          = Fin.castAdd n (P.succAbove a) := by
        apply Fin.ext
        simp only [finCongr_apply, Fin.val_cast, aw_val_succAbove', Fin.val_castAdd,
          Fin.val_castLE]
      rw [hidx, Fin.append_left, Fin.insertNth_apply_succAbove]
    · intro b
      rw [Fin.append_right]
      have hP : (P : ℕ) ≤ p := Nat.lt_succ_iff.mp P.isLt
      have hidx : finCongr (show p + (n + 1) = (p + 1) + n by omega)
            ((Fin.castLE (show p + 1 ≤ p + (n + 1) by omega) P).succAbove
              (Fin.natAdd p b))
          = Fin.natAdd (p + 1) b := by
        apply Fin.ext
        simp only [finCongr_apply, Fin.val_cast, aw_val_succAbove', Fin.val_natAdd,
          Fin.val_castLE]
        split_ifs <;> omega
      rw [hidx, Fin.append_right]

/-- **`finCongr`-reindex of a `succAbove`.**  The `succAbove` of a `finCongr`-cast
position, evaluated at a `finCongr`-cast index, is the `finCongr`-cast of the
original `succAbove` (all `Fin`s are equal on the nose in `ℕ`-value). -/
theorem aw_succAbove_finCongr {m n : ℕ} (hmn : m = n) (pos : Fin (n + 1))
    (y : Fin m) :
    (finCongr (show n + 1 = m + 1 by omega) pos).succAbove y
      = finCongr (show n + 1 = m + 1 by omega)
          (pos.succAbove (finCongr hmn y)) := by
  apply Fin.ext
  rw [aw_val_succAbove']
  simp only [finCongr_apply, Fin.val_cast, aw_val_succAbove']

/-- **`insertNth` commutes with a `finCongr` domain reindex.**  For a nat equality
`hmn : m = n`, inserting `τ` at `pos` into `f` and then reindexing the domain by
`finCongr (n+1 = m+1)` equals inserting `τ` at the reindexed position into the
reindexed `f`.  This is the pure frame-bridge between the `Q+P` natural-append
frame (`negPos_AW_front_ct_split`) and the `P+Q` frame in which the negPos
interior `term1` is actually stated (base `append σ t ∘ finCongr (add_comm P Q)`,
see `phiNegPos_comp_dTensorOne_mixedDomainIso_inv_single`). -/
-- Proof length (PORT_STANDARD rule 7, ~41 lines): necessary — `Fin.insertNth` through a `finCongr`
-- recast, split by position; pure `Fin` index arithmetic.  Not circular.
theorem aw_insertNth_finCongr {m n : ℕ} (hmn : m = n) (f : Fin n → A) (τ : A)
    (pos : Fin (n + 1)) :
    Fin.insertNth (finCongr (show n + 1 = m + 1 by omega) pos) τ
        (f ∘ finCongr hmn)
      = Fin.insertNth pos τ f ∘ finCongr (show m + 1 = n + 1 by omega) := by
  funext x
  refine Fin.succAboveCases (finCongr (show n + 1 = m + 1 by omega) pos) ?_ ?_ x
  · rw [Fin.insertNth_apply_same, Function.comp_apply]
    have : finCongr (show m + 1 = n + 1 by omega)
        (finCongr (show n + 1 = m + 1 by omega) pos) = pos := by
      apply Fin.ext; simp only [finCongr_apply, Fin.val_cast]
    rw [this, Fin.insertNth_apply_same]
  · intro y
    rw [Fin.insertNth_apply_succAbove, Function.comp_apply, Function.comp_apply,
      aw_succAbove_finCongr hmn pos y]
    have : finCongr (show m + 1 = n + 1 by omega)
        (finCongr (show n + 1 = m + 1 by omega) (pos.succAbove (finCongr hmn y)))
        = pos.succAbove (finCongr hmn y) := by
      apply Fin.ext; simp only [finCongr_apply, Fin.val_cast]
    rw [this, Fin.insertNth_apply_succAbove]

end AWSeamHelpers

omit [Group H] [DecidableEq H] in
/-- **Front-insertion c/t-region split for the negPos interior seam (pure
`Fin.append`/`Fin.insertNth` combinatorial core).**

The negPos INTERIOR Alexander–Whitney glue (`cup-12-1-2-6-1-3-2-1-2-2-1-3`)
reduces the RHS negative-neighbour leg (`term1`) to `LHS_rest + term1_tRegion`.
The genuinely-new content over the corner seam match
(`diagonalφ_chain_negPos_AW_match`, whose front factor is a single seam vertex)
is that here the negative front block is a genuine multi-vertex
`mixedNegIso q.toNat (-(p+q)).toNat` tuple, so the AW co-face insertion position
`pos` ranges over the *whole* combined tuple `Fin.append σ t` (`σ` = negative
block, `t` = positive block) and must be partitioned into:

* the **c-region** — insertion positions `0,…,Q-1` landing strictly inside the
  `σ`-block (`pos.castAdd`), where `insertNth` pushes through the append into the
  front factor as `Fin.append (Fin.insertNth pos.castSucc τ σ) t`
  (via `aw_append_insertNth_left`); this matches the parent's `LHS_rest` slice;
* the **t-region** — insertion positions `Q,…,Q+P` (the seam vertex + the
  `t`-block, `Fin.natAdd Q pos`), where `insertNth` pushes into the back factor
  as `Fin.append σ (Fin.insertNth pos τ t)` (via `aw_append_insertNth`); this is
  exactly the shape fed to the reversal-bijection cancellation
  `negPos_AW_hB_reversal_cancel` (with the outer `∑ t` supplying its `∑ τ'` and
  `Fin.natAdd Q pos` carrying the shifted sign `(-1)^{Q+pos}`).

Proof: reindex the position sum `Fin (Q+P+1) ≃ Fin (Q+(P+1))`
(`Fin.sum_univ_add`), then push `Fin.insertNth` through `Fin.append` on each
block with the pure `Fin` Key Lemmas `aw_append_insertNth_left`/
`aw_append_insertNth` (the `Q+(P+1) = Q+P+1` types agree definitionally).

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos interior seam, AW
front-insertion c/t split). -/
theorem negPos_AW_front_ct_split (P Q : ℕ) (σ : Fin Q → H) (t : Fin P → H) :
    (∑ pos : Fin (Q + P + 1), ∑ τ : H,
        Finsupp.single (Fin.insertNth pos τ (Fin.append σ t))
          ((1 : k) * (-1 : k) ^ (pos : ℕ)))
      = (∑ pos : Fin Q, ∑ τ : H,
          Finsupp.single
            (fun x : Fin (Q + (P + 1)) =>
              Fin.append (Fin.insertNth pos.castSucc τ σ) t
                (finCongr (show Q + (P + 1) = (Q + 1) + P by omega) x))
            ((1 : k) * (-1 : k) ^ ((pos.castSucc : Fin (Q + 1)) : ℕ)))
        + (∑ pos : Fin (P + 1), ∑ τ : H,
          Finsupp.single (Fin.append σ (Fin.insertNth pos τ t))
            ((1 : k) * (-1 : k) ^ ((Fin.natAdd Q pos : Fin (Q + (P + 1))) : ℕ))) := by
  classical
  have he : Q + P + 1 = Q + (P + 1) := by omega
  rw [← Equiv.sum_comp (finCongr he).symm
    (fun pos => ∑ τ : H, Finsupp.single (Fin.insertNth pos τ (Fin.append σ t))
      ((1 : k) * (-1 : k) ^ (pos : ℕ))), Fin.sum_univ_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · -- c-region: castAdd block
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hpos : ((finCongr he).symm (Fin.castAdd (P + 1) i) : Fin (Q + P + 1))
        = Fin.castLE (show Q + 1 ≤ Q + (P + 1) by omega) i.castSucc :=
      Fin.ext rfl
    have hsign : (((finCongr he).symm (Fin.castAdd (P + 1) i) : Fin (Q + P + 1)) : ℕ)
        = ((i.castSucc : Fin (Q + 1)) : ℕ) :=
      rfl
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [hsign, hpos, aw_append_insertNth_left Q P i.castSucc τ σ t]
  · -- t-region: natAdd block
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hpos : ((finCongr he).symm (Fin.natAdd Q j) : Fin (Q + P + 1))
        = Fin.natAdd Q j :=
      Fin.ext rfl
    have hsign : (((finCongr he).symm (Fin.natAdd Q j) : Fin (Q + P + 1)) : ℕ)
        = ((Fin.natAdd Q j : Fin (Q + (P + 1))) : ℕ) := rfl
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [hsign, hpos, aw_append_insertNth Q P σ t j τ]

omit [Group H] [DecidableEq H] in
/-- **Front-insertion c/t-region split in the `P+Q` (`mixedNegIso`-domain) frame.**

The negPos interior `term1` (RHS negative `(p+1,q)` leg) is stated with the AW
co-face insertion ranging over the base tuple
`fun i => Fin.append σ t (finCongr (add_comm P Q) i)` and positions `Fin (P+Q+1)`
(so the resulting singles land in the domain `Fin (P+(Q+1)) → H` of
`mixedNegIso P (Q+1)`; see `phiNegPos_comp_dTensorOne_mixedDomainIso_inv_single`).
This is the `P+Q`-frame restatement of `negPos_AW_front_ct_split` (which is stated
in the natural `Q+P` append frame `Fin.append σ t`): the frame bridge is the pure
`finCongr` domain reindex `aw_insertNth_finCongr`, transported over the whole
insertion double sum via `Finsupp.mapDomain (· ∘ finCongr (P+Q+1 = Q+P+1))`.

The two summands are, as in `negPos_AW_front_ct_split`, the **c-region** (insertion
inside the negative `σ`-block, matching the parent glue's `LHS_rest`) and the
**t-region** (insertion at the seam + positive `t`-block, feeding
`negPos_AW_hB_reversal_cancel`), now reindexed into the `Fin (P+Q+1)` domain.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos interior seam, AW
front-insertion c/t split, `P+Q` mixedNegIso frame). -/
-- Proof length (PORT_STANDARD rule 7, ~51 lines): necessary — `negPos_AW_front_ct_split` re-framed
-- in the `P+Q` domain; the length is the `finCongr` recast of both sums.  Not circular.
theorem negPos_AW_front_ct_split_pq (P Q : ℕ) (σ : Fin Q → H) (t : Fin P → H) :
    (∑ pos : Fin (P + Q + 1), ∑ τ : H,
        Finsupp.single (Fin.insertNth pos τ
            (fun i => Fin.append σ t (finCongr (Nat.add_comm P Q) i)))
          ((1 : k) * (-1 : k) ^ (pos : ℕ)))
      = (∑ pos : Fin Q, ∑ τ : H,
          Finsupp.single (fun x : Fin (P + Q + 1) =>
              Fin.append (Fin.insertNth pos.castSucc τ σ) t
                (finCongr (show P + Q + 1 = (Q + 1) + P by omega) x))
            ((1 : k) * (-1 : k) ^ ((pos.castSucc : Fin (Q + 1)) : ℕ)))
        + (∑ pos : Fin (P + 1), ∑ τ : H,
          Finsupp.single (fun x : Fin (P + Q + 1) =>
              Fin.append σ (Fin.insertNth pos τ t)
                (finCongr (show P + Q + 1 = Q + (P + 1) by omega) x))
            ((1 : k) * (-1 : k) ^ ((Fin.natAdd Q pos : Fin (Q + (P + 1))) : ℕ))) := by
  classical
  have h1 : P + Q + 1 = Q + P + 1 := by omega
  set g : (Fin (Q + P + 1) → H) → (Fin (P + Q + 1) → H) :=
    fun F => F ∘ finCongr h1 with hg
  -- The `Q+P`-frame split, mapped through the `finCongr` domain reindex `g`.
  have hL :
      (∑ pos : Fin (P + Q + 1), ∑ τ : H,
          Finsupp.single (Fin.insertNth pos τ
              (fun i => Fin.append σ t (finCongr (Nat.add_comm P Q) i)))
            ((1 : k) * (-1 : k) ^ (pos : ℕ)))
        = Finsupp.mapDomain g
            (∑ pos : Fin (Q + P + 1), ∑ τ : H,
              Finsupp.single (Fin.insertNth pos τ (Fin.append σ t))
                ((1 : k) * (-1 : k) ^ (pos : ℕ))) := by
    rw [Finsupp.mapDomain_finsetSum, ← Equiv.sum_comp (finCongr h1)]
    refine Finset.sum_congr rfl (fun pos _ => ?_)
    rw [Finsupp.mapDomain_finsetSum]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [Finsupp.mapDomain_single]
    have hidx : g (Fin.insertNth (finCongr h1 pos) τ (Fin.append σ t))
        = Fin.insertNth pos τ
            (fun i => Fin.append σ t (finCongr (Nat.add_comm P Q) i)) := by
      have hbridge := aw_insertNth_finCongr (A := H) (Nat.add_comm P Q)
        (Fin.append σ t) τ (finCongr h1 pos)
      have hpp : (finCongr (show Q + P + 1 = P + Q + 1 by omega) (finCongr h1 pos))
          = pos := by
        apply Fin.ext; simp only [finCongr_apply, Fin.val_cast]
      rw [hpp] at hbridge
      rw [hg]
      exact hbridge.symm
    rw [hidx]
    simp only [finCongr_apply, Fin.val_cast]
  -- Push `mapDomain g` through the `Q+P` split and match each region term-by-term
  -- (each index equals its `pq` form after unfolding `g` — they are defeq under the
  -- value-preserving `finCongr` reindexes).
  rw [hL, negPos_AW_front_ct_split k P Q σ t, Finsupp.mapDomain_add]
  refine congr_arg₂ (· + ·) ?_ ?_
  · -- c-region
    rw [Finsupp.mapDomain_finsetSum]
    refine Finset.sum_congr rfl (fun pos _ => ?_)
    rw [Finsupp.mapDomain_finsetSum]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [Finsupp.mapDomain_single, hg]
    rfl
  · -- t-region
    rw [Finsupp.mapDomain_finsetSum]
    refine Finset.sum_congr rfl (fun pos _ => ?_)
    rw [Finsupp.mapDomain_finsetSum]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [Finsupp.mapDomain_single, hg]
    rfl

omit [Group H] [DecidableEq H] in
/-- **Seam boundary (`i = 0`) slice.**  The `i = 0` front-face term of `term1`
(deleting vertex `0 = c 0` from `cons (c 0) t`, `t : Fin (p+1)`) reproduces the
normalized seam contribution: front `cons τ t'` and back `insertNth p τ`, under
the `cons` bijection `t ↔ (τ, t')` and the identity
`append (cons τ t').rev c = insertNth p τ (append t'.rev c)`.

blueprint.tex `cup:tate` (proof, front/back seam boundary). -/
theorem diagonalAW_seam_i0 (p n : ℕ) [NeZero n] (c : Fin n → H) :
    (∑ t : Fin (p + 1) → H,
        Finsupp.single
            (Fin.cons (c 0) t ∘ (0 : Fin (p + 1 + 1)).succAbove : Fin (p + 1) → H)
            ((1 : k) * (-1 : k) ^ ((0 : Fin (p + 1 + 1)) : ℕ))
          ⊗ₜ[k] Finsupp.single
            ((fun x : Fin (p + (n + 1)) =>
              Fin.append (fun j => t j.rev) c
                (finCongr (show p + (n + 1) = (p + 1) + n by omega) x))
              : Fin (p + (n + 1)) → H) (1 : k))
      = (∑ τ : H, ∑ t : Fin p → H,
          Finsupp.single (Fin.cons τ t : Fin (p + 1) → H) (1 : k)
            ⊗ₜ[k] Finsupp.single
              (Fin.insertNth (Fin.natAdd p (0 : Fin (n + 1)) : Fin (p + (n + 1))) τ
                  (Fin.append (fun j => t j.rev) c) : Fin (p + (n + 1)) → H) (1 : k)) := by
  -- Reindex RHS double sum `∑ τ ∑ t'` over the product `H × (Fin p → H)`.
  rw [← Fintype.sum_prod_type']
  -- Match against LHS via the `cons` bijection `t ↔ (τ, t')`.
  refine (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (p + 1) => H)) _ _ ?_).symm
  rintro ⟨τ, t'⟩
  -- `consEquiv (τ, t') = cons τ t'`.
  show _ = _
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  -- Front face: `(0).succAbove = succ`, and `cons a (cons τ t') ∘ succ = cons τ t'`.
  have front_arg :
      Fin.cons (c 0) (Fin.cons τ t') ∘ (0 : Fin (p + 1 + 1)).succAbove
        = (Fin.cons τ t' : Fin (p + 1) → H) := by
    funext i
    simp only [Function.comp_apply, Fin.succAbove_zero, Fin.cons_succ]
  -- Front coefficient: `1 * (-1)^0 = 1`.
  have coeff : (1 : k) * (-1 : k) ^ ((0 : Fin (p + 1 + 1)) : ℕ) = 1 := by simp
  -- Back face: the seam boundary index identity.
  have back_arg :
      (fun x : Fin (p + (n + 1)) =>
          Fin.append (fun j => (Fin.cons τ t' : Fin (p + 1) → H) j.rev) c
            (finCongr (show p + (n + 1) = (p + 1) + n by omega) x))
        = Fin.insertNth (Fin.natAdd p (0 : Fin (n + 1)) : Fin (p + (n + 1))) τ
            (Fin.append (fun j => t' j.rev) c) := by
    -- `(cons τ t') ∘ rev = snoc (t' ∘ rev) τ`.
    have hf : (fun j : Fin (p + 1) => (Fin.cons τ t' : Fin (p + 1) → H) j.rev)
        = Fin.snoc (fun i : Fin p => t' i.rev) τ := by
      have h := Fin.cons_comp_rev (α := H) τ t'
      funext j; exact congrFun h j
    rw [hf, ← aw_append_cons p n (fun i : Fin p => t' i.rev) c τ]
    -- `append (snoc g τ) c = append g (cons τ c) ∘ Fin.cast _`.
    funext x
    rw [Fin.append_left_snoc]
    simp only [Function.comp_apply]
    congr 1
  rw [front_arg, coeff, back_arg]

omit [Group H] [DecidableEq H] in
/-- **Seam interior (`i ≥ 1`) cancellation — the Alexander–Whitney crux.**  The
interior front-face terms of `term1` (deleting a vertex `i ≥ 1` from
`cons (c 0) t`) cancel, with signs, against the entire low back-coface insertion
sum (`P ∈ {0,…,p}`), via the bijection trading a deleted front vertex for an
inserted back vertex.

blueprint.tex `cup:tate` (proof, posNeg interior sign cancellation). -/
-- Proof length (PORT_STANDARD rule 7, ~70 lines): necessary — the Alexander–Whitney interior
-- cancellation; the `Fin` building blocks are already extracted above (`aw_*` lemmas), what remains
-- is the sum reindexing and sign matching specific to this seam.  Not circular.
theorem diagonalAW_seam_interior (p n : ℕ) [NeZero n] (c : Fin n → H) :
    (∑ t : Fin (p + 1) → H, ∑ i : Fin (p + 1),
        Finsupp.single
            (Fin.cons (c 0) t ∘ (i.succ).succAbove : Fin (p + 1) → H)
            ((1 : k) * (-1 : k) ^ ((i.succ : Fin (p + 1 + 1)) : ℕ))
          ⊗ₜ[k] Finsupp.single
            ((fun x : Fin (p + (n + 1)) =>
              Fin.append (fun j => t j.rev) c
                (finCongr (show p + (n + 1) = (p + 1) + n by omega) x))
              : Fin (p + (n + 1)) → H) (1 : k))
      = -((-1 : k) ^ p • ∑ t : Fin p → H,
            Finsupp.single (Fin.cons (c 0) t : Fin (p + 1) → H) (1 : k)
              ⊗ₜ[k] (∑ P : Fin (p + 1), ∑ τ : H,
                  Finsupp.single
                    (Fin.insertNth (Fin.castLE (by omega) P : Fin (p + (n + 1))) τ
                        (Fin.append (fun j => t j.rev) c)
                      : Fin (p + (n + 1)) → H)
                    ((1 : k) * (-1 : k) ^ (P : ℕ)))) := by
  -- Normalize the RHS: push the outer `-` and `(-1)^p •` and the inner double sum
  -- through the tensor product to obtain a triple sum of `single ⊗ₜ single`.
  simp only [Finset.smul_sum, TensorProduct.tmul_sum, ← TensorProduct.tmul_smul,
    Finsupp.smul_single, smul_eq_mul, ← Finset.sum_neg_distrib, ← TensorProduct.tmul_neg,
    ← Finsupp.single_neg]
  -- Collapse the double/triple sums to sums over product types.
  simp only [← Fintype.sum_prod_type']
  -- The reversal bijection `(t, i) ↔ (t' = t ∘ i.succAbove, P = i.rev, τ = t i)`.
  refine Finset.sum_nbij'
    (i := fun q => (q.1 ∘ q.2.succAbove, q.2.rev, q.1 q.2))
    (j := fun q => (Fin.insertNth q.2.1.rev q.2.2 q.1, q.2.1.rev))
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · -- left_inv: `insertNth i (t i) (t ∘ i.succAbove) = t` and `rev (rev i) = i`.
    rintro ⟨t, i⟩ _
    simp only [Fin.rev_rev]
    refine Prod.ext ?_ rfl
    exact Fin.insertNth_self_removeNth i t
  · -- right_inv: `removeNth`/`insertNth` inverse and `insertNth_apply_same`.
    rintro ⟨t', P, τ⟩ _
    have hcomp : (Fin.insertNth P.rev τ t') ∘ (P.rev).succAbove = t' := by
      funext j; rw [Function.comp_apply, Fin.insertNth_apply_succAbove]
    simp only [Fin.rev_rev, hcomp, Fin.insertNth_apply_same]
  · -- Term equality under the bijection.
    rintro ⟨t, i⟩ _
    -- Front: delete interior vertex `i.succ`.
    have hfront : (Fin.cons (c 0) t : Fin (p + 2) → H) ∘ (i.succ).succAbove
        = Fin.cons (c 0) (t ∘ i.succAbove) := aw_cons_comp_succ_succAbove p (c 0) t i
    -- Reverse-block deletion/insertion trade: `t.rev = insertNth i.rev (t i) (t'.rev)`.
    have hrev : (fun j : Fin (p + 1) => t j.rev)
        = Fin.insertNth i.rev (t i) (fun j : Fin p => (t ∘ i.succAbove) j.rev) := by
      have h := Fin.insertNth_comp_rev i (t i) (Fin.removeNth i t)
      rw [Fin.insertNth_self_removeNth] at h
      exact h
    -- Back: push the reverse-block insertion through `append`.
    have hback : (fun x : Fin (p + (n + 1)) =>
            Fin.append (fun j => t j.rev) c
              (finCongr (show p + (n + 1) = (p + 1) + n by omega) x))
        = Fin.insertNth (Fin.castLE (show p + 1 ≤ p + (n + 1) by omega) i.rev) (t i)
            (Fin.append (fun j => (t ∘ i.succAbove) j.rev) c) := by
      rw [hrev]
      exact aw_append_insertNth_left p n i.rev (t i) _ c
    -- Sign: `(-1)^{i+1}` on the front matches `-(-1)^p·(-1)^{i.rev}` on the back.
    have hsign : (1 : k) * (-1 : k) ^ ((i.succ : Fin (p + 1 + 1)) : ℕ)
        = -((-1 : k) ^ p * ((1 : k) * (-1 : k) ^ ((i.rev : Fin (p + 1)) : ℕ))) := by
      have hi : (↑i : ℕ) ≤ p := Nat.lt_succ_iff.mp i.isLt
      simp only [one_mul, Fin.val_succ, Fin.val_rev]
      have hneg : ∀ m : ℕ, -((-1 : k) ^ m) = (-1 : k) ^ (m + 1) := fun m => by
        rw [pow_succ]; ring
      rw [← pow_add, hneg, neg_one_pow_eq_pow_mod_two (n := ↑i + 1),
        neg_one_pow_eq_pow_mod_two (n := p + (p + 1 - (↑i + 1)) + 1)]
      congr 1
      omega
    rw [hfront, hback, hsign]
    -- Both terms now share front/back arguments; move the coefficient across.
    rw [show (Finsupp.single (Fin.cons (c 0) (t ∘ i.succAbove) : Fin (p + 1) → H)
            (-((-1 : k) ^ p * ((1 : k) * (-1 : k) ^ ((i.rev : Fin (p + 1)) : ℕ)))))
          = (-((-1 : k) ^ p * ((1 : k) * (-1 : k) ^ ((i.rev : Fin (p + 1)) : ℕ))))
              • Finsupp.single (Fin.cons (c 0) (t ∘ i.succAbove) : Fin (p + 1) → H) (1 : k)
        by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      show (Finsupp.single
            (Fin.insertNth (Fin.castLE (show p + 1 ≤ p + (n + 1) by omega) i.rev) (t i)
                (Fin.append (fun j => (t ∘ i.succAbove) j.rev) c) : Fin (p + (n + 1)) → H)
            (-((-1 : k) ^ p * ((1 : k) * (-1 : k) ^ ((i.rev : Fin (p + 1)) : ℕ)))))
          = (-((-1 : k) ^ p * ((1 : k) * (-1 : k) ^ ((i.rev : Fin (p + 1)) : ℕ))))
              • Finsupp.single
                (Fin.insertNth (Fin.castLE (show p + 1 ≤ p + (n + 1) by omega) i.rev) (t i)
                    (Fin.append (fun j => (t ∘ i.succAbove) j.rev) c) : Fin (p + (n + 1)) → H)
                (1 : k)
        by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      TensorProduct.smul_tmul]

omit [Group H] [DecidableEq H] in
/-- **Seam (front/back boundary) identity — the combinatorial crux of case D.**

This is the `pos = 0` slice of the LHS of `diagonalAW_finsupp_identity` matched
against the front-face sum `term1` plus the `P ∈ {0,…,p}` (low-index) part of
the `(-1)^p`-signed back-coface insertion sum.  It is where the genuine
Alexander–Whitney sign-cancellation bijection lives: the front block's interior
faces cancel against the back block's interior inserts, leaving exactly the two
boundary contributions.  Low back-coface positions `P ∈ {0,…,p}` are embedded
into `Fin (p + (n+1))` via `Fin.castLE`.

blueprint.tex `cup:tate` (proof, posNeg interior, front/back seam). -/
-- Proof length (PORT_STANDARD rule 7, ~52 lines): necessary — assembles `diagonalAW_seam_i0` and
-- `diagonalAW_seam_interior` (extracted) after splitting the face sum at `i = 0`.  Not circular.
theorem diagonalAW_seam_identity (p n : ℕ) [NeZero n] (c : Fin n → H) :
    (∑ τ : H, ∑ t : Fin p → H,
        (Finsupp.single
            (Fin.cons ((Fin.insertNth (0 : Fin (n + 1)) τ c : Fin (n + 1) → H) 0) t
              : Fin (p + 1) → H) (1 : k)
          ⊗ₜ[k] Finsupp.single
            (Fin.append (fun j => t j.rev) (Fin.insertNth (0 : Fin (n + 1)) τ c)
              : Fin (p + (n + 1)) → H) (1 : k)))
      = (∑ t : Fin (p + 1) → H,
          (∑ i : Fin (p + 1 + 1),
              Finsupp.single (Fin.cons (c 0) t ∘ i.succAbove : Fin (p + 1) → H)
                ((1 : k) * (-1 : k) ^ (i : ℕ)))
            ⊗ₜ[k] Finsupp.single
              ((fun x : Fin (p + (n + 1)) =>
                Fin.append (fun j => t j.rev) c
                  (finCongr (show p + (n + 1) = (p + 1) + n by omega) x))
                : Fin (p + (n + 1)) → H) (1 : k))
        + (-1 : k) ^ p • ∑ t : Fin p → H,
            Finsupp.single (Fin.cons (c 0) t : Fin (p + 1) → H) (1 : k)
              ⊗ₜ[k] (∑ P : Fin (p + 1), ∑ τ : H,
                  Finsupp.single
                    (Fin.insertNth (Fin.castLE (by omega) P : Fin (p + (n + 1))) τ
                        (Fin.append (fun j => t j.rev) c)
                      : Fin (p + (n + 1)) → H)
                    ((1 : k) * (-1 : k) ^ (P : ℕ))) := by
  -- Normalize the LHS: `(insertNth 0 τ c) 0 = τ` (Lemma C) and
  -- `append t.rev (insertNth 0 τ c) = insertNth (natAdd p 0) τ (append t.rev c)`
  -- (Lemma B), placing the seam vertex at position `p`.
  have hnorm :
      (∑ τ : H, ∑ t : Fin p → H,
          (Finsupp.single
              (Fin.cons ((Fin.insertNth (0 : Fin (n + 1)) τ c : Fin (n + 1) → H) 0) t
                : Fin (p + 1) → H) (1 : k)
            ⊗ₜ[k] Finsupp.single
              (Fin.append (fun j => t j.rev) (Fin.insertNth (0 : Fin (n + 1)) τ c)
                : Fin (p + (n + 1)) → H) (1 : k)))
        = (∑ τ : H, ∑ t : Fin p → H,
            Finsupp.single (Fin.cons τ t : Fin (p + 1) → H) (1 : k)
              ⊗ₜ[k] Finsupp.single
                (Fin.insertNth (Fin.natAdd p (0 : Fin (n + 1)) : Fin (p + (n + 1))) τ
                    (Fin.append (fun j => t j.rev) c) : Fin (p + (n + 1)) → H) (1 : k)) := by
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun t _ => ?_
    rw [aw_insertNth_zero_apply_zero, Fin.insertNth_zero', aw_append_cons]
  -- Split `term1`'s front face sum `∑_{i:Fin(p+2)}` into `i = 0` and `i = j.succ`.
  have hsplit :
      (∑ t : Fin (p + 1) → H,
          (∑ i : Fin (p + 1 + 1),
              Finsupp.single (Fin.cons (c 0) t ∘ i.succAbove : Fin (p + 1) → H)
                ((1 : k) * (-1 : k) ^ (i : ℕ)))
            ⊗ₜ[k] Finsupp.single
              ((fun x : Fin (p + (n + 1)) =>
                Fin.append (fun j => t j.rev) c
                  (finCongr (show p + (n + 1) = (p + 1) + n by omega) x))
                : Fin (p + (n + 1)) → H) (1 : k))
        = (∑ t : Fin (p + 1) → H,
              Finsupp.single
                  (Fin.cons (c 0) t ∘ (0 : Fin (p + 1 + 1)).succAbove : Fin (p + 1) → H)
                  ((1 : k) * (-1 : k) ^ ((0 : Fin (p + 1 + 1)) : ℕ))
                ⊗ₜ[k] Finsupp.single
                  ((fun x : Fin (p + (n + 1)) =>
                    Fin.append (fun j => t j.rev) c
                      (finCongr (show p + (n + 1) = (p + 1) + n by omega) x))
                    : Fin (p + (n + 1)) → H) (1 : k))
          + (∑ t : Fin (p + 1) → H, ∑ i : Fin (p + 1),
              Finsupp.single
                  (Fin.cons (c 0) t ∘ (i.succ).succAbove : Fin (p + 1) → H)
                  ((1 : k) * (-1 : k) ^ ((i.succ : Fin (p + 1 + 1)) : ℕ))
                ⊗ₜ[k] Finsupp.single
                  ((fun x : Fin (p + (n + 1)) =>
                    Fin.append (fun j => t j.rev) c
                      (finCongr (show p + (n + 1) = (p + 1) + n by omega) x))
                    : Fin (p + (n + 1)) → H) (1 : k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [TensorProduct.sum_tmul, Fin.sum_univ_succ]
  rw [hnorm, hsplit, diagonalAW_seam_i0, diagonalAW_seam_interior]
  abel

omit [Group H] [DecidableEq H] in
/-- **Back-coface index split.**  The full back co-face insertion `τ`-sum over
`Fin (p+n+1)` splits (by reindexing `Fin (p+n+1) ≃ Fin ((p+1)+n)`) into the low
block `P ∈ {0,…,p}` (embedded by `Fin.castLE`) and the high block
`P = natAdd p pos'.succ` (`pos' : Fin n`).  Pure `Fin`/`Finsupp` arithmetic. -/
theorem backCoface_split (p n : ℕ) (d : Fin (p + n) → H) :
    (∑ pos : Fin (p + n + 1), ∑ τ : H,
        Finsupp.single (Fin.insertNth pos τ d : Fin (p + (n + 1)) → H)
          ((1 : k) * (-1 : k) ^ (pos : ℕ)))
      = (∑ P : Fin (p + 1), ∑ τ : H,
          Finsupp.single (Fin.insertNth (Fin.castLE (by omega) P : Fin (p + (n + 1))) τ d)
            ((1 : k) * (-1 : k) ^ (P : ℕ)))
        + (∑ pos' : Fin n, ∑ τ : H,
          Finsupp.single (Fin.insertNth (Fin.natAdd p pos'.succ : Fin (p + (n + 1))) τ d)
            ((1 : k) * (-1 : k) ^ ((Fin.natAdd p pos'.succ : Fin (p + (n + 1))) : ℕ))) := by
  have he : p + n + 1 = (p + 1) + n := by omega
  rw [← Equiv.sum_comp (finCongr he).symm
    (fun pos => ∑ τ : H, Finsupp.single (Fin.insertNth pos τ d : Fin (p + (n + 1)) → H)
      ((1 : k) * (-1 : k) ^ (pos : ℕ))), Fin.sum_univ_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    have hpos : ((finCongr he).symm (Fin.castAdd n i) : Fin (p + (n + 1)))
        = Fin.castLE (by omega) i := by
      apply Fin.ext; simp
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [hpos]; congr 2
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    have hpos : ((finCongr he).symm (Fin.natAdd (p + 1) j) : Fin (p + (n + 1)))
        = Fin.natAdd p j.succ := by
      apply Fin.ext; simp; omega
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [hpos]

omit [Group H] [DecidableEq H] in
/-- **Pure Finsupp Alexander–Whitney τ-sum identity — case D core.**

With `N := n + 1` (`n ≥ 1`, so `N ≥ 2`), the LHS is the domain-differential
co-face insertion sum on the combined `(N-1 = n)`-tuple `c`, run through the
front/back split (`front = (σ₀,τ₁,…)`, `back = (τ_p,…,τ₁,σ)`); the RHS is the
sum of the two neighbour contributions:
  * the `(d ⊗ 1)` positive-face sum on the front block (faces via
    `Fin.succAbove`, from `phiPosNeg_comp_dTensorOne_mixedIso_inv_single`), and
  * the `(-1)^p`-signed `(1 ⊗ d)` co-face insertion sum on the back block
    (insertions via `Fin.insertNth`, from
    `phiPosNeg_comp_oneTensorD_mixedIso_inv_single`).

The interior insertion/deletion terms cancel in pairs, leaving exactly the two
boundary contributions.

blueprint.tex `cup:tate` (proof, mixed degree formula, posNeg interior). -/
-- Proof length (PORT_STANDARD rule 7, ~68 lines): necessary — the case-D core: normalises the two
-- sides with the extracted `backCoface_split` / `diagonalAW_seam_identity` and matches the
-- remaining τ-sums; the `hA`/`hB` normalisations are statement-specific.  Not circular.
theorem diagonalAW_finsupp_identity (p n : ℕ) [NeZero n] (c : Fin n → H) :
    (∑ pos : Fin (n + 1), ∑ τ : H, ∑ t : Fin p → H,
        (-1 : k) ^ (pos : ℕ) •
          (Finsupp.single
              (Fin.cons ((Fin.insertNth pos τ c : Fin (n + 1) → H) 0) t
                : Fin (p + 1) → H) (1 : k)
            ⊗ₜ[k] Finsupp.single
              (Fin.append (fun j => t j.rev) (Fin.insertNth pos τ c)
                : Fin (p + (n + 1)) → H) (1 : k)))
      = (∑ t : Fin (p + 1) → H,
          (∑ i : Fin (p + 1 + 1),
              Finsupp.single (Fin.cons (c 0) t ∘ i.succAbove : Fin (p + 1) → H)
                ((1 : k) * (-1 : k) ^ (i : ℕ)))
            ⊗ₜ[k] Finsupp.single
              ((fun x : Fin (p + (n + 1)) =>
                Fin.append (fun j => t j.rev) c
                  (finCongr (show p + (n + 1) = (p + 1) + n by omega) x))
                : Fin (p + (n + 1)) → H) (1 : k))
        + (-1 : k) ^ p • ∑ t : Fin p → H,
            Finsupp.single (Fin.cons (c 0) t : Fin (p + 1) → H) (1 : k)
              ⊗ₜ[k] (∑ pos : Fin (p + n + 1), ∑ τ : H,
                  Finsupp.single
                    (Fin.insertNth pos τ (Fin.append (fun j => t j.rev) c)
                      : Fin (p + (n + 1)) → H)
                    ((1 : k) * (-1 : k) ^ (pos : ℕ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [Fin.sum_univ_succ]
  -- the `pos = 0` slice becomes the seam LHS; consume the seam identity
  simp only [Fin.val_zero, pow_zero, one_smul]
  rw [diagonalAW_seam_identity]
  -- split the RHS back-coface sum into low + high blocks and distribute
  simp only [backCoface_split, TensorProduct.tmul_add, Finset.sum_add_distrib, smul_add]
  -- goal: term1 + LO + Aint = term1 + (LO + HI); reduce to `Aint = HI`
  rw [add_assoc]
  congr 1
  congr 1
  -- `Aint = HI`.  Normalize the interior LHS with Lemmas A/C.
  have hA : (∑ i : Fin (m + 1), ∑ τ : H, ∑ t : Fin p → H,
        (-1 : k) ^ ((i.succ : Fin (m + 1 + 1)) : ℕ) •
          (Finsupp.single
              (Fin.cons ((Fin.insertNth i.succ τ c : Fin (m + 1 + 1) → H) 0) t : Fin (p + 1) → H)
              (1 : k)
            ⊗ₜ[k] Finsupp.single
              (Fin.append (fun j => t j.rev) (Fin.insertNth i.succ τ c : Fin (m + 1 + 1) → H))
              (1 : k)))
      = ∑ t : Fin p → H, ∑ i : Fin (m + 1), ∑ τ : H,
          (-1 : k) ^ ((i.succ : Fin (m + 1 + 1)) : ℕ) •
            (Finsupp.single (Fin.cons (c 0) t : Fin (p + 1) → H) (1 : k)
              ⊗ₜ[k] Finsupp.single
                (Fin.insertNth (Fin.natAdd p i.succ : Fin (p + (m + 1 + 1))) τ
                  (Fin.append (fun j => t j.rev) c : Fin (p + (m + 1)) → H)
                  : Fin (p + (m + 1 + 1)) → H) (1 : k)) := by
    simp only [aw_insertNth_succ_apply_zero, aw_append_insertNth]
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  -- Normalize the back-coface high block (tensor bilinearity + sign bookkeeping).
  have hB : ((-1 : k) ^ p • ∑ x : Fin p → H, Finsupp.single (Fin.cons (c 0) x) (1 : k) ⊗ₜ[k]
              ∑ pos' : Fin (m + 1), ∑ τ : H,
                Finsupp.single
                  (Fin.insertNth (Fin.natAdd p pos'.succ : Fin (p + (m + 1 + 1))) τ
                    (Fin.append (fun j => x j.rev) c : Fin (p + (m + 1)) → H)
                    : Fin (p + (m + 1 + 1)) → H)
                  ((1 : k) * (-1 : k) ^ ((Fin.natAdd p pos'.succ : Fin (p + (m + 1 + 1))) : ℕ)))
      = ∑ t : Fin p → H, ∑ i : Fin (m + 1), ∑ τ : H,
          (-1 : k) ^ ((i.succ : Fin (m + 1 + 1)) : ℕ) •
            (Finsupp.single (Fin.cons (c 0) t : Fin (p + 1) → H) (1 : k)
              ⊗ₜ[k] Finsupp.single
                (Fin.insertNth (Fin.natAdd p i.succ : Fin (p + (m + 1 + 1))) τ
                  (Fin.append (fun j => t j.rev) c : Fin (p + (m + 1)) → H)
                  : Fin (p + (m + 1 + 1)) → H) (1 : k)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [TensorProduct.tmul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [TensorProduct.tmul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [show Finsupp.single
            (Fin.insertNth (Fin.natAdd p i.succ : Fin (p + (m + 1 + 1))) τ
              (Fin.append (fun j => t j.rev) c : Fin (p + (m + 1)) → H) : Fin (p + (m + 1 + 1)) → H)
            ((1 : k) * (-1 : k) ^ ((Fin.natAdd p i.succ : Fin (p + (m + 1 + 1))) : ℕ))
          = ((1 : k) * (-1 : k) ^ ((Fin.natAdd p i.succ : Fin (p + (m + 1 + 1))) : ℕ)) •
              Finsupp.single
                (Fin.insertNth (Fin.natAdd p i.succ : Fin (p + (m + 1 + 1))) τ
                  (Fin.append (fun j => t j.rev) c : Fin (p + (m + 1)) → H) :
                    Fin (p + (m + 1 + 1)) → H) (1 : k)
          from by rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
    rw [TensorProduct.tmul_smul, smul_smul]
    congr 1
    rw [Fin.val_natAdd, one_mul, ← pow_add,
      show p + (p + ((i.succ : Fin (m + 1 + 1)) : ℕ)) = 2 * p + ((i.succ : Fin (m + 1 + 1)) : ℕ)
        from by ring,
      pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  exact hA.trans hB.symm

end groupCohomology
