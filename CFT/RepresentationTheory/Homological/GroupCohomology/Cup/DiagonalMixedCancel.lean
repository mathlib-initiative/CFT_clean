/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalMixedLHS

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalMixedRHS


/-!
# Interior mixed chain: the Alexander–Whitney τ-sum cancellation (`cup:tate`)

blueprint.tex `\label{cup:tate}` (proof, mixed degree formula, ~lines 2045–2049).

This file proves the standalone `Finsupp`/`Finset.sum` identity that discharges
the interior branch (`q ≤ -2`) of the mixed-range chain identity
`groupCohomology.diagonalφ_chain_plusMinus`.

Working in the permutation module
`k[(Fin (P + 1 + (Q' + 1)) → H) × (Fin (Q' + 1) → H)]` (with `Q' = Q - 1`,
`P + (Q' + 1) = p_nat`), the three explicit families produced by the completed
normal-form siblings `cup-12-1-2-3-1-1` (LHS) / `cup-12-1-2-3-1-2` (RHS) are:

* `LHS`     — `Σ_{i} Σ_{τ} single ((c∘i.succAbove) ⌢ τ, τ∘rev) (r·(-1)^i)`;
* `family1` — `Σ_{τ} Σ_{i'} single ((c ⌢ τ)∘i'.succAbove, τ∘rev) (r·(-1)^{i'})`;
* `family2` — `ε · Σ_{τ'} Σ_{P'} Σ_{σ}
                 single (c ⌢ τ', insertNth P' σ (τ'∘rev)) (r·(-1)^{P'})`,
  with the outer sign `ε = (-1)^{P + Q' + 1} = (-1)^{p_nat}`.

The goal is `LHS = family1 + family2` (the norm-cocycle / Alexander–Whitney
cancellation).

## Verified proof route (see `tasks/cup-12-1-2-3-1-3-2.yaml`)

* `mixedTauCancel_split` — split `family1` by whether the dropped position `i'`
  lands in the `c`-block (first `P+2` positions) or the `τ`-block.  The `c`-block
  part is exactly `LHS` term-for-term (`i' = i`, dropping `c ⌢ τ` at a
  `c`-position equals `(drop c) ⌢ τ`); the `τ`-block part
  (`i' = P+2+j`, `j : Fin (Q'+1)`) drops a `τ` entry, giving
  `c ⌢ (removeNth j τ)`.
* `mixedTauCancel_bij` — the remaining `τ`-block part equals `-family2` under the
  reversal bijection `(τ, j) ↔ (τ' = removeNth j τ, P' = rev j, σ = τ j)`; the
  two components match and the signs align via `(-1)^{P+j} = -ε·(-1)^{P'}` with
  `P' = Q'-j`.

## Main declarations

* `groupCohomology.mixedTauCancel` — the standalone three-sum cancellation.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace groupCohomology

universe u

-- Route P (p15-finite-refactor-2): hypothesis binder [Fintype _] -> [Finite _];
-- enumerations required by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).

variable {k : Type u} [CommRing k] {H : Type u} [Group H] [Finite H] [DecidableEq H]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/Diagonal.lean` does.
noncomputable local instance fintypeOfFiniteMixedCancel : Fintype H := Fintype.ofFinite H

/-- The `ℕ`-value of `Fin.succAbove p i`: it inserts a gap at `p`, so positions
below `p` are unchanged and positions at/after `p` are shifted up by one. -/
private lemma val_succAbove_aux {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i : ℕ) = if (i : ℕ) < (p : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  rcases lt_or_ge (Fin.castSucc i) p with h | h
  · have h' : (i : ℕ) < (p : ℕ) := by simpa [Fin.lt_def] using h
    rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc, ite_eq_left h']
  · have h' : (p : ℕ) ≤ (i : ℕ) := by simpa [Fin.le_def] using h
    rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.val_succ, ite_eq_right (by omega)]

omit [Group H] [Finite H] [DecidableEq H] in
/-- Per-`τ` core of `mixedTauCancel_split` (extracted from its proof): for a fixed `τ`, the
face sum over `i'` splits into the `c`-block and the `τ`-block contributions. -/
-- Proof length (PORT_STANDARD rule 7, ~89 lines): extracted from `mixedTauCancel_split` (which was
-- 113 lines, now 8).  Necessary: reindex the face sum through `finCongr`, then split it into the
-- c-block and τ-block with the local `Cid`/`Tid` block identities.  Not circular.
theorem mixedTauCancel_split_fixed (P Q' : ℕ) (c : Fin (P + 2) → H) (r : k)
    (τ : Fin (Q' + 1) → H) (hA : P + 1 + (Q' + 1) + 1 = P + 2 + (Q' + 1))
    (hB : P + 1 + (Q' + 1) = P + 2 + Q') :
    (∑ i' : Fin (P + 1 + (Q' + 1) + 1),
        Finsupp.single
          ( (fun x => Fin.append c τ (finCongr hA x)) ∘ i'.succAbove,
            (fun j => τ (Fin.rev j)) )
          (r * (-1 : k) ^ (i' : ℕ)))
      = (∑ i : Fin (P + 2),
          Finsupp.single
            ( Fin.append (c ∘ i.succAbove) τ,
              (fun j => τ (Fin.rev j)) )
            (r * (-1 : k) ^ (i : ℕ)))
        + (∑ j : Fin (Q' + 1),
            Finsupp.single
              ( (fun x => Fin.append c (Fin.removeNth j τ) (finCongr hB x)),
                (fun l => τ (Fin.rev l)) )
              (r * (-1 : k) ^ (P + 2 + (j : ℕ)))) := by
  -- `finCongr hA` commutes with `succAbove`, dropping to `finCongr hB` on the
  -- reduced index type (both are order isos, so they respect the gap).
  have Lm : ∀ (i' : Fin (P + 1 + (Q' + 1) + 1)) (κ : Fin (P + 1 + (Q' + 1))),
      finCongr hA (i'.succAbove κ)
        = (finCongr hA i').succAbove (finCongr hB κ) := by
    intro i' κ
    apply Fin.ext
    simp only [finCongr_apply, Fin.val_cast, val_succAbove_aux]
  -- c-block combinatorics: dropping a `c`-position of `c ⌢ τ` = `(drop c) ⌢ τ`.
  have Cid : ∀ i : Fin (P + 2),
      Fin.append c τ ∘ (fun κ => (Fin.castAdd (Q' + 1) i).succAbove (finCongr hB κ))
        = Fin.append (c ∘ i.succAbove) τ := by
    intro i
    funext κ
    simp only [Function.comp_apply]
    induction κ using Fin.addCases with
    | left k1 =>
      have hpos : (Fin.castAdd (Q' + 1) i).succAbove (finCongr hB (Fin.castAdd (Q' + 1) k1))
          = Fin.castAdd (Q' + 1) (i.succAbove k1) := by
        apply Fin.ext
        simp only [val_succAbove_aux, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
      rw [hpos, Fin.append_left, Fin.append_left]
      rfl
    | right k2 =>
      have hpos : (Fin.castAdd (Q' + 1) i).succAbove (finCongr hB (Fin.natAdd (P + 1) k2))
          = Fin.natAdd (P + 2) k2 := by
        apply Fin.ext
        have := i.isLt
        simp only [val_succAbove_aux, finCongr_apply, Fin.val_cast, Fin.val_castAdd,
          Fin.val_natAdd]
        split_ifs <;> omega
      rw [hpos, Fin.append_right, Fin.append_right]
  -- τ-block combinatorics: dropping a `τ`-position of `c ⌢ τ` = `c ⌢ (removeNth τ)`.
  have Tid' : ∀ (j : Fin (Q' + 1)) (x : Fin (P + 2 + Q')),
      Fin.append c τ ((Fin.natAdd (P + 2) j).succAbove x)
        = Fin.append c (Fin.removeNth j τ) x := by
    intro j x
    induction x using Fin.addCases with
    | left x1 =>
      rw [Fin.append_left]
      have hpos : (Fin.natAdd (P + 2) j).succAbove (Fin.castAdd Q' x1)
          = Fin.castAdd (Q' + 1) x1 := by
        apply Fin.ext
        have := x1.isLt
        simp only [val_succAbove_aux, Fin.val_castAdd, Fin.val_natAdd]
        split_ifs <;> omega
      rw [hpos, Fin.append_left]
    | right x2 =>
      rw [Fin.append_right]
      have hpos : (Fin.natAdd (P + 2) j).succAbove (Fin.natAdd (P + 2) x2)
          = Fin.natAdd (P + 2) (j.succAbove x2) := by
        apply Fin.ext
        simp only [val_succAbove_aux, Fin.val_natAdd]
        split_ifs <;> omega
      rw [hpos, Fin.append_right]
      rfl
  have Tid : ∀ j : Fin (Q' + 1),
      Fin.append c τ ∘ (fun κ => (Fin.natAdd (P + 2) j).succAbove (finCongr hB κ))
        = (fun κ => Fin.append c (Fin.removeNth j τ) (finCongr hB κ)) := by
    intro j
    funext κ
    simp only [Function.comp_apply]
    exact Tid' j (finCongr hB κ)
  -- Step 1: reindex the inner `i'`-sum through `finCongr hA`.
  have e1 : (∑ i' : Fin (P + 1 + (Q' + 1) + 1),
        Finsupp.single
          ( (fun x => Fin.append c τ (finCongr hA x)) ∘ i'.succAbove,
            (fun j => τ (Fin.rev j)) )
          (r * (-1 : k) ^ (i' : ℕ)))
      = ∑ m : Fin (P + 2 + (Q' + 1)),
          Finsupp.single
            ( Fin.append c τ ∘ (fun κ => m.succAbove (finCongr hB κ)),
              (fun j => τ (Fin.rev j)) )
            (r * (-1 : k) ^ (m : ℕ)) := by
    apply Fintype.sum_equiv (finCongr hA)
    intro i'
    refine congrArg₂ Finsupp.single ?_ ?_
    · have hfun : (fun x => Fin.append c τ (finCongr hA x)) ∘ i'.succAbove
          = Fin.append c τ ∘ (fun κ => (finCongr hA i').succAbove (finCongr hB κ)) := by
        funext κ
        simp only [Function.comp_apply]
        rw [Lm i' κ]
      rw [hfun]
    · rw [finCongr_apply, Fin.val_cast]
  -- Step 2: split the reindexed sum into the c-block and τ-block.
  rw [e1, Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => by rw [Cid i, Fin.val_castAdd])
  · exact Finset.sum_congr rfl (fun j _ => by rw [Tid j, Fin.val_natAdd])

omit [Group H] [DecidableEq H] in
/-- **`family1` c-block / τ-block split** (`cup:tate`, `q ≤ -2`).

Splitting the `family1` face sum `Σ_τ Σ_{i'}` by whether the dropped position
`i'` lands in the `c`-block (first `P+2` positions, giving exactly the LHS face
sum) or the `τ`-block (positions `P+2+j`, dropping the `j`-th `τ` entry to leave
`c ⌢ (removeNth j τ)`). -/
theorem mixedTauCancel_split (P Q' : ℕ) (c : Fin (P + 2) → H) (r : k) :
    (∑ τ : Fin (Q' + 1) → H, ∑ i' : Fin (P + 1 + (Q' + 1) + 1),
        Finsupp.single
          ( (fun x => Fin.append c τ
              (finCongr (by omega : P + 1 + (Q' + 1) + 1 = P + 2 + (Q' + 1)) x))
              ∘ i'.succAbove,
            (fun j => τ (Fin.rev j)) )
          (r * (-1 : k) ^ (i' : ℕ)))
      = (∑ i : Fin (P + 2), ∑ τ : Fin (Q' + 1) → H,
          Finsupp.single
            ( Fin.append (c ∘ i.succAbove) τ,
              (fun j => τ (Fin.rev j)) )
            (r * (-1 : k) ^ (i : ℕ)))
        + (∑ τ : Fin (Q' + 1) → H, ∑ j : Fin (Q' + 1),
            Finsupp.single
              ( (fun x => Fin.append c (Fin.removeNth j τ)
                  (finCongr (by omega : P + 1 + (Q' + 1) = P + 2 + Q') x)),
                (fun l => τ (Fin.rev l)) )
              (r * (-1 : k) ^ (P + 2 + (j : ℕ)))) := by
  have hA : P + 1 + (Q' + 1) + 1 = P + 2 + (Q' + 1) := by omega
  have hB : P + 1 + (Q' + 1) = P + 2 + Q' := by omega
  rw [Finset.sum_congr rfl (fun τ _ => mixedTauCancel_split_fixed P Q' c r τ hA hB),
    Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

omit [Group H] [DecidableEq H] in
/-- **τ-block reversal bijection + sign alignment** (`cup:tate`, `q ≤ -2`).

The `τ`-block part of `family1` equals `-family2` (i.e. `-(ε • core)`), via the
reversal bijection `(τ, j) ↔ (τ' = removeNth j τ, P' = rev j, σ = τ j)`.  The two
`single` components match (`c ⌢ (removeNth j τ) = c ⌢ τ'`,
`τ∘rev = insertNth P' σ (τ'∘rev)`) and the signs align:
`(-1)^{P+2+j} = -ε·(-1)^{P'}` with `P' = Q'-j` and `ε = (-1)^{P+Q'+1}`. -/
-- Proof length (PORT_STANDARD rule 7, ~44 lines): necessary — the reversal bijection of
-- `Finset.sum_nbij'` needs its four maps/inverse proofs spelled out.  Not circular.
theorem mixedTauCancel_bij (P Q' : ℕ) (c : Fin (P + 2) → H) (r ε : k)
    (hε : ε = (-1 : k) ^ (P + Q' + 1)) :
    (∑ τ : Fin (Q' + 1) → H, ∑ j : Fin (Q' + 1),
        Finsupp.single
          ( (fun x => Fin.append c (Fin.removeNth j τ)
              (finCongr (by omega : P + 1 + (Q' + 1) = P + 2 + Q') x)),
            (fun l => τ (Fin.rev l)) )
          (r * (-1 : k) ^ (P + 2 + (j : ℕ))))
      = - (ε • (∑ τ' : Fin Q' → H, ∑ P' : Fin (Q' + 1), ∑ σ : H,
          Finsupp.single
            ( (fun x => Fin.append c τ'
                (finCongr (by omega : P + 1 + (Q' + 1) = P + 2 + Q') x)),
              Fin.insertNth P' σ (fun l => τ' (Fin.rev l)) )
            (r * (-1 : k) ^ (P' : ℕ)))) := by
  -- Reversal bijection `(τ, j) ↔ (τ' = removeNth j τ, P' = rev j, σ = τ j)`.
  -- Collapse the double/triple sums to sums over product types, then match
  -- term-for-term via `Finset.sum_nbij'`.
  rw [hε]
  simp only [Finset.smul_sum, Finsupp.smul_single, smul_eq_mul, ← Finset.sum_neg_distrib]
  simp only [← Fintype.sum_prod_type']
  refine Finset.sum_nbij'
    (i := fun p => (Fin.removeNth p.2 p.1, Fin.rev p.2, p.1 p.2))
    (j := fun q => (Fin.insertNth (Fin.rev q.2.1) q.2.2 q.1, Fin.rev q.2.1))
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    ?_ ?_ ?_
  · -- `left_inv`: `insertNth j (τ j) (removeNth j τ) = τ` and `rev (rev j) = j`.
    rintro ⟨τ, j⟩ _
    simp only [Fin.rev_rev, Fin.insertNth_self_removeNth]
  · -- `right_inv`: `removeNth`/`insertNth` and `insertNth_apply_same` inverses.
    rintro ⟨τ', P', σ⟩ _
    simp only [Fin.rev_rev, Fin.removeNth_insertNth, Fin.insertNth_apply_same]
  · -- Term equality: components and sign match under the bijection.
    rintro ⟨τ, j⟩ _
    -- Second component: `τ∘rev = insertNth (rev j) (τ j) ((removeNth j τ)∘rev)`.
    have hcomp : (fun l => τ (Fin.rev l))
        = Fin.insertNth (Fin.rev j) (τ j) (fun l => (Fin.removeNth j τ) (Fin.rev l)) := by
      have h := Fin.insertNth_comp_rev j (τ j) (Fin.removeNth j τ)
      rw [Fin.insertNth_self_removeNth] at h
      exact h
    have hjle : (↑j : ℕ) ≤ Q' := Nat.lt_succ_iff.mp j.isLt
    have hrev : (↑(Fin.rev j) : ℕ) = Q' - ↑j := by simp [Fin.val_rev]
    -- Sign: `(-1)^{P+2+j} = -((-1)^{P+Q'+1}·(-1)^{Q'-j})`, exponents differ by an odd.
    have hval : r * (-1 : k) ^ (P + 2 + (↑j : ℕ))
        = -((-1 : k) ^ (P + Q' + 1) * (r * (-1) ^ (↑(Fin.rev j) : ℕ))) := by
      rw [hrev]
      have hneg : ∀ n : ℕ, -((-1 : k) ^ n) = (-1) ^ (n + 1) := fun n => by
        rw [pow_succ]; ring
      have hbase : (-1 : k) ^ (P + 2 + (↑j : ℕ))
          = -((-1 : k) ^ (P + Q' + 1) * (-1) ^ (Q' - ↑j)) := by
        rw [← pow_add, hneg,
          neg_one_pow_eq_pow_mod_two (n := P + 2 + ↑j),
          neg_one_pow_eq_pow_mod_two (n := P + Q' + 1 + (Q' - ↑j) + 1)]
        congr 1
        omega
      rw [hbase]; ring
    rw [← Finsupp.single_neg, hval]
    congr 1
    exact Prod.ext rfl hcomp

omit [Group H] [DecidableEq H] in
/-- **Interior mixed chain τ-sum cancellation** (`cup:tate`, `q ≤ -2`).

The standalone `Finsupp` identity `LHS = family1 + family2` matching the LHS
normal form (`phiPlusMinus_d_single`, `cup-12-1-2-3-1-1`) against the two RHS
family normal forms (`tensorLeftDiff_single` / `tensorRightDiff_single`,
`cup-12-1-2-3-1-2`), over the permutation module
`k[(Fin (P + 1 + (Q' + 1)) → H) × (Fin (Q' + 1) → H)]`.

The outer family-2 sign is supplied as `ε` with `hε : ε = (-1)^{P + Q' + 1}`
(the assembler `cup-12-1-2-3-1-3-3` instantiates `ε := Int.negOnePow p` cast and
discharges `hε` via `P + Q' + 1 = p_nat`).

blueprint.tex `cup:tate` (proof, mixed degree formula, ~lines 2045–2049). -/
theorem mixedTauCancel (P Q' : ℕ) (c : Fin (P + 2) → H) (r ε : k)
    (hε : ε = (-1 : k) ^ (P + Q' + 1)) :
    (∑ i : Fin (P + 2), ∑ τ : Fin (Q' + 1) → H,
        Finsupp.single
          ( Fin.append (c ∘ i.succAbove) τ,
            (fun j => τ (Fin.rev j)) )
          (r * (-1 : k) ^ (i : ℕ)))
      = (∑ τ : Fin (Q' + 1) → H, ∑ i' : Fin (P + 1 + (Q' + 1) + 1),
          Finsupp.single
            ( (fun x => Fin.append c τ
                (finCongr (by omega : P + 1 + (Q' + 1) + 1 = P + 2 + (Q' + 1)) x))
                ∘ i'.succAbove,
              (fun j => τ (Fin.rev j)) )
            (r * (-1 : k) ^ (i' : ℕ)))
        + ε • (∑ τ' : Fin Q' → H, ∑ P' : Fin (Q' + 1), ∑ σ : H,
            Finsupp.single
              ( (fun x => Fin.append c τ'
                  (finCongr (by omega : P + 1 + (Q' + 1) = P + 2 + Q') x)),
                Fin.insertNth P' σ (fun l => τ' (Fin.rev l)) )
              (r * (-1 : k) ^ (P' : ℕ))) := by
  rw [mixedTauCancel_split P Q' c r, mixedTauCancel_bij P Q' c r ε hε]
  abel

end groupCohomology
