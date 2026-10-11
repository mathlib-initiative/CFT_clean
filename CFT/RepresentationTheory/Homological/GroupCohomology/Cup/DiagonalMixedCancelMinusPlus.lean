/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalMixedCancel


/-!
# Interior mixed chain: the Alexander–Whitney τ-sum cancellation, negative FIRST factor (`cup:tate`)

blueprint.tex `\label{cup:tate}` (proof, mixed degree formula, ~lines 2045–2049).

This file proves the standalone `Finsupp`/`Finset.sum` identity that discharges
the interior `p ≤ -2` branch (`phiMinusPlus`, negative FIRST tensor factor) of
the mixed-range chain identity `groupCohomology.diagonalφ_chain_minusPlus`.  It is the
**mirror image** of `groupCohomology.mixedTauCancel` (which handles the `q ≤ -2`,
`phiPlusMinus`, negative SECOND factor branch): the two tensor slots are swapped
and, inside the big block, the `append` argument order is reversed so the
reversed `τ`-block sits FIRST and the nonneg `c`/face block sits SECOND.

Working in the permutation module
`k[(Fin (Q' + 1) → H) × (Fin ((Q' + 1) + (P + 1)) → H)]` (with `Q = Q' + 1`,
`P + (Q' + 1) = p_nat`), the three explicit families produced by the completed
composite lemmas of `diagonalφ_minusPlus_interior_awSum` are (writing the pair as
`(front, back)`):

* `LHS`   (`phiMinusPlus_comp_d`) —
    `Σ_{i:Fin(P+2)} (-1)^i • Σ_τ single (τ, (τ∘rev) ⌢ (c∘i.succAbove))`;
* `term1` (`phiMinusPlus_comp_dTensorOne`, co-face insertion on the FRONT slot) —
    `Σ_{τ':Fin Q'} Σ_{P'} Σ_σ single (insertNth P' σ τ', (τ'∘rev) ⌢ c) (r·(-1)^{P'})`;
* `term2` (`phiMinusPlus_comp_oneTensorD`, face-drop on the whole BACK block) —
    `Σ_τ Σ_{i'} single (τ, ((τ∘rev) ⌢ c)∘i'.succAbove) (r·(-1)^{i'})`.

The goal is `LHS = term1 + ε • term2` with `ε = (-1)^{Q'+1}` (the mirror outer
sign; the assembler instantiates `ε := Int.negOnePow p` and discharges `hε` via
`(Q'+1) = (-p).toNat`, so `(-1)^p = (-1)^{Q'+1}`).

## Proof route (mirror of `tasks/cup-12-1-2-3-1-3-2.yaml`)

* `mixedTauCancelMinusPlus_split` — split the `term2` face sum by whether the
  dropped position `i'` lands in the `τ∘rev`-block (first `Q'+1` positions) or the
  `c`-block (last `P+1` positions).  The `c`-block part reproduces `LHS`
  term-for-term up to the position shift `(-1)^{Q'+1}` (the `c`-block now sits
  SECOND); the `τ∘rev`-block part drops a reversed-`τ` entry → `removeNth`.
* `mixedTauCancelMinusPlus_bij` — the remaining `τ∘rev`-block part equals
  `-((-1)^{Q'+1} • term1)` via the reversal bijection
  `(τ, j) ↔ (τ' = removeNth j τ, P' = rev j, σ = τ j)`.

## Main declarations

* `groupCohomology.mixedTauCancelMinusPlus` — the standalone three-sum cancellation
  (negative first factor).
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace groupCohomology

universe u

variable {k : Type u} [CommRing k] {H : Type u} [Group H] [Finite H] [DecidableEq H]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/Diagonal.lean` does.
noncomputable local instance fintypeOfFiniteMixedCancelMinusPlus : Fintype H := Fintype.ofFinite H

-- `Fin.succAbove` val idiom (private in `DiagonalMixedCancel.lean`, re-derived; extracted from
-- the proof of `mixedTauCancelMinusPlus_split`).
private lemma val_succAbove_aux {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i : ℕ) = if (i : ℕ) < (p : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  rcases lt_or_ge (Fin.castSucc i) p with h | h
  · have h' : (i : ℕ) < (p : ℕ) := by simpa [Fin.lt_def] using h
    rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc, ite_eq_left h']
  · have h' : (p : ℕ) ≤ (i : ℕ) := by simpa [Fin.le_def] using h
    rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.val_succ, ite_eq_right (by omega)]

omit [CommRing k] [Group H] [Finite H] [DecidableEq H] in
/-- c-block combinatorics of `mixedTauCancelMinusPlus_split` (extracted from its proof):
dropping a `c`-position (`natAdd`) of `(τ∘rev) ⌢ c` drops it from `c`. -/
private lemma append_rev_comp_natAdd_succAbove {P Q' : ℕ} (c : Fin (P + 2) → H)
    (τ : Fin (Q' + 1) → H) (i : Fin (P + 2)) :
    Fin.append (fun l => τ (Fin.rev l)) c
        ∘ (fun κ => (Fin.natAdd (Q' + 1) i).succAbove κ)
      = Fin.append (fun l => τ (Fin.rev l)) (c ∘ i.succAbove) := by
  funext κ
  simp only [Function.comp_apply]
  induction κ using Fin.addCases with
  | left k1 =>
    have hpos : (Fin.natAdd (Q' + 1) i).succAbove (Fin.castAdd (P + 1) k1)
        = Fin.castAdd (P + 2) k1 := by
      apply Fin.ext
      have := k1.isLt
      simp only [val_succAbove_aux, Fin.val_castAdd, Fin.val_natAdd]
      split_ifs <;> omega
    rw [hpos, Fin.append_left, Fin.append_left]
  | right k2 =>
    have hpos : (Fin.natAdd (Q' + 1) i).succAbove (Fin.natAdd (Q' + 1) k2)
        = Fin.natAdd (Q' + 1) (i.succAbove k2) := by
      apply Fin.ext
      have := i.isLt
      simp only [val_succAbove_aux, Fin.val_natAdd]
      split_ifs <;> omega
    rw [hpos, Fin.append_right, Fin.append_right]
    rfl

omit [CommRing k] [Group H] [Finite H] [DecidableEq H] in
/-- τ∘rev-block combinatorics of `mixedTauCancelMinusPlus_split` (extracted from its proof):
dropping a reversed-`τ` position (`castAdd`) of `(τ∘rev) ⌢ c`, stated on the post-`finCongr hB`
variable `x` (clean block boundaries: `castAdd` = `removeNth`-block `Fin Q'`, `natAdd` =
`c`-block). -/
private lemma append_rev_castAdd_succAbove {P Q' : ℕ} (c : Fin (P + 2) → H)
    (τ : Fin (Q' + 1) → H) (hB : (Q' + 1) + (P + 1) = Q' + (P + 2))
    (j : Fin (Q' + 1)) (x : Fin (Q' + (P + 2))) :
    Fin.append (fun l => τ (Fin.rev l)) c
        ((Fin.castAdd (P + 2) j).succAbove ((finCongr hB).symm x))
      = Fin.append (Fin.removeNth j (fun l => τ (Fin.rev l))) c x := by
  induction x using Fin.addCases with
  | left x1 =>
    rw [Fin.append_left]
    have hpos : (Fin.castAdd (P + 2) j).succAbove
          ((finCongr hB).symm (Fin.castAdd (P + 2) x1))
        = Fin.castAdd (P + 2) (j.succAbove x1) := by
      apply Fin.ext
      have := x1.isLt
      simp only [val_succAbove_aux, finCongr_symm, finCongr_apply, Fin.val_cast,
        Fin.val_castAdd]
    rw [hpos, Fin.append_left]
    rfl
  | right x2 =>
    rw [Fin.append_right]
    have hpos : (Fin.castAdd (P + 2) j).succAbove
          ((finCongr hB).symm (Fin.natAdd Q' x2))
        = Fin.natAdd (Q' + 1) x2 := by
      apply Fin.ext
      have := j.isLt
      simp only [val_succAbove_aux, finCongr_symm, finCongr_apply, Fin.val_cast,
        Fin.val_castAdd, Fin.val_natAdd]
      split_ifs <;> omega
    rw [hpos, Fin.append_right]

-- Length (50 lines; port-cup-l09-1): necessary — it is the reindex-and-split of a face sum
-- (`finCongr` reindexing + `Fin.sum_univ_add`), with the two block combinatorics already
-- extracted as `append_rev_comp_natAdd_succAbove` / `append_rev_castAdd_succAbove`; the
-- remaining `Lm`/`Bid`/`e1` steps are local to this goal shape.  Not circular (only the
-- extracted Fin lemmas are used); the strategy mirrors the landed `mixedTauCancel_split_fixed`.
omit [Group H] [Finite H] [DecidableEq H] in
/-- Per-`τ` core of `mixedTauCancelMinusPlus_split` (extracted from its proof): for a fixed `τ`,
the face sum over `i'` splits into the `τ∘rev`-block and the `c`-block contributions. -/
theorem mixedTauCancelMinusPlus_split_fixed (P Q' : ℕ) (c : Fin (P + 2) → H) (r : k)
    (τ : Fin (Q' + 1) → H) (hA : (Q' + 1) + (P + 1) + 1 = (Q' + 1) + (P + 2))
    (hB : (Q' + 1) + (P + 1) = Q' + (P + 2)) :
    (∑ i' : Fin ((Q' + 1) + (P + 1) + 1),
        Finsupp.single
          ( τ,
            (fun x => Fin.append (fun l => τ (Fin.rev l)) c (finCongr hA x))
              ∘ i'.succAbove )
          (r * (-1 : k) ^ (i' : ℕ)))
      = (∑ j : Fin (Q' + 1),
          Finsupp.single
            ( τ,
              (fun κ => Fin.append (Fin.removeNth j (fun l => τ (Fin.rev l))) c
                (finCongr hB κ)) )
            (r * (-1 : k) ^ (j : ℕ)))
        + (∑ i : Fin (P + 2),
            Finsupp.single
              ( τ, Fin.append (fun l => τ (Fin.rev l)) (c ∘ i.succAbove) )
              (r * (-1 : k) ^ ((Q' + 1) + (i : ℕ)))) := by
  -- `finCongr hA` commutes with `succAbove` (same reduced arity `(Q'+1)+(P+1)`,
  -- so no `finCongr hB` is needed on the dropped index here — mirror asymmetry).
  have Lm : ∀ (i' : Fin ((Q' + 1) + (P + 1) + 1)) (κ : Fin ((Q' + 1) + (P + 1))),
      finCongr hA (i'.succAbove κ)
        = (finCongr hA i').succAbove κ := by
    intro i' κ
    apply Fin.ext
    -- BUMP (A.3): `simp only` now closes the goal; the trailing `split_ifs <;> rfl` is gone.
    simp only [finCongr_apply, Fin.val_cast, val_succAbove_aux]
  have Bid : ∀ j : Fin (Q' + 1),
      Fin.append (fun l => τ (Fin.rev l)) c
          ∘ (fun κ => (Fin.castAdd (P + 2) j).succAbove κ)
        = (fun κ => Fin.append (Fin.removeNth j (fun l => τ (Fin.rev l))) c
            (finCongr hB κ)) := by
    intro j
    funext κ
    simp only [Function.comp_apply]
    have h := append_rev_castAdd_succAbove c τ hB j (finCongr hB κ)
    rwa [Equiv.symm_apply_apply] at h
  -- Step 1: reindex the inner `i'`-sum through `finCongr hA`.
  have e1 : (∑ i' : Fin ((Q' + 1) + (P + 1) + 1),
        Finsupp.single
          ( τ,
            (fun x => Fin.append (fun l => τ (Fin.rev l)) c (finCongr hA x))
              ∘ i'.succAbove )
          (r * (-1 : k) ^ (i' : ℕ)))
      = ∑ m : Fin ((Q' + 1) + (P + 2)),
          Finsupp.single
            ( τ,
              Fin.append (fun l => τ (Fin.rev l)) c
                ∘ (fun κ => m.succAbove κ) )
            (r * (-1 : k) ^ (m : ℕ)) := by
    apply Fintype.sum_equiv (finCongr hA)
    intro i'
    refine congrArg₂ Finsupp.single ?_ ?_
    · have hfun : (fun x => Fin.append (fun l => τ (Fin.rev l)) c (finCongr hA x))
            ∘ i'.succAbove
          = Fin.append (fun l => τ (Fin.rev l)) c
              ∘ (fun κ => (finCongr hA i').succAbove κ) := by
        funext κ
        simp only [Function.comp_apply]
        rw [Lm i' κ]
      exact Prod.ext rfl hfun
    · rw [finCongr_apply, Fin.val_cast]
  -- Step 2: split the reindexed sum into the τ∘rev-block and c-block.
  rw [e1, Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl (fun j _ => by rw [Bid j, Fin.val_castAdd])
  · exact Finset.sum_congr rfl (fun i _ => by
      rw [append_rev_comp_natAdd_succAbove c τ i, Fin.val_natAdd])

omit [Group H] [DecidableEq H] in
/-- **`term2` `τ∘rev`-block / `c`-block split** (`cup:tate`, `p ≤ -2`, mirror).

Splitting the `term2` face sum `Σ_τ Σ_{i'}` (face-drop on the whole back block
`(τ∘rev) ⌢ c`) by whether the dropped position `i'` lands in the `τ∘rev`-block
(first `Q'+1` positions) — dropping the `j`-th reversed-`τ` entry to leave
`(removeNth j (τ∘rev)) ⌢ c` — or the `c`-block (last `P+1` positions), which
reproduces the `LHS` face sum up to the position shift `(-1)^{Q'+1}` (the
`c`-block sits SECOND here). -/
theorem mixedTauCancelMinusPlus_split (P Q' : ℕ) (c : Fin (P + 2) → H) (r : k) :
    (∑ τ : Fin (Q' + 1) → H, ∑ i' : Fin ((Q' + 1) + (P + 1) + 1),
        Finsupp.single
          ( τ,
            (fun x => Fin.append (fun l => τ (Fin.rev l)) c
              (finCongr (by omega : (Q' + 1) + (P + 1) + 1 = (Q' + 1) + (P + 2)) x))
              ∘ i'.succAbove )
          (r * (-1 : k) ^ (i' : ℕ)))
      = ((-1 : k) ^ (Q' + 1) •
          (∑ i : Fin (P + 2), ∑ τ : Fin (Q' + 1) → H,
            Finsupp.single
              ( τ, Fin.append (fun l => τ (Fin.rev l)) (c ∘ i.succAbove) )
              (r * (-1 : k) ^ (i : ℕ))))
        + (∑ τ : Fin (Q' + 1) → H, ∑ j : Fin (Q' + 1),
            Finsupp.single
              ( τ,
                (fun x => Fin.append (Fin.removeNth j (fun l => τ (Fin.rev l))) c
                  (finCongr (by omega : (Q' + 1) + (P + 1) = Q' + (P + 2)) x)) )
              (r * (-1 : k) ^ (j : ℕ))) := by
  have hA : (Q' + 1) + (P + 1) + 1 = (Q' + 1) + (P + 2) := by omega
  have hB : (Q' + 1) + (P + 1) = Q' + (P + 2) := by omega
  rw [Finset.sum_congr rfl (fun τ _ => mixedTauCancelMinusPlus_split_fixed P Q' c r τ hA hB),
    Finset.sum_add_distrib]
  have hA2 : (∑ τ : Fin (Q' + 1) → H, ∑ i : Fin (P + 2),
        Finsupp.single
          ( τ, Fin.append (fun l => τ (Fin.rev l)) (c ∘ i.succAbove) )
          (r * (-1 : k) ^ ((Q' + 1) + (i : ℕ))))
      = (-1 : k) ^ (Q' + 1) •
          (∑ i : Fin (P + 2), ∑ τ : Fin (Q' + 1) → H,
            Finsupp.single
              ( τ, Fin.append (fun l => τ (Fin.rev l)) (c ∘ i.succAbove) )
              (r * (-1 : k) ^ (i : ℕ))) := by
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [Finsupp.smul_single, smul_eq_mul]
    congr 1
    rw [pow_add]; ring
  rw [hA2]
  abel

-- Length (60 lines; port-cup-l09-1): necessary — one `Finset.sum_nbij'` whose three
-- obligations (two inverse laws, the term match) are each short; the term match carries the
-- `removeNth`/`rev` component identity and a parity computation, both specific to this
-- bijection.  No general lemma beyond Mathlib's `Fin.insertNth_comp_rev` (already used); no
-- construction to fix; not circular.  Mirror of the landed `mixedTauCancel_bij`.
omit [Group H] [DecidableEq H] in
/-- **`τ∘rev`-block reversal bijection + sign alignment** (`cup:tate`, `p ≤ -2`,
mirror).

The `τ∘rev`-block part of `term2` equals `-((-1)^{Q'+1} • term1)`, via the
reversal bijection `(τ, j) ↔ (τ' = removeNth j τ, P' = rev j, σ = τ j)`.  The two
`single` components match (`removeNth j (τ∘rev) = τ'∘rev` up to the reversal,
`τ = insertNth P' σ τ'` on the front slot) and the signs align. -/
theorem mixedTauCancelMinusPlus_bij (P Q' : ℕ) (c : Fin (P + 2) → H) (r : k) :
    (∑ τ : Fin (Q' + 1) → H, ∑ j : Fin (Q' + 1),
        Finsupp.single
          ( τ,
            (fun x => Fin.append (Fin.removeNth j (fun l => τ (Fin.rev l))) c
              (finCongr (by omega : (Q' + 1) + (P + 1) = Q' + (P + 2)) x)) )
          (r * (-1 : k) ^ (j : ℕ)))
      = - ((-1 : k) ^ (Q' + 1) •
          (∑ τ' : Fin Q' → H, ∑ P' : Fin (Q' + 1), ∑ σ : H,
            Finsupp.single
              ( Fin.insertNth P' σ τ',
                (fun x => Fin.append (fun l => τ' (Fin.rev l)) c
                  (finCongr (by omega : (Q' + 1) + (P + 1) = Q' + (P + 2)) x)) )
              (r * (-1 : k) ^ (P' : ℕ)))) := by
  -- Reversal bijection `(τ, j) ↔ (τ' = removeNth (rev j) τ, P' = rev j, σ = τ (rev j))`.
  -- Mirror of `mixedTauCancel_bij`: the reversal now acts on the FRONT `τ` slot
  -- via `insertNth`, and the removeNth is on the reversed-`τ` head of the back
  -- block.  Collapse the double/triple sums to sums over product types, then
  -- match term-for-term via `Finset.sum_nbij'`.
  simp only [Finset.smul_sum, Finsupp.smul_single, smul_eq_mul, ← Finset.sum_neg_distrib]
  simp only [← Fintype.sum_prod_type']
  refine Finset.sum_nbij'
    (i := fun p => (Fin.removeNth (Fin.rev p.2) p.1, Fin.rev p.2, p.1 (Fin.rev p.2)))
    (j := fun q => (Fin.insertNth q.2.1 q.2.2 q.1, Fin.rev q.2.1))
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    ?_ ?_ ?_
  · -- `left_inv`: `insertNth (rev j) (τ (rev j)) (removeNth (rev j) τ) = τ` and `rev (rev j) = j`.
    rintro ⟨τ, j⟩ _
    simp only [Fin.rev_rev, Fin.insertNth_self_removeNth]
  · -- `right_inv`: `removeNth`/`insertNth` and `insertNth_apply_same` inverses.
    rintro ⟨τ', P', σ⟩ _
    simp only [Fin.rev_rev, Fin.removeNth_insertNth, Fin.insertNth_apply_same]
  · -- Term equality: components and sign match under the bijection.
    rintro ⟨τ, j⟩ _
    -- First component: `τ = insertNth (rev j) (τ (rev j)) (removeNth (rev j) τ)`.
    have hcomp1 : τ
        = Fin.insertNth (Fin.rev j) (τ (Fin.rev j)) (Fin.removeNth (Fin.rev j) τ) :=
      (Fin.insertNth_self_removeNth (Fin.rev j) τ).symm
    -- Second component: `removeNth j (τ∘rev) = (removeNth (rev j) τ)∘rev`.
    have hcomp2 : Fin.removeNth j (fun l => τ (Fin.rev l))
        = (fun l => (Fin.removeNth (Fin.rev j) τ) (Fin.rev l)) := by
      have h1 : (fun l => τ (Fin.rev l))
          = Fin.insertNth j (τ (Fin.rev j))
              (fun l => (Fin.removeNth (Fin.rev j) τ) (Fin.rev l)) := by
        have h := Fin.insertNth_comp_rev (Fin.rev j) (τ (Fin.rev j))
          (Fin.removeNth (Fin.rev j) τ)
        rw [Fin.insertNth_self_removeNth, Fin.rev_rev] at h
        exact h
      rw [h1, Fin.removeNth_insertNth]
    have hslot2 :
        (fun x => Fin.append (Fin.removeNth j (fun l => τ (Fin.rev l))) c
            (finCongr (by omega : (Q' + 1) + (P + 1) = Q' + (P + 2)) x))
          = (fun x => Fin.append (fun l => (Fin.removeNth (Fin.rev j) τ) (Fin.rev l)) c
              (finCongr (by omega : (Q' + 1) + (P + 1) = Q' + (P + 2)) x)) := by
      rw [hcomp2]
    have hjle : (↑j : ℕ) ≤ Q' := Nat.lt_succ_iff.mp j.isLt
    have hrev : (↑(Fin.rev j) : ℕ) = Q' - ↑j := by simp [Fin.val_rev]
    -- Sign: `(-1)^j = -((-1)^{Q'+1}·(-1)^{Q'-j})`, exponents differ by an odd amount.
    have hval : r * (-1 : k) ^ (↑j : ℕ)
        = -((-1 : k) ^ (Q' + 1) * (r * (-1) ^ (↑(Fin.rev j) : ℕ))) := by
      rw [hrev]
      have hneg : ∀ n : ℕ, -((-1 : k) ^ n) = (-1) ^ (n + 1) := fun n => by
        rw [pow_succ]; ring
      have hbase : (-1 : k) ^ (↑j : ℕ)
          = -((-1 : k) ^ (Q' + 1) * (-1) ^ (Q' - ↑j)) := by
        rw [← pow_add, hneg,
          neg_one_pow_eq_pow_mod_two (n := ↑j),
          neg_one_pow_eq_pow_mod_two (n := Q' + 1 + (Q' - ↑j) + 1)]
        congr 1
        omega
      rw [hbase]; ring
    rw [← Finsupp.single_neg, hval]
    congr 1
    exact Prod.ext hcomp1 hslot2

omit [Group H] [DecidableEq H] in
/-- **Interior mixed chain τ-sum cancellation, negative first factor**
(`cup:tate`, `p ≤ -2`).

The standalone `Finsupp` identity `LHS = term1 + ε • term2` matching the LHS
normal form (`phiMinusPlus_comp_d_termIso_inv_single`) against the two RHS family
normal forms (`phiMinusPlus_comp_dTensorOne`/`phiMinusPlus_comp_oneTensorD`), over
the permutation module `k[(Fin (Q' + 1) → H) × (Fin ((Q' + 1) + (P + 1)) → H)]`.

The outer sign is supplied as `ε` with `hε : ε = (-1)^{Q'+1}` (the assembler
`diagonalφ_minusPlus_interior_awSum` instantiates `ε := Int.negOnePow p` cast and
discharges `hε` via `Q'+1 = (-p).toNat`, so `(-1)^p = (-1)^{Q'+1}`).

This is the mirror of `groupCohomology.mixedTauCancel`: the two tensor slots are swapped
and the big-block `append` argument order is reversed (reversed-`τ` block first,
`c`/face block second).

blueprint.tex `cup:tate` (proof, mixed degree formula, `p ≤ -2` interior AW
cancellation, negative first factor). -/
theorem mixedTauCancelMinusPlus (P Q' : ℕ) (c : Fin (P + 2) → H) (r ε : k)
    (hε : ε = (-1 : k) ^ (Q' + 1)) :
    (∑ i : Fin (P + 2), ∑ τ : Fin (Q' + 1) → H,
        Finsupp.single
          ( τ, Fin.append (fun l => τ (Fin.rev l)) (c ∘ i.succAbove) )
          (r * (-1 : k) ^ (i : ℕ)))
      = (∑ τ' : Fin Q' → H, ∑ P' : Fin (Q' + 1), ∑ σ : H,
          Finsupp.single
            ( Fin.insertNth P' σ τ',
              (fun x => Fin.append (fun l => τ' (Fin.rev l)) c
                (finCongr (by omega : (Q' + 1) + (P + 1) = Q' + (P + 2)) x)) )
            (r * (-1 : k) ^ (P' : ℕ)))
        + ε • (∑ τ : Fin (Q' + 1) → H, ∑ i' : Fin ((Q' + 1) + (P + 1) + 1),
            Finsupp.single
              ( τ,
                (fun x => Fin.append (fun l => τ (Fin.rev l)) c
                  (finCongr (by omega : (Q' + 1) + (P + 1) + 1 = (Q' + 1) + (P + 2)) x))
                  ∘ i'.succAbove )
              (r * (-1 : k) ^ (i' : ℕ))) := by
  subst hε
  rw [mixedTauCancelMinusPlus_split P Q' c r, mixedTauCancelMinusPlus_bij P Q' c r]
  -- `(-1)^{Q'+1} • ((-1)^{Q'+1} • LHS) = LHS` and
  -- `(-1)^{Q'+1} • (-((-1)^{Q'+1} • term1)) = -term1`.
  have hsq : ((-1 : k) ^ (Q' + 1)) * ((-1 : k) ^ (Q' + 1)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  simp only [smul_add, smul_neg, smul_smul, hsq, one_smul]
  abel

omit [Group H] [DecidableEq H] in
/-- **Free-module `faceSum` identity underlying the `p ≤ -2` interior `minusPlus`
branch** (`cup:tate`).

The pure free-permutation-module `Finsupp` tensor identity that the `p ≤ -2`
interior `diagonalφ_minusPlus_interior_faceSum` reduces to once the
`termIso`/`ofMulActionTensorIso` transport has been stripped (that stripping is
the sibling child `cup-12-1-2-5-3-3-1-2-1-3`).  It lives in the free module
`k[(Fin (N + 2) → H) × (Fin ((N + 2) + (P + 1)) → H)]` (i.e. `Rep.ofMulAction`
bases, no `X.X`/`termIso` wrappers), and its three families are exactly the
images of the three composite-lemma outputs
(`phiMinusPlus_comp_d_termIso_inv_single`,
`phiMinusPlus_comp_dTensorOne_termIso_inv_single`,
`phiMinusPlus_comp_oneTensorD_interior_termIso_inv_single` in
`CFT/Cup/Diagonal.lean`) under `(termIso (-(N+2)) ⊗ termIso (P+N+2)).hom` followed
by `ofMulActionTensorIso.hom` (writing `faceDrop i c = c ∘ i.succAbove`).

Proved by reindexing onto `mixedTauCancelMinusPlus P (N + 1) c 1 ε hε` (with
`Q' = N + 1`, so `Q' + 1 = N + 2`): the LHS is that lemma's LHS with the sign
pulled outside each `∑τ` (`Finset.smul_sum` + `Finsupp.smul_single`), and the two
RHS families are that lemma's families with the redundant `1 *` coefficient
removed (`one_mul`).

blueprint.tex `cup:tate` (proof, mixed degree formula, `p ≤ -2` interior AW
residual, free module). -/
theorem diagonalφ_minusPlus_interior_faceSum_free (P N : ℕ) (c : Fin (P + 2) → H)
    (ε : k) (hε : ε = (-1 : k) ^ (N + 2)) :
    (∑ i : Fin (P + 2), (-1 : k) ^ (i : ℕ) •
        ∑ τ : Fin (N + 2) → H,
          Finsupp.single
            ( τ, Fin.append (fun l => τ (Fin.rev l)) (faceDrop (H := H) i c) )
            (1 : k))
      = (∑ τ' : Fin (N + 1) → H, ∑ P' : Fin (N + 2), ∑ σ : H,
          Finsupp.single
            ( Fin.insertNth P' σ τ',
              (fun x => Fin.append (fun l => τ' (Fin.rev l)) c
                (finCongr (by omega : (N + 1 + 1) + (P + 1) = (N + 1) + (P + 2)) x)) )
            ((-1 : k) ^ (P' : ℕ)))
        + ε • (∑ τ : Fin (N + 2) → H, ∑ i' : Fin ((N + 1 + 1) + (P + 1) + 1),
            Finsupp.single
              ( τ,
                (fun x => Fin.append (fun l => τ (Fin.rev l)) c
                  (finCongr (by omega : (N + 1 + 1) + (P + 1) + 1 = (N + 1 + 1) + (P + 2)) x))
                  ∘ i'.succAbove )
              ((-1 : k) ^ (i' : ℕ))) := by
  have key := mixedTauCancelMinusPlus (k := k) (H := H) P (N + 1) c 1 ε (by rw [hε])
  -- LHS: pull the sign outside each `∑ τ` and drop the `1 *` on the coefficient.
  have hL :
      (∑ i : Fin (P + 2), (-1 : k) ^ (i : ℕ) •
          ∑ τ : Fin (N + 2) → H,
            Finsupp.single
              ( τ, Fin.append (fun l => τ (Fin.rev l)) (faceDrop (H := H) i c) )
              (1 : k))
        = (∑ i : Fin (P + 2), ∑ τ : Fin (N + 1 + 1) → H,
            Finsupp.single
              ( τ, Fin.append (fun l => τ (Fin.rev l)) (c ∘ i.succAbove) )
              (1 * (-1 : k) ^ (i : ℕ))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one, one_mul]
    rfl
  rw [hL, key]
  -- The two RHS families match after dropping the redundant `1 *`.
  refine congr_arg₂ (· + ·) ?_ (congr_arg _ ?_)
  · refine Finset.sum_congr rfl fun τ' _ => Finset.sum_congr rfl fun P' _ =>
      Finset.sum_congr rfl fun σ _ => ?_
    rw [one_mul]
  · refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun i' _ => ?_
    rw [one_mul]

end groupCohomology
