/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic

/-!
# `Fin.contractNth` interaction with `Fin.append` (block + seam)

Reusable, purely combinatorial `Fin` identities describing how
`Fin.contractNth` — the "merge two adjacent coordinates" operation used by the
inhomogeneous group-cohomology differential — interacts with `Fin.append`.
These are needed to expand the differential of a cup cochain built by
`Fin.append` (blueprint.tex `\label{cup:tate-explicit}`, Prop. 2.14, `p ≤ -2`).

Mathlib has the pointwise lemmas `Fin.contractNth_apply_of_lt/eq/gt/ne` and
`Fin.comp_contractNth` (`Mathlib/Data/Fin/Tuple/Basic.lean`) but **no**
`contractNth`/`append` interaction lemmas, so they are built here.  Natural home:
alongside the `contractNth`/`Fin.cons` helpers in `TateCohomology`
(`CFT/Foundations/Corestriction.lean`).

Throughout, `b : Fin j → α`, `g : Fin (m + 1) → α`, so
`Fin.append b g : Fin (j + (m + 1)) → α`, and note the definitional equality
`j + (m + 1) = (j + m) + 1` (so `Fin.contractNth` at a `Fin (j + m + 1)` position
lands in `Fin (j + m)`).  A `g`-block contraction position `p : Fin m` enters as
`Fin.castSucc p : Fin (m + 1)`; the three cases for the contraction position are:

* **right block** (strictly inside `g`): `contractNth_append_right`;
* **left block** (strictly inside `b`, needs `j = j' + 1`):
  `contractNth_append_left`;
* **seam** at position `j - 1` (merges last `b`-entry with first `g`-entry, needs
  `j = j' + 1`): `contractNth_append_seam`.

All are exact identities, no added hypotheses, no sorrys.
-/

@[expose] public section

namespace TateCohomology

variable {α : Type*}

/-! ### Value-based evaluation of `Fin.append`

Two convenience lemmas evaluating `Fin.append b g` at an index according to
whether its numeric value falls in the left (`b`) or right (`g`) block.  These
sidestep repeated `castAdd`/`natAdd` reindexing in the block/seam proofs. -/

/-- `Fin.append b g` on the left block, addressed by numeric value. -/
theorem append_apply_of_lt {j m : ℕ} (b : Fin j → α) (g : Fin m → α)
    (i : Fin (j + m)) (h : (i : ℕ) < j) :
    Fin.append b g i = b ⟨i, h⟩ := by
  conv_lhs => rw [show i = Fin.castAdd m (⟨i, h⟩ : Fin j) from by ext; simp]
  rw [Fin.append_left]

/-- `Fin.append b g` on the right block, addressed by numeric value. -/
theorem append_apply_of_ge {j m : ℕ} (b : Fin j → α) (g : Fin m → α)
    (i : Fin (j + m)) (h : j ≤ (i : ℕ)) :
    Fin.append b g i = g ⟨(i : ℕ) - j, by omega⟩ := by
  conv_lhs => rw [show i = Fin.natAdd j (⟨(i : ℕ) - j, by omega⟩ : Fin m) from by
    ext; simp only [Fin.val_natAdd]; omega]
  rw [Fin.append_right]

/-! ### Right-block contraction -/

-- blueprint.tex cup:tate-explicit (Prop. 2.14): differential of an appended cup cochain
/-- **Right-block contraction.** For a contraction position lying strictly inside
the `g`-block (position numeric value `j + p` with `p : Fin m`), contracting
`Fin.append b g` equals appending `b` to the contracted `g`. -/
theorem contractNth_append_right {j m : ℕ} (op : α → α → α)
    (b : Fin j → α) (g : Fin (m + 1) → α) (p : Fin m) :
    Fin.contractNth (Fin.natAdd j (Fin.castSucc p) : Fin (j + (m + 1))) op
        (Fin.append b g : Fin (j + (m + 1)) → α)
      = (Fin.append b (Fin.contractNth (Fin.castSucc p) op g) : Fin (j + m) → α) := by
  funext k
  refine Fin.addCases (fun a => ?_) (fun q => ?_) k
  · -- left block: `k = castAdd m a`, value `a < j`
    have hpos : ((Fin.castAdd m a : Fin (j + m)) : ℕ)
        < ((Fin.natAdd j (Fin.castSucc p) : Fin (j + (m + 1))) : ℕ) := by
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc]; omega
    rw [Fin.contractNth_apply_of_lt _ _ _ _ hpos, Fin.append_left]
    rw [show Fin.castSucc (Fin.castAdd m a) = Fin.castAdd (m + 1) a from by ext; simp,
      Fin.append_left]
  · -- right block: `k = natAdd j q`, value `j + q`
    rw [Fin.append_right]
    rcases lt_trichotomy (q : ℕ) (p : ℕ) with h | h | h
    · have hlt : ((Fin.natAdd j q : Fin (j + m)) : ℕ)
          < ((Fin.natAdd j (Fin.castSucc p) : Fin (j + (m + 1))) : ℕ) := by
        simp only [Fin.val_natAdd, Fin.val_castSucc]; omega
      rw [Fin.contractNth_apply_of_lt _ _ _ _ hlt,
        Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h),
        show Fin.castSucc (Fin.natAdd j q) = Fin.natAdd j (Fin.castSucc q) from by ext; simp,
        Fin.append_right]
    · have heq : ((Fin.natAdd j q : Fin (j + m)) : ℕ)
          = ((Fin.natAdd j (Fin.castSucc p) : Fin (j + (m + 1))) : ℕ) := by
        simp only [Fin.val_natAdd, Fin.val_castSucc]; omega
      rw [Fin.contractNth_apply_of_eq _ _ _ _ heq,
        Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using h),
        show Fin.castSucc (Fin.natAdd j q) = Fin.natAdd j (Fin.castSucc q) from by ext; simp,
        show (Fin.natAdd j q).succ = Fin.natAdd j q.succ from by
          ext; simp only [Fin.val_succ, Fin.val_natAdd]; omega,
        Fin.append_right, Fin.append_right]
    · have hgt : ((Fin.natAdd j (Fin.castSucc p) : Fin (j + (m + 1))) : ℕ)
          < ((Fin.natAdd j q : Fin (j + m)) : ℕ) := by
        simp only [Fin.val_natAdd, Fin.val_castSucc]; omega
      rw [Fin.contractNth_apply_of_gt _ _ _ _ hgt,
        Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h),
        show (Fin.natAdd j q).succ = Fin.natAdd j q.succ from by
          ext; simp only [Fin.val_succ, Fin.val_natAdd]; omega,
        Fin.append_right]

-- blueprint.tex cup:tate-explicit (Prop. 2.14): differential of an appended cup cochain
/-- **Right-block contraction, unified over all positions.** The general-`k`
version of `contractNth_append_right`: for *any* contraction position lying in the
`g`-block (position numeric value `j + k` with `k : Fin (m + 1)`, including the
last position `k = Fin.last m`), contracting `Fin.append b g` equals appending `b`
to the contracted `g`.  Unlike `contractNth_append_right` (which is stated only for
`Fin.castSucc p` and therefore stops short of the final `g`-position), this covers
the drop-last case needed to match the last alternating face of the differential.
No `Fin.cast` is required: `j + (m + 1) = (j + m) + 1`. -/
theorem contractNth_append_natAdd {j m : ℕ} (op : α → α → α)
    (b : Fin j → α) (g : Fin (m + 1) → α) (k : Fin (m + 1)) :
    Fin.contractNth (Fin.natAdd j k : Fin (j + (m + 1))) op
        (Fin.append b g : Fin (j + (m + 1)) → α)
      = (Fin.append b (Fin.contractNth k op g) : Fin (j + m) → α) := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun q => ?_) i
  · have hpos : ((Fin.castAdd m a : Fin (j + m)) : ℕ)
        < ((Fin.natAdd j k : Fin (j + (m + 1))) : ℕ) := by
      simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
    rw [Fin.contractNth_apply_of_lt _ _ _ _ hpos, Fin.append_left]
    rw [show Fin.castSucc (Fin.castAdd m a) = Fin.castAdd (m + 1) a from by ext; simp,
      Fin.append_left]
  · rw [Fin.append_right]
    rcases lt_trichotomy (q : ℕ) (k : ℕ) with h | h | h
    · have hlt : ((Fin.natAdd j q : Fin (j + m)) : ℕ)
          < ((Fin.natAdd j k : Fin (j + (m + 1))) : ℕ) := by
        simp only [Fin.val_natAdd]; omega
      rw [Fin.contractNth_apply_of_lt _ _ _ _ hlt,
        Fin.contractNth_apply_of_lt _ _ _ _ h,
        show Fin.castSucc (Fin.natAdd j q) = Fin.natAdd j (Fin.castSucc q) from by ext; simp,
        Fin.append_right]
    · have heq : ((Fin.natAdd j q : Fin (j + m)) : ℕ)
          = ((Fin.natAdd j k : Fin (j + (m + 1))) : ℕ) := by
        simp only [Fin.val_natAdd]; omega
      rw [Fin.contractNth_apply_of_eq _ _ _ _ heq,
        Fin.contractNth_apply_of_eq _ _ _ _ h,
        show Fin.castSucc (Fin.natAdd j q) = Fin.natAdd j (Fin.castSucc q) from by ext; simp,
        show (Fin.natAdd j q).succ = Fin.natAdd j q.succ from by
          ext; simp only [Fin.val_succ, Fin.val_natAdd]; omega,
        Fin.append_right, Fin.append_right]
    · have hgt : ((Fin.natAdd j k : Fin (j + (m + 1))) : ℕ)
          < ((Fin.natAdd j q : Fin (j + m)) : ℕ) := by
        simp only [Fin.val_natAdd]; omega
      rw [Fin.contractNth_apply_of_gt _ _ _ _ hgt,
        Fin.contractNth_apply_of_gt _ _ _ _ h,
        show (Fin.natAdd j q).succ = Fin.natAdd j q.succ from by
          ext; simp only [Fin.val_succ, Fin.val_natAdd]; omega,
        Fin.append_right]

/-! ### Left-block contraction -/

-- blueprint.tex cup:tate-explicit (Prop. 2.14): differential of an appended cup cochain
/-- **Left-block contraction.** For a contraction position strictly inside the
`b`-block (`j = j' + 1`, position numeric value `p < j'` with `p : Fin j'`),
contracting `Fin.append b g` equals appending the contracted `b` to `g`.

The output lives in `Fin ((j' + 1) + m)`; the right-hand side naturally lives in
`Fin (j' + (m + 1))`, so we reindex by `Fin.cast`. -/
theorem contractNth_append_left {j' m : ℕ} (op : α → α → α)
    (b : Fin (j' + 1) → α) (g : Fin (m + 1) → α) (p : Fin j') :
    Fin.contractNth (Fin.castAdd (m + 1) (Fin.castSucc p) : Fin ((j' + 1) + (m + 1))) op
        (Fin.append b g : Fin ((j' + 1) + (m + 1)) → α)
      = (Fin.append (Fin.contractNth (Fin.castSucc p) op b) g ∘
          Fin.cast (show (j' + 1) + m = j' + (m + 1) by omega) : Fin ((j' + 1) + m) → α) := by
  funext k
  have hk : (k : ℕ) < (j' + 1) + m := k.isLt
  rw [Function.comp_apply]
  rcases lt_trichotomy (k : ℕ) (p : ℕ) with h | h | h
  · -- left block, below `p`
    rw [Fin.contractNth_apply_of_lt _ _ _ _
        (by simp only [Fin.val_castAdd, Fin.val_castSucc]; omega),
      append_apply_of_lt _ _ _ (show ((Fin.castSucc k : Fin ((j' + 1) + (m + 1))) : ℕ) < j' + 1 by
        simp only [Fin.val_castSucc]; omega),
      append_apply_of_lt _ _ _ (show ((Fin.cast _ k : Fin (j' + (m + 1))) : ℕ) < j' by
        simp only [Fin.val_cast]; omega),
      Fin.contractNth_apply_of_lt _ _ _ _
        (by simp only [Fin.val_castSucc, Fin.val_cast]; omega)]
    congr 1
  · -- left block, at `p` (the merge, still inside `b`)
    rw [Fin.contractNth_apply_of_eq _ _ _ _
        (by simp only [Fin.val_castAdd, Fin.val_castSucc]; omega),
      append_apply_of_lt _ _ _ (show ((Fin.castSucc k : Fin ((j' + 1) + (m + 1))) : ℕ) < j' + 1 by
        simp only [Fin.val_castSucc]; omega),
      append_apply_of_lt _ _ _ (show ((k.succ : Fin ((j' + 1) + (m + 1))) : ℕ) < j' + 1 by
        simp only [Fin.val_succ]; omega),
      append_apply_of_lt _ _ _ (show ((Fin.cast _ k : Fin (j' + (m + 1))) : ℕ) < j' by
        simp only [Fin.val_cast]; omega),
      Fin.contractNth_apply_of_eq _ _ _ _
        (by simp only [Fin.val_castSucc, Fin.val_cast]; omega)]
    congr 1
  · -- to the right of `p`
    rw [Fin.contractNth_apply_of_gt _ _ _ _
        (by simp only [Fin.val_castAdd, Fin.val_castSucc]; omega)]
    by_cases hb : (k : ℕ) < j'
    · -- `k.succ` still in the `b`-block
      rw [append_apply_of_lt _ _ _ (show ((k.succ : Fin ((j' + 1) + (m + 1))) : ℕ) < j' + 1 by
          simp only [Fin.val_succ]; omega),
        append_apply_of_lt _ _ _ (show ((Fin.cast _ k : Fin (j' + (m + 1))) : ℕ) < j' by
          simp only [Fin.val_cast]; omega),
        Fin.contractNth_apply_of_gt _ _ _ _
          (by simp only [Fin.val_castSucc, Fin.val_cast]; omega)]
      congr 1
    · -- both indices land in the `g`-block
      rw [append_apply_of_ge _ _ _ (show j' + 1 ≤ ((k.succ : Fin ((j' + 1) + (m + 1))) : ℕ) by
          simp only [Fin.val_succ]; omega),
        append_apply_of_ge _ _ _ (show j' ≤ ((Fin.cast _ k : Fin (j' + (m + 1))) : ℕ) by
          simp only [Fin.val_cast]; omega)]
      congr 1; ext; simp only [Fin.val_succ, Fin.val_cast]; omega

/-! ### Seam contraction -/

-- blueprint.tex cup:tate-explicit (Prop. 2.14): differential of an appended cup cochain
/-- **Seam contraction.** Contracting at position `j - 1` (`j = j' + 1`, numeric
value `j'`) merges the last `b`-entry with the first `g`-entry.  The result is the
length-`(j' + (m + 1))` tuple whose first `j'` entries are `b ∘ castSucc`, whose
entry `j'` is `op (b (last j')) (g 0)`, and whose remaining entries are `g ∘ succ`.

The output lives in `Fin ((j' + 1) + m)`; the right-hand side lives in
`Fin (j' + (m + 1))`, so we reindex by `Fin.cast`. -/
theorem contractNth_append_seam {j' m : ℕ} (op : α → α → α)
    (b : Fin (j' + 1) → α) (g : Fin (m + 1) → α) :
    Fin.contractNth (Fin.castAdd (m + 1) (Fin.last j') : Fin ((j' + 1) + (m + 1))) op
        (Fin.append b g : Fin ((j' + 1) + (m + 1)) → α)
      = (Fin.append (b ∘ Fin.castSucc)
          (Fin.cons (op (b (Fin.last j')) (g 0)) (fun i => g i.succ))
        ∘ Fin.cast (show (j' + 1) + m = j' + (m + 1) by omega) : Fin ((j' + 1) + m) → α) := by
  funext k
  have hk : (k : ℕ) < (j' + 1) + m := k.isLt
  have hcast : (j' + 1) + m = j' + (m + 1) := by omega
  rw [Function.comp_apply]
  rcases lt_trichotomy (k : ℕ) j' with h | h | h
  · -- strictly inside `b`: below the last entry
    rw [Fin.contractNth_apply_of_lt _ _ _ _
        (by simp only [Fin.val_castAdd, Fin.val_last]; omega),
      append_apply_of_lt _ _ _ (show ((Fin.castSucc k : Fin ((j' + 1) + (m + 1))) : ℕ) < j' + 1 by
        simp only [Fin.val_castSucc]; omega),
      append_apply_of_lt _ _ _ (show ((Fin.cast _ k : Fin (j' + (m + 1))) : ℕ) < j' by
        simp only [Fin.val_cast]; omega)]
    simp only [Function.comp_apply]
    congr 1
  · -- the seam: merge `b (last j')` with `g 0`
    rw [Fin.contractNth_apply_of_eq _ _ _ _
        (by simp only [Fin.val_castAdd, Fin.val_last]; omega),
      append_apply_of_lt _ _ _ (show ((Fin.castSucc k : Fin ((j' + 1) + (m + 1))) : ℕ) < j' + 1 by
        simp only [Fin.val_castSucc]; omega),
      append_apply_of_ge _ _ _ (show j' + 1 ≤ ((k.succ : Fin ((j' + 1) + (m + 1))) : ℕ) by
        simp only [Fin.val_succ]; omega),
      append_apply_of_ge _ _ _ (show j' ≤ ((Fin.cast _ k : Fin (j' + (m + 1))) : ℕ) by
        simp only [Fin.val_cast]; omega)]
    rw [show (⟨((Fin.cast hcast k : Fin (j' + (m + 1))) : ℕ) - j',
          by simp only [Fin.val_cast]; omega⟩ : Fin (m + 1)) = 0 from by
        ext; simp only [Fin.val_cast, Fin.val_zero]; omega,
      Fin.cons_zero]
    congr 2
    · ext; simp only [Fin.val_castSucc, Fin.val_last]; omega
    · ext; simp only [Fin.val_succ, Fin.val_zero]; omega
  · -- strictly inside `g`
    rw [Fin.contractNth_apply_of_gt _ _ _ _
        (by simp only [Fin.val_castAdd, Fin.val_last]; omega),
      append_apply_of_ge _ _ _ (show j' + 1 ≤ ((k.succ : Fin ((j' + 1) + (m + 1))) : ℕ) by
        simp only [Fin.val_succ]; omega),
      append_apply_of_ge _ _ _ (show j' ≤ ((Fin.cast _ k : Fin (j' + (m + 1))) : ℕ) by
        simp only [Fin.val_cast]; omega)]
    rw [show (⟨((Fin.cast hcast k : Fin (j' + (m + 1))) : ℕ) - j',
          by simp only [Fin.val_cast]; omega⟩ : Fin (m + 1))
          = (⟨((Fin.cast hcast k : Fin (j' + (m + 1))) : ℕ)
              - j' - 1, by simp only [Fin.val_cast]; omega⟩ : Fin m).succ from by
        ext; simp only [Fin.val_cast, Fin.val_succ]; omega,
      Fin.cons_succ]
    congr 1; ext; simp only [Fin.val_succ, Fin.val_cast]; omega

end TateCohomology
