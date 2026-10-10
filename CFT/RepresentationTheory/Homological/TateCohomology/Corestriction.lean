/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual: see gate p15-finite-refactor-1-2-gate (2026-07-25).
module

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeOfGroup

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Foundations: corestriction `cor^H_G` — coset-representative datum

This module builds the technical substrate for corestriction
`cor^H_G : Hⁿ(H, A) → Hⁿ(G, A)` for an **open** (hence finite-index) subgroup
`H ⊆ G` and a `G`-module `A` (blueprint.tex `\label{foundations:cor}`, Def. around
line 762 and the following `remark` with the explicit cochain formula).

Mathlib has no corestriction: unlike restriction/inflation it is **not** a
`groupCohomology.map` (it runs in the "wrong" direction, transferring `H`-cochains
to `G`-cochains by summing over right cosets). The blueprint builds it via the
explicit coset cochain map that manifestly commutes with `∂`.

## This file

* the **coset-representative datum**: for a finite-index subgroup `H ⊆ G` we fix a
  transversal `corRep` of the right cosets `H \ G` (`Quotient (rightRel H)`),
  normalised so that the identity coset maps to `1` (`corRep_one`);
* the key membership lemma `corRep_mul_mem`: for every `σ : G` and every right
  coset `q`, the "cocycle correction" `corRep q * σ * corRep (q ·σ)⁻¹` genuinely
  lies in `H`. This is exactly the fact that makes the arguments
  `c̄ σ overline{cσ}⁻¹` of the blueprint cochain formula land in `H`.

## Decomposition of `foundations:cor`

The remaining deliverables of the parent (`foundations-8-3-1`) are split into
statements-first children building on this datum:

* `foundations-8-3-1-2` — the `k`-linear coset-transfer cochain maps
  `corCochain n : ((Fin n → H) → A) → ((Fin n → G) → A)` implementing the coset
  formula, bundled into `corCochainMap`, with the chain-map (`commutes with d`)
  condition as a `sorry`;
* `foundations-8-3-1-3` — the full Lean proof that `corCochainMap` commutes with
  the inhomogeneous differential (the substance of the coset transfer).

No placeholder cochain map is committed here: a weak stand-in would pollute the
downstream `cor`/degree-0-norm/transitivity consumers, so the real map is built on
this datum in the children.
-/

@[expose] public section

open CategoryTheory QuotientGroup

namespace TateCohomology

universe u

variable {G : Type u} [Group G]

/-! ## Right-coset transversal `H \ G` -/

-- blueprint.tex foundations:cor (Def., following remark: representatives `c̄`, `1̄ = 1`)
open Classical in
/-- A normalised transversal of the right cosets `H \ G` (`Quotient (rightRel H)`):
`corRep H q` is a chosen representative of the right coset `q`, and the identity
coset is sent to `1` (`corRep_one`). This realises the blueprint's family of
representatives `c̄` of `c ∈ H \ G` with `1̄ = 1`.

`corRep_spec` records that `corRep H q` genuinely represents `q`. -/
noncomputable def corRep (H : Subgroup G) (q : Quotient (QuotientGroup.rightRel H)) : G :=
  if q = Quotient.mk _ 1 then 1 else q.out

/-- `corRep H q` represents the right coset `q`. -/
theorem corRep_spec (H : Subgroup G) (q : Quotient (QuotientGroup.rightRel H)) :
    Quotient.mk _ (corRep H q) = q := by
  rw [corRep]
  split_ifs with h
  · exact h.symm
  · exact Quotient.out_eq q

/-- The identity coset `1̄` is represented by `1`. -/
-- blueprint.tex foundations:cor (following remark: `1̄ = 1`)
@[simp]
theorem corRep_one (H : Subgroup G) :
    corRep H (Quotient.mk _ 1) = 1 := by
  rw [corRep, ite_eq_left rfl]

/-- The blueprint "cocycle correction" `c̄ σ overline{cσ}⁻¹` genuinely lies in `H`:
for every `σ : G` and every right coset `q`, writing `q · σ` for the coset of
`corRep H q * σ`, the element `corRep H q * σ * (corRep H (q·σ))⁻¹` is in `H`.
This is what guarantees the arguments of the coset cochain formula lie in `H`. -/
-- blueprint.tex foundations:cor (remark: each entry `c̄ σ_i overline{cσ_i}⁻¹` lies in H)
theorem corRep_mul_mem (H : Subgroup G) (q : Quotient (QuotientGroup.rightRel H)) (σ : G) :
    corRep H q * σ * (corRep H (Quotient.mk _ (corRep H q * σ)))⁻¹ ∈ H := by
  have h := Quotient.exact (corRep_spec H (Quotient.mk _ (corRep H q * σ)))
  -- `h : corRep H (q·σ) ≈ corRep H q * σ`, i.e. `rightRel H` relates them
  exact QuotientGroup.rightRel_apply.mp h

/-! ## The coset-transfer cochain maps `corCochain` / `corCochainMap`

The blueprint states corestriction most cleanly on the **homogeneous** description
(functions on `(n+1)`-tuples, `H`-equivariant), by the fixed-representative formula
`(cor x)(σ₀,…,σₙ) = Σ_{c ∈ H\G} c̄⁻¹ · x(c̄ σ₀ overline{cσ₀}⁻¹, …, c̄ σₙ overline{cσₙ}⁻¹)`
(blueprint.tex `foundations:cor`, following remark).  Mathlib's group cohomology is
built on the **inhomogeneous** complex `groupCohomology.inhomogeneousCochains`
(functions `(Fin n → G) → A`), related to the homogeneous one by
`y(σ₁,…,σₙ) = x(1, σ₁, σ₁σ₂, …, σ₁⋯σₙ)`.

Translating the homogeneous fixed-representative formula through that dictionary
(see the computation below) turns the `i`-th `H`-argument into the **running-coset**
form `corRep qᵢ₋₁ * σᵢ * (corRep qᵢ)⁻¹`, where `q₀ = c` is the summation coset and
`qᵢ = qᵢ₋₁ · σᵢ` is the coset of `corRep qᵢ₋₁ * σᵢ`.  Indeed, with
`gᵢ = σ₁⋯σᵢ` (`g₀ = 1`) and `argᵢ = c̄ gᵢ overline{c gᵢ}⁻¹`, one has `arg₀ = 1`
and `argᵢ₋₁⁻¹ argᵢ = corRep qᵢ₋₁ * σᵢ * (corRep qᵢ)⁻¹`, so the homogeneous value
reduces to `c̄⁻¹ · y(running arguments)`.  In degree `1` (a single coordinate)
this coincides with the naive fixed-`c` reading `c̄ σ overline{cσ}⁻¹`; for `n ≥ 2`
the running form is the faithful one, and each entry still lies in `H` by
`corRep_mul_mem`.

We therefore build `corArgs` (the running-coset `H`-tuple), then the `k`-linear
`corCochain n`, then bundle them into the cochain-complex morphism
`corCochainMap`, leaving the commutation with the differential to
`foundations-8-3-1-3`. -/

open groupCohomology

variable {k : Type u} [CommRing k]

-- blueprint.tex foundations:cor (remark: running-coset arguments `corRep qᵢ₋₁ σᵢ (corRep qᵢ)⁻¹`)
/-- The tuple of `H`-elements at which the restricted `H`-cochain is evaluated in
the coset-transfer formula, for the summation coset `q` and inhomogeneous
arguments `σ : Fin n → G`.  Defined by recursion on `n`: the leading coset is
`q`, and passing one coordinate `σ 0` advances the running coset to
`Quotient.mk _ (corRep H q * σ 0)`.  Each entry lies in `H` by `corRep_mul_mem`. -/
noncomputable def corArgs (H : Subgroup G) :
    (n : ℕ) → Quotient (QuotientGroup.rightRel H) → (Fin n → G) → (Fin n → H)
  | 0, _, _ => Fin.elim0
  | (_ + 1), q, σ =>
      Fin.cons
        (⟨corRep H q * σ 0 * (corRep H (Quotient.mk _ (corRep H q * σ 0)))⁻¹,
          corRep_mul_mem H q (σ 0)⟩ : H)
        (corArgs H _ (Quotient.mk _ (corRep H q * σ 0)) (fun i => σ i.succ))

/-- Definitional unfolding of `corArgs` one step. -/
theorem corArgs_succ (H : Subgroup G) (n : ℕ)
    (q : Quotient (QuotientGroup.rightRel H)) (σ : Fin (n + 1) → G) :
    corArgs H (n + 1) q σ =
      Fin.cons
        (⟨corRep H q * σ 0 * (corRep H (Quotient.mk _ (corRep H q * σ 0)))⁻¹,
          corRep_mul_mem H q (σ 0)⟩ : H)
        (corArgs H n (Quotient.mk _ (corRep H q * σ 0)) (fun i => σ i.succ)) :=
  rfl

/-! ### `Fin.contractNth` interaction with `Fin.cons` -/

/-- Contracting the first two coordinates of a `Fin.cons`. -/
theorem contractNth_zero_cons {α : Type*} {m : ℕ} (op : α → α → α) (a : α)
    (t : Fin (m + 1) → α) :
    Fin.contractNth 0 op (Fin.cons a t) = Fin.cons (op a (t 0)) (Fin.tail t) := by
  funext k
  refine Fin.cases ?_ ?_ k
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp)]
    simp [Fin.castSucc_zero, Fin.cons_zero]
  · intro i
    rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp)]
    simp [Fin.cons_succ, Fin.tail]

/-- Contracting at a successor index commutes with `Fin.cons`. -/
theorem contractNth_succ_cons {α : Type*} {m : ℕ} (op : α → α → α) (a : α)
    (t : Fin (m + 1) → α) (j : Fin (m + 1)) :
    Fin.contractNth j.succ op (Fin.cons a t) = Fin.cons a (Fin.contractNth j op t) := by
  funext k
  refine Fin.cases ?_ ?_ k
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp)]
    simp [Fin.castSucc_zero, Fin.cons_zero]
  · intro i
    simp only [Fin.cons_succ]
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with h | h | h
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h),
        Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h)]
      simp [Fin.cons_succ]
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using h),
        Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using h)]
      simp [Fin.cons_succ]
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h),
        Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h)]
      simp [Fin.cons_succ]

/-- Contracting at a successor index, expressed via `Fin.cons` of the shifted tuple. -/
theorem contractNth_succ_shift {α : Type*} {m : ℕ} (op : α → α → α)
    (j : Fin (m + 1)) (σ : Fin (m + 2) → α) :
    Fin.contractNth j.succ op σ =
      Fin.cons (σ 0) (Fin.contractNth j op (fun i => σ i.succ)) := by
  conv_lhs => rw [← Fin.cons_self_tail σ]
  rw [contractNth_succ_cons]
  rfl

/-- **Pointwise form of the leading `contractNth`-face on a `Fin.cons`.**
A coordinatewise restatement of `contractNth_zero_cons`: contracting the first
two coordinates folds the head `a` into the `0`-th coordinate via `op` and leaves
the remaining coordinates untouched, i.e.
`Fin.contractNth 0 op (Fin.cons a t) k = if (k : ℕ) = 0 then op a (t k) else t k`.
Thin corollary of `contractNth_zero_cons`; kept here as the single source of the
general-`N` leading-face fold used by the seam telescope. -/
theorem contractNth_zero_cons_apply {α : Type*} {m : ℕ} (op : α → α → α) (a : α)
    (t : Fin m → α) (k : Fin m) :
    Fin.contractNth 0 op (Fin.cons a t) k
      = if (k : ℕ) = 0 then op a (t k) else t k := by
  cases m with
  | zero => exact k.elim0
  | succ m =>
    rw [contractNth_zero_cons]
    refine Fin.cases ?_ ?_ k
    · simp
    · intro i; simp [Fin.cons_succ, Fin.tail]

/-- **Degenerate (unit-head) leading `contractNth`-face folds to the identity
tuple.**  The `a = 1` case of `contractNth_zero_cons_apply`: the unit head merges
away (`1 * t 0 = t 0`), so the whole face collapses back to `t`, i.e.
`Fin.contractNth 0 (· * ·) (Fin.cons 1 t) = t`.  Thin corollary of
`contractNth_zero_cons_apply`. -/
theorem contractNth_zero_cons_one {M : Type*} [MulOneClass M] {m : ℕ}
    (t : Fin m → M) :
    Fin.contractNth 0 (· * ·) (Fin.cons (1 : M) t) = t := by
  funext k
  rw [contractNth_zero_cons_apply]
  split <;> simp

/-- **Leading `contractNth`-face lifted through `Fin.partialProd`.**  The cumulative
product of the leading (`a = 0`) `contractNth`-face of `Fin.cons h v` is the
left-`h`-twist of the *shifted* partial product of `v`:
`Fin.partialProd (Fin.contractNth 0 (· * ·) (Fin.cons h v)) =
  Fin.cons 1 (fun i => h * Fin.partialProd v i.succ)`.

The `0`-th cumulative product is empty (`= 1`); every later cumulative product
picks up the merged head `h * v 0` first (`Fin.partialProd_succ'` on the folded
tuple `Fin.cons (h * v 0) (Fin.tail v)` from `contractNth_zero_cons`), which by
`mul_assoc` equals `h *` the corresponding shifted partial product of `v`
(`Fin.partialProd_succ'` on `v`).  This is the on-route step of
`cup-homog-normalization-homotopy-1-3-1`: it converts the leading `contractNth`
drop-face that `w_partialProd_cocycle_faceSplit` produces on the P-side
(`T = Fin.cons h (Fin.append τ.rev ![g])`) into the explicit `B.ρ h`-twist of
`partialProd (Fin.append τ.rev ![g])`, the input `homog_rho_sum_insertNth`
absorbs into the `C.ρ g` seam coboundary. -/
theorem partialProd_contractNth_zero_cons {M : Type*} [Monoid M] {m : ℕ}
    (h : M) (v : Fin (m + 1) → M) :
    Fin.partialProd (Fin.contractNth 0 (· * ·) (Fin.cons h v))
      = Fin.cons 1 (fun i => h * Fin.partialProd v i.succ) := by
  rw [contractNth_zero_cons]
  funext l
  refine Fin.cases ?_ ?_ l
  · simp [Fin.partialProd_zero]
  · intro i
    rw [Fin.cons_succ, Fin.partialProd_succ', Fin.cons_zero, Fin.tail_cons,
      Fin.partialProd_succ', mul_assoc]

/-- Right multiplication descends to right cosets: reindexing by the chosen
representative. -/
theorem corRep_coset_mul (H : Subgroup G) (z y : G) :
    Quotient.mk (QuotientGroup.rightRel H) (z * y)
      = Quotient.mk _ (corRep H (Quotient.mk _ z) * y) := by
  refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
  have h : z * (corRep H (Quotient.mk _ z))⁻¹ ∈ H :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact (corRep_spec H (Quotient.mk _ z)))
  have hinv := H.inv_mem h
  convert hinv using 1
  group

/-- **The coset-transfer arguments commute with contraction.** For every
contraction index `j`, contracting the coset-transfer `H`-tuple
`corArgs H (n+1) q σ` equals the coset-transfer tuple of the contracted
`G`-tuple `Fin.contractNth j (·*·) σ`. This is the combinatorial heart of the
chain-map property for corestriction (blueprint.tex foundations:cor). -/
-- blueprint.tex foundations:cor (remark: the coset map "manifestly commutes with ∂")
theorem corArgs_contractNth (H : Subgroup G) :
    ∀ (n : ℕ) (q : Quotient (QuotientGroup.rightRel H)) (σ : Fin (n + 1) → G)
      (j : Fin (n + 1)),
      Fin.contractNth j (· * ·) (corArgs H (n + 1) q σ)
        = corArgs H n q (Fin.contractNth j (· * ·) σ) := by
  intro n
  induction n with
  | zero =>
      intro q σ j
      funext k; exact k.elim0
  | succ n ih =>
      intro q σ j
      refine Fin.cases ?_ ?_ j
      · -- `j = 0`: contract the two leading coordinates
        rw [corArgs_succ, contractNth_zero_cons]
        conv_rhs => rw [corArgs_succ]
        have hcoset :
            Quotient.mk (QuotientGroup.rightRel H)
                (corRep H (Quotient.mk _ (corRep H q * σ 0)) * σ 1)
              = Quotient.mk _ (corRep H q * (σ 0 * σ 1)) := by
          rw [← corRep_coset_mul, ← mul_assoc]
        have e0 : (Fin.contractNth (0 : Fin (n + 2)) (· * ·) σ) 0 = σ 0 * σ 1 := by
          rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp)]; simp [Fin.castSucc_zero]
        have et : (fun i => (Fin.contractNth (0 : Fin (n + 2)) (· * ·) σ) i.succ)
            = (fun i : Fin n => σ i.succ.succ) := by
          funext i
          rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp)]
        have ht0 : ((corArgs H (n + 1) (Quotient.mk _ (corRep H q * σ 0))
              (fun i => σ i.succ)) 0 : G)
            = corRep H (Quotient.mk _ (corRep H q * σ 0)) * σ 1 *
              (corRep H (Quotient.mk _
                (corRep H (Quotient.mk _ (corRep H q * σ 0)) * σ 1)))⁻¹ := by
          rw [corArgs_succ, Fin.cons_zero, Fin.succ_zero_eq_one]
        have htail : Fin.tail (corArgs H (n + 1) (Quotient.mk _ (corRep H q * σ 0))
              (fun i => σ i.succ))
            = corArgs H n (Quotient.mk _ (corRep H (Quotient.mk _ (corRep H q * σ 0)) * σ 1))
                (fun i : Fin n => σ i.succ.succ) := by
          rw [corArgs_succ, Fin.tail_cons, Fin.succ_zero_eq_one]
        refine congr_arg₂ Fin.cons ?_ ?_
        · -- heads agree (in `H`)
          apply Subtype.ext
          rw [Subgroup.coe_mul, ht0, e0]
          rw [hcoset]
          group
        · -- tails agree
          rw [htail, e0, et]
          exact congr_arg (fun c => corArgs H n c (fun i : Fin n => σ i.succ.succ)) hcoset
      · intro j'
        rw [corArgs_succ, contractNth_succ_cons,
          ih (Quotient.mk _ (corRep H q * σ 0)) (fun i => σ i.succ) j']
        rw [contractNth_succ_shift, corArgs_succ]
        refine congr_arg₂ Fin.cons ?_ ?_
        · simp [Fin.cons_zero]
        · simp [Fin.cons_zero, Fin.cons_succ]

/-! ### Prefix/suffix split of the running-coset argument tuple `corArgs`

The corestriction projection formula (blueprint `\label{cup:res-cor-inf}`(iv))
splits a length-`p+q` coset-transfer run into its first `p` and last `q`
coordinates.  We record the running coset reached after the first `p` coordinates
(`corAdvance`), the reindexing lemma `corArgs_cast`, the append/split identity
`corArgs_append` with its `Fin.castAdd`/`Fin.natAdd` corollaries, and the
telescoping product of the underlying `G`-elements of a run.  These are pure
combinatorial statements about `corArgs`/`corRep`, mirroring
`corArgs_contractNth`; downstream use is left to the projection-formula
assembly. -/

-- blueprint.tex foundations:cor (running coset after advancing through `p` coordinates)
/-- The right coset reached after passing the coset-transfer run started at coset
`c` through the first `p` inhomogeneous coordinates `σ` (the blueprint's `q_p^c`). -/
noncomputable def corAdvance (H : Subgroup G) :
    (p : ℕ) → Quotient (QuotientGroup.rightRel H) → (Fin p → G)
      → Quotient (QuotientGroup.rightRel H)
  | 0, c, _ => c
  | (p + 1), c, σ =>
      corAdvance H p (Quotient.mk _ (corRep H c * σ 0)) (fun i => σ i.succ)

@[simp]
theorem corAdvance_zero (H : Subgroup G) (c : Quotient (QuotientGroup.rightRel H))
    (σ : Fin 0 → G) : corAdvance H 0 c σ = c := rfl

/-- Definitional unfolding of `corAdvance` one step. -/
theorem corAdvance_succ (H : Subgroup G) (p : ℕ)
    (c : Quotient (QuotientGroup.rightRel H)) (σ : Fin (p + 1) → G) :
    corAdvance H (p + 1) c σ
      = corAdvance H p (Quotient.mk _ (corRep H c * σ 0)) (fun i => σ i.succ) := rfl

-- reindexing `corArgs` along an equality of lengths
/-- `corArgs` is natural in the length index: reindexing the argument tuple by a
`Fin.cast` reindexes the output tuple the same way. -/
theorem corArgs_cast (H : Subgroup G) {m n : ℕ} (h : m = n)
    (c : Quotient (QuotientGroup.rightRel H)) (σ : Fin n → G) :
    corArgs H m c (σ ∘ Fin.cast h) = corArgs H n c σ ∘ Fin.cast h := by
  subst h; rfl

-- blueprint.tex foundations:cor / cup:res-cor-inf(iv) (prefix/suffix split)
/-- **Append/split identity for `corArgs`.** A length-`p+q` coset-transfer run on a
concatenated argument tuple splits as the length-`p` run on the prefix followed by
the length-`q` run started at the advanced coset `corAdvance H p c σ`. -/
theorem corArgs_append (H : Subgroup G) (q : ℕ) (ρ : Fin q → G) :
    ∀ (p : ℕ) (c : Quotient (QuotientGroup.rightRel H)) (σ : Fin p → G),
      corArgs H (p + q) c (Fin.append σ ρ)
        = Fin.append (corArgs H p c σ) (corArgs H q (corAdvance H p c σ) ρ)
  | 0, c, σ => by
      rw [Fin.append_left_nil σ ρ rfl, corArgs_cast,
        Fin.append_left_nil (corArgs H 0 c σ) (corArgs H q (corAdvance H 0 c σ) ρ) rfl]
      rfl
  | (p + 1), c, σ => by
      have key : Fin.append σ ρ
          = Fin.cons (σ 0) (Fin.append (Fin.tail σ) ρ)
              ∘ Fin.cast (Nat.add_right_comm p 1 q) := by
        conv_lhs => rw [← Fin.cons_self_tail σ]
        rw [Fin.append_cons]
      rw [key, corArgs_cast, corArgs_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [corArgs_append H q ρ p]
      conv_rhs => rw [corArgs_succ, Fin.append_cons]
      rfl

-- blueprint.tex cup:res-cor-inf(iv) (prefix of a `p+q` coset run)
/-- The first `p` coordinates of a length-`p+q` coset-transfer run are exactly the
length-`p` run on the same starting coset. -/
theorem corArgs_castAdd (H : Subgroup G) (p q : ℕ)
    (c : Quotient (QuotientGroup.rightRel H)) (τ : Fin (p + q) → G) (i : Fin p) :
    corArgs H (p + q) c τ (Fin.castAdd q i)
      = corArgs H p c (fun j => τ (Fin.castAdd q j)) i := by
  conv_lhs => rw [← Fin.append_castAdd_natAdd (f := τ)]
  rw [corArgs_append, Fin.append_left]

-- blueprint.tex cup:res-cor-inf(iv) (suffix of a `p+q` coset run at the advanced coset)
/-- The last `q` coordinates of a length-`p+q` coset-transfer run form the length-`q`
run started at the advanced coset `q_p^c = corAdvance H p c (prefix)`. -/
theorem corArgs_natAdd (H : Subgroup G) (p q : ℕ)
    (c : Quotient (QuotientGroup.rightRel H)) (τ : Fin (p + q) → G) (i : Fin q) :
    corArgs H (p + q) c τ (Fin.natAdd p i)
      = corArgs H q (corAdvance H p c (fun j => τ (Fin.castAdd q j)))
          (fun j => τ (Fin.natAdd p j)) i := by
  conv_lhs => rw [← Fin.append_castAdd_natAdd (f := τ)]
  rw [corArgs_append, Fin.append_right]

-- blueprint.tex cup:res-cor-inf(iv) (telescoping product of the first-`p` H-entries)
/-- The underlying `G`-elements of a length-`p` coset-transfer run multiply, in
order, to `corRep H c · (σ 0 ⋯ σ (p-1)) · corRep H (corAdvance H p c σ)⁻¹`: the
inner representatives telescope. -/
theorem corArgs_prod (H : Subgroup G) :
    ∀ (p : ℕ) (c : Quotient (QuotientGroup.rightRel H)) (σ : Fin p → G),
      (List.ofFn fun i => ((corArgs H p c σ i : H) : G)).prod
        = corRep H c * (List.ofFn σ).prod * (corRep H (corAdvance H p c σ))⁻¹
  | 0, c, σ => by simp [corArgs]
  | (p + 1), c, σ => by
      rw [corArgs_succ, corAdvance_succ, List.ofFn_succ, List.prod_cons,
        List.ofFn_succ, List.prod_cons]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [corArgs_prod H p (Quotient.mk _ (corRep H c * σ 0)) (fun i => σ i.succ)]
      group

-- blueprint.tex cup:res-cor-inf(iv) (product of the first-`p` H-entries of a `p+q` run)
/-- The group-element product of the first `p` `H`-entries of a length-`p+q` run is
`corRep H c · (τ₀ ⋯ τ_{p-1}) · corRep H (q_p^c)⁻¹`, where `q_p^c` is the advanced
coset. -/
theorem corArgs_prefix_prod (H : Subgroup G) (p q : ℕ)
    (c : Quotient (QuotientGroup.rightRel H)) (τ : Fin (p + q) → G) :
    (List.ofFn fun i : Fin p => ((corArgs H (p + q) c τ (Fin.castAdd q i) : H) : G)).prod
      = corRep H c * (List.ofFn fun j : Fin p => τ (Fin.castAdd q j)).prod
          * (corRep H (corAdvance H p c (fun j => τ (Fin.castAdd q j))))⁻¹ := by
  simp only [corArgs_castAdd]
  exact corArgs_prod H p c _

section

variable (A : Rep k G) (H : Subgroup G) [Fintype (G ⧸ H)]

-- blueprint.tex foundations:cor (remark: `(cor y)(σ) = Σ_c c̄⁻¹ · y(running args)`)
/-- The coset-transfer cochain map in degree `n`: the `k`-linear map taking a
degree-`n` inhomogeneous cochain `y` of the restricted representation
`A ↓ H = Rep.res H.subtype A` to the degree-`n` inhomogeneous cochain of `A`
given by
`(corCochain y)(σ) = Σ_{c ∈ H\G} A.ρ (corRep H c)⁻¹ (y (corArgs H n c σ))`,
the sum ranging over the finite right-coset space `H \ G`
(`Quotient (rightRel H)`, finite since `[Fintype (G ⧸ H)]`).  This is the faithful
inhomogeneous realisation of the blueprint coset formula (`foundations:cor`). -/
noncomputable def corCochain (n : ℕ) :
    (inhomogeneousCochains (Rep.res H.subtype A)).X n ⟶ (inhomogeneousCochains A).X n :=
  ModuleCat.ofHom
    { toFun := fun y σ =>
        Finset.univ.sum fun q : Quotient (QuotientGroup.rightRel H) =>
          A.ρ (corRep H q)⁻¹ (y (corArgs H n q σ))
      map_add' := fun f g => by
        funext σ
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        funext σ
        simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }

@[simp]
theorem corCochain_hom_apply (n : ℕ)
    (y : (inhomogeneousCochains (Rep.res H.subtype A)).X n) (σ : Fin n → G) :
    (corCochain A H n).hom y σ
      = Finset.univ.sum fun q : Quotient (QuotientGroup.rightRel H) =>
          A.ρ (corRep H q)⁻¹ (y (corArgs H n q σ)) :=
  rfl

-- blueprint.tex foundations:cor (remark: `(cor y)(σ) = Σ_c c̄⁻¹ · y(c̄ σ overline{cσ}⁻¹)`)
/-- **Explicit inhomogeneous degree-1 formula** for corestriction on cochains.

Evaluating the coset-transfer cochain map in degree `1` recovers the blueprint's
explicit formula
`(cor y)(σ) = Σ_{c ∈ H\G} c̄⁻¹ · y(c̄ σ overline{cσ}⁻¹)`:
since there is a single coordinate, the running-coset argument tuple `corArgs H 1`
collapses to the constant `Fin 1`-tuple whose entry is
`c̄ σ overline{cσ}⁻¹ ∈ H` (`corRep_mul_mem`).  This is the degree-1 map that
underlies the transfer computation of `foundations:transfer`. -/
theorem corCochain_one_apply
    (y : (inhomogeneousCochains (Rep.res H.subtype A)).X 1) (σ : Fin 1 → G) :
    (corCochain A H 1).hom y σ
      = Finset.univ.sum fun q : Quotient (QuotientGroup.rightRel H) =>
          A.ρ (corRep H q)⁻¹
            (y (fun _ => ⟨corRep H q * σ 0 * (corRep H (Quotient.mk _ (corRep H q * σ 0)))⁻¹,
                corRep_mul_mem H q (σ 0)⟩)) := by
  rw [corCochain_hom_apply]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  congr 1
  apply congrArg
  funext i
  -- `corArgs H 1 q σ` is `Fin.cons _ Fin.elim0`, constant on the single index `i = 0`
  rw [Subsingleton.elim i 0, corArgs_succ, Fin.cons_zero]

-- blueprint.tex foundations:cor (remark: the coset map "manifestly commutes with ∂")
/-- The coset-transfer cochain maps `corCochain` bundled into a morphism of
cochain complexes
`inhomogeneousCochains (Rep.res H.subtype A) ⟶ inhomogeneousCochains A`.
The chain-map condition (commutation with the inhomogeneous differential) is the
substance of the blueprint proof, discharged here via the coset-reindexing
computation `corArgs_contractNth` together with the right-coset reindexing
bijection `q ↦ q · σ₀` (blueprint.tex foundations:cor, `foundations-8-3-1-3`). -/
noncomputable def corCochainMap :
    inhomogeneousCochains (Rep.res H.subtype A) ⟶ inhomogeneousCochains A where
  f n := corCochain A H n
  comm' i j hij := by
    subst hij
    ext y σ
    simp only [CochainComplex.of.d, dite_true, eqToHom_refl, Category.comp_id,
      ModuleCat.hom_comp, LinearMap.comp_apply, inhomogeneousCochains.d_hom_apply,
      corCochain, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk,
      MonoidHom.coe_comp, Function.comp_apply]
    simp only [corArgs_contractNth H, map_add, map_sum, map_smul, Finset.sum_add_distrib]
    -- reindexing bijection on right cosets: `q ↦ q · σ 0`
    let e : Quotient (QuotientGroup.rightRel H) ≃ Quotient (QuotientGroup.rightRel H) :=
      { toFun := fun p => Quotient.mk _ (corRep H p * σ 0)
        invFun := fun p => Quotient.mk _ (corRep H p * (σ 0)⁻¹)
        left_inv := fun p => by
          dsimp only
          rw [← corRep_coset_mul, mul_assoc, mul_inv_cancel, mul_one]
          exact corRep_spec H p
        right_inv := fun p => by
          dsimp only
          rw [← corRep_coset_mul, mul_assoc, inv_mul_cancel, mul_one]
          exact corRep_spec H p }
    refine congr_arg₂ (· + ·) ?_ ?_
    · -- leading term: reindex the coset sum by `e`
      have key : ∀ x : Quotient (QuotientGroup.rightRel H),
          (A.ρ (corRep H x)⁻¹)
              ((A.ρ (H.subtype (corArgs H (i + 1) x σ 0)))
                (y fun i_1 => corArgs H (i + 1) x σ i_1.succ))
            = (A.ρ (σ 0)) ((A.ρ (corRep H (Quotient.mk _ (corRep H x * σ 0)))⁻¹)
                (y (corArgs H i (Quotient.mk _ (corRep H x * σ 0))
                  (fun i_1 => σ i_1.succ)))) := by
        intro x
        have htail : (fun i_1 => corArgs H (i + 1) x σ i_1.succ)
            = corArgs H i (Quotient.mk _ (corRep H x * σ 0)) (fun i_1 => σ i_1.succ) := by
          funext i_1; rw [corArgs_succ]; simp [Fin.cons_succ]
        have hz : (H.subtype (corArgs H (i + 1) x σ 0) : G)
            = corRep H x * σ 0 * (corRep H (Quotient.mk _ (corRep H x * σ 0)))⁻¹ := by
          rw [corArgs_succ]; simp [Fin.cons_zero]
        rw [htail, hz, ← Module.End.mul_apply, ← map_mul,
          show (corRep H x)⁻¹ * (corRep H x * σ 0 * (corRep H (Quotient.mk _ (corRep H x * σ 0)))⁻¹)
              = σ 0 * (corRep H (Quotient.mk _ (corRep H x * σ 0)))⁻¹ by group,
          map_mul, Module.End.mul_apply]
      rw [Finset.sum_congr rfl (fun x _ => key x)]
      exact (Fintype.sum_equiv e
        (fun x => (A.ρ (σ 0)) ((A.ρ (corRep H (e x))⁻¹)
          (y (corArgs H i (e x) (fun i_1 => σ i_1.succ)))))
        (fun p => (A.ρ (σ 0)) ((A.ρ (corRep H p)⁻¹)
          (y (corArgs H i p (fun i_1 => σ i_1.succ)))))
        (fun x => rfl)).symm
    · -- coboundary sum: swap the coset sum with the contraction sum
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.smul_sum]

-- Transparent wrapper: a `HomologicalComplex.Hom` whose only datum is the known
-- degreewise family `corCochain A H n` (the `comm'` field is a proof).
attribute [implicit_reducible] corCochainMap

-- blueprint.tex foundations:change-compat (Prop. 1.20) — naturality of the coset
-- transfer cochain map `corCochainMap` in the coefficient module `A`.
/-- **Naturality of `corCochainMap` in the module.** A morphism `φ : A ⟶ A'` of
`G`-modules commutes with the coset-transfer cochain maps:
`cochainsMap (id H) (φ|_H) ≫ corCochainMap A' H = corCochainMap A H ≫ cochainsMap (id G) φ`.
Termwise this is the `G`-equivariance of `φ` (`hom_comm_apply`): `φ` intertwines
`A.ρ (corRep q)⁻¹` and `A'.ρ (corRep q)⁻¹`. This is the cochain-level naturality
underlying the naturality of `cor` on cohomology and the compatibility of `cor`
with the connecting map `δ`. -/
theorem corCochainMap_naturality {A A' : Rep k G} (φ : A ⟶ A') (H : Subgroup G)
    [Fintype (G ⧸ H)] :
    cochainsMap (MonoidHom.id H) ((Rep.resFunctor H.subtype).map φ) ≫ corCochainMap A' H
      = corCochainMap A H ≫ cochainsMap (MonoidHom.id G) φ := by
  ext n : 1
  apply ModuleCat.hom_ext
  ext y σ
  change (corCochain A' H n).hom (fun τ => φ.hom (y τ)) σ
    = φ.hom ((corCochain A H n).hom y σ)
  rw [corCochain_hom_apply, corCochain_hom_apply, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact (Rep.hom_comm_apply φ (corRep H q)⁻¹ _).symm

end

/-! ## The corestriction map on cohomology and its degree-0 identification

With the cochain-complex morphism `corCochainMap` in hand, corestriction on
cohomology is simply the induced `homologyMap`.  In degree `0` it is the norm
`N_{G/H} : Aᴴ → Aᴳ`, `a ↦ Σ_{c ∈ H\G} c̄⁻¹ · a` (blueprint.tex
`foundations:cor`). -/

section

variable (A : Rep k G) (H : Subgroup G) [Fintype (G ⧸ H)]

-- blueprint.tex foundations:cor (Def.: `cor^H_G : Hⁿ(H,A) → Hⁿ(G,A)`)
/-- **Corestriction** `cor^H_G : Hⁿ(H, A) → Hⁿ(G, A)` for an open (finite-index)
subgroup `H ⊆ G` and a `G`-module `A`.  Since `groupCohomology B n` is by
definition `(inhomogeneousCochains B).homology n`, we realise it as the
`homologyMap` of the coset-transfer cochain-complex morphism `corCochainMap`
(foundations-8-3-1, foundations-8-3-1-2).  The domain
`groupCohomology (Rep.res H.subtype A) n` is `Hⁿ(H, A)` (cohomology of the
restricted representation `A ↓ H`). -/
noncomputable def cor (n : ℕ) :
    groupCohomology (Rep.res H.subtype A) n ⟶ groupCohomology A n :=
  HomologicalComplex.homologyMap (corCochainMap A H) n

-- Transparent wrapper: `homologyMap` of the known cochain map `corCochainMap`.
attribute [implicit_reducible] cor

-- blueprint.tex foundations:cor ("Build" remark: agreement of the two descriptions)
/-
Agreement (blueprint `foundations:cor`, "Build" remark).  The explicit coset
cochain map `corCochainMap` used to define `cor` and the norm-on-standard-
resolution / acyclic-resolution description (`foundations:acyclic-resolution`,
`CFT/Foundations/AcyclicResolution.lean`, dimension-shift machinery in
`CFT/Foundations/DimensionShift.lean`) agree: both are morphisms of δ-functors
equal to `N_{G/H}` in degree `0`, hence equal in all degrees by dimension
shifting.  Stating this faithfully requires first regarding the standard
resolution `X^•(G, A)` as an `AcyclicResolution` of the `H`-module `A` and
building the `N_{G/H}`-induced map on its fixed-point complex; that prerequisite
theory is not yet available, so per the faithfulness policy no placeholder
agreement statement is committed here.  The prerequisite theory + statement +
proof are decomposed into the children of `foundations-8-3-4-1`:
`foundations-8-3-4-1-1` (standard resolution as an `AcyclicResolution` of the
`H`-module `A` plus the `N_{G/H}`-induced map on its fixed-point complex),
`foundations-8-3-4-1-2` (the agreement statement), and `foundations-8-3-4-1-3`
(the dimension-shift proof).
-/

-- blueprint.tex foundations:cor (In degree 0 it is the norm `N_{G/H}`.)
/-- The underlying **norm endomorphism** `a ↦ Σ_{c ∈ H\G} A.ρ (c̄)⁻¹ a` on the
ambient module of `A`, summing over a transversal of the right cosets `H \ G`.
Restricted to the `H`-invariants `Aᴴ` its image lands in the `G`-invariants `Aᴳ`
(`corNormRaw_mem_invariants`), giving the degree-0 norm `N_{G/H} : Aᴴ → Aᴳ`.

This is the degree-0 value of `corCochain` (there `corArgs H 0 q σ = Fin.elim0`,
so only the leading factor `A.ρ (corRep H q)⁻¹` survives). -/
noncomputable def corNormRaw : Module.End k A :=
  Finset.univ.sum fun q : Quotient (QuotientGroup.rightRel H) => A.ρ (corRep H q)⁻¹

-- Transparent wrapper: the finite sum `∑_{q} A.ρ (corRep H q)⁻¹` of known endomorphisms.
attribute [implicit_reducible] corNormRaw

-- blueprint.tex foundations:cor (`N_{G/H} C^H ⊆ C^G`)
/-- The norm of an `H`-invariant is `G`-invariant: `N_{G/H}(Aᴴ) ⊆ Aᴳ`. -/
theorem corNormRaw_mem_invariants (a : (Rep.res H.subtype A).ρ.invariants) :
    corNormRaw A H (a : A) ∈ A.ρ.invariants := by
  rw [Representation.mem_invariants]
  intro τ
  -- `H`-invariance of `a`, transported from the restricted representation to `A.ρ`.
  have hinv : ∀ h : G, h ∈ H → A.ρ h (a : A) = (a : A) := fun h hh => a.2 ⟨h, hh⟩
  -- The reindexing bijection of the right cosets `H \ G`: right multiplication by `τ⁻¹`.
  have hfwd : ∀ x y : G, (QuotientGroup.rightRel H) x y →
      (QuotientGroup.rightRel H) (x * τ⁻¹) (y * τ⁻¹) := by
    intro x y hxy
    rw [QuotientGroup.rightRel_apply] at hxy ⊢
    simpa [mul_assoc] using hxy
  have hbwd : ∀ x y : G, (QuotientGroup.rightRel H) x y →
      (QuotientGroup.rightRel H) (x * τ) (y * τ) := by
    intro x y hxy
    rw [QuotientGroup.rightRel_apply] at hxy ⊢
    simpa [mul_assoc] using hxy
  let e : Quotient (QuotientGroup.rightRel H) ≃ Quotient (QuotientGroup.rightRel H) :=
    { toFun := Quotient.map (· * τ⁻¹) hfwd
      invFun := Quotient.map (· * τ) hbwd
      left_inv := by
        rintro ⟨x⟩
        change Quotient.map (· * τ) hbwd (Quotient.map (· * τ⁻¹) hfwd (Quotient.mk _ x))
          = Quotient.mk _ x
        rw [Quotient.map_mk, Quotient.map_mk]
        congr 1
        group
      right_inv := by
        rintro ⟨x⟩
        change Quotient.map (· * τ⁻¹) hfwd (Quotient.map (· * τ) hbwd (Quotient.mk _ x))
          = Quotient.mk _ x
        rw [Quotient.map_mk, Quotient.map_mk]
        congr 1
        group }
  -- Expand the applied norm endomorphism and push `A.ρ τ` through the sum.
  simp only [corNormRaw, LinearMap.sum_apply, map_sum]
  -- Reindex the right-coset sum by `e` and cancel the coset-correction factor.
  refine Fintype.sum_equiv e _ _ (fun q => ?_)
  have heq2 : e q = Quotient.mk _ (corRep H q * τ⁻¹) := by
    rw [← congrArg e (corRep_spec H q)]
    change Quotient.map (· * τ⁻¹) hfwd (Quotient.mk _ (corRep H q)) = _
    rw [Quotient.map_mk]
  -- The correction `(c̄ σ) (c̄σ)⁻¹` lies in `H` (this is `corRep_mul_mem` for the reindex).
  have hrel : (corRep H q * τ⁻¹) * (corRep H (e q))⁻¹ ∈ H := by
    have hspec : (Quotient.mk (QuotientGroup.rightRel H) (corRep H (e q)))
        = Quotient.mk (QuotientGroup.rightRel H) (corRep H q * τ⁻¹) := by
      rw [corRep_spec, heq2]
    exact QuotientGroup.rightRel_apply.mp (Quotient.exact hspec)
  -- Pure group identity: `τ (c̄)⁻¹ = (c̄')⁻¹ · [(c̄ τ⁻¹)(c̄')⁻¹]⁻¹`.
  have heqg : τ * (corRep H q)⁻¹
      = (corRep H (e q))⁻¹ * ((corRep H q * τ⁻¹) * (corRep H (e q))⁻¹)⁻¹ := by group
  rw [← Module.End.mul_apply, ← map_mul, heqg, map_mul, Module.End.mul_apply,
    hinv _ (H.inv_mem hrel)]

-- blueprint.tex foundations:cor (In degree 0 it is the norm `N_{G/H} : Aᴴ → Aᴳ`.)
/-- The degree-0 **norm** `N_{G/H} : Aᴴ → Aᴳ`, `a ↦ Σ_{c ∈ H\G} c̄⁻¹ · a`,
as a `k`-linear map from the `H`-invariants to the `G`-invariants. -/
noncomputable def corNorm :
    (Rep.res H.subtype A).ρ.invariants →ₗ[k] A.ρ.invariants where
  toFun a := ⟨corNormRaw A H (a : A), corNormRaw_mem_invariants A H a⟩
  map_add' a b := by
    apply Subtype.ext
    simp only [Submodule.coe_add, map_add]
  map_smul' r a := by
    apply Subtype.ext
    simp only [SetLike.val_smul, map_smul, RingHom.id_apply]

/-- The underlying element of the degree-`0` norm `corNorm X H y` is `corNormRaw X H ↑y`. -/
theorem _root_.TateCohomology.corNorm_apply_coe (X : Rep k G) (H : Subgroup G)
    [Fintype (G ⧸ H)] (y : (Rep.res H.subtype X).ρ.invariants) :
    ((corNorm X H y : X.ρ.invariants) : X) = corNormRaw X H (y : X) := rfl

-- blueprint.tex foundations:cor (In degree 0 it is the norm `N_{G/H}`.)
/-- **Degree-0 corestriction is the norm.**  Transported through the identifications
`groupCohomology.H0Iso` of `H⁰(H, A)` with `Aᴴ` and of `H⁰(G, A)` with `Aᴳ`, the
corestriction map `cor H A 0` coincides with the norm `N_{G/H} : Aᴴ → Aᴳ`
(`corNorm`). -/
theorem cor_zero :
    (H0Iso (Rep.res H.subtype A)).inv ≫ cor A H 0 ≫ (H0Iso A).hom
      = ModuleCat.ofHom (corNorm A H) := by
  set B := Rep.res H.subtype A with hB
  -- Degree-0 identity at the level of *cochains*: `corCochain` transported through the
  -- evaluation isomorphisms `cochainsIso₀` is the raw norm endomorphism.  This uses
  -- `corArgs H 0 q σ = Fin.elim0`, so only the leading factor `A.ρ (corRep H q)⁻¹` survives.
  have cochainlvl : corCochain A H 0 ≫ (cochainsIso₀ A).hom
      = (cochainsIso₀ B).hom ≫ ModuleCat.ofHom (corNormRaw A H) := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun y => ?_
    have h0 : (corCochain A H 0).hom y default
        = ∑ q : Quotient (QuotientGroup.rightRel H), A.ρ (corRep H q)⁻¹ (y default) := by
      rw [corCochain_hom_apply]
      exact Finset.sum_congr rfl fun q _ =>
        congrArg _ (congrArg y (Subsingleton.elim _ _))
    simpa [cochainsIso₀, corNormRaw, LinearMap.sum_apply] using h0
  -- `cocyclesIso₀_hom_comp_f` restated with the plain inclusion `ofHom subtype`, whose
  -- codomain is definitionally `ModuleCat.of k A.V` (avoids `(shortComplexH0 _).X₂` mismatches).
  have hfA : (cocyclesIso₀ A).hom ≫ ModuleCat.ofHom A.ρ.invariants.subtype
      = iCocycles A 0 ≫ (cochainsIso₀ A).hom := by
    rw [← shortComplexH0_f]; exact cocyclesIso₀_hom_comp_f A
  have hfB : (cocyclesIso₀ B).hom ≫ ModuleCat.ofHom B.ρ.invariants.subtype
      = iCocycles B 0 ≫ (cochainsIso₀ B).hom := by
    rw [← shortComplexH0_f]; exact cocyclesIso₀_hom_comp_f B
  have hmono : Mono (ModuleCat.ofHom A.ρ.invariants.subtype) :=
    (ModuleCat.mono_iff_injective _).2 (Submodule.injective_subtype _)
  -- The norm-into-invariants map, followed by the inclusion `Aᴳ ↪ A`, is the raw norm
  -- endomorphism precomposed with the inclusion `Aᴴ ↪ A` (using `B.V = A.V`).
  have hnorm : ModuleCat.ofHom (corNorm A H) ≫ ModuleCat.ofHom A.ρ.invariants.subtype
      = ModuleCat.ofHom B.ρ.invariants.subtype ≫ ModuleCat.ofHom (corNormRaw A H) := by
    ext y
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      Submodule.coe_subtype]
    exact corNorm_apply_coe A H y
  -- Degree-0 identity at the level of *cocycles*, via the cocycle/invariants isomorphism.
  have cyc : HomologicalComplex.cyclesMap (corCochainMap A H) 0 ≫ (cocyclesIso₀ A).hom
      = (cocyclesIso₀ B).hom ≫ ModuleCat.ofHom (corNorm A H) := by
    have heq : (HomologicalComplex.cyclesMap (corCochainMap A H) 0 ≫ (cocyclesIso₀ A).hom)
          ≫ ModuleCat.ofHom A.ρ.invariants.subtype
        = ((cocyclesIso₀ B).hom ≫ ModuleCat.ofHom (corNorm A H))
          ≫ ModuleCat.ofHom A.ρ.invariants.subtype := by
      rw [Category.assoc, Category.assoc,
        hfA, hnorm, ← Category.assoc (cocyclesIso₀ B).hom,
        hfB, ← Category.assoc (HomologicalComplex.cyclesMap _ _),
        HomologicalComplex.cyclesMap_i, Category.assoc, Category.assoc]
      exact congrArg (fun m => iCocycles B 0 ≫ m) cochainlvl
    exact (cancel_mono (ModuleCat.ofHom A.ρ.invariants.subtype)).mp heq
  -- Transport `cyc` up to homology using naturality of `homologyπ` and `π_comp_H0Iso_hom`.
  have main : cor A H 0 ≫ (H0Iso A).hom
      = (H0Iso B).hom ≫ ModuleCat.ofHom (corNorm A H) := by
    have hnat : π B 0 ≫ cor A H 0
        = HomologicalComplex.cyclesMap (corCochainMap A H) 0 ≫ π A 0 :=
      HomologicalComplex.homologyπ_naturality (corCochainMap A H) 0
    have : Epi (π B 0) := inferInstanceAs (Epi ((inhomogeneousCochains B).homologyπ 0))
    apply (cancel_epi (π B 0)).1
    rw [← Category.assoc, hnat, Category.assoc, π_comp_H0Iso_hom,
      ← Category.assoc, π_comp_H0Iso_hom]
    exact cyc
  rw [main]
  simp

end

/-! ## Corestriction over the full subgroup `⊤ ⊆ G` is the identity

For the full subgroup `H = ⊤` the right-coset space `⊤ \ G` is a single (trivial)
coset, so the coset-transfer construction degenerates: `corRep ⊤ = 1`, the running
coset arguments `corArgs ⊤` are the identity tuple `σ ↦ (⟨σ i, _⟩)`, and the norm
over the single coset is the identity operator.  Hence corestriction from `⊤`
coincides with the canonical change-of-group map induced by the isomorphism
`Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G` (via `topEquiv.symm : G ≃* ⊤`).  This
is the "cor from a group to itself is the identity" lemma needed to collapse the
`cor` factor over `H.subgroupOf H = ⊤` in `dcTerm_self_normal`
(blueprint.tex `foundations:cor`). -/

section Top

open groupCohomology

-- blueprint.tex foundations:cor (⊤ \ G is a single coset)
/-- The right-coset space of the full subgroup `⊤ ⊆ G` is a subsingleton: every
element is related to every other under `rightRel ⊤` (their quotient is `∈ ⊤`). -/
instance : Subsingleton (Quotient (QuotientGroup.rightRel (⊤ : Subgroup G))) :=
  ⟨by
    rintro ⟨x⟩ ⟨y⟩
    exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (Subgroup.mem_top _))⟩

-- blueprint.tex foundations:cor (`corRep ⊤ = 1`)
/-- Every representative of the (unique) right coset of `⊤` is `1`. -/
theorem corRep_top (q : Quotient (QuotientGroup.rightRel (⊤ : Subgroup G))) :
    corRep (⊤ : Subgroup G) q = 1 := by
  rw [Subsingleton.elim q (Quotient.mk _ 1), corRep_one]

-- blueprint.tex foundations:cor (`corArgs ⊤` is the identity tuple)
/-- The running-coset arguments over `⊤` carry the coordinates through unchanged:
the underlying group element of `corArgs ⊤ m q σ i` is `σ i`.  (All `corRep ⊤`
factors are `1`, so each entry `corRep · σ i corRep⁻¹` collapses to `σ i`.) -/
theorem corArgs_top_coe :
    ∀ (m : ℕ) (q : Quotient (QuotientGroup.rightRel (⊤ : Subgroup G)))
      (σ : Fin m → G) (i : Fin m),
      ((corArgs (⊤ : Subgroup G) m q σ i : (⊤ : Subgroup G)) : G) = σ i := by
  intro m
  induction m with
  | zero => intro q σ i; exact i.elim0
  | succ m ih =>
      intro q σ i
      refine Fin.cases ?_ ?_ i
      · rw [corArgs_succ]
        simp only [Fin.cons_zero, Subgroup.coe_mk, corRep_top, one_mul, inv_one, mul_one]
      · intro j
        rw [corArgs_succ, Fin.cons_succ]
        exact ih _ _ j

-- blueprint.tex foundations:cor (`A|_⊤` transported along `topEquiv.symm` is `A`)
/-- Restricting `A` to `⊤` and then transporting along `topEquiv.symm : G →* ⊤`
returns `A`: the composite `⊤.subtype ∘ topEquiv.symm : G →* G` is the identity.
This is the coefficient identification underlying `cor_top`. -/
theorem res_top_eq (A : Rep k G) :
    Rep.res (Subgroup.topEquiv (G := G)).symm.toMonoidHom
        (Rep.res (⊤ : Subgroup G).subtype A)
      = A := by
  refine congrArg (Rep.of (X := A.V)) ?_
  refine MonoidHom.ext (fun x => ?_)
  rfl

-- blueprint.tex foundations:cor (corestriction over `⊤` is the change-of-group iso)
/-- **Corestriction over the full subgroup is the identity.**  The corestriction
`cor^⊤_G : Hⁿ(⊤, A|_⊤) → Hⁿ(G, A)` equals the canonical change-of-group map
`(topEquiv.symm)_*` induced by the isomorphism `topEquiv : (⊤ : Subgroup G) ≃* G`
(via `topEquiv.symm : G ≃* ⊤`) and the identity coefficient identification
`res_top_eq`.  The proof is at the level of cochains: the coset sum over the
single coset `⊤ \ G` is a single term with `corRep ⊤ = 1` and running arguments
`corArgs ⊤` equal to the reindexed tuple, so `corCochainMap A ⊤` is exactly the
change-of-group cochain map `cochainsMap topEquiv.symm.toMonoidHom (id)`. -/
theorem cor_top (A : Rep k G) (n : ℕ) [Fintype (G ⧸ (⊤ : Subgroup G))] :
    cor A ⊤ n
      = groupCohomology.map (Subgroup.topEquiv (G := G)).symm.toMonoidHom
          (eqToHom (res_top_eq A)) n := by
  have hcochain :
      corCochainMap A (⊤ : Subgroup G)
        = cochainsMap (Subgroup.topEquiv (G := G)).symm.toMonoidHom
            (eqToHom (res_top_eq A)) := by
    ext m : 1
    apply ModuleCat.hom_ext
    ext y σ
    change (corCochain A (⊤ : Subgroup G) m).hom y σ = _
    rw [corCochain_hom_apply]
    -- collapse the single-coset sum
    rw [Finset.sum_eq_single (Quotient.mk _ 1)
      (fun b _ hb => absurd (Subsingleton.elim b _) hb)
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [corRep_top, inv_one, map_one]
    -- both sides evaluate `y` on the same `⊤`-tuple, up to the identity `eqToHom`
    have htuple : corArgs (⊤ : Subgroup G) m (Quotient.mk _ 1) σ
        = fun i => (Subgroup.topEquiv (G := G)).symm.toMonoidHom (σ i) := by
      funext i
      apply Subtype.ext
      rw [corArgs_top_coe]
      rfl
    rw [Module.End.one_apply, htuple, cochainsMap_f_hom]
    simp only [LinearMap.comp_apply, LinearMap.compLeft_apply, LinearMap.funLeft_apply,
      Function.comp_def]
    exact (eq_of_heq (hom_eqToHom_apply (res_top_eq A) _)).symm
  rw [cor, hcochain]

end Top

/-! ## Transitivity of corestriction (on cohomology)

For open subgroups `F ⊆ H ⊆ G` the corestriction maps satisfy
`cor^H_G ∘ cor^F_H = cor^F_G` on cohomology, reflecting the norm identity
`N_{G/H} ∘ N_{H/F} = N_{G/F}` on coset representatives (blueprint.tex
`foundations:cor`, transitivity clause).

**Warning.** This identity holds on *cohomology*, not on cochains: the composite
cochain map does not equal the coset-transfer cochain map of `F` (the products of
the two transversals form a transversal of `F \ G` differing coset-by-coset from
the canonical `corRep F`, so the degree-0 norm operators on all of `A.V`
disagree). The two composites agree only up to chain homotopy.

The two composite domains are cochain complexes over *different* groups:
`corCochainMap (Rep.res H.subtype A) (F.subgroupOf H)` acts on cochains over
`F.subgroupOf H`, while `corCochainMap A F` acts on cochains over `F`.  These
groups are canonically identified by
`Subgroup.subgroupOfEquivOfLe hFH : F.subgroupOf H ≃* F`, under which
`H.subtype ∘ (F.subgroupOf H).subtype = F.subtype ∘ e`.  We package that
identification as the cochain-complex isomorphism `corResCompIso` (built from
`groupCohomology.cochainsMap` for the group iso and the identity coefficient
morphism), and then state the composition identity through it. -/

section Trans

open groupCohomology

variable (A : Rep k G) {F H : Subgroup G} (hFH : F ≤ H)

-- blueprint.tex foundations:cor (transitivity: `F.subgroupOf H ≃* F` compatibility)
/-- The subgroup inclusions compose compatibly with the identification
`e : F.subgroupOf H ≃* F`: as maps `F.subgroupOf H →* G`,
`H.subtype ∘ (F.subgroupOf H).subtype = F.subtype ∘ e`. -/
theorem subtype_comp_subgroupOf_subtype :
    H.subtype.comp (F.subgroupOf H).subtype
      = F.subtype.comp (Subgroup.subgroupOfEquivOfLe hFH).toMonoidHom := by
  ext x; rfl

-- blueprint.tex foundations:cor (transitivity: `A ↓ (F.subgroupOf H)` = `A ↓ F` via `e`)
/-- The representation `A` restricted to `F.subgroupOf H` (viewed inside `H`) and
then transported along `e.symm : F →* F.subgroupOf H` is literally `A` restricted
to `F`: both are `A.ρ` precomposed with the underlying inclusion `F ↪ G`.  This is
the coefficient half of the transitivity identification. -/
theorem res_subgroupOf_eq :
    Rep.res (Subgroup.subgroupOfEquivOfLe hFH).symm.toMonoidHom
        (Rep.res (F.subgroupOf H).subtype (Rep.res H.subtype A))
      = Rep.res F.subtype A := by
  refine congrArg (Rep.of (X := A.V)) ?_
  refine MonoidHom.ext (fun x => ?_)
  rfl

-- blueprint.tex foundations:cor (transitivity: identification of the two composite domains)
/-- The canonical identification of cochain complexes underlying the transitivity
of corestriction:
`inhomogeneousCochains (A ↓ (F.subgroupOf H)) ⟶ inhomogeneousCochains (A ↓ F)`,
induced by the group isomorphism `e : F.subgroupOf H ≃* F` (via `e.symm`) and the
identity coefficient morphism `res_subgroupOf_eq`.  Degree-by-degree it reindexes
a cochain `y` over `F.subgroupOf H` to `σ ↦ y (e.symm ∘ σ)` over `F` (the
underlying vectors are unchanged). -/
noncomputable def corResCompIso :
    inhomogeneousCochains (Rep.res (F.subgroupOf H).subtype (Rep.res H.subtype A))
      ⟶ inhomogeneousCochains (Rep.res F.subtype A) :=
  cochainsMap (Subgroup.subgroupOfEquivOfLe hFH).symm.toMonoidHom
    (eqToHom (res_subgroupOf_eq A hFH))

-- Transparent wrapper: Mathlib's `cochainsMap` applied to the known group isomorphism
-- `(subgroupOfEquivOfLe hFH).symm` and the identity coefficient map `eqToHom _`.
attribute [implicit_reducible] corResCompIso

-- blueprint.tex foundations:cor (transitivity: image `F \ G → H \ G` of a right coset)
/-- The image of a right `F`-coset in `H \ G` (well-defined since `F ≤ H`).  This
is the outer coordinate of the product transversal of `F \ G`. -/
def corResProdCosetH :
    Quotient (QuotientGroup.rightRel F) → Quotient (QuotientGroup.rightRel H) :=
  Quotient.map (fun g => g) (fun _ _ hab =>
    QuotientGroup.rightRel_apply.mpr (hFH (QuotientGroup.rightRel_apply.mp hab)))

-- blueprint.tex foundations:cor (transitivity: inner coordinate `(F.subgroupOf H) \ H`)
/-- The inner coordinate of the product transversal: a right `F`-coset `q`, with
outer representative `cH = corRep H q_H`, produces the `(F.subgroupOf H)`-coset of
`g · cH⁻¹ ∈ H` for any representative `g` of `q`.  This is well-defined: `cH`
depends only on the `H`-coset of `g`, and two `F`-representatives differ by an
element of `F ≤ F.subgroupOf H`. -/
noncomputable def corResProdCosetF (hFH : F ≤ H) :
    Quotient (QuotientGroup.rightRel F)
      → Quotient (QuotientGroup.rightRel (F.subgroupOf H)) :=
  fun q => Quotient.liftOn q
    (fun g => Quotient.mk (QuotientGroup.rightRel (F.subgroupOf H))
      (⟨g * (corRep H (Quotient.mk (QuotientGroup.rightRel H) g))⁻¹,
        QuotientGroup.rightRel_apply.mp
          (Quotient.exact (corRep_spec H (Quotient.mk (QuotientGroup.rightRel H) g)))⟩ : H))
    (fun a b hab => by
      have hFrel : b * a⁻¹ ∈ F := QuotientGroup.rightRel_apply.mp hab
      have hHeq : Quotient.mk (QuotientGroup.rightRel H) a
          = Quotient.mk (QuotientGroup.rightRel H) b :=
        Quotient.sound (QuotientGroup.rightRel_apply.mpr (hFH hFrel))
      have hcH : corRep H (Quotient.mk (QuotientGroup.rightRel H) a)
          = corRep H (Quotient.mk (QuotientGroup.rightRel H) b) := congrArg _ hHeq
      refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
      rw [Subgroup.mem_subgroupOf]
      have hval :
          (((⟨b * (corRep H (Quotient.mk (QuotientGroup.rightRel H) b))⁻¹,
              QuotientGroup.rightRel_apply.mp
                (Quotient.exact (corRep_spec H (Quotient.mk (QuotientGroup.rightRel H) b)))⟩ : H)
            * (⟨a * (corRep H (Quotient.mk (QuotientGroup.rightRel H) a))⁻¹,
              QuotientGroup.rightRel_apply.mp
                (Quotient.exact
                  (corRep_spec H (Quotient.mk (QuotientGroup.rightRel H) a)))⟩ : H)⁻¹ :
              H) : G) = b * a⁻¹ := by
        push_cast
        rw [hcH]
        group
      rw [hval]
      exact hFrel)

-- blueprint.tex foundations:cor (transitivity: the product transversal of `F \ G`)
/-- The **product transversal** of `F \ G` obtained by iterating the two coset
representative choices: it sends a right `F`-coset `q` to
`corRep (F.subgroupOf H) q_{F/H} · corRep H q_H`, the representative that arises
from transfer over `H` followed by transfer over `F` inside `H`.  (The inner
`F.subgroupOf H`-representative sits on the left; this is the order in which the
two `corRep` coefficients compose in `corCochainMap _ (F.subgroupOf H) ≫
corCochainMap _ H`.) -/
noncomputable def corResProdSection :
    Quotient (QuotientGroup.rightRel F) → G :=
  fun q => (H.subtype (corRep (F.subgroupOf H) (corResProdCosetF hFH q)))
    * corRep H (corResProdCosetH hFH q)

-- Transparent wrappers: `corResProdCosetH`/`corResProdCosetF` are `Quotient.map` /
-- `Quotient.liftOn`
-- of known functions, `corResProdSection` is the product of the two known representatives.
attribute [implicit_reducible] corResProdCosetH corResProdCosetF corResProdSection

-- blueprint.tex foundations:cor (transitivity: the product transversal is a section)
/-- `corResProdSection` is a genuine section of `F \ G`: it represents the coset
`q` it is applied to. -/
theorem corResProdSection_spec (q : Quotient (QuotientGroup.rightRel F)) :
    Quotient.mk (QuotientGroup.rightRel F) (corResProdSection hFH q) = q := by
  refine Quotient.inductionOn q (fun g => ?_)
  have memh : g * (corRep H (Quotient.mk (QuotientGroup.rightRel H) g))⁻¹ ∈ H :=
    QuotientGroup.rightRel_apply.mp
      (Quotient.exact (corRep_spec H (Quotient.mk (QuotientGroup.rightRel H) g)))
  set cH := corRep H (Quotient.mk (QuotientGroup.rightRel H) g) with hcHdef
  set h : H := ⟨g * cH⁻¹, memh⟩ with hhdef
  have hcosetF : corResProdCosetF hFH (Quotient.mk (QuotientGroup.rightRel F) g)
      = Quotient.mk (QuotientGroup.rightRel (F.subgroupOf H)) h := rfl
  have hcosetH : corResProdCosetH hFH (Quotient.mk (QuotientGroup.rightRel F) g)
      = Quotient.mk (QuotientGroup.rightRel H) g := rfl
  set d : H :=
    corRep (F.subgroupOf H) (Quotient.mk (QuotientGroup.rightRel (F.subgroupOf H)) h)
    with hddef
  have hdspec : Quotient.mk (QuotientGroup.rightRel (F.subgroupOf H)) d
      = Quotient.mk (QuotientGroup.rightRel (F.subgroupOf H)) h := by
    rw [hddef, corRep_spec]
  have hmem : (h : G) * (d : G)⁻¹ ∈ F := by
    have hrel := QuotientGroup.rightRel_apply.mp (Quotient.exact hdspec)
    rw [Subgroup.mem_subgroupOf] at hrel
    simpa using hrel
  refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
  change g * ((d : G) * cH)⁻¹ ∈ F
  have hgoal : g * ((d : G) * cH)⁻¹ = (h : G) * (d : G)⁻¹ := by
    have hhg : (h : G) = g * cH⁻¹ := rfl
    rw [hhg]
    group
  rw [hgoal]
  exact hmem

section

variable [Fintype (G ⧸ H)] [Fintype (H ⧸ F.subgroupOf H)] [Fintype (G ⧸ F)]

-- blueprint.tex foundations:cor (transitivity: cohomology-level identification of domains)
/-- The cohomology-level identification of the two descriptions of `Hⁿ(F, A)`
appearing in the transitivity of corestriction: the map on `groupCohomology`
induced by the cochain-complex isomorphism `corResCompIso`.  Since `corResCompIso`
is a (degree-wise) isomorphism this map is an isomorphism on each `Hⁿ`.

This replaces any cochain-level composition equality: the cochain maps
`corCochainMap (A ↓ H) (F.subgroupOf H) ≫ corCochainMap A H` and
`corResCompIso ≫ corCochainMap A F` are *not* equal (the two products of
transversals form a transversal of `F \ G` that differs coset-by-coset from the
canonical `corRep F`, so the degree-0 norm operators on all of `A.V` disagree).
Only the induced maps on cohomology agree, and it is on cohomology that the
blueprint states transitivity. -/
noncomputable def corResCompCohomIso (n : ℕ) :
    groupCohomology (Rep.res (F.subgroupOf H).subtype (Rep.res H.subtype A)) n
      ⟶ groupCohomology (Rep.res F.subtype A) n :=
  HomologicalComplex.homologyMap (corResCompIso A hFH) n

end

end Trans


/-! ## Transversal independence of corestriction (arbitrary right-coset section)

The cochain map `corCochainMap` above is hard-wired to the specific normalised
transversal `corRep H`. On *cochains* the coset-transfer construction depends on
that choice; on *cohomology* it does not (blueprint.tex `foundations:cor`, remark:
the coset formula is stated for "a family of representatives", the choice being
implicit / standard). This section mirrors the `corRep`-based construction for an
arbitrary section `rep` of `H \ G` (any `rep` with `Quotient.mk _ (rep q) = q`);
the existing definitions are the instance `rep = corRep H` (`corRep_spec`). The
transversal-independence-on-cohomology statement itself
(`homologyMap (corCochainMap' A H rep hrep) n = cor A H n`) is deferred to
`foundations-9-1-4-3-1-2`. -/

section Prime

open groupCohomology

variable {k : Type u} [CommRing k]

-- blueprint.tex foundations:cor (remark: correction `rep q σ (rep (q·σ))⁻¹` lies in H)
/-- For an arbitrary right-coset section `rep` (`Quotient.mk _ (rep q) = q`), the
cocycle correction `rep q * σ * (rep (q·σ))⁻¹` lies in `H`. Generalises
`corRep_mul_mem` (which is `rep = corRep H`). -/
theorem rep_mul_mem {H : Subgroup G}
    {rep : Quotient (QuotientGroup.rightRel H) → G}
    (hrep : ∀ q, Quotient.mk _ (rep q) = q)
    (q : Quotient (QuotientGroup.rightRel H)) (σ : G) :
    rep q * σ * (rep (Quotient.mk _ (rep q * σ)))⁻¹ ∈ H := by
  have h := Quotient.exact (hrep (Quotient.mk _ (rep q * σ)))
  exact QuotientGroup.rightRel_apply.mp h

-- blueprint.tex foundations:cor (remark: running-coset arguments for a general section)
/-- The running-coset `H`-tuple for an arbitrary section `rep`, mirroring
`corArgs`. -/
noncomputable def corArgs' {H : Subgroup G}
    (rep : Quotient (QuotientGroup.rightRel H) → G)
    (hrep : ∀ q, Quotient.mk _ (rep q) = q) :
    (n : ℕ) → Quotient (QuotientGroup.rightRel H) → (Fin n → G) → (Fin n → H)
  | 0, _, _ => Fin.elim0
  | (_ + 1), q, σ =>
      Fin.cons
        (⟨rep q * σ 0 * (rep (Quotient.mk _ (rep q * σ 0)))⁻¹,
          rep_mul_mem hrep q (σ 0)⟩ : H)
        (corArgs' rep hrep _ (Quotient.mk _ (rep q * σ 0)) (fun i => σ i.succ))

/-- Definitional unfolding of `corArgs'` one step. -/
theorem corArgs'_succ {H : Subgroup G}
    (rep : Quotient (QuotientGroup.rightRel H) → G)
    (hrep : ∀ q, Quotient.mk _ (rep q) = q) (n : ℕ)
    (q : Quotient (QuotientGroup.rightRel H)) (σ : Fin (n + 1) → G) :
    corArgs' rep hrep (n + 1) q σ =
      Fin.cons
        (⟨rep q * σ 0 * (rep (Quotient.mk _ (rep q * σ 0)))⁻¹,
          rep_mul_mem hrep q (σ 0)⟩ : H)
        (corArgs' rep hrep n (Quotient.mk _ (rep q * σ 0)) (fun i => σ i.succ)) :=
  rfl

-- blueprint.tex foundations:cor (remark: functoriality of the running-coset tuple)
/-- **General functoriality of the running-coset tuple `corArgs'`** under a group
hom `f : G₁ →* G₂` carrying a section `rep₁` of `Hd \ G₁` to a section `rep₂` of
`Hc \ G₂` compatibly (coset compatibility `hcoset`, section compatibility
`hsec`). Single source of truth consumed by both the profinite corestriction
limit and the change-of-group inflation-corestriction constructions. -/
theorem corArgs'_map {G₁ G₂ : Type u} [Group G₁] [Group G₂] (f : G₁ →* G₂)
    {Hd : Subgroup G₁} {Hc : Subgroup G₂}
    (rep₁ : Quotient (QuotientGroup.rightRel Hd) → G₁)
    (hrep₁ : ∀ q, Quotient.mk _ (rep₁ q) = q)
    (rep₂ : Quotient (QuotientGroup.rightRel Hc) → G₂)
    (hrep₂ : ∀ q, Quotient.mk _ (rep₂ q) = q)
    (e : Quotient (QuotientGroup.rightRel Hd) → Quotient (QuotientGroup.rightRel Hc))
    (hcoset : ∀ g : G₁, e (Quotient.mk _ g) = Quotient.mk _ (f g))
    (hsec : ∀ q, rep₂ (e q) = f (rep₁ q)) :
    ∀ (m : ℕ) (q : Quotient (QuotientGroup.rightRel Hd)) (σ : Fin m → G₁) (i : Fin m),
      ((corArgs' rep₂ hrep₂ m (e q) (fun t => f (σ t)) i : Hc) : G₂)
        = f ((corArgs' rep₁ hrep₁ m q σ i : Hd) : G₁) := by
  intro m
  induction m with
  | zero => intro q σ i; exact i.elim0
  | succ m ih =>
      intro q σ i
      have hstep : e (Quotient.mk _ (rep₁ q * σ 0))
          = Quotient.mk (QuotientGroup.rightRel Hc) (rep₂ (e q) * f (σ 0)) := by
        rw [hcoset, map_mul, hsec]
      refine Fin.cases ?_ ?_ i
      · rw [corArgs'_succ, corArgs'_succ, Fin.cons_zero, Fin.cons_zero]
        change rep₂ (e q) * f (σ 0) * (rep₂ (Quotient.mk _ (rep₂ (e q) * f (σ 0))))⁻¹
            = f (rep₁ q * σ 0 * (rep₁ (Quotient.mk _ (rep₁ q * σ 0)))⁻¹)
        rw [← hstep, hsec, hsec, map_mul, map_mul, map_inv]
      · intro j
        rw [corArgs'_succ, corArgs'_succ, Fin.cons_succ, Fin.cons_succ]
        rw [show Quotient.mk (QuotientGroup.rightRel Hc) (rep₂ (e q) * (fun t => f (σ t)) 0)
            = e (Quotient.mk _ (rep₁ q * σ 0)) from hstep.symm]
        exact ih (Quotient.mk _ (rep₁ q * σ 0)) (fun t => σ t.succ) j

/-- Right multiplication descends to right cosets, for the section `rep`. -/
theorem rep_coset_mul {H : Subgroup G}
    (rep : Quotient (QuotientGroup.rightRel H) → G)
    (hrep : ∀ q, Quotient.mk _ (rep q) = q) (z y : G) :
    Quotient.mk (QuotientGroup.rightRel H) (z * y)
      = Quotient.mk _ (rep (Quotient.mk _ z) * y) := by
  refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
  have h : z * (rep (Quotient.mk _ z))⁻¹ ∈ H :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact (hrep (Quotient.mk _ z)))
  have hinv := H.inv_mem h
  convert hinv using 1
  group


-- blueprint.tex foundations:cor (remark: the coset map "manifestly commutes with ∂")
/-- The coset-transfer arguments commute with contraction, for the section `rep`
(generalises `corArgs_contractNth`). -/
theorem corArgs'_contractNth {H : Subgroup G}
    (rep : Quotient (QuotientGroup.rightRel H) → G)
    (hrep : ∀ q, Quotient.mk _ (rep q) = q) :
    ∀ (n : ℕ) (q : Quotient (QuotientGroup.rightRel H)) (σ : Fin (n + 1) → G)
      (j : Fin (n + 1)),
      Fin.contractNth j (· * ·) (corArgs' rep hrep (n + 1) q σ)
        = corArgs' rep hrep n q (Fin.contractNth j (· * ·) σ) := by
  intro n
  induction n with
  | zero =>
      intro q σ j
      funext k; exact k.elim0
  | succ n ih =>
      intro q σ j
      refine Fin.cases ?_ ?_ j
      · -- `j = 0`: contract the two leading coordinates
        rw [corArgs'_succ rep hrep, contractNth_zero_cons]
        conv_rhs => rw [corArgs'_succ rep hrep]
        have hcoset :
            Quotient.mk (QuotientGroup.rightRel H)
                (rep (Quotient.mk _ (rep q * σ 0)) * σ 1)
              = Quotient.mk _ (rep q * (σ 0 * σ 1)) := by
          rw [← rep_coset_mul rep hrep, ← mul_assoc]
        have e0 : (Fin.contractNth (0 : Fin (n + 2)) (· * ·) σ) 0 = σ 0 * σ 1 := by
          rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp)]; simp [Fin.castSucc_zero]
        have et : (fun i => (Fin.contractNth (0 : Fin (n + 2)) (· * ·) σ) i.succ)
            = (fun i : Fin n => σ i.succ.succ) := by
          funext i
          rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp)]
        have ht0 : ((corArgs' rep hrep (n + 1) (Quotient.mk _ (rep q * σ 0))
              (fun i => σ i.succ)) 0 : G)
            = rep (Quotient.mk _ (rep q * σ 0)) * σ 1 *
              (rep (Quotient.mk _
                (rep (Quotient.mk _ (rep q * σ 0)) * σ 1)))⁻¹ := by
          rw [corArgs'_succ rep hrep, Fin.cons_zero, Fin.succ_zero_eq_one]
        have htail : Fin.tail (corArgs' rep hrep (n + 1) (Quotient.mk _ (rep q * σ 0))
              (fun i => σ i.succ))
            = corArgs' rep hrep n (Quotient.mk _ (rep (Quotient.mk _ (rep q * σ 0)) * σ 1))
                (fun i : Fin n => σ i.succ.succ) := by
          rw [corArgs'_succ rep hrep, Fin.tail_cons, Fin.succ_zero_eq_one]
        refine congr_arg₂ Fin.cons ?_ ?_
        · -- heads agree (in `H`)
          apply Subtype.ext
          rw [Subgroup.coe_mul, ht0, e0]
          rw [hcoset]
          group
        · -- tails agree
          rw [htail, e0, et]
          exact congr_arg (fun c => corArgs' rep hrep n c (fun i : Fin n => σ i.succ.succ)) hcoset
      · intro j'
        rw [corArgs'_succ rep hrep, contractNth_succ_cons,
          ih (Quotient.mk _ (rep q * σ 0)) (fun i => σ i.succ) j']
        rw [contractNth_succ_shift, corArgs'_succ rep hrep]
        refine congr_arg₂ Fin.cons ?_ ?_
        · simp [Fin.cons_zero]
        · simp [Fin.cons_zero, Fin.cons_succ]

section

variable (A : Rep k G) {H : Subgroup G} [Fintype (G ⧸ H)]
  (rep : Quotient (QuotientGroup.rightRel H) → G)
  (hrep : ∀ q, Quotient.mk _ (rep q) = q)

-- blueprint.tex foundations:cor (remark: coset formula for a general family of reps)
/-- The coset-transfer cochain in degree `n` for an arbitrary section `rep`,
mirroring `corCochain`. -/
noncomputable def corCochain' (n : ℕ) :
    (inhomogeneousCochains (Rep.res H.subtype A)).X n ⟶ (inhomogeneousCochains A).X n :=
  ModuleCat.ofHom
    { toFun := fun y σ =>
        Finset.univ.sum fun q : Quotient (QuotientGroup.rightRel H) =>
          A.ρ (rep q)⁻¹ (y (corArgs' rep hrep n q σ))
      map_add' := fun f g => by
        funext σ
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        funext σ
        simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }

/-- Evaluation of the general-section coset-transfer cochain `corCochain'`. -/
theorem corCochain'_hom_apply (n : ℕ)
    (w : (inhomogeneousCochains (Rep.res H.subtype A)).X n) (σ : Fin n → G) :
    (corCochain' A rep hrep n).hom w σ
      = Finset.univ.sum fun q : Quotient (QuotientGroup.rightRel H) =>
          A.ρ (rep q)⁻¹ (w (corArgs' rep hrep n q σ)) :=
  rfl

-- blueprint.tex foundations:cor (remark: the coset map "manifestly commutes with ∂")
/-- The coset-transfer cochain-complex morphism for an arbitrary section `rep`,
mirroring `corCochainMap`. The `corRep`-based `corCochainMap A H` is the instance
`rep = corRep H`. -/
noncomputable def corCochainMap' :
    inhomogeneousCochains (Rep.res H.subtype A) ⟶ inhomogeneousCochains A where
  f n := corCochain' A rep hrep n
  comm' i j hij := by
    subst hij
    ext y σ
    simp only [CochainComplex.of.d, dite_true, eqToHom_refl, Category.comp_id,
      ModuleCat.hom_comp, LinearMap.comp_apply, inhomogeneousCochains.d_hom_apply,
      corCochain', ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk,
      MonoidHom.coe_comp, Function.comp_apply]
    simp only [corArgs'_contractNth rep hrep, map_add, map_sum, map_smul, Finset.sum_add_distrib]
    -- reindexing bijection on right cosets: `q ↦ q · σ 0`
    let e : Quotient (QuotientGroup.rightRel H) ≃ Quotient (QuotientGroup.rightRel H) :=
      { toFun := fun p => Quotient.mk _ (rep p * σ 0)
        invFun := fun p => Quotient.mk _ (rep p * (σ 0)⁻¹)
        left_inv := fun p => by
          dsimp only
          rw [← rep_coset_mul rep hrep, mul_assoc, mul_inv_cancel, mul_one]
          exact hrep p
        right_inv := fun p => by
          dsimp only
          rw [← rep_coset_mul rep hrep, mul_assoc, inv_mul_cancel, mul_one]
          exact hrep p }
    refine congr_arg₂ (· + ·) ?_ ?_
    · -- leading term: reindex the coset sum by `e`
      have key : ∀ x : Quotient (QuotientGroup.rightRel H),
          (A.ρ (rep x)⁻¹)
              ((A.ρ (H.subtype (corArgs' rep hrep (i + 1) x σ 0)))
                (y fun i_1 => corArgs' rep hrep (i + 1) x σ i_1.succ))
            = (A.ρ (σ 0)) ((A.ρ (rep (Quotient.mk _ (rep x * σ 0)))⁻¹)
                (y (corArgs' rep hrep i (Quotient.mk _ (rep x * σ 0))
                  (fun i_1 => σ i_1.succ)))) := by
        intro x
        have htail : (fun i_1 => corArgs' rep hrep (i + 1) x σ i_1.succ)
            = corArgs' rep hrep i (Quotient.mk _ (rep x * σ 0)) (fun i_1 => σ i_1.succ) := by
          funext i_1; rw [corArgs'_succ rep hrep]; simp [Fin.cons_succ]
        have hz : (H.subtype (corArgs' rep hrep (i + 1) x σ 0) : G)
            = rep x * σ 0 * (rep (Quotient.mk _ (rep x * σ 0)))⁻¹ := by
          rw [corArgs'_succ rep hrep]; simp [Fin.cons_zero]
        rw [htail, hz, ← Module.End.mul_apply, ← map_mul,
          show (rep x)⁻¹ * (rep x * σ 0 * (rep (Quotient.mk _ (rep x * σ 0)))⁻¹)
              = σ 0 * (rep (Quotient.mk _ (rep x * σ 0)))⁻¹ by group,
          map_mul, Module.End.mul_apply]
      rw [Finset.sum_congr rfl (fun x _ => key x)]
      exact (Fintype.sum_equiv e
        (fun x => (A.ρ (σ 0)) ((A.ρ (rep (e x))⁻¹)
          (y (corArgs' rep hrep i (e x) (fun i_1 => σ i_1.succ)))))
        (fun p => (A.ρ (σ 0)) ((A.ρ (rep p)⁻¹)
          (y (corArgs' rep hrep i p (fun i_1 => σ i_1.succ)))))
        (fun x => rfl)).symm
    · -- coboundary sum: swap the coset sum with the contraction sum
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.smul_sum]

-- Transparent wrapper: a `HomologicalComplex.Hom` whose only datum is the known
-- degreewise family `corCochain' A rep hrep n` (the `comm'` field is a proof).
attribute [implicit_reducible] corCochainMap'

-- blueprint.tex foundations:cor (remark: `corRep H` is a section)
omit [Fintype (G ⧸ H)] in
/-- The fixed-transversal running-coset argument tuple `corArgs H` is the
`rep = corRep H` instance of the general-section tuple `corArgs'`.  The two agree
pointwise: the `H`-values coincide and their membership witnesses are identified
by proof irrelevance. -/
theorem corArgs_eq_corArgs' :
    ∀ (n : ℕ) (q : Quotient (QuotientGroup.rightRel H)) (σ : Fin n → G),
      corArgs H n q σ = corArgs' (corRep H) (corRep_spec H) n q σ
  | 0, _, _ => by funext k; exact k.elim0
  | (n + 1), q, σ => by
      rw [corArgs_succ, corArgs'_succ]
      exact congr_arg₂ Fin.cons (Subtype.ext rfl) (corArgs_eq_corArgs' n _ _)

-- blueprint.tex foundations:cor (remark: `corRep H` is a section, so the fixed
-- transversal construction is the `rep = corRep H` instance of the general one)
/-- **The fixed-transversal corestriction cochain map is the `rep = corRep H`
instance of the general-section construction.**  Since `corRep H` is a section
(`corRep_spec`) and `Fin`-tuples of `H`-elements are compared up to proof
irrelevance of their membership witnesses, the running-coset argument tuples
`corArgs H` and `corArgs' (corRep H) (corRep_spec H)` coincide definitionally, so
the two cochain maps agree.  This reduces the transversal-independence homotopy to
a homotopy between two arbitrary-section `corCochainMap'` instances. -/
theorem corCochainMap_eq_corCochainMap' :
    corCochainMap A H = corCochainMap' A (corRep H) (corRep_spec H) := by
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  ext y σ
  change (corCochain A H n).hom y σ = (corCochain' A (corRep H) (corRep_spec H) n).hom y σ
  rw [corCochain_hom_apply, corCochain'_hom_apply]
  exact Finset.sum_congr rfl (fun q _ => by rw [corArgs_eq_corArgs'])

end

end Prime

/-! ## Transitivity of corestriction: iterated transfer on cochains -/

section TransCochain

open groupCohomology

variable {k : Type u} [CommRing k]
variable (A : Rep k G) {F H : Subgroup G} (hFH : F ≤ H)
  [Fintype (G ⧸ H)] [Fintype (H ⧸ F.subgroupOf H)] [Fintype (G ⧸ F)]

-- blueprint.tex foundations:cor (transitivity: left `H`-multiplication fixes the right coset)
omit [Fintype (G ⧸ H)] in
/-- Left multiplication by an element of `H` preserves the right coset in `H \ G`. -/
theorem mk_rightRel_left_mul (h : G) (hh : h ∈ H) (x : G) :
    Quotient.mk (QuotientGroup.rightRel H) (h * x) = Quotient.mk _ x :=
  Quotient.sound (QuotientGroup.rightRel_apply.mpr (by
    have hx : x * (h * x)⁻¹ = h⁻¹ := by group
    rw [hx]; exact H.inv_mem hh))

-- blueprint.tex foundations:cor (transitivity: `corResProdCosetH` on a representative)
omit [Fintype (G ⧸ H)] [Fintype (↥H ⧸ F.subgroupOf H)] [Fintype (G ⧸ F)] in
/-- Definitional value of `corResProdCosetH` on `Quotient.mk _ g`: it is the
`H`-coset of `g`. -/
theorem corResProdCosetH_mk (g : G) :
    corResProdCosetH hFH (Quotient.mk (QuotientGroup.rightRel F) g)
      = Quotient.mk (QuotientGroup.rightRel H) g := rfl

-- blueprint.tex foundations:cor (transitivity: outer running coset advances like `corRep H`)
omit [Fintype (G ⧸ H)] [Fintype (↥H ⧸ F.subgroupOf H)] [Fintype (G ⧸ F)] in
/-- **Advance of the outer coordinate.**  Passing one inhomogeneous coordinate
`σ0` advances the outer coset `corResProdCosetH hFH q` exactly like the running
coset of `corArgs H`: the outer coset of the coset of `corResProdSection hFH q * σ0`
is the coset of `corRep H (corResProdCosetH hFH q) * σ0`.  (Left multiplication by
the inner `F.subgroupOf H`-representative, which lies in `H`, does not move the
`H`-coset.) -/
theorem corResProdCosetH_advance (q : Quotient (QuotientGroup.rightRel F)) (σ0 : G) :
    corResProdCosetH hFH
        (Quotient.mk (QuotientGroup.rightRel F) (corResProdSection hFH q * σ0))
      = Quotient.mk (QuotientGroup.rightRel H)
          (corRep H (corResProdCosetH hFH q) * σ0) := by
  rw [corResProdCosetH_mk]
  conv_lhs => rw [show corResProdSection hFH q * σ0
      = (H.subtype (corRep (F.subgroupOf H) (corResProdCosetF hFH q)))
          * (corRep H (corResProdCosetH hFH q) * σ0) by
        rw [corResProdSection]; group]
  exact mk_rightRel_left_mul _
    (corRep (F.subgroupOf H) (corResProdCosetF hFH q)).2 _

-- blueprint.tex foundations:cor (transitivity: inner running coset advances like `corRep (F∩H)`)
omit [Fintype (G ⧸ H)] [Fintype (↥H ⧸ F.subgroupOf H)] [Fintype (G ⧸ F)] in
/-- **Advance of the inner coordinate.**  Passing one inhomogeneous coordinate
`σ0` advances the inner coset `corResProdCosetF hFH q` exactly like the running
coset of `corArgs (F.subgroupOf H)` on the outer running-coset argument
`corArgs H 1 (corResProdCosetH hFH q) (fun _ => σ0) 0 : H`. -/
theorem corResProdCosetF_advance (q : Quotient (QuotientGroup.rightRel F)) (σ0 : G) :
    corResProdCosetF hFH
        (Quotient.mk (QuotientGroup.rightRel F) (corResProdSection hFH q * σ0))
      = Quotient.mk (QuotientGroup.rightRel (F.subgroupOf H))
          (corRep (F.subgroupOf H) (corResProdCosetF hFH q)
            * corArgs H 1 (corResProdCosetH hFH q) (fun _ => σ0) 0) := by
  have hmkH : Quotient.mk (QuotientGroup.rightRel H) (corResProdSection hFH q * σ0)
      = Quotient.mk _ (corRep H (corResProdCosetH hFH q) * σ0) :=
    (corResProdCosetH_mk hFH _).symm.trans (corResProdCosetH_advance hFH q σ0)
  refine congrArg (Quotient.mk (QuotientGroup.rightRel (F.subgroupOf H))) ?_
  apply Subtype.ext
  rw [corArgs_succ]
  push_cast [Fin.cons_zero]
  rw [hmkH, corResProdSection]
  simp only [Subgroup.coe_subtype]
  group

-- blueprint.tex foundations:cor (transitivity: iterated running-coset tuple
-- = product-section tuple)
omit [Fintype (G ⧸ H)] [Fintype (↥H ⧸ F.subgroupOf H)] [Fintype (G ⧸ F)] in
/-- **The iterated running-coset argument tuple equals the product-section tuple.**
For the running cosets of the product transversal, the two-step tuple (running
cosets in `H`, then in `F.subgroupOf H` inside `H`) coincides with the
direct running-coset tuple `corArgs'` for the product section `corResProdSection`,
transported from `F` into `F.subgroupOf H` via `(subgroupOfEquivOfLe hFH).symm`.
This is the combinatorial heart of `corResComp_eq_corCochainMap'`. -/
theorem corArgs_prod_eq :
    ∀ (n : ℕ) (q : Quotient (QuotientGroup.rightRel F)) (σ : Fin n → G),
      corArgs (F.subgroupOf H) n (corResProdCosetF hFH q)
          (corArgs H n (corResProdCosetH hFH q) σ)
        = fun i => (Subgroup.subgroupOfEquivOfLe hFH).symm
            (corArgs' (corResProdSection hFH) (corResProdSection_spec hFH) n q σ i)
  | 0, q, σ => by funext k; exact k.elim0
  | (n+1), q, σ => by
      funext i
      have hcH := corResProdCosetH_advance hFH q (σ 0)
      have hcF := corResProdCosetF_advance hFH q (σ 0)
      have hhead : corArgs H 1 (corResProdCosetH hFH q) (fun _ => σ 0) 0
          = corArgs H (n+1) (corResProdCosetH hFH q) σ 0 := by
        rw [corArgs_succ, corArgs_succ]; simp only [Fin.cons_zero]
      rw [hhead] at hcF
      refine Fin.cases ?_ ?_ i
      · -- head index 0
        rw [corArgs_succ (F.subgroupOf H), corArgs'_succ]
        simp only [Fin.cons_zero]
        have hq2 : corResProdSection hFH (Quotient.mk (QuotientGroup.rightRel F)
              (corResProdSection hFH q * σ 0))
            = H.subtype (corRep (F.subgroupOf H)
                (corResProdCosetF hFH (Quotient.mk _ (corResProdSection hFH q * σ 0))))
              * corRep H (Quotient.mk _ (corRep H (corResProdCosetH hFH q) * σ 0)) := by
          have h0 : corResProdSection hFH (Quotient.mk (QuotientGroup.rightRel F)
                (corResProdSection hFH q * σ 0))
              = H.subtype (corRep (F.subgroupOf H)
                  (corResProdCosetF hFH (Quotient.mk _ (corResProdSection hFH q * σ 0))))
                * corRep H (corResProdCosetH hFH
                    (Quotient.mk _ (corResProdSection hFH q * σ 0))) := rfl
          rw [h0, hcH]
        apply Subtype.ext
        apply Subtype.ext
        simp only [← hcF]
        rw [Subgroup.subgroupOfEquivOfLe_symm_apply_coe_coe]
        simp only [hq2]
        set X := Quotient.mk (QuotientGroup.rightRel F) (corResProdSection hFH q * σ 0) with hX
        rw [corResProdSection, corArgs_succ]
        push_cast [Fin.cons_zero]
        simp only [Subgroup.coe_subtype]
        group
      · intro j
        rw [corArgs_succ (F.subgroupOf H), corArgs'_succ]
        simp only [Fin.cons_succ]
        have IH := corArgs_prod_eq n
          (Quotient.mk (QuotientGroup.rightRel F) (corResProdSection hFH q * σ 0))
          (fun i => σ i.succ)
        rw [hcH, hcF] at IH
        have htail : (fun i => corArgs H (n+1) (corResProdCosetH hFH q) σ i.succ)
            = corArgs H n (Quotient.mk _ (corRep H (corResProdCosetH hFH q) * σ 0))
                (fun i => σ i.succ) := by
          funext i; rw [corArgs_succ]; simp only [Fin.cons_succ]
        rw [htail, IH]

-- blueprint.tex foundations:cor (transitivity: `F \ G ≃ (H \ G) × ((F.subgroupOf H) \ H)`)
/-- The **product-transversal coset bijection**: a right `F`-coset is recovered
from its outer `H`-coset `corResProdCosetH` and inner `(F.subgroupOf H)`-coset
`corResProdCosetF`, and conversely a pair `(c, d)` assembles into the `F`-coset of
`corRep (F.subgroupOf H) d · corRep H c` (the product-transversal representative).
This is the fibration `F \ G → H \ G` with fibre `(F.subgroupOf H) \ H` used to
reindex the iterated coset sum in `corResComp_eq_corCochainMap'`. -/
noncomputable def corResProdCosetEquiv :
    Quotient (QuotientGroup.rightRel F)
      ≃ Quotient (QuotientGroup.rightRel H)
          × Quotient (QuotientGroup.rightRel (F.subgroupOf H)) where
  toFun q := (corResProdCosetH hFH q, corResProdCosetF hFH q)
  invFun cd := Quotient.mk (QuotientGroup.rightRel F)
    (H.subtype (corRep (F.subgroupOf H) cd.2) * corRep H cd.1)
  left_inv q := corResProdSection_spec hFH q
  right_inv := by
    rintro ⟨c, d⟩
    set s : G := H.subtype (corRep (F.subgroupOf H) d) * corRep H c with hs
    have hmkHs : Quotient.mk (QuotientGroup.rightRel H) s = c := by
      rw [hs, mk_rightRel_left_mul (H.subtype (corRep (F.subgroupOf H) d))
          (corRep (F.subgroupOf H) d).2 (corRep H c), corRep_spec]
    have hH : corResProdCosetH hFH (Quotient.mk (QuotientGroup.rightRel F) s) = c := by
      rw [corResProdCosetH_mk]; exact hmkHs
    have hFval : corResProdCosetF hFH (Quotient.mk (QuotientGroup.rightRel F) s)
        = Quotient.mk (QuotientGroup.rightRel (F.subgroupOf H))
            (⟨s * (corRep H (Quotient.mk (QuotientGroup.rightRel H) s))⁻¹,
              QuotientGroup.rightRel_apply.mp
                (Quotient.exact
                  (corRep_spec H (Quotient.mk (QuotientGroup.rightRel H) s)))⟩ : H) := rfl
    have key : (⟨s * (corRep H (Quotient.mk (QuotientGroup.rightRel H) s))⁻¹,
          QuotientGroup.rightRel_apply.mp
            (Quotient.exact
              (corRep_spec H (Quotient.mk (QuotientGroup.rightRel H) s)))⟩ : H)
        = corRep (F.subgroupOf H) d := by
      apply Subtype.ext
      change s * (corRep H (Quotient.mk (QuotientGroup.rightRel H) s))⁻¹
          = ((corRep (F.subgroupOf H) d : H) : G)
      rw [hmkHs, hs]
      simp only [Subgroup.coe_subtype]
      group
    have hF : corResProdCosetF hFH (Quotient.mk (QuotientGroup.rightRel F) s) = d := by
      rw [hFval, key, corRep_spec]
    exact Prod.ext hH hF

omit [Fintype (G ⧸ H)] [Fintype (H ⧸ F.subgroupOf H)] [Fintype (G ⧸ F)] in
/-- Evaluation of the product-transversal coset bijection `corResProdCosetEquiv`. -/
theorem corResProdCosetEquiv_apply (q : Quotient (QuotientGroup.rightRel F)) :
    corResProdCosetEquiv hFH q = (corResProdCosetH hFH q, corResProdCosetF hFH q) :=
  rfl

-- blueprint.tex foundations:cor (transitivity: iterated transfer = product-transversal transfer)
/-- **Iterated transfer equals transfer along the product transversal.**  The
composite of the two coset-transfer cochain maps (transfer over `H`, then over
`F` inside `H`) equals the single coset-transfer cochain map for `F \ G` along the
product transversal `corResProdSection`, reindexed through the domain
identification `corResCompIso`.  This is a plain equality of chain maps, provable
degree-by-degree (unfold `corCochain`/`corCochain'`, reindex the double coset sum
over the fibration `F \ G → H \ G`, and match the running-coset tuples via
`corArgs`/`corArgs'`).  It feeds the assembly of `corResCompHomotopy`. -/
theorem corResComp_eq_corCochainMap' :
    corCochainMap (Rep.res H.subtype A) (F.subgroupOf H) ≫ corCochainMap A H
      = corResCompIso A hFH ≫ corCochainMap' A (corResProdSection hFH)
          (corResProdSection_spec hFH) := by
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  refine ModuleCat.hom_ext (LinearMap.ext (fun y => ?_))
  funext σ
  -- pull the domain-identification `corResCompIso` through the cochain
  have hw : ∀ τ' : Fin n → F,
      ((corResCompIso A hFH).f n).hom y τ'
        = y (fun i => (Subgroup.subgroupOfEquivOfLe hFH).symm (τ' i)) := by
    intro τ'
    exact eq_of_heq (hom_eqToHom_apply (res_subgroupOf_eq A hFH)
      (y (fun i => (Subgroup.subgroupOfEquivOfLe hFH).symm (τ' i))))
  -- reduce the iterated (LHS) composite to a double coset sum
  have hL :
      ((corCochainMap (Rep.res H.subtype A) (F.subgroupOf H) ≫ corCochainMap A H).f n).hom y σ
        = Finset.univ.sum fun c : Quotient (QuotientGroup.rightRel H) =>
            Finset.univ.sum fun d : Quotient (QuotientGroup.rightRel (F.subgroupOf H)) =>
              A.ρ (H.subtype (corRep (F.subgroupOf H) d) * corRep H c)⁻¹
                (y (corArgs (F.subgroupOf H) n d (corArgs H n c σ))) := by
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      show (corCochainMap A H).f n = corCochain A H n from rfl,
      show (corCochainMap (Rep.res H.subtype A) (F.subgroupOf H)).f n
          = corCochain (Rep.res H.subtype A) (F.subgroupOf H) n from rfl,
      corCochain_hom_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [corCochain_hom_apply, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hz : (Rep.res H.subtype A).ρ (corRep (F.subgroupOf H) d)⁻¹
        = A.ρ (H.subtype (corRep (F.subgroupOf H) d))⁻¹ := by
      change A.ρ (H.subtype ((corRep (F.subgroupOf H) d)⁻¹)) = _
      rw [map_inv]
    rw [hz, ← Module.End.mul_apply, ← map_mul,
      show (corRep H c)⁻¹ * (H.subtype (corRep (F.subgroupOf H) d))⁻¹
          = (H.subtype (corRep (F.subgroupOf H) d) * corRep H c)⁻¹ by rw [mul_inv_rev]]
  -- reduce the single (RHS) composite to the product-transversal coset sum
  have hR :
      ((corResCompIso A hFH ≫ corCochainMap' A (corResProdSection hFH)
            (corResProdSection_spec hFH)).f n).hom y σ
        = Finset.univ.sum fun p : Quotient (QuotientGroup.rightRel F) =>
            A.ρ (corResProdSection hFH p)⁻¹
              (y (corArgs (F.subgroupOf H) n (corResProdCosetF hFH p)
                    (corArgs H n (corResProdCosetH hFH p) σ))) := by
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      show (corCochainMap' A (corResProdSection hFH) (corResProdSection_spec hFH)).f n
          = corCochain' A (corResProdSection hFH) (corResProdSection_spec hFH) n from rfl,
      corCochain'_hom_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hw (corArgs' (corResProdSection hFH) (corResProdSection_spec hFH) n p σ),
      ← corArgs_prod_eq hFH n p σ]
  rw [hL, hR, ← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (corResProdCosetEquiv hFH)
    (fun p => A.ρ (corResProdSection hFH p)⁻¹
      (y (corArgs (F.subgroupOf H) n (corResProdCosetF hFH p)
            (corArgs H n (corResProdCosetH hFH p) σ))))
    (fun x => A.ρ (H.subtype (corRep (F.subgroupOf H) x.2) * corRep H x.1)⁻¹
      (y (corArgs (F.subgroupOf H) n x.2 (corArgs H n x.1 σ))))
    (fun p => by rw [corResProdCosetEquiv_apply]; rfl)).symm

end TransCochain

end TateCohomology
