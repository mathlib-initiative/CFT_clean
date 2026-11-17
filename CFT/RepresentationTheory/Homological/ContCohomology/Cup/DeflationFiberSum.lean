/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers

public import CFT.RepresentationTheory.Homological.TateCohomology.TateNegModel

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateExplicit

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.DeflationTateNeg


/-!
# Deflated transversal fibre-sum value function (`profinite-cup`, `i ≤ -2`)

For a **finite** group `G`, a normal subgroup `U ⊴ G`, `N : ℕ` and a
complete-resolution cocycle value function
`x : Rep.EquivariantValueFun A (Fin (N+1) → G)`, this file constructs the
*deflated transversal fibre-sum value function*

  `deflFiberSumFun A U N x :`
    `Rep.EquivariantValueFun (Rep.quotientToInvariants A U) (Fin (N+1) → G ⧸ U)`,

whose underlying function sends `tbar : Fin (N+1) → G ⧸ U` to the **transversal
fibre sum** `∑_{τ ↦ tbar} x τ` over the fibre of `(mk' U)^{×(N+1)}` above `tbar`.

This is the reconstitution datum of the `i ≤ -2` deflation–cup square: it is the
value function `xbar` characterised in `deflation_tateNegClass_fiberwise`
(`CFT/ProfiniteCup/Basic.lean`), packaged here as a standalone definition with its
two structural facts.

## Modelling note

The blueprint phrases the ambient group as profinite and `U` as an open normal
subgroup; the finite-layer square, however, lives over a **finite** quotient, and
the consumer `deflation_tateNegClass_fiberwise` works with `G` finite and
`U : Subgroup G` normal (see `CFT/ProfiniteCup/Basic.lean`, `variable ... [Finite G]`
`(U : Subgroup G) [U.Normal]`).  We match that context here so the definition is
directly consumable: `[Finite G]` makes each fibre finite, so the transversal sum
is a genuine `Finset.sum`.

* **Deliverable 1** (`U`-invariance): `deflFiberSumRaw_mem` — the fibre sum lies in
  `A^U = (Rep.quotientToInvariants A U).V`.  Each fibre is a coset of `U^{N+1}`, so the `U`-action
  `τ ↦ s • τ` permutes it and the sum is fixed.
* **Deliverable 2** (equivariance): `deflFiberSumFun` — the resulting `G ⧸ U`-value
  function is equivariant, packaged as an element of
  `Rep.EquivariantValueFun (Rep.quotientToInvariants A U) (Fin (N+1) → G ⧸ U)`.
* **Deliverable 3** (value lemma): `deflFiberSumFun_apply`.
-/

@[expose] public section

open CategoryTheory
open ContinuousCohomology

namespace ContinuousCohomology

-- `Fintype` out of `[Finite]`: `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` supplies the same `Fintype.ofFinite` datum (idiom of
-- `CFT/ProfiniteCup/DeflationTateNeg.lean`).
noncomputable local instance instFintypeOfFiniteDFS (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
  (A : Rep.{u, u, u} k G) (U : Subgroup G) [U.Normal] [DecidablePred (· ∈ U)] [Finite U]
  [DecidableEq (G ⧸ U)] (N : ℕ)
  (x : Rep.EquivariantValueFun A (Fin (N + 1) → G))

/-- The **transversal fibre sum** in `A` over the fibre of `(mk' U)^{×(N+1)}`
above `tbar`: `∑_{τ : (mk' U) ∘ τ = tbar} x τ`. -/
-- blueprint.tex profinite-cohom:deflation-chain (i ≤ -2, transversal-sum reconstitution)
-- Transparent wrapper: a name for one `Finset.sum` expression (PORT_STANDARD.md §3 rule 3).
@[implicit_reducible]
noncomputable def deflFiberSumRaw (tbar : Fin (N + 1) → G ⧸ U) : A :=
  ∑ τ : {τ : Fin (N + 1) → G // (fun i => QuotientGroup.mk' U (τ i)) = tbar},
    (x : (Fin (N + 1) → G) → A) τ.1

/-- Reindex the fibre above `tbar` by the `U`-action `τ ↦ s • τ` (well defined:
each fibre is a coset of `U^{N+1}`, invariant under left translation by `U`). -/
private def fibShiftEquiv (U : Subgroup G) [U.Normal] {N : ℕ}
    (tbar : Fin (N + 1) → G ⧸ U) (s : U) :
    {τ : Fin (N + 1) → G // (fun i => QuotientGroup.mk' U (τ i)) = tbar} ≃
      {τ : Fin (N + 1) → G // (fun i => QuotientGroup.mk' U (τ i)) = tbar} where
  toFun τ := ⟨(s : G) • τ.1, by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    have hs : QuotientGroup.mk' U (s : G) = 1 := by
      rw [QuotientGroup.mk'_apply]; exact (QuotientGroup.eq_one_iff _).2 s.2
    rw [hs, one_mul]; exact congrFun τ.2 i⟩
  invFun τ := ⟨(s : G)⁻¹ • τ.1, by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    have hs : QuotientGroup.mk' U ((s : G)⁻¹) = 1 := by
      rw [QuotientGroup.mk'_apply]; exact (QuotientGroup.eq_one_iff _).2 (U.inv_mem s.2)
    rw [hs, one_mul]; exact congrFun τ.2 i⟩
  left_inv τ := by apply Subtype.ext; simp [inv_smul_smul]
  right_inv τ := by apply Subtype.ext; simp [smul_inv_smul]

omit [Finite G] [DecidableEq G] in
/-- Pointwise API of `fibShiftEquiv`: it is left translation by `s` on the underlying tuple. -/
private lemma fibShiftEquiv_apply_coe (U : Subgroup G) [U.Normal] {N : ℕ}
    (tbar : Fin (N + 1) → G ⧸ U) (s : U)
    (τ : {τ : Fin (N + 1) → G // (fun i => QuotientGroup.mk' U (τ i)) = tbar}) :
    (fibShiftEquiv U tbar s τ : Fin (N + 1) → G) = (s : G) • (τ : Fin (N + 1) → G) :=
  rfl

omit [DecidableEq G] [DecidablePred (· ∈ U)] [Finite U] in
/-- **Deliverable 1.**  The transversal fibre sum is `U`-invariant, i.e. lies in
`A^U = (Rep.quotientToInvariants A U).V`. -/
-- blueprint.tex profinite-cohom:deflation-chain (fibre sum is U-fixed)
theorem deflFiberSumRaw_mem (tbar : Fin (N + 1) → G ⧸ U) :
    deflFiberSumRaw A U N x tbar ∈ Representation.invariants (A.ρ.comp U.subtype) := by
  rw [Representation.mem_invariants]
  intro s
  rw [MonoidHom.comp_apply, Subgroup.coe_subtype, deflFiberSumRaw, map_sum,
    ← Equiv.sum_comp (fibShiftEquiv U tbar s) (fun τ => (x : (Fin (N + 1) → G) → A) τ.1)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [fibShiftEquiv_apply_coe]
  exact (Rep.EquivariantValueFun.apply_smul x (s : G) τ.1).symm

/-- The deflated fibre-sum value, as an element of `A^U = (Rep.quotientToInvariants A U).V`. -/
noncomputable def deflFiberSumVal (tbar : Fin (N + 1) → G ⧸ U) : (Rep.quotientToInvariants A U).V :=
  ⟨deflFiberSumRaw A U N x tbar, deflFiberSumRaw_mem A U N x tbar⟩

/-- Reindex the fibre above `s` onto the fibre above `(mk' U g₀) • s` by
`τ ↦ g₀ • τ` (well defined since `mk' U (g₀ · τ i) = (mk' U g₀) · (mk' U (τ i))`). -/
private def fibTranslateEquiv (U : Subgroup G) [U.Normal] {N : ℕ}
    (s : Fin (N + 1) → G ⧸ U) (g₀ : G) :
    {τ : Fin (N + 1) → G // (fun i => QuotientGroup.mk' U (τ i)) = s} ≃
      {τ : Fin (N + 1) → G //
        (fun i => QuotientGroup.mk' U (τ i)) = QuotientGroup.mk' U g₀ • s} where
  toFun τ := ⟨g₀ • τ.1, by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    rw [congrFun τ.2 i]⟩
  invFun τ := ⟨g₀⁻¹ • τ.1, by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_inv]
    rw [congrFun τ.2 i]
    simp only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left]⟩
  left_inv τ := by apply Subtype.ext; simp [inv_smul_smul]
  right_inv τ := by apply Subtype.ext; simp [smul_inv_smul]

/-- **Deliverables 1 + 2.**  The deflated transversal fibre-sum value function
`xbar`, an equivariant `(G ⧸ U)`-value function valued in `A^U = Rep.quotientToInvariants A U`. -/
-- blueprint.tex profinite-cohom:deflation-chain (deflated value function `xbar`)
noncomputable def deflFiberSumFun :
    Rep.EquivariantValueFun (Rep.quotientToInvariants A U) (Fin (N + 1) → G ⧸ U) :=
  ⟨fun tbar => deflFiberSumVal A U N x tbar, by
    intro gbar s
    induction gbar using QuotientGroup.induction_on with
    | H g₀ =>
      apply Subtype.ext
      change deflFiberSumRaw A U N x (QuotientGroup.mk' U g₀ • s)
          = A.ρ g₀ (deflFiberSumRaw A U N x s)
      unfold deflFiberSumRaw
      rw [map_sum, ← Equiv.sum_comp (fibTranslateEquiv U s g₀)
        (fun τ => (x : (Fin (N + 1) → G) → A) τ.1)]
      refine Finset.sum_congr rfl fun τ _ => ?_
      change (x : (Fin (N + 1) → G) → A) (g₀ • τ.1)
          = A.ρ g₀ ((x : (Fin (N + 1) → G) → A) τ.1)
      exact x.2 g₀ τ.1⟩

omit [DecidableEq G] [DecidablePred (· ∈ U)] [Finite U] in
/-- **Deliverable 3.**  Value lemma: the underlying value of `deflFiberSumFun`
at `tbar` is the transversal fibre sum `∑_{τ ↦ tbar} x τ`. -/
-- blueprint.tex profinite-cohom:deflation-chain (value of `xbar`)
theorem deflFiberSumFun_apply (tbar : Fin (N + 1) → G ⧸ U) :
    (((deflFiberSumFun A U N x : (Fin (N + 1) → G ⧸ U) → (Rep.quotientToInvariants A U)) tbar
        : Rep.quotientToInvariants A U) : A)
      = ∑ τ : {τ : Fin (N + 1) → G // (fun i => QuotientGroup.mk' U (τ i)) = tbar},
          (x : (Fin (N + 1) → G) → A) τ.1 :=
  rfl

omit [DecidableEq G] [DecidablePred (· ∈ U)] [Finite U] in
/-- Value lemma in folded form: the underlying value of `deflFiberSumFun` at `tbar` is
`deflFiberSumRaw A U N x tbar`.  Consumers stated in terms of `deflFiberSumRaw` rewrite with
this instead of unfolding `deflFiberSumFun`/`deflFiberSumVal`. -/
theorem deflFiberSumFun_apply_eq_raw (tbar : Fin (N + 1) → G ⧸ U) :
    (((deflFiberSumFun A U N x : (Fin (N + 1) → G ⧸ U) → (Rep.quotientToInvariants A U)) tbar
        : Rep.quotientToInvariants A U) : A) = deflFiberSumRaw A U N x tbar :=
  rfl

/-- **Converse of `IsCompleteResolutionCocycle.insertNth_sum`.**  A value function
`y` is a complete-resolution cocycle as soon as, for every `c`, the alternating
`insertNth` sum vanishes.  Stated for an arbitrary finite group `H` so it applies
both to `G` and to the quotient `G ⧸ U`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11), converse of insertNth-sum
theorem isCompleteResolutionCocycle_of_insertNth_sum {H : Type u} [Group H] [Finite H]
    [DecidableEq H]
    (B : Rep.{u, u, u} k H) (m : ℕ)
    (y : Rep.EquivariantValueFun B (Fin (m + 2) → H))
    (h : ∀ c : Fin (m + 1) → H,
        (∑ p : Fin (m + 2), ∑ g : H,
          (-1 : k) ^ (p : ℕ) • (y : (Fin (m + 2) → H) → B) (Fin.insertNth p g c)) = 0) :
    TateCohomology.IsCompleteResolutionCocycle B (m + 1) y := by
  classical
  set g₀ := (Rep.ofMulActionValueEquiv B (Fin (m + 2) → H)).symm y with hg₀
  have hf : (TateCohomology.dualStandardComplexValueEquiv B (m + 1)).symm y
      = (TateCohomology.dualStandardComplex_xIso k H (m + 1)).hom ≫ g₀ := by
    rw [TateCohomology.dualStandardComplexValueEquiv, LinearEquiv.symm_trans_apply,
      Linear.homCongr_symm_apply]
    simp [hg₀]
  have hprev : (ComplexShape.up ℕ).prev (m + 1) = m := CochainComplex.prev_nat_succ m
  rw [TateCohomology.isCompleteResolutionCocycle_iff, hprev, hf]
  have key : ((TateCohomology.dualStandardComplex_xIso k H m).inv
        ≫ (TateCohomology.dualStandardComplex k H).d m (m + 1)
        ≫ (TateCohomology.dualStandardComplex_xIso k H (m + 1)).hom) ≫ g₀ = 0 := by
    apply (Rep.ofMulActionValueEquiv B (Fin (m + 1) → H)).injective
    rw [map_zero]
    apply Subtype.ext
    funext c
    rw [Rep.ofMulActionValueEquiv_apply_coe, Submodule.coe_zero, Pi.zero_apply, Rep.hom_comp,
      Representation.IntertwiningMap.comp_apply,
      TateCohomology.dualStandardComplex_xIso_conj_d, map_sum]
    rw [show (0 : B) = ∑ p : Fin (m + 2), ∑ g : H,
        (-1 : k) ^ (p : ℕ) • (y : (Fin (m + 2) → H) → B) (Fin.insertNth p g c) from (h c).symm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    -- BUMP (B.1): no `MonoidAlgebra.smul_single_one`; `smul_single'` + `mul_one`.
    rw [show (MonoidAlgebra.single (Fin.insertNth p g c) ((-1 : k) ^ (p : ℕ))
          : MonoidAlgebra k (Fin (m + 2) → H))
        = (-1 : k) ^ (p : ℕ) • MonoidAlgebra.single (Fin.insertNth p g c) (1 : k) by
          rw [MonoidAlgebra.smul_single', mul_one],
      map_smul, hg₀, Rep.ofMulActionValueEquiv_symm_hom_single]
  have hrw : (TateCohomology.dualStandardComplex k H).d m (m + 1)
        ≫ (TateCohomology.dualStandardComplex_xIso k H (m + 1)).hom ≫ g₀
      = (TateCohomology.dualStandardComplex_xIso k H m).hom ≫
          (((TateCohomology.dualStandardComplex_xIso k H m).inv
            ≫ (TateCohomology.dualStandardComplex k H).d m (m + 1)
            ≫ (TateCohomology.dualStandardComplex_xIso k H (m + 1)).hom) ≫ g₀) := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [hrw, key, Limits.comp_zero]

-- `[DecidablePred (· ∈ U)]` is an explicit binder of the `port-source` statement (rule 5 keeps
-- it); TechDebt Part I §12 (`unusedDecidableInType`) sanctions this scoped suppression.
set_option linter.unusedDecidableInType false in
/-- **Step lemma (`A`-level alternating fibre-sum identity).**  For a
complete-resolution cocycle value function `x` on `G`, the alternating
`insertNth` sum of the *raw* transversal fibre sums over the fibre of the
quotient vanishes.  This is the arithmetic heart of
`isCompleteResolutionCocycle_deflFiberSumFun`: it reindexes each fibre by
`τ = insertNth p g c` and collapses to the cocycle relation
`IsCompleteResolutionCocycle.insertNth_sum` on `G`. -/
-- blueprint.tex profinite-cohom:deflation-chain (i ≤ -2, fibre-sum alternating identity)
private theorem deflFiberSumRaw_insertNth_alternating
    {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
    (A : Rep.{u, u, u} k G) (U : Subgroup G) [U.Normal] [DecidablePred (· ∈ U)] [Finite U]
    [DecidableEq (G ⧸ U)] (m : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (m + 2) → G))
    (hx : TateCohomology.IsCompleteResolutionCocycle A (m + 1) x)
    (cbar : Fin (m + 1) → G ⧸ U) :
    (∑ p : Fin (m + 2), ∑ gbar : G ⧸ U,
        (-1 : k) ^ (p : ℕ) •
          deflFiberSumRaw A U (m + 1) x (Fin.insertNth p gbar cbar)) = 0 := by
  -- Long proof (≈85 lines), the three questions.  (1) Necessary?  Yes: three distinct steps —
  -- fibre sum → `if`-sum over all tuples (`stepA`), collapse of the `gbar`-sum (`stepB`), and the
  -- reindexing `τ = insertNth p g c` with two sum swaps (`main`) — before the cocycle relation
  -- `IsCompleteResolutionCocycle.insertNth_sum` closes it.  (2) Extraction: the fibre
  -- characterisation of `insertNth` (14 lines at `port-source`) is now Mathlib's
  -- `Fin.eq_insertNth_iff`; what remains is specific to this sum.  Construction: `deflFiberSumRaw`
  -- is the blueprint's transversal sum over the fibre subtype; an `if`-sum definition would only
  -- move `stepA` into the value lemma.  (3) Strategy: direct reindexing, not circular.
  classical
  -- Step A: rewrite each fibre sum as an if-sum over *all* `τ`.
  have stepA : ∀ t : Fin (m + 2) → G ⧸ U,
      deflFiberSumRaw A U (m + 1) x t
        = ∑ τ : Fin (m + 2) → G,
            if (fun i => QuotientGroup.mk' U (τ i)) = t
              then (x : (Fin (m + 2) → G) → A) τ else 0 := by
    intro t
    rw [deflFiberSumRaw, ← Finset.sum_filter]
    -- BUMP (A.1): plain `simp` rewrites `mk'` inside the filter predicate before
    -- `Finset.mem_filter` can fire (instance no longer unifies); use the targeted set.
    exact (Finset.sum_subtype _
      (fun τ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun τ => (x : (Fin (m + 2) → G) → A) τ)).symm
  -- Step B: collapse the inner `∑ gbar` using `Fin.eq_insertNth_iff`.
  have stepB : ∀ (p : Fin (m + 2)) (τ : Fin (m + 2) → G),
      (∑ gbar : G ⧸ U, (-1 : k) ^ (p : ℕ) •
          (if (fun i => QuotientGroup.mk' U (τ i)) = Fin.insertNth p gbar cbar
            then (x : (Fin (m + 2) → G) → A) τ else 0))
        = if (fun j => QuotientGroup.mk' U (τ (p.succAbove j))) = cbar
            then (-1 : k) ^ (p : ℕ) • (x : (Fin (m + 2) → G) → A) τ else 0 := by
    intro p τ
    have hiff : ∀ gbar : G ⧸ U,
        ((fun i => QuotientGroup.mk' U (τ i)) = Fin.insertNth p gbar cbar)
          ↔ (QuotientGroup.mk' U (τ p) = gbar
              ∧ (fun j => QuotientGroup.mk' U (τ (p.succAbove j))) = cbar) := fun gbar => by
      rw [Fin.eq_insertNth_iff, funext_iff, funext_iff]
      simp only [Fin.removeNth_apply]
    simp_rw [hiff, smul_ite, smul_zero]
    by_cases hc : (fun j => QuotientGroup.mk' U (τ (p.succAbove j))) = cbar
    · rw [ite_eq_left hc]
      have hand : ∀ gbar : G ⧸ U,
          (QuotientGroup.mk' U (τ p) = gbar
            ∧ (fun j => QuotientGroup.mk' U (τ (p.succAbove j))) = cbar)
            ↔ QuotientGroup.mk' U (τ p) = gbar := fun gbar => and_iff_left hc
      simp_rw [hand]
      exact Fintype.sum_ite_eq (QuotientGroup.mk' U (τ p))
        (fun _ => (-1 : k) ^ (p : ℕ) • (x : (Fin (m + 2) → G) → A) τ)
    · rw [ite_eq_right hc]
      refine Finset.sum_eq_zero fun gbar _ => ?_
      rw [ite_eq_right (fun hcon => hc hcon.2)]
  -- Combine and reindex `τ = insertNth p g c`, then reorder to make `c` outermost.
  have main :
      (∑ p : Fin (m + 2), ∑ gbar : G ⧸ U,
          (-1 : k) ^ (p : ℕ) • deflFiberSumRaw A U (m + 1) x (Fin.insertNth p gbar cbar))
        = ∑ c' : Fin (m + 1) → G,
            if (fun j => QuotientGroup.mk' U (c' j)) = cbar then
              (∑ p : Fin (m + 2), ∑ g : G,
                (-1 : k) ^ (p : ℕ) • (x : (Fin (m + 2) → G) → A) (Fin.insertNth p g c'))
            else 0 := by
    calc
      (∑ p : Fin (m + 2), ∑ gbar : G ⧸ U,
          (-1 : k) ^ (p : ℕ) • deflFiberSumRaw A U (m + 1) x (Fin.insertNth p gbar cbar))
          = ∑ p : Fin (m + 2), ∑ c' : Fin (m + 1) → G,
              if (fun j => QuotientGroup.mk' U (c' j)) = cbar then
                (∑ g : G, (-1 : k) ^ (p : ℕ) • (x : (Fin (m + 2) → G) → A)
                  (Fin.insertNth p g c'))
              else 0 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            simp_rw [stepA, Finset.smul_sum]
            rw [Finset.sum_comm]
            simp_rw [stepB p]
            rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => G) p),
              Fintype.sum_prod_type]
            simp only [Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_succAbove]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c' _ => ?_
            by_cases hcc : (fun j => QuotientGroup.mk' U (c' j)) = cbar
            · simp only [ite_eq_left hcc]
            · simp only [ite_eq_right hcc, Finset.sum_const_zero]
      _ = ∑ c' : Fin (m + 1) → G,
            if (fun j => QuotientGroup.mk' U (c' j)) = cbar then
              (∑ p : Fin (m + 2), ∑ g : G,
                (-1 : k) ^ (p : ℕ) • (x : (Fin (m + 2) → G) → A) (Fin.insertNth p g c'))
            else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c' _ => ?_
            by_cases hcc : (fun j => QuotientGroup.mk' U (c' j)) = cbar
            · simp only [ite_eq_left hcc]
            · simp only [ite_eq_right hcc, Finset.sum_const_zero]
  rw [main]
  refine Finset.sum_eq_zero fun c' _ => ?_
  by_cases hcc : (fun j => QuotientGroup.mk' U (c' j)) = cbar
  · rw [ite_eq_left hcc]
    have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
    exact TateCohomology.IsCompleteResolutionCocycle.insertNth_sum A (m + 1) x hx c'
  · rw [ite_eq_right hcc]

-- `[DecidablePred (· ∈ U)]` is an explicit binder of the `port-source` statement (rule 5 keeps
-- it); TechDebt Part I §12 (`unusedDecidableInType`) sanctions this scoped suppression.
set_option linter.unusedDecidableInType false in
/-- **Step lemma (`Rep.quotientToInvariants`-level alternating fibre-sum identity).**  The
`Rep.quotientToInvariants A U`-valued version of `deflFiberSumRaw_insertNth_alternating`,
obtained by pushing the identity through the injective submodule inclusion
`Aᵁ ↪ A`.  This is precisely the hypothesis needed to invoke the converse
`isCompleteResolutionCocycle_of_insertNth_sum`. -/
-- blueprint.tex profinite-cohom:deflation-chain (i ≤ -2, fibre-sum alternating identity, Aᵁ)
private theorem deflFiberSumFun_insertNth_alternating
    {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
    (A : Rep.{u, u, u} k G) (U : Subgroup G) [U.Normal] [DecidablePred (· ∈ U)] [Finite U]
    [DecidableEq (G ⧸ U)] (m : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (m + 2) → G))
    (hx : TateCohomology.IsCompleteResolutionCocycle A (m + 1) x)
    (cbar : Fin (m + 1) → G ⧸ U) :
    (∑ p : Fin (m + 2), ∑ gbar : G ⧸ U,
        (-1 : k) ^ (p : ℕ) •
          (deflFiberSumFun A U (m + 1) x :
            (Fin (m + 2) → G ⧸ U) → (Rep.quotientToInvariants A U))
            (Fin.insertNth p gbar cbar)) = 0 := by
  classical
  apply (Representation.invariants (A.ρ.comp U.subtype)).injective_subtype
  rw [map_zero, map_sum, ← deflFiberSumRaw_insertNth_alternating A U m x hx cbar]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul, Submodule.coe_subtype, deflFiberSumFun_apply_eq_raw]

-- `[DecidablePred (· ∈ U)]` is an explicit binder of the `port-source` statement (rule 5 keeps
-- it); TechDebt Part I §12 (`unusedDecidableInType`) sanctions this scoped suppression.
set_option linter.unusedDecidableInType false in
/-- **`m+1` layer of `isCompleteResolutionCocycle_deflFiberSumFun`.**  Stated with
the index in `m + 1` normal form (rather than `Nat.succ m`) so that the converse
`isCompleteResolutionCocycle_of_insertNth_sum` applies by a *syntactic* match of the folded
`IsCompleteResolutionCocycle` head.  (`port-source` inlined the converse's proof here because
applying it over the hand-built `fixedRep A U` diverged in `whnf`; over Mathlib's
`Rep.quotientToInvariants A U` the direct application elaborates.) -/
-- blueprint.tex profinite-cohom:deflation-chain (i ≤ -2, m+1 layer)
private theorem isCompleteResolutionCocycle_deflFiberSumFun_succ
    {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
    (A : Rep.{u, u, u} k G) (U : Subgroup G) [U.Normal] [DecidablePred (· ∈ U)] [Finite U]
    [DecidableEq (G ⧸ U)] (m : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (m + 2) → G))
    (hx : TateCohomology.IsCompleteResolutionCocycle A (m + 1) x) :
    TateCohomology.IsCompleteResolutionCocycle (Rep.quotientToInvariants A U) (m + 1)
      (deflFiberSumFun A U (m + 1) x) :=
  isCompleteResolutionCocycle_of_insertNth_sum (Rep.quotientToInvariants A U) m
    (deflFiberSumFun A U (m + 1) x) (deflFiberSumFun_insertNth_alternating A U m x hx)

open TateCohomology in
omit [DecidablePred (· ∈ U)] in
/-- **The deflated fibre-sum value function is a complete-resolution cocycle.**

For `N = 0` the cocycle condition is vacuous (the incoming dual differential
vanishes by the cochain-complex shape).  For `N = m+1` the cocycle condition
reduces, by the reusable converse `isCompleteResolutionCocycle_of_insertNth_sum`
(proved in this file), to the alternating fibre-sum identity
`∑ p ∑ gbar (-1)^p • (deflFiberSumFun A U (m+1) x) (insertNth p gbar cbar) = 0`
in `Rep.quotientToInvariants A U`, which is deferred to `profinite-cup-1-1-1-6-2-1`. -/
-- blueprint.tex profinite-cohom:deflation-chain (i ≤ -2, deflation carries cocycles to cocycles)
theorem isCompleteResolutionCocycle_deflFiberSumFun
    (hx : TateCohomology.IsCompleteResolutionCocycle A N x) :
    TateCohomology.IsCompleteResolutionCocycle (Rep.quotientToInvariants A U) N
      (deflFiberSumFun A U N x) := by
  classical
  rcases N with _ | m
  · rw [TateCohomology.isCompleteResolutionCocycle_iff,
      (TateCohomology.dualStandardComplex k (G ⧸ U)).shape ((ComplexShape.up ℕ).prev 0) 0
        (by simp [ComplexShape.up_Rel]), Limits.zero_comp]
  · -- reduces via `isCompleteResolutionCocycle_of_insertNth_sum` to the alternating
    -- fibre-sum identity `deflFiberSumFun_insertNth_alternating`; see the `_succ` layer.
    exact isCompleteResolutionCocycle_deflFiberSumFun_succ A U m x hx

/-- **Elaboration witness (`profinite-cup-1-1-1-6-3-0`).**  The Tate class of the
deflated transversal fibre-sum value function, i.e. the target term of the
deliverable `deflation_tateNegClass_fiberwise` / `profinite-cup-1-1-1-6-3`.

This definition exists to certify that
`groupCohomology.tateNegClass (Rep.quotientToInvariants A U) N (deflFiberSumFun A U N x) _`
*elaborates* within a normal heartbeat budget.  The earlier definition of
`deflFiberSumRaw`/`deflFiberSumVal`/`deflFiberSumFun` under `open scoped Classical`
baked `Classical`-derived `Fintype`/`DecidableEq` instances (and a
`Fintype.ofFinite (G ⧸ U)`) into the fibre-sum, which formed an instance *diamond*
against the ambient `[DecidablePred (· ∈ U)]`-derived `QuotientGroup.fintype` /
`[DecidableEq (G ⧸ U)]` that `tateNegClass` (via `reduce`/`reduceCycle`) forces:
the resulting `isDefEq`/`whnf` did not terminate at any heartbeat bound.  Making
the fibre-sum definitions take those decidability/finiteness instances explicitly
(matching the consumer context in `DeflationTateNeg.lean` / `Basic.lean`) removes
the diamond, so the term below elaborates. -/
-- blueprint.tex profinite-cohom:deflation-chain (i ≤ -2, class of the fibre-sum value fn)
noncomputable def deflFiberSumTateClass [NeZero N]
    (hx : TateCohomology.IsCompleteResolutionCocycle A N x) :
    tateCohomology (Rep.quotientToInvariants A U) (Int.negSucc N) :=
  groupCohomology.tateNegClass (Rep.quotientToInvariants A U) N (deflFiberSumFun A U N x)
    (isCompleteResolutionCocycle_deflFiberSumFun A U N x hx)

/-! ### Deflation on the Tate class equals the class of the fibre-sum function

(`profinite-cup-1-1-1-6-3`, blueprint `profinite-cohom:deflation-chain`, `i ≤ -2`).

The deliverable identifies the class-level image of `tateNegClass A N x hx` under
`deflation A U (Int.negSucc N)` with the Tate class of the deflated transversal
fibre-sum value function `deflFiberSumFun A U N x`.

The proof is a machine-checked reduction that performs the genuine content of the
already-proved `xOfZ`-form lemma `deflation_tateNegClass`
(`CFT/ProfiniteCup/DeflationTateNeg.lean`):

* `exists_normRep_deflFiberSum` represents the arbitrary cocycle class
  `tateNegClass A N x hx` by a **norm representative** in `xOfZ A N z` form (the
  bridge is modelled on `exists_tateNegClass` in `Basic.lean`, which already picks a
  cycle representative and homogenises via `Psi`/`Phi_Psi`, adapted to land on an
  `xOfZ` norm representative through `homNorm`);
* `deflation_tateNegClass` then computes the deflated class as
  `tateNegClass (Rep.quotientToInvariants A U) N`
  `  (xOfZ (Rep.quotientToInvariants A U) N (deflZ A U N z)) …`
  — this
  is the lossy step actually discharged by the glue proof below;
* `tateNegClass_xOfZ_eq_deflFiberSum` identifies that `xOfZ` value function with
  `deflFiberSumFun`: on lifted arguments the inner `U`-sums reconstitute
  `N_G z = x`, each fibre being a coset of `U^{N+1}` reparametrised fibrewise by
  `N_{G/U} ∘ (α*, (N_U)_*)`.

The two structural helpers are stated faithfully here and deferred to proof
children `profinite-cup-1-1-1-6-3-1` and `profinite-cup-1-1-1-6-3-2`. -/

/-- The deflated (non-equivariant) cochain linear map attached to a norm
representative `z`, i.e. `N_{G/U} ∘ z ∘ α*`. -/
-- blueprint.tex profinite-cohom:deflation-chain (deflated norm-representative cochain)
@[implicit_reducible]
noncomputable def deflZ (z : (negTerm k G (N + 1)).V →ₗ[k] A.V) :
    (negTerm k (G ⧸ U) (N + 1)).V →ₗ[k] (Rep.quotientToInvariants A U).V :=
  (normToInvariants A U).comp (z.comp (alphaNeg U (N + 1)).hom.toLinearMap)

omit [DecidableEq G] in
/-- **Norm surjectivity on the permutation module `negTerm`**
(`profinite-cup-1-1-1-6-3-1-1`).  Since `negTerm k G i = Rep.ofMulAction k G
(Fin i → G)` is the permutation module on the *free* `G`-set `Fin i → G` (the
diagonal left-translation action is free), the norm map
`homNorm (negTerm k G i) A : (V →ₗ[k] A.V) → (negTerm k G i ⟶ A)` is surjective:
every `G`-equivariant map `negTerm k G i ⟶ A` is the norm `N_G z` of a
non-equivariant cochain `z` supported on a set of orbit representatives. -/
-- blueprint.tex profinite-cohom:deflation-chain (norm surjectivity on the free permutation module)
theorem homNorm_negTerm_surjective (i : ℕ) [NeZero i] :
    Function.Surjective (ContinuousCohomology.homNorm (negTerm k G i) A) := by
  -- Long proof (≈60 lines), the three questions.  (1) Necessary?  Yes: an explicit preimage of
  -- the norm on the free permutation module (supported on orbit representatives `t 0 = 1`),
  -- checked on the basis: a one-term collapse of the norm sum and an equivariance step.
  -- (2) Extraction: the general fact (the norm `Hom_k(k[S], A) → Hom_G(k[S], A)` is surjective for
  -- a free `G`-set `S`) is not in Mathlib; it would be the lemma to upstream, and this proof is its
  -- only consumer here.  No construction is wrong.  (3) Strategy: the standard orbit-section
  -- argument; not circular.
  classical
  -- The action of `G` on `Fin i → G` by `g • t = fun j => g * t j` is free for `i ≥ 1`
  -- (`[NeZero i]` gives the index `(0 : Fin i)`, and `g * t 0 = t 0 ⟹ g = 1`).  A canonical
  -- orbit representative of `t` is `(t 0)⁻¹ • t` (whose `0`-coordinate is `1`), with the unique
  -- carrying group element `t 0`.  Define the non-equivariant cochain `z` to agree with `f` on
  -- basis vectors `single t 1` with `t 0 = 1` (the representatives) and `0` elsewhere; then the
  -- norm `N_G z` reconstructs `f` orbit-by-orbit.
  intro f
  set f' : (negTerm k G i).V →ₗ[k] A.V := f.hom.toLinearMap with hf'
  -- BUMP (B.1): `k[Fin i → G]` is a one-field structure; build the cochain with the
  -- `Finsupp` API and precompose with `MonoidAlgebra.coeffLinearEquiv`.
  refine ⟨Finsupp.linearCombination k
      (fun t : Fin i → G => if t 0 = 1 then f' (MonoidAlgebra.single t 1) else 0) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap, ?_⟩
  set z : (negTerm k G i).V →ₗ[k] A.V :=
    Finsupp.linearCombination k
      (fun t : Fin i → G => if t 0 = 1 then f' (MonoidAlgebra.single t 1) else 0) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap with hz
  -- Reduce to equality of underlying linear maps, checked on the basis `single a b`.
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  rw [ContinuousCohomology.homNorm_apply,
    ContinuousCohomology.homNormMor_toLinearMap]
  refine MonoidAlgebra.lhom_ext' fun a => LinearMap.ext fun b => ?_
  simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply]
  -- Expand the internal-hom norm on the basis element into an explicit finite sum over `G`.
  have hρ : ∀ (g : G) (s : Fin i → G) (c : k),
      (negTerm k G i).ρ g (MonoidAlgebra.single s c) = MonoidAlgebra.single (g • s) c :=
    fun g s c =>
    Representation.ofMulAction_single g s c
  have hnorm : Representation.norm (Representation.linHom (negTerm k G i).ρ A.ρ) z
        (MonoidAlgebra.single a b)
      = ∑ g : G, A.ρ g (z ((negTerm k G i).ρ g⁻¹ (MonoidAlgebra.single a b))) := by
    rw [Representation.norm]
    simp only [LinearMap.sum_apply, Representation.linHom_apply, LinearMap.comp_apply]
  rw [hnorm]
  -- Only the group element `g = a 0` carries a representative into `a`; all others vanish.
  have hsum : (∑ g : G, A.ρ g (z ((negTerm k G i).ρ g⁻¹ (MonoidAlgebra.single a b))))
      = A.ρ (a 0) (z ((negTerm k G i).ρ (a 0)⁻¹ (MonoidAlgebra.single a b))) := by
    refine Finset.sum_eq_single (a 0) (fun g _ hg => ?_) (fun h => absurd (Finset.mem_univ _) h)
    rw [hρ, hz, LinearMap.comp_apply, LinearEquiv.coe_coe,
      MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
      Finsupp.linearCombination_single]
    have hne : (g⁻¹ • a) 0 ≠ 1 := by
      simp only [Pi.smul_apply, smul_eq_mul]
      intro hcontra
      exact hg (by rw [← mul_one g, ← hcontra, mul_inv_cancel_left])
    rw [ite_eq_right hne, smul_zero, map_zero]
  rw [hsum, hρ, hz, LinearMap.comp_apply, LinearEquiv.coe_coe,
    MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single]
  -- `((a 0)⁻¹ • a) 0 = 1`, so we are on the representative branch.
  have hrep0 : ((a 0)⁻¹ • a) 0 = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel]
  rw [ite_eq_left hrep0, map_smul]
  -- Equivariance of `f` closes the orbit: `A.ρ (a 0) (f' (single r 1)) = f' (single (a 0 • r) 1)`.
  have hcomm : A.ρ (a 0) (f' (MonoidAlgebra.single ((a 0)⁻¹ • a) 1))
      = f' (MonoidAlgebra.single (a 0 • (a 0)⁻¹ • a) 1) := by
    rw [hf', ← hρ (a 0) ((a 0)⁻¹ • a) 1]
    exact (Rep.hom_comm_apply f (a 0) (MonoidAlgebra.single ((a 0)⁻¹ • a) 1)).symm
  rw [hcomm, smul_smul, mul_inv_cancel, one_smul, hf']
  -- Finally `f' (single a b) = b • f' (single a 1)`.
  rw [← map_smul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- **Boundary cocycle preservation** (`profinite-cup-1-1-1-6-3-1-2-1`), `N = 1`
(Tate `-2`).  The `N = 1` case of `isCompleteResolutionCocycle_xOfZ_deflZ`: the
truncated-Hom differential does not reach the boundary term, so the cocycle
condition on `deflZ A U 1 z` must be established directly on the inhomogeneous
chains via `homNormOneChain_eq_reduce`/`reduce_d_eq_zero_iff` and the chain-level
compatibility of the deflation with the degree-`0` boundary. -/
-- blueprint.tex profinite-cohom:deflation-chain (deflation carries norm rep to a cocycle, n = 1)
theorem isCompleteResolutionCocycle_xOfZ_deflZ_one
    (z : (negTerm k G 2).V →ₗ[k] A.V)
    (hz : TateCohomology.IsCompleteResolutionCocycle A 1 (xOfZ A 1 z)) :
    TateCohomology.IsCompleteResolutionCocycle (Rep.quotientToInvariants A U) 1
      (xOfZ (Rep.quotientToInvariants A U) 1 (deflZ A U 1 z)) := by
  -- Long proof (≈45 lines), the three questions.  (1) Necessary?  Mostly: reduce to the
  -- inhomogeneous boundary (`reduce_d_eq_zero_iff`), identify the deflated chain (`hchain`), and
  -- chain-map naturality.  (2) Extraction: `hchain` repeats the identically named step of
  -- `deflationTateNeg_homNormTruncClassOne` in `DeflationTateNeg.lean`; a shared lemma there
  -- would be a new declaration in a landed module (left for a later cleanup).  No construction is
  -- wrong (`deflShifted`, `deflZ` are tagged wrappers).  (3) Strategy: the blueprint's; not
  -- circular.
  classical
  -- Unfold `deflZ` to the explicit deflated cochain so it matches the
  -- `deflHomDeg_homNorm` normal form used below.
  unfold deflZ
  -- The cocycle condition on the deflated norm representative is, via
  -- `reduce_d_eq_zero_iff`, the vanishing of the inhomogeneous degree-`0`
  -- differential on `reduce (Rep.quotientToInvariants A U) 1
  -- (xOfZ (Rep.quotientToInvariants A U) 1 (deflZ A U 1 z))`.
  rw [← TateCohomology.reduce_d_eq_zero_iff,
    ← ContinuousCohomology.homNormOneChain_eq_reduce (Rep.quotientToInvariants A U)
      ((normToInvariants A U).comp (z.comp (alphaNeg U (1 + 1)).hom.toLinearMap))]
  -- Identify the deflated norm chain as the image of the source norm chain under
  -- the deflation chainsMap in degree `1` (`deflShifted_f_eq` at the truncation
  -- edge `m = 0`, combined with `deflHomDeg_homNorm`).
  have hchain : ((groupHomology.chainsMap (QuotientGroup.mk' U)
          (ContinuousCohomology.deflCoeff A U)).f 1).hom
        (ContinuousCohomology.truncHomTermLEquiv A 0
          (ContinuousCohomology.homNorm (negTerm k G 2) A z))
      = ContinuousCohomology.truncHomTermLEquiv (Rep.quotientToInvariants A U) 0
          (ContinuousCohomology.homNorm (negTerm k (G ⧸ U) 2) (Rep.quotientToInvariants A U)
            ((normToInvariants A U).comp (z.comp (alphaNeg U (1 + 1)).hom.toLinearMap))) := by
    rw [← ContinuousCohomology.deflShifted_f_eq A U 0]
    simp only [deflShifted, HomologicalComplex.comp_f, truncHomComplexIso_hom_f,
      truncHomComplexIso_inv_f, ModuleCat.hom_comp, LinearMap.comp_apply, deflCochain,
      ModuleCat.hom_ofHom]
    rw [← truncHomTermIso_hom_apply A 0, Iso.hom_inv_id_apply,
      ContinuousCohomology.deflHomDeg_homNorm A U 2 z, truncHomTermIso_hom_apply]
  rw [← hchain]
  -- Chain-map naturality: `d ∘ (chainsMap).f 1 = (chainsMap).f 0 ∘ d`.
  have hcomm := (groupHomology.chainsMap (QuotientGroup.mk' U)
      (ContinuousCohomology.deflCoeff A U)).comm 1 ((ComplexShape.down ℕ).next 1)
  have happ := congrArg (fun ψ : (groupHomology.inhomogeneousChains A).X 1 ⟶
      (groupHomology.inhomogeneousChains (Rep.quotientToInvariants A U)).X
        ((ComplexShape.down ℕ).next 1) =>
        ψ.hom (ContinuousCohomology.truncHomTermLEquiv A 0
          (ContinuousCohomology.homNorm (negTerm k G 2) A z))) hcomm
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  -- The source norm chain is `reduce A 1 (xOfZ A 1 z)`, whose boundary vanishes by `hz`.
  have hsrc : (groupHomology.inhomogeneousChains A).d 1 ((ComplexShape.down ℕ).next 1)
        (ContinuousCohomology.truncHomTermLEquiv A 0
          (ContinuousCohomology.homNorm (negTerm k G 2) A z)) = 0 := by
    rw [ContinuousCohomology.homNormOneChain_eq_reduce A z]
    exact (TateCohomology.reduce_d_eq_zero_iff A 1 (xOfZ A 1 z)).mpr hz
  rw [happ, hsrc, map_zero]

/-- **Deflation carries the norm representative to a cocycle**
(`profinite-cup-1-1-1-6-3-1-2`).  If the norm-representative value function
`xOfZ A N z` is a complete-resolution cocycle, then so is the deflated norm
representative `xOfZ (Rep.quotientToInvariants A U) N (deflZ A U N z)`, because
`homNorm (negTerm k (G⧸U) (N+1)) (Rep.quotientToInvariants A U) (deflZ A U N z)` is the image of
the truncated-Hom cycle `homNorm (negTerm k G (N+1)) A z` under the chain map
`deflHomDeg` (`deflHomDeg_homNorm`), hence again a cycle. -/
-- blueprint.tex profinite-cohom:deflation-chain (deflation carries norm rep to a cocycle)
theorem isCompleteResolutionCocycle_xOfZ_deflZ [NeZero N]
    (z : (negTerm k G (N + 1)).V →ₗ[k] A.V)
    (hz : TateCohomology.IsCompleteResolutionCocycle A N (xOfZ A N z)) :
    TateCohomology.IsCompleteResolutionCocycle (Rep.quotientToInvariants A U) N
      (xOfZ (Rep.quotientToInvariants A U) N (deflZ A U N z)) := by
  obtain rfl | ⟨m, rfl⟩ : N = 1 ∨ ∃ m, N = m + 2 := by
    rcases N with _ | _ | m
    · exact absurd rfl (NeZero.ne (0 : ℕ))
    · exact Or.inl rfl
    · exact Or.inr ⟨m, rfl⟩
  · -- Boundary `N = 1` (Tate `-2`): chain-level cocycle preservation at the
    -- truncation edge, deferred to `profinite-cup-1-1-1-6-3-1-2-1`.
    exact isCompleteResolutionCocycle_xOfZ_deflZ_one A U z hz
  · -- `N = m + 2 ≥ 2`: push the truncated-Hom cycle through the chain map
    -- `deflCochain` (degreewise `deflHomDeg`) and re-apply
    -- `isCompleteResolutionCocycle_xOfZ`.
    have hzc : IsTruncHomCycle A m z := isTruncHomCycle_of_cocycle A m z hz
    have hzc' : IsTruncHomCycle (Rep.quotientToInvariants A U) m (deflZ A U (m + 2) z) := by
      -- The deflated norm representative is the image of `homNorm z` under
      -- `deflHomDeg`, and `deflHomDeg` commutes with `truncHomD`.
      rw [isTruncHomCycle_iff, show ContinuousCohomology.homNorm (negTerm k (G ⧸ U) (m + 1 + 2))
            (Rep.quotientToInvariants A U)
            (deflZ A U (m + 2) z)
          = ContinuousCohomology.deflHomDeg A U (m + 1 + 2)
              (ContinuousCohomology.homNorm (negTerm k G (m + 1 + 2)) A z) from
        (ContinuousCohomology.deflHomDeg_homNorm A U (m + 1 + 2) z).symm]
      -- Rewrite as the composite `deflHomDeg ≫ truncHomD` applied to `homNorm z`,
      -- then apply the cochain-map identity `deflCochain_comm`.
      rw [← ModuleCat.hom_ofHom (ContinuousCohomology.deflHomDeg A U (m + 1 + 2)),
        ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        ContinuousCohomology.deflCochain_comm A U m, ModuleCat.hom_comp, LinearMap.comp_apply,
        (isTruncHomCycle_iff A m z).1 hzc, map_zero]
    exact isCompleteResolutionCocycle_xOfZ (Rep.quotientToInvariants A U) m
      (deflZ A U (m + 2) z) hzc'

/-- **Norm-representative bridge** (`profinite-cup-1-1-1-6-3-1`).  Every class
`tateNegClass A N x hx` is represented by an `xOfZ`-form norm representative
`xOfZ A N z`, together with the cocycle conditions for `z` and its deflation
`deflZ A U N z` needed to apply `deflation_tateNegClass`. -/
-- blueprint.tex profinite-cohom:deflation-chain (represent tateNegClass in xOfZ form)
theorem exists_normRep_deflFiberSum [NeZero N]
    (hx : TateCohomology.IsCompleteResolutionCocycle A N x) :
    ∃ (z : (negTerm k G (N + 1)).V →ₗ[k] A.V)
      (hz : TateCohomology.IsCompleteResolutionCocycle A N (xOfZ A N z))
      (_hz' : TateCohomology.IsCompleteResolutionCocycle (Rep.quotientToInvariants A U) N
        (xOfZ (Rep.quotientToInvariants A U) N (deflZ A U N z))),
      groupCohomology.tateNegClass A N x hx = groupCohomology.tateNegClass A N (xOfZ A N z) hz := by
  -- Machine-checked reduction: pick a norm representative `z` for the equivariant
  -- map `(ofMulActionValueEquiv A _).symm x`, so that `xOfZ A N z = x` as value
  -- functions; the cocycle conditions and the class equality then follow.
  obtain ⟨z, hz_eq⟩ :=
    homNorm_negTerm_surjective A (N + 1)
      ((Rep.ofMulActionValueEquiv A (Fin (N + 1) → G)).symm x)
  have hxeq : xOfZ A N z = x := by
    rw [xOfZ, hz_eq, LinearEquiv.apply_symm_apply]
  have hz : TateCohomology.IsCompleteResolutionCocycle A N (xOfZ A N z) := hxeq ▸ hx
  have hz' : TateCohomology.IsCompleteResolutionCocycle (Rep.quotientToInvariants A U) N
      (xOfZ (Rep.quotientToInvariants A U) N (deflZ A U N z)) :=
    isCompleteResolutionCocycle_xOfZ_deflZ A U N z hz
  refine ⟨z, hz, hz', ?_⟩
  -- `xOfZ A N z = x` as value functions, so the classes coincide (proof irrelevance).
  clear hz'
  revert hx hz
  rw [hxeq]
  intro hx hz
  rfl

/-- **Pointwise norm-representative value formula.**  The value of the
norm-representative value function `xOfZ B n w` at a basis tuple `s` is the group
norm `∑_{h} B.ρ h (w (single (h⁻¹ • s) 1))` — unfolding `homNorm = N_H` on the
permutation module through `Rep.ofMulActionValueEquiv`. -/
-- blueprint.tex profinite-cohom:deflation-chain (value of the norm representative)
private theorem xOfZ_apply_norm {H : Type u} [Group H] [Finite H]
    (B : Rep.{u, u, u} k H) (n : ℕ) (w : (negTerm k H (n + 1)).V →ₗ[k] B.V)
    (s : Fin (n + 1) → H) :
    (xOfZ B n w : (Fin (n + 1) → H) → B) s
      = ∑ h : H, B.ρ h (w (MonoidAlgebra.single (h⁻¹ • s) (1 : k))) := by
  rw [xOfZ_apply, homNorm_apply, ← Representation.IntertwiningMap.coe_toLinearMap,
    homNormMor_toLinearMap]
  change Representation.norm (Representation.linHom (negTerm k H (n + 1)).ρ B.ρ) w
      (MonoidAlgebra.single s (1 : k)) = _
  -- BUMP (D.3): `LinearMap.coeFn_sum` → `LinearMap.coe_sum`.
  rw [Representation.norm, LinearMap.sum_apply, LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Representation.linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  congr 2
  exact Representation.ofMulAction_single (H := (Fin (n + 1) → H)) h⁻¹ s (1 : k)

omit [DecidableEq G] [DecidablePred (· ∈ U)] in
/-- **Per-coset norm identity**: on the coefficient norm `N_U V`, the quotient action of
`q : G ⧸ U` on `A^U` is the sum of `A.ρ h V` over the coset `h ↦ q`.  Extracted from
`xOfZ_deflZ_eq_deflFiberSum_xOfZ`. -/
private theorem quotientToInvariants_ρ_normToInvariants_coe (q : G ⧸ U) (V : A.V) :
    (((Rep.quotientToInvariants A U).ρ q (normToInvariants A U V) :
        Rep.quotientToInvariants A U) : A)
      = ∑ h ∈ Finset.univ.filter (fun h : G => (QuotientGroup.mk h : G ⧸ U) = q), A.ρ h V := by
  induction q using QuotientGroup.induction_on with
  | H h₀ =>
    rw [fixedRep_rho_coe, normToInvariants_coe, normEndo_apply, map_sum]
    refine Finset.sum_bij' (fun (u : U) _ => (h₀ * (u : G) : G))
      (fun (h : G) (hh : h ∈ _) =>
        (⟨h₀⁻¹ * h, by
          have hmk : (QuotientGroup.mk h : G ⧸ U) = QuotientGroup.mk h₀ :=
            (Finset.mem_filter.mp hh).2
          rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
            hmk, inv_mul_cancel]⟩ : U))
      ?_ ?_ ?_ ?_ ?_
    · -- maps to fibre
      intro u _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 u.2, mul_one]
    · intro h _; exact Finset.mem_univ _
    · intro u _; apply Subtype.ext; simp
    · intro h _; simp [mul_inv_cancel_left]
    · intro u _
      rw [map_mul, mul_apply_eq_comp]

omit [DecidableEq G] in
/-- **Fibre-sum identification** (`profinite-cup-1-1-1-6-3-2`).  The deflated
`xOfZ` value function agrees, at the class level, with the transversal fibre-sum
value function `deflFiberSumFun A U N x`: the inner `U`-sums reconstitute
`N_G z = x` on lifted arguments. -/
-- blueprint.tex profinite-cohom:deflation-chain (xOfZ deflation reconstitutes fibre sum, value fn)
theorem xOfZ_deflZ_eq_deflFiberSum_xOfZ
    (z : (negTerm k G (N + 1)).V →ₗ[k] A.V) :
    xOfZ (Rep.quotientToInvariants A U) N (deflZ A U N z)
      = deflFiberSumFun A U N (xOfZ A N z) := by
  -- Long proof (≈95 lines), the three questions.  (1) Necessary?  Yes: both sides are brought to
  -- the common normal form `CF` (a double sum over `G` and all tuples), each by its own
  -- reindexing.  (2) Extraction: done — the per-coset norm identity is
  -- `quotientToInvariants_ρ_normToInvariants_coe` and the norm-representative value formula is
  -- `xOfZ_apply_norm`; the rest is specific.  No construction is wrong (`deflZ` is the blueprint's
  -- `N_{G/U} ∘ z ∘ α*`, a tagged wrapper).  (3) Strategy: common normal form; not circular.
  classical
  -- `Zf s = z (α*(single s 1))`: the (non-normed) pre-image sum through `z`.
  set Zf : (Fin (N + 1) → G ⧸ U) → A.V :=
    fun s => z (alphaNegD U (N + 1) (MonoidAlgebra.single s (1 : k))) with hZf
  -- `deflZ` on a basis tuple is `N_U` of `Zf`.
  have hdeflZ : ∀ s : Fin (N + 1) → G ⧸ U,
      deflZ A U N z (MonoidAlgebra.single s (1 : k)) = normToInvariants A U (Zf s) := by
    intro s
    rw [deflZ, hZf, LinearMap.comp_apply, LinearMap.comp_apply,
      Representation.IntertwiningMap.coe_toLinearMap,
      alphaNeg_hom_apply]
  -- The fibre form of `Zf`: `Zf s = ∑_g [mk∘g = s] z (single g 1)`.
  have hZfsum : ∀ s : Fin (N + 1) → G ⧸ U,
      Zf s = ∑ g : Fin (N + 1) → G,
        if (fun j => (QuotientGroup.mk (g j) : G ⧸ U)) = s then z (MonoidAlgebra.single g (1 : k))
          else 0 := by
    intro s
    simp only [hZf]
    rw [alphaNegD_single, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs with hg
    · rfl
    · rw [map_zero]
  have hrho := quotientToInvariants_ρ_normToInvariants_coe A U
  -- Reduce the value-function equality to a pointwise `A`-value equality.
  apply Subtype.ext
  funext tbar
  apply Subtype.ext
  -- Common normal form `CF tbar`.
  set CF : A :=
    ∑ h : G, ∑ τ : Fin (N + 1) → G,
      if (fun j => (QuotientGroup.mk (τ j) : G ⧸ U)) = tbar
        then A.ρ h (z (MonoidAlgebra.single (h⁻¹ • τ) (1 : k))) else 0 with hCF
  -- === LHS = CF ===
  have hLHS :
      ((xOfZ (Rep.quotientToInvariants A U) N (deflZ A U N z) :
          (Fin (N + 1) → G ⧸ U) → Rep.quotientToInvariants A U) tbar : A) = CF := by
    rw [xOfZ_apply_norm (Rep.quotientToInvariants A U) N (deflZ A U N z) tbar]
    rw [AddSubmonoidClass.coe_finsetSum]
    -- push through `hdeflZ` and `hrho`
    have hstep : ∀ hbar : G ⧸ U,
        (((Rep.quotientToInvariants A U).ρ hbar (deflZ A U N z
              (MonoidAlgebra.single (hbar⁻¹ • tbar) (1 : k))) : Rep.quotientToInvariants A U) : A)
          = ∑ h ∈ Finset.univ.filter (fun h : G => (QuotientGroup.mk h : G ⧸ U) = hbar),
              A.ρ h (Zf (hbar⁻¹ • tbar)) := by
      intro hbar
      rw [hdeflZ, hrho]
    rw [Finset.sum_congr rfl fun hbar _ => hstep hbar]
    -- collapse over cosets: within the fibre `mk h = hbar`, `hbar⁻¹ • tbar = (mk h)⁻¹ • tbar`.
    have hfiber : (∑ hbar : G ⧸ U,
          ∑ h ∈ Finset.univ.filter (fun h : G => (QuotientGroup.mk h : G ⧸ U) = hbar),
            A.ρ h (Zf (hbar⁻¹ • tbar)))
        = ∑ h : G, A.ρ h (Zf ((QuotientGroup.mk h : G ⧸ U)⁻¹ • tbar)) := by
      rw [← Finset.sum_fiberwise Finset.univ (fun h : G => (QuotientGroup.mk h : G ⧸ U))
        (fun h : G => A.ρ h (Zf ((QuotientGroup.mk h : G ⧸ U)⁻¹ • tbar)))]
      refine Finset.sum_congr rfl fun hbar _ => ?_
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [(Finset.mem_filter.mp hh).2]
    rw [hfiber]
    -- expand `Zf` fibrewise and reindex `g ↦ h • g`.
    simp_rw [hZfsum, map_sum]
    rw [hCF]
    refine Finset.sum_congr rfl fun h _ => ?_
    -- `∑_g A.ρ h (if mk∘g = (mk h)⁻¹•tbar then z(single g 1) else 0)`
    --   = `∑_τ if mk∘τ = tbar then A.ρ h (z(single (h⁻¹•τ) 1)) else 0`
    refine Fintype.sum_bijective (fun g : Fin (N + 1) → G => h • g)
      (MulAction.bijective h) _ _ fun g => ?_
    have hmap : (fun j => (QuotientGroup.mk ((h • g) j) : G ⧸ U))
        = (QuotientGroup.mk h : G ⧸ U) • (fun j => (QuotientGroup.mk (g j) : G ⧸ U)) := by
      funext j
      simp only [Pi.smul_apply, smul_eq_mul, QuotientGroup.mk_mul]
    have hcond : ((fun j => (QuotientGroup.mk ((h • g) j) : G ⧸ U)) = tbar)
        ↔ ((fun j => (QuotientGroup.mk (g j) : G ⧸ U))
          = (QuotientGroup.mk h : G ⧸ U)⁻¹ • tbar) := by
      rw [hmap, smul_eq_iff_eq_inv_smul]
    by_cases hc : (fun j => (QuotientGroup.mk ((h • g) j) : G ⧸ U)) = tbar
    · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc)]
      congr 2
      rw [inv_smul_smul]
    · rw [ite_eq_right hc, ite_eq_right (fun hcon => hc (hcond.mpr hcon)), map_zero]
  -- === RHS = CF ===
  have hRHS :
      ((deflFiberSumFun A U N (xOfZ A N z) :
          (Fin (N + 1) → G ⧸ U) → Rep.quotientToInvariants A U) tbar : A) = CF := by
    rw [deflFiberSumFun_apply]
    simp_rw [xOfZ_apply_norm A N z]
    -- subtype fibre sum → filter sum → `if`-sum over all `τ`.
    rw [← Finset.sum_subtype
      (Finset.univ.filter fun τ : Fin (N + 1) → G =>
        (fun i => QuotientGroup.mk' U (τ i)) = tbar)
      (fun τ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun τ : Fin (N + 1) → G =>
        ∑ h : G, A.ρ h (z (MonoidAlgebra.single (h⁻¹ • τ) (1 : k))))]
    rw [Finset.sum_filter, hCF, Finset.sum_comm]
    simp only [QuotientGroup.mk'_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [hLHS, hRHS]

/-- **Model bridge: equal Tate classes ⟺ boundary difference of `reduce`**
(`profinite-cup-1-1-1-6-3-2-2-1`).  General fact about the negative-degree Tate
class builder (`CFT/Foundations/TateNegModel.lean`), for an arbitrary finite-group
coefficient module `B` over `H`: two complete-resolution cocycle value functions
`u`, `v` have equal `tateNegClass` iff their `reduce`-chains differ by an
inhomogeneous boundary `d (n+1) n w`.  This is `reduceCycle_π_eq_zero_iff_boundary`
applied to the difference cycle, using additivity of `reduceCycle`/`groupHomology.π`
and injectivity of the resolution-independence iso.  No deflation content — pure
model algebra, reusable at both `A` (over `G`) and `Rep.quotientToInvariants A U` (over `G ⧸ U`). -/
-- blueprint.tex foundations:tate-def (Def. 1.11), class equality ↔ boundary of reduce difference
theorem tateNegClass_eq_iff_reduce_sub_boundary
    {H : Type u} [Group H] [Finite H] [DecidableEq H]
    (B : Rep.{u, u, u} k H) (n : ℕ) [NeZero n]
    (u v : Rep.EquivariantValueFun B (Fin (n + 1) → H))
    (hu : TateCohomology.IsCompleteResolutionCocycle B n u)
    (hv : TateCohomology.IsCompleteResolutionCocycle B n v) :
    TateCohomology.tateNegClass B n u hu = TateCohomology.tateNegClass B n v hv
      ↔ ∃ w : (Fin (n + 1) → H) →₀ B,
          (groupHomology.inhomogeneousChains B).d (n + 1) n w
            = TateCohomology.reduce B n u - TateCohomology.reduce B n v := by
  -- The difference `u - v` is again a complete-resolution cocycle (`reduce` and the
  -- inhomogeneous boundary are `k`-linear, and `d ∘ reduce` vanishes on `u`, `v`).
  have hduv : TateCohomology.IsCompleteResolutionCocycle B n (u - v) := by
    rw [← TateCohomology.reduce_d_eq_zero_iff, map_sub, map_sub,
      (TateCohomology.reduce_d_eq_zero_iff B n u).mpr hu,
      (TateCohomology.reduce_d_eq_zero_iff B n v).mpr hv, sub_zero]
  -- The difference cycle equals `reduceCycle (u - v)` (cycles are determined by
  -- their underlying chain via the mono `iCycles`, and both have chain
  -- `reduce u - reduce v`).
  have hcyc : TateCohomology.reduceCycle B n (u - v) hduv
      = TateCohomology.reduceCycle B n u hu - TateCohomology.reduceCycle B n v hv := by
    apply (ModuleCat.mono_iff_injective (groupHomology.iCycles B n)).1 inferInstance
    rw [TateCohomology.iCycles_reduceCycle, map_sub, map_sub,
      TateCohomology.iCycles_reduceCycle, TateCohomology.iCycles_reduceCycle]
  -- Class equality ⟺ equality of the `π`-images (iso inv is injective).
  rw [TateCohomology.tateNegClass, TateCohomology.tateNegClass,
    (ModuleCat.mono_iff_injective
      (TateCohomology.tateCohomologyIsoGroupHomology B (Int.negSucc n) n
        (by rw [Int.negSucc_eq])).inv).1 inferInstance |>.eq_iff]
  -- ⟺ vanishing of the `π`-image of the difference cycle.
  rw [← sub_eq_zero, ← map_sub, ← hcyc,
    TateCohomology.reduceCycle_π_eq_zero_iff_boundary, map_sub]

/-- **Chain-level deflation transfer.**  The `k`-linear "coefficient-norm
over the quotient" map on inhomogeneous chains, sending a basis chain
`single g a` (`g : Fin n → G`) to `single (QuotientGroup.mk ∘ g) (N_U a)`, where
`N_U = normToInvariants A U : A → A^U` is the coefficient norm.  This is the
chain-model incarnation of the transversal fibre sum `deflFiberSumFun`. -/
-- blueprint.tex profinite-cohom:deflation-chain (i ≤ -2, chain-level deflation transfer)
noncomputable def deflTransfer (n : ℕ) :
    ((Fin n → G) →₀ A) →ₗ[k] ((Fin n → G ⧸ U) →₀ (Rep.quotientToInvariants A U)) :=
  Finsupp.lsum k fun g =>
    (Finsupp.lsingle (fun i => (QuotientGroup.mk (g i) : G ⧸ U))) ∘ₗ (normToInvariants A U)

omit [Finite G] [DecidableEq G] [DecidablePred (· ∈ U)] [DecidableEq (G ⧸ U)] in
@[simp]
theorem deflTransfer_single (n : ℕ) (g : Fin n → G) (a : A) :
    deflTransfer A U n (Finsupp.single g a)
      = Finsupp.single (fun i => (QuotientGroup.mk (g i) : G ⧸ U)) (normToInvariants A U a) := by
  rw [deflTransfer, Finsupp.lsum_single]
  rfl

omit [Finite G] [DecidableEq G] [DecidablePred (· ∈ U)] [DecidableEq (G ⧸ U)] in
/-- **`deflTransfer` is a chain map**: it intertwines the inhomogeneous
differentials over `A` (group `G`) and over `Rep.quotientToInvariants A U` (group `G ⧸ U`).  On a
basis chain this is the compatibility of the coefficient norm `N_U` with the
`ρ`-twisted face (via `rho_comp_normEndo`, using normality of `U`) and the fact
that `QuotientGroup.mk` is a monoid homomorphism (via `Fin.comp_contractNth`). -/
-- blueprint.tex profinite-cohom:deflation-chain (i ≤ -2, transfer is a chain map)
theorem deflTransfer_d_comm (n : ℕ) (c : (Fin (n + 1) → G) →₀ A) :
    (groupHomology.inhomogeneousChains (Rep.quotientToInvariants A U)).d (n + 1) n
      (deflTransfer A U (n + 1) c)
      = deflTransfer A U n ((groupHomology.inhomogeneousChains A).d (n + 1) n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | single g a =>
    rw [groupHomology.inhomogeneousChains.d_def, groupHomology.inhomogeneousChains.d_def]
    rw [deflTransfer_single, groupHomology.inhomogeneousChains.d_single,
      groupHomology.inhomogeneousChains.d_single, map_add, map_sum]
    congr 1
    · -- the `ρ`-twisted face term
      rw [deflTransfer_single]
      congr 1
      apply Subtype.ext
      have hmk : ((fun i => (QuotientGroup.mk (g i) : G ⧸ U)) 0)⁻¹
          = (QuotientGroup.mk ((g 0)⁻¹) : G ⧸ U) :=
        (QuotientGroup.mk_inv (N := U) (g 0)).symm
      rw [hmk]
      rw [fixedRep_rho_coe, normToInvariants_coe, normToInvariants_coe]
      exact rho_comp_normEndo A U (g 0)⁻¹ a
    · -- the alternating contraction terms
      have hf : ∀ x y : G,
          (QuotientGroup.mk (x * y) : G ⧸ U) = QuotientGroup.mk x * QuotientGroup.mk y :=
        fun x y => by rw [QuotientGroup.mk_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, deflTransfer_single]
      congr 2
      exact (Fin.comp_contractNth (· * ·) (· * ·) hf j g).symm

omit [DecidableEq G] in
open scoped Classical in
omit [DecidablePred (· ∈ U)] in
/-- **`deflTransfer` computes `reduce ∘ deflFiberSumFun`**
(`profinite-cup-1-1-1-6-3-2-2-2-1`).  The transversal fibre-sum value function and
the chain-level deflation transfer agree after `reduce`: reducing the deflated
fibre sum equals applying the chain transfer to the reduced cochain.  The proof is
the fibre reindexing `{τ : mk∘τ = pp ybar} ≃ U × {y : mk∘y = ybar}`, `τ = u • pp y`,
under which the inner `U`-sum in `deflFiberSumFun` becomes the coefficient norm
`N_U` (using equivariance of `x`). -/
-- blueprint.tex profinite-cohom:deflation-chain (reduce ∘ fibre-sum = transfer ∘ reduce)
theorem deflTransfer_reduce
    (y : Rep.EquivariantValueFun A (Fin (N + 1) → G)) :
    TateCohomology.reduce (Rep.quotientToInvariants A U) N (deflFiberSumFun A U N y)
      = deflTransfer A U N (TateCohomology.reduce A N y) := by
  -- Long proof (≈85 lines), the three questions.  (1) Necessary?  Yes: after expanding both
  -- `reduce`s, the content is the fibre bijection
  -- `{τ : mk ∘ τ = pp ybar} ≃ {y : mk ∘ y = ybar} × U` with the five obligations of
  -- `Finset.sum_bij'`.  (2) Extraction: `hmk_pp` (a monoid hom commutes with
  -- `Fin.partialProd`) is general and duplicates the private `monoidHom_partialProd` of
  -- `HomologyDualityChainIso.lean`; it is Mathlib material (no `Fin.partialProd` map lemma at
  -- `8de4fb72`).  No construction is wrong.  (3) Strategy: the blueprint's reindexing; not
  -- circular.
  classical
  -- `QuotientGroup.mk` commutes with `Fin.partialProd` (it is a monoid hom).
  have hmk_pp : ∀ (f : Fin N → G) (i : Fin (N + 1)),
      (QuotientGroup.mk (Fin.partialProd f i) : G ⧸ U)
        = Fin.partialProd (fun j => (QuotientGroup.mk (f j) : G ⧸ U)) i := by
    intro f i
    induction i using Fin.induction with
    | zero => simp
    | succ j ih =>
      rw [Fin.partialProd_succ, Fin.partialProd_succ, QuotientGroup.mk_mul, ih]
  -- Both sides become explicit sums of `Finsupp.single`s; compare coefficientwise.
  rw [TateCohomology.reduce_apply_single_sum, TateCohomology.reduce_apply_single_sum, map_sum,
    Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) =>
      deflTransfer_single A U N i ((y : (Fin (N + 1) → G) → A) (Fin.partialProd i)))]
  refine Finsupp.ext fun ybar₀ => ?_
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ← Finset.sum_filter]
  -- Reduce to an `A`-valued identity between the `ybar₀`-coefficient of the fibre sum
  -- and the coset norm of the reduced `A`-cochain over the fibre `mk ∘ y' = ybar₀`.
  apply Subtype.ext
  rw [deflFiberSumFun_apply, AddSubmonoidClass.coe_finsetSum]
  -- Coefficient norm `N_U`, unfolded, and equivariance of `y`.
  have hn : ∀ a : A.V,
      ((normToInvariants A U a : Representation.invariants (A.ρ.comp U.subtype)) : A.V)
        = normEndo A U a := fun a => normToInvariants_coe A U a
  simp_rw [hn, normEndo_apply]
  -- LHS: turn the transversal-fibre subtype sum into a `filter` sum over `Fin (N+1) → G`
  -- (`QuotientGroup.mk' U = QuotientGroup.mk` definitionally, via `mk'_apply`).
  rw [← Finset.sum_subtype
    (Finset.univ.filter fun τ : Fin (N + 1) → G =>
      (fun i => (QuotientGroup.mk' U (τ i) : G ⧸ U)) = Fin.partialProd ybar₀)
    (fun τ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    (fun τ : Fin (N + 1) → G => (y : (Fin (N + 1) → G) → A) τ)]
  -- RHS: pack the inner `U`-sum into a product `filter ×ˢ univ`.
  rw [← Finset.sum_product']
  -- Fibre reindexing `{τ : mk∘τ = pp ybar₀} ≃ {y' : mk∘y' = ybar₀} × U`, `τ = u • pp y'`.
  refine Finset.sum_bij'
    (fun (τ : Fin (N + 1) → G) (hτ : τ ∈ _) =>
      ((fun i => (τ i.castSucc)⁻¹ * τ i.succ,
        (⟨τ 0, by
          have h0 : (QuotientGroup.mk (τ 0) : G ⧸ U) = 1 := by
            have h0' := congrFun (Finset.mem_filter.mp hτ).2 0
            rwa [Fin.partialProd_zero, QuotientGroup.mk'_apply] at h0'
          exact (QuotientGroup.eq_one_iff (τ 0)).1 h0⟩ : U)) :
        (Fin N → G) × U))
    (fun (p : (Fin N → G) × U) (_ : p ∈ _) => (p.2 : G) • Fin.partialProd p.1)
    ?_ ?_ ?_ ?_ ?_
  · -- `i τ ∈ (filter Q) ×ˢ univ`
    intro τ hτ
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_univ _⟩
    funext i
    have hτ2 : (fun i => (QuotientGroup.mk (τ i) : G ⧸ U)) = Fin.partialProd ybar₀ :=
      (Finset.mem_filter.mp hτ).2
    change (QuotientGroup.mk ((τ i.castSucc)⁻¹ * τ i.succ) : G ⧸ U) = ybar₀ i
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, congrFun hτ2 i.castSucc,
      congrFun hτ2 i.succ, Fin.partialProd_right_inv]
  · -- `j p ∈ filter P`
    intro p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hp2 : (fun i => (QuotientGroup.mk (p.1 i) : G ⧸ U)) = ybar₀ :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    funext i
    change (QuotientGroup.mk (((p.2 : G) • Fin.partialProd p.1) i) : G ⧸ U)
        = Fin.partialProd ybar₀ i
    rw [Pi.smul_apply, smul_eq_mul, QuotientGroup.mk_mul,
      (QuotientGroup.eq_one_iff (p.2 : G)).2 (p.2).2, one_mul, hmk_pp, hp2]
  · -- `j (i τ) = τ`
    intro τ hτ
    exact Fin.partialProd_left_inv τ
  · -- `i (j p) = p`
    intro p hp
    refine Prod.ext ?_ ?_
    · funext i
      change (((p.2 : G) • Fin.partialProd p.1) i.castSucc)⁻¹
            * ((p.2 : G) • Fin.partialProd p.1) i.succ = p.1 i
      simp only [Pi.smul_apply, smul_eq_mul, mul_inv_rev]
      rw [mul_assoc, inv_mul_cancel_left, Fin.partialProd_right_inv]
    · apply Subtype.ext
      change ((p.2 : G) • Fin.partialProd p.1) 0 = (p.2 : G)
      simp [Pi.smul_apply, smul_eq_mul, Fin.partialProd_zero]
  · -- value identity `y τ = A.ρ (τ 0) (y (pp (d τ)))`
    intro τ hτ
    rw [← Rep.EquivariantValueFun.apply_smul y (τ 0)
        (Fin.partialProd (fun i => (τ i.castSucc)⁻¹ * τ i.succ)), Fin.partialProd_left_inv]

omit [DecidablePred (· ∈ U)] in
/-- **Deflation fibre-sum transfer on boundaries** (`profinite-cup-1-1-1-6-3-2-2-2`).
The genuine deflation content: the transversal fibre-sum construction
`deflFiberSumFun A U N (·)` transports an inhomogeneous boundary witnessing that
two `A`-cocycles have equal `reduce`-difference to a boundary witnessing the same
for their deflated fibre sums over `Rep.quotientToInvariants A U`.  Equivalently, `deflFiberSumFun`
is additive in its value-function argument and acts as a chain map on `reduce`
(sending `d (N+1) N`-boundaries to `d (N+1) N`-boundaries).  Reuse the fibre-sum
linearity/alternating infrastructure in this file. -/
-- blueprint.tex profinite-cohom:deflation-chain (i ≤ -2, fibre sum is a chain map on reduce)
theorem deflFiberSumFun_reduce_sub_boundary [NeZero N]
    (f g : Rep.EquivariantValueFun A (Fin (N + 1) → G))
    (hf : TateCohomology.IsCompleteResolutionCocycle A N f)
    (hg : TateCohomology.IsCompleteResolutionCocycle A N g)
    (w : (Fin (N + 1) → G) →₀ A)
    (hw : (groupHomology.inhomogeneousChains A).d (N + 1) N w
            = TateCohomology.reduce A N f - TateCohomology.reduce A N g) :
    ∃ w' : (Fin (N + 1) → G ⧸ U) →₀ (Rep.quotientToInvariants A U),
      (groupHomology.inhomogeneousChains (Rep.quotientToInvariants A U)).d (N + 1) N w'
        = TateCohomology.reduce (Rep.quotientToInvariants A U) N (deflFiberSumFun A U N f)
          - TateCohomology.reduce (Rep.quotientToInvariants A U) N (deflFiberSumFun A U N g) := by
  -- The cocycle hypotheses are not needed (the transfer is a chain map on all chains); they
  -- are part of the `port-source` statement, whose binder names rule 5 keeps (TechDebt Part I
  -- §21: an unused hypothesis is silenced by a use, not renamed `_h`).
  have _ := hf
  have _ := hg
  -- Transport the boundary `w` through the chain-map `deflTransfer`.
  refine ⟨deflTransfer A U (N + 1) w, ?_⟩
  rw [deflTransfer_d_comm, hw, map_sub, deflTransfer_reduce, deflTransfer_reduce]

omit [DecidablePred (· ∈ U)] in
/-- **Fibre-sum class preservation** (`profinite-cup-1-1-1-6-3-2-2`).  The
transversal fibre-sum construction respects `tateNegClass`: if the arbitrary
cocycle `x` and the norm representative `xOfZ A N z` have equal `A`-class, then
their deflated fibre sums have equal `Rep.quotientToInvariants A U`-class.

Machine-checked reduction: `tateNegClass_eq_iff_reduce_sub_boundary` (child
`-2-2-1`, pure model bridge) turns the class equality into an inhomogeneous
boundary witnessing `reduce (xOfZ z) - reduce x`; `deflFiberSumFun_reduce_sub_boundary`
(child `-2-2-2`, the deflation chain-map content) transports it to a boundary
witnessing `reduce (deflFiberSumFun (xOfZ z)) - reduce (deflFiberSumFun x)`; the
same model bridge over `Rep.quotientToInvariants A U` converts that boundary back into the goal. -/
-- blueprint.tex profinite-cohom:deflation-chain (fibre sum preserves the Tate class)
theorem deflFiberSumFun_tateNegClass_congr [NeZero N]
    (hx : TateCohomology.IsCompleteResolutionCocycle A N x)
    (z : (negTerm k G (N + 1)).V →ₗ[k] A.V)
    (hz : TateCohomology.IsCompleteResolutionCocycle A N (xOfZ A N z))
    (_hclass : groupCohomology.tateNegClass A N x hx
      = groupCohomology.tateNegClass A N (xOfZ A N z) hz) :
    groupCohomology.tateNegClass (Rep.quotientToInvariants A U) N
        (deflFiberSumFun A U N (xOfZ A N z))
        (isCompleteResolutionCocycle_deflFiberSumFun A U N (xOfZ A N z) hz)
      = groupCohomology.tateNegClass (Rep.quotientToInvariants A U) N (deflFiberSumFun A U N x)
          (isCompleteResolutionCocycle_deflFiberSumFun A U N x hx) := by
  classical
  obtain ⟨w, hw⟩ :=
    (tateNegClass_eq_iff_reduce_sub_boundary A N (xOfZ A N z) x hz hx).1 _hclass.symm
  obtain ⟨w', hw'⟩ :=
    deflFiberSumFun_reduce_sub_boundary A U N (xOfZ A N z) x hz hx w hw
  exact (tateNegClass_eq_iff_reduce_sub_boundary (Rep.quotientToInvariants A U) N
    (deflFiberSumFun A U N (xOfZ A N z)) (deflFiberSumFun A U N x)
    (isCompleteResolutionCocycle_deflFiberSumFun A U N (xOfZ A N z) hz)
    (isCompleteResolutionCocycle_deflFiberSumFun A U N x hx)).2 ⟨w', hw'⟩

-- blueprint.tex profinite-cohom:deflation-chain (xOfZ deflation reconstitutes fibre sum)
theorem tateNegClass_xOfZ_eq_deflFiberSum [NeZero N]
    (hx : TateCohomology.IsCompleteResolutionCocycle A N x)
    (z : (negTerm k G (N + 1)).V →ₗ[k] A.V)
    (hz : TateCohomology.IsCompleteResolutionCocycle A N (xOfZ A N z))
    (hz' : TateCohomology.IsCompleteResolutionCocycle (Rep.quotientToInvariants A U) N
      (xOfZ (Rep.quotientToInvariants A U) N (deflZ A U N z)))
    (_hclass : groupCohomology.tateNegClass A N x hx
      = groupCohomology.tateNegClass A N (xOfZ A N z) hz) :
    groupCohomology.tateNegClass (Rep.quotientToInvariants A U) N
        (xOfZ (Rep.quotientToInvariants A U) N (deflZ A U N z)) hz'
      = groupCohomology.tateNegClass (Rep.quotientToInvariants A U) N (deflFiberSumFun A U N x)
          (isCompleteResolutionCocycle_deflFiberSumFun A U N x hx) := by
  -- Machine-checked reduction of the fibre-sum identification into two strictly
  -- smaller, conceptually distinct obligations:
  --  * `xOfZ_deflZ_eq_deflFiberSum_xOfZ` (child `-2-1`): the *pointwise*
  --    value-function reconstitution identity — no classes involved.
  --  * `deflFiberSumFun_tateNegClass_congr` (child `-2-2`): class-preservation of
  --    the fibre-sum construction.
  -- The glue closes by proof-irrelevant congruence of `tateNegClass` in its
  -- value-function argument.
  have hxz := isCompleteResolutionCocycle_deflFiberSumFun A U N (xOfZ A N z) hz
  have congr' : ∀ {f g : Rep.EquivariantValueFun (Rep.quotientToInvariants A U)
      (Fin (N + 1) → G ⧸ U)}
      (hf : TateCohomology.IsCompleteResolutionCocycle (Rep.quotientToInvariants A U) N f)
      (hg : TateCohomology.IsCompleteResolutionCocycle (Rep.quotientToInvariants A U) N g),
      f = g →
        groupCohomology.tateNegClass (Rep.quotientToInvariants A U) N f hf
          = groupCohomology.tateNegClass (Rep.quotientToInvariants A U) N g hg := by
    intro f g hf hg h
    subst h
    rfl
  rw [← deflFiberSumFun_tateNegClass_congr A U N x hx z hz _hclass]
  exact congr' hz' hxz (xOfZ_deflZ_eq_deflFiberSum_xOfZ A U N z)

omit [DecidablePred (· ∈ U)] in
/-- **Deflation of `tateNegClass` equals `tateNegClass` of the fibre-sum function**
(`profinite-cup-1-1-1-6-3`, blueprint `profinite-cohom:deflation-chain`, `i ≤ -2`).

Machine-checked reduction: the arbitrary class is put in `xOfZ` norm-representative
form (`exists_normRep_deflFiberSum`), the genuine `xOfZ`-form deflation identity
`deflation_tateNegClass` is applied (the lossy content discharged here), and the
deflated `xOfZ` value function is identified with `deflFiberSumFun`
(`tateNegClass_xOfZ_eq_deflFiberSum`). -/
-- blueprint.tex profinite-cohom:deflation-chain (i ≤ -2, deflation on class = class of fibre sum)
theorem deflation_tateNegClass_deflFiberSumFun [NeZero N]
    (hx : TateCohomology.IsCompleteResolutionCocycle A N x)
    (hi : (Int.negSucc N : ℤ) ≤ 0) :
    (deflation A U (Int.negSucc N) hi).hom (groupCohomology.tateNegClass A N x hx)
      = groupCohomology.tateNegClass (Rep.quotientToInvariants A U) N (deflFiberSumFun A U N x)
          (isCompleteResolutionCocycle_deflFiberSumFun A U N x hx) := by
  classical
  obtain ⟨z, hz, hz', hclass⟩ := exists_normRep_deflFiberSum A U N x hx
  rw [hclass, deflation_tateNegClass A U N z hz hz' hi]
  exact tateNegClass_xOfZ_eq_deflFiberSum A U N x hx z hz hz' hclass

end ContinuousCohomology
