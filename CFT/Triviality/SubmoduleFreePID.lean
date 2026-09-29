/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.SetTheory.Cardinal.Order

/-!
# A submodule of a free module over a PID is free (arbitrary rank)

This module builds the *arbitrary-rank* structure theorem: over a principal
ideal domain `R`, every submodule `N` of a free module `M` is free. Mathlib
provides only the finite-rank version (`Submodule.smithNormalForm` and
friends); the infinite-rank statement is genuinely greenfield and is what the
`triviality` part needs (`F = ℤ[G]^{(A)}` has arbitrary rank).

-- blueprint.tex triviality:submodule-free

## Strategy (leading-coefficient / well-ordering argument)

Fix a basis `b : Module.Basis ι R M` and well-order `ι`. For `x : M`, its
coordinate vector `b.repr x` has finite support. Say `x` is `below i` when all
coordinates strictly above `i` vanish. For each index `i`, the set of
`i`-coordinates of elements of `N` that are `below i` is an ideal `leadIdeal i`
(the "leading coefficient ideal" at position `i`); over a PID it is principal,
with generator `leadGen i`. Whenever `leadGen i ≠ 0` we choose a witness
`xwit i ∈ N` that is `below i` with `i`-coordinate `leadGen i`.

The family `xwit` indexed by `leadSupport = {i | leadGen i ≠ 0}` is a basis of
`N`:

* **Linear independence** (`leadFamily_linearIndependent`): in a finite
  combination the term whose index is largest cannot be cancelled, because every
  other witness vanishes above its own (smaller) leading index.
* **Spanning** (`leadFamily_span`): by well-founded recursion on the leading
  index — given `x ∈ N` with top index `i`, its `i`-coordinate lies in
  `leadIdeal i = (leadGen i)`, so subtracting a multiple of `xwit i` strictly
  lowers the top index.

`free_of_free_pid` assembles these into a `Basis` and concludes `Module.Free`.
-/

namespace CFT.Triviality.SubmoduleFreePID



variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  {M : Type*} [AddCommGroup M] [Module R M]
  {ι : Type*} [LinearOrder ι]

/-- `below b i x` holds when every basis coordinate of `x` strictly above `i`
vanishes; equivalently `x` lies in the span of `{b j | j ≤ i}`. This is the
predicate that pins the "leading index" of `x` at `≤ i`. -/
def below (b : Module.Basis ι R M) (i : ι) (x : M) : Prop :=
  ∀ j, i < j → b.repr x j = 0

-- Transparent wrapper: `below` is notation for the `∀ j, i < j → …` statement it
-- abbreviates, so proofs are allowed to see through it (the attribute is written
-- here rather than on the declaration to keep the ported signature byte-identical).
attribute [implicit_reducible] below

/-- The **leading-coefficient ideal** at index `i`: the `i`-th coordinates of
elements of `N` all of whose coordinates above `i` vanish. -/
def leadIdeal (b : Module.Basis ι R M) (N : Submodule R M) (i : ι) : Ideal R where
  carrier := {a | ∃ x ∈ N, below b i x ∧ b.repr x i = a}
  zero_mem' := ⟨0, N.zero_mem, by intro j _; simp, by simp⟩
  add_mem' := by
    rintro a c ⟨x, hxN, hbx, rfl⟩ ⟨y, hyN, hby, rfl⟩
    refine ⟨x + y, N.add_mem hxN hyN, ?_, ?_⟩
    · intro j hj; simp [hbx j hj, hby j hj]
    · simp
  smul_mem' := by
    rintro c a ⟨x, hxN, hbx, rfl⟩
    refine ⟨c • x, N.smul_mem c hxN, ?_, ?_⟩
    · intro j hj; simp [hbx j hj]
    · simp

omit [IsDomain R] [IsPrincipalIdealRing R] in
theorem mem_leadIdeal (b : Module.Basis ι R M) (N : Submodule R M) {i : ι} {a : R} :
    a ∈ leadIdeal b N i ↔ ∃ x ∈ N, below b i x ∧ b.repr x i = a := Iff.rfl

omit [IsDomain R] [IsPrincipalIdealRing R] in
/-- Every nonzero `x` has a **top index**: an index `i` whose coordinate `b.repr x i`
is nonzero and above which all coordinates of `x` vanish (`below b i x`). Extracted
from `leadFamily_span`, where the same maximum-of-the-support argument is needed
twice (for the inductive step and for the final bound). -/
theorem exists_top_index (b : Module.Basis ι R M) {x : M} (hx : x ≠ 0) :
    ∃ i, b.repr x i ≠ 0 ∧ below b i x := by
  classical
  have hgne : b.repr x ≠ 0 := fun h => hx <| b.repr.injective (by rw [h, map_zero])
  have hsupp : (b.repr x).support.Nonempty := Finsupp.support_nonempty_iff.2 hgne
  refine ⟨(b.repr x).support.max' hsupp,
    Finsupp.mem_support_iff.1 (Finset.max'_mem _ hsupp), fun j hj => ?_⟩
  by_contra hjne
  exact absurd (Finset.le_max' _ j (Finsupp.mem_support_iff.2 hjne)) (not_le.2 hj)

/-- The chosen generator of the (principal) leading-coefficient ideal. -/
noncomputable def leadGen (b : Module.Basis ι R M) (N : Submodule R M) (i : ι) : R :=
  Submodule.IsPrincipal.generator (leadIdeal b N i)

-- Transparent wrapper: a name for `Submodule.IsPrincipal.generator (leadIdeal b N i)`,
-- with no data of its own.
attribute [implicit_reducible] leadGen

omit [IsDomain R] in
theorem leadGen_mem (b : Module.Basis ι R M) (N : Submodule R M) (i : ι) :
    leadGen b N i ∈ leadIdeal b N i :=
  Submodule.IsPrincipal.generator_mem (leadIdeal b N i)

omit [IsDomain R] in
/-- Membership-witness for the generator, packaged existentially. -/
theorem exists_witness (b : Module.Basis ι R M) (N : Submodule R M) (i : ι) :
    ∃ x, x ∈ N ∧ below b i x ∧ b.repr x i = leadGen b N i :=
  (mem_leadIdeal b N).1 (leadGen_mem b N i)

/-- A distinguished element of `N` realising the leading generator at `i`. -/
noncomputable def xwit (b : Module.Basis ι R M) (N : Submodule R M) (i : ι) : M :=
  (exists_witness b N i).choose

omit [IsDomain R] in
theorem xwit_mem (b : Module.Basis ι R M) (N : Submodule R M) (i : ι) :
    xwit b N i ∈ N := (exists_witness b N i).choose_spec.1

omit [IsDomain R] in
theorem xwit_below (b : Module.Basis ι R M) (N : Submodule R M) (i : ι) :
    below b i (xwit b N i) := (exists_witness b N i).choose_spec.2.1

omit [IsDomain R] in
theorem xwit_coord (b : Module.Basis ι R M) (N : Submodule R M) (i : ι) :
    b.repr (xwit b N i) i = leadGen b N i := (exists_witness b N i).choose_spec.2.2

/-- The index set of the constructed basis of `N`: positions with nonzero
leading generator. -/
def leadSupport (b : Module.Basis ι R M) (N : Submodule R M) : Set ι :=
  {i | leadGen b N i ≠ 0}

-- Transparent wrapper: a set-builder relabelling of `leadGen b N i ≠ 0`.
attribute [implicit_reducible] leadSupport

/-- The candidate basis family of `N`, indexed by `leadSupport`. -/
noncomputable def leadFamily (b : Module.Basis ι R M) (N : Submodule R M)
    (i : leadSupport b N) : N := ⟨xwit b N i, xwit_mem b N i⟩

-- Transparent wrapper: `⟨xwit b N i, xwit_mem b N i⟩`, i.e. `xwit` with its
-- membership proof attached; `Subtype.mk` of known data.
attribute [implicit_reducible] leadFamily

-- Long proof (≈48 tactic lines), the three questions. Necessary? Mostly: Mathlib's
-- `linearIndependent_iff'` hands us a finite sum over an arbitrary `Finset`, so the
-- one mathematical idea (the largest contributing index cannot be cancelled) has to be
-- set up in three mechanical steps — restrict to the nonzero coefficients, take their
-- maximum, split the sum at it by trichotomy.
-- A general lemma to extract? The only genuinely reusable step, "a nonzero vector has a
-- top index", is now `exists_top_index` (shared with `leadFamily_span`); the rest is
-- `Finset.sum_eq_single` against the `xwit_*`/`below` API and factors no further without
-- inventing a leading-term API for `Finsupp` longer than this proof. No construction is
-- at fault: `xwit` is used only through `xwit_coord`/`xwit_below`.
-- Strategy suboptimal or circular? Neither: the coordinate functional `φ` is applied
-- once, the sum collapses in a single `Finset.sum_eq_single`, and everything it cites is
-- proved earlier in the file.
/-- **Linear independence** of the leading-witness family. -/
theorem leadFamily_linearIndependent [WellFoundedLT ι]
    (b : Module.Basis ι R M) (N : Submodule R M) :
    LinearIndependent R (leadFamily b N) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hne
  push Not at hne
  obtain ⟨i, hi_s, hi_ne⟩ := hne
  -- the finset of indices contributing with nonzero coefficient
  set s' := s.filter (fun j => g j ≠ 0) with hs'
  have hi_s' : i ∈ s' := by rw [hs', Finset.mem_filter]; exact ⟨hi_s, hi_ne⟩
  have hs'ne : s'.Nonempty := ⟨i, hi_s'⟩
  -- pick the largest such index under the well-order/linear order
  set i₀ := s'.max' hs'ne with hi₀
  have hi₀_s' : i₀ ∈ s' := s'.max'_mem hs'ne
  have hi₀_s : i₀ ∈ s := (Finset.mem_filter.1 hi₀_s').1
  have hg_i₀ : g i₀ ≠ 0 := (Finset.mem_filter.1 hi₀_s').2
  -- the `i₀`-coordinate functional on `N`
  let φ : N →ₗ[R] R :=
    (Finsupp.lapply i₀.1).comp ((b.repr.toLinearMap).comp N.subtype)
  have hφ : ∀ j : leadSupport b N, φ (leadFamily b N j) = b.repr (xwit b N j.1) i₀.1 := by
    intro j
    simp only [φ, LinearMap.comp_apply, Finsupp.lapply_apply, Submodule.subtype_apply,
      LinearEquiv.coe_coe, leadFamily]
  -- apply the functional to the vanishing combination
  have key : ∑ j ∈ s, g j • b.repr (xwit b N j.1) i₀.1 = 0 := by
    have h := congrArg φ hsum
    simp only [map_sum, map_smul, map_zero, hφ] at h
    exact h
  -- only the `i₀` term survives
  rw [Finset.sum_eq_single i₀] at key
  · rw [xwit_coord, smul_eq_mul] at key
    exact (mul_ne_zero hg_i₀ i₀.2) key
  · intro j _hj_s hj_ne
    rcases lt_trichotomy j.1 i₀.1 with hlt | heq | hgt
    · rw [xwit_below b N j.1 i₀.1 hlt, smul_zero]
    · exact absurd (Subtype.ext heq) hj_ne
    · have hgj : g j = 0 := by
        by_contra hgj
        have hj_s' : j ∈ s' := Finset.mem_filter.2 ⟨_hj_s, hgj⟩
        exact absurd (Subtype.coe_lt_coe.1 hgt) (not_lt.2 (s'.le_max' j hj_s'))
      rw [hgj, zero_smul]
  · intro h; exact absurd hi₀_s h

-- Long proof (≈74 tactic lines, was ≈96 before the extraction below), the three
-- questions. Necessary? Yes: this is the well-founded recursion at the heart of the
-- theorem and it carries three distinct steps — the inductive reduction (`reduced`), the
-- division step at the top index (`leadGen b N i ∣ b.repr x i`, then subtract
-- `r • xwit b N i`), and the transfer of `N ≤ S` from the ambient module `M` back into
-- `N` (`hmap`).
-- A general lemma to extract? Done: the "maximum of the support is a top index"
-- argument occurred twice (≈22 lines) and is now `exists_top_index`. The three remaining
-- blocks occur once each and speak about the local `S` and `IH`, so extracting them
-- would only move text. No construction is at fault — `leadIdeal`, `leadGen`, `xwit` are
-- exactly the data the argument consumes and are used through their API lemmas
-- (`mem_leadIdeal`, `xwit_coord`, `xwit_below`), never unfolded.
-- Strategy suboptimal or circular? Neither: the induction is on `ι` under
-- `WellFoundedLT`, `key` is established before `hNS` consumes it, and passing through
-- the ambient span `S` avoids redoing all coordinate arithmetic inside the subtype `N`.
omit [IsDomain R] in
/-- **Spanning**: the leading-witness family spans `N`.

Proof by well-founded recursion on the leading (largest support) index. Passing
through the ambient module `M`: let `S` be the span in `M` of the witnesses
`xwit`. We show `N ≤ S` by strong induction on the leading index, then transfer
membership back into `N` via injectivity of `N.subtype`. -/
theorem leadFamily_span [WellFoundedLT ι]
    (b : Module.Basis ι R M) (N : Submodule R M) :
    ⊤ ≤ Submodule.span R (Set.range (fun i => (leadFamily b N i : N))) := by
  classical
  -- The span of the witnesses inside the ambient module `M`.
  set S : Submodule R M :=
    Submodule.span R (Set.range (fun i : leadSupport b N => xwit b N i)) with hS
  -- Core: every element of `N` lies in `S`.
  have key : ∀ i : ι, ∀ x ∈ N, below b i x → x ∈ S := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i IH =>
      -- Reduce a `below i` element whose `i`-coordinate already vanishes.
      have reduced : ∀ y ∈ N, below b i y → b.repr y i = 0 → y ∈ S := by
        intro y hyN hby hy0
        by_cases hy : y = 0
        · rw [hy]; exact S.zero_mem
        · obtain ⟨m, hm_ne, hbm⟩ := exists_top_index b hy
          have hm_le : m ≤ i := by
            by_contra h; push Not at h; exact hm_ne (hby m h)
          have hm_lt : m < i := lt_of_le_of_ne hm_le (fun h => hm_ne (by rw [h]; exact hy0))
          exact IH m hm_lt y hyN hbm
      intro x hxN hbelow
      by_cases hai : b.repr x i = 0
      · exact reduced x hxN hbelow hai
      · -- `b.repr x i` lies in the leading ideal at `i`, so `leadGen i ∣ b.repr x i`.
        have ha_mem : b.repr x i ∈ leadIdeal b N i :=
          (mem_leadIdeal b N).2 ⟨x, hxN, hbelow, rfl⟩
        have hdvd : leadGen b N i ∣ b.repr x i :=
          (Submodule.IsPrincipal.mem_iff_generator_dvd (leadIdeal b N i)).1 ha_mem
        obtain ⟨r, hr⟩ := hdvd
        have hgi : leadGen b N i ≠ 0 := by
          intro h; apply hai; rw [hr, h, zero_mul]
        have hi_mem : i ∈ leadSupport b N := hgi
        -- Subtract the right multiple of the witness to kill the `i`-coordinate.
        set x' := x - r • xwit b N i with hx'
        have hx'N : x' ∈ N := N.sub_mem hxN (N.smul_mem r (xwit_mem b N i))
        have hx'coord : b.repr x' i = 0 := by
          have h1 : b.repr x' i = b.repr x i - r * b.repr (xwit b N i) i := by
            simp [hx', map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
          rw [h1, xwit_coord, hr]; ring
        have hbx' : below b i x' := by
          intro j hj
          have h1 : b.repr x' j = b.repr x j - r * b.repr (xwit b N i) j := by
            simp [hx', map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
          rw [h1, hbelow j hj, (xwit_below b N i) j hj, mul_zero, sub_zero]
        have hx'S : x' ∈ S := reduced x' hx'N hbx' hx'coord
        have hxwitS : xwit b N i ∈ S := by
          rw [hS]; exact Submodule.subset_span ⟨⟨i, hi_mem⟩, rfl⟩
        have hx_eq : x = x' + r • xwit b N i := by rw [hx']; abel
        rw [hx_eq]
        exact S.add_mem hx'S (S.smul_mem r hxwitS)
  -- Every element of `N` lies in `S` (pick its leading index as the bound).
  have hNS : ∀ x ∈ N, x ∈ S := by
    intro x hxN
    by_cases hx : x = 0
    · rw [hx]; exact S.zero_mem
    · obtain ⟨i, -, hbi⟩ := exists_top_index b hx
      exact key i x hxN hbi
  -- Transfer `N ≤ S` back into `N` itself.
  set P : Submodule R N :=
    Submodule.span R (Set.range (fun i => (leadFamily b N i : N))) with hP
  have hmap : Submodule.map N.subtype P = S := by
    rw [hP, Submodule.map_span, hS]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨w, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨leadFamily b N j, ⟨j, rfl⟩, rfl⟩
  intro y _
  have hyS : (y : M) ∈ S := hNS (y : M) y.2
  have hymap : (y : M) ∈ Submodule.map N.subtype P := by rw [hmap]; exact hyS
  rw [Submodule.mem_map] at hymap
  obtain ⟨w, hwP, hwy⟩ := hymap
  have : w = y := Subtype.ext hwy
  rwa [this] at hwP

/-- A basis of `N` assembled from the leading-witness family. -/
noncomputable def leadBasis [WellFoundedLT ι]
    (b : Module.Basis ι R M) (N : Submodule R M) : Module.Basis (leadSupport b N) R N :=
  Module.Basis.mk (leadFamily_linearIndependent b N) (leadFamily_span b N)

/-- Over a PID, any submodule of a free module with a well-ordered basis index
is free (arbitrary rank). -/
theorem free_of_free_pid [WellFoundedLT ι]
    (b : Module.Basis ι R M) (N : Submodule R M) : Module.Free R N :=
  Module.Free.of_basis (leadBasis b N)

/-- **A submodule of a free module over a PID is free** (arbitrary, possibly
infinite rank). Chooses a basis of `M`, well-orders its index set (Zermelo), and
applies `free_of_free_pid`.

-- blueprint.tex triviality:submodule-free -/
theorem free_submodule_of_free_pid [Module.Free R M] (N : Submodule R M) :
    Module.Free R N := by
  obtain ⟨_lo, _wf⟩ := exists_wellFoundedLT (Module.Free.ChooseBasisIndex R M)
  exact free_of_free_pid (Module.Free.chooseBasis R M) N

end CFT.Triviality.SubmoduleFreePID
