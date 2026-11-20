/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ProfinitePSylow

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Separation.Connected

/-!
# Compact-abelian `p`-Sylow lifting through a continuous additive map

This module isolates the **sole genuinely topological input** of the U₀-free
finite-layer `p`-Sylow transport of the base seam class (task
`class-formations-6-5-5-4-2-1-3-1-3-2-1`, consumed by its assembly child `-3`).
It is the abstract form of the blueprint's compact pro-cyclic `closure⟨m⟩` /
`ℤ_p·x` step (blueprint.tex ~7615–7642, `\label{cf:tate-les-lc}`(iii)), valid for
level-compact modules precisely because `IsLevelCompact` equips each layer `C^U`
with a **compact Hausdorff** topological-group structure.

## Statement

Let `K` be a compact Hausdorff topological additive abelian group, `Θ` a
profinite (compact Hausdorff, totally disconnected) additive abelian group,
`f : K →+ Θ` a **continuous** additive map, `p` a prime, and
`x ∈ abelianProfinitePSylow p Θ` with `x ∈ Set.range f`. Then `x` lifts to the
`p`-Sylow part of `K`:

    ∃ m₁ : K, m₁ ∈ abelianProfinitePSylow p K ∧ f m₁ = x .

## Proof architecture (two conceptual halves)

The argument splits into an algebraic **divisibility-transfer** bridge and a
topological **compactness assembly**:

* `exists_nsmul_map_eq_of_mem_pSylow_range` (the crux, **proved here**): for
  every `m` coprime to `p` there is `z : K` with `f (m • z) = x`, i.e.
  `x ∈ m • (range f)`. It now factors through two pieces:
  - `exists_map_eq_of_forall_openSubgroup` (proved here): the profinite Cantor
    descent turning `m`-divisibility modulo every open subgroup of `Θ` into exact
    `m`-divisibility — all of the compactness content of the crux; and
  - `exists_map_sub_mem_openSubgroup` (**proved here**): the finite-quotient
    approximate-divisibility input. In each finite quotient `Θ/V` the image of
    `x` is `p`-primary (`pᵏ • q x = 0` for some `k`, order being intrinsic), so a
    Bézout relation `s·m + t·pᵏ = 1` inverts `m` on it: `q x = m•(s•q x)`, and the
    preimage pulls back through `f` to `z := s•w` (where `f w = x`).

* `exists_mem_pSylow_map_eq` (this module, proved here): a finite-intersection /
  Cantor argument packages those single-`m` preimages into one common preimage
  lying in `⋂_{p∤n} n•K = abelianProfinitePSylow p K`. This is the direct analogue
  of `exists_nsmul_pSylow_eq_of_compact` (in `ProfinitePSylow.lean`), which
  handles the `f = id` special case.

The assembly, the profinite Cantor descent, and the finite-quotient
approximate-divisibility input are all machine-checked here; the module is
sorry-free and axiom-clean (`[propext, Classical.choice, Quot.sound]`).
-/

@[expose] public section

namespace ClassFieldTheory

section CompactLift

variable {K Θ : Type*}
  [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [T2Space K]
  [AddCommGroup Θ] [TopologicalSpace Θ] [IsTopologicalAddGroup Θ]
    [CompactSpace Θ] [T2Space Θ] [TotallyDisconnectedSpace Θ]
  {p : ℕ}

omit [IsTopologicalAddGroup K] [T2Space K] [T2Space Θ] in
/-- **Profinite Cantor descent from approximate to exact divisibility** (the
topological half of the divisibility-transfer crux). Let `K` be compact, `Θ`
profinite, `f : K →+ Θ` continuous, and `n : ℕ`. If for **every** open subgroup
`V ≤ Θ` there is `z : K` with `n • f z ≡ x` modulo `V` (i.e. `n • f z - x ∈ V`),
then there is a single `z : K` with `n • f z = x` exactly.

Proof: Cantor's finite-intersection theorem applied to the directed family of
nonempty compact closed sets `P_V = {z : K // n • f z - x ∈ V}` (`V` ranging over
open subgroups of `Θ`, directed under `⊇` via `P_{V⊓W} ⊆ P_V ∩ P_W`). A point of
the (nonempty) intersection satisfies `n • f z - x ∈ V` for every open subgroup
`V`; since `Θ` is profinite the open (normal) subgroups separate points from `0`
(`ProfiniteGrp.exist_openNormalAddSubgroup_sub_open_nhds_of_zero`), so
`n • f z - x = 0`. This isolates all of the compactness content of the crux;
the purely finite/algebraic approximate-divisibility input is
`exists_map_sub_mem_openSubgroup`. -/
-- blueprint.tex cf:tate-les-lc (iii): profinite Cantor descent (~7615–7642)
theorem exists_map_eq_of_forall_openSubgroup (f : K →+ Θ) (hf : Continuous f)
    (n : ℕ) {x : Θ}
    (h : ∀ V : OpenAddSubgroup Θ, ∃ z : K, n • f z - x ∈ V) :
    ∃ z : K, n • f z = x := by
  set t : OpenAddSubgroup Θ → Set K := fun V =>
    (fun z : K => n • f z - x) ⁻¹' (V : Set Θ) with ht
  have hcont : Continuous (fun z : K => n • f z - x) :=
    ((continuous_const_smul n).comp hf).sub continuous_const
  have htcl : ∀ V, IsClosed (t V) := fun V => V.isClosed.preimage hcont
  have htc : ∀ V, IsCompact (t V) := fun V => (htcl V).isCompact
  have htn : ∀ V, (t V).Nonempty := by
    intro V; obtain ⟨z, hz⟩ := h V; exact ⟨z, hz⟩
  have htd : Directed (· ⊇ ·) t := by
    intro V W
    refine ⟨V ⊓ W, ?_, ?_⟩
    · intro z hz; exact hz.1
    · intro z hz; exact hz.2
  obtain ⟨z, hz⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t htd htn htc htcl
  rw [Set.mem_iInter] at hz
  refine ⟨z, ?_⟩
  have hzero : n • f z - x = 0 := by
    by_contra hne
    set y := n • f z - x with hy
    have hopen : IsOpen ({y}ᶜ : Set Θ) := isClosed_singleton.isOpen_compl
    have h0 : (0 : Θ) ∈ ({y}ᶜ : Set Θ) := by simp [Ne.symm hne]
    obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalAddSubgroup_sub_open_nhds_of_zero hopen h0
    exact (hH (hz H.toOpenAddSubgroup)) rfl
  rwa [sub_eq_zero] at hzero

omit [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K] [T2Space Θ]
  [TotallyDisconnectedSpace Θ] in
/-- **Approximate divisibility in every finite quotient** (the finite/algebraic
half of the divisibility-transfer crux, **proved here**). For continuous
`f : K →+ Θ` (K compact, Θ profinite), `x ∈ Θ(p)` lying in `range f`, and `n`
coprime to `p`, there is `z : K` with `n • f z ≡ x` modulo any given open
subgroup `V ≤ Θ`.

Proof (per open subgroup `V`): the finite quotient `Θ ↠ Θ/V` (finite because `V`
is open in the compact `Θ`) carries `x` into its `p`-primary component
`(Θ/V)(p) = AddCommGroup.primaryComponent (Θ/V) p`
(`map_mem_abelianProfinitePSylow` + `abelianProfinitePSylow_eq_primaryComponent`),
so `pᵏ • q x = 0` for some `k` (order is intrinsic to a finite abelian group).
Since `n` is coprime to `pᵏ`, a Bézout relation `s·n + t·pᵏ = 1` inverts `n` on
the `pᵏ`-torsion element `q x`: `q x = n • (s • q x)`. Writing `x = f w` and
taking `z := s • w` gives `q (n • f z) = n • (s • q x) = q x`, i.e.
`n • f z - x ∈ V = ker (Θ ↠ Θ/V)`. This is a single finite-quotient statement
with no compactness / Cantor packaging (that is supplied by
`exists_map_eq_of_forall_openSubgroup`).

Continuity of `f` and positivity of `n` are part of the reusable interface (used
by the callers/reduction) but not needed for this finite-quotient step; the
finiteness of `Θ/V` comes solely from `V` being open in the compact `Θ`. -/
-- blueprint.tex cf:tate-les-lc (iii): finite-quotient approximate divisibility (~7615–7642)
theorem exists_map_sub_mem_openSubgroup (f : K →+ Θ) (_hf : Continuous f) (hp : p.Prime)
    {x : Θ} (hx : x ∈ abelianProfinitePSylow p Θ) (hxr : x ∈ Set.range f)
    (n : ℕ) (_hn : 0 < n) (hnp : ¬ p ∣ n) (V : OpenAddSubgroup Θ) :
    ∃ z : K, n • f z - x ∈ V := by
  classical
  set W : AddSubgroup Θ := V.toAddSubgroup with hW
  -- The finite quotient `Θ/V` and the reduction homomorphism.
  have : Finite (Θ ⧸ W) := AddSubgroup.quotient_finite_of_isOpen W V.isOpen
  set q : Θ →+ Θ ⧸ W := QuotientAddGroup.mk' W with hq
  obtain ⟨w, hw⟩ := hxr
  -- `q x` is `p`-primary in the finite quotient (image of a `p`-Sylow element),
  -- so `pᵏ • q x = 0` for some `k` (order is intrinsic to a finite abelian group).
  have hqxprim : q x ∈ AddCommGroup.primaryComponent (Θ ⧸ W) p := by
    rw [← abelianProfinitePSylow_eq_primaryComponent hp]
    exact map_mem_abelianProfinitePSylow q p hx
  obtain ⟨k, hk⟩ := hqxprim
  have hk' : ((p : ℤ) ^ k) • q x = 0 := by
    rw [← Nat.cast_pow, natCast_zsmul]; exact hk
  -- Bézout in `ℤ`: `n` is coprime to `pᵏ`, so `s·n + t·pᵏ = 1` for some `s, t`.
  have hcop : IsCoprime (n : ℤ) ((p : ℤ) ^ k) := by
    have hnc : Nat.Coprime n (p ^ k) :=
      (Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr hnp)).pow_right k
    simpa using (Nat.isCoprime_iff_coprime (m := n) (n := p ^ k)).mpr hnc
  obtain ⟨s, t, hst⟩ := hcop
  -- On the `pᵏ`-torsion element `q x`, multiplication by `n` is inverted by `s`:
  -- `q x = (s·n + t·pᵏ)•q x = n•(s•q x)`.
  have hqx_eq : (n : ℤ) • ((s : ℤ) • q x) = q x := by
    have expand : (s * (n : ℤ) + t * (p : ℤ) ^ k) • q x = q x := by
      rw [hst, one_zsmul]
    rw [add_zsmul, mul_zsmul, mul_zsmul, hk', smul_zero, add_zero] at expand
    rw [smul_smul, mul_comm, ← smul_smul]
    exact expand
  -- Pull the preimage back through `f`: take `z := s • w`, so `f z = s • x`.
  refine ⟨s • w, ?_⟩
  have hfz : f (s • w) = s • x := by rw [map_zsmul, hw]
  have hqeq : q (n • f (s • w)) = q x := by
    have hnat : (n • f (s • w) : Θ) = (n : ℤ) • f (s • w) := (natCast_zsmul _ _).symm
    rw [hnat, map_zsmul, hfz, map_zsmul]
    exact hqx_eq
  -- The kernel of `q = mk' W` is exactly `W = V`.
  have hqeq' : (↑(n • f (s • w)) : Θ ⧸ W) = ↑x := hqeq
  exact (QuotientAddGroup.eq_iff_sub_mem).mp hqeq'

omit [IsTopologicalAddGroup K] [T2Space K] [T2Space Θ] in
/-- **Divisibility-transfer crux** (blueprint.tex ~7615–7642, `cf:tate-les-lc`(iii);
the compact pro-`p`/prime-to-`p` Sylow decomposition step). For a continuous
additive `f : K →+ Θ` from a compact Hausdorff abelian group to a profinite
abelian group, if `x ∈ abelianProfinitePSylow p Θ` lies in `range f`, then `x` is
`m`-divisible **within `range f`** for every `m` coprime to `p`: there is `z : K`
with `f (m • z) = x`.

The content splits into a profinite **Cantor descent** (proved here as
`exists_map_eq_of_forall_openSubgroup`: exact `m`-divisibility follows from
`m`-divisibility modulo every open subgroup of `Θ`) and a **finite-quotient**
approximate-divisibility input (`exists_map_sub_mem_openSubgroup`, proved here):
in each finite quotient
`Θ/V` the image of `x` is `p`-primary, so—order being intrinsic—a Bézout
relation inverts `m` on it, and the preimage pulls back through `f`. Both halves
are now machine-checked, so the crux (and the whole module) is sorry-free. -/
-- blueprint.tex cf:tate-les-lc (iii): compact Sylow decomposition / ℤ_p·x step (~7615–7642)
theorem exists_nsmul_map_eq_of_mem_pSylow_range (f : K →+ Θ) (hf : Continuous f)
    (hp : p.Prime) {x : Θ} (hx : x ∈ abelianProfinitePSylow p Θ)
    (hxr : x ∈ Set.range f) :
    ∀ m : ℕ, 0 < m → ¬ p ∣ m → ∃ z : K, f (m • z) = x := by
  intro m hm hmp
  -- Reduce the exact divisibility `m • f z = x` to *approximate* divisibility
  -- modulo every open subgroup of `Θ` (the profinite Cantor step, discharged
  -- here by `exists_map_eq_of_forall_openSubgroup`); the remaining
  -- finite-quotient input is `exists_map_sub_mem_openSubgroup` (proved above).
  obtain ⟨z, hz⟩ := exists_map_eq_of_forall_openSubgroup f hf m
    (fun V => exists_map_sub_mem_openSubgroup f hf hp hx hxr m hm hmp V)
  exact ⟨z, by rw [map_nsmul]; exact hz⟩

omit [T2Space Θ] in
/-- **Compact-abelian `p`-Sylow lift through a continuous additive map**
(blueprint.tex ~7615–7642, `\label{cf:tate-les-lc}`(iii)). Let `K` be a compact
Hausdorff abelian topological group, `Θ` a profinite abelian group, `f : K →+ Θ`
continuous, `p` a prime, and `x ∈ abelianProfinitePSylow p Θ` a `p`-Sylow element
lying in `range f`. Then `x` lifts to a `p`-Sylow element of `K`:

    ∃ m₁, m₁ ∈ abelianProfinitePSylow p K ∧ f m₁ = x.

This is the abstract topological input of the U₀-free finite-layer `p`-Sylow
transport (task `class-formations-6-5-5-4-2-1-3-1-3-2-1`, assembled in `-3`).

Proof: a Cantor / finite-intersection argument on the directed family of nonempty
compact closed sets `Pₙ = f⁻¹{x} ∩ (n•K)` (`n` ranging over positive integers
coprime to `p`, directed under `⊇` via `P_{i·j} ⊆ P_i ∩ P_j`). Each `Pₙ` is
nonempty by the divisibility-transfer crux
`exists_nsmul_map_eq_of_mem_pSylow_range`; any point of the (nonempty)
intersection is a preimage of `x` lying in every `n•K`, i.e. in
`abelianProfinitePSylow p K = ⋂_{p∤n} n•K`. -/
-- blueprint.tex cf:tate-les-lc (iii): compact p-Sylow lift through continuous f (~7615–7642)
-- Long proof (≈43 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: it is one application of Cantor's finite-intersection
--   theorem (`IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed`), whose four
--   hypotheses — closed, compact, nonempty, directed — have to be supplied for the family
--   `Pₙ = f⁻¹{x} ∩ n•K`.  Each `have` discharges exactly one of them; nothing repeats.
-- * General lemma to extract, or a construction to fix?  The mathematical input is already
--   extracted: nonemptiness is the divisibility-transfer crux
--   `exists_nsmul_map_eq_of_mem_pSylow_range`, itself split into the Cantor descent
--   `exists_map_eq_of_forall_openSubgroup` and the finite-quotient step
--   `exists_map_sub_mem_openSubgroup`.  A "directed family of compact sets" wrapper would only
--   rename the Mathlib lemma, since the directedness here (`n = i·j`) is family-specific.
-- * Strategy suboptimal or circular?  Not circular — the three lemmas form a chain, and this
--   one is the last link.  The only alternative strategy (an inverse-limit argument over the
--   finite quotients of `K`) needs strictly more machinery than Cantor on `K` itself.
theorem exists_mem_pSylow_map_eq (f : K →+ Θ) (hf : Continuous f)
    (hp : p.Prime) {x : Θ} (hx : x ∈ abelianProfinitePSylow p Θ)
    (hxr : x ∈ Set.range f) :
    ∃ m₁ : K, m₁ ∈ abelianProfinitePSylow p K ∧ f m₁ = x := by
  -- The directed family of closed sets `Pₙ = f⁻¹{x} ∩ (n•K)`, indexed by
  -- positive integers coprime to `p`.
  set t : {n : ℕ // 0 < n ∧ ¬ p ∣ n} → Set K := fun n =>
    (fun y : K => f y) ⁻¹' {x} ∩ Set.range (fun y : K => n.val • y) with ht
  have : Nonempty {n : ℕ // 0 < n ∧ ¬ p ∣ n} := ⟨⟨1, one_pos, hp.not_dvd_one⟩⟩
  have hcont : ∀ n : ℕ, Continuous (fun y : K => n • y) := fun n =>
    continuous_const_smul n
  -- each `Pₙ` is closed …
  have htcl : ∀ n, IsClosed (t n) := by
    intro n
    refine IsClosed.inter (isClosed_singleton.preimage hf) ?_
    have hcpt : IsCompact (Set.range (fun y : K => n.val • y)) := by
      rw [← Set.image_univ]; exact isCompact_univ.image (hcont n.val)
    exact hcpt.isClosed
  -- … hence compact (closed in a compact space) …
  have htc : ∀ n, IsCompact (t n) := fun n => (htcl n).isCompact
  -- … each `Pₙ` is nonempty, by the divisibility-transfer crux …
  have htn : ∀ n, (t n).Nonempty := by
    intro n
    obtain ⟨z, hz⟩ :=
      exists_nsmul_map_eq_of_mem_pSylow_range f hf hp hx hxr n.val n.property.1 n.property.2
    exact ⟨n.val • z, hz, z, rfl⟩
  -- … and the family is directed under `⊇` (via `n = i·j`).
  have htd : Directed (· ⊇ ·) t := by
    intro i j
    refine ⟨⟨i.val * j.val, Nat.mul_pos i.property.1 j.property.1, ?_⟩, ?_, ?_⟩
    · rw [hp.dvd_mul]; push Not; exact ⟨i.property.2, j.property.2⟩
    · rintro y ⟨hy1, w, hw⟩
      refine ⟨hy1, j.val • w, ?_⟩
      change i.val • (j.val • w) = y
      rw [smul_smul]; exact hw
    · rintro y ⟨hy1, w, hw⟩
      refine ⟨hy1, i.val • w, ?_⟩
      change j.val • (i.val • w) = y
      rw [smul_smul, Nat.mul_comm]; exact hw
  -- Cantor: the intersection is nonempty; extract a common preimage in `K(p)`.
  obtain ⟨m₁, hm₁⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t htd htn htc htcl
  rw [Set.mem_iInter] at hm₁
  refine ⟨m₁, ?_, (hm₁ ⟨1, one_pos, hp.not_dvd_one⟩).1⟩
  rw [mem_abelianProfinitePSylow]
  intro n hn hnp
  exact (hm₁ ⟨n, hn, hnp⟩).2

end CompactLift

end ClassFieldTheory
