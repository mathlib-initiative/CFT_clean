/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.SeamCompactLayer

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CompactPSylowLift

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ProfinitePSylowRetraction

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteTopologyLC


/-!
# Same-layer prime-to-`p` `pᵏ`-division lift of `δ⁰(ker ρ)`

This module is the **prime-to-`p` mirror** of the `p`-Sylow same-layer assembly
`exists_tateδ0_eq_layerInfl_pSylow_Nmul_of_seam`
(`CFT/ClassFormations/SeamPSylowAssembly.lean`).  It provides the *same-layer*
`pᵏ`-division lift for the degree-`0` boundary of a `ker ρ` element (task
`class-formations-6-5-5-4-2-2-1-1-1-1-2-1-1`, consumed by
`exists_layerInfl_Nmul_ker_coprime`).

## The two ingredients

* **Compact prime-to-`p` `pᵏ`-division lift** (`exists_map_pk_nsmul_eq_of_ker`,
  proved here): the `p'`-analogue of `exists_mem_pSylow_map_eq`
  (`CFT/ClassFormations/CompactPSylowLift.lean`).  For a continuous additive
  `f : K →+ Θ` from a compact Hausdorff abelian group to a profinite abelian
  group, and `x ∈ Θ` lying in the kernel of the canonical `p`-Sylow retraction
  `ρ_Θ` and in `range f`, there is `a₀ ∈ K` with `f (pᵏ • a₀) = x`.  The division
  happens *inside* the compact `K` (not merely abstractly in `Θ`), which is
  exactly what makes the seam computation land at the **same layer**.

  The proof mirrors `exists_map_sub_mem_openSubgroup` / `exists_mem_pSylow_map_eq`
  with the `p`-primary/prime-to-`p` roles swapped: in every finite quotient
  `Θ/V` the image `q x` has order **coprime to `p`** (`q x` is `pᵉ`-divisible for
  `e = vₚ(exp(Θ/V))` because `x ∈ ker ρ_Θ` — `exists_pk_nsmul_of_ker_pSylowRetraction`
  — so its `p`-Sylow projection `projConst • q x` vanishes,
  `not_dvd_addOrderOf_of_projConst_smul_eq_zero`), hence a Bézout relation inverts
  `pᵏ` on `q x`, and the preimage pulls back through `f`; the profinite Cantor
  descent `exists_map_eq_of_forall_openSubgroup` upgrades this to an exact `pᵏ`-th
  root in `range f`.

* **Seam compact-layer package** (`SeamCompactLayer.lean`): `K = seamCompactLayer j U`,
  `f = seamCompactProj j U`, `ρ = seamCompactRho`, and the descent identity
  `tateδ0_seamCompactProj : δ⁰(f a) = layerInfl A' U (ρ a)`.

## The assembly

`exists_tateδ0_eq_layerInfl_ker_pk_sameLayer`: given `y ∈ ker ρ_T` with a base
lift `a ∈ K` at layer `U` (`f a = y`), applying the compact division lift to `y`
gives `a₀ ∈ K` with `f (pᵏ • a₀) = y`; the descent identity then reads off
`δ⁰(y) = layerInfl A' U (pᵏ • ρ a₀)`, so with `c₁ := ρ a₀`,
`layerInfl A' U (ρ a) = δ⁰(y) = layerInfl A' U ((pᵏ) • c₁)` at the **same** layer
`U`.

### Note on the base-lift hypothesis

The originally-filed deliverable took only `(U, c₀)` with `δ⁰(y) = layerInfl A' U c₀`
and no lift datum.  That form is **not provable**: the compact division lift can
only produce a `pᵏ`-root of `y` *inside the compact layer* `K = seamCompactLayer j U`
when `y ∈ range (seamCompactProj j U)`, i.e. when `y` genuinely lifts at the given
layer `U`.  The hypothesis `δ⁰(y) = layerInfl A' U c₀` does **not** imply this: the
finite-layer boundary can be inflated from a layer `U` where `y` has no lift
(`seamCompactProj j U` is surjective onto `T` only for `U` fine enough to trivialise
a representative of `y`; `seamLayerLift` chooses such a layer per element).  The
actual call site (`exists_tateδ0_eq_layerInfl_ker_pSylow_coprime`) introduces `U`
via `exists_tateδ0_eq_layerInfl`/`exists_seamCompactProj_eq`, which *do* produce a
lift `a`, so the base-lift datum is available there — it must simply be threaded
through the chain (see the follow-up task on the upstream lift-datum threading).
We therefore state the lemma faithfully with the base lift `a` as a hypothesis; it
determines `c₀ := ρ a` via the descent identity.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

section CompactKerDivisionLift

variable {K Θ : Type*}
  [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [T2Space K]
  [AddCommGroup Θ] [TopologicalSpace Θ] [IsTopologicalAddGroup Θ]
    [CompactSpace Θ] [T2Space Θ] [TotallyDisconnectedSpace Θ]

/-- **A `pⁿ`-torsion element of a finite abelian group is killed by `p` raised to
the `p`-adic valuation of the exponent.**  A file-local restatement of the
(private) `pow_factorization_smul_eq_zero`: if `pⁿ • z = 0` then
`p^{vₚ(exp H)} • z = 0`, because `addOrderOf z` is a power `pⁱ` of `p` dividing
`exp H`, so `i ≤ vₚ(exp H)`. -/
private theorem pk_fact_smul_zero {H : Type*} [AddCommGroup H] [Finite H]
    {p : ℕ} (hp : p.Prime) {z : H} {n : ℕ} (hz : (p ^ n) • z = 0) :
    (p ^ (AddMonoid.exponent H).factorization p) • z = 0 := by
  have hdvd_pn : addOrderOf z ∣ p ^ n := addOrderOf_dvd_of_nsmul_eq_zero hz
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp hdvd_pn
  have hdvd_exp : addOrderOf z ∣ AddMonoid.exponent H := AddMonoid.addOrder_dvd_exponent z
  rw [hi] at hdvd_exp
  have hie : i ≤ (AddMonoid.exponent H).factorization p :=
    (hp.pow_dvd_iff_le_factorization AddMonoid.exponent_ne_zero_of_finite).mp hdvd_exp
  have hdvd : addOrderOf z ∣ p ^ (AddMonoid.exponent H).factorization p := by
    rw [hi]; exact pow_dvd_pow p hie
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd

omit [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K] in
omit [T2Space Θ] in
/-- **Approximate `pᵏ`-divisibility of a `ker ρ` element in every finite
quotient** (the prime-to-`p` finite/algebraic half of the compact `pᵏ`-division
lift, `p'`-mirror of `exists_map_sub_mem_openSubgroup`).  For continuous
`f : K →+ Θ` (`K` compact, `Θ` profinite), `x` in the kernel of the profinite
`p`-Sylow retraction `ρ_Θ` and lying in `range f`, and any `k`, there is `z : K`
with `pᵏ • f z ≡ x` modulo any given open subgroup `V ≤ Θ`.

Proof (per open subgroup `V`): in the finite quotient `Θ/V`, the image `q x` has
order **coprime to `p`** — `x` is `pᵉ`-divisible (`e = vₚ(exp(Θ/V))`) since
`x ∈ ker ρ_Θ` (`exists_pk_nsmul_of_ker_pSylowRetraction`), so
`projConst • q x = pᵉ • (projConst • q x₀) = 0` (its `p`-Sylow projection lies in
the `p`-primary component, killed by `pᵉ` via `pk_fact_smul_zero`), whence
`not_dvd_addOrderOf_of_projConst_smul_eq_zero` gives `p ∤ addOrderOf (q x)`.  A
Bézout relation `s·pᵏ + t·d = 1` (`d = addOrderOf (q x)`) inverts `pᵏ`:
`q x = pᵏ • (s • q x)`, and the preimage pulls back through `f` to `z := s • w`
where `f w = x`. -/
-- blueprint.tex cf:tate-les-lc(iii): finite-quotient prime-to-p pᵏ-divisibility (~7620–7642)
theorem exists_map_pk_sub_mem_openSubgroup (f : K →+ Θ) {p : ℕ} (hp : p.Prime)
    {x : Θ} (hx : pSylowRetraction Θ p hp x = 0) (hxr : x ∈ Set.range f)
    (k : ℕ) (V : OpenAddSubgroup Θ) :
    ∃ z : K, (p ^ k) • f z - x ∈ V := by
  -- Length (rule 6): necessary (~40 lines: finite quotient, Bézout inversion of `pᵏ`, pull back);
  -- no extraction; direct, not circular.
  classical
  set W : AddSubgroup Θ := V.toAddSubgroup with hW
  have : Finite (Θ ⧸ W) := AddSubgroup.quotient_finite_of_isOpen W V.isOpen
  set q : Θ →+ Θ ⧸ W := QuotientAddGroup.mk' W with hq
  obtain ⟨w, hw⟩ := hxr
  -- `q x` has order coprime to `p`.
  set e := (AddMonoid.exponent (Θ ⧸ W)).factorization p with he
  obtain ⟨x₀, hx₀⟩ := exists_pk_nsmul_of_ker_pSylowRetraction Θ p hp hx e
  -- `projConst • q x = pᵉ • (projConst • q x₀) = 0`.
  have hprojqx : projConst p (Θ ⧸ W) • q x = 0 := by
    have hqx : q x = (p ^ e) • q x₀ := by rw [← hx₀, map_nsmul]
    have hmem := projConst_smul_mem hp (q x₀)
    rw [AddCommGroup.mem_primaryComponent] at hmem
    obtain ⟨n', hn'⟩ := hmem
    have hkill : (p ^ e) • (projConst p (Θ ⧸ W) • q x₀) = 0 := pk_fact_smul_zero hp hn'
    rw [hqx, ← natCast_zsmul, smul_comm, natCast_zsmul]
    exact hkill
  have hpo : ¬ p ∣ addOrderOf (q x) :=
    not_dvd_addOrderOf_of_projConst_smul_eq_zero hp hprojqx
  set d := addOrderOf (q x) with hd
  -- Bézout: `pᵏ` is coprime to `d`, so `s·pᵏ + t·d = 1`.
  have hcop_nat : Nat.Coprime (p ^ k) d := (hp.coprime_iff_not_dvd.mpr hpo).pow_left k
  have hcop : IsCoprime ((p : ℤ) ^ k) (d : ℤ) := by
    have := (Nat.isCoprime_iff_coprime (m := p ^ k) (n := d)).mpr hcop_nat
    simpa using this
  obtain ⟨s, t, hst⟩ := hcop
  -- `d • q x = 0`, so `pᵏ` acts invertibly on `q x`: `q x = pᵏ • (s • q x)`.
  have hd0 : (d : ℤ) • q x = 0 := by rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero (q x)
  have hqx_eq : ((p : ℤ) ^ k) • ((s : ℤ) • q x) = q x := by
    have expand : (s * (p : ℤ) ^ k + t * (d : ℤ)) • q x = q x := by rw [hst, one_zsmul]
    rw [add_zsmul, mul_zsmul, mul_zsmul, hd0, smul_zero, add_zero] at expand
    rw [smul_smul, mul_comm, ← smul_smul]
    exact expand
  -- Pull the preimage back through `f`: `z := s • w`, so `f z = s • x`.
  refine ⟨(s : ℤ) • w, ?_⟩
  have hfz : f ((s : ℤ) • w) = (s : ℤ) • x := by rw [map_zsmul, hw]
  have hqeq : q ((p ^ k) • f ((s : ℤ) • w)) = q x := by
    rw [map_nsmul, hfz, map_zsmul, ← natCast_zsmul, Nat.cast_pow]
    exact hqx_eq
  have hqeq' : (↑((p ^ k) • f ((s : ℤ) • w)) : Θ ⧸ W) = ↑x := hqeq
  exact (QuotientAddGroup.eq_iff_sub_mem).mp hqeq'

omit [IsTopologicalAddGroup K] [T2Space K] in
omit [T2Space Θ] in
/-- **Compact prime-to-`p` `pᵏ`-division lift through a continuous additive map**
(blueprint.tex ~7620–7642, `\label{cf:tate-les-lc}`(iii); the `p'`-mirror of
`exists_mem_pSylow_map_eq`).  Let `K` be a compact Hausdorff abelian topological
group, `Θ` a profinite abelian group, `f : K →+ Θ` continuous, `p` a prime, and
`x` an element in the kernel of the canonical `p`-Sylow retraction `ρ_Θ` lying in
`range f`.  Then `x` has a `pᵏ`-th root inside `K` along `f`:

    ∃ a₀ : K, f (pᵏ • a₀) = x.

Proof: the profinite Cantor descent `exists_map_eq_of_forall_openSubgroup` (with
`n = pᵏ`) reduces exact `pᵏ`-divisibility of `x` within `range f` to the
finite-quotient approximate divisibility `exists_map_pk_sub_mem_openSubgroup`;
`map_nsmul` then rewrites `pᵏ • f z = x` as `f (pᵏ • z) = x`. -/
-- blueprint.tex cf:tate-les-lc(iii): compact prime-to-p pᵏ-division lift through continuous f
theorem exists_map_pk_nsmul_eq_of_ker (f : K →+ Θ) (hf : Continuous f)
    {p : ℕ} (hp : p.Prime) {x : Θ} (hx : pSylowRetraction Θ p hp x = 0)
    (hxr : x ∈ Set.range f) (k : ℕ) :
    ∃ a₀ : K, f ((p ^ k) • a₀) = x := by
  obtain ⟨z, hz⟩ := exists_map_eq_of_forall_openSubgroup f hf (p ^ k)
    (fun V => exists_map_pk_sub_mem_openSubgroup f hp hx hxr k V)
  exact ⟨z, by rw [map_nsmul]; exact hz⟩

end CompactKerDivisionLift

section Assembly

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable {A' A A'' : Rep ℤ G}

-- Match the `Rep`-carried `Module ℤ` (`.hV2`) pin used by `SeamCompactLayer` and
-- `TateDeltaZeroConcrete`, so the seam/layer maps resolve to the same carriers.

/-- **Same-layer prime-to-`p` `pᵏ`-division lift of `δ⁰(ker ρ)`** (task
`class-formations-6-5-5-4-2-2-1-1-1-1-2-1-1`; blueprint.tex ~7620–7642,
`\label{cf:tate-les-lc}`(iii); the `p'`-mirror of
`exists_tateδ0_eq_layerInfl_pSylow_Nmul_of_seam`).

Let `y ∈ Θ⁰(G,A'')(0)` lie in the kernel of the canonical profinite `p`-Sylow
retraction `ρ` (the prime-to-`p` complement), and suppose `y` has a base lift
`a ∈ K = seamCompactLayer j U` at a finite layer `U` (`seamCompactProj j U a = y`).
Then, at the **same** layer `U`, the finite-layer class `ρ a = seamCompactRho a`
computing `δ⁰(y)` is `pᵏ`-divisible after inflation:

    ∃ c₁, layerInfl A' U (ρ a) = layerInfl A' U ((pᵏ) • c₁) .

Because `δ⁰(y) = layerInfl A' U (ρ a)` (descent identity `tateδ0_seamCompactProj`),
this exhibits `δ⁰(y)` as an inflation of a `pᵏ`-multiple **at the given layer `U`**,
with no refinement to a finer common layer — the key property the finite-group
finish of `exists_layerInfl_Nmul_ker_coprime` needs.

Proof: `y ∈ ker ρ` and `y ∈ range (seamCompactProj j U)` (via the base lift `a`),
so the compact prime-to-`p` `pᵏ`-division lift `exists_map_pk_nsmul_eq_of_ker`
gives `a₀ ∈ K` with `seamCompactProj j U (pᵏ • a₀) = y`.  The descent identity
then reads off `δ⁰(y) = layerInfl A' U (ρ (pᵏ • a₀)) = layerInfl A' U (pᵏ • ρ a₀)`
(`map_nsmul`/`map_zsmul`), and `δ⁰(y) = layerInfl A' U (ρ a)` from the base lift;
set `c₁ := ρ a₀`. -/
-- blueprint.tex cf:tate-les-lc(iii) (same-layer prime-to-p pᵏ-division lift of δ⁰(ker ρ))
theorem exists_tateδ0_eq_layerInfl_ker_pk_sameLayer
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hAdisc : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : LevelCompactSurjHyp A A'' j)
    (p : ℕ) (hp : p.Prime)
    (y : ↥(tateProfinite A'' 0))
    (hy : @pSylowRetraction (↥(tateProfinite A'' 0)) _
            (tateProfiniteTopologyLC A'' hlcA'' 0 le_rfl)
            (isTopologicalAddGroup_tateProfiniteLC A'' hlcA'' 0 le_rfl)
            (compactSpace_tateProfiniteLC A'' hlcA'' 0 le_rfl)
            (totallyDisconnectedSpace_tateProfiniteLC A'' hlcA'' 0 le_rfl)
            p hp y = 0)
    (U : OpenNormalSubgroup G)
    (a : seamCompactLayer j U)
    (hay : seamCompactProj j U a = y)
    (k : ℕ) :
    ∃ (c₁ : (tateCohomologyFunctor (1 : ℤ)).obj
            (Rep.quotientToInvariants A' (U : Subgroup G))),
      layerInfl A' U (seamCompactRho i j hexact hmono U a)
        = layerInfl A' U (((p : ℤ) ^ k) • c₁) := by
  -- Profinite topological-group structure on `T = tateProfinite A'' 0`.
  let tT : TopologicalSpace ↥(tateProfinite A'' 0) :=
    tateProfiniteTopologyLC A'' hlcA'' 0 le_rfl
  have : @IsTopologicalAddGroup _ tT _ :=
    isTopologicalAddGroup_tateProfiniteLC A'' hlcA'' 0 le_rfl
  have : @CompactSpace _ tT := compactSpace_tateProfiniteLC A'' hlcA'' 0 le_rfl
  have : @T2Space _ tT := t2Space_tateProfiniteLC A'' hlcA'' 0 le_rfl
  have : @TotallyDisconnectedSpace _ tT :=
    totallyDisconnectedSpace_tateProfiniteLC A'' hlcA'' 0 le_rfl
  -- Compact-Hausdorff topological-group structure on `K = seamCompactLayer j U`.
  let tK : TopologicalSpace ↥(seamCompactLayer j U) :=
    seamCompactLayerTopology (j := j) hlcA U
  have : @IsTopologicalAddGroup _ tK _ :=
    seamCompactLayer_isTopologicalAddGroup hlcA U
  have : @CompactSpace _ tK := seamCompactLayer_compactSpace hlcA hlcA'' hf U
  have : @T2Space _ tK := seamCompactLayer_t2Space hlcA U
  -- Compact prime-to-`p` `pᵏ`-division lift: `a₀ ∈ K` with `f (pᵏ • a₀) = y`.
  obtain ⟨a₀, ha₀⟩ :=
    exists_map_pk_nsmul_eq_of_ker (seamCompactProj j U)
      (seamCompactProj_continuous j hlcA hlcA'' hf U) hp hy ⟨a, hay⟩ k
  refine ⟨seamCompactRho i j hexact hmono U a₀, ?_⟩
  -- LHS = δ⁰(f a) = δ⁰(y).
  have hL : layerInfl A' U (seamCompactRho i j hexact hmono U a)
      = (tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj).hom y := by
    rw [← tateδ0_seamCompactProj i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj U a, hay]
  -- RHS = δ⁰(f (pᵏ • a₀)) = δ⁰(y).
  have hR : (tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj).hom y
      = layerInfl A' U (((p : ℤ) ^ k) • seamCompactRho i j hexact hmono U a₀) := by
    rw [← ha₀,
      tateδ0_seamCompactProj i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj U ((p ^ k) • a₀)]
    congr 1
    rw [map_nsmul, ← natCast_zsmul, Nat.cast_pow]
  rw [hL, hR]

end Assembly

end ClassFieldTheory
