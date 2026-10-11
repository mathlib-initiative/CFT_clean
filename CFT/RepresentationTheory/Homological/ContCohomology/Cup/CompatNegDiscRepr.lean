/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Basic

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.DeflationFiberSum

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.DeflationTateNegOne

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.TateNegOnePresentation

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation


/-!
# Negative-factor finite-layer regime representative bundles
(task `dual-5-2-2-4-3-compat-lc-3-3-1-2-2-1`)

This module is the **profinite-free** piece of the negative-factor
representative extraction (B-repr negative factor).  It never mentions
`tateProfinite`, its limit projections/connecting maps, the evaluation cups,
`φ`, or the two-term identity — it is pure finite-layer content, reusable and
independent of the limit→layer bridge child `…-2-2-2`.

For a **finite group** `G`, a module `A : Rep k G`, a normal subgroup
`U : Subgroup G` (the deflation layer), and a Tate class of degree `q - 1 ≤ 0`,
each bundle below packages, in one self-contained existence lemma:

* an explicit complete-standard-resolution cocycle / norm-kernel / invariant
  representative of the class, together with its cocycle / side-condition proof;
* the class-identification equation `z = <explicit class>`;
* the **deflation-representation identity** describing `deflation A U (q-1)` of
  the class as the matching explicit class on the fixed representation
  `Rep.quotientToInvariants A U` (module over the further layer `G ⧸ U`).

There is one bundle per regime:

* `q - 1 ≤ -2` (`Int.negSucc N`, `[NeZero N]`):
  `exists_tateNegClass` + `deflation_tateNegClass_deflFiberSumFun`
  (`deflFiberSumFun` transversal-fibre-sum form);
* `q - 1 = -1`: `exists_tateNegOneClass` + `deflationTateNegOne_tateNegOneClass`
  (`tateNegOneClass` coefficient-norm form);
* `q - 1 = 0` (seam): `exists_tateH0Class` + `deflation_tateH0Class`
  (`tateH0Class` invariant-inclusion form).

These are genuine **assembly** lemmas over the existing finite-layer machinery,
not re-proofs: each applies the `exists_tate*Class` extraction and then the
matching deflation-representation lemma and bundles the results, mirroring the
consumption pattern in `CFT/ClassFormations/DeflationCupProjection*.lean`.

Faithful to blueprint `cf:tate-les-lc` (negative range) and the deflation chain
(`profinite-cohom:deflation-chain`, `foundations:tate-def`).
-/

@[expose] public section

open CategoryTheory
open ContinuousCohomology

namespace ContinuousCohomology

universe u

-- Match the finite-layer context of `DeflationFiberSum.lean` so the reused
-- deflation lemmas apply verbatim.
-- Route P (p15-finite-refactor-7): hypothesis binder [Fintype _] -> [Finite _];
-- enumerations required by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- `Fintype` out of `[Finite]`: `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` supplies the same `Fintype.ofFinite` datum (idiom of
-- `CFT/ProfiniteCup/DeflationFiberSum.lean`).
noncomputable local instance instFintypeOfFiniteCNDR (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α
variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
  (A : Rep.{u, u, u} k G) (U : Subgroup G) [U.Normal] [DecidablePred (· ∈ U)]
  [Finite U] [DecidableEq (G ⧸ U)]

omit [DecidablePred (· ∈ U)] in
/-- **Finite-layer regime bundle, `q - 1 ≤ -2` (`deflFiberSumFun` form).**

For a degree-`Int.negSucc N` (`≤ -2`) Tate class `z` of `A` over the finite
group `G`, extract a complete-standard-resolution cocycle value function `x`
representing `z` as `groupCohomology.tateNegClass A N x hx`, and package the deflation
identity: `deflation A U (Int.negSucc N)` of `z` is the `tateNegClass` on
`Rep.quotientToInvariants A U` of the transversal fibre-sum value function
`deflFiberSumFun A U N x`.

This is the direct assembly of `exists_tateNegClass` (`Basic.lean`) and
`deflation_tateNegClass_deflFiberSumFun` (`DeflationFiberSum.lean`); it is the
`q - 1 ≤ -2` representative bundle consumed by the limit→layer bridge. -/
-- blueprint.tex cf:tate-les-lc (negative range) + profinite-cohom:deflation-chain (i ≤ -2)
theorem finiteLayer_tateNeg_bundle (N : ℕ) [NeZero N]
    (hi : (Int.negSucc N : ℤ) ≤ 0)
    (z : tateCohomology A (Int.negSucc N)) :
    ∃ (x : Rep.EquivariantValueFun A (Fin (N + 1) → G))
      (hx : TateCohomology.IsCompleteResolutionCocycle A N x),
      z = groupCohomology.tateNegClass A N x hx ∧
      (deflation A U (Int.negSucc N) hi).hom z
        = groupCohomology.tateNegClass (Rep.quotientToInvariants A U) N (deflFiberSumFun A U N x)
            (isCompleteResolutionCocycle_deflFiberSumFun A U N x hx) := by
  obtain ⟨x, hx, rfl⟩ := exists_tateNegClass A N z
  exact ⟨x, hx, rfl, deflation_tateNegClass_deflFiberSumFun A U N x hx hi⟩

omit [DecidableEq G] [DecidablePred (· ∈ U)] [DecidableEq (G ⧸ U)] in
/-- **Finite-layer regime bundle, `q - 1 = -1` (`tateNegOneClass` form).**

For a degree-`(-1)` Tate class `z` of `A` over the finite group `G`, extract a
norm-kernel representative `a ∈ ₙA` with side condition `ha`, representing `z` as
`groupCohomology.tateNegOneClass A a ha`, and package the deflation identity:
`deflation A U (-1)` of `z` is the `tateNegOneClass` on `Rep.quotientToInvariants A U` of the
coefficient norm `normToInvariants A U a`, with the corresponding norm-kernel
side condition `ha'` (derived from `ha` via `normToInvariants_mem_normKer`).

This is the direct assembly of `exists_tateNegOneClass` (`Basic.lean`) and
`deflationTateNegOne_tateNegOneClass` (`DeflationTateNegOne.lean`), transported
along `deflation_apply_negOne`. -/
-- blueprint.tex cf:tate-les-lc (negative range) + profinite-cohom:deflation (clause (iii), i = -1)
theorem finiteLayer_tateNegOne_bundle (hi : (-1 : ℤ) ≤ 0)
    (z : tateCohomology A (-1)) :
    ∃ (a : A)
      (ha : (TateCohomology.normCoinvariantsToInvariants A).hom
              (((Rep.coinvariantsMk k G).app A).hom a) = 0)
      (ha' : (TateCohomology.normCoinvariantsToInvariants (Rep.quotientToInvariants A U)).hom
              (((Rep.coinvariantsMk k (G ⧸ U)).app (Rep.quotientToInvariants A U)).hom
                (normToInvariants A U a)) = 0),
      z = groupCohomology.tateNegOneClass A a ha ∧
      (deflation A U (-1) hi).hom z
        = groupCohomology.tateNegOneClass (Rep.quotientToInvariants A U)
            (normToInvariants A U a) ha' := by
  obtain ⟨a, ha, rfl⟩ := exists_tateNegOneClass A z
  -- Derive the layer norm-kernel side condition from `ha` (see
  -- `normToInvariants_normCoinvariants_eq_zero` in `ClassFormations`; inlined
  -- here to avoid an upward dependency on `ClassFormations`).
  have ha' : (TateCohomology.normCoinvariantsToInvariants (Rep.quotientToInvariants A U)).hom
      (((Rep.coinvariantsMk k (G ⧸ U)).app (Rep.quotientToInvariants A U)).hom
        (normToInvariants A U a)) = 0 := by
    have hmem := normToInvariants_mem_normKer A U
      ⟨a, mem_normKer_of_normCoinvariants_eq_zero A a ha⟩
    have hsum := LinearMap.mem_ker.1 hmem
    rw [Representation.norm, LinearMap.sum_apply] at hsum
    exact groupCohomology.normCoinvariants_eq_zero_of_sum_rho _ _ hsum
  refine ⟨a, ha, ha', rfl, ?_⟩
  rw [deflation_apply_negOne]
  exact deflationTateNegOne_tateNegOneClass A U a ha ha'

omit [DecidableEq G] [DecidablePred (· ∈ U)] [DecidableEq (G ⧸ U)] in
/-- **Finite-layer regime bundle, `q - 1 = 0` (seam, `tateH0Class` form).**

For a degree-`0` Tate class `z` of `A` over the finite group `G`, extract an
invariant representative `x ∈ Aᴳ`, representing `z` as `groupCohomology.tateH0Class A x`,
and package the (seam) deflation identity: `deflation A U 0` of `z` is the
`tateH0Class` on `Rep.quotientToInvariants A U` of the same invariant included into
`(A^U)^{G/U}` via `invariantsInclToFixed A U x`.

This is the direct assembly of `exists_tateH0Class` and `deflation_tateH0Class`
(both `Basic.lean`). -/
-- blueprint.tex cf:tate-les-lc (seam) + profinite-cohom:deflation (clause (ii), i = 0)
theorem finiteLayer_tateH0_bundle (z : tateCohomology A 0) :
    ∃ (x : A.ρ.invariants),
      z = groupCohomology.tateH0Class A x ∧
      (deflation A U 0 (le_refl 0)).hom z
        = groupCohomology.tateH0Class (Rep.quotientToInvariants A U)
            (invariantsInclToFixed A U x) := by
  obtain ⟨x, rfl⟩ := exists_tateH0Class A z
  exact ⟨x, rfl, deflation_tateH0Class A U x⟩

end ContinuousCohomology
