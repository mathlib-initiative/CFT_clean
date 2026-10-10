/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.SeamCompactLayer

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CompactPSylowLift

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteTopologyLC


/-!
# U₀-free finite-layer `p`-Sylow transport: the reusable assembly lemma

This module performs the **final assembly** of the U₀-free finite-layer
`p`-Sylow transport (task `class-formations-6-5-5-4-2-1-3-1-3-2-1`), combining
the two isolated inputs

* the compact-abelian `p`-Sylow lift through a continuous additive map
  (`exists_mem_pSylow_map_eq`, `CFT/ClassFormations/CompactPSylowLift.lean`,
  child `-1`), and
* the compact rep-layer seam package `K`, `f : K →+ T`, `ρ : K →+ L` with its
  descent identity `δ⁰(f a) = infl_U(ρ a)`
  (`CFT/ClassFormations/SeamCompactLayer.lean`, child `-2`)

into the single reusable lemma with the **exact conclusion** the `Nmul` sorry
(`exists_tateδ0_eq_layerInfl_pSylow_Nmul` in
`CFT/ClassFormations/TateDeltaZeroConcrete.lean`) consumes:

    ∃ (U : OpenNormalSubgroup G) (N k : ℕ) (c₀ : L),
      ¬ p ∣ N ∧ Nat.card (G ⧸ U) = N · pᵏ ∧
      δ⁰(x) = layerInfl A' U (N • c₀) .

## Proof route (blueprint.tex ~7615–7642, `\label{cf:tate-les-lc}`(iii))

Given `x ∈ Θ⁰(G,A'')(p)`:

1. `exists_seamCompactProj_eq` produces an open normal `U` and a base lift
   `a ∈ K = seamCompactLayer j U` with `f a = x` (`f = seamCompactProj`).
   The layer index factors automatically: `N = ordCompl[p] #(G/U)`,
   `k = (#(G/U)).factorization p`, `¬ p ∣ N`, `#(G/U) = N·pᵏ`.
2. `K` is compact Hausdorff, `T = tateProfinite A'' 0` is profinite, and `f` is
   continuous (`seamCompactProj_continuous`); since `x ∈ T(p)` lies in
   `range f` (via `a`), the compact `p`-Sylow lift `exists_mem_pSylow_map_eq`
   gives `m₁ ∈ K(p)` with `f m₁ = x`.
3. `ρ m₁ ∈ L(p)` by `map_mem_abelianProfinitePSylow` (`ρ` additive; purely
   algebraic). `L(p) = abelianProfinitePSylow p L = ⋂_{p∤n} n • L`, so `ρ m₁` is
   in particular `N`-divisible (`p ∤ N`, `0 < N`): there is `c₀ ∈ L` with
   `N • c₀ = ρ m₁`.  (No finiteness / primary-component detour is needed: the
   canonical `abelianProfinitePSylow` *is* the intersection of the `n • L`.)
4. The seam descent `tateδ0_seamCompactProj` gives
   `δ⁰(x) = δ⁰(f m₁) = layerInfl A' U (ρ m₁) = layerInfl A' U (N • c₀)`.

## Note on the corrected target

The parent's originally-stated deliverable ("the *base* class `c` lies in
`L(p)`") is slightly too strong and not needed: the base class may carry a
prime-to-`p` part in `L`.  What is true and sufficient — and faithful to the
blueprint's `ℤ_p·x` argument, which works with the `p`-adapted representative —
is that a `p`-adapted representative `m₁ ∈ K(p)` gives `ρ m₁ ∈ L(p)` with the
same inflated boundary `δ⁰(x)`, yielding exactly the `Nmul` conclusion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

section Assembly

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable {A' A A'' : Rep ℤ G}

-- Match the `Rep`-carried `Module ℤ` (`.hV2`) pin used by `SeamCompactLayer` and
-- `TateDeltaZeroConcrete`, so the seam/layer maps resolve to the same carriers.

/-- **U₀-free finite-layer `p`-Sylow transport — the reusable assembly lemma**
(task `class-formations-6-5-5-4-2-1-3-1-3-2-1`; blueprint.tex ~7615–7642,
`\label{cf:tate-les-lc}`(iii)).  For a `p`-Sylow element `x ∈ Θ⁰(G,A'')(p)` the
degree-`0` boundary `δ⁰(x)` is, at a `p ∤ N` finite layer `U`
(`#(G/U) = N·pᵏ`), the inflation of an `N`-*multiple* `N • c₀` of a finite-layer
class `c₀ ∈ Ĥ¹(G/U,(A')ᵁ)`.

This has the **exact conclusion** the `Nmul` sorry
(`exists_tateδ0_eq_layerInfl_pSylow_Nmul`) consumes, so that
`class-formations-6-5-5-4-2-1-3-1-3-2` discharges that sorry in one line.

Proof: assemble the compact rep-layer seam package (`exists_seamCompactProj_eq`,
`tateδ0_seamCompactProj`, `seamCompactProj_continuous`) with the compact
`p`-Sylow lift (`exists_mem_pSylow_map_eq`) and the algebraic seam hom `ρ`
(`seamCompactRho`, `map_mem_abelianProfinitePSylow`); `N`-divisibility of `ρ m₁`
is read straight off `mem_abelianProfinitePSylow`. -/
-- blueprint.tex cf:tate-les-lc(iii) (`δ⁰(x) = infl_U(N·c₀)` via the compact ℤ_p·x lift, ~7615–7642)
theorem exists_tateδ0_eq_layerInfl_pSylow_Nmul_of_seam
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : LevelCompactSurjHyp A A'' j)
    (p : ℕ) (hp : p.Prime)
    (x : ↥(tateProfinite A'' 0))
    (hx : x ∈ abelianProfinitePSylow p (↥(tateProfinite A'' 0))) :
    ∃ (U : OpenNormalSubgroup G) (N k : ℕ)
      (c₀ : (tateCohomologyFunctor (1 : ℤ)).obj
            (Rep.quotientToInvariants A' (U : Subgroup G))),
      ¬ p ∣ N ∧ Nat.card (G ⧸ (U : Subgroup G)) = N * p ^ k ∧
      (tateδ0 i j hij hexact hmono hA hSE hlcA hlcA'' hf hsurj).hom x
        = layerInfl A' U (N • c₀) := by
  -- Length (rule 6): necessary (~40 lines, mostly installing the two local topologies);
  -- no extraction (the assembly steps are already lemmas); direct, not circular.
  -- (1) Base layer `U` and a base lift `a ∈ K` with `f a = x`.
  obtain ⟨U, a, hax⟩ := exists_seamCompactProj_eq i j hij hA hSE hlcA'' x
  -- Compact-Hausdorff topological-group structure on `K = seamCompactLayer j U`.
  let tK : TopologicalSpace ↥(seamCompactLayer j U) :=
    seamCompactLayerTopology (j := j) hlcA U
  have : @IsTopologicalAddGroup _ tK _ :=
    seamCompactLayer_isTopologicalAddGroup hlcA U
  have : @CompactSpace _ tK := seamCompactLayer_compactSpace hlcA hlcA'' hf U
  have : @T2Space _ tK := seamCompactLayer_t2Space hlcA U
  -- Profinite topological-group structure on `T = tateProfinite A'' 0`.
  let tT : TopologicalSpace ↥(tateProfinite A'' 0) :=
    tateProfiniteTopologyLC A'' hlcA'' 0 le_rfl
  have : @IsTopologicalAddGroup _ tT _ :=
    isTopologicalAddGroup_tateProfiniteLC A'' hlcA'' 0 le_rfl
  have : @CompactSpace _ tT := compactSpace_tateProfiniteLC A'' hlcA'' 0 le_rfl
  have : @T2Space _ tT := t2Space_tateProfiniteLC A'' hlcA'' 0 le_rfl
  have : @TotallyDisconnectedSpace _ tT :=
    totallyDisconnectedSpace_tateProfiniteLC A'' hlcA'' 0 le_rfl
  -- (2) Compact `p`-Sylow lift: `m₁ ∈ K(p)` with `f m₁ = x`.
  obtain ⟨m₁, hm₁mem, hm₁x⟩ :=
    exists_mem_pSylow_map_eq (seamCompactProj j U)
      (seamCompactProj_continuous j hlcA hlcA'' hf U) hp hx ⟨a, hax⟩
  -- The layer index factorization `#(G/U) = N·pᵏ`, `¬ p ∣ N`, `0 < N`.
  have : Finite (G ⧸ (U : Subgroup G)) := inferInstance
  set n := Nat.card (G ⧸ (U : Subgroup G)) with hn
  have hn0 : n ≠ 0 := Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  set N := ordCompl[p] n with hNdef
  set k := n.factorization p with hkdef
  have hNp : ¬ p ∣ N := Nat.not_dvd_ordCompl hp hn0
  have hNpos : 0 < N := Nat.ordCompl_pos p hn0
  have hcard : n = N * p ^ k := by
    rw [hNdef, hkdef, mul_comm]; exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  -- (3) `ρ m₁ ∈ L(p)`; hence `N`-divisible (`p ∤ N`, `0 < N`): `N • c₀ = ρ m₁`.
  have hρmem : seamCompactRho i j hexact hmono U m₁
      ∈ abelianProfinitePSylow p _ :=
    map_mem_abelianProfinitePSylow (seamCompactRho i j hexact hmono U) p hm₁mem
  obtain ⟨c₀, hc₀⟩ := (mem_abelianProfinitePSylow.mp hρmem) N hNpos hNp
  -- (4) Seam descent: `δ⁰(x) = δ⁰(f m₁) = infl_U(ρ m₁) = infl_U(N • c₀)`.
  refine ⟨U, N, k, c₀, hNp, hcard, ?_⟩
  rw [← hm₁x,
    tateδ0_seamCompactProj i j hij hexact hmono hA hSE hlcA hlcA'' hf hsurj U m₁,
    hc₀]

end Assembly

end ClassFieldTheory
