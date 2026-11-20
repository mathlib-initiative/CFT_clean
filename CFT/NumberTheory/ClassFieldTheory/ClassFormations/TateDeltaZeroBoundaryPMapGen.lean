/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateDeltaZeroConcreteGen

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ProfinitePSylowExact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ProfinitePSylowMap

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESMapContinuityLC

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.SeamPSylowAssemblyGen


/-!
# The general-`k` degree-`0` boundary `p`-map `δ₀p` (`cf:tate-les-lc`(iii), by-hand node)

This module is the **general coefficient-ring `k`** analogue of
`CFT/ClassFormations/TateDeltaZeroBoundaryPMap.lean` (which was stated only for
`Rep ℤ G`, `G : Type`, over the ℤ-concrete boundary `tateδ0`).  The `p`-part
assembly `tateLES_pPart` (`TateLESStatementPPart.lean`) is stated over a general
`CommRing k` and its degree-`0` seam is the general-`k` boundary `tateδ0Gen`
(`TateDeltaZeroConcreteGen.lean`), so it needs a general-`k` boundary `p`-map.

For the general-`k` degree-`0` connecting map
`δ⁰ = tateδ0Gen : Θ⁰(G,A'') ⟶ Θ¹(G,A')` we build

* `tateδ0pGen : Θ⁰(G,A'')(p) →+ Θ¹(G,A')(p)`
  — the restriction of `δ⁰` to the profinite `p`-Sylow of the source, landing in
  the discrete `p`-primary component of the target (well defined by the membership
  crux `tateδ0Gen_pSylow_mem_primaryComponent`);
* `tateδ0pGen_coe` — the `(δ₀p-coh)` clause `↑(δ₀p x) = δ⁰(↑x)` (definitional);
* `tateδ0pGen_exact_at_A''` — the `(b2⁰)` clause
  `Function.Exact (pPrimaryMap Θ⁰(j) p) δ₀p`; and
* `tateδ0pGen_exact_at_A'` — the `(b3⁰)` clause
  `Function.Exact δ₀p (primaryComponentMap Θ¹(i) p)`.

## The two by-hand finite-layer cruxes (general `k`)

Exactly as in the ℤ case, two facts are genuinely by-hand finite-layer content
(they do **not** follow from continuity + torsion + exactness alone — the
`p`-Sylow of a general torsion group properly contains its `p`-primary component,
cf. Prüfer `ℤ(q^∞)`).  They are the general-`k` analogues of
`tateδ0_pSylow_mem_primaryComponent` and `exists_mem_pSylow_tateδ0_eq`:

* `tateδ0Gen_pSylow_mem_primaryComponent` (MEMBERSHIP) — reduced
  (`class-formations-6-5-5-4-3-1`, machine-checked finite-layer torsion glue) to
  the general-`k` seam `Nmul` helper `exists_tateδ0Gen_eq_layerInfl_pSylow_Nmul`,
  whose topological substance is deferred to `class-formations-6-5-5-4-3-1-1`;
* `tateδ0Gen_ker_pSylowRetraction_primary_eq_zero` (the finite-layer core that
  `δ⁰` kills the `p`-primary part of the prime-to-`p` complement `ker ρ`) —
  deferred to `class-formations-6-5-5-4-3-2-1`.

The prime-to-`p` surjectivity correction `exists_mem_pSylow_tateδ0Gen_eq` (the
`(b3⁰)` `ker ⊆ range` correction) is now **machine-checked** here: its glue
(retraction correction `b := ρ x`, plus the `p`-primary difference argument)
mirrors the ℤ proof `exists_mem_pSylow_tateδ0_eq` and consumes the membership
crux together with `tateδ0Gen_ker_pSylowRetraction_primary_eq_zero` above.

Everything else — the construction `tateδ0pGen`, the coherence `tateδ0pGen_coe`,
the continuous-target `(b2⁰)` exactness (the profinite `p`-Sylow retraction glue),
and the `(b3⁰)` glue consuming the surjectivity crux — is machine-checked here.
This mirrors the ℤ decomposition: the two cruxes are the deep leaves; the
assembly is generic (the ℤ generic proofs port verbatim, swapping `tateδ0` for
`tateδ0Gen` and dropping the standalone `IsDiscrete A` hypothesis in favour of
`hA.isDiscrete`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

section GenK

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
variable {A' A A'' : Rep k G}

/-- **The general-`k` finite-layer `p`-Sylow lift is an `N`-multiple** (general-`k`
analogue of `exists_tateδ0_eq_layerInfl_pSylow_Nmul`; blueprint.tex ~7615–7642,
`\label{cf:tate-les-lc}`(iii), the `ψ`/`ℤ_p·x` construction).  For a `p`-Sylow
element `x ∈ Θ⁰(G,A'')(p)` the boundary `δ⁰(x) = tateδ0Gen(x)` is, at a `p ∤ N`
finite layer `U` (`#(G/U) = N·pᵏ`), the inflation of an `N`-*multiple* `N • c₀`
of a finite-layer class `c₀ ∈ Ĥ¹(G/U,(A')ᵁ)`.

This is the genuine topological substance of the membership crux — the compact
pro-cyclic `closure⟨m⟩` / `ℤ_p·x` lift — and does **not** follow from exactness
+ torsion (an additive hom carries `p`-Sylow into `p`-Sylow only, and `p`-Sylow ⊋
`p`-primary for a general torsion group, cf. Prüfer `ℤ(q^∞)`, `q ≠ p`).  It is the
general-`k` port of the ℤ seam assembly
`exists_tateδ0_eq_layerInfl_pSylow_Nmul_of_seam`
(`CFT/ClassFormations/SeamPSylowAssembly.lean`): the compact rep-layer `K`, the
continuous additive seam projection `f : K →+ Θ⁰(G,A'')`, the compact `p`-Sylow
lift `exists_mem_pSylow_map_eq`, and the additive seam hom `ρ : K →+ L` into the
layer group `L = Ĥ¹(G/U,(A')ᵁ)`, with the descent identity
`δ⁰(f a) = infl_U(ρ a)`.  Proof deferred to `class-formations-6-5-5-4-3-1-1`. -/
-- blueprint.tex cf:tate-les-lc(iii) (`δ⁰(x) = infl_U(N·c₀)` via compact ℤ_p·x lift, gen k, ~7615)
theorem exists_tateδ0Gen_eq_layerInfl_pSylow_Nmul
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact)
    (p : ℕ) (hp : p.Prime)
    (x : ↥(tateProfinite A'' 0))
    (hx : x ∈ abelianProfinitePSylow p (↥(tateProfinite A'' 0))) :
    ∃ (U : OpenNormalSubgroup G) (N k' : ℕ)
      (c₀ : (tateCohomologyFunctor (1 : ℤ)).obj
            (Rep.quotientToInvariants A' (U : Subgroup G))),
      ¬ p ∣ N ∧ Nat.card (G ⧸ (U : Subgroup G)) = N * p ^ k' ∧
      (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom x
        = layerInfl A' U (N • c₀) :=
  -- The general-`k` seam assembly (`SeamPSylowAssemblyGen.lean`) has the exact
  -- conclusion: base lift + compact `p`-Sylow lift + `N`-divisibility + descent.
  exists_tateδ0Gen_eq_layerInfl_pSylow_Nmul_of_seam i j hij hexact hmono
    hA' hA hA'' hi hj h hSE p hp x hx

/-- **`δ⁰` respects `p`-parts: MEMBERSHIP** (general-`k` analogue of
`tateδ0_pSylow_mem_primaryComponent`; blueprint.tex ~7615–7642,
`\label{cf:tate-les-lc}`(iii)).  The general-`k` degree-`0` connecting map
`δ⁰ = tateδ0Gen` carries the profinite `p`-Sylow part of `Θ⁰(G,A'')` into the
`p`-primary component of `Θ¹(G,A')`.

Proof (machine-checked reduction, `class-formations-6-5-5-4-3-1`).  By
`exists_tateδ0Gen_eq_layerInfl_pSylow_Nmul` the boundary is, at a `p ∤ N` finite
layer `U` (`#(G/U) = N·pᵏ`), the inflation of an `N`-*multiple* `N • c₀` of a
finite-layer class `c₀ ∈ Ĥ¹(G/U,(A')ᵁ)`.  The layer group is annihilated by
`#(G/U) = N·pᵏ` (`card_smul_layerTate`), so `pᵏ • (N • c₀) = (N·pᵏ) • c₀
= #(G/U) • c₀ = 0`; inflation is additive, hence `pᵏ • δ⁰(x) = infl_U(0) = 0`,
i.e. `δ⁰(x) ∈ Θ¹(G,A')(p)`.  This is exactly the finite-layer torsion step that
avoids the Prüfer pathology: it is *finiteness* of the layer that turns the
`N`-multiple into a `p`-power-torsion element.  The remaining topological
substance — that the boundary is such an inflation at a `p ∤ N` layer (the
blueprint's compact `ℤ_p·x` lift) — is isolated in the `_Nmul` helper. -/
-- blueprint.tex cf:tate-les-lc(iii) (δ⁰ sends Θ⁰A''(p) into Θ¹A'(p), general k, ~7615–7642)
theorem tateδ0Gen_pSylow_mem_primaryComponent
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact)
    (p : ℕ) (hp : p.Prime)
    (x : ↥(tateProfinite A'' 0))
    (hx : x ∈ abelianProfinitePSylow p (↥(tateProfinite A'' 0))) :
    (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom x
      ∈ AddCommGroup.primaryComponent (↥(tateProfinite A' 1)) p := by
  obtain ⟨U, N, k', c₀, hpN, hcard, hδ⟩ :=
    exists_tateδ0Gen_eq_layerInfl_pSylow_Nmul i j hij hexact hmono hA' hA hA''
      hi hj h hSE p hp x hx
  -- `#(G/U) = N·pᵏ` annihilates the finite layer group `Ĥ¹(G/U,(A')ᵁ)`.
  have hcard0 : Nat.card (G ⧸ (U : Subgroup G)) • c₀ = 0 := by
    rw [Nat.card_eq_fintype_card]
    exact card_smul_layerTate U 1 c₀
  rw [hδ, AddCommGroup.mem_primaryComponent]
  refine ⟨k', ?_⟩
  -- `pᵏ • infl_U(N • c₀) = infl_U((pᵏ·N) • c₀) = infl_U(#(G/U) • c₀) = infl_U 0 = 0`.
  rw [← map_nsmul, smul_smul,
    show p ^ k' * N = Nat.card (G ⧸ (U : Subgroup G)) from by rw [hcard]; ring,
    hcard0, map_zero]

/-- **`N`-multiple of `δ⁰(ker ρ)` is a prime-to-`p` layer inflation (general `k`)**
(general-`k` analogue of `exists_layerInfl_Nmul_ker_coprime`; blueprint.tex
~7615–7642, `\label{cf:tate-les-lc}`(iii)).  For `y` in the kernel of the profinite
`p`-Sylow retraction (the prime-to-`p` complement) with `δ⁰(y) = layerInfl A' U c₀`
and `#(G/U) = N·pᵏ` (`p ∤ N`), the `p`-primary layer summand `N • c₀` inflates to a
class that is *itself* the inflation of a finite-layer class **of order coprime to
`p`**.

This is the finite-layer construction half carrying the genuine topological content
of `y ∈ ker ρ` (the general-`k` port of the ℤ subtree
`exists_layerInfl_Nmul_ker_coprime` ← `exists_tateδ0_eq_layerInfl_ker_pk_sameLayer`,
`SeamKerDivisionLift.lean`).  Given it, the number-theoretic finish (the
`layerInfl_ker_pk_finish` step: the element is simultaneously `pᵏ`-torsion and of
order dividing `addOrderOf w` coprime to `p`, hence `0`) is coefficient-agnostic
and is discharged in `layerInfl_pPrimary_ker_eq_zeroGen` below.

Proof deferred to child `class-formations-6-5-5-4-3-2-1-1-1-1-1`. -/
-- blueprint.tex cf:tate-les-lc(iii) (N•δ⁰(ker ρ) is a prime-to-p layer inflation, gen k)
-- Long proof (≈45 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: lift `y` to a compact seam representative, factor the layer
--   index, apply the same-layer division lift and combine two descent identities.
-- * General lemma to extract?  The order bound is now
--   `not_dvd_addOrderOf_zsmul_of_nsmul_eq_zero` (`ProfinitePSylowExact`); the layer-index
--   factorisation `#(G/V) = M·p^{k_V}` recurs in four proofs of this file pair and could become
--   a lemma in the module defining `card_smul_layerTate`.
-- * Strategy suboptimal or circular?  Neither: it works at the refined layer `V` exactly so as
--   not to need a base lift at `U`.
theorem exists_layerInfl_Nmul_ker_coprimeGen
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact)
    (p : ℕ) (hp : p.Prime)
    (y : ↥(tateProfinite A'' 0))
    (hy : @pSylowRetraction (↥(tateProfinite A'' 0)) _
            (tateProfiniteTopologyLC A'' hA'' 0 le_rfl)
            (isTopologicalAddGroup_tateProfiniteLC A'' hA'' 0 le_rfl)
            (compactSpace_tateProfiniteLC A'' hA'' 0 le_rfl)
            (totallyDisconnectedSpace_tateProfiniteLC A'' hA'' 0 le_rfl)
            p hp y = 0)
    (U : OpenNormalSubgroup G)
    (c₀ : (tateCohomologyFunctor (1 : ℤ)).obj
            (Rep.quotientToInvariants A' (U : Subgroup G)))
    (hUc : (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom y
              = layerInfl A' U c₀)
    (N k : ℕ) (hpN : ¬ p ∣ N)
    (hcard : Fintype.card (G ⧸ (U : Subgroup G)) = N * p ^ k) :
    ∃ (W : OpenNormalSubgroup G)
      (w : (tateCohomologyFunctor (1 : ℤ)).obj
            (Rep.quotientToInvariants A' (W : Subgroup G))),
      ¬ p ∣ addOrderOf w ∧
      layerInfl A' U ((N : ℤ) • c₀) = layerInfl A' W w := by
  -- port-source binds `hpN`, `hcard` without using it; the statement is kept
  -- (binder names are statement text), the hypothesis is consumed here for the linter.
  have _ := hpN
  have _ := hcard
  -- The genuine `ker ρ` content: reconstruct a compact seam representative of `y`
  -- **internally** via the general-`k` seam package.  `hUc` locates `δ⁰(y)` at
  -- layer `U`, but need not expose `y ∈ range (seamCompactProjGen j U)`, so we do
  -- **not** work at `U`; instead `exists_seamCompactProjGen_eq` produces a genuine
  -- lift `aV ∈ K` of `y` at some layer `V`, and we build the prime-to-`p` witness
  -- there.  (This is why the general-`k` statement can drop the ℤ base-lift
  -- parameters `(a, hay)`: they are recovered internally at a possibly-finer
  -- layer `V`.)
  obtain ⟨V, aV, haV⟩ := exists_seamCompactProjGen_eq i j hij hA hSE hA'' y
  -- Factor the layer-`V` index `n_V = #(G/V) = M·p^{k_V}`, `p ∤ M`.
  set nV := Fintype.card (G ⧸ (V : Subgroup G)) with hnV
  have hnV0 : nV ≠ 0 := by
    rw [hnV, ← Nat.card_eq_fintype_card]
    exact Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  set M := ordCompl[p] nV with hMdef
  set kV := nV.factorization p with hkVdef
  have hpM : ¬ p ∣ M := Nat.not_dvd_ordCompl hp hnV0
  have hcardV : nV = M * p ^ kV := by
    rw [hMdef, hkVdef, mul_comm]; exact (Nat.ordProj_mul_ordCompl_eq_self nV p).symm
  -- Same-layer prime-to-`p` `p^{k_V}`-division lift of `δ⁰(y)` at layer `V`.
  obtain ⟨c₁, hc₁⟩ :=
    exists_tateδ0Gen_eq_layerInfl_ker_pk_sameLayer i j hij hexact hmono hA' hA hA''
      hi hj h hSE p hp y hy V aV haV kV
  -- Descent at layer `V`: `δ⁰(y) = layerInfl A' V (ρ aV)`.
  have hδV : (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom y
      = layerInfl A' V (seamCompactRho i j hexact hmono V aV) := by
    rw [← haV,
      tateδ0Gen_seamCompactProj i j hij hexact hmono hA' hA hA'' hi hj h hSE V aV]
  -- Combine with the division lift: `δ⁰(y) = layerInfl A' V ((p^{k_V}) • c₁)`.
  have hδVc : (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom y
      = layerInfl A' V (((p : ℤ) ^ kV) • c₁) := by
    rw [hδV, hc₁]
  -- Witness at layer `V`: `w := (N · p^{k_V}) • c₁`.
  refine ⟨V, ((N : ℤ) * (p : ℤ) ^ kV) • c₁, ?_, ?_⟩
  · -- `¬ p ∣ addOrderOf w`: `M • w = N · (#(G/V) • c₁) = 0`, so `addOrderOf w ∣ M`
    -- (prime to `p`): the `p^{k_V}` factor kills the `p`-primary part of the layer class.
    exact not_dvd_addOrderOf_zsmul_of_nsmul_eq_zero hpM
      (by rw [← hcardV]; exact card_smul_layerTate V 1 c₁) (N : ℤ)
  · -- `layerInfl A' U (N • c₀) = N • δ⁰(y) = layerInfl A' V ((N·p^{k_V}) • c₁) = layerInfl A' V w`.
    rw [map_zsmul, ← hUc, hδVc, ← map_zsmul, smul_smul]

/-- **The `p`-primary summand of the finite-layer class computing `δ⁰(y)`
inflates to `0` for `y ∈ ker ρ`** (general-`k` analogue of
`layerInfl_pPrimary_ker_eq_zero`; blueprint.tex ~7620–7642,
`\label{cf:tate-les-lc}`(iii)).  If `y` lies in the kernel of the canonical
profinite `p`-Sylow retraction of `Θ⁰(G,A'')` (its prime-to-`p` complement) and
`δ⁰(y) = layerInfl A' U c₀` at a finite layer `U` with `#(G/U) = N·pᵏ` (`p ∤ N`),
then the `p`-primary summand `(a·N)•c₀` of the layer class inflates to `0`, for
**every** integer coefficient `a`.

This is the genuine topological/finite-layer `pᵏ`-divisibility substance of the
prime-to-`p` half (the general-`k` port of the ℤ subtree
`layerInfl_pPrimary_ker_eq_zero` ← `layerInfl_ker_pk_finish`,
`exists_layerInfl_Nmul_ker_coprime`, `exists_tateδ0_eq_layerInfl_ker_pk_sameLayer`,
`TateDeltaZeroBoundaryPMap.lean` lines ~210–470 and `SeamKerDivisionLift.lean`).
The finite-layer core: `(a·N)•c₀` is always `pᵏ`-torsion
(`pᵏ·(a·N)•c₀ = a·#(G/U)•c₀ = 0`, `card_smul_layerTate`); the prime-to-`p`
hypothesis `y ∈ ker ρ` (`y` is `pᵏ`-divisible on its pro-prime-to-`p` closure,
`exists_pk_nsmul_of_ker_pSylowRetraction`) forces that `p`-primary part to vanish.

Proof deferred to child `class-formations-6-5-5-4-3-2-1-1-1-1`. -/
-- blueprint.tex cf:tate-les-lc(iii) (p-primary summand of δ⁰(ker ρ) inflates to 0, general k)
theorem layerInfl_pPrimary_ker_eq_zeroGen
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact)
    (p : ℕ) (hp : p.Prime)
    (y : ↥(tateProfinite A'' 0))
    (hy : @pSylowRetraction (↥(tateProfinite A'' 0)) _
            (tateProfiniteTopologyLC A'' hA'' 0 le_rfl)
            (isTopologicalAddGroup_tateProfiniteLC A'' hA'' 0 le_rfl)
            (compactSpace_tateProfiniteLC A'' hA'' 0 le_rfl)
            (totallyDisconnectedSpace_tateProfiniteLC A'' hA'' 0 le_rfl)
            p hp y = 0)
    (U : OpenNormalSubgroup G)
    (c₀ : (tateCohomologyFunctor (1 : ℤ)).obj
            (Rep.quotientToInvariants A' (U : Subgroup G)))
    (hUc : (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom y
              = layerInfl A' U c₀)
    (N k : ℕ) (hpN : ¬ p ∣ N)
    (hcard : Fintype.card (G ⧸ (U : Subgroup G)) = N * p ^ k)
    (a : ℤ) :
    layerInfl A' U ((a * (N : ℤ)) • c₀) = 0 := by
  -- MACHINE-CHECKED REDUCTION (`class-formations-6-5-5-4-3-2-1-1-1-1`).  The
  -- genuine finite-layer construction — a prime-to-`p` layer representative `w`
  -- with `layerInfl A' U (N • c₀) = layerInfl A' W w` — is isolated in
  -- `exists_layerInfl_Nmul_ker_coprimeGen` (child
  -- `class-formations-6-5-5-4-3-2-1-1-1-1-1`).  Here we discharge the
  -- coefficient-agnostic number-theoretic finish (the ℤ `layerInfl_ker_pk_finish`
  -- step) and factor the integer coefficient `a` out linearly (`map_zsmul`).
  obtain ⟨W, w, hwp, hEq⟩ :=
    exists_layerInfl_Nmul_ker_coprimeGen i j hij hexact hmono hA' hA hA'' hi hj h hSE
      p hp y hy U c₀ hUc N k hpN hcard
  set g := layerInfl A' U ((N : ℤ) • c₀) with hgdef
  -- `addOrderOf g ∣ addOrderOf w` (a prime-to-`p` number): `g` is the image of `w`.
  have hdvd1 : addOrderOf g ∣ addOrderOf w := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [hEq, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  -- `addOrderOf g ∣ pᵏ`: `pᵏ • g = layerInfl A' U (#(G/U) • c₀) = 0`.
  have hc0 : (N * p ^ k) • c₀ = 0 := by
    have hh := card_smul_layerTate U 1 c₀; rwa [hcard] at hh
  have hdvd2 : addOrderOf g ∣ p ^ k := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [hgdef, ← map_nsmul]
    have hsm : (p ^ k) • ((N : ℤ) • c₀)
        = (0 : (tateCohomologyFunctor (1 : ℤ)).obj
              (Rep.quotientToInvariants A' (U : Subgroup G))) := by
      rw [natCast_zsmul, smul_smul, mul_comm]; exact hc0
    rw [hsm, map_zero]
  -- A natural number dividing both `pᵏ` and a number coprime to `p` is `1`.
  have hcop : Nat.Coprime (addOrderOf w) (p ^ k) :=
    ((hp.coprime_iff_not_dvd.mpr hwp).symm.pow_right k)
  have hcop' : Nat.gcd (addOrderOf w) (p ^ k) = 1 := hcop
  have hg1 : addOrderOf g ∣ 1 := by
    have hgd := Nat.dvd_gcd hdvd1 hdvd2; rwa [hcop'] at hgd
  have hB : g = 0 := AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp hg1)
  -- Factor the integer coefficient `a` out linearly.
  calc layerInfl A' U ((a * (N : ℤ)) • c₀)
      = layerInfl A' U (a • ((N : ℤ) • c₀)) := by rw [mul_smul]
    _ = a • layerInfl A' U ((N : ℤ) • c₀) := by rw [map_zsmul]
    _ = a • (0 : ↥(tateProfinite A' 1)) := by rw [← hgdef, hB]
    _ = 0 := zsmul_zero a

/-- **Finite-layer prime-to-`p` locating lemma for `δ⁰` on `ker ρ`** (general-`k`
analogue of `exists_tateδ0_eq_layerInfl_ker_pSylow_coprime`; blueprint.tex
~7620–7642, `\label{cf:tate-les-lc}`(iii)).  If `y` lies in the kernel of the
canonical profinite `p`-Sylow retraction of `Θ⁰(G,A'')` (its prime-to-`p`
complement), then its boundary `δ⁰(y) = tateδ0Gen(y)` is the finite-layer
inflation `layerInfl A' U c` of a class `c` whose additive order is **coprime to
`p`** (`¬ p ∣ addOrderOf c`).

This is the genuine topological/finite-layer divisibility substance of the
prime-to-`p` half (the general-`k` port of the ℤ subtree
`exists_tateδ0_eq_layerInfl_ker_pSylow_coprime`
← `layerInfl_pPrimary_ker_eq_zero`, `layerInfl_ker_pk_finish`,
`exists_layerInfl_Nmul_ker_coprime`, `exists_pk_nsmul_of_ker_pSylowRetraction`,
`TateDeltaZeroBoundaryPMap.lean` lines ~210–640).  By `exists_eq_layerInflGen`
the boundary is `δ⁰(y) = layerInfl A' U c₀` at a finite layer `U` with
`#(G/U) = N·pᵏ`, `(N,p)=1`; the prime-to-`p` condition `y ∈ ker ρ` (`y` is
`pᵏ`-divisible on its pro-prime-to-`p` closure via
`exists_pk_nsmul_of_ker_pSylowRetraction`) forces the `p`-primary summand of the
layer class to inflate to `0`, leaving a representative `c` whose order is prime
to `p`.  Reuse the general-`k` layer-inflation API in
`TateDeltaZeroConcreteGen.lean` and the coefficient-agnostic p-Sylow machinery.
(The topology on `↥(tateProfinite A'' 0)` is the transported profinite topology
`tateProfiniteTopologyLC A'' hA'' 0 le_rfl` with its four space facts, spelled out
in `hy` so the statement elaborates at top level.)

Proof deferred to child `class-formations-6-5-5-4-3-2-1-1-1`. -/
-- blueprint.tex cf:tate-les-lc(iii) (δ⁰(ker ρ) inflates a prime-to-p layer class, general k)
theorem exists_tateδ0Gen_eq_layerInfl_ker_pSylow_coprime
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact)
    (p : ℕ) (hp : p.Prime)
    (y : ↥(tateProfinite A'' 0))
    (hy : @pSylowRetraction (↥(tateProfinite A'' 0)) _
            (tateProfiniteTopologyLC A'' hA'' 0 le_rfl)
            (isTopologicalAddGroup_tateProfiniteLC A'' hA'' 0 le_rfl)
            (compactSpace_tateProfiniteLC A'' hA'' 0 le_rfl)
            (totallyDisconnectedSpace_tateProfiniteLC A'' hA'' 0 le_rfl)
            p hp y = 0) :
    ∃ (U : OpenNormalSubgroup G)
      (c : (tateCohomologyFunctor (1 : ℤ)).obj
            (Rep.quotientToInvariants A' (U : Subgroup G))),
      ¬ p ∣ addOrderOf c ∧
      (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom y
        = layerInfl A' U c := by
  -- MACHINE-CHECKED REDUCTION (`class-formations-6-5-5-4-3-2-1-1-1`).  The genuine
  -- topological substance — that `y ∈ ker ρ` forces the `p`-primary summand of the
  -- finite-layer class computing `δ⁰(y)` to inflate to `0` — is isolated in
  -- `layerInfl_pPrimary_ker_eq_zeroGen` (child
  -- `class-formations-6-5-5-4-3-2-1-1-1-1`).  Here we discharge the finite-group
  -- Bézout / primary-decomposition finish, mirroring the ℤ proof
  -- `exists_tateδ0_eq_layerInfl_ker_pSylow_coprime`: locate `δ⁰(y)` as a finite
  -- layer inflation (`exists_eq_layerInflGen`), split the layer class `c₀`
  -- (annihilated by `#(G/U) = N·pᵏ`, `p∤N`) into its `p`-primary part `(a·N)•c₀`
  -- and prime-to-`p` part `c := (b·pᵏ)•c₀` via Bézout; the latter has order
  -- dividing `N` (prime to `p`), and `δ⁰(y) = layerInfl c` once the child kills
  -- the `p`-primary summand.
  set δy := (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom y with hδydef
  -- Locate `δ⁰(y)` as an inflation of a single finite-layer class (general-`k`
  -- joint surjectivity of `layerInfl`).
  obtain ⟨U, c₀, hUc'⟩ := exists_eq_layerInflGen A' δy
  have hUc : δy = layerInfl A' U c₀ := hUc'.symm
  -- Factor the layer index `n = #(G/U) = N·pᵏ` with `p ∤ N`.
  set n := Fintype.card (G ⧸ (U : Subgroup G)) with hn
  have hn0 : n ≠ 0 := by
    rw [hn, ← Nat.card_eq_fintype_card]
    exact Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  set N := ordCompl[p] n with hNdef
  set k := n.factorization p with hkdef
  have hpN : ¬ p ∣ N := Nat.not_dvd_ordCompl hp hn0
  have hcard : n = N * p ^ k := by
    rw [hNdef, hkdef, mul_comm]; exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  -- The finite layer group is annihilated by `n = #(G/U)`; Bézout on `(N, pᵏ)` splits `c₀`
  -- into the `p`-primary summand `(a·N)•c₀` and a summand `c` of order prime to `p`.
  have hann : (N * p ^ k) • c₀ = 0 := by rw [← hcard]; exact card_smul_layerTate U 1 c₀
  obtain ⟨a, c, hpc, hsplit⟩ := exists_zsmul_add_eq_of_nsmul_eq_zero_coprime hp hpN hann
  -- The `p`-primary summand inflates to `0` (child).
  have hchild : layerInfl A' U ((a * (N : ℤ)) • c₀) = 0 :=
    layerInfl_pPrimary_ker_eq_zeroGen i j hij hexact hmono hA' hA hA'' hi hj h hSE
      p hp y hy U c₀ hUc N k hpN hcard a
  refine ⟨U, c, hpc, ?_⟩
  rw [hUc, ← hsplit, map_add, hchild, zero_add]

/-- **`δ⁰` sends the prime-to-`p` complement to prime-to-`p`-torsion** (general-`k`
analogue of `tateδ0_ker_pSylowRetraction_coprime_annihilator`; blueprint.tex
~7620–7642, `\label{cf:tate-les-lc}`(iii)).  If `y` lies in the kernel of the
canonical profinite `p`-Sylow retraction of `Θ⁰(G,A'')` (its prime-to-`p`
complement), then `δ⁰(y) = tateδ0Gen(y)` is annihilated by some positive integer
`d` coprime to `p` — i.e. its additive order is prime to `p`.

This is the genuine finite-layer content, stated **without** any `p`-primary
hypothesis on `δ⁰(y)` (the general-`k` port of the ℤ subtree
`tateδ0_ker_pSylowRetraction_coprime_annihilator`
← `exists_tateδ0_eq_layerInfl_ker_pSylow_coprime`,
`TateDeltaZeroBoundaryPMap.lean` lines ~210–640).  By `exists_eq_layerInflGen`
the boundary is `δ⁰(y) = layerInfl A' U c₀` at a finite layer `U` with
`#(G/U) = N·pᵏ`, `(N,p)=1`; the prime-to-`p` condition `y ∈ ker ρ` (`y` is
`pᵏ`-divisible on its pro-prime-to-`p` closure via
`exists_pk_nsmul_of_ker_pSylowRetraction`) forces the `p`-primary part of the
layer class to inflate to `0`, leaving `δ⁰(y)` in the prime-to-`p` (order coprime
to `p`) part of the finite layer group.  Reuse the general-`k` layer-inflation API
in `TateDeltaZeroConcreteGen.lean` and the coefficient-agnostic p-Sylow machinery.

Proof deferred to child `class-formations-6-5-5-4-3-2-1-1`. -/
-- blueprint.tex cf:tate-les-lc(iii) (δ⁰ of prime-to-p part is prime-to-p torsion, general k)
theorem tateδ0Gen_ker_pSylowRetraction_coprime_annihilator
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact)
    (p : ℕ) (hp : p.Prime)
    (y : ↥(tateProfinite A'' 0))
    (hy : @pSylowRetraction (↥(tateProfinite A'' 0)) _
            (tateProfiniteTopologyLC A'' hA'' 0 le_rfl)
            (isTopologicalAddGroup_tateProfiniteLC A'' hA'' 0 le_rfl)
            (compactSpace_tateProfiniteLC A'' hA'' 0 le_rfl)
            (totallyDisconnectedSpace_tateProfiniteLC A'' hA'' 0 le_rfl)
            p hp y = 0) :
    ∃ d : ℕ, 0 < d ∧ ¬ p ∣ d ∧
      d • (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom y = 0 := by
  -- MACHINE-CHECKED REDUCTION (`class-formations-6-5-5-4-3-2-1-1`).  The genuine
  -- topological/divisibility substance — locating `δ⁰(y)` as the inflation of a
  -- prime-to-`p` finite-layer class — is isolated in
  -- `exists_tateδ0Gen_eq_layerInfl_ker_pSylow_coprime` (child
  -- `class-formations-6-5-5-4-3-2-1-1-1`), mirroring the ℤ reduction
  -- `tateδ0_ker_pSylowRetraction_coprime_annihilator`
  -- ← `exists_tateδ0_eq_layerInfl_ker_pSylow_coprime`.  Here we discharge the
  -- coprime/order finish: `addOrderOf c` is a positive prime-to-`p` annihilator
  -- of the finite-layer class `c` (its order divides the layer index `#(G/U)`),
  -- and inflation carries it to a prime-to-`p` annihilator of `δ⁰(y)`.
  obtain ⟨U, c, hpc, hUc⟩ :=
    exists_tateδ0Gen_eq_layerInfl_ker_pSylow_coprime i j hij hexact hmono hA' hA
      hA'' hi hj h hSE p hp y hy
  -- `c` has finite additive order: the finite layer group is annihilated by its
  -- index `#(G/U)` (`card_smul_layerTate`).
  have hcard0 : Fintype.card (G ⧸ (U : Subgroup G)) • c = 0 := card_smul_layerTate U 1 c
  have hdvd : addOrderOf c ∣ Fintype.card (G ⧸ (U : Subgroup G)) :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr hcard0
  have hd0 : 0 < addOrderOf c := by
    refine Nat.pos_of_ne_zero (fun h0 => ?_)
    rw [h0, Nat.zero_dvd] at hdvd
    exact absurd hdvd Fintype.card_pos.ne'
  -- `d := addOrderOf c` is a positive prime-to-`p` annihilator of `δ⁰(y)`.
  refine ⟨addOrderOf c, hd0, hpc, ?_⟩
  rw [hUc, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]

/-- **`δ⁰` kills the `p`-primary part of the prime-to-`p` complement** (general-`k`
analogue of `tateδ0_ker_pSylowRetraction_primary_eq_zero`; blueprint.tex ~7620–7642,
`\label{cf:tate-les-lc}`(iii)).  If `y` lies in the kernel of the canonical
profinite `p`-Sylow retraction of `Θ⁰(G,A'')` (its prime-to-`p` complement) and yet
`δ⁰(y) = tateδ0Gen(y)` is `p`-primary, then `δ⁰(y) = 0`.

This is a genuine by-hand finite-layer fact (the general-`k` port of the ℤ
subtree `tateδ0_ker_pSylowRetraction_primary_eq_zero`
← `tateδ0_ker_pSylowRetraction_coprime_annihilator`, `TateDeltaZeroBoundaryPMap.lean`
lines ~210–720).  A prime-to-`p` element `y ∈ ker ρ` is `pᵏ`-divisible on its
pro-prime-to-`p` closure, so `y = pᵏ y₀`; at a common finite layer `U` with
`#(G/U) = N·pᵏ` the boundary `δ⁰(y)` is a `pᵏ`-multiple of a layer class, and the
layer group is `#(G/U)`-annihilated, so its `p`-primary part is killed by `pᵏ`;
hence a `p`-primary `δ⁰(y)` must vanish.

MACHINE-CHECKED REDUCTION (`class-formations-6-5-5-4-3-2-1`): this is discharged
by the coprime/order finish below, consuming the strictly weaker prime-to-`p`
core `tateδ0Gen_ker_pSylowRetraction_coprime_annihilator` (child
`class-formations-6-5-5-4-3-2-1-1`, no `p`-primary hypothesis).  Given `δ⁰(y)` is
*both* `p`-primary (`hprim`: killed by `pⁿ`) and killed by some `d` coprime to
`p` (the child), its additive order divides `gcd(pⁿ, d) = 1`, hence `δ⁰(y) = 0` —
exactly the blueprint's "the `p`-primary and prime-to-`p` parts of a finite
torsion group intersect trivially" step (mirrors the ℤ finish
`tateδ0_ker_pSylowRetraction_primary_eq_zero`). -/
-- blueprint.tex cf:tate-les-lc(iii) (δ⁰ kills p-primary of prime-to-p part, general k)
theorem tateδ0Gen_ker_pSylowRetraction_primary_eq_zero
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact)
    (p : ℕ) (hp : p.Prime)
    (y : ↥(tateProfinite A'' 0))
    (hy : @pSylowRetraction (↥(tateProfinite A'' 0)) _
            (tateProfiniteTopologyLC A'' hA'' 0 le_rfl)
            (isTopologicalAddGroup_tateProfiniteLC A'' hA'' 0 le_rfl)
            (compactSpace_tateProfiniteLC A'' hA'' 0 le_rfl)
            (totallyDisconnectedSpace_tateProfiniteLC A'' hA'' 0 le_rfl)
            p hp y = 0)
    (hprim : (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom y
              ∈ AddCommGroup.primaryComponent (↥(tateProfinite A' 1)) p) :
    (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom y = 0 := by
  -- The prime-to-`p` core: `δ⁰(y)` is killed by some `d` coprime to `p`.
  obtain ⟨d, _hd0, hpd, hdy⟩ :=
    tateδ0Gen_ker_pSylowRetraction_coprime_annihilator i j hij hexact hmono hA' hA
      hA'' hi hj h hSE p hp y hy
  -- `hprim`: `δ⁰(y)` is `p`-primary, killed by `pⁿ`.
  rw [AddCommGroup.mem_primaryComponent] at hprim
  obtain ⟨n, hn⟩ := hprim
  set v := (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom y with hvdef
  -- The additive order of `v` divides both `d` and `pⁿ`, which are coprime.
  have hdvd_d : addOrderOf v ∣ d := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hdy
  have hdvd_p : addOrderOf v ∣ p ^ n := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn
  have hcop : Nat.Coprime d (p ^ n) := ((hp.coprime_iff_not_dvd.mpr hpd).symm).pow_right n
  have hone : addOrderOf v = 1 :=
    Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hdvd_d hdvd_p)
  exact AddMonoid.addOrderOf_eq_one_iff.mp hone

/-- **`p`-Sylow preimage of a `p`-primary boundary value** (general-`k` analogue
of `exists_mem_pSylow_tateδ0_eq`; blueprint.tex ~7620–7642, the prime-to-`p` half
of the `δ⁰ = δ⁰(p) ⊕ δ⁰(p')` splitting).  If `c ∈ Θ¹(G,A')(p)` is the image of
some `x` under `δ⁰ = tateδ0Gen`, then it is already the image of a `p`-Sylow
element `b` of `Θ⁰(G,A'')`.

This is the `(b3⁰)` `ker ⊆ range` correction: an unrestricted preimage `x`
(from `tateδ0Gen_exact_at_A'`) is corrected into the `p`-Sylow by the canonical
retraction `b := ρ x`; that `δ⁰` kills the resulting prime-to-`p` difference
`x − b` is the finite-layer content.  Proof deferred to
`class-formations-6-5-5-4-3-2`. -/
-- blueprint.tex cf:tate-les-lc(iii) (p-Sylow preimage of a p-primary δ⁰-value, general k)
-- Long proof (≈42 tactic lines); three questions (PORT_STANDARD.md §3 rule 7): the general-`k`
-- copy of `exists_mem_pSylow_tateδ0_eq`, same answers (topology block + retraction
-- bookkeeping; the finite-layer content is `tateδ0Gen_ker_pSylowRetraction_primary_eq_zero`).
theorem exists_mem_pSylow_tateδ0Gen_eq
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact)
    (p : ℕ) (hp : p.Prime)
    {c : ↥(tateProfinite A' 1)}
    (hc : c ∈ AddCommGroup.primaryComponent (↥(tateProfinite A' 1)) p)
    {x : ↥(tateProfinite A'' 0)}
    (hx : (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom x = c) :
    ∃ b, b ∈ abelianProfinitePSylow p (↥(tateProfinite A'' 0)) ∧
      (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom b = c := by
  -- MACHINE-CHECKED REDUCTION (`class-formations-6-5-5-4-3-2`): mirrors the ℤ proof
  -- `exists_mem_pSylow_tateδ0_eq`.  The `p`-Sylow correction `b := ρ x` of the given
  -- preimage `x` is discharged here; the remaining finite-layer core — that `δ⁰`
  -- kills the `p`-primary part of the prime-to-`p` complement `ker ρ` — is isolated
  -- as `tateδ0Gen_ker_pSylowRetraction_primary_eq_zero`
  -- (child `class-formations-6-5-5-4-3-2-1`).
  -- Transported profinite topological-group structure on the degree-`0` source.
  let tA'' : TopologicalSpace ↥(tateProfinite A'' 0) :=
    tateProfiniteTopologyLC A'' hA'' 0 le_rfl
  have : @IsTopologicalAddGroup _ tA'' _ :=
    isTopologicalAddGroup_tateProfiniteLC A'' hA'' 0 le_rfl
  have : @CompactSpace _ tA'' := compactSpace_tateProfiniteLC A'' hA'' 0 le_rfl
  have : @T2Space _ tA'' := t2Space_tateProfiniteLC A'' hA'' 0 le_rfl
  have : @TotallyDisconnectedSpace _ tA'' :=
    totallyDisconnectedSpace_tateProfiniteLC A'' hA'' 0 le_rfl
  set δ := (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom with hδdef
  -- `b := ρ x`, the `p`-Sylow correction of the preimage `x`.
  set b := pSylowRetraction (↥(tateProfinite A'' 0)) p hp x with hbdef
  have hbmem : b ∈ abelianProfinitePSylow p (↥(tateProfinite A'' 0)) :=
    pSylowRetraction_mem _ p hp x
  refine ⟨b, hbmem, ?_⟩
  -- `δ b` is `p`-primary (membership crux on the `p`-Sylow element `b`).
  have hδb : δ b ∈ AddCommGroup.primaryComponent (↥(tateProfinite A' 1)) p :=
    tateδ0Gen_pSylow_mem_primaryComponent i j hij hexact hmono hA' hA hA''
      hi hj h hSE p hp b hbmem
  -- `δ x = c` is `p`-primary.
  have hδx : δ x ∈ AddCommGroup.primaryComponent (↥(tateProfinite A' 1)) p := by
    rw [hx]; exact hc
  -- `y = x - b` lies in `ker ρ` (idempotence of the retraction).
  have hyker : pSylowRetraction (↥(tateProfinite A'' 0)) p hp (x - b) = 0 := by
    rw [map_sub, hbdef, pSylowRetraction_idem, sub_self]
  -- `δ (x - b)` is `p`-primary (difference of two `p`-primary elements).
  have hδxb : δ (x - b) ∈ AddCommGroup.primaryComponent (↥(tateProfinite A' 1)) p := by
    rw [map_sub]; exact AddSubgroup.sub_mem _ hδx hδb
  -- The finite-layer core: `δ` kills that prime-to-`p` `p`-primary element.
  have hzero : δ (x - b) = 0 :=
    tateδ0Gen_ker_pSylowRetraction_primary_eq_zero i j hij hexact hmono hA' hA hA''
      hi hj h hSE p hp (x - b) hyker hδxb
  -- Hence `δ b = δ x = c`.
  rw [map_sub] at hzero
  have hbc : δ b = δ x := (sub_eq_zero.mp hzero).symm
  rw [hbc, hx]

/-- **The general-`k` bespoke degree-`0` boundary `p`-map** (`\label{cf:tate-les-lc}`(iii)
boundary node, general `k`).  The restriction of `δ⁰ = tateδ0Gen` to the
profinite `p`-Sylow of `Θ⁰(G,A'')`, landing (well defined by the membership crux
`tateδ0Gen_pSylow_mem_primaryComponent`) in the discrete `p`-primary component of
`Θ¹(G,A')`. -/
-- blueprint.tex cf:tate-les-lc(iii) (δ₀p, the by-hand boundary p-map, general k, ~7548–7642)
-- A transparent wrapper: the codRestriction of the known composite `δ⁰ ∘ (p-Sylow).subtype`
-- along the membership crux, the same shape as `primaryComponentMap`/`pPrimaryMap`.  Tagged
-- `implicit_reducible` so that unfolding it is not a seam (PORT_STANDARD.md rule 2).
@[implicit_reducible]
noncomputable def tateδ0pGen
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact)
    (p : ℕ) (hp : p.Prime) :
    abelianProfinitePSylow p (↥(tateProfinite A'' 0)) →+
      AddCommGroup.primaryComponent (↥(tateProfinite A' 1)) p :=
  (((tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom.toAddMonoidHom).comp
    (abelianProfinitePSylow p (↥(tateProfinite A'' 0))).subtype).codRestrict
    _ (fun x => tateδ0Gen_pSylow_mem_primaryComponent i j hij hexact hmono hA' hA hA''
        hi hj h hSE p hp (x : ↥(tateProfinite A'' 0)) x.property)

/-- **`(δ₀p-coh)`** (general `k`): `δ₀p` is the restriction of `δ⁰` to the
`p`-parts, i.e. `↑(δ₀p x) = δ⁰(↑x)`.  Definitional (`codRestrict` coercion). -/
-- blueprint.tex cf:tate-les-lc(iii) (δ₀p restricts δ⁰, general k)
@[simp]
theorem tateδ0pGen_coe
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact)
    (p : ℕ) (hp : p.Prime)
    (x : abelianProfinitePSylow p (↥(tateProfinite A'' 0))) :
    (tateδ0pGen i j hij hexact hmono hA' hA hA'' hi hj h hSE p hp x
        : ↥(tateProfinite A' 1))
      = (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom
          (x : ↥(tateProfinite A'' 0)) := rfl

/-- **`(b2⁰)`** (general `k`): exactness at the boundary node `Θ⁰(G,A'')(p)`,
`Function.Exact (pPrimaryMap Θ⁰(j) p) δ₀p`.

`range ⊆ ker` is the composite-zero `tateLESMapj_comp_tateδ0Gen`.  For
`ker ⊆ range` we correct an unrestricted preimage (from `tateδ0Gen_exact_at_A''`)
into the `p`-Sylow with the canonical profinite retraction `pSylowRetraction` and
its naturality across the *continuous* map `Θ⁰(j)` (`continuous_tateLESMapj`),
mirroring `exact_pSylowMap` / the ℤ proof `tateδ0p_exact_at_A''`. -/
-- blueprint.tex cf:tate-les-lc(iii) (exactness of the p-part sequence at Θ⁰(A''), general k)
-- Long proof (≈50 tactic lines); three questions (PORT_STANDARD.md §3 rule 7): the general-`k`
-- copy of `tateδ0p_exact_at_A''` (`TateDeltaZeroBoundaryPMap`), same answers: the length is the
-- transported-topology block plus the two exactness inclusions through `tateδ0pGen_coe` /
-- `pPrimaryMap_coe`; the ker ⊆ range half is `exact_pSylowMap`'s argument for a
-- non-continuous `δ⁰`; neither suboptimal nor circular.
theorem tateδ0pGen_exact_at_A''
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact)
    (p : ℕ) (hp : p.Prime) :
    Function.Exact (pPrimaryMap (tateLESMapj A A'' j 0) p)
      (tateδ0pGen i j hij hexact hmono hA' hA hA'' hi hj h hSE p hp) := by
  -- Transported profinite topological-group structure on the degree-`0` nodes.
  let tA : TopologicalSpace ↥(tateProfinite A 0) := tateProfiniteTopologyLC A hA 0 le_rfl
  let tA'' : TopologicalSpace ↥(tateProfinite A'' 0) := tateProfiniteTopologyLC A'' hA'' 0 le_rfl
  have : @IsTopologicalAddGroup _ tA _ := isTopologicalAddGroup_tateProfiniteLC A hA 0 le_rfl
  have : @CompactSpace _ tA := compactSpace_tateProfiniteLC A hA 0 le_rfl
  have : @T2Space _ tA := t2Space_tateProfiniteLC A hA 0 le_rfl
  have : @TotallyDisconnectedSpace _ tA :=
    totallyDisconnectedSpace_tateProfiniteLC A hA 0 le_rfl
  have : @IsTopologicalAddGroup _ tA'' _ :=
    isTopologicalAddGroup_tateProfiniteLC A'' hA'' 0 le_rfl
  have : @CompactSpace _ tA'' := compactSpace_tateProfiniteLC A'' hA'' 0 le_rfl
  have : @T2Space _ tA'' := t2Space_tateProfiniteLC A'' hA'' 0 le_rfl
  have : @TotallyDisconnectedSpace _ tA'' :=
    totallyDisconnectedSpace_tateProfiniteLC A'' hA'' 0 le_rfl
  -- Exactness of the unrestricted `δ⁰` at `Θ⁰(A'')` (`ker δ⁰ = range Θ⁰(j)`).
  have hex := tateδ0Gen_exact_at_A'' i j hij hexact hmono hA' hA hA'' hi hj h hSE
  rw [ShortComplex.moduleCat_exact_iff] at hex
  -- Continuity of `Θ⁰(j)` for the transported topology.
  have hcont : Continuous ⇑(tateLESMapj A A'' j 0).hom :=
    continuous_tateLESMapj hA hA'' hj 0 le_rfl
  intro b
  constructor
  · -- ker ⊆ range: retraction-correct an unrestricted preimage into the `p`-Sylow.
    intro hb
    have h0 : (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom
        (b : ↥(tateProfinite A'' 0)) = 0 := by
      have := congrArg (Subtype.val) hb
      rwa [tateδ0pGen_coe, ZeroMemClass.coe_zero] at this
    obtain ⟨x, hx⟩ := hex (b : ↥(tateProfinite A'' 0)) h0
    set x' := pSylowRetraction (↥(tateProfinite A 0)) p hp x with hx'def
    have hx'mem : x' ∈ abelianProfinitePSylow p (↥(tateProfinite A 0)) :=
      pSylowRetraction_mem _ p hp x
    refine ⟨⟨x', hx'mem⟩, ?_⟩
    apply Subtype.ext
    rw [pPrimaryMap_coe]
    have hnat := DFunLike.congr_fun (pSylowRetraction_naturality (↥(tateProfinite A 0)) p hp
      (tateLESMapj A A'' j 0).hom.toAddMonoidHom hcont) x
    simp only [AddMonoidHom.comp_apply] at hnat
    calc (tateLESMapj A A'' j 0).hom x'
        = pSylowRetraction (↥(tateProfinite A'' 0)) p hp
            ((tateLESMapj A A'' j 0).hom x) := hnat.symm
      _ = pSylowRetraction (↥(tateProfinite A'' 0)) p hp (b : ↥(tateProfinite A'' 0)) := by
            rw [hx]
      _ = (b : ↥(tateProfinite A'' 0)) := pSylowRetraction_of_mem _ p hp b.property
  · -- range ⊆ ker: composite-zero `Θ⁰(j) ≫ δ⁰ = 0`.
    rintro ⟨a, rfl⟩
    apply Subtype.ext
    rw [tateδ0pGen_coe, pPrimaryMap_coe, ZeroMemClass.coe_zero]
    have hz := tateLESMapj_comp_tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE
    have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hz) (a : ↥(tateProfinite A 0))
    rwa [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at this

/-- The coercion of `primaryComponentMap f p x` is `f ↑x` (definitional; the API lemma the
exactness proof below rewrites with instead of unfolding `primaryComponentMap`). -/
private theorem primaryComponentMap_val {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (p : ℕ) (x : ↥(AddCommGroup.primaryComponent X p)) :
    ((primaryComponentMap f p x : Y)) = f (x : X) := rfl

/-- **`(b3⁰)`** (general `k`): exactness at the boundary node `Θ¹(G,A')(p)`,
`Function.Exact δ₀p (primaryComponentMap Θ¹(i) p)`.

`range ⊆ ker` is the composite-zero `tateδ0Gen_comp_tateLESMapι`.  For
`ker ⊆ range` we take an unrestricted preimage of `↑c` under `δ⁰` from
`tateδ0Gen_exact_at_A'` and correct it into the `p`-Sylow source through
`exists_mem_pSylow_tateδ0Gen_eq`.  Mirrors the ℤ proof `tateδ0p_exact_at_A'`. -/
-- blueprint.tex cf:tate-les-lc(iii) (exactness of the p-part sequence at Θ¹(A'), general k)
theorem tateδ0pGen_exact_at_A'
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact)
    (p : ℕ) (hp : p.Prime) :
    Function.Exact (tateδ0pGen i j hij hexact hmono hA' hA hA'' hi hj h hSE p hp)
      (primaryComponentMap (tateLESMapι A' A i 1).hom.toAddMonoidHom p) := by
  -- Exactness of the unrestricted `δ⁰` at `Θ¹(A')` (`ker Θ¹(i) = range δ⁰`).
  have hex := tateδ0Gen_exact_at_A' i j hij hexact hmono hA' hA hA'' hi hj h hSE
  rw [ShortComplex.moduleCat_exact_iff] at hex
  intro c
  constructor
  · -- ker ⊆ range: unrestricted preimage of `↑c`, corrected into the `p`-Sylow.
    intro hc0
    have hcker : (tateLESMapι A' A i 1).hom (c : ↥(tateProfinite A' 1)) = 0 := by
      have := congrArg (Subtype.val) hc0
      rwa [primaryComponentMap_val, ZeroMemClass.coe_zero, LinearMap.toAddMonoidHom_coe] at this
    obtain ⟨x, hx⟩ := hex (c : ↥(tateProfinite A' 1)) hcker
    obtain ⟨b, hbmem, hbc⟩ := exists_mem_pSylow_tateδ0Gen_eq i j hij hexact hmono
      hA' hA hA'' hi hj h hSE p hp c.property hx
    exact ⟨⟨b, hbmem⟩, Subtype.ext (by rw [tateδ0pGen_coe]; exact hbc)⟩
  · -- range ⊆ ker: composite-zero `δ⁰ ≫ Θ¹(i) = 0`.
    rintro ⟨b, rfl⟩
    apply Subtype.ext
    rw [primaryComponentMap_val, tateδ0pGen_coe, ZeroMemClass.coe_zero,
      LinearMap.toAddMonoidHom_coe]
    have hz := tateδ0Gen_comp_tateLESMapι i j hij hexact hmono hA' hA hA'' hi hj h hSE
    have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hz) (b : ↥(tateProfinite A'' 0))
    rwa [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at this

end GenK

end ClassFieldTheory
