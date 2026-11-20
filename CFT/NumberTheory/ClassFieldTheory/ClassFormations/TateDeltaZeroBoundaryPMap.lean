/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateDeltaZeroPSylow

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateDeltaZeroConcrete

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.SeamKerDivisionLift

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ProfinitePSylowExact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESMapContinuityLC

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ProfinitePSylowMap


/-!
# The bespoke degree-`0` boundary `p`-map `δ₀p` (`cf:tate-les-lc`(iii), by-hand node)

This module constructs the single **non-continuous** boundary node of the
`p`-part refinement of the level-compact Tate long exact sequence (blueprint
`\label{cf:tate-les-lc}`(iii), blueprint.tex ~7548–7642, the "treat directly by
lifting to a finite layer" node) and proves its two exactness clauses.

Concretely, for the concrete degree-`0` connecting map
`δ⁰ = tateδ0 : Θ⁰(G,A'') ⟶ Θ¹(G,A')` (`CFT/ClassFormations/TateDeltaZeroConcrete.lean`)
we build

* `tateδ0p : Θ⁰(G,A'')(p) →+ Θ¹(G,A')(p)`
  — the restriction of `δ⁰` to the profinite `p`-Sylow of the source, landing in
  the discrete `p`-primary component of the target (well defined by the membership
  crux `tateδ0_pSylow_mem_primaryComponent`, task
  `class-formations-6-5-5-4-2-1`, discharged in `TateDeltaZeroPSylow`);
* `tateδ0p_coe` — the `(δ₀p-coh)` clause `↑(δ₀p x) = δ⁰(↑x)` (definitional);
* `tateδ0p_exact_at_A''` — the `(b2⁰)` clause
  `Function.Exact (pPrimaryMap Θ⁰(j) p) δ₀p`; and
* `tateδ0p_exact_at_A'` — the `(b3⁰)` clause
  `Function.Exact δ₀p (primaryComponentMap Θ¹(i) p)`.

These are exactly the three deliverables the `p`-part assembly
`class-formations-6-5-5-4` (`tateLES_pPart`) consumes for the `Θ⁰/Θ¹` boundary
transition (task `class-formations-6-5-5-4-2`).

## Proof notes

`(b2⁰)` is the topological (continuous-node target) direction: the map *into*
`Θ⁰(G,A'')` is `Θ⁰(j) = tateLESMapj A A'' j 0`, which is continuous
(`continuous_tateLESMapj`), so the `ker ⊆ range` half is corrected into the
`p`-Sylow with the canonical profinite retraction `pSylowRetraction` and its
naturality — exactly as in `exact_pSylowMap`.  The `range ⊆ ker` half is the
composite-zero `tateLESMapj_comp_tateδ0`.

`(b3⁰)`'s `range ⊆ ker` half is the composite-zero `tateδ0_comp_tateLESMapι`.
Its `ker ⊆ range` half needs the **surjectivity of `δ⁰` onto the `p`-primary
target through the `p`-Sylow source** — the blueprint's prime-to-`p` half of the
`δ⁰ = δ⁰(p) ⊕ δ⁰(p')` splitting (blueprint.tex ~7620–7642).  That deep
finite-layer fact is isolated as `exists_mem_pSylow_tateδ0_eq` and its proof is
deferred to the open child task `class-formations-6-5-5-4-2-2`; given it, the
`(b3⁰)` `ker ⊆ range` glue is the exactness `tateδ0_exact_at_A'` (to obtain an
arbitrary preimage of `↑c`) followed by that surjectivity correction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable {A' A A'' : Rep ℤ G}

/-- **The bespoke degree-`0` boundary `p`-map** (`\label{cf:tate-les-lc}`(iii)
boundary node; deliverable 1 of `class-formations-6-5-5-4-2`).  The restriction of
the concrete degree-`0` connecting map `δ⁰ = tateδ0` to the profinite `p`-Sylow
of `Θ⁰(G,A'')`, landing (well defined by the membership crux
`tateδ0_pSylow_mem_primaryComponent`) in the discrete `p`-primary component of
`Θ¹(G,A')`. -/
-- blueprint.tex cf:tate-les-lc(iii) (δ₀p, the by-hand boundary p-map, ~7548–7642)
-- A transparent wrapper: the codRestriction of the known composite `δ⁰ ∘ (p-Sylow).subtype`
-- along the membership crux, the same shape as `primaryComponentMap`/`pPrimaryMap`.  Tagged
-- `implicit_reducible` so that unfolding it is not a seam (PORT_STANDARD.md rule 2).
@[implicit_reducible]
noncomputable def tateδ0p
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hAdisc : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : LevelCompactSurjHyp A A'' j)
    (p : ℕ) (hp : p.Prime) :
    abelianProfinitePSylow p (↥(tateProfinite A'' 0)) →+
      AddCommGroup.primaryComponent (↥(tateProfinite A' 1)) p :=
  (((tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj).hom.toAddMonoidHom).comp
    (abelianProfinitePSylow p (↥(tateProfinite A'' 0))).subtype).codRestrict
    _ (fun x => tateδ0_pSylow_mem_primaryComponent i j hij hexact hmono hAdisc hSE
        hlcA hlcA'' hf hsurj p hp (x : ↥(tateProfinite A'' 0)) x.property)

/-- **`(δ₀p-coh)`** (deliverable 2 of `class-formations-6-5-5-4-2`): `δ₀p` is the
restriction of the concrete degree-`0` boundary to the `p`-parts, i.e.
`↑(δ₀p x) = δ⁰(↑x)`.  Definitional (`codRestrict` coercion). -/
-- blueprint.tex cf:tate-les-lc(iii) (δ₀p restricts δ⁰)
@[simp]
theorem tateδ0p_coe
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hAdisc : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : LevelCompactSurjHyp A A'' j)
    (p : ℕ) (hp : p.Prime)
    (x : abelianProfinitePSylow p (↥(tateProfinite A'' 0))) :
    (tateδ0p i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj p hp x
        : ↥(tateProfinite A' 1))
      = (tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj).hom
          (x : ↥(tateProfinite A'' 0)) := rfl

/-- **`(b2⁰)`** (deliverable 3a of `class-formations-6-5-5-4-2`): exactness at the
boundary node `Θ⁰(G,A'')(p)` of the `p`-part sequence,
`Function.Exact (pPrimaryMap Θ⁰(j) p) δ₀p`.

`range ⊆ ker` is the composite-zero `tateLESMapj_comp_tateδ0`.  For `ker ⊆ range`
we correct an unrestricted preimage (from the exactness `tateδ0_exact_at_A''`)
into the `p`-Sylow with the canonical profinite retraction `pSylowRetraction` and
its naturality across the *continuous* map `Θ⁰(j)` (`continuous_tateLESMapj`),
mirroring `exact_pSylowMap`. -/
-- blueprint.tex cf:tate-les-lc(iii) (exactness of the p-part sequence at Θ⁰(A''), ~7548–7642)
-- Long proof (≈50 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Twelve lines install the transported profinite topology on the
--   two degree-`0` nodes (needed by `pSylowRetraction`); the rest is the two inclusions of
--   exactness, each a few `rw` steps through the API lemmas `tateδ0p_coe`/`pPrimaryMap_coe`.
-- * General lemma to extract, or a construction to fix?  The ker ⊆ range half is the
--   retraction-correction argument of `exact_pSylowMap` (`ProfinitePSylowExact`) for the
--   boundary map; it cannot be reused verbatim because `δ⁰` is not continuous, only `Θ⁰(j)`.
--   The topology block repeats in `exists_mem_pSylow_tateδ0_eq`: a construction point
--   (`tateProfinite` has no global topology instance), not something to extract here.
-- * Strategy suboptimal or circular?  Neither; it mirrors `exact_pSylowMap`.
theorem tateδ0p_exact_at_A''
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hAdisc : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hlcA' : IsLevelCompact A') (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlcA' hlcA i)
    (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : LevelCompactSurjHyp A A'' j)
    (p : ℕ) (hp : p.Prime) :
    Function.Exact (pPrimaryMap (tateLESMapj A A'' j 0) p)
      (tateδ0p i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj p hp) := by
  -- Transported profinite topological-group structure on the degree-`0` nodes.
  let tA : TopologicalSpace ↥(tateProfinite A 0) := tateProfiniteTopologyLC A hlcA 0 le_rfl
  let tA'' : TopologicalSpace ↥(tateProfinite A'' 0) := tateProfiniteTopologyLC A'' hlcA'' 0 le_rfl
  have : @IsTopologicalAddGroup _ tA _ := isTopologicalAddGroup_tateProfiniteLC A hlcA 0 le_rfl
  have : @CompactSpace _ tA := compactSpace_tateProfiniteLC A hlcA 0 le_rfl
  have : @T2Space _ tA := t2Space_tateProfiniteLC A hlcA 0 le_rfl
  have : @TotallyDisconnectedSpace _ tA :=
    totallyDisconnectedSpace_tateProfiniteLC A hlcA 0 le_rfl
  have : @IsTopologicalAddGroup _ tA'' _ :=
    isTopologicalAddGroup_tateProfiniteLC A'' hlcA'' 0 le_rfl
  have : @CompactSpace _ tA'' := compactSpace_tateProfiniteLC A'' hlcA'' 0 le_rfl
  have : @T2Space _ tA'' := t2Space_tateProfiniteLC A'' hlcA'' 0 le_rfl
  have : @TotallyDisconnectedSpace _ tA'' :=
    totallyDisconnectedSpace_tateProfiniteLC A'' hlcA'' 0 le_rfl
  -- Exactness of the unrestricted `δ⁰` at `Θ⁰(A'')` (`ker δ⁰ = range Θ⁰(j)`).
  have hex := tateδ0_exact_at_A'' i j hij hexact hmono hAdisc hSE hlcA' hlcA hlcA'' hi hf hsurj
  rw [ShortComplex.moduleCat_exact_iff] at hex
  -- Continuity of `Θ⁰(j)` for the transported topology.
  have hcont : Continuous ⇑(tateLESMapj A A'' j 0).hom :=
    continuous_tateLESMapj hlcA hlcA'' hf 0 le_rfl
  intro b
  constructor
  · -- ker ⊆ range: retraction-correct an unrestricted preimage into the `p`-Sylow.
    intro hb
    have h0 : (tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj).hom
        (b : ↥(tateProfinite A'' 0)) = 0 := by
      have := congrArg (Subtype.val) hb
      rwa [tateδ0p_coe, ZeroMemClass.coe_zero] at this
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
    rw [tateδ0p_coe, pPrimaryMap_coe, ZeroMemClass.coe_zero]
    have hz := tateLESMapj_comp_tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj
    have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hz) (a : ↥(tateProfinite A 0))
    rwa [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at this

/-- **Prime-to-`p` divisibility of `ker ρ`** (sublemma (A) of the prime-to-`p`
half of the `δ⁰ = δ⁰(p) ⊕ δ⁰(p')` splitting; blueprint.tex ~7620–7642,
`\label{cf:tate-les-lc}`(iii)).  If `y` lies in the kernel of the canonical
profinite `p`-Sylow retraction `ρ` of an abelian profinite group `X` (its
prime-to-`p` complement), then `y` is `pᵏ`-divisible for **every** `k`:
`∃ y₀, pᵏ • y₀ = y`.

This is the pure-topology core: `ρ y = 0` means each finite-layer component of `y`
lies in the prime-to-`p` part of that layer (its `layerConst`-power is trivial),
on which multiplication by `pᵏ` is a bijection (the prime-to-`p` part has order
coprime to `p`), so a unique layerwise `pᵏ`-root exists and these roots assemble
across the transition maps into an element of the inverse limit — the exact
complement analogue of `retLimitHom_mdvd` (which does the `m`-th root, `m` coprime
to `p`, on the `p`-primary part).  Reuse the inverse-limit presentation and the
`finitePSylowProjector` / `mrootConst` machinery in
`ProfinitePSylowRetraction.lean` / `FinitePSylowProjector.lean`.

Proof deferred to child `class-formations-6-5-5-4-2-2-1-1-1-1-1`. -/
-- blueprint.tex cf:tate-les-lc(iii) (ker ρ is pᵏ-divisible, ~7620–7642)
theorem exists_pk_nsmul_of_pSylowRetraction_eq_zero
    {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    (p : ℕ) (hp : p.Prime) {y : X}
    (hy : pSylowRetraction X p hp y = 0) (k : ℕ) :
    ∃ y₀ : X, (p ^ k) • y₀ = y :=
  -- The pure-topology `pᵏ`-divisibility core, discharged in
  -- `ProfinitePSylowRetraction.lean` as `exists_pk_nsmul_of_ker_pSylowRetraction`
  -- (the exact complement analogue of `retLimitHom_mdvd`), assembled from the
  -- prime-to-`p` layerwise `pᵏ`-root machinery `pkrootConst` in
  -- `FinitePSylowProjector.lean`.
  exists_pk_nsmul_of_ker_pSylowRetraction X p hp hy k

/-- **Prime-to-`p` layer representative for the `N`-multiple** (the genuine
finite-layer construction underlying sublemma (B); blueprint.tex ~7620–7642,
`\label{cf:tate-les-lc}`(iii)).  For `y` in the kernel of the profinite `p`-Sylow
retraction (the prime-to-`p` complement) with `δ⁰(y) = layerInfl A' U c₀` and
`#(G/U) = N·pᵏ` (`p ∤ N`), the `p`-primary layer summand `N • c₀` inflates to a
class that is *itself* the inflation of a finite-layer class **of order coprime to
`p`**:
```
  ∃ W (w : Ĥ¹(G/W,(A')ᵂ)), ¬ p ∣ addOrderOf w ∧ layerInfl A' U (N • c₀) = layerInfl A' W w .
```

This is the finite-layer construction half of the prime-to-`p` argument, and it is
what carries the genuine topological content of `y ∈ ker ρ`.  Route (blueprint
~7615–7642): `y` is `p^{k'}`-divisible for every `k'`
(`exists_pk_nsmul_of_pSylowRetraction_eq_zero`); writing `y = p^{k'}·y₀` and
`δ⁰(y₀) = layerInfl V c₁` (`exists_tateδ0_eq_layerInfl`), refine to a common layer
`W ≤ U ⊓ V` (general inflation compatibility, cf. `layerInfl_seamLayerClass_refine`
and `colimit.w`).  There `layerInfl A' U (N • c₀) = N·δ⁰(y) = layerInfl A' W w`
with `w := (N·p^{k'}) • (res_{V→W} c₁)`; taking `k'` at least the `p`-valuation of
the exponent of the finite layer `Ĥ¹(G/W,(A')ᵂ)` kills the `p`-primary part of
`res c₁`, so `w` has order dividing the prime-to-`p` part of `#(G/W)` — in
particular `¬ p ∣ addOrderOf w`.  This is the exact complement analogue of
`exists_tateδ0_eq_layerInfl_pSylow_mem` (which lands `c` in the layer `p`-Sylow for
a `p`-Sylow source `x`).

Given this, the seam finish `layerInfl_ker_pk_finish` is the pure number-theoretic
finish (below): `layerInfl A' U (N • c₀)` is simultaneously `pᵏ`-torsion (its `pᵏ`
multiple is `#(G/U) • c₀ = 0`, `card_smul_layerTate`) and — being the image of
`w` — of order dividing `addOrderOf w` (coprime to `p`); a natural number dividing
both `pᵏ` and a number coprime to `p` is `1`, so the element is `0`.

Proof deferred to child `class-formations-6-5-5-4-2-2-1-1-1-1-2-1`. -/
-- blueprint.tex cf:tate-les-lc(iii) (N•δ⁰(ker ρ) is a prime-to-p layer inflation, ~7620–7642)
theorem exists_layerInfl_Nmul_ker_coprime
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
    (c₀ : (tateCohomologyFunctor (1 : ℤ)).obj
            (Rep.quotientToInvariants A' (U : Subgroup G)))
    (hUc : (tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj).hom y
              = layerInfl A' U c₀)
    (N k : ℕ) (hpN : ¬ p ∣ N)
    (hcard : Fintype.card (G ⧸ (U : Subgroup G)) = N * p ^ k) :
    ∃ (W : OpenNormalSubgroup G)
      (w : (tateCohomologyFunctor (1 : ℤ)).obj
            (Rep.quotientToInvariants A' (W : Subgroup G))),
      ¬ p ∣ addOrderOf w ∧
      layerInfl A' U ((N : ℤ) • c₀) = layerInfl A' W w := by
  -- port-source binds `hpN` without using it; the statement is kept
  -- (binder names are statement text), the hypothesis is consumed here for the linter.
  have _ := hpN
  -- SAME-LAYER CLOSURE (`class-formations-6-5-5-4-2-2-1-1-1-1-2-1`).  The intended
  -- common-refinement route is genuinely circular (see task notes); instead use
  -- the same-layer prime-to-`p` `pᵏ`-division lift
  -- `exists_tateδ0_eq_layerInfl_ker_pk_sameLayer` (prerequisite
  -- `…-1-1-1-1-2-1-1`, delivered in `SeamKerDivisionLift.lean`).  Any valid
  -- witness forces `layerInfl A' U (N•c₀) = 0` (`pᵏ`-torsion ∧ prime-to-`p`
  -- order ⟹ order 1), so the natural closure is `W := U`, `w := 0`.
  -- Descent: `δ⁰(y) = δ⁰(f a) = layerInfl A' U (ρ a)`.
  have hδa : (tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj).hom y
      = layerInfl A' U (seamCompactRho i j hexact hmono U a) := by
    rw [← hay,
      tateδ0_seamCompactProj i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj U a]
  -- Same-layer `pᵏ`-division lift of the compact root `a` at exponent `k`.
  obtain ⟨c₁, hc₁⟩ :=
    exists_tateδ0_eq_layerInfl_ker_pk_sameLayer i j hij hexact hmono hAdisc hSE hlcA
      hlcA'' hf hsurj p hp y hy U a hay k
  -- Combine descent + `hUc`: `layerInfl A' U c₀ = layerInfl A' U ((p^k)•c₁)`.
  have hc0 : layerInfl A' U c₀ = layerInfl A' U (((p : ℤ) ^ k) • c₁) := by
    rw [← hUc, hδa, hc₁]
  -- Pure number-theoretic finish: `N•c₀` inflates to `0` since
  -- `N·pᵏ = #(G/U)` annihilates `c₁` (`card_smul_layerTate`).
  have hzero : layerInfl A' U ((N : ℤ) • c₀) = 0 := by
    rw [map_zsmul, hc0, ← map_zsmul, smul_smul]
    have hNk : (N : ℤ) * (p : ℤ) ^ k
        = (Fintype.card (G ⧸ (U : Subgroup G)) : ℤ) := by
      rw [hcard]; push_cast; ring
    rw [hNk, natCast_zsmul, card_smul_layerTate U 1 c₁, map_zero]
  exact ⟨U, 0, by
    rw [addOrderOf_zero]; exact fun h => hp.ne_one (Nat.dvd_one.mp h),
    by rw [hzero, map_zero]⟩

/-- **Finite-layer seam finish for the prime-to-`p` half** (sublemma (B) of the
prime-to-`p` half of the `δ⁰ = δ⁰(p) ⊕ δ⁰(p')` splitting; blueprint.tex
~7620–7642, `\label{cf:tate-les-lc}`(iii)).  Given the boundary value
`δ⁰(y) = layerInfl A' U c₀` at a finite layer `U` with `#(G/U) = N·pᵏ` (`p ∤ N`)
and the **full `ker ρ` hypothesis** `hy : ρ y = 0` (`y` in the prime-to-`p`
complement of the profinite `p`-Sylow retraction of `Θ⁰(G,A'')`), the
`N`-multiple of the layer class inflates to `0`: `layerInfl A' U (N • c₀) = 0`.

Machine-checked reduction: `exists_layerInfl_Nmul_ker_coprime` (child
`class-formations-6-5-5-4-2-2-1-1-1-1-2-1`) supplies a prime-to-`p` layer
representative `w` with `layerInfl A' U (N • c₀) = layerInfl A' W w`; the pure
number-theoretic finish here observes the element is simultaneously `pᵏ`-torsion
(`card_smul_layerTate`) and of order dividing `addOrderOf w` (coprime to `p`),
hence `0`.  (The earlier single-power witness `hdvd : pᵏ·y₀ = y` was provably
insufficient — refutation model `ℤ/p^{2k}ℤ`; the genuine `ker ρ` content lives in
the finite-layer construction of `w`, child `…-2-1`.) -/
-- blueprint.tex cf:tate-les-lc(iii) (finite-layer seam finish, N•c₀ inflates to 0, ~7620–7642)
theorem layerInfl_ker_pk_finish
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
    (c₀ : (tateCohomologyFunctor (1 : ℤ)).obj
            (Rep.quotientToInvariants A' (U : Subgroup G)))
    (hUc : (tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj).hom y
              = layerInfl A' U c₀)
    (N k : ℕ) (hpN : ¬ p ∣ N)
    (hcard : Fintype.card (G ⧸ (U : Subgroup G)) = N * p ^ k) :
    layerInfl A' U ((N : ℤ) • c₀) = 0 := by
  -- MACHINE-CHECKED REDUCTION (`class-formations-6-5-5-4-2-2-1-1-1-1-2`).  The
  -- genuine finite-layer construction — a prime-to-`p` layer representative `w`
  -- with `layerInfl A' U (N • c₀) = layerInfl A' W w` — is isolated in
  -- `exists_layerInfl_Nmul_ker_coprime` (child `…-1-1-1-1-2-1`).  Here we discharge
  -- the pure number-theoretic finish: the element is at once `pᵏ`-torsion and of
  -- order dividing `addOrderOf w` (coprime to `p`), hence `0`.
  obtain ⟨W, w, hwp, hEq⟩ :=
    exists_layerInfl_Nmul_ker_coprime i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf
      hsurj p hp y hy U a hay c₀ hUc N k hpN hcard
  set g := layerInfl A' U ((N : ℤ) • c₀) with hgdef
  -- `addOrderOf g ∣ addOrderOf w` (a prime-to-`p` number): `g` is the image of `w`.
  have hdvd1 : addOrderOf g ∣ addOrderOf w := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [hEq, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  -- `addOrderOf g ∣ pᵏ`: `pᵏ • g = layerInfl A' U (#(G/U) • c₀) = 0`.
  have hc0 : (N * p ^ k) • c₀ = 0 := by
    have h := card_smul_layerTate U 1 c₀; rwa [hcard] at h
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
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp hg1)

/-- **The `p`-primary summand of the finite-layer class computing `δ⁰(y)` inflates
to `0` for `y ∈ ker ρ`** (the genuine topological/finite-layer `pᵏ`-divisibility
substance of the prime-to-`p` half of the `δ⁰ = δ⁰(p) ⊕ δ⁰(p')` splitting;
blueprint.tex ~7620–7642, `\label{cf:tate-les-lc}`(iii)).  If `y` lies in the
kernel of the canonical profinite `p`-Sylow retraction of `Θ⁰(G,A'')` (its
prime-to-`p` complement) and `δ⁰(y) = layerInfl A' U c₀` at a finite layer `U`
with `#(G/U) = N·pᵏ` (`p ∤ N`), then the `p`-primary summand `(a·N)•c₀` of the
layer class inflates to `0`, for **every** integer coefficient `a`.

This is the finite-layer core: `(a·N)•c₀` is always `pᵏ`-torsion
(`pᵏ·(a·N)•c₀ = a·#(G/U)•c₀ = 0`, `card_smul_layerTate`), i.e. it inflates to a
`p`-primary element `(a·N)•δ⁰(y)`; the prime-to-`p` hypothesis `y ∈ ker ρ` (`y` is
`pᵏ`-divisible on its pro-prime-to-`p` closure, `y = pᵏ y₀`; reuse
`retLimitHom_mdvd` / `bijective_nsmul_pSylow` and the inverse-limit presentation in
`ProfinitePSylowRetraction.lean` / `FinitePSylowProjector.lean`) forces that
`p`-primary part to vanish (matching the layer computation of `δ⁰(y₀)` across a
common refinement `V ≤ U`, cf. `layerInfl_seamLayerClass_refine`).  Since `δ⁰(y)`
has order dividing `N` (prime to `p`) once the `p`-part is killed, `(a·N)•δ⁰(y) = 0`
for all `a`.  (The topology on `↥(tateProfinite A'' 0)` is the transported
profinite topology `tateProfiniteTopologyLC A'' hlcA'' 0 le_rfl` with its four space
facts, spelled out in `hy` so the statement elaborates at top level; reintroduce
them with `letI`/`haveI` inside the proof as in `tateδ0p_exact_at_A''`.)

Proof deferred to child `class-formations-6-5-5-4-2-2-1-1-1-1`. -/
-- blueprint.tex cf:tate-les-lc(iii) (p-primary summand of δ⁰(ker ρ) inflates to 0, ~7620–7642)
theorem layerInfl_pPrimary_ker_eq_zero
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
    (aL : seamCompactLayer j U)
    (hay : seamCompactProj j U aL = y)
    (c₀ : (tateCohomologyFunctor (1 : ℤ)).obj
            (Rep.quotientToInvariants A' (U : Subgroup G)))
    (hUc : (tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj).hom y
              = layerInfl A' U c₀)
    (N k : ℕ) (hpN : ¬ p ∣ N)
    (hcard : Fintype.card (G ⧸ (U : Subgroup G)) = N * p ^ k)
    (a : ℤ) :
    layerInfl A' U ((a * (N : ℤ)) • c₀) = 0 := by
  -- MACHINE-CHECKED REDUCTION (`class-formations-6-5-5-4-2-2-1-1-1-1`, repaired by
  -- `class-formations-6-5-5-4-2-2-1-1-1-1-3`).  The remaining content is the
  -- finite-layer seam finish `layerInfl_ker_pk_finish` (child `…-1-1-1-1-2`),
  -- restated to carry the **full `ker ρ` hypothesis** `hy` directly (the earlier
  -- single-power divisibility witness was provably insufficient — see the repair
  -- task and the sublemma doc).  The glue below feeds `hy` to (B) to kill
  -- `N • c₀`, then factors the integer coefficient `a` out linearly
  -- (`(a·N)•c₀ = a•(N•c₀)` via `mul_smul`; `map_zsmul`; `zsmul_zero`), discharging
  -- the `∀ a` quantifier.
  -- (B) the finite-layer seam finish (target `p`-primary route): `N • c₀`
  -- inflates to `0`.
  have hB : layerInfl A' U ((N : ℤ) • c₀) = 0 :=
    layerInfl_ker_pk_finish i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj
      p hp y hy U aL hay c₀ hUc N k hpN hcard
  -- Factor the integer coefficient `a` out linearly.
  calc layerInfl A' U ((a * (N : ℤ)) • c₀)
      = layerInfl A' U (a • ((N : ℤ) • c₀)) := by rw [mul_smul]
    _ = a • layerInfl A' U ((N : ℤ) • c₀) := by rw [map_zsmul]
    _ = a • (0 : ↥(tateProfinite A' 1)) := by rw [hB]
    _ = 0 := zsmul_zero a

/-- **Finite-layer prime-to-`p` locating lemma for `δ⁰` on `ker ρ`** (the genuine
topological/divisibility substance of the prime-to-`p` half of the
`δ⁰ = δ⁰(p) ⊕ δ⁰(p')` splitting; blueprint.tex ~7620–7642,
`\label{cf:tate-les-lc}`(iii)).  If `y` lies in the kernel of the canonical
profinite `p`-Sylow retraction of `Θ⁰(G,A'')` (its prime-to-`p` complement), then
its boundary `δ⁰(y)` is the finite-layer inflation `layerInfl A' U c` of a class
`c` whose additive order is **coprime to `p`** (`¬ p ∣ addOrderOf c`).

This is the finite-layer analog *for the complement* of
`exists_tateδ0_eq_layerInfl_pSylow_mem` (which locates `c` in the layer `p`-Sylow
for a `p`-Sylow source `x`).  Blueprint route: by `exists_tateδ0_eq_layerInfl`,
`δ⁰(y) = layerInfl A' U c₀` at a finite layer `U`; writing `#(G/U) = N·pᵏ`
(`p ∤ N`), the prime-to-`p` condition `y ∈ ker ρ` (`y` is `pᵏ`-divisible on its
pro-prime-to-`p` closure, `y = pᵏ y₀`; reuse `retLimitHom_mdvd` /
`bijective_nsmul_pSylow`) forces the `p`-primary part of the layer class to
inflate to `0` (matching the layer computation of `δ⁰(y₀)` across a common
refinement `V ≤ U`), leaving a representative whose order is prime to `p`.
(The topology on `↥(tateProfinite A'' 0)` is the transported profinite topology
`tateProfiniteTopologyLC A'' hlcA'' 0 le_rfl` with its four space facts, spelled
out in `hy` so the statement elaborates at top level; reintroduce them with
`letI`/`haveI` inside the proof as in `tateδ0p_exact_at_A''`.)

Proof deferred to child `class-formations-6-5-5-4-2-2-1-1-1`. -/
-- blueprint.tex cf:tate-les-lc(iii) (δ⁰(ker ρ) inflates a prime-to-p layer class, ~7620–7642)
theorem exists_tateδ0_eq_layerInfl_ker_pSylow_coprime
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
            p hp y = 0) :
    ∃ (U : OpenNormalSubgroup G)
      (c : (tateCohomologyFunctor (1 : ℤ)).obj
            (Rep.quotientToInvariants A' (U : Subgroup G))),
      ¬ p ∣ addOrderOf c ∧
      (tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj).hom y
        = layerInfl A' U c := by
  -- MACHINE-CHECKED REDUCTION (`class-formations-6-5-5-4-2-2-1-1-1`).  The genuine
  -- topological substance — that `y ∈ ker ρ` forces the `p`-primary summand of the
  -- finite-layer class computing `δ⁰(y)` to inflate to `0` — is isolated in
  -- `layerInfl_pPrimary_ker_eq_zero` (child `class-formations-6-5-5-4-2-2-1-1-1-1`).
  -- Here we discharge the finite-group Bézout / primary-decomposition finish:
  -- split the layer class `c₀` (annihilated by `#(G/U) = N·pᵏ`, `p∤N`) into its
  -- `p`-primary part `(a·N)•c₀` and prime-to-`p` part `c := (b·pᵏ)•c₀`; the latter
  -- has order dividing `N` (prime to `p`), and `δ⁰(y) = layerInfl c` once the child
  -- kills the `p`-primary summand.
  -- Obtain a genuine compact-layer lift `aL ∈ K` of `y` (the base datum required
  -- by the same-layer division lift; `exists_tateδ0_eq_layerInfl` alone does not
  -- expose `y ∈ range (seamCompactProj)`).  Read off `c₀ := ρ aL` and the layer
  -- boundary identity `hUc` from the descent identity `tateδ0_seamCompactProj`.
  obtain ⟨U, aL, hay⟩ :=
    exists_seamCompactProj_eq i j hij hAdisc hSE hlcA'' y
  set c₀ := seamCompactRho i j hexact hmono U aL with hc₀def
  have hUc : (tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj).hom y
      = layerInfl A' U c₀ := by
    rw [← hay,
      tateδ0_seamCompactProj i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj U aL]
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
    layerInfl_pPrimary_ker_eq_zero i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj
      p hp y hy U aL hay c₀ hUc N k hpN hcard a
  refine ⟨U, c, hpc, ?_⟩
  rw [hUc, ← hsplit, map_add, hchild, zero_add]

/-- **`δ⁰` sends the prime-to-`p` complement to prime-to-`p`-torsion** (the
divisibility/finite-layer core of the prime-to-`p` half of the
`δ⁰ = δ⁰(p) ⊕ δ⁰(p')` splitting; blueprint.tex ~7620–7642,
`\label{cf:tate-les-lc}`(iii)).  If `y` lies in the kernel of the canonical
profinite `p`-Sylow retraction of `Θ⁰(G,A'')` (its prime-to-`p` complement), then
`δ⁰(y)` is annihilated by some positive integer `d` coprime to `p` — i.e. its
additive order is prime to `p`.

This is the genuine finite-layer content, stated **without** any `p`-primary
hypothesis on `δ⁰(y)`: by `exists_tateδ0_eq_layerInfl` the boundary is
`δ⁰(y) = infl_U(c)` at a finite layer `U` with `#(G/U) = N·pᵏ`, `(N,p)=1`; the
prime-to-`p` condition `y ∈ ker ρ` (`y` is `pᵏ`-divisible on its
pro-prime-to-`p` closure, `y = pᵏ y₀`) forces the `p`-primary part of the layer
class to inflate to `0`, leaving `δ⁰(y)` in the prime-to-`p` (order coprime to
`p`) part of the finite layer group.  (The topology on `↥(tateProfinite A'' 0)`
is the transported profinite topology `tateProfiniteTopologyLC A'' hlcA'' 0 le_rfl`
with its four space facts, spelled out in `hy` so the statement elaborates at top
level; reintroduce them with `letI`/`haveI` inside the proof as in
`tateδ0p_exact_at_A''`.)

Proof deferred to child `class-formations-6-5-5-4-2-2-1-1`. -/
-- blueprint.tex cf:tate-les-lc(iii) (δ⁰ of prime-to-p part is prime-to-p torsion, ~7620–7642)
theorem tateδ0_ker_pSylowRetraction_coprime_annihilator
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
            p hp y = 0) :
    ∃ d : ℕ, 0 < d ∧ ¬ p ∣ d ∧
      d • (tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj).hom y = 0 := by
  -- MACHINE-CHECKED REDUCTION (`class-formations-6-5-5-4-2-2-1-1`).  The genuine
  -- topological/divisibility substance — locating `δ⁰(y)` as the inflation of a
  -- prime-to-`p` finite-layer class — is isolated in
  -- `exists_tateδ0_eq_layerInfl_ker_pSylow_coprime` (child
  -- `class-formations-6-5-5-4-2-2-1-1-1`).  Here we discharge the coprime/order
  -- finish: `addOrderOf c` is a positive prime-to-`p` annihilator of `c` (`c`
  -- has finite order in the finite layer group, and that order is coprime to
  -- `p`), and inflation carries it to a prime-to-`p` annihilator of `δ⁰(y)`.
  obtain ⟨U, c, hpc, hUc⟩ :=
    exists_tateδ0_eq_layerInfl_ker_pSylow_coprime i j hij hexact hmono hAdisc hSE
      hlcA hlcA'' hf hsurj p hp y hy
  -- `c` has finite additive order (the finite layer group is annihilated by its
  -- index `#(G/U)`, `card_smul_layerTate`).
  have hcard0 : Fintype.card (G ⧸ (U : Subgroup G)) • c = 0 := card_smul_layerTate U 1 c
  have hdvd : addOrderOf c ∣ Fintype.card (G ⧸ (U : Subgroup G)) :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr hcard0
  have hd0 : 0 < addOrderOf c := by
    refine Nat.pos_of_ne_zero (fun h => ?_)
    rw [h, Nat.zero_dvd] at hdvd
    exact absurd hdvd Fintype.card_pos.ne'
  -- `d := addOrderOf c` is a positive prime-to-`p` annihilator of `δ⁰(y)`.
  refine ⟨addOrderOf c, hd0, hpc, ?_⟩
  rw [hUc, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]

/-- **`δ⁰` kills the `p`-primary part of the prime-to-`p` complement** (the
finite-layer core of the prime-to-`p` half of the `δ⁰ = δ⁰(p) ⊕ δ⁰(p')` splitting;
blueprint.tex ~7620–7642, `\label{cf:tate-les-lc}`(iii)).  If `y` lies in the
kernel of the canonical profinite `p`-Sylow retraction of `Θ⁰(G,A'')` (its
prime-to-`p` complement) and yet `δ⁰(y)` is `p`-primary, then `δ⁰(y) = 0`.

Blueprint route (blueprint.tex ~7620–7642): a prime-to-`p` element `y ∈ ker ρ`
is `pᵏ`-divisible on its pro-prime-to-`p` closure, so `y = pᵏ y₀`; at a common
finite layer `U` with `#(G/U) = N·pᵏ` the boundary `δ⁰(y) = infl_U(pᵏ·c₀)` is a
`pᵏ`-multiple of a layer class, and the layer group `Ĥ¹(G/U,(A')ᵁ)` is annihilated
by `#(G/U)` (`card_smul_tateCohomology`), so its `p`-primary part is killed by
`pᵏ`; hence `pᵏ·Ĥ¹` has trivial `p`-primary part and a `p`-primary `δ⁰(y)` must
vanish.  (The topology on `↥(tateProfinite A'' 0)` is the transported profinite
topology `tateProfiniteTopologyLC A'' hlcA'' 0 le_rfl` with its four space facts,
spelled out in `hy` so the statement elaborates at top level.)

MACHINE-CHECKED REDUCTION (`class-formations-6-5-5-4-2-2-1`): this is discharged
by the coprime/order finish below, consuming the strictly weaker prime-to-`p`
core `tateδ0_ker_pSylowRetraction_coprime_annihilator` (child
`class-formations-6-5-5-4-2-2-1-1`, no `p`-primary hypothesis).  Given `δ⁰(y)` is
*both* `p`-primary (`hprim`: killed by `pⁿ`) and killed by some `d` coprime to
`p` (the child), its additive order divides `gcd(pⁿ, d) = 1`, hence `δ⁰(y) = 0` —
exactly the blueprint's "the `p`-primary and prime-to-`p` parts of a finite
torsion group intersect trivially" step. -/
-- blueprint.tex cf:tate-les-lc(iii) (δ⁰ kills p-primary of the prime-to-p part, ~7620–7642)
theorem tateδ0_ker_pSylowRetraction_primary_eq_zero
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
    (hprim : (tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj).hom y
              ∈ AddCommGroup.primaryComponent (↥(tateProfinite A' 1)) p) :
    (tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj).hom y = 0 := by
  -- The prime-to-`p` core: `δ⁰(y)` is killed by some `d` coprime to `p`.
  obtain ⟨d, _hd0, hpd, hdy⟩ :=
    tateδ0_ker_pSylowRetraction_coprime_annihilator i j hij hexact hmono hAdisc hSE
      hlcA hlcA'' hf hsurj p hp y hy
  -- `hprim`: `δ⁰(y)` is `p`-primary, killed by `pⁿ`.
  rw [AddCommGroup.mem_primaryComponent] at hprim
  obtain ⟨n, hn⟩ := hprim
  set v := (tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj).hom y with hvdef
  -- The additive order of `v` divides both `d` and `pⁿ`, which are coprime.
  have hdvd_d : addOrderOf v ∣ d := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hdy
  have hdvd_p : addOrderOf v ∣ p ^ n := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn
  have hcop : Nat.Coprime d (p ^ n) := ((hp.coprime_iff_not_dvd.mpr hpd).symm).pow_right n
  have hone : addOrderOf v = 1 :=
    Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hdvd_d hdvd_p)
  exact AddMonoid.addOrderOf_eq_one_iff.mp hone

/-- **Surjectivity of `δ⁰` onto the `p`-primary target through the `p`-Sylow
source** (the prime-to-`p` half of the `δ⁰ = δ⁰(p) ⊕ δ⁰(p')` splitting;
blueprint.tex ~7620–7642).  If `c ∈ Θ¹(G,A')(p)` (discrete `p`-primary) lies in
the image of the unrestricted boundary `δ⁰` (witness `x` with `δ⁰(x) = c`), then
it lies in the image of `δ⁰` restricted to the profinite `p`-Sylow of the source:
there is `b ∈ Θ⁰(G,A'')(p)` with `δ⁰(b) = c`.

Blueprint route: with `b := pSylowRetraction x` the `p`-Sylow projection of the
preimage `x`, `δ⁰(x) - δ⁰(b) = δ⁰(x - b)` where `x - b` lies in the prime-to-`p`
part `ker(pSylowRetraction)`; the blueprint's finite-layer `p^k`-divisibility
argument shows `δ⁰` carries that prime-to-`p` part into `Θ¹(G,A')(p')`, so
`δ⁰(x - b)` has trivial `p`-primary part.  As both `δ⁰(x) = c` and `δ⁰(b)` are
`p`-primary, `δ⁰(x - b)` is *also* `p`-primary, hence `0`, giving `δ⁰(b) = c`.

The retraction correction is discharged here; the finite-layer core that
`δ⁰(x - b) = 0` (i.e. `δ⁰` kills the `p`-primary part of `ker ρ`) is
`tateδ0_ker_pSylowRetraction_primary_eq_zero` (child
`class-formations-6-5-5-4-2-2-1`). -/
-- blueprint.tex cf:tate-les-lc(iii) (prime-to-p half: δ⁰ splits, ~7620–7642)
-- Long proof (≈45 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Ten lines are the transported-topology block (see
--   `tateδ0p_exact_at_A''`); the argument itself is ≈30 one-step `have`s.
-- * General lemma to extract, or a construction to fix?  The finite-layer content is already
--   `tateδ0_ker_pSylowRetraction_primary_eq_zero`; the rest is the idempotence/difference
--   bookkeeping of the retraction, specific to this statement.
-- * Strategy suboptimal or circular?  Neither: `b := ρ x` is the canonical correction.
theorem exists_mem_pSylow_tateδ0_eq
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hAdisc : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hlcA' : IsLevelCompact A') (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlcA' hlcA i)
    (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : LevelCompactSurjHyp A A'' j)
    (p : ℕ) (hp : p.Prime)
    {c : ↥(tateProfinite A' 1)}
    (hc : c ∈ AddCommGroup.primaryComponent (↥(tateProfinite A' 1)) p)
    {x : ↥(tateProfinite A'' 0)}
    (hx : (tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj).hom x = c) :
    ∃ b, b ∈ abelianProfinitePSylow p (↥(tateProfinite A'' 0)) ∧
      (tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj).hom b = c := by
  -- port-source binds `hi` without using it; the statement is kept
  -- (binder names are statement text), the hypothesis is consumed here for the linter.
  have _ := hi
  -- MACHINE-CHECKED REDUCTION (`class-formations-6-5-5-4-2-2`).  The `p`-Sylow
  -- correction `b := ρ x` of the given preimage `x` (`ρ` the canonical profinite
  -- `p`-Sylow retraction) is discharged here; the remaining finite-layer core —
  -- that `δ⁰` kills the `p`-primary part of the prime-to-`p` complement `ker ρ` —
  -- is isolated as `tateδ0_ker_pSylowRetraction_primary_eq_zero` (child
  -- `class-formations-6-5-5-4-2-2-1`).
  -- Transported profinite topological-group structure on the degree-`0` source.
  let tA'' : TopologicalSpace ↥(tateProfinite A'' 0) :=
    tateProfiniteTopologyLC A'' hlcA'' 0 le_rfl
  have : @IsTopologicalAddGroup _ tA'' _ :=
    isTopologicalAddGroup_tateProfiniteLC A'' hlcA'' 0 le_rfl
  have : @CompactSpace _ tA'' := compactSpace_tateProfiniteLC A'' hlcA'' 0 le_rfl
  have : @T2Space _ tA'' := t2Space_tateProfiniteLC A'' hlcA'' 0 le_rfl
  have : @TotallyDisconnectedSpace _ tA'' :=
    totallyDisconnectedSpace_tateProfiniteLC A'' hlcA'' 0 le_rfl
  set δ := (tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj).hom with hδdef
  -- `b := ρ x`, the `p`-Sylow correction of the preimage `x`.
  set b := pSylowRetraction (↥(tateProfinite A'' 0)) p hp x with hbdef
  have hbmem : b ∈ abelianProfinitePSylow p (↥(tateProfinite A'' 0)) :=
    pSylowRetraction_mem _ p hp x
  refine ⟨b, hbmem, ?_⟩
  -- `δ b` is `p`-primary (membership crux on the `p`-Sylow element `b`).
  have hδb : δ b ∈ AddCommGroup.primaryComponent (↥(tateProfinite A' 1)) p :=
    tateδ0_pSylow_mem_primaryComponent i j hij hexact hmono hAdisc hSE hlcA hlcA''
      hf hsurj p hp b hbmem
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
    tateδ0_ker_pSylowRetraction_primary_eq_zero i j hij hexact hmono hAdisc hSE
      hlcA hlcA'' hf hsurj p hp (x - b) hyker hδxb
  -- Hence `δ b = δ x = c`.
  rw [map_sub] at hzero
  have hbc : δ b = δ x := (sub_eq_zero.mp hzero).symm
  rw [hbc, hx]

/-- The coercion of `primaryComponentMap f p x` is `f ↑x` (definitional; the API lemma the
exactness proof below rewrites with instead of unfolding `primaryComponentMap`). -/
private theorem primaryComponentMap_val {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (p : ℕ) (x : ↥(AddCommGroup.primaryComponent X p)) :
    ((primaryComponentMap f p x : Y)) = f (x : X) := rfl

/-- **`(b3⁰)`** (deliverable 3b of `class-formations-6-5-5-4-2`): exactness at the
boundary node `Θ¹(G,A')(p)` of the `p`-part sequence,
`Function.Exact δ₀p (primaryComponentMap Θ¹(i) p)`.

`range ⊆ ker` is the composite-zero `tateδ0_comp_tateLESMapι`.  For `ker ⊆ range`
we take an unrestricted preimage of `↑c` under `δ⁰` from the exactness
`tateδ0_exact_at_A'` and correct it into the `p`-Sylow source through
`exists_mem_pSylow_tateδ0_eq`. -/
-- blueprint.tex cf:tate-les-lc(iii) (exactness of the p-part sequence at Θ¹(A'), ~7548–7642)
theorem tateδ0p_exact_at_A'
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hAdisc : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hlcA' : IsLevelCompact A') (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlcA' hlcA i)
    (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : LevelCompactSurjHyp A A'' j)
    (p : ℕ) (hp : p.Prime) :
    Function.Exact (tateδ0p i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj p hp)
      (primaryComponentMap (tateLESMapι A' A i 1).hom.toAddMonoidHom p) := by
  -- Exactness of the unrestricted `δ⁰` at `Θ¹(A')` (`ker Θ¹(i) = range δ⁰`).
  have hex := tateδ0_exact_at_A' i j hij hexact hmono hAdisc hSE hlcA' hlcA hlcA'' hi hf hsurj
  rw [ShortComplex.moduleCat_exact_iff] at hex
  intro c
  constructor
  · -- ker ⊆ range: unrestricted preimage of `↑c`, corrected into the `p`-Sylow.
    intro hc0
    have hcker : (tateLESMapι A' A i 1).hom (c : ↥(tateProfinite A' 1)) = 0 := by
      have := congrArg (Subtype.val) hc0
      rwa [primaryComponentMap_val, ZeroMemClass.coe_zero, LinearMap.toAddMonoidHom_coe] at this
    obtain ⟨x, hx⟩ := hex (c : ↥(tateProfinite A' 1)) hcker
    obtain ⟨b, hbmem, hbc⟩ := exists_mem_pSylow_tateδ0_eq i j hij hexact hmono hAdisc hSE
      hlcA' hlcA hlcA'' hi hf hsurj p hp c.property hx
    exact ⟨⟨b, hbmem⟩, Subtype.ext (by rw [tateδ0p_coe]; exact hbc)⟩
  · -- range ⊆ ker: composite-zero `δ⁰ ≫ Θ¹(i) = 0`.
    rintro ⟨b, rfl⟩
    apply Subtype.ext
    rw [primaryComponentMap_val, tateδ0p_coe, ZeroMemClass.coe_zero,
      LinearMap.toAddMonoidHom_coe]
    have hz := tateδ0_comp_tateLESMapι i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj
    have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hz) (b : ↥(tateProfinite A'' 0))
    rwa [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at this

end ClassFieldTheory
