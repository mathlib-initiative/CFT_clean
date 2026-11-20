/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.SeamCompactLayer

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateDeltaZeroConcreteGen

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CompactPSylowLift

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.SeamKerDivisionLift

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteTopologyLC


/-!
# General-`k` compact rep-layer seam projection and the `Nmul` seam assembly

This module is the **general coefficient-ring `k`** analogue of the ℤ seam
package (`SeamCompactLayer.lean`) and its `p`-Sylow assembly
(`SeamPSylowAssembly.lean`).  The coefficient-agnostic building blocks — the
compact rep-layer `K = seamCompactLayer j U`, its compact-Hausdorff
topological-group instances, the invariant `seamCompactInvariant`, and the seam
hom `ρ = seamCompactRho` — already live (general `k`) in `SeamCompactLayer.lean`.
What is genuinely `k`-parametrised here is the compact projection

  `f = seamCompactProjGen j U : K →+ Θ⁰(G,A'')`,  `f a = q₀_Gen (j a)`,

built from the general-`k` compact-invariants surjection
`tateZeroFromInvariantsGen A''` (its ℤ sibling `seamCompactProj` uses the ℤ-only
`tateZeroFromInvariants`), together with:

* `tateδ0Gen_seamCompactProj` — the general-`k` descent identity
  `δ⁰_Gen(f a) = layerInfl A' U (ρ a)`, proved directly from
  `tateδ0Gen_tateZeroFromInvariantsGen` (no ℤ transport);
* `exists_seamCompactProjGen_eq` — the base lift `∃ U a, f a = x`;
* `seamCompactProjGen_continuous` — continuity of `f` for the compact layer
  topology into the profinite topology (the heavy topological substance, deferred
  to `class-formations-6-5-5-4-3-1-1-1`); and
* `exists_tateδ0Gen_eq_layerInfl_pSylow_Nmul_of_seam` — the assembly with the
  exact conclusion the `Nmul` sorry in `TateDeltaZeroBoundaryPMapGen.lean`
  consumes, mirroring the ℤ `exists_tateδ0_eq_layerInfl_pSylow_Nmul_of_seam`.

## Proof route (blueprint.tex ~7615–7642, `\label{cf:tate-les-lc}`(iii))

Given `x ∈ Θ⁰(G,A'')(p)`:
1. `exists_seamCompactProjGen_eq` gives an open normal `U` and `a ∈ K` with
   `f a = x`; the layer index factors as `N = ordCompl[p] #(G/U)`,
   `k' = (#(G/U)).factorization p`.
2. `f` continuous + `K` compact Hausdorff + `T` profinite ⟹ the compact
   `p`-Sylow lift `exists_mem_pSylow_map_eq` gives `m₁ ∈ K(p)` with `f m₁ = x`.
3. `ρ m₁ ∈ L(p)` (`map_mem_abelianProfinitePSylow`); `L(p) = ⋂_{p∤n} n • L`, so
   `ρ m₁` is `N`-divisible: `N • c₀ = ρ m₁`.
4. Descent `tateδ0Gen_seamCompactProj`:
   `δ⁰(x) = δ⁰(f m₁) = layerInfl A' U (ρ m₁) = layerInfl A' U (N • c₀)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

section SeamMapsGen

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
variable {A' A A'' : Rep k G}

/-- **The general-`k` compact projection `f : K →+ T`** (general-`k` sibling of
`seamCompactProj`; blueprint.tex ~7615–7642, `\label{cf:tate-les-lc}`(iii)).
`f a = q₀_Gen (j a)` where `q₀_Gen = tateZeroFromInvariantsGen A''` is the
general-`k` compact-invariants coset map into `T = tateProfinite A'' 0`. -/
-- blueprint.tex cf:tate-les-lc(iii) (the projection `f : K →+ T`, `f a = q₀_Gen(j a)`, gen k)
noncomputable def seamCompactProjGen (j : A ⟶ A'') (U : OpenNormalSubgroup G) :
    seamCompactLayer j U →+ ↥(tateProfinite A'' 0) where
  toFun a := tateZeroFromInvariantsGen A'' (seamCompactInvariant j U a)
  map_zero' := by
    have h0 : seamCompactInvariant j U (0 : seamCompactLayer j U) = 0 := by
      apply Subtype.ext
      rw [seamCompactInvariant_val, seamCompactVal_zero, map_zero]; rfl
    rw [h0, map_zero]
  map_add' a b := by
    have hadd : seamCompactInvariant j U (a + b)
        = seamCompactInvariant j U a + seamCompactInvariant j U b := by
      apply Subtype.ext
      rw [seamCompactInvariant_val, seamCompactVal_add, map_add]
      rfl
    rw [hadd, map_add]

omit [TotallyDisconnectedSpace G] in
theorem seamCompactProjGen_apply {j : A ⟶ A''} {U : OpenNormalSubgroup G}
    (a : seamCompactLayer j U) :
    seamCompactProjGen j U a = tateZeroFromInvariantsGen A'' (seamCompactInvariant j U a) :=
  rfl

/-- **The general-`k` descent identity** `δ⁰_Gen(f a) = layerInfl A' U (ρ a)`
(general-`k` sibling of `tateδ0_seamCompactProj`; blueprint.tex ~7588–7642,
`\label{cf:tate-les-lc}`(iii)).  Proved directly for `tateδ0Gen` through its
defining recipe `tateδ0Gen_tateZeroFromInvariantsGen` (`δ⁰_Gen ∘ q₀_Gen =
seamGlobal`) followed by `seamGlobal_apply`/`seamGlobalVal_eq`, exactly as the ℤ
proof but with the `Gen` boundary/coset map. -/
-- blueprint.tex cf:tate-les-lc(iii) (`δ⁰_Gen(f a) = infl_U(ρ a)`, gen k)
theorem tateδ0Gen_seamCompactProj (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact)
    (U : OpenNormalSubgroup G) (a : seamCompactLayer j U) :
    (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom
        (seamCompactProjGen j U a)
      = layerInfl A' U (seamCompactRho i j hexact hmono U a) := by
  rw [seamCompactProjGen_apply,
    tateδ0Gen_tateZeroFromInvariantsGen i j hij hexact hmono hA' hA hA'' hi hj h hSE
      (seamCompactInvariant j U a),
    seamGlobal_apply,
    seamGlobalVal_eq i j hij hexact hmono hA.isDiscrete hSE (seamCompactInvariant j U a) U
      (seamCompactVal a) (seamCompactVal_mem_invariants a) (seamCompactVal_fix a)
      (seamCompactInvariant_val a).symm,
    seamCompactRho_apply]

/-- **General-`k` base lift** (general-`k` sibling of `exists_seamCompactProj_eq`;
blueprint.tex ~7615–7642).  Every `x ∈ T = tateProfinite A'' 0` is `f`-hit at some
open normal layer `U`, via a compact-layer element `a ∈ K`.  Mirrors the ℤ proof
(`tateZeroFromInvariantsGen_surjective` + `seamLayerLift`). -/
-- blueprint.tex cf:tate-les-lc(iii) (base lift datum `a ∈ K`, `f a = x`, gen k)
theorem exists_seamCompactProjGen_eq (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hA : IsLevelCompact A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hA'' : IsLevelCompact A'')
    (x : ↥(tateProfinite A'' 0)) :
    ∃ (U : OpenNormalSubgroup G) (a : seamCompactLayer j U),
      seamCompactProjGen j U a = x := by
  obtain ⟨m'', hmx⟩ := tateZeroFromInvariantsGen_surjective A'' hA'' x
  obtain ⟨U, m, hjm, hmU⟩ := seamLayerLift i j hij hA.isDiscrete hSE m''.val
  have hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m := fun g => by rw [hjm]; exact m''.property g
  refine ⟨U, ⟨(⟨m, hmU⟩ : Rep.quotientToInvariants A (U : Subgroup G)),
    mem_seamCompactLayer.mpr hfix⟩, ?_⟩
  rw [seamCompactProjGen_apply]
  have hinv : seamCompactInvariant j U
      ⟨(⟨m, hmU⟩ : Rep.quotientToInvariants A (U : Subgroup G)),
        mem_seamCompactLayer.mpr hfix⟩ = m'' := by
    apply Subtype.ext
    rw [seamCompactInvariant_val]
    exact hjm
  rw [hinv, hmx]

omit [TotallyDisconnectedSpace G] in
/-- **Per-layer continuity of `f = seamCompactProjGen`** (general-`k` sibling of
`seamCompactProj_layer_continuous`; blueprint.tex ~7615–7642,
`\label{cf:tate-les-lc}`(iii)).  For every open normal `U'`, the degree-`0` layer
projection `tateProfiniteπ A'' 0 U'` of the general-`k` compact-layer projection
`f a = q₀_Gen (j a)` is continuous in `a ∈ K`.

Mirrors the ℤ proof: refine to `W = U ⊓ U'`, factor the layer-`U'` projection
through the continuous deflation transition `Ĥ⁰(G/W,·) → Ĥ⁰(G/U',·)`
(`tateProfiniteTransition_continuous`, `tateProfiniteπ_comp_transition`) composed
with the coefficient-agnostic layer-`W` tie `seamCompactProj_layerW_continuous`,
matched back to `π_{U'} ∘ f` via the general-`k` layer computation
`layerProjZero_tateZeroFromInvariantsGen`. -/
-- blueprint.tex cf:tate-les-lc(iii) (per-`U'` layerwise continuity of `f = seamCompactProjGen`)
theorem seamCompactProjGen_layer_continuous (j : A ⟶ A'') (hlcA : IsLevelCompact A)
    (hlcA'' : IsLevelCompact A'') (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (U U' : OpenNormalSubgroup G) :
    @Continuous _ _ (seamCompactLayerTopology (j := j) hlcA U)
      (wholeLayerTopology hlcA'' U' 0)
      (fun a => (tateProfiniteπ A'' 0 le_rfl U') (seamCompactProjGen j U a)) := by
  let tK : TopologicalSpace ↥(seamCompactLayer j U) :=
    seamCompactLayerTopology (j := j) hlcA U
  set W : OpenNormalSubgroup G := U ⊓ U' with hWdef
  have hWU : (W : Subgroup G) ≤ (U : Subgroup G) := by
    have h : (W : OpenNormalSubgroup G) ≤ U := inf_le_left
    intro x hx; exact h hx
  have hWU' : (W : Subgroup G) ≤ (U' : Subgroup G) := by
    have h : (W : OpenNormalSubgroup G) ≤ U' := inf_le_right
    intro x hx; exact h hx
  -- The coefficient-agnostic continuous layer-`W` tie composite.
  have hlayerW : @Continuous _ _ tK (wholeLayerTopology hlcA'' W 0)
      (fun a => (TateCohomology.tateH0ToTateZero
          (Rep.quotientToInvariants A'' (W : Subgroup G))).hom
        ((groupCohomology.H0Iso (Rep.quotientToInvariants A'' (W : Subgroup G))).inv.hom
          (layerInvariant A'' W (seamCompactInvariant j U a)))) :=
    seamCompactProj_layerW_continuous j hlcA hlcA'' hf U W hWU
  -- Continuity of the deflation transition `Ĥ⁰(G/W,·) → Ĥ⁰(G/U',·)`.
  have htrans : @Continuous _ _ (wholeLayerTopology hlcA'' W 0)
      (wholeLayerTopology hlcA'' U' 0)
      ⇑(ContinuousCohomology.tateProfiniteTransition A'' hWU' 0 le_rfl).hom :=
    tateProfiniteTransition_continuous A'' W U' hWU' hlcA'' 0 le_rfl
  -- Compose, then rewrite back to `π_{U'} ∘ f` via the cone identity and the
  -- general-`k` layer computation `layerProjZero_tateZeroFromInvariantsGen`.
  refine @Continuous.congr _ _ tK (wholeLayerTopology hlcA'' U' 0) _ _
    (@Continuous.comp _ _ _ tK (wholeLayerTopology hlcA'' W 0)
      (wholeLayerTopology hlcA'' U' 0) _ _ htrans hlayerW) (fun a => ?_)
  have hpi : (tateProfiniteπ A'' 0 le_rfl W).hom (seamCompactProjGen j U a)
      = (TateCohomology.tateH0ToTateZero (Rep.quotientToInvariants A'' (W : Subgroup G))).hom
          ((groupCohomology.H0Iso (Rep.quotientToInvariants A'' (W : Subgroup G))).inv.hom
            (layerInvariant A'' W (seamCompactInvariant j U a))) := by
    rw [seamCompactProjGen_apply, ← layerProjZero_apply]
    exact layerProjZero_tateZeroFromInvariantsGen A'' W (seamCompactInvariant j U a)
  have hcone := tateProfiniteπ_comp_transition A'' 0 le_rfl hWU'
  have happ := congrArg (fun m => m.hom (seamCompactProjGen j U a)) hcone
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  simp only [Function.comp_apply]
  rw [← hpi]
  exact happ

omit [TotallyDisconnectedSpace G] in
/-- **Continuity of the general-`k` compact projection `f = seamCompactProjGen`**
(general-`k` sibling of `seamCompactProj_continuous`; blueprint.tex ~7615–7642,
`\label{cf:tate-les-lc}`(iii)).  With the compact-Hausdorff layer topology
`seamCompactLayerTopology` on `K` and the transported profinite topology
`tateProfiniteTopologyLC A'' hlcA'' 0` on `T`, the projection `f a = q₀_Gen (j a)`
is continuous.

The target's transported topology is the cofiltered `ProfiniteGrp`-limit topology;
its universal property `continuous_into_tateProfiniteLC` discharges the
inverse-limit-assembly half, reducing continuity of `f` to per-`U'` layerwise
continuity (`seamCompactProjGen_layer_continuous`). -/
-- blueprint.tex cf:tate-les-lc(iii) (continuity of the projection `f : K → T`, gen k)
theorem seamCompactProjGen_continuous (j : A ⟶ A'') (hlcA : IsLevelCompact A)
    (hlcA'' : IsLevelCompact A'') (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (U : OpenNormalSubgroup G) :
    @Continuous _ _ (seamCompactLayerTopology (j := j) hlcA U)
      (tateProfiniteTopologyLC A'' hlcA'' 0 le_rfl) (seamCompactProjGen j U) := by
  let := seamCompactLayerTopology (j := j) hlcA U
  refine continuous_into_tateProfiniteLC A'' hlcA'' 0 le_rfl
    (seamCompactProjGen j U) (fun U' => ?_)
  exact seamCompactProjGen_layer_continuous j hlcA hlcA'' hf U U'

/-- **General-`k` U₀-free finite-layer `p`-Sylow transport — the `Nmul` seam
assembly** (general-`k` sibling of `exists_tateδ0_eq_layerInfl_pSylow_Nmul_of_seam`;
blueprint.tex ~7615–7642, `\label{cf:tate-les-lc}`(iii)).  For a `p`-Sylow element
`x ∈ Θ⁰(G,A'')(p)` the general-`k` degree-`0` boundary `δ⁰_Gen(x)` is, at a
`p ∤ N` finite layer `U` (`#(G/U) = N·pᵏ`), the inflation of an `N`-*multiple*
`N • c₀` of a finite-layer class `c₀ ∈ Ĥ¹(G/U,(A')ᵁ)`.

Assembles the compact rep-layer seam package (`exists_seamCompactProjGen_eq`,
`tateδ0Gen_seamCompactProj`, `seamCompactProjGen_continuous`) with the compact
`p`-Sylow lift (`exists_mem_pSylow_map_eq`) and the algebraic seam hom `ρ`
(`seamCompactRho`, `map_mem_abelianProfinitePSylow`); `N`-divisibility of `ρ m₁`
is read off `mem_abelianProfinitePSylow`. -/
-- blueprint.tex cf:tate-les-lc(iii) (`δ⁰_Gen(x) = infl_U(N·c₀)` via the compact ℤ_p·x lift, gen k)
theorem exists_tateδ0Gen_eq_layerInfl_pSylow_Nmul_of_seam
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
        = layerInfl A' U (N • c₀) := by
  -- Length (rule 6, 42 lines): necessary — half of it installs the two local topologies
  -- (`tK`, `tT`) that `exists_mem_pSylow_map_eq` needs as instances; no general lemma to
  -- extract (each assembly step is already a lemma; the `ordCompl` factorization is 8 lines
  -- of Mathlib calls); direct, not circular — mirrors the ℤ sibling in `SeamPSylowAssembly`.
  -- (1) Base layer `U` and a base lift `a ∈ K` with `f a = x`.
  obtain ⟨U, a, hax⟩ := exists_seamCompactProjGen_eq i j hij hA hSE hA'' x
  -- Compact-Hausdorff topological-group structure on `K = seamCompactLayer j U`.
  let tK : TopologicalSpace ↥(seamCompactLayer j U) :=
    seamCompactLayerTopology (j := j) hA U
  have : @IsTopologicalAddGroup _ tK _ :=
    seamCompactLayer_isTopologicalAddGroup hA U
  have : @CompactSpace _ tK := seamCompactLayer_compactSpace hA hA'' hj U
  have : @T2Space _ tK := seamCompactLayer_t2Space hA U
  -- Profinite topological-group structure on `T = tateProfinite A'' 0`.
  let tT : TopologicalSpace ↥(tateProfinite A'' 0) :=
    tateProfiniteTopologyLC A'' hA'' 0 le_rfl
  have : @IsTopologicalAddGroup _ tT _ :=
    isTopologicalAddGroup_tateProfiniteLC A'' hA'' 0 le_rfl
  have : @CompactSpace _ tT := compactSpace_tateProfiniteLC A'' hA'' 0 le_rfl
  have : @T2Space _ tT := t2Space_tateProfiniteLC A'' hA'' 0 le_rfl
  have : @TotallyDisconnectedSpace _ tT :=
    totallyDisconnectedSpace_tateProfiniteLC A'' hA'' 0 le_rfl
  -- (2) Compact `p`-Sylow lift: `m₁ ∈ K(p)` with `f m₁ = x`.
  obtain ⟨m₁, hm₁mem, hm₁x⟩ :=
    exists_mem_pSylow_map_eq (seamCompactProjGen j U)
      (seamCompactProjGen_continuous j hA hA'' hj U) hp hx ⟨a, hax⟩
  -- The layer index factorization `#(G/U) = N·pᵏ`, `¬ p ∣ N`, `0 < N`.
  have : Finite (G ⧸ (U : Subgroup G)) := inferInstance
  set n := Nat.card (G ⧸ (U : Subgroup G)) with hn
  have hn0 : n ≠ 0 := Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  set N := ordCompl[p] n with hNdef
  set k' := n.factorization p with hkdef
  have hNp : ¬ p ∣ N := Nat.not_dvd_ordCompl hp hn0
  have hNpos : 0 < N := Nat.ordCompl_pos p hn0
  have hcard : n = N * p ^ k' := by
    rw [hNdef, hkdef, mul_comm]; exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  -- (3) `ρ m₁ ∈ L(p)`; hence `N`-divisible (`p ∤ N`, `0 < N`): `N • c₀ = ρ m₁`.
  have hρmem : seamCompactRho i j hexact hmono U m₁
      ∈ abelianProfinitePSylow p _ :=
    map_mem_abelianProfinitePSylow (seamCompactRho i j hexact hmono U) p hm₁mem
  obtain ⟨c₀, hc₀⟩ := (mem_abelianProfinitePSylow.mp hρmem) N hNpos hNp
  -- (4) Seam descent: `δ⁰(x) = δ⁰(f m₁) = infl_U(ρ m₁) = infl_U(N • c₀)`.
  refine ⟨U, N, k', c₀, hNp, hcard, ?_⟩
  rw [← hm₁x,
    tateδ0Gen_seamCompactProj i j hij hexact hmono hA' hA hA'' hi hj h hSE U m₁,
    hc₀]

/-- **Same-layer prime-to-`p` `pᵏ`-division lift of `δ⁰_Gen(ker ρ)`** (general-`k`
sibling of `exists_tateδ0_eq_layerInfl_ker_pk_sameLayer`, `SeamKerDivisionLift.lean`;
blueprint.tex ~7620–7642, `\label{cf:tate-les-lc}`(iii)).

Let `y ∈ Θ⁰(G,A'')(0)` lie in the kernel of the canonical profinite `p`-Sylow
retraction `ρ` (the prime-to-`p` complement), and suppose `y` has a base lift
`a ∈ K = seamCompactLayer j U` at a finite layer `U` (`seamCompactProjGen j U a = y`).
Then, at the **same** layer `U`, the finite-layer class `ρ a = seamCompactRho a`
computing `δ⁰_Gen(y)` is `pᵏ`-divisible after inflation:

    ∃ c₁, layerInfl A' U (ρ a) = layerInfl A' U ((pᵏ) • c₁) .

Proof (mirrors the ℤ proof, `Gen` boundary): `y ∈ ker ρ` and
`y ∈ range (seamCompactProjGen j U)` (via the base lift `a`), so the compact
prime-to-`p` `pᵏ`-division lift `exists_map_pk_nsmul_eq_of_ker` gives `a₀ ∈ K` with
`seamCompactProjGen j U (pᵏ • a₀) = y`.  The general-`k` descent identity
`tateδ0Gen_seamCompactProj` reads off
`δ⁰_Gen(y) = layerInfl A' U (ρ (pᵏ • a₀)) = layerInfl A' U (pᵏ • ρ a₀)`, and
`δ⁰_Gen(y) = layerInfl A' U (ρ a)` from the base lift; set `c₁ := ρ a₀`. -/
-- blueprint.tex cf:tate-les-lc(iii) (same-layer prime-to-p pᵏ-division lift of δ⁰(ker ρ), gen k)
theorem exists_tateδ0Gen_eq_layerInfl_ker_pk_sameLayer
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
    (a : seamCompactLayer j U)
    (hay : seamCompactProjGen j U a = y)
    (k : ℕ) :
    ∃ (c₁ : (tateCohomologyFunctor (1 : ℤ)).obj
            (Rep.quotientToInvariants A' (U : Subgroup G))),
      layerInfl A' U (seamCompactRho i j hexact hmono U a)
        = layerInfl A' U (((p : ℤ) ^ k) • c₁) := by
  -- Profinite topological-group structure on `T = tateProfinite A'' 0`.
  let tT : TopologicalSpace ↥(tateProfinite A'' 0) :=
    tateProfiniteTopologyLC A'' hA'' 0 le_rfl
  have : @IsTopologicalAddGroup _ tT _ :=
    isTopologicalAddGroup_tateProfiniteLC A'' hA'' 0 le_rfl
  have : @CompactSpace _ tT := compactSpace_tateProfiniteLC A'' hA'' 0 le_rfl
  have : @T2Space _ tT := t2Space_tateProfiniteLC A'' hA'' 0 le_rfl
  have : @TotallyDisconnectedSpace _ tT :=
    totallyDisconnectedSpace_tateProfiniteLC A'' hA'' 0 le_rfl
  -- Compact-Hausdorff topological-group structure on `K = seamCompactLayer j U`.
  let tK : TopologicalSpace ↥(seamCompactLayer j U) :=
    seamCompactLayerTopology (j := j) hA U
  have : @IsTopologicalAddGroup _ tK _ :=
    seamCompactLayer_isTopologicalAddGroup hA U
  have : @CompactSpace _ tK := seamCompactLayer_compactSpace hA hA'' hj U
  have : @T2Space _ tK := seamCompactLayer_t2Space hA U
  -- Compact prime-to-`p` `pᵏ`-division lift: `a₀ ∈ K` with `f (pᵏ • a₀) = y`.
  obtain ⟨a₀, ha₀⟩ :=
    exists_map_pk_nsmul_eq_of_ker (seamCompactProjGen j U)
      (seamCompactProjGen_continuous j hA hA'' hj U) hp hy ⟨a, hay⟩ k
  refine ⟨seamCompactRho i j hexact hmono U a₀, ?_⟩
  -- LHS = δ⁰_Gen(f a) = δ⁰_Gen(y).
  have hL : layerInfl A' U (seamCompactRho i j hexact hmono U a)
      = (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom y := by
    rw [← tateδ0Gen_seamCompactProj i j hij hexact hmono hA' hA hA'' hi hj h hSE U a,
      hay]
  -- RHS = δ⁰_Gen(f (pᵏ • a₀)) = δ⁰_Gen(y).
  have hR : (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom y
      = layerInfl A' U (((p : ℤ) ^ k) • seamCompactRho i j hexact hmono U a₀) := by
    rw [← ha₀,
      tateδ0Gen_seamCompactProj i j hij hexact hmono hA' hA hA'' hi hj h hSE U
        ((p ^ k) • a₀)]
    congr 1
    rw [map_nsmul, ← natCast_zsmul, Nat.cast_pow]
  rw [hL, hR]

end SeamMapsGen

end ClassFieldTheory
