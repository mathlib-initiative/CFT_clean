/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESStatementTwoSided

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ProfinitePSylow

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ProfinitePSylowMap

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ProfinitePSylowExact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteTopologyLC

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESMapContinuityLC

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryContinuity

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateDeltaZeroBoundaryPMapGen


/-!
# Part 9: the `p`-part refinement of the level-compact Tate LES `\label{cf:tate-les-lc}`(iii)

This module *states* part (iii) of the level-compact Tate long exact sequence,
blueprint `\label{cf:tate-les-lc}`(iii) (blueprint.tex ~7315–7350, with the proof
at ~7548–7642).

The setup is identical to part (ii) — a left-exact sequence
`0 → A' →ⁱ A →ʲ A''` of level-compact `G`-modules (`i` injective,
`im i = ker j`) satisfying the explicit level-compact surjectivity hypothesis
`UNSurjHyp A A'' j` (`\label{cf:tate-les-lc-surj}`) *plus* `j`
surjective (packaged as `(ShortComplex.mk i j hij).ShortExact`) — together with
the extra data of part (iii): a prime `p`.

Under these hypotheses the blueprint asserts that **taking `p`-parts of the
boundary `δ⁰ : Θ⁰(G,A'') → H¹(G,A')` and of the whole (ii) sequence yields a long
exact sequence of the `p`-parts**:
```
⋯ → Θⁿ(G,A')(p) → Θⁿ(G,A)(p) → Θⁿ(G,A'')(p) →ᵟ Θⁿ⁺¹(G,A')(p) → ⋯   (all n : ℤ).
```

## The `p`-part `X(p)` — the profinite `p`-Sylow, *not* the torsion primary part

The blueprint's `X(p)` (legend at blueprint.tex ~8360) is, for the profinite
groups appearing in degrees `≤ 0`, the **`p`-Sylow subgroup** of the profinite
abelian group, and for the discrete torsion groups in degrees `≥ 1` its
`p`-primary component. These two readings do **not** coincide for a general
profinite group: in degrees `≤ 0` the level-compact Tate group
`tateProfinite M i` is a cofiltered limit of the finite-exponent layers
`Ĥⁱ(G/U, Mᵁ)` whose annihilating indices `[G:U]` grow without bound (blueprint
`profinite-cohom:torsion-rk`), so it is profinite but generally **not torsion**
(e.g. `G = ℤ_p` acting trivially on `M = ℤ_p` gives `tateProfinite M 0 = ℤ_p`).
The blueprint's torsion proposition `profinite-cohom:torsion` is stated only for
`n ≥ 1`. Hence the earlier torsion-primary-component reading of this proposition
was *unfaithful* in non-positive degrees; the faithful `p`-part is the
`p`-Sylow.

We therefore take, uniformly for every object `M = tateProfinite _ n` of
`ModuleCat k`, the profinite `p`-Sylow subgroup
`abelianProfinitePSylow p (↥M)` of its underlying additive group
(`CFT/ClassFormations/ProfinitePSylow.lean`; the same subgroup the duality layer
consumes for the profinite side of `dual:abstract`, via `tateHomRepPSylow`).
Because this is `⋂_{p ∤ m} m • X`, an additive-group homomorphism carries it into
its target (`map_mem_abelianProfinitePSylow`), so each map of the sequence
restricts to a homomorphism between the `p`-Sylow parts (`pPrimaryMap`), and we
assert exactness of these restricted maps via `Function.Exact`.

For the **discrete torsion** groups appearing in degrees `≥ 1` the blueprint's
`X(p)` is the `p`-primary direct summand `AddCommGroup.primaryComponent` (the
`⊕_ℓ X(ℓ)` decomposition), **not** `abelianProfinitePSylow`. The two do *not*
coincide for a general discrete torsion group: only
`primaryComponent ≤ abelianProfinitePSylow` holds universally
(`primaryComponent_le_abelianProfinitePSylow`), and the Prüfer group `ℤ(q^∞)`
(`q ≠ p`) is divisible, so `abelianProfinitePSylow p X = ⊤` while
`primaryComponent X p = ⊥`. Since the positive-degree Tate groups can carry a
nonzero prime-to-`p` divisible part, phrasing the degree-`≥ 1` clauses with the
profinite Sylow would be *unfaithful* (it would assert exactness of a generally
larger group than the blueprint's `X(p)`). We therefore phrase the
degree-`≥ 1` exactness clauses with `AddCommGroup.primaryComponent` and
`primaryComponentMap`, so they are exactly the blueprint's `⊕_ℓ X(ℓ)` `p`-part
and are discharged by `exact_primaryComponentMap`.

The **single boundary** `δ⁰ : Θ⁰(G,A'') → H¹(G,A')` crosses from the compact
range (`p`-Sylow) to the discrete range (`p`-primary component); the blueprint
treats it by hand (lift to a finite layer, `#(G/U) = N p^k`, `(N,p) = 1`). We
expose it as a bespoke restricted homomorphism
`abelianProfinitePSylow p (Θ⁰A'') →+ primaryComponent (Θ¹A') p` that agrees with
`δ⁰` under the ambient inclusions.

## Intended proof route (deferred to `class-formations-6-5-5`)

The `p`-part sequence is obtained from the unbounded two-sided LES of part (ii)
(`tateLES_twoSided_unbounded`) by taking `p`-Sylow parts. Following the blueprint
proof (blueprint.tex ~7548–7642): a profinite abelian group `X` decomposes
canonically and functorially as `X = ∏_ℓ X(ℓ)`, a discrete torsion group as
`⨁_ℓ X(ℓ)`, and every *continuous* differential of the (ii) sequence respects
this decomposition, so a short exact / exact sequence stays exact on the
`p`-Sylow (resp. `p`-primary) part. The only differential not automatically
continuous is the single boundary
`δ⁰ : Θ⁰(G,A'') → H¹(G,A')`, which the blueprint treats by hand (lifting to a
finite layer `U` with `#(G/U) = N p^k`, `(N,p) = 1`, and using that
`Ĥ¹(G/U, (A')ᵁ)` is annihilated by `#(G/U)`). Assembling this and proving
exactness of every restricted map is deferred to `class-formations-6-5-5`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

-- `map_mem_pSylow` and `pPrimaryMap` are now supplied one import layer below, in
-- `CFT/ClassFormations/ProfinitePSylowMap.lean` (relocated so the boundary
-- `p`-map assembly `TateDeltaZeroBoundaryPMap` can consume `pPrimaryMap` without
-- importing this statement module — see that file's header).

variable {A' A A'' : Rep k G} (i : A' ⟶ A) (j : A ⟶ A'')
  (hij : i ≫ j = 0)
  (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
  (hmono : Function.Injective i.hom.toLinearMap)
  (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
  (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
  (h : UNSurjHyp A A'' j)

/-- Transport `ShortComplex.mk` exactness along equal legs (the composite-zero proofs are
irrelevant).  Bridges the negative-range exactness (over `tateδLES`) to the concrete
unbounded family (over `tateδUnbounded`). -/
private theorem shortComplex_exact_of_eq_legs {X₁ X₂ X₃ : ModuleCat.{u} k}
    {f f' : X₁ ⟶ X₂} {g g' : X₂ ⟶ X₃} (w : f ≫ g = 0) (w' : f' ≫ g' = 0)
    (hf : f = f') (hg : g = g') (hE : (ShortComplex.mk f g w).Exact) :
    (ShortComplex.mk f' g' w').Exact := by
  subst hf; subst hg; exact hE

/-- A `ShortComplex.Exact` certificate in `ModuleCat k` gives `Function.Exact` of the
underlying additive maps, the input of `exact_pSylowMap` / `exact_primaryComponentMap`. -/
private theorem function_exact_toAddMonoidHom_of_exact {M N P : ModuleCat.{u} k}
    {f : M ⟶ N} {g : N ⟶ P} {w : f ≫ g = 0} (hE : (ShortComplex.mk f g w).Exact) :
    Function.Exact f.hom.toAddMonoidHom g.hom.toAddMonoidHom :=
  (LinearMap.exact_iff).mpr (ShortComplex.Exact.moduleCat_range_eq_ker hE).symm

omit [TotallyDisconnectedSpace G] in
/-- **`p`-Sylow exactness at a compact node** (`cf:tate-les-lc`(iii), degrees `≤ 0`).  If
`f : Θ^{n₁}(G,M₁) ⟶ Θ^{n₂}(G,M₂)` is continuous for the level-compact profinite topologies
(`n₁, n₂ ≤ 0`) and `f, g` form an exact short complex, then the restrictions to the
profinite `p`-Sylow parts are exact (`exact_pSylowMap`). -/
-- blueprint.tex cf:tate-les-lc (Prop. (iii), the continuous p-Sylow nodes)
private theorem exact_pPrimaryMap_tateProfiniteLC {M₁ M₂ M₃ : Rep k G}
    (h₁ : IsLevelCompact M₁) (h₂ : IsLevelCompact M₂) {n₁ n₂ n₃ : ℤ}
    (hn₁ : n₁ ≤ 0) (hn₂ : n₂ ≤ 0) {f : tateProfinite M₁ n₁ ⟶ tateProfinite M₂ n₂}
    {g : tateProfinite M₂ n₂ ⟶ tateProfinite M₃ n₃} {w : f ≫ g = 0}
    (hf : @Continuous _ _ (tateProfiniteTopologyLC M₁ h₁ n₁ hn₁)
      (tateProfiniteTopologyLC M₂ h₂ n₂ hn₂) ⇑f.hom)
    (hE : (ShortComplex.mk f g w).Exact) {p : ℕ} (hp : p.Prime) :
    Function.Exact (pPrimaryMap f p) (pPrimaryMap g p) := by
  let := tateProfiniteTopologyLC M₁ h₁ n₁ hn₁
  let := tateProfiniteTopologyLC M₂ h₂ n₂ hn₂
  have := isTopologicalAddGroup_tateProfiniteLC M₁ h₁ n₁ hn₁
  have := compactSpace_tateProfiniteLC M₁ h₁ n₁ hn₁
  have := t2Space_tateProfiniteLC M₁ h₁ n₁ hn₁
  have := totallyDisconnectedSpace_tateProfiniteLC M₁ h₁ n₁ hn₁
  have := isTopologicalAddGroup_tateProfiniteLC M₂ h₂ n₂ hn₂
  have := compactSpace_tateProfiniteLC M₂ h₂ n₂ hn₂
  have := t2Space_tateProfiniteLC M₂ h₂ n₂ hn₂
  have := totallyDisconnectedSpace_tateProfiniteLC M₂ h₂ n₂ hn₂
  exact exact_pSylowMap hp f.hom.toAddMonoidHom g.hom.toAddMonoidHom hf
    (function_exact_toAddMonoidHom_of_exact hE)

include hexact hmono hA' hA hA'' hi hj h in
/-- **Exactness at `Θⁿ(G,A)`, every degree** (`cf:tate-les-lc`(ii), the `A`-node certificate
of `tateLES_twoSided_unbounded`): `tateLES_exact_at_A` for `n ≤ 0`, the positive-range
`tateLES_exact_at_A_pos` (under the vacuous discrete topology on `k`) for `n ≥ 1`. -/
-- blueprint.tex cf:tate-les-lc (ii) (exactness at Θⁿ(G,A), all n)
theorem tateLES_exact_at_A_unbounded (hSE : (ShortComplex.mk i j hij).ShortExact) (n : ℤ) :
    (tateLESComplexA i j hij n).Exact := by
  by_cases hn : n ≤ 0
  · exact tateLES_exact_at_A i j hij hexact hmono hA' hA hA'' hi hj h n hn
  · let : TopologicalSpace k := ⊥
    let : DiscreteTopology k := ⟨rfl⟩
    exact tateLES_exact_at_A_pos i j hij hA' hA hA'' hSE n (by omega)

/-- **Exactness at `Θⁿ(G,A'')`, every degree, for the unbounded family**
(`cf:tate-les-lc`(ii)): `tateδUnbounded_exact_at_A''_nonneg` for `n ≥ 0`, the negative-range
`tateLES_exact_at_A''` transported along `tateδUnbounded_neg` for `n ≤ -1`. -/
-- blueprint.tex cf:tate-les-lc (ii) (exactness at Θⁿ(G,A''), all n)
theorem tateδUnbounded_exact_at_A'' (hSE : (ShortComplex.mk i j hij).ShortExact) (n : ℤ) :
    (ShortComplex.mk (tateLESMapj A A'' j n)
        (tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE n)
        (tateLESMapj_comp_tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE
          n)).Exact := by
  by_cases hn : 0 ≤ n
  · exact tateδUnbounded_exact_at_A''_nonneg i j hij hexact hmono hA' hA hA'' hi hj h hSE n hn
  · have hn' : n ≤ -1 := by omega
    exact shortComplex_exact_of_eq_legs _ _ rfl
      (tateδUnbounded_neg i j hij hexact hmono hA' hA hA'' hi hj h hSE n hn').symm
      (tateLES_exact_at_A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn')

/-- **Exactness at `Θⁿ⁺¹(G,A')`, every degree, for the unbounded family**
(`cf:tate-les-lc`(ii)): `tateδUnbounded_exact_at_A'_nonneg` for `n ≥ 0`, the negative-range
`tateLES_exact_at_A'` transported along `tateδUnbounded_neg` for `n ≤ -1`. -/
-- blueprint.tex cf:tate-les-lc (ii) (exactness at Θⁿ⁺¹(G,A'), all n)
theorem tateδUnbounded_exact_at_A' (hSE : (ShortComplex.mk i j hij).ShortExact) (n : ℤ) :
    (ShortComplex.mk (tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE n)
        (tateLESMapι A' A i (n + 1))
        (tateδUnbounded_comp_tateLESMapι i j hij hexact hmono hA' hA hA'' hi hj h hSE
          n)).Exact := by
  by_cases hn : 0 ≤ n
  · exact tateδUnbounded_exact_at_A'_nonneg i j hij hexact hmono hA' hA hA'' hi hj h hSE n hn
  · have hn' : n ≤ -1 := by omega
    exact shortComplex_exact_of_eq_legs _ _
      (tateδUnbounded_neg i j hij hexact hmono hA' hA hA'' hi hj h hSE n hn').symm rfl
      (tateLES_exact_at_A' A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn')

/-- **`p`-part refinement of the level-compact Tate LES** (blueprint
`\label{cf:tate-les-lc}`(iii), blueprint.tex ~7315–7350; proof ~7548–7642).

Under the hypotheses of part (ii) — the left-exact sequence `0 → A' → A → A''`
of level-compact modules, `UNSurjHyp A A'' j`, and `j` surjective
(`(ShortComplex.mk i j hij).ShortExact`) — together with a prime `p`, taking
`p`-parts (the profinite `p`-Sylow `abelianProfinitePSylow`) of the unbounded
two-sided Tate sequence yields a long exact sequence of the `p`-parts.

As in part (ii), no assembled unbounded profinite connecting map exists on
`main`, so the conclusion is stated in the faithful existential form: there is a
family of connecting maps `δ n : Θⁿ(G,A'') ⟶ Θⁿ⁺¹(G,A')` (all `n : ℤ`) together
with the bespoke boundary `p`-map `δ₀p` on the `Θ⁰ → Θ¹` transition, such that

1. `δ` agrees with the negative-range boundary `tateδLES` for `n ≤ -1`;
2. `δ₀p` is the restriction of `δ 0` to the `p`-parts, mapping the profinite
   `p`-Sylow of `Θ⁰(G,A'')` into the discrete `p`-primary component of
   `Θ¹(G,A')`; and
3. the sequence is exact at every node in the correct `X(p)`: on the profinite
   (`abelianProfinitePSylow`/`pPrimaryMap`) side for nodes of degree `≤ 0`, and
   on the discrete-torsion (`primaryComponent`/`primaryComponentMap`) side for
   nodes of degree `≥ 1`, with the two `δ₀p` clauses covering the `Θ⁰/Θ¹`
   boundary. -/
-- blueprint.tex cf:tate-les-lc (Prop. (iii), p-part refinement)
-- Long proof (≈64 tactic lines; PORT_STANDARD.md rule 6, three questions).  Necessary: the
-- conclusion is a ten-clause conjunction, one short bullet per clause.  Extracted (this port,
-- from ≈145 lines): the node-exactness certificates of part (ii) for the unbounded family
-- (`tateLES_exact_at_A_unbounded`, `tateδUnbounded_exact_at_A''`, `tateδUnbounded_exact_at_A'`),
-- the eight-instance transported-topology block of the three compact clauses
-- (`exact_pPrimaryMap_tateProfiniteLC`) and the `ShortComplex`→`Function.Exact` bridge; the
-- degree-0 coherence now goes through the API lemma `tateδUnbounded_zero_apply`.  What remains
-- is the clause dispatch; the strategy (restrict the part-(ii) sequence) is the blueprint's and
-- not circular.
theorem tateLES_pPart
    (hSE : (ShortComplex.mk i j hij).ShortExact) (p : ℕ) [Fact p.Prime] :
    ∃ (δ : (n : ℤ) → (tateProfinite A'' n ⟶ tateProfinite A' (n + 1)))
      (δ₀p : abelianProfinitePSylow p (↑(tateProfinite A'' 0)) →+
              AddCommGroup.primaryComponent (↑(tateProfinite A' (0 + 1))) p),
      -- (a) agreement with the negative-range connecting map of part (i)
      (∀ (n : ℤ) (hn : n ≤ -1),
          δ n = tateδLES A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn) ∧
      -- (δ₀p-coh) `δ₀p` is the restriction of `δ 0` to the `p`-parts
      (∀ x : abelianProfinitePSylow p (↑(tateProfinite A'' 0)),
          (↑(δ₀p x) : ↑(tateProfinite A' (0 + 1)))
            = (δ 0).hom (↑x : ↑(tateProfinite A'' 0))) ∧
      -- (b1⁻) exactness at `Θⁿ(G,A)(p)` for `n ≤ 0` (profinite `p`-Sylow)
      (∀ (n : ℤ), n ≤ 0 →
          Function.Exact (pPrimaryMap (tateLESMapι A' A i n) p)
            (pPrimaryMap (tateLESMapj A A'' j n) p)) ∧
      -- (b1⁺) exactness at `Θⁿ(G,A)(p)` for `n ≥ 1` (discrete `p`-primary)
      (∀ (n : ℤ), 1 ≤ n →
          Function.Exact
            (primaryComponentMap (tateLESMapι A' A i n).hom.toAddMonoidHom p)
            (primaryComponentMap (tateLESMapj A A'' j n).hom.toAddMonoidHom p)) ∧
      -- (b2⁻) exactness at `Θⁿ(G,A'')(p)` for `n ≤ -1` (profinite `p`-Sylow)
      (∀ (n : ℤ), n ≤ -1 →
          Function.Exact (pPrimaryMap (tateLESMapj A A'' j n) p)
            (pPrimaryMap (δ n) p)) ∧
      -- (b2⁺) exactness at `Θⁿ(G,A'')(p)` for `n ≥ 1` (discrete `p`-primary)
      (∀ (n : ℤ), 1 ≤ n →
          Function.Exact
            (primaryComponentMap (tateLESMapj A A'' j n).hom.toAddMonoidHom p)
            (primaryComponentMap (δ n).hom.toAddMonoidHom p)) ∧
      -- (b2⁰) exactness at the boundary node `Θ⁰(G,A'')(p)` via `δ₀p`
      (Function.Exact (pPrimaryMap (tateLESMapj A A'' j 0) p) δ₀p) ∧
      -- (b3⁻) exactness at `Θⁿ⁺¹(G,A')(p)` for `n ≤ -1` (profinite `p`-Sylow)
      (∀ (n : ℤ), n ≤ -1 →
          Function.Exact (pPrimaryMap (δ n) p)
            (pPrimaryMap (tateLESMapι A' A i (n + 1)) p)) ∧
      -- (b3⁺) exactness at `Θⁿ⁺¹(G,A')(p)` for `n ≥ 1` (discrete `p`-primary)
      (∀ (n : ℤ), 1 ≤ n →
          Function.Exact
            (primaryComponentMap (δ n).hom.toAddMonoidHom p)
            (primaryComponentMap (tateLESMapι A' A i (n + 1)).hom.toAddMonoidHom p)) ∧
      -- (b3⁰) exactness at the boundary node `Θ¹(G,A')(p)` via `δ₀p`
      (Function.Exact δ₀p
          (primaryComponentMap (tateLESMapι A' A i (0 + 1)).hom.toAddMonoidHom p)) := by
  -- We take the *concrete* unbounded connecting family `δ := tateδUnbounded`
  -- from part (ii) (rather than an opaque existential witness): the by-hand
  -- boundary node needs `δ 0 = tateδ0Gen` structurally to state and discharge the
  -- `(δ₀p-coh)` / membership content, which an opaque `δ` would hide.  The
  -- un-restricted composite-zeros and node-exactness (`hz1`/`hz2`/`hz3`,
  -- `hb1`/`hb2`/`hb3`) are the very certificates assembled inside
  -- `tateLES_twoSided_unbounded`, reconstructed here for the concrete `δ`; the
  -- agreement clause (a) with `tateδLES` for `n ≤ -1` is `tateδUnbounded_neg`.
  -- (blueprint.tex ~7548–7642, step 1.)
  set δ := tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE with hδdef
  have hp : p.Prime := Fact.out
  have hagree : ∀ (n : ℤ) (hn : n ≤ -1),
      δ n = tateδLES A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn :=
    fun n hn => tateδUnbounded_neg i j hij hexact hmono hA' hA hA'' hi hj h hSE n hn
  -- The node-exactness certificates of part (ii), for the concrete `δ`.
  have hb1 := tateLES_exact_at_A_unbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE
  have hb2 := tateδUnbounded_exact_at_A'' i j hij hexact hmono hA' hA hA'' hi hj h hSE
  have hb3 := tateδUnbounded_exact_at_A' i j hij hexact hmono hA' hA hA'' hi hj h hSE
  -- The bespoke general-`k` boundary `p`-map on the `Θ⁰ → Θ¹` transition is
  -- `tateδ0pGen` (`TateDeltaZeroBoundaryPMapGen.lean`), inlined directly as the
  -- `δ₀p` witness.  Its codomain `primaryComponent (tateProfinite A' 1) p` is the
  -- required `primaryComponent (tateProfinite A' (0 + 1)) p` since `(0 : ℤ) + 1`
  -- is definitionally `1`.
  refine ⟨δ, tateδ0pGen i j hij hexact hmono hA' hA hA'' hi hj h hSE p hp,
    hagree, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (δ₀p-coh): δ₀p is the restriction of `δ 0 = tateδ0Gen` to the `p`-parts.
    intro x
    exact (tateδ0pGen_coe i j hij hexact hmono hA' hA hA'' hi hj h hSE p hp x).trans
      (tateδUnbounded_zero_apply i j hij hexact hmono hA' hA hA'' hi hj h hSE x).symm
  · -- (b1⁻) exactness at `Θⁿ(G,A)(p)`, `n ≤ 0`: continuous profinite `p`-Sylow.
    intro n hn
    exact exact_pPrimaryMap_tateProfiniteLC hA' hA hn hn (continuous_tateLESMapι hA' hA hi n hn)
      (hb1 n) hp
  · -- (b1⁺) exactness at `Θⁿ(G,A)(p)`, `n ≥ 1`: discrete `p`-primary component.
    intro n hn
    exact exact_primaryComponentMap (isTorsion_tateProfinite_general A' hn) hp
      (tateLESMapι A' A i n).hom.toAddMonoidHom
      (tateLESMapj A A'' j n).hom.toAddMonoidHom (function_exact_toAddMonoidHom_of_exact (hb1 n))
  · -- (b2⁻) exactness at `Θⁿ(G,A'')(p)`, `n ≤ -1`: continuous profinite `p`-Sylow.
    intro n hn
    have hn0 : n ≤ 0 := by omega
    exact exact_pPrimaryMap_tateProfiniteLC hA hA'' hn0 hn0
      (continuous_tateLESMapj hA hA'' hj n hn0) (hb2 n) hp
  · -- (b2⁺) exactness at `Θⁿ(G,A'')(p)`, `n ≥ 1`: discrete `p`-primary component.
    intro n hn
    exact exact_primaryComponentMap (isTorsion_tateProfinite_general A hn) hp
      (tateLESMapj A A'' j n).hom.toAddMonoidHom (δ n).hom.toAddMonoidHom
      (function_exact_toAddMonoidHom_of_exact (hb2 n))
  · -- (b2⁰) exactness at the boundary node `Θ⁰(G,A'')(p)` via `δ₀p`.
    exact tateδ0pGen_exact_at_A'' i j hij hexact hmono hA' hA hA'' hi hj h hSE p hp
  · -- (b3⁻) exactness at `Θⁿ⁺¹(G,A')(p)`, `n ≤ -1`: continuous profinite `p`-Sylow;
    -- `δ n = tateδLES` is continuous there (`tateδLES_continuous`).
    intro n hn
    have hcont := tateδLES_continuous A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn
    rw [← hagree n hn] at hcont
    exact exact_pPrimaryMap_tateProfiniteLC hA'' hA' _ _ hcont (hb3 n) hp
  · -- (b3⁺) exactness at `Θⁿ⁺¹(G,A')(p)`, `n ≥ 1`: discrete `p`-primary component.
    intro n hn
    exact exact_primaryComponentMap (isTorsion_tateProfinite_general A'' hn) hp
      (δ n).hom.toAddMonoidHom (tateLESMapι A' A i (n + 1)).hom.toAddMonoidHom
      (function_exact_toAddMonoidHom_of_exact (hb3 n))
  · -- (b3⁰) exactness at the boundary node `Θ¹(G,A')(p)` via `δ₀p`.
    -- Codomain index `(0 : ℤ) + 1` is defeq `1`, matching `tateδ0pGen_exact_at_A'`.
    exact tateδ0pGen_exact_at_A' i j hij hexact hmono hA' hA hA'' hi hj h hSE p hp

end ClassFieldTheory
