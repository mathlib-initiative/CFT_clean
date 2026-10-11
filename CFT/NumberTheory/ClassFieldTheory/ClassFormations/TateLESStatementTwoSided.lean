/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESStatement

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESExactAPos

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESExactA'Zero

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESExactA''Unbounded

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESExactA'Unbounded


/-!
# Part 9: the unbounded two-sided level-compact Tate LES `\label{cf:tate-les-lc}`(ii)

This module *states* part (ii) of the level-compact Tate long exact sequence,
blueprint `\label{cf:tate-les-lc}`(ii) (blueprint.tex ~7315–7350).

The setup is identical to part (i) — a left-exact sequence
`0 → A' →ⁱ A →ʲ A''` of level-compact `G`-modules (`i` injective,
`im i = ker j`) satisfying the explicit level-compact surjectivity hypothesis
`UNSurjHyp A A'' j` (`\label{cf:tate-les-lc-surj}`) — *plus* the extra
hypothesis of part (ii): `j` is **surjective**.  Together with left-exactness the
surjectivity of `j` is exactly the statement that `0 → A' → A → A'' → 0` is a
short exact sequence, which we package as
`(ShortComplex.mk i j hij).ShortExact`.  Under these hypotheses the blueprint
asserts that the Tate sequence is **exact and unbounded in both directions**,
from `-∞` to `+∞`:
```
⋯ → Θⁿ(G,A') → Θⁿ(G,A) → Θⁿ(G,A'') →ᵟ Θⁿ⁺¹(G,A') → ⋯   (all n : ℤ).
```

## The connecting map in the two-sided range

Part (i) only builds the connecting map `tateδLES` in the negative range
`n ≤ -1` (`TateLESBoundary.lean`).  No assembled *unbounded* profinite connecting
map `δⁿ : Θⁿ(G,A'') ⟶ Θⁿ⁺¹(G,A')` for **all** `n : ℤ` yet exists on `main`.  We
therefore state (ii) in the faithful **existential** form: there exists a family
`δ` of profinite connecting maps, indexed by all `n : ℤ`, such that

* **(agreement)** `δ n = tateδLES … n hn` for every `n ≤ -1` — i.e. `δ`
  *extends* the negative-range connecting map of part (i); and
* **(exactness)** the resulting three-term complexes are exact at every node
  `Θⁿ(G,A)`, `Θⁿ(G,A'')` and `Θⁿ⁺¹(G,A')` for **all** `n : ℤ`, each expressed
  via `ShortComplex.Exact`.

## Intended proof route (deferred to `class-formations-6`)

The negative range `n ≤ -1` is supplied by part (i) via `tateδLES` and the
`tateLES_exact_at_*` theorems.  The positive / degree-`0` range must be glued to
the ordinary long exact sequence of group cohomology `foundations:les`
(`TateCohomology.les_exact_at_X₁ / _X₂ / _X₃`), the two ranges being spliced
across degree `0` through the **universal-norm column snake** (the columns of
`SurjectivityColumn` / `UniversalNormColumns`, whose degree-`0` and degree-`(-1)`
rows glue `Θ⁰`/`Θ⁻¹` to `H⁰`/`Ĥ⁰`).  Assembling that unbounded family `δ` and
proving exactness at every node is the substance deferred to
`class-formations-6`.

Every proof is left `sorry -- proof: class-formations-6`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

variable {A' A A'' : Rep k G} (i : A' ⟶ A) (j : A ⟶ A'')
  (hij : i ≫ j = 0)
  (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
  (hmono : Function.Injective i.hom.toLinearMap)
  (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
  (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
  (h : UNSurjHyp A A'' j)

/-- **Transport of `ShortComplex.mk` exactness along equal legs.**  Two
three-term short complexes built with `ShortComplex.mk` on the *same* objects and
*equal* maps have the same `Exact` status; the composite-zero certificates are
proof-irrelevant.  This bridges the negative-range exactness theorems (stated
over `tateδLES`) to the unbounded family (stated over `tateδUnbounded`), which
agree for `n ≤ -1` only up to the propositional equality `tateδUnbounded_neg`. -/
private theorem shortComplex_mk_exact_congr {C : Type*} [Category C]
    [Limits.HasZeroMorphisms C] {X₁ X₂ X₃ : C} {f f' : X₁ ⟶ X₂} {g g' : X₂ ⟶ X₃}
    (w : f ≫ g = 0) (w' : f' ≫ g' = 0) (hf : f = f') (hg : g = g')
    (hEx : (ShortComplex.mk f g w).Exact) :
    (ShortComplex.mk f' g' w').Exact := by
  subst hf; subst hg; exact hEx

/-- **Unbounded two-sided level-compact Tate LES** (blueprint
`\label{cf:tate-les-lc}`(ii), blueprint.tex ~7315–7350).

Under the hypotheses of part (i) *plus* `j` surjective — packaged as the short
exactness `(ShortComplex.mk i j hij).ShortExact` of `0 → A' → A → A'' → 0` — the
Tate cohomology sequence is exact and unbounded from `-∞` to `+∞`.

Because no assembled unbounded profinite connecting map exists on `main` (part
(i) builds `tateδLES` only for `n ≤ -1`), the conclusion is stated in the
faithful existential form: there is a family of connecting maps
`δ n : Θⁿ(G,A'') ⟶ Θⁿ⁺¹(G,A')` (all `n : ℤ`) that

1. agrees with the negative-range boundary `tateδLES` for `n ≤ -1`, and
2. makes the sequence exact at `Θⁿ(G,A)`, `Θⁿ(G,A'')` and `Θⁿ⁺¹(G,A')` for all
   `n : ℤ`.

The three per-node composite-zero certificates `hz1`/`hz2`/`hz3` are **bundled as
existential data** rather than baked into the `ShortComplex.mk` calls with an
inline `by sorry`.  This keeps the theorem's *type* free of `sorryAx`: a consumer
who destructures the existential obtains genuine composite-zero witnesses
(`tateLESMapι ≫ tateLESMapj = 0`, `tateLESMapj ≫ δ = 0`, `δ ≫ tateLESMapι = 0`)
instead of the poisoned inline proofs, so `#print axioms` can be clean once the
existence/exactness proof is discharged. -/
-- blueprint.tex cf:tate-les-lc (Prop. (ii), unbounded two-sided LES)
theorem tateLES_twoSided_unbounded
    (hSE : (ShortComplex.mk i j hij).ShortExact) :
    ∃ (δ : (n : ℤ) → (tateProfinite A'' n ⟶ tateProfinite A' (n + 1)))
      (hz1 : ∀ n : ℤ, tateLESMapι A' A i n ≫ tateLESMapj A A'' j n = 0)
      (hz2 : ∀ n : ℤ, tateLESMapj A A'' j n ≫ δ n = 0)
      (hz3 : ∀ n : ℤ, δ n ≫ tateLESMapι A' A i (n + 1) = 0),
      -- (a) agreement with the negative-range connecting map of part (i)
      (∀ (n : ℤ) (hn : n ≤ -1),
          δ n = tateδLES A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn) ∧
      -- (b1) exactness at `Θⁿ(G,A)`, for all `n : ℤ`
      (∀ n : ℤ,
          (ShortComplex.mk (tateLESMapι A' A i n) (tateLESMapj A A'' j n)
            (hz1 n)).Exact) ∧
      -- (b2) exactness at `Θⁿ(G,A'')`, for all `n : ℤ`
      (∀ n : ℤ,
          (ShortComplex.mk (tateLESMapj A A'' j n) (δ n)
            (hz2 n)).Exact) ∧
      -- (b3) exactness at `Θⁿ⁺¹(G,A')`, for all `n : ℤ`
      (∀ n : ℤ,
          (ShortComplex.mk (δ n) (tateLESMapι A' A i (n + 1))
            (hz3 n)).Exact) := by
  -- Length (rule 6, 41 lines): necessary — one bullet per conjunct, each a dispatch on the
  -- degree range to an already-proved exactness lemma; nothing left to extract; direct.
  -- The connecting family is the assembled unbounded map `tateδUnbounded`
  -- (negative range = `tateδLES`, degree-`0` seam = `tateδ0Gen`, positive range
  -- = `tateδPosGen`), whose composite-zeros `hz2`/`hz3` are the assembled
  -- certificates; `hz1` is the δ-independent composite-zero of `tateLESComplexA`.
  refine ⟨tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE,
    fun n => (tateLESComplexA i j hij n).zero,
    tateLESMapj_comp_tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE,
    tateδUnbounded_comp_tateLESMapι i j hij hexact hmono hA' hA hA'' hi hj h hSE,
    ?_, ?_, ?_, ?_⟩
  · -- (a) agreement with the negative-range boundary map of part (i).
    exact fun n hn => tateδUnbounded_neg i j hij hexact hmono hA' hA hA'' hi hj h hSE n hn
  · -- (b1) exactness at `Θⁿ(G,A)` for all `n : ℤ` (δ-independent).
    intro n
    by_cases hn : n ≤ 0
    · exact tateLES_exact_at_A i j hij hexact hmono hA' hA hA'' hi hj h n hn
    · -- `n ≥ 1`: the positive continuous-cochain range.  `tateLES_exact_at_A_pos`
      -- lives under `[TopologicalSpace k] [DiscreteTopology k]`; fix the discrete
      -- topology `⊥` on `k` (mathematically vacuous — the objects are topology-free).
      let : TopologicalSpace k := ⊥
      let : DiscreteTopology k := ⟨rfl⟩
      exact tateLES_exact_at_A_pos i j hij hA' hA hA'' hSE n (by omega)
  · -- (b2) exactness at `Θⁿ(G,A'')` for all `n : ℤ`.
    intro n
    by_cases hn : 0 ≤ n
    · -- non-negative range `n ≥ 0`: the assembled seam / positive exactness.
      exact tateδUnbounded_exact_at_A''_nonneg i j hij hexact hmono hA' hA hA'' hi hj h hSE n hn
    · -- negative range `n ≤ -1`: reuse `tateLES_exact_at_A''` (stated over `tateδLES`).
      have hn' : n ≤ -1 := by omega
      have hEx := tateLES_exact_at_A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn'
      exact shortComplex_mk_exact_congr _ _ rfl
        (tateδUnbounded_neg i j hij hexact hmono hA' hA hA'' hi hj h hSE n hn').symm hEx
  · -- (b3) exactness at `Θⁿ⁺¹(G,A')` for all `n : ℤ`.
    intro n
    by_cases hn : 0 ≤ n
    · -- non-negative range `n ≥ 0`: the assembled seam / positive exactness.
      exact tateδUnbounded_exact_at_A'_nonneg i j hij hexact hmono hA' hA hA'' hi hj h hSE n hn
    · -- negative range `n ≤ -1`: reuse `tateLES_exact_at_A'` (stated over `tateδLES`).
      have hn' : n ≤ -1 := by omega
      have hEx := tateLES_exact_at_A' A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn'
      exact shortComplex_mk_exact_congr _ _
        (tateδUnbounded_neg i j hij hexact hmono hA' hA hA'' hi hj h hSE n hn').symm rfl hEx

end ClassFieldTheory
