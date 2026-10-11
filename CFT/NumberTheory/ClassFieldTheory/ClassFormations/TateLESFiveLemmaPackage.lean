/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESStatement

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESExactA'Zero

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESStatementTwoSided

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FreeBijectivityNonpos

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.DualExactRow

public import CFT.RepresentationTheory.Homological.ContCohomology.TatePositiveExact


/-!
# Five-lemma-ready packaging of the level-compact Tate LES exactness family

Task `dual-4-4-les-packaging`.  This module bundles the landed, textually
`sorry`-free level-compact Tate long-exact-sequence glue
(`\label{cf:tate-les-lc}`; the `TateLES*.lean` / `TateLESExactA'*.lean`
suite) into **usable Lean objects** so the five-lemma assembly of
`dual-4-4` (`CFT/Duality/GeneralBijectivityNonpos.lean`,
`thetaLeZeroCts_bijective`) can consume the exact rows without re-threading the
~eleven hypotheses of the proposition through every call.

Two complementary packagings are provided:

* `LevelCompactSES` — a structure bundling the SES `0 → A' → A → A'' → 0` with
  its complete hypothesis set, with accessors re-exporting the three
  `ShortComplex.Exact` positions and the connecting map `δ`.
* `tateLES_functionExact_rows` — the direct `Function.Exact` re-exposure of the
  two-sided unbounded LES `tateLES_twoSided_unbounded`, producing the connecting
  family together with `Function.Exact` rows at every node.

## The problem this solves

The exactness content of the level-compact Tate LES lives in three separately
assembled theorems, each carrying the full hypothesis list of the SES
`0 → A' → A → A'' → 0`:

* `tateLES_exact_at_A'`  — exact at `Θⁿ⁺¹(G,A')` for `n ≤ -1`
  (`CFT/ClassFormations/TateLESExactA'Zero.lean`);
* `tateLES_exact_at_A`   — exact at `Θⁿ(G,A)`   for `n ≤ 0`
  (`CFT/ClassFormations/TateLESStatement.lean`);
* `tateLES_exact_at_A''` — exact at `Θⁿ(G,A'')` for `n ≤ -1`
  (`CFT/ClassFormations/TateLESStatement.lean`).

dual-4-4's RUN-3 note recorded that these "do not exist as usable Lean terms":
each application must supply `i j hij hexact hmono hA' hA hA'' hi hj h` by hand.
Here we bundle those eleven inputs into one structure `LevelCompactSES` and
re-export the connecting map and the three exactness positions as accessors on
it, so a consumer writes `S.exact_at_A' n hn` etc.  The two-sided unbounded LES
is additionally re-exposed in `Function.Exact` shape by
`tateLES_functionExact_rows`.

## The five-lemma ladder (how `dual-4-4` consumes this)

`dual-4-4` (blueprint `dual:abstract`(i), Step 2) takes a finitely generated
`ℤ`-free presentation `0 → R → F → A → 0`, applies the contravariant `Hom(-,C)`
(short exact because `N_U C` is `ℤ`-injective, `LayerUniversalNormsDivisible C`)
to get the SES `0 → Hom(A,C) → Hom(F,C) → Hom(R,C) → 0`, and packages it as a
`LevelCompactSES (homRep A C) (homRep F C) (homRep R C)`.  Running the compact
five lemma needs, at two **consecutive** degrees `n, n+1 ≤ 0`, the
three-term exact rows

```
  Θⁿ(A'') →ᵟ Θⁿ⁺¹(A') →ⁱ Θⁿ⁺¹(A)      (exact at A' : `exact_at_A'`)
  Θⁿ⁺¹(A') →ⁱ Θⁿ⁺¹(A) →ʲ Θⁿ⁺¹(A'')     (exact at A  : `exact_at_A`)
  Θⁿ⁺¹(A) →ʲ Θⁿ⁺¹(A'') →ᵟ Θⁿ⁺²(A')     (exact at A'' : `exact_at_A'')
```
plus the connecting maps `δ` (`LevelCompactSES.delta`).  The **bottom** row of
the five-lemma ladder — the `ℚ/ℤ`-dual of the Tate LES of `0 → R → F → A → 0` —
is another instance of this same exactness family (of the resolution SES),
dualised by the exact Pontryagin functor; so this single package supplies both
horizontal rows of the ladder.

## What this package does NOT contain (chapter responsibility)

The **`θ`-compatible vertical maps** of the ladder are the pairing maps
`thetaLeZeroCts` of `A, F, R` (`CFT/Duality/TopologicalPairing.lean`), and the
squares commute by `(v'-α)` (`prop:profinite-cup-compat-divisible-neg`).  Those
are `θ`-side / cup-compatibility content owned by `dual-4-4` and the
`ProfiniteCup` chapter, **not** by the Tate-LES glue this task packages; they are
supplied by the consumer against these rows and are deliberately not reintroduced
here (SOURCE.md chapter-responsibility / no-redefine).  See child
`dual-4-4-les-packaging-1` for the vertical-map half.

## Faithfulness

`LevelCompactSES` carries every load-bearing hypothesis of `cf:tate-les-lc`(i)
**exactly** — the exactness of `i.hom ∘ = 0`/`j.hom` (`hexact`), the
injectivity `hmono`, level-compactness of all three terms, continuity of the two
maps, and the `\UN`-surjectivity `UNSurjHyp` (the faithful surjective-norm
hypothesis, `cf:tate-les-lc-surj`).  No hypothesis is added, dropped, or
weakened; the accessors are definitional re-exports of the landed theorems.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Bundled level-compact short exact sequence** for the Tate LES
`cf:tate-les-lc`(i).  Packages the SES `0 → A' → A → A'' → 0` together with the
complete hypothesis set the level-compact Tate long exact sequence requires, so
the exactness family becomes a single usable Lean term (`dual-4-4-les-packaging`).

All fields are the load-bearing hypotheses of the proposition, carried exactly:
`hexact`/`hmono` (left-exactness + monomorphism of `i`), `hA'`/`hA`/`hA''`
(level-compactness), `hi`/`hj` (continuity of the fixed-point maps), and `hUN`
(the faithful `\UN`-surjectivity hypothesis `cf:tate-les-lc-surj`). -/
-- blueprint.tex cf:tate-les-lc (i) (the SES + hypothesis package of the Tate LES)
structure LevelCompactSES (A' A A'' : Rep k G) where
  /-- The inclusion `A' → A`. -/
  i : A' ⟶ A
  /-- The projection `A → A''`. -/
  j : A ⟶ A''
  /-- The composite `i ≫ j` is zero. -/
  hij : i ≫ j = 0
  /-- Exactness of the underlying `k`-linear sequence at `A`. -/
  hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap
  /-- `i` is a monomorphism on underlying modules. -/
  hmono : Function.Injective i.hom.toLinearMap
  /-- `A'` is level-compact. -/
  hA' : IsLevelCompact A'
  /-- `A` is level-compact. -/
  hA : IsLevelCompact A
  /-- `A''` is level-compact. -/
  hA'' : IsLevelCompact A''
  /-- `i` is a continuous fixed-point map. -/
  hi : IsContinuousFixedMap hA' hA i
  /-- `j` is a continuous fixed-point map. -/
  hj : IsContinuousFixedMap hA hA'' j
  /-- The faithful `\UN`-surjectivity hypothesis (`cf:tate-les-lc-surj`). -/
  hUN : UNSurjHyp A A'' j

namespace LevelCompactSES

variable {A' A A'' : Rep k G} (S : LevelCompactSES A' A A'')

/-- The same-degree map `Θⁿ(G,A') → Θⁿ(G,A)` of the Tate LES. -/
-- blueprint.tex cf:tate-les-lc (i) (the map ι : Θⁿ(A') → Θⁿ(A))
@[implicit_reducible]
noncomputable def mapι (n : ℤ) : tateProfinite A' n ⟶ tateProfinite A n :=
  tateLESMapι A' A S.i n

/-- The same-degree map `Θⁿ(G,A) → Θⁿ(G,A'')` of the Tate LES. -/
-- blueprint.tex cf:tate-les-lc (i) (the map j : Θⁿ(A) → Θⁿ(A''))
@[implicit_reducible]
noncomputable def mapj (n : ℤ) : tateProfinite A n ⟶ tateProfinite A'' n :=
  tateLESMapj A A'' S.j n

/-- The connecting map `δⁿ : Θⁿ(G,A'') → Θⁿ⁺¹(G,A')` of the Tate LES
(`class-formations-2-1-3-1`), for `n ≤ -1`. -/
-- blueprint.tex cf:tate-les-lc (i) (the connecting map δⁿ, n ≤ -1)
@[implicit_reducible]
noncomputable def delta (n : ℤ) (hn : n ≤ -1) :
    tateProfinite A'' n ⟶ tateProfinite A' (n + 1) :=
  tateδLES A' A A'' S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA'' S.hi S.hj S.hUN n hn

/-- The three-term short complex `Θⁿ(A'') →ᵟ Θⁿ⁺¹(A') →ⁱ Θⁿ⁺¹(A)` at the `A'`
node (`n ≤ -1`, target degree `n+1 ≤ 0`). -/
-- blueprint.tex cf:tate-les-lc (i) (short complex at the node Θⁿ⁺¹(A'))
@[implicit_reducible]
noncomputable def rowA' (n : ℤ) (hn : n ≤ -1) : ShortComplex (ModuleCat.{u} k) :=
  tateLESComplexA' S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA'' S.hi S.hj S.hUN n hn

/-- The three-term short complex `Θⁿ(A') →ⁱ Θⁿ(A) →ʲ Θⁿ(A'')` at the `A` node. -/
-- blueprint.tex cf:tate-les-lc (i) (short complex at the node Θⁿ(A))
@[implicit_reducible]
noncomputable def rowA (n : ℤ) : ShortComplex (ModuleCat.{u} k) :=
  tateLESComplexA S.i S.j S.hij n

/-- The three-term short complex `Θⁿ(A) →ʲ Θⁿ(A'') →ᵟ Θⁿ⁺¹(A')` at the `A''`
node (`n ≤ -1`). -/
-- blueprint.tex cf:tate-les-lc (i) (short complex at the node Θⁿ(A''), n ≤ -1)
@[implicit_reducible]
noncomputable def rowA'' (n : ℤ) (hn : n ≤ -1) : ShortComplex (ModuleCat.{u} k) :=
  tateLESComplexA'' S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA'' S.hi S.hj S.hUN n hn

/-- **Exactness at `Θⁿ⁺¹(G,A')`** (`cf:tate-les-lc`(i), `class-formations-6-2-4`),
for `n ≤ -1`.  Re-export of `tateLES_exact_at_A'` against the bundled SES. -/
-- blueprint.tex cf:tate-les-lc (i) (exactness at Θⁿ⁺¹(A'))
theorem exact_at_A' (n : ℤ) (hn : n ≤ -1) : (S.rowA' n hn).Exact :=
  tateLES_exact_at_A' A' A A'' S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA''
    S.hi S.hj S.hUN n hn

/-- **Exactness at `Θⁿ(G,A)`** (`cf:tate-les-lc`(i)), for `n ≤ 0`.  Re-export of
`tateLES_exact_at_A` against the bundled SES. -/
-- blueprint.tex cf:tate-les-lc (i) (exactness at Θⁿ(A))
theorem exact_at_A (n : ℤ) (hn : n ≤ 0) : (S.rowA n).Exact :=
  tateLES_exact_at_A S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA''
    S.hi S.hj S.hUN n hn

/-- **Exactness at `Θⁿ(G,A'')`** (`cf:tate-les-lc`(i)), for `n ≤ -1`.  Re-export
of `tateLES_exact_at_A''` against the bundled SES. -/
-- blueprint.tex cf:tate-les-lc (i) (exactness at Θⁿ(A''))
theorem exact_at_A'' (n : ℤ) (hn : n ≤ -1) : (S.rowA'' n hn).Exact :=
  tateLES_exact_at_A'' S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA''
    S.hi S.hj S.hUN n hn

end LevelCompactSES

variable {A' A A'' : Rep k G} (i : A' ⟶ A) (j : A ⟶ A'')
  (hij : i ≫ j = 0)
  (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
  (hmono : Function.Injective i.hom.toLinearMap)
  (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
  (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
  (h : UNSurjHyp A A'' j)

/-- **Five-lemma-ready form of the unbounded level-compact Tate LES**
(blueprint `\label{cf:tate-les-lc}`(ii), consumed by `dual:abstract`(i) Step 2).

Under the hypotheses of `cf:tate-les-lc`(i) plus `j` surjective — i.e. the short
exactness `(ShortComplex.mk i j hij).ShortExact` of `0 → A' → A → A''  → 0` —
there is a connecting family `δ n : Θⁿ(G,A'') ⟶ Θⁿ⁺¹(G,A')` (all `n : ℤ`) that

1. agrees with the negative-range boundary `tateδLES` for `n ≤ -1`, and
2. makes the Tate sequence exact **as `Function.Exact`** at every node:
   `Θⁿ(G,A)`, `Θⁿ(G,A'')`, `Θⁿ⁺¹(G,A')`.

This is the direct `Function.Exact` re-exposure of `tateLES_twoSided_unbounded`
(whose conclusion uses `ShortComplex.Exact`), the shape the compact-abelian five
lemma of `dual-4-4` consumes on the rows.  `Function.Exact` of the ModuleCat
coefficient maps is obtained from `ShortComplex.Exact` via
`ShortComplex.ShortExact.moduleCat_exact_iff_function_exact`. -/
-- blueprint.tex cf:tate-les-lc (ii) (five-lemma-ready Function.Exact rows + δ)
theorem tateLES_functionExact_rows
    (hSE : (ShortComplex.mk i j hij).ShortExact) :
    ∃ (δ : (n : ℤ) → (tateProfinite A'' n ⟶ tateProfinite A' (n + 1))),
      (∀ (n : ℤ) (hn : n ≤ -1),
          δ n = tateδLES A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn) ∧
      (∀ n : ℤ,
          Function.Exact (tateLESMapι A' A i n) (tateLESMapj A A'' j n)) ∧
      (∀ n : ℤ,
          Function.Exact (tateLESMapj A A'' j n) (δ n)) ∧
      (∀ n : ℤ,
          Function.Exact (δ n) (tateLESMapι A' A i (n + 1))) := by
  obtain ⟨δ, _hz1, _hz2, _hz3, hagree, hA_ex, hA''_ex, hA'_ex⟩ :=
    tateLES_twoSided_unbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE
  refine ⟨δ, hagree, ?_, ?_, ?_⟩
  · intro n
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hA_ex n)
  · intro n
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hA''_ex n)
  · intro n
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hA'_ex n)

/-!
## The vertical `θ`-maps of the five-lemma ladder (`dual-4-4-les-packaging-1-1`)

The five-lemma ladder of `dual:abstract`(i) Step 2 compares two horizontal rows
via three vertical `θ`-maps attached to a finitely generated `ℤ`-free
presentation `0 → R → F → A → 0`:

```
  Ĥⁱ(G,Hom(A,C)) ─θ(A)→ (Ĥ²⁻ⁱ(G,A) →ₜ+ ℚ/ℤ)     upper: Hom(-,C)-side Tate LES
       │θ(F)                  │ dual of A-side LES
  Ĥⁱ(G,Hom(F,C)) ─θ(F)→ (Ĥ²⁻ⁱ(G,F) →ₜ+ ℚ/ℤ)
       │θ(R)                  │
  Ĥⁱ(G,Hom(R,C)) ─θ(R)→ (Ĥ²⁻ⁱ(G,R) →ₜ+ ℚ/ℤ)
```

Each vertical is the continuous adjoint pairing map
`TateCohomology.thetaLeZeroCts M C fmC hCd i hi hlc eSrc`
(`CFT/Duality/TopologicalDual.lean`), landing in the topological dual
`TateDisc M (2-i) →ₜ+ ℚ/ℤ`.  The two outer verticals `θ(F)`, `θ(R)` are
**bijective** because `F, R` are `ℤ`-free — this is the free-branch corner fact
`TateCohomology.thetaLeZeroCts_bijective_free` (`dual-4-3-1`), consumed here as a
landed fact, not re-proved.

`ThetaResolutionVerticals` bundles the presentation `0 → R → F → A → 0` together
with, for each module `M ∈ {A, F, R}`, its level-compactness `hlcM` of
`Hom(M,C)`, its projection-compatible profinite incarnation `eSrcM` (`dual-1-3-2`)
and the incarnation cone-leg law `hSrcπM` — exactly the incarnation data required
by `thetaLeZeroCts` / `thetaLeZeroCts_bijective_free`.  The accessors
`thetaA`/`thetaF`/`thetaR` are the three verticals, and
`thetaF_bijective`/`thetaR_bijective` the two corner iso facts.

Every load-bearing hypothesis is carried exactly (SOURCE.md faithfulness): the
finiteness/freeness of `F, R`, the discreteness of all three modules, the short
exactness of the presentation, and the full incarnation data.  No hypothesis is
added, dropped, or weakened; the corner facts are definitional re-exports of
`thetaLeZeroCts_bijective_free`.
-/

section ThetaVerticals

open TateCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

open MonoidalCategory in
/-- **Concrete evaluation-cup pairing for a ladder column** at degrees `(i, 2-i)`,
`i ≤ 0` (`cupA`/`cupF`/`cupR` of the dual-4-4 verticals).

For any discrete corner module `M` (specialise to `A`, `F`, or `R`) the
`Hom(-,C)`-side first factor `homRep M C` sits in Tate degree `i ≤ 0`, so the
`p ≤ 0` wrapper `exists_isProfiniteEvalCupPairing` supplies the evaluation cup
`Ĥⁱ(G,Hom(M,C)) ⊗ Ĥ²⁻ⁱ(G,M) ⟶ Ĥ²(G,C)` satisfying `IsProfiniteEvalCupPairing`
for `evalPairing M C` at the degree pair `(i, 2-i)`.  This discharges the
`hcupA`/`hcupF`/`hcupR` hypotheses of `thetaFunctorialitySquare_iota` /
`thetaFunctorialitySquare_j`. -/
-- blueprint.tex dual:abstract (i) Step 2 (ladder-column eval cup at (i, 2-i);
-- prop:profinite-cup-compat)
theorem exists_evalCup_ladderColumn (M C : Rep ℤ G) (i : ℤ) (hi : i ≤ 0) :
    ∃ cup : tateProfinite (homRep M C) i ⊗ tateProfinite M (2 - i) ⟶
        tateProfinite C (i + (2 - i)),
      ContinuousCohomology.IsProfiniteEvalCupPairing (homRep M C) M C
        (evalPairing M C) i (2 - i) cup :=
  ContinuousCohomology.exists_isProfiniteEvalCupPairing (homRep M C) M C
    (evalPairing M C) i (2 - i) hi (by omega) (by omega)

/-- **The A-side ordinary positive-degree Tate LES of the presentation
`0 → R → F → A → 0`** (blueprint `dual:abstract`(i) Step 2, blueprint.tex
~8455-8469; the ordinary continuous-cohomology LES `foundations:les` of the
resolution, whose `ℚ/ℤ`-dual is the ladder's lower row).

For every `n ≥ 1` this exposes, as **usable `Function.Exact` rows**, the three
exactness nodes of the long exact continuous-cohomology sequence of the short
exact sequence `0 → R → F → A → 0` of discrete `G`-modules:

```
 Ĥⁿ(G,R) ─ρ→ Ĥⁿ(G,F) ─π→ Ĥⁿ(G,A) ─δ→ Ĥⁿ⁺¹(G,R) ─ρ→ Ĥⁿ⁺¹(G,F)
```

together with the integral positive-degree connecting family `δ n hn =
tateProfiniteδPosDisc …`.  Since the ladder uses degrees `2-i, 3-i ≥ 2` (`i ≤ 0`),
both the source degree `n` and the target degree `n+1` lie in this range.

**No level-compactness and no single trivializing `U₀` are needed** on the
A-side: at positive degree `tateProfinite M n = Hⁿ(G,M)` is the *continuous*
cohomology of the discrete module `M`, and its long exact sequence is exact
directly from the short exactness of the continuous-cochain complexes
(`ContinuousCohomology.mapShortComplex₁/₂/₃_exact`, which need only
`ShortExact` + `IsDiscrete`).  Carrying an `IsLevelCompact` hypothesis on `R/F/A`
would be *false* (a nonzero `ℤ`-free layer is countably infinite, hence carries
no compact Hausdorff group topology — RUN-4 refutation), and carrying a common
`U₀` would be a hypothesis the `foundations:les` route does not use.  Only the
load-bearing data are consumed: discreteness of the three modules and the
categorical short exactness `hSE` of the presentation.  The resulting rows are
`sorry`-free (they do not touch the `dual-4-3-1` θ-corner machinery). -/
-- blueprint.tex dual:abstract (i) Step 2 / foundations:les (A-side ordinary positive-degree LES)
theorem aSidePositiveTateLES_functionExact_rows (A F R : Rep ℤ G)
    (ρ : R ⟶ F) (π : F ⟶ A) (hρπ : ρ ≫ π = 0)
    (hSE : (ShortComplex.mk ρ π hρπ).ShortExact)
    (hRd : IsDiscrete R) (hFd : IsDiscrete F) (hAd : IsDiscrete A) :
    ∃ δ : (n : ℤ) → 1 ≤ n → (tateProfinite A n ⟶ tateProfinite R (n + 1)),
      (∀ (n : ℤ) (hn : 1 ≤ n),
          δ n hn = tateProfiniteδPosDisc (ShortComplex.mk ρ π hρπ) hSE hRd hFd hAd n hn) ∧
      (∀ (n : ℤ), 1 ≤ n →
          Function.Exact (tateProfiniteMap R F ρ n) (tateProfiniteMap F A π n)) ∧
      (∀ (n : ℤ) (hn : 1 ≤ n),
          Function.Exact (tateProfiniteMap F A π n) (δ n hn)) ∧
      (∀ (n : ℤ) (hn : 1 ≤ n),
          Function.Exact (δ n hn) (tateProfiniteMap R F ρ (n + 1))) := by
  refine ⟨fun n hn => tateProfiniteδPosDisc (ShortComplex.mk ρ π hρπ) hSE hRd hFd hAd n hn,
    fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro n hn
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (tateProfiniteLES_exact₂_pos_general (ShortComplex.mk ρ π hρπ) hSE hRd hFd hAd n hn)
  · intro n hn
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (tateProfiniteLES_exact₃_pos_general (ShortComplex.mk ρ π hρπ) hSE hRd hFd hAd n hn)
  · intro n hn
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (tateProfiniteLES_exact₁_pos_general (ShortComplex.mk ρ π hρπ) hSE hRd hFd hAd n hn)

/-- **The Pontryagin-dual (lower/target) row of the dual-4-4 five-lemma ladder**
(blueprint `dual:abstract`(i) Step 2, blueprint.tex ~8455-8469; the displayed
ladder's lower `ℚ/ℤ`-dual row).

Applying the exact contravariant `ℚ/ℤ`-dual functor `tateDual` (`dual-4-4-les-
packaging-1-1-2`, `CFT/Duality/DualExactRow.lean`) to the A-side ordinary
positive-degree Tate LES of `0 → R → F → A → 0`
(`aSidePositiveTateLES_functionExact_rows`, `dual-4-4-les-packaging-1-1-1`)
reverses every arrow and produces, over the topological dual objects
`TateDisc M j →ₜ+ QModZd` (`M ∈ {A, F, R}`, `j = 2-i, 3-i ≥ 2`) that the landed
vertical `θ`-maps `ThetaResolutionVerticals.thetaA/thetaF/thetaR` land in, the
**exact lower row**

```
 D(R^{n+1}) ← D(A^{n}) ← D(F^{n}) ← D(R^{n})              (D(-) = - →ₜ+ ℚ/ℤ)
```

i.e. the reversed dual of `R^n → F^n → A^n →ᵟ R^{n+1} → F^{n+1}`.  For each
`n ≥ 1` (the ladder uses `n = 2-i ≥ 2`, `n+1 = 3-i`) it exposes, as usable
`Function.Exact` rows, the three exactness nodes of the dual row, in the arrow-
reversed shape of `aSidePositiveTateLES_functionExact_rows`:

* dual at `D(F^n)`  : `Exact (tateDual π*ₙ) (tateDual ρ*ₙ)`;
* dual at `D(A^n)`  : `Exact (tateDual δₙ) (tateDual π*ₙ)`;
* dual at `D(R^{n+1})` : `Exact (tateDual ρ*ₙ₊₁) (tateDual δₙ)`.

The connecting family `δ` is the *same* A-side connecting family
`tateProfiniteδPosDisc` (its first-conjunct agreement is re-exported), so the
naturality-square child `dual-4-4-les-packaging-1-2` and the `dual-4-4` five
lemma can compare upper and lower rows rung-by-rung.  Exactness of each node is
`tateDual_exact` applied to the corresponding A-side node; no hypothesis is
added, dropped, or weakened (SOURCE.md faithfulness): only the categorical short
exactness `hSE` of the presentation and discreteness of `A, F, R` are consumed,
and the residual `sorryAx` (if any) traces only through the still-open A-side
chain leaves those rows wrap. -/
-- blueprint.tex dual:abstract (i) Step 2 (ℚ/ℤ-dual lower row of the five-lemma ladder)
theorem aSidePositiveTateLES_dual_functionExact_rows (A F R : Rep ℤ G)
    (ρ : R ⟶ F) (π : F ⟶ A) (hρπ : ρ ≫ π = 0)
    (hSE : (ShortComplex.mk ρ π hρπ).ShortExact)
    (hRd : IsDiscrete R) (hFd : IsDiscrete F) (hAd : IsDiscrete A) :
    ∃ δ : (n : ℤ) → 1 ≤ n → (tateProfinite A n ⟶ tateProfinite R (n + 1)),
      (∀ (n : ℤ) (hn : 1 ≤ n),
          δ n hn = tateProfiniteδPosDisc (ShortComplex.mk ρ π hρπ) hSE hRd hFd hAd n hn) ∧
      (∀ (n : ℤ), 1 ≤ n →
          Function.Exact
            (tateDual (M := F) (M' := A) (j := n) (j' := n)
              (tateProfiniteMap F A π n).hom.toAddMonoidHom)
            (tateDual (M := R) (M' := F) (j := n) (j' := n)
              (tateProfiniteMap R F ρ n).hom.toAddMonoidHom)) ∧
      (∀ (n : ℤ) (hn : 1 ≤ n),
          Function.Exact
            (tateDual (M := A) (M' := R) (j := n) (j' := n + 1)
              ((fun h => tateProfiniteδPosDisc (ShortComplex.mk ρ π hρπ)
                hSE hRd hFd hAd n h) hn).hom.toAddMonoidHom)
            (tateDual (M := F) (M' := A) (j := n) (j' := n)
              (tateProfiniteMap F A π n).hom.toAddMonoidHom)) ∧
      (∀ (n : ℤ) (hn : 1 ≤ n),
          Function.Exact
            (tateDual (M := R) (M' := F) (j := n + 1) (j' := n + 1)
              (tateProfiniteMap R F ρ (n + 1)).hom.toAddMonoidHom)
            (tateDual (M := A) (M' := R) (j := n) (j' := n + 1)
              ((fun h => tateProfiniteδPosDisc (ShortComplex.mk ρ π hρπ)
                hSE hRd hFd hAd n h) hn).hom.toAddMonoidHom)) := by
  obtain ⟨δ, hagree, hF, hA, hR⟩ :=
    aSidePositiveTateLES_functionExact_rows A F R ρ π hρπ hSE hRd hFd hAd
  refine ⟨fun n hn => tateProfiniteδPosDisc (ShortComplex.mk ρ π hρπ)
      hSE hRd hFd hAd n hn, fun _ _ => rfl, ?_, ?_, ?_⟩
  · -- dual at `D(F^n)` : reverse of the A-side exactness at `F^n`
    intro n hn
    exact tateDual_exact _ _ (hF n hn)
  · -- dual at `D(A^n)` : reverse of the A-side exactness at `A^n`
    intro n hn
    have hEx : Function.Exact (tateProfiniteMap F A π n) (δ n hn) := hA n hn
    rw [hagree n hn] at hEx
    exact tateDual_exact _ _ hEx
  · -- dual at `D(R^{n+1})` : reverse of the A-side exactness at `R^{n+1}`
    intro n hn
    have hEx : Function.Exact (δ n hn) (tateProfiniteMap R F ρ (n + 1)) := hR n hn
    rw [hagree n hn] at hEx
    exact tateDual_exact _ _ hEx

/-- **Vertical `θ`-maps of the dual-4-4 five-lemma ladder** for a finitely
generated `ℤ`-free presentation `0 → R → F → A → 0` of the discrete module `A`,
at degree `i ≤ 0` against the level-compact formation module `C`.

The three modules `A F R` and their finiteness/freeness are structure
*parameters* (as in `LevelCompactSES`), so the incarnation-data field types
resolve their `Module.Finite`/`Module.Free` instances cleanly.  The structure
bundles the presentation `0 → R → F → A → 0` together with, per module
`M ∈ {A, F, R}`, the level-compactness `hlcM : IsLevelCompact (homRep M C)` and
the incarnation data (`eSrcM`, `hSrcπM`) that `thetaLeZeroCts` consumes.  `F`
and `R` are `ℤ`-free so their verticals are isomorphisms
(`thetaLeZeroCts_bijective_free`, `dual-4-3-1`). -/
-- blueprint.tex dual:abstract (i) Step 2 (the three vertical θ-maps of the ladder, free resolution)
structure ThetaResolutionVerticals (C : Rep ℤ G) (fmC : FormationModule C)
    (hCd : IsDiscrete C) (i : ℤ) (hi : i ≤ 0)
    (A F R : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Finite ℤ F] [Module.Free ℤ F]
    [Module.Finite ℤ R] [Module.Free ℤ R] where
  /-- `A` is a discrete `G`-module. -/
  hAd : IsDiscrete A
  /-- `F` is a discrete `G`-module. -/
  hFd : IsDiscrete F
  /-- `R` is a discrete `G`-module. -/
  hRd : IsDiscrete R
  /-- The inclusion `R → F`. -/
  ρ : R ⟶ F
  /-- The projection `F → A`. -/
  π : F ⟶ A
  /-- The composite `ρ ≫ π` is zero. -/
  hρπ : ρ ≫ π = 0
  /-- The presentation `0 → R → F → A → 0` is short exact (categorical form,
  matching `tateLES_functionExact_rows`; avoids the `ℤ`-module ambiguity of the
  underlying-`toLinearMap` phrasing). -/
  hSE : (ShortComplex.mk ρ π hρπ).ShortExact
  /-- `Hom(A,C)` is level-compact. -/
  hlcA : IsLevelCompact (homRep A C)
  /-- `Hom(F,C)` is level-compact. -/
  hlcF : IsLevelCompact (homRep F C)
  /-- `Hom(R,C)` is level-compact. -/
  hlcR : IsLevelCompact (homRep R C)
  /-- Projection-compatible profinite incarnation of the `A`-corner source. -/
  eSrcA : Additive ↥(homRepProfiniteGrp A C hlcA i hi) ≃+ ↥(tateProfinite (homRep A C) i)
  /-- Cone-leg law of `eSrcA`. -/
  hSrcπA : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp A C hlcA i hi)),
      (tateProfiniteπ (homRep A C) i hi U) (eSrcA (Additive.ofMul a))
        = limit.π (homRepProfiniteGrpDiagram A C hlcA i hi) U a
  /-- Projection-compatible profinite incarnation of the `F`-corner source. -/
  eSrcF : Additive ↥(homRepProfiniteGrp F C hlcF i hi) ≃+ ↥(tateProfinite (homRep F C) i)
  /-- Cone-leg law of `eSrcF`. -/
  hSrcπF : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp F C hlcF i hi)),
      (tateProfiniteπ (homRep F C) i hi U) (eSrcF (Additive.ofMul a))
        = limit.π (homRepProfiniteGrpDiagram F C hlcF i hi) U a
  /-- Projection-compatible profinite incarnation of the `R`-corner source. -/
  eSrcR : Additive ↥(homRepProfiniteGrp R C hlcR i hi) ≃+ ↥(tateProfinite (homRep R C) i)
  /-- Cone-leg law of `eSrcR`. -/
  hSrcπR : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp R C hlcR i hi)),
      (tateProfiniteπ (homRep R C) i hi U) (eSrcR (Additive.ofMul a))
        = limit.π (homRepProfiniteGrpDiagram R C hlcR i hi) U a

namespace ThetaResolutionVerticals

variable {C : Rep ℤ G} {fmC : FormationModule C} {hCd : IsDiscrete C}
  {i : ℤ} {hi : i ≤ 0} {A F R : Rep ℤ G} [Module.Finite ℤ A]
  [Module.Finite ℤ F] [Module.Free ℤ F] [Module.Finite ℤ R] [Module.Free ℤ R]
  (V : ThetaResolutionVerticals C fmC hCd i hi A F R)

/-- The vertical `θ(A) : Ĥⁱ(G,Hom(A,C)) → (Ĥ²⁻ⁱ(G,A) →ₜ+ ℚ/ℤ)`. -/
-- blueprint.tex dual:abstract (i) Step 2 (middle vertical θ(A))
@[implicit_reducible]
noncomputable def thetaA :
    Additive ↥(homRepProfiniteGrp A C V.hlcA i hi) → (TateDisc A (2 - i) →ₜ+ QModZd) :=
  thetaLeZeroCts A C fmC hCd i hi V.hlcA V.eSrcA

/-- The upper outer vertical `θ(F) : Ĥⁱ(G,Hom(F,C)) → (Ĥ²⁻ⁱ(G,F) →ₜ+ ℚ/ℤ)`. -/
-- blueprint.tex dual:abstract (i) Step 2 (outer vertical θ(F), ℤ-free)
@[implicit_reducible]
noncomputable def thetaF :
    Additive ↥(homRepProfiniteGrp F C V.hlcF i hi) → (TateDisc F (2 - i) →ₜ+ QModZd) :=
  thetaLeZeroCts F C fmC hCd i hi V.hlcF V.eSrcF

/-- The lower outer vertical `θ(R) : Ĥⁱ(G,Hom(R,C)) → (Ĥ²⁻ⁱ(G,R) →ₜ+ ℚ/ℤ)`. -/
-- blueprint.tex dual:abstract (i) Step 2 (outer vertical θ(R), ℤ-free)
@[implicit_reducible]
noncomputable def thetaR :
    Additive ↥(homRepProfiniteGrp R C V.hlcR i hi) → (TateDisc R (2 - i) →ₜ+ QModZd) :=
  thetaLeZeroCts R C fmC hCd i hi V.hlcR V.eSrcR

/-- **`θ(F)` is a topological iso** (`ℤ`-free corner, `dual-4-3-1`): re-export of
`thetaLeZeroCts_bijective_free`. -/
-- blueprint.tex dual:abstract (i) Step 2 (outer vertical θ(F) bijective;
-- cf:nakayama-tate-profinite)
theorem thetaF_bijective : Function.Bijective V.thetaF :=
  thetaLeZeroCts_bijective_free F C V.hFd fmC hCd i hi V.hlcF V.eSrcF V.hSrcπF

/-- **`θ(R)` is a topological iso** (`ℤ`-free corner, `dual-4-3-1`): re-export of
`thetaLeZeroCts_bijective_free`. -/
-- blueprint.tex dual:abstract (i) Step 2 (outer vertical θ(R) bijective;
-- cf:nakayama-tate-profinite)
theorem thetaR_bijective : Function.Bijective V.thetaR :=
  thetaLeZeroCts_bijective_free R C V.hRd fmC hCd i hi V.hlcR V.eSrcR V.hSrcπR

/-- **The A-side ordinary positive-degree Tate LES of the presentation
`0 → R → F → A → 0`** attached to a `ThetaResolutionVerticals` bundle: a thin
wrapper over the standalone `aSidePositiveTateLES_functionExact_rows` feeding the
structure's own presentation data `V.ρ / V.π / V.hρπ / V.hSE` and discreteness
`V.hRd / V.hFd / V.hAd`.  This is the form the assembly child
`dual-4-4-les-packaging-1-1-3` consumes alongside the vertical `θ`-maps
`thetaA / thetaF / thetaR`. -/
-- blueprint.tex dual:abstract (i) Step 2 / foundations:les (A-side LES, bundle form)
theorem aSideLES_functionExact_rows :
    ∃ δ : (n : ℤ) → 1 ≤ n → (tateProfinite A n ⟶ tateProfinite R (n + 1)),
      (∀ (n : ℤ) (hn : 1 ≤ n),
          δ n hn = tateProfiniteδPosDisc (ShortComplex.mk V.ρ V.π V.hρπ)
            V.hSE V.hRd V.hFd V.hAd n hn) ∧
      (∀ (n : ℤ), 1 ≤ n →
          Function.Exact (tateProfiniteMap R F V.ρ n) (tateProfiniteMap F A V.π n)) ∧
      (∀ (n : ℤ) (hn : 1 ≤ n),
          Function.Exact (tateProfiniteMap F A V.π n) (δ n hn)) ∧
      (∀ (n : ℤ) (hn : 1 ≤ n),
          Function.Exact (δ n hn) (tateProfiniteMap R F V.ρ (n + 1))) :=
  aSidePositiveTateLES_functionExact_rows A F R V.ρ V.π V.hρπ V.hSE V.hRd V.hFd V.hAd

/-- **The Pontryagin-dual (lower/target) row of the five-lemma ladder** attached
to a `ThetaResolutionVerticals` bundle: a thin wrapper over the standalone
`aSidePositiveTateLES_dual_functionExact_rows` feeding the structure's own
presentation data `V.ρ / V.π / V.hρπ / V.hSE` and discreteness `V.hRd / V.hFd /
V.hAd`.  The exact `ℚ/ℤ`-dual row lives over the topological dual objects
`TateDisc M j →ₜ+ QModZd` that the verticals `thetaA / thetaF / thetaR` land in, so
the naturality-square child `dual-4-4-les-packaging-1-2` and the `dual-4-4` five
lemma consume the two rows rung-by-rung. -/
-- blueprint.tex dual:abstract (i) Step 2 (ℚ/ℤ-dual lower row, bundle form)
theorem dualLowerRow_functionExact_rows :
    ∃ δ : (n : ℤ) → 1 ≤ n → (tateProfinite A n ⟶ tateProfinite R (n + 1)),
      (∀ (n : ℤ) (hn : 1 ≤ n),
          δ n hn = tateProfiniteδPosDisc (ShortComplex.mk V.ρ V.π V.hρπ)
            V.hSE V.hRd V.hFd V.hAd n hn) ∧
      (∀ (n : ℤ), 1 ≤ n →
          Function.Exact
            (tateDual (M := F) (M' := A) (j := n) (j' := n)
              (tateProfiniteMap F A V.π n).hom.toAddMonoidHom)
            (tateDual (M := R) (M' := F) (j := n) (j' := n)
              (tateProfiniteMap R F V.ρ n).hom.toAddMonoidHom)) ∧
      (∀ (n : ℤ) (hn : 1 ≤ n),
          Function.Exact
            (tateDual (M := A) (M' := R) (j := n) (j' := n + 1)
              ((fun h => tateProfiniteδPosDisc (ShortComplex.mk V.ρ V.π V.hρπ)
                V.hSE V.hRd V.hFd V.hAd n h) hn).hom.toAddMonoidHom)
            (tateDual (M := F) (M' := A) (j := n) (j' := n)
              (tateProfiniteMap F A V.π n).hom.toAddMonoidHom)) ∧
      (∀ (n : ℤ) (hn : 1 ≤ n),
          Function.Exact
            (tateDual (M := R) (M' := F) (j := n + 1) (j' := n + 1)
              (tateProfiniteMap R F V.ρ (n + 1)).hom.toAddMonoidHom)
            (tateDual (M := A) (M' := R) (j := n) (j' := n + 1)
              ((fun h => tateProfiniteδPosDisc (ShortComplex.mk V.ρ V.π V.hρπ)
                V.hSE V.hRd V.hFd V.hAd n h) hn).hom.toAddMonoidHom)) :=
  aSidePositiveTateLES_dual_functionExact_rows A F R V.ρ V.π V.hρπ V.hSE
    V.hRd V.hFd V.hAd

open MonoidalCategory in
open scoped TensorProduct in
/-- **ι-rung functoriality square of the dual-4-4 five-lemma ladder**
(blueprint `dual:abstract`(i) Step 2 / `prop:profinite-cup-compat`(ii); the
non-connecting rung between the `A`- and `F`-corners).

The middle vertical `θ(A)` and the upper outer vertical `θ(F)` intertwine the
`Hom(-,C)`-side inflation map `(Hom π)_* = tateProfiniteMap … ((pre π).app C)`
(= the map `(dualSC SA C).f` of the upper Tate-LES row, read through the source
incarnations `eSrcA`/`eSrcF`) with the `ℚ/ℤ`-dual `tateDual((π)_*)` of the lower
A-side row map `(π)_* = tateProfiniteMap F A π (2-i)`:

    θ(F) ∘ (Hom π)_*  =  tateDual((π)_*) ∘ θ(A).

The content is cup functoriality of the profinite evaluation pairing along `π`
(`profiniteEvalCup_functoriality`), reduced to a cup identity in `H²(G,C)` via the
whole-group bridge `thetaLeZeroCts_eq_invG_cup` (`dual-4-4-les-packaging-1-2-1`).
The eval cups of `A` and `F` at `(i, 2-i)` are carried as hypotheses exactly as in
`prop:profinite-cup-compat` / the linchpin (SOURCE.md faithfulness; no weakening;
this is the ordinary functoriality sign, NOT the δ-square of the sibling). -/
-- blueprint.tex dual:abstract (i) Step 2 (ι-rung functoriality square; prop:profinite-cup-compat)
theorem thetaFunctorialitySquare_iota
    (cupA : tateProfinite (homRep A C) i ⊗ tateProfinite A (2 - i) ⟶
        tateProfinite C (i + (2 - i)))
    (cupF : tateProfinite (homRep F C) i ⊗ tateProfinite F (2 - i) ⟶
        tateProfinite C (i + (2 - i)))
    (hcupA : ContinuousCohomology.IsProfiniteEvalCupPairing (homRep A C) A C
        (evalPairing A C) i (2 - i) cupA)
    (hcupF : ContinuousCohomology.IsProfiniteEvalCupPairing (homRep F C) F C
        (evalPairing F C) i (2 - i) cupF) :
    (fun x => V.thetaF (V.eSrcF.symm
        ((tateProfiniteMap (homRep A C) (homRep F C) ((MonoidalClosed.pre V.π).app C) i).hom
          (V.eSrcA x))))
      = fun x => tateDual (M := F) (M' := A) (j := 2 - i) (j' := 2 - i)
          (tateProfiniteMap F A V.π (2 - i)).hom.toAddMonoidHom (V.thetaA x) := by
  have hm : (1 : ℤ) ≤ 2 - i := by omega
  have hq : (1 : ℤ) ≤ i + (2 - i) := by omega
  have hdeg : tateProfinite C (i + (2 - i)) = tateProfinite C 2 := by
    rw [show i + (2 - i) = 2 from by ring]
  funext x
  refine ContinuousAddMonoidHom.ext (fun y' => ?_)
  rw [tateDual_apply]
  apply QModZd.equiv.injective
  simp only [thetaF, thetaA]
  rw [thetaLeZeroCts_eq_invG_cup F C fmC hCd i hi V.hlcF V.eSrcF cupF hcupF hdeg,
      thetaLeZeroCts_eq_invG_cup A C fmC hCd i hi V.hlcA V.eSrcA cupA hcupA hdeg,
      AddEquiv.apply_symm_apply]
  have hcore := TateCohomology.profiniteEvalCup_functoriality (X := F) (Y := A) C V.π
    i (2 - i) hi hm hq cupF cupA (hcupF.1 hi hm hq) (hcupA.1 hi hm hq)
  have hcupeq := congrArg (fun t => ModuleCat.Hom.hom t
      (V.eSrcA x ⊗ₜ[ℤ] TateDisc.equiv F (2 - i) y')) hcore
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply, TateDisc.equiv_apply] at hcupeq
  simp only [TateDisc.equiv_apply, ModuleCat.comp_apply, LinearMap.toAddMonoidHom_coe]
  rw [← hcupeq]

open MonoidalCategory in
open scoped TensorProduct in
/-- **j-rung functoriality square of the dual-4-4 five-lemma ladder**
(blueprint `dual:abstract`(i) Step 2 / `prop:profinite-cup-compat`(ii); the
non-connecting rung between the `F`- and `R`-corners).

The upper outer vertical `θ(F)` and the lower outer vertical `θ(R)` intertwine the
`Hom(-,C)`-side inflation map `(Hom ρ)_* = tateProfiniteMap … ((pre ρ).app C)`
(= the map `(dualSC SA C).g` of the upper Tate-LES row, read through the source
incarnations `eSrcF`/`eSrcR`) with the `ℚ/ℤ`-dual `tateDual((ρ)_*)` of the lower
A-side row map `(ρ)_* = tateProfiniteMap R F ρ (2-i)`:

    θ(R) ∘ (Hom ρ)_*  =  tateDual((ρ)_*) ∘ θ(F).

Same content as the ι-rung, now for `h = ρ` (cup functoriality of the evaluation
pairing, reduced via the whole-group bridge); the eval cups of `F` and `R` at
`(i, 2-i)` are carried as hypotheses exactly (SOURCE.md faithfulness). -/
-- blueprint.tex dual:abstract (i) Step 2 (j-rung functoriality square; prop:profinite-cup-compat)
theorem thetaFunctorialitySquare_j
    (cupF : tateProfinite (homRep F C) i ⊗ tateProfinite F (2 - i) ⟶
        tateProfinite C (i + (2 - i)))
    (cupR : tateProfinite (homRep R C) i ⊗ tateProfinite R (2 - i) ⟶
        tateProfinite C (i + (2 - i)))
    (hcupF : ContinuousCohomology.IsProfiniteEvalCupPairing (homRep F C) F C
        (evalPairing F C) i (2 - i) cupF)
    (hcupR : ContinuousCohomology.IsProfiniteEvalCupPairing (homRep R C) R C
        (evalPairing R C) i (2 - i) cupR) :
    (fun x => V.thetaR (V.eSrcR.symm
        ((tateProfiniteMap (homRep F C) (homRep R C) ((MonoidalClosed.pre V.ρ).app C) i).hom
          (V.eSrcF x))))
      = fun x => tateDual (M := R) (M' := F) (j := 2 - i) (j' := 2 - i)
          (tateProfiniteMap R F V.ρ (2 - i)).hom.toAddMonoidHom (V.thetaF x) := by
  have hm : (1 : ℤ) ≤ 2 - i := by omega
  have hq : (1 : ℤ) ≤ i + (2 - i) := by omega
  have hdeg : tateProfinite C (i + (2 - i)) = tateProfinite C 2 := by
    rw [show i + (2 - i) = 2 from by ring]
  funext x
  refine ContinuousAddMonoidHom.ext (fun y' => ?_)
  rw [tateDual_apply]
  apply QModZd.equiv.injective
  simp only [thetaR, thetaF]
  rw [thetaLeZeroCts_eq_invG_cup R C fmC hCd i hi V.hlcR V.eSrcR cupR hcupR hdeg,
      thetaLeZeroCts_eq_invG_cup F C fmC hCd i hi V.hlcF V.eSrcF cupF hcupF hdeg,
      AddEquiv.apply_symm_apply]
  have hcore := TateCohomology.profiniteEvalCup_functoriality (X := R) (Y := F) C V.ρ
    i (2 - i) hi hm hq cupR cupF (hcupR.1 hi hm hq) (hcupF.1 hi hm hq)
  have hcupeq := congrArg (fun t => ModuleCat.Hom.hom t
      (V.eSrcF x ⊗ₜ[ℤ] TateDisc.equiv R (2 - i) y')) hcore
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply, TateDisc.equiv_apply] at hcupeq
  simp only [TateDisc.equiv_apply, ModuleCat.comp_apply, LinearMap.toAddMonoidHom_coe]
  rw [← hcupeq]

end ThetaResolutionVerticals

end ThetaVerticals

/-!
## The five-lemma-consumable ladder package (`dual-4-4-les-packaging-1-2-4`)

The final assembly deliverable: the **field bundle the compact-abelian five lemma
of `dual-4-4` consumes directly**.  Blueprint `dual:abstract`(i) Step 2
(blueprint.tex ~8455-8483) runs the five lemma on the displayed ladder

```
 Theta^{i-1}(F~) -> Theta^{i-1}(R~) -> Theta^i(A~) -> Theta^i(F~) -> Theta^i(R~)
    |theta(F)      |theta(R)      |theta(A)    |theta(F)     |theta(R)
 D(...) -> D(...) -> D(...) -> D(...) -> D(...)
```

whose four **outer** verticals `theta(F,i-1)`, `theta(R,i-1)`, `theta(F,i)`,
`theta(R,i)` are topological isomorphisms (`ZZ`-free corners,
`thetaLeZeroCts_bijective_free`, `dual-4-3-1`) and whose four squares commute (the
two `Hom(-,C)`-side rungs by `prop:profinite-cup-compat`, the delta-rung by
`(v'-alpha)`).  The middle vertical `theta(A,i)` is then a bijection --- this is
exactly `thetaLeZeroCts_bijective` (`dual-4-4`).

`FiveLemmaLadder` bundles precisely this data --- the two exact rows (as
`Function.Exact` at the three inner nodes each), the five vertical maps, the four
commuting squares, and the bijectivity of the four outer verticals --- into a
single `Prop`-valued term, and `FiveLemmaLadder.middle_bijective` is the five-lemma
conclusion the consumer applies.

The upper row is a `LevelCompactSES`/`tateLES_functionExact_rows` instance of
`groupCohomology.dualSC SA C`; the lower row the landed
`aSidePositiveTateLES_dual_functionExact_rows`
(`dualLowerRow_functionExact_rows`); the verticals `thetaA/thetaF/thetaR`
(`thetaF/thetaR` bijective by `thetaF_bijective/thetaR_bijective`, read through the
incarnation equivs `eSrc`); the four squares the landed
`thetaFunctorialitySquare_iota/_j` (`dual-4-4-les-packaging-1-2-2`, instantiated
at the two ladder degrees) and `thetaDeltaLadderRung`
(`dual-4-4-les-packaging-1-2-3`).  `dual-4-4` supplies these concrete maps as the
fields of `FiveLemmaLadder` and reads off `thetaLeZeroCts A C ... bijective` by
`middle_bijective` --- a **direct application** (this task does not discharge that
`sorry`; it makes it one).

The package carries the ladder data faithfully: nothing is weakened or added; the
outer-vertical bijectivity is exactly `thetaF_bijective/thetaR_bijective` and the
squares are exactly the landed rung identities.  `middle_bijective` is the honest
five lemma (a machine-checked diagram chase over additive groups); Mathlib
provides only the *short* five lemma
(`AddMonoidHom.exact_iff_of_surjective_of_bijective_of_injective`), so the full
five-term conclusion is proved here.
-/

section FiveLemma

variable {U₁ U₂ U₃ U₄ U₅ L₁ L₂ L₃ L₄ L₅ : Type*}
  [AddCommGroup U₁] [AddCommGroup U₂] [AddCommGroup U₃] [AddCommGroup U₄] [AddCommGroup U₅]
  [AddCommGroup L₁] [AddCommGroup L₂] [AddCommGroup L₃] [AddCommGroup L₄] [AddCommGroup L₅]
  {f₁ : U₁ →+ U₂} {f₂ : U₂ →+ U₃} {f₃ : U₃ →+ U₄} {f₄ : U₄ →+ U₅}
  {g₁ : L₁ →+ L₂} {g₂ : L₂ →+ L₃} {g₃ : L₃ →+ L₄} {g₄ : L₄ →+ L₅}
  {θ₁ : U₁ →+ L₁} {θ₂ : U₂ →+ L₂} {θ₃ : U₃ →+ L₃} {θ₄ : U₄ →+ L₄} {θ₅ : U₅ →+ L₅}

/-- **Five-term ladder package** consumed by the `dual-4-4` five lemma
(`dual:abstract`(i) Step 2).  Bundles two exact five-term rows of additive groups,
five vertical maps, the four commuting squares, and bijectivity of the four
**outer** verticals --- exactly the `Function.Exact` + `CommSq` field bundle the
compact-abelian five lemma consumes.  `middle_bijective` concludes the middle
vertical `θ₃` is a bijection. -/
-- blueprint.tex dual:abstract (i) Step 2 (the five-lemma ladder package)
structure FiveLemmaLadder
    (f₁ : U₁ →+ U₂) (f₂ : U₂ →+ U₃) (f₃ : U₃ →+ U₄) (f₄ : U₄ →+ U₅)
    (g₁ : L₁ →+ L₂) (g₂ : L₂ →+ L₃) (g₃ : L₃ →+ L₄) (g₄ : L₄ →+ L₅)
    (θ₁ : U₁ →+ L₁) (θ₂ : U₂ →+ L₂) (θ₃ : U₃ →+ L₃) (θ₄ : U₄ →+ L₄) (θ₅ : U₅ →+ L₅) :
    Prop where
  /-- Upper row exact at the second node. -/
  exactU₂ : Function.Exact f₁ f₂
  /-- Upper row exact at the third (middle) node. -/
  exactU₃ : Function.Exact f₂ f₃
  /-- Upper row exact at the fourth node. -/
  exactU₄ : Function.Exact f₃ f₄
  /-- Lower row exact at the second node. -/
  exactL₂ : Function.Exact g₁ g₂
  /-- Lower row exact at the third (middle) node. -/
  exactL₃ : Function.Exact g₂ g₃
  /-- Lower row exact at the fourth node. -/
  exactL₄ : Function.Exact g₃ g₄
  /-- First square commutes. -/
  sq₁ : ∀ x, g₁ (θ₁ x) = θ₂ (f₁ x)
  /-- Second square commutes. -/
  sq₂ : ∀ x, g₂ (θ₂ x) = θ₃ (f₂ x)
  /-- Third square commutes. -/
  sq₃ : ∀ x, g₃ (θ₃ x) = θ₄ (f₃ x)
  /-- Fourth square commutes. -/
  sq₄ : ∀ x, g₄ (θ₄ x) = θ₅ (f₄ x)
  /-- First outer vertical bijective. -/
  bij₁ : Function.Bijective θ₁
  /-- Second outer vertical bijective. -/
  bij₂ : Function.Bijective θ₂
  /-- Fourth outer vertical bijective. -/
  bij₄ : Function.Bijective θ₄
  /-- Fifth outer vertical bijective. -/
  bij₅ : Function.Bijective θ₅

namespace FiveLemmaLadder

variable (P : FiveLemmaLadder f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ θ₁ θ₂ θ₃ θ₄ θ₅)

include P

/-- **Middle vertical injective** (the mono half of the five lemma). -/
theorem middle_injective : Function.Injective θ₃ := by
  rw [injective_iff_map_eq_zero]
  intro a3 ha3
  have h1 : θ₄ (f₃ a3) = 0 := by rw [← P.sq₃ a3, ha3, map_zero]
  have h2 : f₃ a3 = 0 := P.bij₄.1 (by rw [h1, map_zero])
  obtain ⟨a2, ha2⟩ := (P.exactU₃ a3).mp h2
  have h3 : g₂ (θ₂ a2) = 0 := by rw [P.sq₂ a2, ha2, ha3]
  obtain ⟨b1, hb1⟩ := (P.exactL₂ (θ₂ a2)).mp h3
  obtain ⟨a1, ha1⟩ := P.bij₁.2 b1
  have h4 : θ₂ (f₁ a1) = θ₂ a2 := by rw [← P.sq₁ a1, ha1, hb1]
  have h5 : f₁ a1 = a2 := P.bij₂.1 h4
  rw [← ha2, ← h5]
  exact P.exactU₂.apply_apply_eq_zero a1

/-- **Middle vertical surjective** (the epi half of the five lemma). -/
theorem middle_surjective : Function.Surjective θ₃ := by
  intro b3
  obtain ⟨a4, ha4⟩ := P.bij₄.2 (g₃ b3)
  have h1 : θ₅ (f₄ a4) = 0 := by
    rw [← P.sq₄ a4, ha4]; exact P.exactL₄.apply_apply_eq_zero b3
  have h2 : f₄ a4 = 0 := P.bij₅.1 (by rw [h1, map_zero])
  obtain ⟨a3, ha3⟩ := (P.exactU₄ a4).mp h2
  have h3 : g₃ (θ₃ a3) = g₃ b3 := by rw [P.sq₃ a3, ha3, ha4]
  have h4 : g₃ (b3 - θ₃ a3) = 0 := by rw [map_sub, h3, sub_self]
  obtain ⟨b2, hb2⟩ := (P.exactL₃ (b3 - θ₃ a3)).mp h4
  obtain ⟨a2, ha2⟩ := P.bij₂.2 b2
  have h5 : θ₃ (f₂ a2) = b3 - θ₃ a3 := by rw [← P.sq₂ a2, ha2, hb2]
  refine ⟨a3 + f₂ a2, ?_⟩
  rw [map_add, h5]; abel

/-- **The five lemma**: the middle vertical of a `FiveLemmaLadder` is a
bijection.  This is the exact conclusion `dual-4-4`'s five-lemma application reads
off to obtain `thetaLeZeroCts A C ... bijective` for the middle module of the
resolution. -/
-- blueprint.tex dual:abstract (i) Step 2 (five lemma conclusion: middle vertical iso)
theorem middle_bijective : Function.Bijective θ₃ :=
  ⟨P.middle_injective, P.middle_surjective⟩

end FiveLemmaLadder

end FiveLemma

end ClassFieldTheory
