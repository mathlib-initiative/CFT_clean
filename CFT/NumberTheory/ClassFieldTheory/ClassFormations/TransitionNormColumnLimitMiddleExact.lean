/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESLimitExactNormSideExact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TransitionNormColumn


/-!
# Q1(c1) engine (middle-exactness half): the `hUN`/`hdiv`-free norm-limit
middle-exactness for the residual level-pair side

Task
`…-elbridge-2-1-1-2-3-1-1-1-1-1-steering-3-1-2-1-2-3-1` (Q1 piece (c), engine
half).  This module supplies the **middle-exactness** half of the residual
(`Γ = U/V`) norm-limit engine that the assembly half (c2,
`…-steering-3-1-2-1-2-3-2`) consumes to assemble the named connecting map
`δ : Ĥ⁻¹(Γ,(A'')^V) → Ĥ⁰(Γ,(A')^V)`.

## What is delivered here (and why it is `hUN`/`hdiv`-free)

The whole-group template `layerNormLimitMap_exact`
(`CFT/ClassFormations/TateLESLimitExactNormSideExact.lean`) proves
`ker(N(j)-limit) = range(N(i)-limit)` on `layerNormLimit`, but its stated
signature still carries a `hUN : UNSurjHyp A A'' j` hypothesis inherited from the
surjectivity sibling.  **That `hUN` is vestigial in the middle-exactness proof**:
the `⇒` direction is discharged entirely by the compact-fibre König core
`normImageFibre_nonempty` (needs only levelwise plain fixed-point exactness
`hmid`) + `exists_layerNormLimit_i_preimage_of_fibre_nonempty` (needs only the
`i`-continuity `hi`), and the `⇐` direction by the complex hypothesis
`i ≫ j = 0`.  Neither `UNSurjHyp` nor `LayerUniversalNormsDivisible` (`hdiv`) is
touched.

Because the Q1(c) parent forbids `hUN`/`hdiv`, the assembly half cannot invoke
`layerNormLimitMap_exact` directly (it would have to manufacture a forbidden
`UNSurjHyp`).  We therefore re-run the **same** König argument here with `hUN`
dropped, giving the genuinely `hUN`/`hdiv`-free middle-exactness

    `layerNormLimitMap A A'' j x = 0 ↔ ∃ y, layerNormLimitMap A' A i y = x`

whose `hmid` input, for the residual level-`V` fragment, is exactly
`fixedRepMap_exact A' A A'' i j hij hexact hmono`
(`CFT/ClassFormations/UniversalNormColumns.lean`, firewall-clean, `hdiv`-free,
already on `main` from Q1(b), and the middle-exactness underlying
`resQuotFragment_exact`).

Note on the index cone `{W ≤ V}`.  `layerNormLimit A` is the inverse limit over
the *whole* tower `(OpenNormalSubgroup G)ᵒᵈ`.  The residual cone
`{W : OpenNormalSubgroup G // W ≤ V}` is **initial** (cofinal for the inverse
limit) in that tower: for any level `U`, `W := U ⊓ V ≤ V` and `W ≤ U`.  Hence the
`{W ≤ V}`-cone limit is canonically the whole-tower limit `layerNormLimit A`, and
the middle-exactness proved here IS the residual `{W ≤ V}` middle-exactness.
(Packaging the cofinality identification as an explicit `≃`/level-`V` projection
is assembly-half work, tracked in c2.)

## Firewall (LOAD-BEARING)

Transitively clean of the seven forbidden negative-descent modules: this module
imports only `TateLESLimitExactNormSideExact` (whose module header certifies it
is transitively clean of `TateLESThreadSourceVanish`, `UNRelNegOneFibreCofinal`,
`NegOneNormImageProductDescent`, `NegOneUniversalNormDescentML`,
`NegOneNormPreimageASubStep2`, `NegOneNormKernelMLCore`,
`NegOneFibreNonemptyBelowBarrier`) and `TransitionNormColumn` (the Q1
columns/fragment, which imports only `UniversalNormColumns` +
`LayerUniversalNorms`).  Neither imports `UNSurjectivityColumnElementBridge`, so
no cycle is created.

-- blueprint.tex cf:flexibility (`ker(j-induced) = range(i-induced)` on the norm limits)
-- blueprint.tex cf:tate-les-lc(i) (residual `Γ = U/V` level-`V` fragment)
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

variable {A' A A'' : Rep.{u} k G} {i : A' ⟶ A} {j : A ⟶ A''}

/-- **The `hUN`/`hdiv`-free norm-limit middle-exactness** for the residual
level-pair side.  For a complex `A' →ⁱ A →ʲ A''` (`hij : i ≫ j = 0`) of
level-compact `G`-modules with the `i`-continuity datum `hi` and plain
levelwise fixed-point middle-exactness `hmid`, the kernel of the `j`-induced
norm-limit map equals the range of the `i`-induced one:

    `layerNormLimitMap A A'' j x = 0 ↔ ∃ y, layerNormLimitMap A' A i y = x`.

This is the faithful residual re-instantiation of `layerNormLimitMap_exact`
(`TateLESLimitExactNormSideExact.lean`) with its vestigial `UNSurjHyp`
hypothesis removed: the `⇒` half is the compact-fibre König argument
(`normImageFibre_nonempty` + `exists_layerNormLimit_i_preimage_of_fibre_nonempty`),
which consumes only `hmid` and `hi`; the `⇐` half is `hij`.  For the residual
`Γ = U/V` level-`V` fragment, `hmid` is
`fixedRepMap_exact A' A A'' i j hij hexact hmono` (the module middle-exactness
underlying `resQuotFragment_exact`). -/
-- blueprint.tex cf:flexibility (`ker(j-induced) = range(i-induced)`, `hUN`/`hdiv`-free)
theorem layerNormLimitMap_middleExact_of_fixedPointMid
    {hA' : IsLevelCompact A'} {hA : IsLevelCompact A}
    (hi : IsContinuousFixedMap hA' hA i) (hij : i ≫ j = 0)
    (hmid : ∀ U : OpenNormalSubgroup G,
      Function.Exact (fixedRepMap A' A i U.toSubgroup).hom
        (fixedRepMap A A'' j U.toSubgroup).hom)
    (x : layerNormLimit A) :
    layerNormLimitMap A A'' j x = 0 ↔
      ∃ y : layerNormLimit A', layerNormLimitMap A' A i y = x := by
  constructor
  · -- `⇒`: `N(j)` kills `x` levelwise, so each `x_U ∈ ker(N_U j) = range(N_U i)`
    -- (`hmid`); the compact-fibre König argument reassembles the preimages.
    intro h0
    have hlevel : ∀ U : OpenNormalSubgroup G,
        (fixedRepMap A A'' j U.toSubgroup).hom (normLimitForward A x U) = 0 := by
      intro U
      have hc := congrArg (fun z : layerNormLimit A'' => z.val (OrderDual.toDual U)) h0
      dsimp only at hc
      rw [layerNormLimitMap_coe] at hc
      simp only [ZeroMemClass.coe_zero, Pi.zero_apply] at hc
      exact hc
    obtain ⟨y, hy⟩ := exists_layerNormLimit_i_preimage_of_fibre_nonempty A' A i hi x
      (fun U => normImageFibre_nonempty A' A A'' i j hmid x hlevel U)
    refine ⟨y, ?_⟩
    apply Subtype.ext
    funext U
    rw [layerNormLimitMap_coe]
    exact hy U
  · -- `⇐`: if `x = N(i) y` then `N(j) x = N(i ≫ j) y = N(0) y = 0` (`hij`).
    rintro ⟨y, rfl⟩
    rw [← AddMonoidHom.comp_apply, ← layerNormLimitMap_comp, hij]
    apply Subtype.ext
    funext U
    rw [layerNormLimitMap_coe]
    apply Subtype.ext
    rw [fixedRepMap_val]
    simp [Rep.zero_hom, ZeroMemClass.coe_zero]

/-- **Residual level-`V` middle-exactness (packaged for the assembly half).**
Specialisation of `layerNormLimitMap_middleExact_of_fixedPointMid` whose `hmid`
input is supplied verbatim by the Q1(b) module middle-exactness
`fixedRepMap_exact` — the same firewall-clean, `hdiv`-free statement underlying
`resQuotFragment_exact`.  The hypotheses are exactly the data the residual
`Γ = U/V` left-exact fragment carries (`i ≫ j = 0`, module-level exactness
`hexact`, `i` mono `hmono`), plus the `i`-continuity datum `hi`.

The connecting-map assembly (c2) reads this off, through the cofinal
`{W ≤ V}`-cone identification of `layerNormLimit` and the level-`V` projection,
as the middle-exactness `ker(δ)`-side needed for
`δ : Ĥ⁻¹(Γ,(A'')^V) → Ĥ⁰(Γ,(A')^V)`. -/
-- blueprint.tex cf:tate-les-lc(i) (residual middle-exactness read off `fixedRepMap_exact`)
theorem resQuotNormLimit_middleExact
    {hA' : IsLevelCompact A'} {hA : IsLevelCompact A}
    (hi : IsContinuousFixedMap hA' hA i) (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (x : layerNormLimit A) :
    layerNormLimitMap A A'' j x = 0 ↔
      ∃ y : layerNormLimit A', layerNormLimitMap A' A i y = x :=
  layerNormLimitMap_middleExact_of_fixedPointMid hi hij
    (fun U => fixedRepMap_exact A' A A'' i j hij hexact hmono U) x

/-
**Residual right-exactness (R) — supplied directly by the whole-group engine.**

By the cofinality identification in the module header, the residual `{W ≤ V}`-cone
limit IS the whole-tower `layerNormLimit`, so the residual right-exactness
(surjectivity of `layerNormLimitMap A A'' j`) is *verbatim* the already-proven
whole-group surjectivity theorem `layerNormLimitMap_surjective`
(`CFT/ClassFormations/TateLESLimitExactNormSideExact.lean`), with the identical
signature `(hA' hA hA'' hi hj hUN) → Function.Surjective (layerNormLimitMap A A'' j)`.
A carried `hUN : UNSurjHyp A A'' j` is mandatory here — per the determination
`q1c-rightexact-surjhyp-discrepancy` (option (a)), an *unconditional* `hUN`-free
surjectivity of this map is REFUTED (blueprint `cf:tate-les-lc-surj`: the
level-compact surjectivity "is NOT derived from right-exactness of `U`-invariants,
which fails, and is NOT automatic"; see this task's Session-2 notes).

We deliberately do NOT introduce a `resQuotNormLimit_rightExact` alias: it would be
a verbatim clone of `layerNormLimitMap_surjective` (same signature, delegating
proof) with no residual specialisation, violating reuse-before-redefine /
single-source-of-truth.  The assembly half (c2) invokes `layerNormLimitMap_surjective`
directly, threading the caller-carried `hUN` and citing this cofinal identification.
Contrast `resQuotNormLimit_middleExact` above, which is genuinely distinct content:
it repackages the level-`V` fragment data `(hij, hexact, hmono)` into the middle-
exactness `hmid` via `fixedRepMap_exact`, and is moreover `hUN`/`hdiv`-free (which
`layerNormLimitMap_exact`, carrying a vestigial `hUN`, is not stated to be).

-- blueprint.tex cf:tate-les-lc(i) (residual right-exactness / level-compact surjectivity)
-- blueprint.tex cf:tate-les-lc-surj (surjectivity carried as an explicit assumption, not automatic)
-/

end ClassFieldTheory
