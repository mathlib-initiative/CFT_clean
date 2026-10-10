/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESUNNormQuotZeroInput

public import CFT.RepresentationTheory.Homological.ContCohomology.CompactTateLimitExact


/-!
# Part 9: the degree-`0` UN-norm-quotient `J`-limit short complex

Task `class-formations-6-2-2-2-2-2-1-3-3` (shared definition, consumed also by the
J-limit middle exactness `-3-2` and the final wiring `-3-4`).

This module assembles the degree-`0` **UN-norm-quotient** per-layer short complex
of `class-formations-6-2-2-2-2-2-1-3-1`/`-3-1-1`
(`F₁ →ᵅ F₂ →ᵝ F₃` over `J := (unNormImageSurjProperty A A'' j).FullSubcategory`,
`TateLESUNNormQuotZeroInput.lean`) into its cofiltered `J`-limit
`ShortComplex (ModuleCat k)`:

    `unNormQuotZeroLimitComplex`
      = varprojlim_V ( A'^G/N_{G/V}A'(V)
                        → A^G/N_{G/V}\UN_V(A)
                        → A''^G/N_{G/V}\UN_V(A'') )

with maps `limMap α` / `limMap β` and composite zero
(`limMap_comp_eq_zero'` on `unNormQuotα_comp_β_zero`).

This is the LEFT-hand side of the TRUE identification isomorphism
`tateLESQuotZeroLimitIsoUNNorm : unNormQuotZeroLimitComplex ≅
tateLESQuotZeroLimitComplex` (the `layerTateZero` `J`-limit complex,
`TateLESStatement.lean`): both `J`-limits keep the FULL numerator `A^G`, so both
middle limits equal `A^G/N_G A` (`cf:universal-norms-lc`,
`⋂_V range (unLayerNorm A V) = universalNorms A` — see
`TateLESUNNormQuotIntersection.lean`).  The term-level isomorphisms and the iso
assembly are deferred to `-3-3-1`/`-3-3-2`/`-3-3-3`.

-- blueprint.tex cf:tate-les-lc (i) (degree-0 UN-norm-quotient J-limit middle complex)
-- blueprint.tex cf:universal-norms-lc (`Θ⁰(G,A) ≅ A^G / N_G A`)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
  (hij : i ≫ j = 0)
  (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
  (hmono : Function.Injective i.hom.toLinearMap)

/-- **The degree-`0` UN-norm-quotient `J`-limit middle short complex.**  The
cofiltered `J`-limit of the per-layer UN-norm-quotient short complex
`F₁ →ᵅ F₂ →ᵝ F₃` (`TateLESUNNormQuotZeroInput.lean`), i.e.

    `varprojlim_V ( A'^G/N_{G/V}A'(V)
                    → A^G/N_{G/V}\UN_V(A)
                    → A''^G/N_{G/V}\UN_V(A'') )`,

with maps `limMap (unNormQuotα …)` / `limMap (unNormQuotβ …)` and composite zero
by `limMap_comp_eq_zero'` on `unNormQuotα_comp_β_zero`.

Unlike the refuted single-layer `layerTateZero` model, the UN-norm-quotient rows
are per-layer middle-exact (the finite-group Tate snake on
`0 → A'(V) → \UN_V(A) → \UN_V(A'') → 0`), so this complex's `J`-limit middle
exactness is a genuine compact cofiltered-limit engine call
(`unNormQuotZeroLimitExact`, `-3-2`), and it is identified with the correct-limit
`layerTateZero` `J`-limit complex `tateLESQuotZeroLimitComplex` via the TRUE iso
`tateLESQuotZeroLimitIsoUNNorm` (`-3-3`). -/
-- blueprint.tex cf:tate-les-lc (i) (degree-0 UN-norm-quotient J-limit middle short complex)
noncomputable def unNormQuotZeroLimitComplex : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk
    (limMap (unNormQuotα A' A A'' i j hij hexact hmono))
    (limMap (unNormQuotβ A A'' j))
    (ContinuousCohomology.limMap_comp_eq_zero' _ _
      (unNormQuotα_comp_β_zero A' A A'' i j hij hexact hmono))

end ClassFieldTheory
