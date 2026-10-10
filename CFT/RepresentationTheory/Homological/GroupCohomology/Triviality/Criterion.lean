/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.Basic

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.FreeResolution

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.PElementary

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.SubmoduleFree

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.Step1

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.HomVanish

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.IhomInvariants

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteDiscreteComparison

public import Mathlib.GroupTheory.Sylow

/-!
# Triviality: the Nakayama–Tate two-consecutive-degrees criterion

This module states blueprint `\label{triviality:two-degree}` (skeleton
"Part 4"), the technical heart of the triviality part:

> **Proposition (Two-consecutive-degrees criterion).**
> Let `G` be a finite group and `A` a `G`-module. Suppose that for every prime
> `p` there exists a degree `n_p ∈ ℤ` with
> `Ĥ^{n_p}(G_p, A) = Ĥ^{n_p+1}(G_p, A) = 0`, where `G_p` is a `p`-Sylow
> subgroup. Then `A` is cohomologically trivial. If moreover `A` is `ℤ`-free,
> then `A` is a direct summand of a free `ℤ[G]`-module. Conversely, if `A` is
> cohomologically trivial then `Ĥⁿ(H, A) = 0` for every `n ∈ ℤ` and every
> subgroup `H ⊆ G`.

## Statement conventions

* `G` is a finite group; the `G`-module `A` is an integral representation
  `A : Rep ℤ G`.
* `G_p` is a `p`-Sylow subgroup of `G`, encoded as `P : Sylow p G` (Mathlib).
  Since all `p`-Sylow subgroups are conjugate and conjugate subgroups have
  isomorphic (Tate) cohomology (`foundations:conj`), the hypothesis "there is a
  Sylow `G_p` with the two vanishings" is equivalent to "for every Sylow `P` the
  two vanishings hold"; we quantify over all `P : Sylow p G` — the standard
  faithful encoding, the choice of representative being immaterial.
* `Ĥⁿ(G_p, A)` is `tateCohomology (Rep.res P.subtype A) n`, the
  Tate cohomology of the restriction of `A` to the Sylow subgroup.
* "cohomologically trivial" is `groupCohomology.CohomologicallyTrivial` (`triviality:def`);
  the finite-`G` all-degree Tate form is `groupCohomology.TateTrivial`.
* "direct summand of a free `ℤ[G]`-module": a free `ℤ[G]`-module is
  `Ind_G(ℤ^{(I)}) = ℤ[G]^{(I)}` (blueprint identification, `foundations:ind`),
  i.e. `TateCohomology.ind N` for a `ℤ`-free `N`. `A` is a *direct summand* of
  such a module when there are `G`-maps `s : A ⟶ ind N` and `r : ind N ⟶ A` with
  `s ≫ r = 𝟙 A`. This is `groupCohomology.IsDirectSummandOfFreeZG`.

## Reuse (see `skeleton.md`)

The proof (deferred to the `triviality-5-<n>` children) is the fixed pipeline of
the blueprint:

* the free resolution `0 → R → F → A → 0` with `F = ℤ[G]^{(A)}` induced over
  each `G_p` (`foundations:ind-acyclic`, `TateCohomology.isZero_tateCohomology_ind`);
* `R` is `ℤ`-free (`triviality:submodule-free`,
  `groupCohomology.free_submodule_of_free`);
* the Tate long exact sequence (`foundations:tate-les`) to dimension-shift the
  hypothesis;
* `R/pR` induced over `G_p` via the `p`-elementary criterion
  (`triviality:p-elementary`, `groupCohomology.isInduced_of_isPGroup_of_pSMul_eq_zero`);
* annihilation by `#G_p` (`foundations:annihilation`,
  `TateCohomology.Annihilation`) and the Sylow-vanishing criterion
  (`foundations:sylow-vanish`) to pass from Sylow vanishing of `H¹(G_p, Hom(A,R))`
  to `H¹(G, Hom(A,R)) = 0`, hence the split of `F → A`;
* `Hom`-induced clause `TateCohomology.isInduced_ihom_ind_right` and acyclicity
  of induced modules.

The load-bearing descent from Sylow vanishing to all-subgroup triviality is
carried by the *direct-summand-of-free* structure of the `ℤ`-free kernel `R`,
**not** by degreewise vanishing on `G` (orchestrator note).
-/

@[expose] public section

open CategoryTheory Limits

namespace groupCohomology

variable {G : Type} [Group G] [Finite G]

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (same idiom as `CFT/Triviality/PElementary.lean`).
noncomputable local instance instFintypeOfFiniteCriterion (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-- **`A` is a direct summand of a free `ℤ[G]`-module** (`triviality:two-degree`,
second conclusion).

A free `ℤ[G]`-module is `Ind_G(N)` for a `ℤ`-free `N` (blueprint identification
of free `ℤ[G]`-modules with `Ind_G(ℤ^{(I)})`, `foundations:ind`); `A` is a direct
summand when there are `G`-maps `s : A ⟶ Ind_G(N)` and `r : Ind_G(N) ⟶ A` with
`s ≫ r = 𝟙 A`. -/
-- blueprint.tex triviality:two-degree (second conclusion)
def IsDirectSummandOfFreeZG (A : Rep ℤ G) : Prop :=
  ∃ (N : Rep ℤ G), Module.Free ℤ N.V ∧
    ∃ (s : A ⟶ TateCohomology.ind N) (r : TateCohomology.ind N ⟶ A),
      s ≫ r = 𝟙 A


/-- **Step 2 lifting: post-composition with `F ↠ A` is surjective on `G`-maps**
(`triviality:two-degree`, Step 2 conclusion).

For `ℤ`-free `A` satisfying the two-consecutive-degrees hypothesis, the map
`s ↦ s ≫ (F ↠ A)` sending `A ⟶ F = Ind_G(ℤ^{(A)})` to `A ⟶ A` is surjective.

Blueprint proof: `Hom(A, -)` (exact since `A` is `ℤ`-free) applied to the free
resolution `(∗) 0 → R → F → A → 0` gives the short exact sequence
`0 → Hom(A,R) → Hom(A,F) → Hom(A,A) → 0`; taking `G`-invariants (i.e. `H⁰`) and
using `H¹(G, Hom(A,R)) = 0` (`isZero_tateCohomology_ihom_freeResKernel_one`,
triviality-5-1-3) the connecting map vanishes, so the invariants map
`Hom_G(A,F) → Hom_G(A,A)`, which is exactly post-composition with `F ↠ A`, is
surjective. -/
-- blueprint.tex triviality:two-degree (Step 2 conclusion)
-- Length (~50 lines, a third of them comments): necessary as written — it chains three
-- independent inputs (the ihom SES, `H¹ = 0` from Step 1, the invariants/post-composition
-- identification `ihomInvariantsEquiv_naturality`). The general lemmas are already extracted
-- (`TateCohomology.invariantsShortExact_of_h1_isZero`,
-- `groupCohomology.ihomInvariantsEquiv_naturality`);
-- what remains is glue, and the strategy is the blueprint's direct one (not circular).
theorem freeResPi_postcomp_surjective
    (A : Rep ℤ G) (_hfree : Module.Free ℤ A.V)
    (_hyp : TwoConsecutiveDegreesHypothesis A) :
    Function.Surjective
      (fun s : A ⟶ TateCohomology.ind (groupCohomology.freeBase A) =>
        s ≫ groupCohomology.freeResPi A) := by
  classical
  -- The internal-hom short exact sequence
  -- `0 → Hom(A,R) → Hom(A,F) → Hom(A,A) → 0` (`triviality-5-1-4-1`); its `g` is
  -- `Hom(A,-)` applied to `F ↠ A`.
  have hSE : (groupCohomology.ihomFreeResShortComplex A).ShortExact :=
    groupCohomology.ihomFreeResShortComplex_shortExact A
  -- Step 1: `H¹(G, Hom(A,R)) = 0` (`triviality-5-1-3`); note `Ĥ¹ = H¹` for degree ≥ 1.
  have hH1zero : IsZero
      (groupCohomology (groupCohomology.ihomFreeResShortComplex A).X₁ 1) := by
    have h := groupCohomology.isZero_tateCohomology_ihom_freeResKernel_one A _hfree _hyp
    have h' : IsZero (tateCohomology
        ((Rep.ihom A).obj (groupCohomology.freeResKernel A)) ((1 : ℕ) : ℤ)) := by
      simpa using h
    exact h'.of_iso (TateCohomology.tateCohomologyIsoGroupCohomology
      ((Rep.ihom A).obj (groupCohomology.freeResKernel A)) 1).symm
  -- Steps 2–3: taking `G`-invariants (`H⁰`) of the SES with `H¹(Hom(A,R)) = 0`
  -- keeps it short exact (`TateCohomology.invariantsShortExact_of_h1_isZero`); in
  -- particular the invariants map `Hom_G(A,F) → Hom_G(A,A)` is surjective.
  have hSES := TateCohomology.invariantsShortExact_of_h1_isZero hSE hH1zero
  have hInvEpi : Epi ((groupCohomology.ihomFreeResShortComplex A).map
      (Rep.invariantsFunctor ℤ G)).g := hSES.epi_g
  have hsurj : Function.Surjective
      (ConcreteCategory.hom ((groupCohomology.ihomFreeResShortComplex A).map
        (Rep.invariantsFunctor ℤ G)).g) :=
    (ModuleCat.epi_iff_surjective _).1 hInvEpi
  -- `((ihomFreeResShortComplex A).map invariantsFunctor).g` is
  -- `invariantsFunctor.map ((Rep.ihom A).map (freeResPi A))`.
  have hg : ((groupCohomology.ihomFreeResShortComplex A).map
      (Rep.invariantsFunctor ℤ G)).g
      = (Rep.invariantsFunctor ℤ G).map ((Rep.ihom A).map (groupCohomology.freeResPi A)) :=
    rfl
  rw [hg] at hsurj
  -- Step 4: identify the invariants map with post-composition via
  -- `ihomInvariantsEquiv` and its naturality (`triviality-5-1-4-2-1`).
  intro y
  obtain ⟨w, hw⟩ := hsurj (groupCohomology.ihomInvariantsEquiv A A y)
  refine ⟨(groupCohomology.ihomInvariantsEquiv A
      (TateCohomology.ind (groupCohomology.freeBase A))).symm w, ?_⟩
  have hnat := groupCohomology.ihomInvariantsEquiv_naturality A (groupCohomology.freeResPi A)
    ((groupCohomology.ihomInvariantsEquiv A
      (TateCohomology.ind (groupCohomology.freeBase A))).symm w)
  apply (groupCohomology.ihomInvariantsEquiv A A).injective
  -- BUMP (A.1): `rw [LinearEquiv.apply_symm_apply] at hnat` cannot abstract `w` across the
  -- `(ihomFreeResShortComplex A).X₂ ≡ ihom A (ind (freeBase A))` seam; chain the round-trip
  -- as a term under `congrArg` instead.
  exact (hnat.symm.trans (congrArg
    (fun z => (ModuleCat.Hom.hom ((Rep.invariantsFunctor ℤ G).map
      ((Rep.ihom A).map (groupCohomology.freeResPi A)))) z)
    ((groupCohomology.ihomInvariantsEquiv A
      (TateCohomology.ind (groupCohomology.freeBase A))).apply_symm_apply w))).trans hw

/-- **Two-consecutive-degrees criterion — the `ℤ`-free direct-summand
implication** (`triviality:two-degree`, Steps 1–2; the reusable unit).

If `A` is `ℤ`-free and satisfies the two-consecutive-degrees hypothesis, then
`A` is a direct summand of a free `ℤ[G]`-module. This is the self-contained
"Step 1–2 unit" of the blueprint proof, re-run below on the `ℤ`-free kernel `R`
to obtain the general conclusions.

Step 2 assembly: lift `𝟙 A` along the surjection
`Hom_G(A,F) ↠ Hom_G(A,A)` (`freeResPi_postcomp_surjective`) to a `G`-map
`s : A ⟶ F` with `s ≫ (F ↠ A) = 𝟙 A`, exhibiting `A` as a direct summand of the
free `ℤ[G]`-module `F = Ind_G(ℤ^{(A)})`. -/
-- blueprint.tex triviality:two-degree (Steps 1–2; Step 2 conclusion)
theorem isDirectSummandOfFreeZG_of_twoConsecutiveDegrees
    (A : Rep ℤ G) (hfree : Module.Free ℤ A.V)
    (hyp : TwoConsecutiveDegreesHypothesis A) :
    IsDirectSummandOfFreeZG A := by
  obtain ⟨s, hs⟩ := freeResPi_postcomp_surjective A hfree hyp (𝟙 A)
  rw [IsDirectSummandOfFreeZG]
  refine ⟨groupCohomology.freeBase A, ?_, s, groupCohomology.freeResPi A, hs⟩
  -- `F = Ind_G(N)` with `N = freeBase A = Rep.trivial ℤ G (A →₀ ℤ)` is `ℤ`-free.
  dsimp [groupCohomology.freeBase]
  infer_instance

/-- **Dimension-shift connecting isomorphism `(†)`** of the free resolution
`0 → R → F → A → 0` (`triviality:two-degree`, Step 3).

For every subgroup `H ⊆ G` (finite) and every `n ∈ ℤ`, the Tate connecting map
of the short exact sequence `(∗)` restricted to `H` is an isomorphism
`Ĥⁿ(H, A) ≅ Ĥⁿ⁺¹(H, R)`, because the middle term `F = Ind_G(ℤ^{(A)})` is
Tate-acyclic over `H` (`TateCohomology.isZero_tateCohomology_ind`): with both
neighbouring `F`-groups zero the connecting map `δ` is mono and epi. -/
-- blueprint.tex triviality:two-degree (Step 3, shift †)
noncomputable def freeResTateShiftIso (A : Rep ℤ G) (H : Subgroup G) [Finite H]
    (n : ℤ) :
    tateCohomology (Rep.res H.subtype A) n ≅
      tateCohomology
        (Rep.res H.subtype (groupCohomology.freeResKernel A)) (n + 1) := by
  -- Restrict the short exact sequence `(∗) : 0 → R → F → A → 0` to `H`.
  have hSE :
      ((groupCohomology.freeResShortComplex A).map
        (Rep.resFunctor H.subtype)).ShortExact :=
    (Rep.shortExact_res H.subtype).2 (groupCohomology.freeResShortComplex_shortExact A)
  -- The restricted middle term `Res^G_H F` is Tate-acyclic in every degree.
  have hz0 : IsZero (tateCohomology
      (Rep.res H.subtype (TateCohomology.ind (groupCohomology.freeBase A))) n) :=
    TateCohomology.isZero_tateCohomology_ind (groupCohomology.freeBase A) H n
  have hz1 : IsZero (tateCohomology
      (Rep.res H.subtype (TateCohomology.ind (groupCohomology.freeBase A))) (n + 1)) :=
    TateCohomology.isZero_tateCohomology_ind (groupCohomology.freeBase A) H (n + 1)
  -- With both neighbours zero the connecting map `δ` at degree `n` is mono+epi.
  haveI hmono : Mono (TateCohomology.δ hSE n) :=
    (TateCohomology.exact₃ hSE n).mono_g (hz0.eq_of_src _ _)
  haveI hepi : Epi (TateCohomology.δ hSE n) :=
    (TateCohomology.exact₁ hSE n).epi_f (hz1.eq_of_tgt _ _)
  haveI hiso : IsIso (TateCohomology.δ hSE n) :=
    @isIso_of_mono_of_epi (ModuleCat ℤ) _ _ _ _ (TateCohomology.δ hSE n) hmono hepi
  exact @asIso _ _ _ _ (TateCohomology.δ hSE n) hiso

/-- **The shift `(†)`** (`triviality:two-degree`, Step 3): the `ℤ`-free kernel
`R` of the free resolution `0 → R → F → A → 0` inherits the
two-consecutive-degrees hypothesis from `A`, with each Sylow degree `n_p`
replaced by `n_p + 1`.

For each prime `p` and `p`-Sylow `P`, `F` restricted to `P` is induced, so the
Tate LES of `(∗)|_P` gives isomorphisms `Ĥᵐ(P, A) ≅ Ĥᵐ⁺¹(P, R)`
(`freeResTateShiftIso`); the two vanishings for `A` in degrees `n_p, n_p+1`
transport to vanishings for `R` in degrees `n_p+1, n_p+2`. -/
-- blueprint.tex triviality:two-degree (Step 3, shift †)
theorem twoConsecutiveDegreesHypothesis_freeResKernel
    (A : Rep ℤ G) (hyp : TwoConsecutiveDegreesHypothesis A) :
    TwoConsecutiveDegreesHypothesis (groupCohomology.freeResKernel A) := by
  rw [TwoConsecutiveDegreesHypothesis] at hyp ⊢
  intro p hp P
  obtain ⟨n, hn0, hn1⟩ := hyp p hp P
  refine ⟨n + 1, ?_, ?_⟩
  · refine hn0.of_iso ?_
    exact (freeResTateShiftIso A (P : Subgroup G) n).symm
  · refine hn1.of_iso ?_
    exact (freeResTateShiftIso A (P : Subgroup G) (n + 1)).symm

/-- **A direct summand of a free `ℤ[G]`-module is Tate-trivial**
(`triviality:two-degree`, Step 4 ingredient).

If `A` is a direct summand of a free `ℤ[G]`-module `Ind_G(N)`, then
`Ĥⁿ(H, A) = 0` for every subgroup `H ⊆ G` and every `n ∈ ℤ`: the retraction data
`s : A ⟶ Ind_G(N)`, `r : Ind_G(N) ⟶ A` with `s ≫ r = 𝟙 A` is carried by the
functor `Rep.res H.subtype ⋙ tateCohomologyFunctor n` to a retraction of
`Ĥⁿ(H, A)` onto `Ĥⁿ(H, Ind_G(N)) = 0` (induced modules are Tate-acyclic over
every subgroup, `foundations:ind-acyclic`), so `𝟙 (Ĥⁿ(H, A)) = 0`.

This is the load-bearing descent from the direct-summand-of-free structure of the
`ℤ`-free kernel `R` to all-subgroup Tate-triviality used in Steps 3 and 4. -/
-- blueprint.tex triviality:two-degree (Step 4, direct-summand ⇒ Tate-trivial)
theorem tateTrivial_of_isDirectSummandOfFreeZG
    (A : Rep ℤ G) (h : IsDirectSummandOfFreeZG A) :
    TateTrivial A := by
  rw [IsDirectSummandOfFreeZG] at h
  obtain ⟨N, _hN, s, r, hsr⟩ := h
  intro H n
  let F : Rep ℤ G ⥤ ModuleCat ℤ :=
    Rep.resFunctor H.subtype ⋙ tateCohomologyFunctor n
  have hzF : IsZero (F.obj (TateCohomology.ind N)) :=
    TateCohomology.isZero_tateCohomology_ind N H n
  have hmaps : F.map s = 0 := hzF.eq_of_tgt _ _
  have hFA : IsZero (F.obj A) := by
    rw [IsZero.iff_id_eq_zero, ← F.map_id, ← hsr, F.map_comp, hmaps, zero_comp]
  exact hFA

/-- **Two-consecutive-degrees criterion — forward, all-degree Tate form**
(`triviality:two-degree`, Step 3).

If `A` satisfies the two-consecutive-degrees hypothesis, then `Ĥⁿ(H, A) = 0`
for every `n ∈ ℤ` and every subgroup `H ⊆ G`; in particular `A` is
cohomologically trivial. The passage from the Sylow hypothesis to all-subgroup
triviality goes through the direct-summand-of-free structure of the `ℤ`-free
kernel `R` of a free resolution of `A` (not through degreewise vanishing on
`G`). -/
-- blueprint.tex triviality:two-degree (Step 3, first conclusion)
theorem tateTrivial_of_twoConsecutiveDegrees
    (A : Rep ℤ G) (hyp : TwoConsecutiveDegreesHypothesis A) :
    TateTrivial A := by
  -- The `ℤ`-free kernel `R` of the free resolution `0 → R → F → A → 0`.
  set R := groupCohomology.freeResKernel A with hR
  -- `R` is `ℤ`-free (triviality-5-1-1) and inherits the hypothesis (shift †).
  have hRfree : Module.Free ℤ R.V := groupCohomology.freeResKernel_free A
  have hRhyp : TwoConsecutiveDegreesHypothesis R :=
    twoConsecutiveDegreesHypothesis_freeResKernel A hyp
  -- Steps 1–2 unit on `R` (ℤ-free + hypothesis) ⇒ `R` is a direct summand of a
  -- free `ℤ[G]`-module, hence Tate-trivial (triviality-5-2-2).
  have htR : TateTrivial R :=
    tateTrivial_of_isDirectSummandOfFreeZG R
      (isDirectSummandOfFreeZG_of_twoConsecutiveDegrees R hRfree hRhyp)
  -- For any subgroup `H` and degree `m`, the shift `(†)` gives
  -- `Ĥᵐ(H, A) ≅ Ĥ^{m+1}(H, R) = 0`.
  intro H m
  exact (htR H (m + 1)).of_iso (freeResTateShiftIso A H m)

/-- **Two-consecutive-degrees criterion — first conclusion: cohomological
triviality** (`triviality:two-degree`, Step 3).

If `A` satisfies the hypothesis then `A` is cohomologically trivial. Here `G`
carries the discrete topology (every subgroup is closed), matching the
`CohomologicallyTrivial` predicate. -/
-- blueprint.tex triviality:two-degree (Step 3, first conclusion)
theorem cohomologicallyTrivial_of_twoConsecutiveDegrees
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    (A : Rep ℤ G) (hyp : TwoConsecutiveDegreesHypothesis A) :
    CohomologicallyTrivial A := by
  -- Step 3: the two-consecutive-degrees hypothesis gives all-degree Tate
  -- triviality (`tateTrivial_of_twoConsecutiveDegrees`); for `n > 0` positive
  -- Tate cohomology agrees with ordinary group cohomology
  -- (`tateCohomologyIsoGroupCohomology`), so `Hⁿ(H, A) = 0` for every subgroup
  -- `H` and every `n > 0`.  Over a finite discrete `G` every subgroup is closed.
  have ht : TateTrivial A := tateTrivial_of_twoConsecutiveDegrees A hyp
  -- `CohomologicallyTrivial` now carries the standing discreteness conjunct and
  -- is phrased with Mathlib continuous cohomology; over finite discrete `G` the
  -- continuous form agrees with abstract group cohomology
  -- (`isZero_continuousCohomology_discreteModel_iff`, triviality-2-3-2-1-1).
  rw [cohomologicallyTrivial_iff]
  refine ⟨fun a => isOpen_discrete _, ?_⟩
  intro H _hHclosed n hn
  have : NeZero n := ⟨hn.ne'⟩
  rw [ContinuousCohomology.isZero_continuousCohomology_discreteModel_iff]
  have hz : IsZero (tateCohomology (Rep.res H.subtype A) (n : ℤ)) :=
    ht H (n : ℤ)
  exact hz.of_iso
    (TateCohomology.tateCohomologyIsoGroupCohomology (Rep.res H.subtype A) n).symm

/-- **Tate connecting isomorphism of the free resolution `(∗)` restricted to a
subgroup** (`triviality:two-degree`, Step 4 dimension shift).

For the canonical free resolution `0 → R → F → A → 0` of `triviality-5-1-1`
(`F = Ind_G(ℤ^{(A)})`), restricting to any subgroup `H ⊆ G` and using that `F`
is Tate-acyclic over `H` (`foundations:ind-acyclic`,
`TateCohomology.isZero_tateCohomology_ind`), the Tate long exact sequence
(`foundations:tate-les`) gives `Ĥⁿ(H, A) ≅ Ĥⁿ⁺¹(H, R)` in every degree: both
neighbours `Ĥⁿ(H, F)` and `Ĥⁿ⁺¹(H, F)` vanish, so the connecting map `δ` is mono
and epi. Mirrors `TateCohomology.tateShiftDownStepIso`. -/
-- blueprint.tex triviality:two-degree (Tate LES dimension shift for (∗))
noncomputable def freeResTateStepIso (A : Rep ℤ G) (H : Subgroup G) [Finite H]
    (n : ℤ) :
    tateCohomology (Rep.res H.subtype A) n ≅
      tateCohomology
        (Rep.res H.subtype (groupCohomology.freeResKernel A)) (n + 1) :=
  -- Same statement as `freeResTateShiftIso` (the source proved it twice, verbatim); reuse it.
  freeResTateShiftIso A H n

/-- **Two-consecutive-degrees criterion — the converse** (`triviality:two-degree`,
Step 4).

If `A` is cohomologically trivial then `Ĥⁿ(H, A) = 0` for every `n ∈ ℤ` and
every subgroup `H ⊆ G`, i.e. `A` is Tate-trivial.

Proof (blueprint Step 4): let `0 → R → F → A → 0` be the canonical free
resolution (`triviality-5-1-1`) with `F = Ind_G(ℤ^{(A)})`, `R` `ℤ`-free. Over
each Sylow `G_p` the dimension-shift `freeResTateStepIso` gives
`Ĥ²(G_p, R) ≅ Ĥ¹(G_p, A)` and `Ĥ³(G_p, R) ≅ Ĥ²(G_p, A)`; cohomological
triviality of `A` (`H¹ = H² = 0` in positive degrees, `Ĥⁱ = Hⁱ` for `i ≥ 1` via
`tateCohomologyIsoGroupCohomology`) forces `Ĥ²(G_p, R) = Ĥ³(G_p, R) = 0`, so `R`
satisfies `TwoConsecutiveDegreesHypothesis` with `n_p = 2`. As `R` is `ℤ`-free,
`isDirectSummandOfFreeZG_of_twoConsecutiveDegrees` makes it a direct summand of a
free `ℤ[G]`-module, hence Tate-trivial
(`tateTrivial_of_isDirectSummandOfFreeZG`). Finally, over each `H` the
dimension-shift `Ĥⁿ(H, A) ≅ Ĥⁿ⁺¹(H, R) = 0`. -/
-- blueprint.tex triviality:two-degree (Step 4, converse)
theorem tateTrivial_of_cohomologicallyTrivial
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    (A : Rep ℤ G) (h : CohomologicallyTrivial A) :
    TateTrivial A := by
  have h := (cohomologicallyTrivial_iff A).mp h
  -- The `ℤ`-free kernel `R` satisfies the two-consecutive-degrees hypothesis
  -- with `n_p = 2`, via the Tate LES dimension shift over each Sylow subgroup.
  have hRhyp : TwoConsecutiveDegreesHypothesis (groupCohomology.freeResKernel A) := by
    rw [TwoConsecutiveDegreesHypothesis]
    intro p _hp P
    refine ⟨2, ?_, ?_⟩
    · -- `Ĥ²(G_p, R) ≅ Ĥ¹(G_p, A) = H¹(G_p, A) = 0`.
      have hA1 : IsZero (tateCohomology
          (Rep.res (P : Subgroup G).subtype A) ((1 : ℕ) : ℤ)) :=
        (((ContinuousCohomology.isZero_continuousCohomology_discreteModel_iff
              (Rep.res (P : Subgroup G).subtype A) 1).mp
            (h.2 (P : Subgroup G) (isClosed_discrete _) 1 one_pos))).of_iso
          (TateCohomology.tateCohomologyIsoGroupCohomology
            (Rep.res (P : Subgroup G).subtype A) 1)
      exact hA1.of_iso (freeResTateStepIso A (P : Subgroup G) 1).symm
    · -- `Ĥ³(G_p, R) ≅ Ĥ²(G_p, A) = H²(G_p, A) = 0`.
      have hA2 : IsZero (tateCohomology
          (Rep.res (P : Subgroup G).subtype A) ((2 : ℕ) : ℤ)) :=
        (((ContinuousCohomology.isZero_continuousCohomology_discreteModel_iff
              (Rep.res (P : Subgroup G).subtype A) 2).mp
            (h.2 (P : Subgroup G) (isClosed_discrete _) 2 (by norm_num)))).of_iso
          (TateCohomology.tateCohomologyIsoGroupCohomology
            (Rep.res (P : Subgroup G).subtype A) 2)
      exact hA2.of_iso (freeResTateStepIso A (P : Subgroup G) 2).symm
  -- `R` is `ℤ`-free, hence a direct summand of a free `ℤ[G]`-module, hence
  -- Tate-trivial.
  have hRfree : Module.Free ℤ (groupCohomology.freeResKernel A).V :=
    groupCohomology.freeResKernel_free A
  have hRsummand :=
    isDirectSummandOfFreeZG_of_twoConsecutiveDegrees _ hRfree hRhyp
  have hRtate := tateTrivial_of_isDirectSummandOfFreeZG _ hRsummand
  -- Tate LES of `0 → R → F → A → 0` over each `H`: `Ĥⁿ(H, A) ≅ Ĥⁿ⁺¹(H, R) = 0`.
  intro H n
  exact (hRtate H (n + 1)).of_iso (freeResTateStepIso A H n)

/-- **Equivalence of the two triviality forms for finite discrete `G`**
(`triviality:def` remark, `triviality:two-degree`).

For a finite group `G` with the discrete topology (so every subgroup is closed),
`A : Rep ℤ G` is cohomologically trivial iff it is Tate-trivial. The `→`
direction is the converse criterion `tateTrivial_of_cohomologicallyTrivial`; the
`←` direction uses `Ĥⁿ = Hⁿ` for `n ≥ 1` (`tateCohomologyIsoGroupCohomology`).

This is the `ℤ`-coefficient form; it lives here (not in `groupCohomology.Basic`)
because its `→` direction needs the two-degree criterion of this module. -/
-- blueprint.tex triviality:def (remark), triviality:two-degree (Prop. 4.4)
theorem cohomologicallyTrivial_iff_tateTrivial
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    (A : Rep ℤ G) :
    CohomologicallyTrivial A ↔ TateTrivial A := by
  refine ⟨tateTrivial_of_cohomologicallyTrivial A, fun hT => ?_⟩
  rw [cohomologicallyTrivial_iff]
  refine ⟨fun a => isOpen_discrete _, ?_⟩
  intro H _hHclosed n hn
  have : NeZero n := ⟨hn.ne'⟩
  rw [ContinuousCohomology.isZero_continuousCohomology_discreteModel_iff]
  exact (hT H (n : ℤ)).of_iso
    (TateCohomology.tateCohomologyIsoGroupCohomology (Rep.res H.subtype A) n).symm

end groupCohomology
