/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.GeneralDegreeInclusionSquare

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.GeneralDegreeUniversalNormCarrier

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ThreadNormImage

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityUNCarrierSection


/-!
# Flexibility norm-image bridge — layer-level and thread-level range containments

This module assembles the flexibility norm-image containments
(`\label{cf:flexibility}`, blueprint.tex ~7360–7378, degrees `i ≤ -2`).

It lives **downstream** of `CFT/ClassFormations/GeneralDegreeInclusionSquare.lean`
so that `iInf_transition_range_le_inclusion` can consume the packaged
general-degree bridge
`iInf_tateProfiniteTransition_range_le_inclusion` (which transports the
categorical transition/inclusion maps through the presentation iso
`tateNegLayerPresentation` down to the group-homology carrier).  The three
theorems here were relocated from
`CFT/ClassFormations/RestrictedDeflationTransition.lean`, which is imported by
`GeneralDegreePresentation.lean`, so they cannot sit there: the bridge is a
strict downstream dependency of the presentation naturality squares that live
inside `RestrictedDeflationTransition.lean`.

The remaining honest mathematical core — the homology-carrier norm-image
containment `H` (universal norms lie in the image of the layerwise inclusion) —
is fed to the bridge here and is deferred to its own task.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

section FlexibilityNormImage

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {A : Rep k G}

namespace FlexibleFamily

/-- **Layer-level norm-image bridge** (`\label{cf:flexibility}`, blueprint.tex
~7360–7378, `i ≤ -2`): the intersection, over all open normal `V ⊆ U`, of the
ranges of the deflation/norm transitions `tateProfiniteTransition A (V ≤ U) i`
is contained in the range of the layerwise inclusion
`(tateCohomologyFunctor i).map (F.inclusion U)`.

This is the purely *layer-level* algebraic content of the thread argument, with
the profinite-limit / thread descent already stripped away: it says exactly that
the simultaneous norm-image intersection `⋂_{V ⊆ U} Norm_{U/V} A^V = N_U A =
universalNorms ⊆ A(U)` (`cf:universal-norms-lc`,
`ClassFieldTheory.universalNorms`, `mem_universalNorms`) lands in the image of
`Θⁱ(G/U, A(U)) → Θⁱ(G/U, A^U)`.  Its proof runs through the general-degree
cocycle-mod-coboundary presentation of each layer (`foundations:tate-def`) and the
`UniversalNormLimits` machinery (`layerNormLimitToUniversal`,
`universalNorms_limit_surjective`, `tateNegIsoHomology`), identifying the
transition-image intersection with `universalNorms ⊆ A(U) = F.residualRep U`.

This lemma no longer mentions the profinite Tate limit or `tateProfiniteπ`; the
thread/limit half of the flexibility norm-image argument is discharged by
`ContinuousCohomology.tateProfiniteπ_range_le_iInf_transition`
(`CFT/ClassFormations/ThreadNormImage.lean`).  Proof deferred to
`class-formations-5-2-1-1-1-2`. -/
-- blueprint.tex cf:flexibility (thread-level norm-image containment, i ≤ -2:
-- ⋂_{V ⊆ U} Norm_{U/V} A^V = N_U A = universalNorms ⊆ A(U) lands in range(incl_U))
theorem iInf_transition_range_le_inclusion (hlc : IsLevelCompact A) (F : FlexibleFamily A) {i : ℤ}
    (hi : i ≤ -1) (hi2 : i ≤ -2) (U : OpenNormalSubgroup G) :
    (⨅ (V : OpenNormalSubgroup G) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)),
        LinearMap.range (tateProfiniteTransition A hVU i (by omega)).hom)
      ≤ LinearMap.range
          ((tateCohomologyFunctor i).map (F.inclusion U)).hom := by
  -- Write `i = -(n+1)` with `n ≥ 1` (so `NeZero n`), the shape the packaged
  -- general-degree bridge `iInf_tateProfiniteTransition_range_le_inclusion`
  -- expects; `i ≤ -2` gives `n = (-i-1).toNat ≥ 1`.
  set n : ℕ := (-i - 1).toNat with hndef
  have hn : i = -((n : ℤ) + 1) := by omega
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  -- Transport the categorical intersection through the presentation iso down to
  -- the group-homology carrier; the remaining obligation is exactly the
  -- homology-carrier norm-image core `H`.
  refine iInf_tateProfiniteTransition_range_le_inclusion F U i (hi.trans (by norm_num)) n hn ?_
  -- blueprint.tex cf:flexibility (homology-carrier norm-image core, i ≤ -2)
  -- Assemble `H` from the general-degree homology-carrier norm-image core
  -- `iInf_layerNormTransitionHomology_range_le_universalNorms`, which lands the
  -- transition intersection in the range of `groupHomology.map id j n` for the
  -- universal-norm inclusion `j : UN_U(A) ↪ A^U`.  Since
  -- `layerUniversalNorms A U ≤ F.sub U` (`F.layerUniversalNorms_le`), `j` factors
  -- through `A(U) = F.residualRep U` as `incl' ≫ F.inclusion U`, so the image
  -- lands in the range of `groupHomology.map id (F.inclusion U) n` — exactly `H`.
  refine le_trans
    (iInf_layerNormTransitionHomology_range_le_universalNorms (A := A) hlc U n) ?_
  -- `incl' : UN_U(A) ⟶ A(U)`, the submodule inclusion of `G/U`-representations.
  let incl' : layerUniversalNormsRep A U ⟶ F.residualRep U :=
    Rep.ofHom ⟨Submodule.inclusion (F.layerUniversalNorms_le U), fun _ => rfl⟩
  have hfac : layerUniversalNormsSubtype A U = incl' ≫ F.inclusion U := by
    apply Rep.hom_ext
    ext x
    rfl
  rw [hfac, groupHomology.map_id_comp, ModuleCat.hom_comp]
  exact LinearMap.range_comp_le_range _ _

/-- **Thread-level norm-image containment** (`\label{cf:flexibility}`, blueprint.tex
~7360–7378, `i ≤ -2`): the image of the `U`-leg `tateProfiniteπ A i _ U` of the
profinite Tate limit is contained in the image of the layerwise inclusion
`(tateCohomologyFunctor i).map (F.inclusion U) : Θⁱ(G/U, A(U)) ⟶ Θⁱ(G/U, A^U)`.

This is the range form of the flexibility norm-image argument, assembled from two
genuinely separate halves:

* the *thread/limit* descent — the `U`-component of any compatible thread is a
  simultaneous norm-image `Norm_{U/V}(a_V)` from **every** `V ⊆ U`, so the `U`-leg
  image lies in `⋂_{V ⊆ U} range(tateProfiniteTransition A (V ≤ U) i)` — supplied by
  `ContinuousCohomology.tateProfiniteπ_range_le_iInf_transition`
  (`CFT/ClassFormations/ThreadNormImage.lean`); and
* the *layer-level* identification of that intersection with `range(incl_U)` via
  `universalNorms ⊆ A(U)` — supplied by `iInf_transition_range_le_inclusion`.

Consumed by `tateProfiniteπ_factors_inclusion` (`class-formations-5-2-1-1-2`),
which turns this containment into the categorical factorization. -/
-- blueprint.tex cf:flexibility (thread-level norm-image containment, i ≤ -2)
theorem tateProfiniteπ_range_le_inclusion (hlc : IsLevelCompact A) (F : FlexibleFamily A) {i : ℤ}
    (hi : i ≤ -1) (hi2 : i ≤ -2) (U : OpenNormalSubgroup G) :
    LinearMap.range (tateProfiniteπ A i (by omega) U).hom
      ≤ LinearMap.range
          ((tateCohomologyFunctor i).map (F.inclusion U)).hom :=
  le_trans (tateProfiniteπ_range_le_iInf_transition A i (by omega) U)
    (F.iInf_transition_range_le_inclusion hlc hi hi2 U)

/-- **Pointwise fiber-nonemptiness of the layerwise inclusion** (`\label{cf:flexibility}`,
blueprint.tex ~7360–7378, `i ≤ -2`): for `i ≤ -2` every value of the `U`-leg
`tateProfiniteπ A i _ U` of the profinite Tate limit is *pointwise* the image, under
the layerwise inclusion `(tateCohomologyFunctor i).map (F.inclusion U)`, of some
class in `Θⁱ(G/U, A(U))`.

Mathematical content (thread-level norm-image argument): a compatible thread in
`varprojlim_V C^•(G/V, A^V)` has `U`-component whose values are simultaneous
norm-images `Norm_{U/V}(a_V)` from every `V ⊆ U`, hence lie in
`⋂_{V ⊆ U} Norm_{U/V} A^V = N_U A = universalNorms ⊆ A(U)`
(`cf:universal-norms-lc`, `ClassFieldTheory.universalNorms`, `mem_universalNorms`).
This is exactly the range containment `tateProfiniteπ_range_le_inclusion`.

This is the *pointwise* form of the flexibility norm-image argument, and it is all
the downstream fiber-Kőnig consumer (`flexibilityComparison_epi_le_negTwo`,
`class-formations-5-2-2-1-3`) needs — only *nonemptiness* of the fibers matters, and
the choice of preimage need not be linear.  We deliberately do **not** package this
as a categorical factoring morphism `g` with `tateProfiniteπ = g ≫ map (inclusion U)`:
over a bare `CommRing k` the range of `Θⁱ(F.inclusion U)` need not split, and — since
each individual layer map `map (F.inclusion U)` need **not** be injective (see
`flexibilityLimit_mono_of_inclusion`: mono is only a limit-level phenomenon, never
per-layer) — no linear section is available in general. -/
-- blueprint.tex cf:flexibility (limit-level, not per-layer, mono; i ≤ -2)
theorem tateProfiniteπ_factors_inclusion (hlc : IsLevelCompact A) (F : FlexibleFamily A) {i : ℤ}
    (hi : i ≤ -1) (hi2 : i ≤ -2) (U : OpenNormalSubgroup G) (x : tateProfinite A i) :
    ∃ y, ((tateCohomologyFunctor i).map (F.inclusion U)).hom y
        = (tateProfiniteπ A i (by omega) U).hom x :=
  F.tateProfiniteπ_range_le_inclusion hlc hi hi2 U (LinearMap.mem_range_self _ x)

/-- **Cone-compatible (thread-level) norm-image bridge for the layerwise inclusion**
(`\label{cf:flexibility}`, blueprint.tex ~7360–7378, `i ≤ -2`): the genuine
*limit-level* strengthening of the pointwise `tateProfiniteπ_factors_inclusion`.

Work with a *thread* `t : F.flexibilityLimit i hi` of the modified-deflation
inverse system `U ↦ Θⁱ(G/U, A(U))` (a compatible cone into the flexibility
limit).  Suppose that every `U`-component `(flexibilityLimitπ i hi U).hom t` dies
after the layerwise inclusion `(tateCohomologyFunctor i).map (F.inclusion U) :
Θⁱ(G/U, A(U)) ⟶ Θⁱ(G/U, A^U)`.  Then **every** `U`-component of `t` is already
`0` in `Θⁱ(G/U, A(U))` — i.e. each `U`-component is an `A(U)`-coboundary, and the
bounding cochains have been chosen in `A(U)` compatibly across `V ⊆ U`.

This is the cone-compatible version, strictly stronger than the pointwise
`tateProfiniteπ_factors_inclusion` / kernel model
`inclusion_tateNegClass_map_eq_zero_iff`: an individual layer map
`map (F.inclusion U)` need **not** be injective (a coboundary of `A^U` may meet
the `A(U)`-cocycles without being an `A(U)`-coboundary), so the vanishing of each
layer component is genuinely a *limit* phenomenon.  The reason it holds for a
thread is that the offending `A^U`-coboundary at layer `U` is a simultaneous
norm-image from every `V ⊆ U`, hence lies in
`⋂_{V ⊆ U} Norm_{U/V} A^V = universalNorms ⊆ A(U)` (`cf:universal-norms-lc`,
`ClassFieldTheory.universalNorms`, `mem_universalNorms`); the compatible choice
of `A(U)`-bounding cochains across `V ⊆ U` is supplied by
`universalNorms_limit_surjective` (`class-formations-6`) together with the
`UniversalNormLimits` machinery (`layerNormLimit` / `layerNormTransition` /
`layerNormLimitToUniversal`) and the per-layer kernel model
`inclusion_tateNegClass_map_eq_zero_iff` (`class-formations-5-2-2-2-1-1-1-1`).

This is exactly the input that lets `flexibilityLimit_mono_of_inclusion`
(`class-formations-5-2-2-2-1-1`) conclude `a ≫ flexibilityLimitπ U = 0` for all
`U` (by applying this to `t = a.hom z` for each generalized element `z`), hence
`a = 0`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:flexibility (level-compact hypothesis, i ≤ -2)
theorem flexibilityLimitπ_hom_eq_zero_of_inclusion (F : FlexibleFamily A)
    (hlc : IsLevelCompact A)
    -- blueprint.tex cf:flexibility (A(U) closed submodule, i ≤ -2)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {i : ℤ}
    (hi : i ≤ -1) (hi2 : i ≤ -2) (t : F.flexibilityLimit i hi)
    (h : ∀ U : OpenNormalSubgroup G,
      ((tateCohomologyFunctor i).map (F.inclusion U)).hom
          ((F.flexibilityLimitπ i hi U).hom t) = 0) :
    ∀ U : OpenNormalSubgroup G, (F.flexibilityLimitπ i hi U).hom t = 0 := by
  -- Degree bookkeeping: for `i ≤ -2` set `n = (-i-1).toNat ≥ 1`, so `i = -(n+1)`
  -- and `NeZero n`.
  set n : ℕ := (-i - 1).toNat with hndef
  have hnn : ((n : ℤ)) = -i - 1 := Int.toNat_of_nonneg (by omega)
  have hmn : i = -((n : ℤ) + 1) := by rw [hnn]; ring
  have : NeZero n := ⟨by omega⟩
  -- Consume the presentation-transport bridge: it produces the coherent UN-carrier
  -- family `x` (coherence (i), UN-inclusion vanishing (ii), component recovery (iii)).
  obtain ⟨x, hcoh, hzero, hrec⟩ :=
    flexibilityLimit_UNcarrier_bridge F hlc hcl hi hi2 n hmn t h
  -- Feed (i)+(ii) into the kernel-descent MONO lemma to force `x U = 0`.
  have hx0 : ∀ U, x U = 0 :=
    layerUniversalNormsTransitionHomology_ker_descent hlc n x (fun hWV => hcoh hWV) hzero
  -- Transport back through the component-recovery equality (iii).
  intro U
  rw [← hrec U, hx0 U, map_zero, map_zero]

/-- **Limit-level injectivity of the layer inclusions** (`\label{cf:flexibility}`,
blueprint.tex ~7360–7378, `i ≤ -2`).  A morphism `a` into the flexibility limit
`Θⁱ(G, A(·))` whose every `U`-component `a ≫ flexibilityLimitπ i hi U` becomes `0`
after the layer inclusion `(tateCohomologyFunctor i).map (F.inclusion U)` is itself
`0`.  Equivalently: the map on inverse limits induced by the layer inclusions
`A(U) ⊆ A^U` is a monomorphism, even though each individual layer map
`map (F.inclusion U)` need not be (a coboundary of `A^U` may meet the `A(U)`-cocycles
without being an `A(U)`-coboundary).

This is the injective / exactness half of the flexibility lemma — the genuine
"`varprojlim` exact on compact groups" content.  Its proof rests on the
thread-level norm-image argument (`tateProfiniteπ_factors_inclusion`,
`class-formations-5-2-1`; values land in `universalNorms ⊆ A(U)`) together with
the compact/cofiltered inverse-limit machinery (`UniversalNormLimits`,
`universalNorms_limit_surjective`, Mathlib's Mittag-Leffler exactness).  Proof
deferred to `class-formations-5-2-2-2-1-1`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:flexibility (level-compact hypothesis, i ≤ -2)
theorem flexibilityLimit_mono_of_inclusion (F : FlexibleFamily A)
    (hlc : IsLevelCompact A)
    -- blueprint.tex cf:flexibility (A(U) closed submodule, i ≤ -2)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {i : ℤ} (hi : i ≤ -1) (hi2 : i ≤ -2)
    {Z : ModuleCat.{u} k} (a : Z ⟶ F.flexibilityLimit i hi)
    (h : ∀ U : OpenNormalSubgroup G,
      a ≫ F.flexibilityLimitπ i hi U
          ≫ (tateCohomologyFunctor i).map (F.inclusion U) = 0) :
    a = 0 := by
  -- It suffices to show each limit-leg component `a ≫ flexibilityLimitπ i hi U`
  -- vanishes; then `limit.hom_ext` (the flexibility limit is a `limit`) forces
  -- `a = 0`.
  have key : ∀ U : OpenNormalSubgroup G, a ≫ F.flexibilityLimitπ i hi U = 0 := by
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    -- For the thread `t = a z`, each `U`-component dies after the layerwise
    -- inclusion, so the cone-compatible bridge forces each component to be `0`.
    have hthread : ∀ V : OpenNormalSubgroup G,
        ((tateCohomologyFunctor i).map (F.inclusion V)).hom
            ((F.flexibilityLimitπ i hi V).hom (a.hom z)) = 0 := by
      intro V
      exact congrArg (fun m => (ModuleCat.Hom.hom m) z) (h V)
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
    exact F.flexibilityLimitπ_hom_eq_zero_of_inclusion hlc hcl hi hi2 (a.hom z) hthread U
  -- Assemble across the limit cone.
  apply limit.hom_ext
  intro U
  exact (key U).trans zero_comp.symm

/-- **The flexibility comparison is a monomorphism in degrees `i ≤ -2`**
(`\label{cf:flexibility}`, blueprint.tex ~7360–7378): a thread of the `A(U)`-limit
that maps to `0` in the `A^U`-Tate limit is already `0`, i.e. the comparison
`flexibilityLimit i hi ⟶ tateProfinite A i` is injective.  This is the injective
half of "the inverse limit may be formed over `A(U)` in place of `A^U`" and rests
on exactness of `varprojlim` on compact groups.

Assembled from the limit-level injectivity `flexibilityLimit_mono_of_inclusion`
by the `limit.hom_ext` reduction the blueprint spells out: a morphism `a` killed
by `flexibilityComparison` has, for each `U`,
`a ≫ flexibilityLimitπ U ≫ map (inclusion U)
  = a ≫ flexibilityComparison ≫ tateProfiniteπ U = 0`
(via `flexibilityLimitπ_comp_inclusion`), so the infra lemma forces `a = 0`. -/
-- blueprint.tex cf:flexibility (thread-level norm-image argument, i ≤ -2)
-- blueprint.tex cf:flexibility (level-compact hypothesis, i ≤ -2)
theorem flexibilityComparison_mono_le_negTwo (F : FlexibleFamily A)
    (hlc : IsLevelCompact A)
    -- blueprint.tex cf:flexibility (A(U) closed submodule, i ≤ -2)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {i : ℤ} (hi : i ≤ -1) (hi2 : i ≤ -2) :
    Mono (F.flexibilityComparison i hi) := by
  rw [Preadditive.mono_iff_cancel_zero]
  intro Z a ha
  refine F.flexibilityLimit_mono_of_inclusion hlc hcl hi hi2 a (fun U => ?_)
  rw [F.flexibilityLimitπ_comp_inclusion i hi U, ← Category.assoc, ha, zero_comp]

/- **Existence of a section** and **iso for `i ≤ -2`** of the flexibility
comparison (`\label{cf:flexibility}`, blueprint.tex ~7360–7378): both
`exists_flexibilityComparison_section` and `flexibilityComparison_isIso_le_negTwo`
consume the epi half `flexibilityComparison_epi_le_negTwo`, whose proof lives
downstream in `FlexibilityEpiFibreSystem` (it needs the compact fibre-Kőnig
extractor there).  To avoid an import cycle they are relocated to that module,
with identical statements and hypotheses; `TateLES` imports it directly. -/
-- blueprint.tex cf:flexibility (thread-level norm-image argument, i ≤ -2)

/- **Flexibility comparison is an isomorphism in degrees `i ≤ -2`**
(`\label{cf:flexibility}`, blueprint.tex ~7360–7378).  For `i ≤ -2` each layer
`Θⁱ(G/U, A^U)` is cocycles-mod-coboundaries on the complete standard complex
(`foundations:tate-def`).  The key *thread-level* property of the deflation/norm
transition maps `Norm_{U/V} : A^V → A^U` is that a compatible thread in
`varprojlim_V C^•(G/V, A^V)` has `U`-component whose values are simultaneous
norm-images `Norm_{U/V}(a_V)` from every `V ⊆ U`, hence lie in
`⋂_{V ⊆ U} Norm_{U/V} A^V = N_U A = universalNorms ⊆ A(U)`
(`cf:universal-norms-lc`, `ClassFieldTheory.universalNorms`,
`mem_universalNorms`).  Therefore the inverse-limit cochains already take values
in `A(U)`, so the limit over `A(U)` and over `A^U` coincide and the comparison
`F.flexibilityComparison i hi` is an iso.  Uses exactness of `varprojlim` on
compact groups.

Proof decomposed into `class-formations-5-2-1` (the thread-level norm-image
bridge lemma: each `tateProfinite` `U`-leg factors through `F.inclusion U`, via
`UniversalNormLimits`/`universalNorms`) and `class-formations-5-2-2` (assembling
`IsIso` from that factorization); genuinely a separate infrastructure
obstruction.  Relocated to `FlexibilityEpiFibreSystem` (see the note above the
`exists_flexibilityComparison_section` stub) to break the import cycle with the
fibre-Kőnig extractor. -/
end FlexibleFamily

end FlexibilityNormImage

end ClassFieldTheory
