/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateDeltaZeroConcrete


/-!
# Part 9 (general `k`): the `IsDiscrete`-free degree-`0` connecting map `δ⁰`

This module supplies the **general-`CommRing`-`k`, `UNSurjHyp`-based** degree-`0`
connecting map of the level-compact Tate long exact sequence, blueprint
`\label{cf:tate-les-lc}`(ii)/(iii) (blueprint.tex ~7548–7642).

The existing concrete seam `tateδ0` (`TateDeltaZeroConcrete.lean`) is stated only
for `A' A A'' : Rep ℤ G` (`G : Type`) and under the surjectivity hypothesis
`LevelCompactSurjHyp` (flagged incorrect in `UNSurjectivityColumn.lean`).  The
general two-sided assembly `tateLES_twoSided_unbounded`
(`TateLESStatementTwoSided.lean`) keeps an *arbitrary* base ring `CommRing k`,
drops the extra `IsDiscrete A` on the middle term, and uses the honest per-layer
`UNSurjHyp A A'' j`.  This module builds the seam boundary usable for that family.

## What is reused, and why this is not a strengthening

* The whole `Seam`/`SeamGlobal` machinery (`seamGlobal`, `seamGlobalVal(_eq)`,
  `seamLayerClass`, the independence lemmas, `seamGlobal_apply`,
  `seamGlobal_eq_zero_of_exists_isGInvariant_lift`) is **already** general-`k`
  (`variable {k G : Type u} [CommRing k]`) in `TateDeltaZeroConcrete.lean`.
* The `IsDiscrete A` needed internally by `seamLayerLift` (to lift a `G`-fixed
  `m'' ∈ (A'')^G` to a finite layer) is supplied by `hA.isDiscrete`
  (`IsLevelCompact.isDiscrete`, `LevelCompact.lean`): blueprint
  `cf:level-compact` *defines* level-compact modules as **discrete** `G`-modules,
  so this is faithful, not a hypothesis strengthening.  No `IsDiscrete` appears in
  the signatures below.
* The descent kernel-containment uses `universalNorms_map_surjective_unSurjHyp`
  (`UNMapSurjective.lean`, `UNSurjHyp`-based), and the degree-`0` inverse-limit
  model uses the general-`k` siblings
  `tateZeroFromInvariantsToInvLimGen`/`tateZeroFromInvariantsGen` /
  `tateProfinite_zero_addEquiv_invLimGen` (`Module ℤ`-diamond-free for general
  `k`; `TateZeroInvariantsSurjection.lean`, `TateProfiniteZeroInvLim.lean`).

## Deliverables

* `tateδ0Gen` — the general-`k`, `IsDiscrete`-free degree-`0` boundary
  `δ⁰ : Θ⁰(G,A'') ⟶ Θ¹(G,A')`, genuine data (no `sorry`/`Classical.choice` in the
  map), the descent of `seamGlobal` through the compact-invariants surjection
  `q₀ = tateZeroFromInvariantsGen A''`.  Its defining property
  `δ⁰(q₀ m'') = seamGlobal m''` is `tateδ0Gen_tateZeroFromInvariantsGen`.
* `tateLESMapj_comp_tateδ0Gen`, `tateδ0Gen_comp_tateLESMapι` — the two
  composite-zero certificates at `n = 0`.

## Remaining separable sub-lemmas (proof child tasks)

The assembly (`tateδ0Gen` and the two composite-zeros) is `sorry`-free.  One
genuinely separable general-`k` fact is still consumed as a stated helper with its
own proof task:

* `tateZeroFromInvariantsGen_map_smul` — `k`-linearity of `q₀`
  (`class-formations-6-5-5-4-2-1-4-1-1-1-1-1`): the general-`k` inverse-limit
  siblings are stated additively; `k`-linearity of `q₀` upgrades the additive
  descent to a `ModuleCat k` morphism.

The degree-`0` naturality helper
`tateProfiniteMap_zero_tateZeroFromInvariantsGen`
(`class-formations-6-5-5-4-2-1-4-1-1-1-1-2`) is now proven `sorry`-free (the
general-`k` port of `tateProfiniteMap_zero_tateZeroFromInvariants`, via the
layer-`V` inverse-limit route through `tateProfiniteLayerZeroIsoAddGen`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology
open Representation

namespace ClassFieldTheory

universe u

section GenK

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
variable {A' A A'' : Rep k G}

omit [TotallyDisconnectedSpace G] in
/-- Pointwise action of the general-`k` quotient transport
`tateProfiniteLayerZeroQuotEquivGen` on a `mkQ` coset: the class of `y ∈ (A^V)^{G/V}`
goes to the class of its image `invariantsOfInvariantsEquiv A V y ∈ A^G`.  The junction
lemma consumers use instead of unfolding the transport (the `Submodule`-quotient and
`AddSubgroup`-quotient spellings, and the linear and additive invariants-of-invariants
equivalences, agree here by definition). -/
theorem tateProfiniteLayerZeroQuotEquivGen_mkQ (A : Rep k G) (V : OpenNormalSubgroup G)
    (y : (Rep.quotientToInvariants A (V : Subgroup G)).ρ.invariants) :
    tateProfiniteLayerZeroQuotEquivGen A V
        ((normSubmodule (Rep.quotientToInvariants A (V : Subgroup G))).mkQ y)
      = (QuotientAddGroup.mk (invariantsOfInvariantsEquiv A (V : Subgroup G) y)
          : ↥(A.ρ.invariants) ⧸ normFiltration A V) :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- Pointwise action of the inverse transport `(tateProfiniteLayerZeroQuotEquivGen A V).symm`
on a coset: the class of `n ∈ A^G` goes to the `mkQ` class of its preimage under the
invariants-of-invariants identification (the inverse junction of
`tateProfiniteLayerZeroQuotEquivGen_mkQ`). -/
theorem tateProfiniteLayerZeroQuotEquivGen_symm_mk (A : Rep k G) (V : OpenNormalSubgroup G)
    (n : A.ρ.invariants) :
    (tateProfiniteLayerZeroQuotEquivGen A V).symm
        (QuotientAddGroup.mk n : ↥(A.ρ.invariants) ⧸ normFiltration A V)
      = (normSubmodule (Rep.quotientToInvariants A (V : Subgroup G))).mkQ
          ((invariantsOfInvariantsEquiv A (V : Subgroup G)).symm n) :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **`k`-linearity of the compact-invariants coset map `q₀`** (separable helper;
proof child `class-formations-6-5-5-4-2-1-4-1-1-1-1-1`).  The general-`k`
inverse-limit siblings `tateZeroFromInvariantsToInvLimGen`/`tateZeroFromInvariantsGen`
are stated as *additive* maps (the `invLim` model is built through
`tateProfinite_zero_addEquiv_invLimGen`, an `AddEquiv`); this lemma records that
`q₀ = tateZeroFromInvariantsGen A` is in fact `k`-linear, which upgrades the
additive seam descent to a genuine `ModuleCat k` morphism `δ⁰`. -/
-- blueprint.tex cf:tate-les-lc (ii) (`q₀ : (A)^G ↠ Θ⁰(G,A)` is `k`-linear, general k)
-- Long proof (≈58 lines, PORT_STANDARD rule 7).  Necessary?  Yes: `q₀` is defined through the
-- additive inverse-limit model, so `k`-linearity is checked layerwise — joint injectivity of
-- the legs `π_U`, the coset image of each leg, and a `k`-linear formula for it.  General lemma?
-- The joint-injectivity step is the general-`k` analogue of the ℤ-side argument and has a
-- single user here; the layer bridge is the existing `tateProfiniteπ_layerZeroIsoGen_hom_apply`.
-- Strategy: componentwise, not circular.
theorem tateZeroFromInvariantsGen_map_smul (A : Rep k G) (c : k) (m : (A.ρ).invariants) :
    tateZeroFromInvariantsGen A (c • m) = c • tateZeroFromInvariantsGen A m := by
  -- **Joint injectivity** of the `k`-linear projection legs `π_U`.  Two elements of
  -- `tateProfinite A 0` agree once all their layer components `π_U` agree: transport
  -- through the additive `equiv`, check the inverse-limit family componentwise, and
  -- collapse via the leg-compatibility lemma `tateProfiniteπ_layerZeroIsoGen_hom_apply`.
  have hinj : ∀ x y : ↥(tateProfinite A 0),
      (∀ U : OpenNormalSubgroup G,
          (tateProfiniteπ A 0 (le_refl 0) U) x = (tateProfiniteπ A 0 (le_refl 0) U) y) →
        x = y := by
    intro x y h
    apply (tateProfinite_zero_addEquiv_invLimGen A).injective
    apply Subtype.ext
    funext U
    rw [← invLimEvalGen_apply, ← invLimEvalGen_apply,
      ← tateProfiniteπ_layerZeroIsoGen_hom_apply,
      ← tateProfiniteπ_layerZeroIsoGen_hom_apply, h U]
  -- Image, under the additive per-layer iso, of the leg `π_U` applied to `q₀ n`: it is
  -- exactly the coset `[n] ∈ A^G / B_U`.
  have himg : ∀ (U : OpenNormalSubgroup G) (n : (A.ρ).invariants),
      (tateProfiniteLayerZeroIsoAddGen A U).hom
          ((tateProfiniteπ A 0 (le_refl 0) U) (tateZeroFromInvariantsGen A n))
        = (QuotientAddGroup.mk (n : ↥(A.ρ.invariants))
            : ↥(A.ρ.invariants) ⧸ normFiltration A U) := by
    intro U n
    rw [tateProfiniteπ_layerZeroIsoGen_hom_apply, tateZeroFromInvariantsGen_apply,
      AddEquiv.apply_symm_apply, invLimEvalGen_apply, tateZeroFromInvariantsToInvLimGen_coe]
  -- **`k`-linear component formula.**  On the layer `U`, `π_U (q₀ n)` is the fully
  -- `k`-linear expression `zeroIso.inv (mkQ ((invariants-of-invariants)⁻¹ n))`.
  -- Proved by injectivity of the per-layer iso: both sides map to the coset `[n]`.
  have hfU : ∀ (U : OpenNormalSubgroup G) (n : (A.ρ).invariants),
      (tateProfiniteπ A 0 (le_refl 0) U) (tateZeroFromInvariantsGen A n)
        = (tateCohomologyZeroIso (Rep.quotientToInvariants A (U : Subgroup G))).inv
            ((normSubmodule (Rep.quotientToInvariants A (U : Subgroup G))).mkQ
              ((invariantsOfInvariantsEquiv A (U : Subgroup G)).symm n)) := by
    intro U n
    have h2 : (tateProfiniteLayerZeroIsoAddGen A U).hom
          ((tateCohomologyZeroIso (Rep.quotientToInvariants A (U : Subgroup G))).inv
            ((normSubmodule (Rep.quotientToInvariants A (U : Subgroup G))).mkQ
              ((invariantsOfInvariantsEquiv A (U : Subgroup G)).symm n)))
        = (QuotientAddGroup.mk (n : ↥(A.ρ.invariants))
            : ↥(A.ρ.invariants) ⧸ normFiltration A U) := by
      rw [tateProfiniteLayerZeroIsoAddGen_hom_apply,
        (tateCohomologyZeroIso (Rep.quotientToInvariants A (U : Subgroup G))).inv_hom_id_apply,
        tateProfiniteLayerZeroQuotEquivGen_mkQ, LinearEquiv.apply_symm_apply]
    have hcancel := (himg U n).trans h2.symm
    have hc := congrArg (tateProfiniteLayerZeroIsoAddGen A U).inv hcancel
    rwa [(tateProfiniteLayerZeroIsoAddGen A U).hom_inv_id_apply,
      (tateProfiniteLayerZeroIsoAddGen A U).hom_inv_id_apply] at hc
  -- Componentwise `k`-linearity: `π_U (q₀ (c • m)) = c • π_U (q₀ m)`, via the `k`-linear
  -- formula and `map_smul` of each `k`-linear constituent.
  have hcU : ∀ U : OpenNormalSubgroup G,
      (tateProfiniteπ A 0 (le_refl 0) U) (tateZeroFromInvariantsGen A (c • m))
        = c • (tateProfiniteπ A 0 (le_refl 0) U) (tateZeroFromInvariantsGen A m) := by
    intro U
    rw [hfU U (c • m), hfU U m]
    simp only [map_smul]
  -- Assemble: joint injectivity plus componentwise linearity.
  refine hinj _ _ (fun U => ?_)
  rw [hcU U, map_smul]

omit [TotallyDisconnectedSpace G] in
/-- **General-`k` degree-`0` naturality** (separable helper; proof child
`class-formations-6-5-5-4-2-1-4-1-1-1-1-2`).  The same-degree profinite map
`Θ⁰(j) = tateLESMapj A A'' j 0` intertwines the compact-invariants coset maps
`q_A`/`q_{A''}` with the coefficient map `j` on invariants:
`Θ⁰(j)(q_A m) = q_{A''}(j m)`.  General-`k` port of
`tateProfiniteMap_zero_tateZeroFromInvariants`. -/
-- blueprint.tex cf:tate-les-lc (ii) (naturality `Θ⁰(j)∘q_A = q_A''∘(j on invariants)`, general k)
-- Long proof (≈56 lines, PORT_STANDARD rule 7).  Necessary?  Yes: the general-`k` twin of
-- TateDeltaZeroConcrete's `tateProfiniteMap_zero_tateZeroFromInvariants` (same answer there):
-- the inverse-limit model forces a componentwise comparison, the left side through the
-- profinite map's projection compatibility and the layer naturality of the degree-`0`
-- identification, the right side through the definition of `tateZeroFromInvariantsGen`.
-- General lemma?  The two halves compute different maps with one user each; the shared layer
-- bridge is already `tateProfiniteπ_layerZeroIsoGen_hom_apply`.  Strategy: not circular.
theorem tateProfiniteMap_zero_tateZeroFromInvariantsGen
    (j : A ⟶ A'') (m : (A.ρ).invariants)
    (hinv : j.hom (m : A) ∈ (A''.ρ).invariants) :
    (tateLESMapj A A'' j 0).hom (tateZeroFromInvariantsGen A m)
      = tateZeroFromInvariantsGen A'' ⟨j.hom (m : A), hinv⟩ := by
  set X0 := tateZeroFromInvariantsGen A m with hX0
  set mjm : A''.ρ.invariants := ⟨j.hom (m : A), hinv⟩ with hmjm
  -- Reduce to a componentwise equality in the general-`k` inverse-limit model.
  apply (tateProfinite_zero_addEquiv_invLimGen A'').injective
  apply Subtype.ext
  funext V
  -- Layer value of `q_A m` at `V`: `[m]` (the canonical `A^G/B_V` coset).
  have hzA : (tateProfiniteLayerZeroIsoAddGen A V).hom
        ((tateProfiniteπ A 0 (le_refl 0) V) X0)
      = QuotientAddGroup.mk (m : A.ρ.invariants) := by
    rw [tateProfiniteπ_layerZeroIsoGen_hom_apply A V X0, invLimEvalGen_apply, hX0,
      tateZeroFromInvariantsGen_apply, AddEquiv.apply_symm_apply,
      tateZeroFromInvariantsToInvLimGen_coe]
  -- Consequently `π_A X0 = (layerIsoAddGen A V).inv [m]`.
  have hzAinv : (tateProfiniteπ A 0 (le_refl 0) V) X0
      = (tateProfiniteLayerZeroIsoAddGen A V).inv
          (QuotientAddGroup.mk (m : A.ρ.invariants)) := by
    rw [← hzA]
    exact ((tateProfiniteLayerZeroIsoAddGen A V).hom_inv_id_apply _).symm
  -- RHS `V`-component: `[j m] = [mjm]`.
  have hRHS : (tateProfinite_zero_addEquiv_invLimGen A''
        (tateZeroFromInvariantsGen A'' mjm)).1 V
      = QuotientAddGroup.mk mjm := by
    rw [tateZeroFromInvariantsGen_apply, AddEquiv.apply_symm_apply,
      tateZeroFromInvariantsToInvLimGen_coe]
  -- LHS `V`-component: also `[mjm]`, via layer-`V` naturality of the coefficient map.
  have hLHS : (tateProfinite_zero_addEquiv_invLimGen A''
        ((tateLESMapj A A'' j 0).hom X0)).1 V
      = QuotientAddGroup.mk mjm := by
    rw [← invLimEvalGen_apply,
      ← tateProfiniteπ_layerZeroIsoGen_hom_apply A'' V ((tateLESMapj A A'' j 0).hom X0)]
    -- Projection compatibility of the profinite map at `V` (`tateLESMapj = tateProfiniteMap`).
    have hcompπ : (tateProfiniteπ A'' 0 (le_refl 0) V)
          ((tateProfiniteMap A A'' j 0).hom X0)
        = ((tateCohomologyFunctor 0).map (fixedRepMap A A'' j (V : Subgroup G)))
            ((tateProfiniteπ A 0 (le_refl 0) V) X0) := by
      have h := congrArg (fun mm => (ModuleCat.Hom.hom mm) X0)
        (tateProfiniteMap_comp_π A A'' j 0 (le_refl (0 : ℤ)) V)
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h
    change (tateProfiniteLayerZeroIsoAddGen A'' V).hom
        ((tateProfiniteπ A'' 0 (le_refl 0) V) ((tateProfiniteMap A A'' j 0).hom X0)) = _
    rw [hcompπ, hzAinv, tateProfiniteLayerZeroIsoAddGen_inv_apply,
      tateProfiniteLayerZeroIsoAddGen_hom_apply, tateProfiniteLayerZeroQuotEquivGen_symm_mk]
    -- Collapse `zeroIso(A'').hom ∘ (map coeff) ∘ zeroIso(A).inv` to `mapQ (coeff)`.
    have hconj := congrArg (fun mm => ModuleCat.Hom.hom mm
        ((normSubmodule (Rep.quotientToInvariants A (V : Subgroup G))).mkQ
          ((invariantsOfInvariantsEquiv A (V : Subgroup G)).symm m)))
        (tateCohomologyFunctor_map_zero_conj (fixedRepMap A A'' j (V : Subgroup G)))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hconj
    rw [hconj, Submodule.mkQ_apply, Submodule.mapQ_apply, ← Submodule.mkQ_apply,
      tateProfiniteLayerZeroQuotEquivGen_mkQ]
    -- Reduce the quotient-transport bookkeeping to a representative equality.
    refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
    rw [invariantsOfInvariantsEquiv_coeffInvariantsMap, coeffInvariantsMapG_coe,
      LinearEquiv.apply_symm_apply, hmjm]
  rw [hLHS, hRHS]

omit [TotallyDisconnectedSpace G] in
/-- **General-`k` layer projection of a compact-invariants class is its `H⁰`/invariants
layer class** (general-`k` sibling of `layerProjZero_tateZeroFromInvariants`;
blueprint.tex cf:tate-les-lc (iii), ~7615–7642).  For a `G`-fixed representative
`m''`, the degree-`0` layer projection `layerProjZero A'' U` of the general-`k`
compact-invariants coset class `tateZeroFromInvariantsGen A'' m''` equals the
finite-layer `Ĥ⁰`-class of `m''` at the layer `U`, i.e. the image under the tying
surjection `H⁰ ↠ Ĥ⁰` (`tateH0ToTateZero`) of the `H⁰`-class
`(H0Iso).inv (layerInvariant m'')`.

Route mirrors the ℤ proof but through the general-`k` additive inverse-limit iso
`tateProfiniteLayerZeroIsoAddGen`: `hzAinv` computes `π_U(q₀ m'')` as
`(layerIsoAddGen A'' U).inv [m'']` exactly as in
`tateProfiniteMap_zero_tateZeroFromInvariantsGen`; unfolding via
`tateProfiniteLayerZeroIsoAddGen_inv_apply` and identifying
`H0Iso.inv ≫ tateH0ToTateZero = tateZeroπ` (`H0Iso_inv_comp_tateH0ToTateZero`)
reduces both sides to `tateCohomologyZeroIso.inv` applied to the same coset
`[layerInvariant A'' U m'']`. -/
-- blueprint.tex cf:tate-les-lc (iii)
-- (π_U of a compact-invariants class = its layer H0 class, gen k)
theorem layerProjZero_tateZeroFromInvariantsGen (A'' : Rep k G)
    (U : OpenNormalSubgroup G) (m'' : (A''.ρ).invariants) :
    layerProjZero A'' U (tateZeroFromInvariantsGen A'' m'')
      = (TateCohomology.tateH0ToTateZero (Rep.quotientToInvariants A'' (U : Subgroup G))).hom
          ((groupCohomology.H0Iso (Rep.quotientToInvariants A'' (U : Subgroup G))).inv.hom
            (layerInvariant A'' U m'')) := by
  -- Layer-`U` component of `q₀ m''` in the general-`k` inverse-limit model.
  have hzA : (tateProfiniteLayerZeroIsoAddGen A'' U).hom
        ((tateProfiniteπ A'' 0 (le_refl 0) U) (tateZeroFromInvariantsGen A'' m''))
      = QuotientAddGroup.mk (m'' : A''.ρ.invariants) := by
    rw [tateProfiniteπ_layerZeroIsoGen_hom_apply A'' U _, invLimEvalGen_apply,
      tateZeroFromInvariantsGen_apply, AddEquiv.apply_symm_apply,
      tateZeroFromInvariantsToInvLimGen_coe]
  have hzAinv : (tateProfiniteπ A'' 0 (le_refl 0) U) (tateZeroFromInvariantsGen A'' m'')
      = (tateProfiniteLayerZeroIsoAddGen A'' U).inv
          (QuotientAddGroup.mk (m'' : A''.ρ.invariants)) := by
    rw [← hzA]
    exact ((tateProfiniteLayerZeroIsoAddGen A'' U).hom_inv_id_apply _).symm
  rw [layerProjZero_apply, hzAinv, tateProfiniteLayerZeroIsoAddGen_inv_apply]
  -- RHS: `(H0Iso).inv ≫ tateH0ToTateZero = tateZeroπ`.
  have hbridge := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (ContinuousCohomology.H0Iso_inv_comp_tateH0ToTateZero
      (Rep.quotientToInvariants A'' (U : Subgroup G)))) (layerInvariant A'' U m'')
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hbridge
  rw [hbridge]
  -- Both sides are `tateCohomologyZeroIso.inv` of the same coset `[layerInvariant m'']`.
  simp only [ContinuousCohomology.tateZeroπ, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_ofHom, tateProfiniteLayerZeroQuotEquivGen]
  congr 1

/-- **The global seam map kills the universal norms, `UNSurjHyp` form** (the
general-`k`, `IsDiscrete`-free descent hypothesis).  General-`k`,
`UNSurjHyp`-based port of `seamGlobal_eq_zero_of_mem_universalNorms`: the lift of
the universal norm `m''` to a `G`-invariant `u ∈ N_G A` is produced by
`universalNorms_map_surjective_unSurjHyp` (the honest per-layer surjectivity)
instead of `universalNorms_map_surjective` (whole-group `LevelCompactSurjHyp`). -/
-- blueprint.tex cf:tate-les-lc (the seam map kills `N_G A''`, general k / UNSurjHyp, ~7602)
theorem seamGlobal_eq_zero_of_mem_universalNorms_unSurjHyp
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact)
    (m'' : (A''.ρ).invariants)
    (hUN : (m'' : A''.V) ∈ universalNorms A'') :
    seamGlobal i j hij hexact hmono hA.isDiscrete hSE m'' = 0 := by
  -- Lift the universal norm `m''` to a `G`-invariant universal norm `u ∈ N_G A`.
  obtain ⟨u, huUN, hju⟩ :=
    universalNorms_map_surjective_unSurjHyp hA hA'' j hj h m''.val hUN
  have huG : ∀ g : G, A.ρ g u = u := mem_universalNorms_isInvariant huUN
  -- Compute `seamGlobal m''` from any lift datum `(U, m)` of `m''`.
  obtain ⟨U, m, hjm, hmU⟩ := seamLayerLift i j hij hA.isDiscrete hSE m''.val
  have hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m := fun g => by rw [hjm]; exact m''.2 g
  rw [seamGlobal_apply,
    seamGlobalVal_eq i j hij hexact hmono hA.isDiscrete hSE m'' U m hmU hfix hjm]
  -- The `G`-fixed lift `u` of `m''` forces the inflated seam class to vanish.
  set U₀ : OpenNormalSubgroup G := topOpenNormal with hU₀
  have hmU₀ : u ∈ invariants (A.ρ.comp (U₀ : Subgroup G).subtype) :=
    (Representation.mem_invariants _ _).2 (fun g => huG g)
  exact layerInfl_seamLayerClass_eq_zero_of_exists_isGInvariant_lift
    i j hexact hmono U m hmU hfix U₀ u hmU₀ huG (hjm.trans hju.symm)

/-- **The descent hypothesis for `δ⁰`, general `k`.**  The kernel of the
inverse-limit coset map `q₀ = tateZeroFromInvariantsToInvLimGen A''` is contained
in the kernel of the global seam map `seamGlobal`.  General-`k` port of
`seamGlobal_ker_le`, using `tateZeroFromInvariantsToInvLimGen_ker`
(`ker q₀ = N_G A''`) and `seamGlobal_eq_zero_of_mem_universalNorms_unSurjHyp`. -/
-- blueprint.tex cf:tate-les-lc (ii) (`ker q₀ = N_G A'' ⊆ ker seamGlobal`, general k, ~7602–7612)
theorem seamGlobal_ker_leGen
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact) :
    (tateZeroFromInvariantsToInvLimGen A'').ker ≤
      (seamGlobal i j hij hexact hmono hA.isDiscrete hSE).toAddMonoidHom.ker := by
  intro m hm
  rw [tateZeroFromInvariantsToInvLimGen_ker] at hm
  simp only [AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe,
    Submodule.coe_subtype, Submodule.mem_toAddSubgroup] at hm
  rw [AddMonoidHom.mem_ker, LinearMap.toAddMonoidHom_coe]
  exact seamGlobal_eq_zero_of_mem_universalNorms_unSurjHyp i j hij hexact hmono
    hA hA'' hj h hSE m hm

/-- **The additive degree-`0` seam descent** (the underlying `AddMonoidHom` of
`δ⁰`).  The descent of the global seam map `seamGlobal` through the general-`k`
compact-invariants surjection `q₀ = tateZeroFromInvariantsToInvLimGen A''`,
identified with `Θ⁰(G,A'')` via `tateProfinite_zero_addEquiv_invLimGen`. -/
-- blueprint.tex cf:tate-les-lc (ii) (additive part of the degree-`0` boundary `δ⁰`, general k)
noncomputable def tateδ0GenAdd
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact) :
    ↥(tateProfinite A'' 0) →+ ↥(tateProfinite A' 1) :=
  (QuotientAddGroup.lift (tateZeroFromInvariantsToInvLimGen A'').ker
      (seamGlobal i j hij hexact hmono hA.isDiscrete hSE).toAddMonoidHom
      (seamGlobal_ker_leGen i j hij hexact hmono hA hA'' hj h hSE)).comp
    ((QuotientAddGroup.quotientKerEquivOfSurjective
        (tateZeroFromInvariantsToInvLimGen A'')
        (tateZeroFromInvariantsToInvLimGen_surjective A'' hA'')).symm.toAddMonoidHom.comp
      (tateProfinite_zero_addEquiv_invLimGen A'').toAddMonoidHom)

/-- Pointwise unfolding of `tateδ0GenAdd`: the descended seam applied through the
quotient-kernel and inverse-limit identifications.  The interface consumers use instead
of unfolding the definition. -/
theorem tateδ0GenAdd_apply
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact) (x : ↥(tateProfinite A'' 0)) :
    tateδ0GenAdd i j hij hexact hmono hA hA'' hj h hSE x
      = QuotientAddGroup.lift (tateZeroFromInvariantsToInvLimGen A'').ker
          (seamGlobal i j hij hexact hmono hA.isDiscrete hSE).toAddMonoidHom
          (seamGlobal_ker_leGen i j hij hexact hmono hA hA'' hj h hSE)
        ((QuotientAddGroup.quotientKerEquivOfSurjective
            (tateZeroFromInvariantsToInvLimGen A'')
            (tateZeroFromInvariantsToInvLimGen_surjective A'' hA'')).symm
          ((tateProfinite_zero_addEquiv_invLimGen A'') x)) :=
  rfl

/-- **Descent identity for the additive seam** (element-wise recipe): the additive
descent applied to `q₀(m'') = tateZeroFromInvariantsGen A'' m''` is the seam value
`seamGlobal m''`.  General-`k` port of `tateδ0_tateZeroFromInvariants`. -/
-- blueprint.tex cf:tate-les-lc (ii) (`δ⁰ ∘ q₀ = seamGlobal`, general k)
theorem tateδ0GenAdd_tateZeroFromInvariantsGen
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact)
    (m'' : (A''.ρ).invariants) :
    tateδ0GenAdd i j hij hexact hmono hA hA'' hj h hSE
        (tateZeroFromInvariantsGen A'' m'')
      = seamGlobal i j hij hexact hmono hA.isDiscrete hSE m'' := by
  -- `equiv (q₀' m'') = tateZeroFromInvariantsToInvLimGen m''` since `q₀' = equiv.symm ∘ q_invlim`.
  have hgen : (tateProfinite_zero_addEquiv_invLimGen A'')
        (tateZeroFromInvariantsGen A'' m'')
      = tateZeroFromInvariantsToInvLimGen A'' m'' := by
    rw [tateZeroFromInvariantsGen_apply, AddEquiv.apply_symm_apply]
  -- `keq.symm (q_invlim m'') = mk m''`.
  have hk : (QuotientAddGroup.quotientKerEquivOfSurjective
        (tateZeroFromInvariantsToInvLimGen A'')
        (tateZeroFromInvariantsToInvLimGen_surjective A'' hA'')).symm
        (tateZeroFromInvariantsToInvLimGen A'' m'')
      = (QuotientAddGroup.mk m''
          : _ ⧸ (tateZeroFromInvariantsToInvLimGen A'').ker) := by
    rw [AddEquiv.symm_apply_eq]
    exact (QuotientAddGroup.kerLift_mk _ _).symm
  rw [tateδ0GenAdd_apply, hgen, hk, QuotientAddGroup.lift_mk, LinearMap.toAddMonoidHom_coe]

/-- **`k`-linearity of the additive seam descent.**  Using surjectivity of
`q₀ = tateZeroFromInvariantsGen A''` (level compactness of `A''`), the descent
identity, and `k`-linearity of both `q₀`
(`tateZeroFromInvariantsGen_map_smul`) and `seamGlobal`. -/
-- blueprint.tex cf:tate-les-lc (ii) (`δ⁰` is `k`-linear, general k)
theorem tateδ0GenAdd_map_smul
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact)
    (c : k) (x : ↥(tateProfinite A'' 0)) :
    tateδ0GenAdd i j hij hexact hmono hA hA'' hj h hSE (c • x)
      = c • tateδ0GenAdd i j hij hexact hmono hA hA'' hj h hSE x := by
  obtain ⟨m'', rfl⟩ := tateZeroFromInvariantsGen_surjective A'' hA'' x
  rw [← tateZeroFromInvariantsGen_map_smul A'' c m'',
    tateδ0GenAdd_tateZeroFromInvariantsGen i j hij hexact hmono hA hA'' hj h hSE,
    tateδ0GenAdd_tateZeroFromInvariantsGen i j hij hexact hmono hA hA'' hj h hSE,
    map_smul]

/-- **The general-`k`, `IsDiscrete`-free degree-`0` connecting map**
`δ⁰ : Θ⁰(G,A'') ⟶ Θ¹(G,A')` (deliverable 1; blueprint.tex ~7585–7642,
`\label{cf:tate-les-lc}`(ii)).

For a short-exact `0 → A' →ⁱ A →ʲ A'' → 0` of level-compact `G`-modules over an
arbitrary `CommRing k`, under the honest per-layer surjectivity `UNSurjHyp A A'' j`
(and no `IsDiscrete A`), `δ⁰` is the descent of the global element-wise seam map
`seamGlobal : (A'')^G →ₗ Θ¹(G,A')` through the compact-invariants surjection
`q₀ = tateZeroFromInvariantsGen A''`.  Genuine data: no `sorry`/`Classical.choice`
in the map.  The `IsDiscrete A` needed internally is `hA.isDiscrete` (level-compact
modules are discrete, blueprint `cf:level-compact`).  As the blueprint stresses,
`δ⁰` need not be continuous. -/
-- blueprint.tex cf:tate-les-lc (ii)/(iii) (degree-0 seam, general k, IsDiscrete-free)
noncomputable def tateδ0Gen
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact) :
    tateProfinite A'' 0 ⟶ tateProfinite A' 1 :=
  ModuleCat.ofHom
    { toFun := tateδ0GenAdd i j hij hexact hmono hA hA'' hj h hSE
      map_add' := (tateδ0GenAdd i j hij hexact hmono hA hA'' hj h hSE).map_add
      map_smul' := fun c x => by
        -- `hi` is part of port-source's signature but not needed by the construction.
        have _ := hi
        rw [RingHom.id_apply]
        exact tateδ0GenAdd_map_smul i j hij hexact hmono hA hA'' hj h hSE c x }

/-- Pointwise unfolding of `tateδ0Gen`: its underlying map is the additive descent
`tateδ0GenAdd`.  The interface consumers use instead of unfolding the definition. -/
theorem tateδ0Gen_hom_apply
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact) (x : ↥(tateProfinite A'' 0)) :
    (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom x
      = tateδ0GenAdd i j hij hexact hmono hA hA'' hj h hSE x :=
  rfl

/-- **Defining property of `δ⁰`** (the element-wise descent recipe, general `k`).
For `m'' ∈ (A'')^G`, `δ⁰(q₀ m'') = seamGlobal m''`.  General-`k` sibling of
`tateδ0_tateZeroFromInvariants`. -/
-- blueprint.tex cf:tate-les-lc (ii) (`δ⁰ ∘ q₀ = seamGlobal`, general k)
@[simp]
theorem tateδ0Gen_tateZeroFromInvariantsGen
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact)
    (m'' : (A''.ρ).invariants) :
    (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom
        (tateZeroFromInvariantsGen A'' m'')
      = seamGlobal i j hij hexact hmono hA.isDiscrete hSE m'' := by
  rw [tateδ0Gen_hom_apply]
  exact tateδ0GenAdd_tateZeroFromInvariantsGen i j hij hexact hmono hA hA'' hj h hSE m''

omit [TotallyDisconnectedSpace G] in
/-- **Layer inclusion followed by `tateProfiniteMap`, degree `1`, general `k`.**  The
finite-layer inclusion `colimit.ι` into `tateProfinite A' 1` (through the identification
`tateProfinite_of_pos`), then the coefficient map, is the layer coefficient map followed by
the layer inclusion for `A`.  General-`k` sibling (at the literal degree `1`, the spelling
`layerInfl` uses) of `colimit_ι_comp_eqToHom_comp_tateProfiniteMap`, so that consumers never
unfold `tateProfinite` to cancel the `eqToHom` pair. -/
theorem colimit_ι_comp_eqToHom_comp_tateProfiniteMap_oneGen (i : A' ⟶ A)
    (U : (OpenNormalSubgroup G)ᵒᵖ) :
    colimit.ι (finiteLayerSystem A' 1) U
        ≫ eqToHom (tateProfinite_of_pos A' 1 (by norm_num)).symm
        ≫ tateProfiniteMap A' A i 1
      = (finiteLayerSystemNatTrans A' A i 1).app U
        ≫ colimit.ι (finiteLayerSystem A 1) U
        ≫ eqToHom (tateProfinite_of_pos A 1 (by norm_num)).symm := by
  rw [tateProfiniteMap_of_pos A' A i 1 (by norm_num), eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  exact ι_colimMap_assoc _ _ _

omit [TotallyDisconnectedSpace G] in
/-- **General-`k` naturality of finite-layer inflation under `Θ¹(i)`** (helper for
the composite-zero at `Θ¹(G,A')`).  General-`k` port of `layerInfl_naturality`. -/
-- blueprint.tex cf:tate-les-lc (iii) (naturality of `infl` under `Θ¹(i)`, general k)
theorem layerInfl_naturalityGen (i : A' ⟶ A) (U : OpenNormalSubgroup G)
    (c : (tateCohomologyFunctor (1 : ℤ)).obj (Rep.quotientToInvariants A' (U : Subgroup G))) :
    (tateProfiniteMap A' A i 1).hom (layerInfl A' U c)
      = layerInfl A U
          ((tateCohomologyFunctor (1 : ℤ)).map
            (fixedRepMap A' A i (U : Subgroup G)) c) := by
  have hmor :
      layerInfl A' U ≫ tateProfiniteMap A' A i 1
        = (tateCohomologyFunctor (1 : ℤ)).map
            (fixedRepMap A' A i (U : Subgroup G)) ≫ layerInfl A U := by
    have hnat :
        (tateCohomologyFunctor (1 : ℤ)).map
              (fixedRepMap A' A i (U : Subgroup G))
            ≫ (TateCohomology.tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants A (U : Subgroup G)) 1).hom
          = (TateCohomology.tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants A' (U : Subgroup G)) 1).hom
            ≫ (groupCohomology.functor k (G ⧸ (U : Subgroup G)) 1).map
                (fixedRepMap A' A i (U : Subgroup G)) :=
      TateCohomology.tateCohomologyFunctor_map_comp_isoGroupCohomology _ 1
    rw [layerInfl, layerInfl, Category.assoc, Category.assoc,
      colimit_ι_comp_eqToHom_comp_tateProfiniteMap_oneGen, finiteLayerSystemNatTrans_app]
    simp only [Opposite.unop_op]
    -- BUMP (Mathlib v4.36): `rw [reassoc_of% hnat]` now closes the goal by its own terminal
    -- `rfl`; the former explicit `exact (Category.assoc _ _ _).symm` is redundant.
    rw [reassoc_of% hnat]
  have hc := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hmor) c
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using hc

omit [TotallyDisconnectedSpace G] in
/-- **General-`k`: the seam class dies under `Θ¹(i)`** (helper for the
composite-zero at `Θ¹(G,A')`).  The pushed seam cocycle `σ ↦ i(σ•m − m) = σ•m − m`
is the coboundary of `m ∈ A^U`, so its class vanishes.  General-`k` port of
`tateCohomologyFunctor_one_map_seamLayerClass_eq_zero`. -/
-- blueprint.tex cf:tate-les-lc (ii) (`Θ¹(i)` kills the seam class, general k)
theorem tateCohomologyFunctor_one_map_seamLayerClass_eq_zeroGen (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (m : A.V)
    (hmU : m ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m) :
    (tateCohomologyFunctor (1 : ℤ)).map
        (fixedRepMap A' A i (U : Subgroup G))
        (seamLayerClass i j hexact hmono U m hmU hfix) = 0 := by
  have : NeZero (1 : ℕ) := ⟨one_ne_zero⟩
  rw [seamLayerClass]
  set φ := fixedRepMap A' A i (U : Subgroup G) with hφ
  set c := seamLayerCocycle i j hexact hmono U m hmU hfix with hc
  have hGmap :
      (groupCohomology.functor k (G ⧸ (U : Subgroup G)) 1).map φ
          (groupCohomology.H1π (Rep.quotientToInvariants A' (U : Subgroup G)) c) = 0 := by
    change groupCohomology.map (MonoidHom.id (G ⧸ (U : Subgroup G))) φ 1
        (groupCohomology.H1π (Rep.quotientToInvariants A' (U : Subgroup G)) c) = 0
    rw [groupCohomology.H1π_comp_map_apply, groupCohomology.H1π_eq_zero_iff]
    refine ⟨(⟨m, hmU⟩ : (Rep.quotientToInvariants A (U : Subgroup G)).V), ?_⟩
    funext q
    induction q using QuotientGroup.induction_on with
    | H g =>
      apply Subtype.ext
      rw [groupCohomology.d₀₁_hom_apply, groupCohomology.coe_mapCocycles₁]
      change A.ρ g m - m
          = i.hom.toLinearMap (seamPre i j hexact m hfix g)
      rw [seamPre_spec]
  have hnat := NatTrans.naturality_apply
    (TateCohomology.isoGroupCohomology (R := k) (G := G ⧸ (U : Subgroup G)) 1).inv φ
    (groupCohomology.H1π (Rep.quotientToInvariants A' (U : Subgroup G)) c)
  rw [hGmap, map_zero] at hnat
  exact hnat.symm

/-- **Composite-zero at `Θ⁰(G,A'')`** (deliverable 2; `\label{cf:tate-les-lc}`(ii),
degree `0`, general `k`).  `Θ⁰(j) ≫ δ⁰ = 0`.  General-`k` port of
`tateLESMapj_comp_tateδ0`: reduce to a `G`-fixed representative `m ∈ (A)^G`
(compact-invariants surjectivity), use degree-`0` naturality
`Θ⁰(j)(q_A m) = q_{A''}(j m)`, the descent identity, and the fact that `j m` has
the `G`-invariant lift `m`, so its seam value vanishes. -/
-- blueprint.tex cf:tate-les-lc (ii) (composite-zero at Θ⁰(G,A''), degree 0, general k)
theorem tateLESMapj_comp_tateδ0Gen
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact) :
    tateLESMapj A A'' j 0
        ≫ tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE = 0 := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  obtain ⟨m, rfl⟩ := tateZeroFromInvariantsGen_surjective A hA x
  have hmG : ∀ g : G, A.ρ g (m : A) = m := (A.ρ.mem_invariants _).1 m.2
  have hinv : j.hom (m : A) ∈ (A''.ρ).invariants :=
    (A''.ρ.mem_invariants _).2 (fun g => by
      rw [← Rep.hom_comm_apply j g (m : A), hmG g])
  -- `rw`, not `simp only`: the `simp only` proof term needed `tateδ0Gen`, `tateProfiniteMap`, …
  -- unfolded at default transparency (seamcheck: timeout at `.implicit`).
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
    tateProfiniteMap_zero_tateZeroFromInvariantsGen j m hinv,
    tateδ0Gen_tateZeroFromInvariantsGen i j hij hexact hmono hA' hA hA'' hi hj h hSE
      ⟨j.hom (m : A), hinv⟩]
  exact seamGlobal_eq_zero_of_exists_isGInvariant_lift i j hij hexact hmono hA.isDiscrete hSE
    ⟨j.hom (m : A), hinv⟩ (m : A) hmG rfl

/-- **Composite-zero at `Θ¹(G,A')`** (deliverable 2; `\label{cf:tate-les-lc}`(ii),
degree `0`, general `k`).  `δ⁰ ≫ Θ¹(i) = 0`.  General-`k` port of
`tateδ0_comp_tateLESMapι`: for any `x`, `δ⁰(x) = infl_U(seamLayerClass … U m)` at a
finite layer, and pushing that class through `Θ¹(i)` gives the coboundary of
`m ∈ A^U`, cohomologically trivial. -/
-- blueprint.tex cf:tate-les-lc (ii) (composite-zero at Θ¹(G,A'), degree 0, general k)
theorem tateδ0Gen_comp_tateLESMapι
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact) :
    tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE
        ≫ tateLESMapι A' A i 1 = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply]
  obtain ⟨m'', hmx⟩ := tateZeroFromInvariantsGen_surjective A'' hA'' x
  obtain ⟨U, m, hjm, hmU⟩ := seamLayerLift i j hij hA.isDiscrete hSE m''.val
  have hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m := fun g => by rw [hjm]; exact m''.2 g
  have hval : (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom x
      = layerInfl A' U (seamLayerClass i j hexact hmono U m hmU hfix) := by
    rw [← hmx,
      tateδ0Gen_tateZeroFromInvariantsGen i j hij hexact hmono hA' hA hA'' hi hj h hSE m'',
      seamGlobal_apply,
      seamGlobalVal_eq i j hij hexact hmono hA.isDiscrete hSE m'' U m hmU hfix hjm]
  rw [hval, show tateLESMapι A' A i 1 = tateProfiniteMap A' A i 1 from rfl,
    layerInfl_naturalityGen i U (seamLayerClass i j hexact hmono U m hmU hfix),
    tateCohomologyFunctor_one_map_seamLayerClass_eq_zeroGen i j hexact hmono U m hmU hfix,
    map_zero]

private theorem eqToHom_symm_applyGen {M N : ModuleCat k} (h : M = N) (a : M) :
    (eqToHom h.symm) ((eqToHom h) a) = a := by
  rw [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl, ModuleCat.id_apply]

/-- `eqToHom h a = 0 → a = 0` in `ModuleCat k` (the `eqToHom` is an isomorphism).  General-`k`
twin of TateDeltaZeroConcrete's `eq_zero_of_eqToHom_apply_eq_zero`. (Extracted from
`exists_seamPre_eq_coboundaryGen` and
`exists_refine_layerInfl_eq_of_coeff_layerInfl_eq_zeroGen`, PORT_STANDARD rule 7.) -/
private theorem eq_zero_of_eqToHom_apply_eq_zeroGen {M N : ModuleCat k} (h : M = N) (a : M)
    (ha : (eqToHom h) a = 0) : a = 0 := by
  subst h
  simpa using ha

omit [TotallyDisconnectedSpace G] in
/-- **Joint surjectivity of `layerInfl` onto `Θ¹(G,B)`** (helper for exactness at
`Θ¹(G,A')`; blueprint `\label{cf:tate-les-lc}`(iii), the inflation colimit).
Every class `y ∈ Θ¹(G,B) = H¹(G,B)` is inflated from a single finite layer:
there are `U` open normal and `c ∈ Ĥ¹(G/U,Bᵁ)` with `layerInfl B U c = y`.
Proved directly from `Concrete.colimit_exists_rep`, so it applies to the
level-compact (non finitely generated) modules `A'`, `A`, `A''` — unlike
`aColimitLayerιHom_jointly_surjective`, which needs `Module.Finite ℤ B`. -/
-- blueprint.tex cf:tate-les-lc (iii) (every class of Θ¹ is inflated from a finite layer)
theorem exists_eq_layerInflGen (B : Rep k G) (y : ↥(tateProfinite B 1)) :
    ∃ (U : OpenNormalSubgroup G)
      (c : (tateCohomologyFunctor (1 : ℤ)).obj
            (Rep.quotientToInvariants B (U : Subgroup G))),
      layerInfl B U c = y := by
  obtain ⟨jj, z, hz⟩ := Concrete.colimit_exists_rep (finiteLayerSystem B 1)
    ((eqToHom (tateProfinite_of_pos B 1 (by norm_num))) y)
  obtain ⟨U, rfl⟩ : ∃ U, Opposite.op U = jj := ⟨jj.unop, rfl⟩
  refine ⟨U, (TateCohomology.tateCohomologyIsoGroupCohomology
      (Rep.quotientToInvariants B (U : Subgroup G)) 1).inv z, ?_⟩
  -- Cancel the bridge iso, then reduce to `colimit.ι z` and cancel the `eqToHom`s.
  have hbridge : layerInfl B U ((TateCohomology.tateCohomologyIsoGroupCohomology
        (Rep.quotientToInvariants B (U : Subgroup G)) 1).inv z)
      = (eqToHom (tateProfinite_of_pos B 1 (by norm_num)).symm)
          ((colimit.ι (finiteLayerSystem B 1) (Opposite.op U)) z) := by
    simp only [layerInfl, ModuleCat.comp_apply, CategoryTheory.Iso.inv_hom_id_apply]
  rw [hbridge, hz]
  exact eqToHom_symm_applyGen (tateProfinite_of_pos B 1 (by norm_num)) y

omit [TotallyDisconnectedSpace G] in
/-- **Refinement step for the residual core** (blueprint `\label{cf:tate-les-lc}`(ii),
degree-`0`; child `class-formations-6-5-5-4-2-1-4-1-2-5-1-1`).  The inflation
colimit `layerInfl A` is injective only *up to refinement*: if the
coefficient-pushed layer class `i_U(c) = Θ¹(i)_U c` inflates to `0` in `Θ¹(G,A)`,
then there is a finer open normal layer `V ≤ U` and a class
`cV ∈ Ĥ¹(G/V,(A')ᵛ)` — the inflation transition of `c` — with the **same**
inflation `layerInfl A' V cV = layerInfl A' U c`, but whose coefficient push
`i_V(cV) = 0` already **at the finite layer** `G/V` (no colimit).

This is the genuine content isolated from `exists_tateδ0_eq_of_coeff_layerInfl_eq_zero`:
vanishing of `layerInfl A U (i_U c)` means the bridged class dies in the filtered
colimit `colimit (finiteLayerSystem A 1) = Θ¹(G,A)`, so by
`Concrete.colimit_rep_eq_zero` some transition map `inflationMap (V ≤ U) 1` sends
it to `0`; naturality of the transition under `Θ¹(i)` (`fixedRepMap`) then moves
the vanishing onto the `A'`-side refinement `cV`, and `colimit.w` gives the
inflation-transition compatibility `layerInfl A' U = layerInfl A' V ∘ (refine)`. -/
-- blueprint.tex cf:tate-les-lc (ii) (inflation colimit injective up to refinement, degree 0)
-- Long proof (≈80 lines, PORT_STANDARD rule 7).  Necessary?  Yes: colimit vanishing
-- (`Concrete.colimit_rep_eq_zero`), the naturality of the Tate↔ordinary bridge under the
-- coefficient map, and `colimit.w` are three separate arguments, each at the finite layer.
-- Extraction: the `eqToHom` vanishing helper (shared with `exists_seamPre_eq_coboundaryGen`)
-- is now `eq_zero_of_eqToHom_apply_eq_zeroGen`; the bridge naturality is the existing
-- `tateCohomologyFunctor_map_comp_isoGroupCohomology`.  Strategy: the blueprint's refinement
-- argument (general-`k` twin of TateDeltaZeroConcrete's), not circular.
theorem exists_refine_layerInfl_eq_of_coeff_layerInfl_eq_zeroGen
    (i : A' ⟶ A) (U : OpenNormalSubgroup G)
    (c : (tateCohomologyFunctor (1 : ℤ)).obj
          (Rep.quotientToInvariants A' (U : Subgroup G)))
    (hc : layerInfl A U ((tateCohomologyFunctor (1 : ℤ)).map
            (fixedRepMap A' A i (U : Subgroup G)) c) = 0) :
    ∃ (V : OpenNormalSubgroup G)
      (cV : (tateCohomologyFunctor (1 : ℤ)).obj
            (Rep.quotientToInvariants A' (V : Subgroup G))),
      layerInfl A' V cV = layerInfl A' U c ∧
      (tateCohomologyFunctor (1 : ℤ)).map
          (fixedRepMap A' A i (V : Subgroup G)) cV = 0 := by
  classical
  have : NeZero (1 : ℕ) := ⟨one_ne_zero⟩
  have hpos : ¬ (1 : ℤ) ≤ 0 := by norm_num
  -- Generic unfolding of `layerInfl` to the `eqToHom`-composed colimit inclusion.
  have hunfold : ∀ (B : Rep k G) (W : OpenNormalSubgroup G)
      (x : (tateCohomologyFunctor (1 : ℤ)).obj (Rep.quotientToInvariants B (W : Subgroup G))),
      layerInfl B W x
        = (eqToHom (tateProfinite_of_pos B 1 hpos).symm)
            (colimit.ι (finiteLayerSystem B 1) (Opposite.op W)
              ((TateCohomology.tateCohomologyIsoGroupCohomology
                  (Rep.quotientToInvariants B (W : Subgroup G)) 1).hom x)) := by
    intro B W x
    rw [layerInfl, ModuleCat.comp_apply, ModuleCat.comp_apply]
  -- The `A'`-side bridge of `c`.
  set zA' : (finiteLayerSystem A' 1).obj (Opposite.op U) :=
    (TateCohomology.tateCohomologyIsoGroupCohomology
      (Rep.quotientToInvariants A' (U : Subgroup G)) 1).hom c with hzA'
  -- Coefficient naturality of the bridge: `(iso A U).hom (i_U c)` is the finite-layer
  -- natural-transformation image of `zA'`.
  have hyeq : (TateCohomology.tateCohomologyIsoGroupCohomology
        (Rep.quotientToInvariants A (U : Subgroup G)) 1).hom
        ((tateCohomologyFunctor (1 : ℤ)).map
          (fixedRepMap A' A i (U : Subgroup G)) c)
      = (finiteLayerSystemNatTrans A' A i 1).app (Opposite.op U) zA' := by
    have hnatU := TateCohomology.tateCohomologyFunctor_map_comp_isoGroupCohomology
      (fixedRepMap A' A i (U : Subgroup G)) 1
    have h2 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hnatU) c
    simp only [ModuleCat.hom_comp] at h2
    rw [finiteLayerSystemNatTrans_app]
    simp only [Opposite.unop_op]
    rw [hzA']
    exact h2
  -- Vanishing of `layerInfl A U (i_U c)` means the class dies at the `A`-side colimit apex.
  have hy0 : colimit.ι (finiteLayerSystem A 1) (Opposite.op U)
      ((finiteLayerSystemNatTrans A' A i 1).app (Opposite.op U) zA') = 0 := by
    refine eq_zero_of_eqToHom_apply_eq_zeroGen (tateProfinite_of_pos A 1 hpos).symm _ ?_
    rw [← hyeq, ← hunfold A U _]
    exact hc
  -- Filteredness: some inflation transition `inflationMap (V ≤ U) 1` already kills it.
  obtain ⟨W, f, hf0⟩ := Concrete.colimit_rep_eq_zero (R := k) (finiteLayerSystem A 1)
    (Opposite.op U) ((finiteLayerSystemNatTrans A' A i 1).app (Opposite.op U) zA') hy0
  obtain ⟨V, rfl⟩ : ∃ V, Opposite.op V = W := ⟨W.unop, rfl⟩
  -- The refined class `cV` is the `A'`-side inflation transition of `c`.
  refine ⟨V, (TateCohomology.tateCohomologyIsoGroupCohomology
      (Rep.quotientToInvariants A' (V : Subgroup G)) 1).inv ((finiteLayerSystem A' 1).map f zA'),
    ?_, ?_⟩
  · -- Same inflation: `colimit.w` (`ι_V ∘ map f = ι_U`) after cancelling the bridge.
    rw [hunfold A' V, hunfold A' U, CategoryTheory.Iso.inv_hom_id_apply, ← hzA']
    congr 1
    rw [← ModuleCat.comp_apply, colimit.w]
  · -- Coefficient push vanishes already at the finite layer `G/V`.
    -- Abstract the transition image as a `groupCohomology`-typed element `w`, so that
    -- the subsequent rewrites never touch the `finiteLayerSystem.obj`/`Opposite.unop`
    -- coercions (which are not reducible at the `instances` transparency of `rw`).
    set w : groupCohomology (Rep.quotientToInvariants A' (V : Subgroup G)) 1 :=
      (finiteLayerSystem A' 1).map f zA' with hw
    have hnatV := TateCohomology.tateCohomologyFunctor_map_comp_isoGroupCohomology
      (fixedRepMap A' A i (V : Subgroup G)) 1
    have h2 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hnatV)
      ((TateCohomology.tateCohomologyIsoGroupCohomology
          (Rep.quotientToInvariants A' (V : Subgroup G)) 1).inv w)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
    -- The `functor`-side of `h2` vanishes: cancel `hom ∘ inv`, identify with the
    -- natural transformation `NT.app (op V)`, and apply its naturality against `hf0`.
    have hrhs0 : (groupCohomology.functor k (G ⧸ (V : Subgroup G)) 1).map
          (fixedRepMap A' A i (V : Subgroup G))
          ((TateCohomology.tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants A' (V : Subgroup G)) 1).hom
            ((TateCohomology.tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants A' (V : Subgroup G)) 1).inv w)) = 0 := by
      rw [CategoryTheory.Iso.inv_hom_id_apply]
      rw [← finiteLayerSystemNatTrans_app A' A i 1 (Opposite.op V)]
      rw [hw]
      exact (NatTrans.naturality_apply _ f zA').trans hf0
    have key := h2.trans hrhs0
    have hfin := congrArg (TateCohomology.tateCohomologyIsoGroupCohomology
      (Rep.quotientToInvariants A (V : Subgroup G)) 1).inv key
    rw [CategoryTheory.Iso.hom_inv_id_apply] at hfin
    exact hfin.trans (map_zero _)

omit [TotallyDisconnectedSpace G] in
/-- **Finite-layer seam realisation of the connecting map** (residual core of
`exists_tateδ0_eq_layerInfl_of_layer_coeff_eq_zero`; blueprint
`\label{cf:tate-les-lc}`(ii), degree-`0`; child
`class-formations-6-5-5-4-2-1-4-1-2-5-1-2`).

Given a layer class `cV ∈ Ĥ¹(G/V,(A')ᵛ)` whose coefficient push `i_V(cV)` vanishes
already **at the finite layer** `G/V` (in `Ĥ¹(G/V,Aᵛ)`), finite-layer Tate LES
exactness at degree `1` for the fixed-point SES at `G/V`
(`groupCohomology.mapShortComplex₁_exact` via `tateConnectingLayerShortComplex_exact`,
for `layerShortExact`) produces a class `c'' ∈ Ĥ⁰(G/V,(A'')ᵛ) = (A'')^G` with the
finite Tate connecting map `δ_V(c'') = cV`.  The concrete seam realises `δ_V` at
the layer, so this is packaged as: there is a lift datum `(V, m)` — `m ∈ A^V` with
`j(m)` **`G`-fixed** — whose finite-layer seam class equals `cV`.

This is the genuine content isolated from
`exists_tateδ0_eq_layerInfl_of_layer_coeff_eq_zero`: the global boundary wiring
(`tateZeroFromInvariants`, `tateδ0_tateZeroFromInvariants`, `seamGlobalVal_eq`) is
discharged by that theorem's now machine-checked glue; the residual obligation is
exactly the finite-layer exactness lift plus the seam↔`δ_V` identification. -/
-- blueprint.tex cf:tate-les-lc (ii) (finite-layer seam = δ_V realises the killed layer class)
-- Long proof (≈69 lines, PORT_STANDARD rule 7).  Necessary?  Yes: it transports the
-- vanishing through the Tate↔ordinary bridge, reads off a coboundary, and checks the
-- `G`-fixedness of `j(y)` and the cocycle identity on underlying values.  No general lemma:
-- each block is specific to the seam cocycle (the reusable parts are `seamPre_spec` and the
-- bridge naturality lemma).  Strategy: a direct route that avoids the layer short exact
-- sequence (see the comment in the proof); general-`k` twin of TateDeltaZeroConcrete's, not
-- circular.
theorem exists_layer_lift_seamLayerClass_eq_of_layer_coeff_eq_zeroGen
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hAdisc : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (V : OpenNormalSubgroup G)
    (cV : (tateCohomologyFunctor (1 : ℤ)).obj
          (Rep.quotientToInvariants A' (V : Subgroup G)))
    (hcV : (tateCohomologyFunctor (1 : ℤ)).map
            (fixedRepMap A' A i (V : Subgroup G)) cV = 0) :
    ∃ (m : A.V) (hmV : m ∈ invariants (A.ρ.comp (V : Subgroup G).subtype))
      (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m),
      seamLayerClass i j hexact hmono V m hmV hfix = cV := by
  classical
  -- `hAdisc` and `hSE` are part of port-source's statement but not needed by this proof.
  have _ := hAdisc
  have _ := hSE
  -- Work in ordinary group cohomology `H¹(G/V, (A')ᵛ)` via the Tate comparison iso.
  -- Push the vanishing `i_V(cV)=0` across the naturality bridge, then read off a
  -- lift `m` from the fact that the pushed cocycle is a coboundary; the `G`-fixed
  -- image `j(m)` and the seam-class equality both follow from that single identity.
  -- (This direct route realises `δ_V` at the layer without needing the layer SES to
  -- be short exact, so no trivializing-subgroup hypothesis on `V` is required.)
  -- Represent `iso.hom cV` by a 1-cocycle `x` (`H1π` is epi, hence surjective).
  have hsurj :
      Function.Surjective (groupCohomology.H1π (Rep.quotientToInvariants A' (V : Subgroup G))) :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  obtain ⟨x, hx⟩ := hsurj
    ((TateCohomology.tateCohomologyIsoGroupCohomology
        (Rep.quotientToInvariants A' (V : Subgroup G)) 1).hom cV)
  -- Translate the coefficient-push vanishing to group cohomology through the Tate
  -- comparison naturality square, working at the underlying `LinearMap` level
  -- (`ModuleCat.hom_comp`) to sidestep the `(tateFunctor 1).obj = tateCohomology`
  -- non-syntactic middle object in the composition.
  have hcVh : (ModuleCat.Hom.hom ((tateCohomologyFunctor ((1 : ℕ) : ℤ)).map
      (fixedRepMap A' A i (V : Subgroup G)))) cV = 0 := hcV
  have hnat := TateCohomology.tateCohomologyFunctor_map_comp_isoGroupCohomology
    (fixedRepMap A' A i (V : Subgroup G)) 1
  rw [groupCohomology.functor_map] at hnat
  have h2 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hnat) cV
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  rw [hcVh, map_zero] at h2
  have hpush : groupCohomology.map (MonoidHom.id (G ⧸ (V : Subgroup G)))
      (fixedRepMap A' A i (V : Subgroup G)) 1
      ((TateCohomology.tateCohomologyIsoGroupCohomology
        (Rep.quotientToInvariants A' (V : Subgroup G)) 1).hom cV) = 0 := h2.symm
  -- The pushed cocycle `φ ∘ x` is a coboundary `d₀₁ y`;
  -- `y ∈ (Rep.quotientToInvariants A V).V = A^V`.
  rw [← hx, groupCohomology.H1π_comp_map_apply, groupCohomology.H1π_eq_zero_iff] at hpush
  obtain ⟨y, hy⟩ := hpush
  -- Underlying `A`-values of the coboundary identity: `i(x[g]) = g • y.1 − y.1`.
  have hspec : ∀ g₀ : G,
      i.hom.toLinearMap ((x (QuotientGroup.mk g₀)).1)
        = A.ρ g₀ (y.1 : A.V) - y.1 := by
    intro g₀
    have hq := funext_iff.1 hy.symm (QuotientGroup.mk g₀)
    rw [groupCohomology.coe_mapCocycles₁] at hq
    exact congrArg Subtype.val hq
  -- `j(y.1)` is `G`-fixed: `g • y.1 − y.1 ∈ im i = ker j`.
  have hfix : ∀ g₀ : G, A''.ρ g₀ (j.hom (y.1 : A.V)) = j.hom (y.1 : A.V) := by
    intro g₀
    have hj0 : j.hom.toLinearMap (A.ρ g₀ (y.1 : A.V) - y.1) = 0 := by
      rw [← hspec g₀]; exact hexact.apply_apply_eq_zero _
    have hcomm : j.hom.toLinearMap (A.ρ g₀ (y.1 : A.V))
        = A''.ρ g₀ (j.hom (y.1 : A.V)) := Rep.hom_comm_apply j g₀ (y.1 : A.V)
    rw [map_sub, hcomm, sub_eq_zero] at hj0
    exact hj0
  -- Produce the lift datum `(y.1, y.2, hfix)`; the seam cocycle equals `x`.
  refine ⟨y.1, y.2, hfix, ?_⟩
  have hcoceq : seamLayerCocycle i j hexact hmono V y.1 y.2 hfix = x := by
    apply Subtype.ext
    funext q
    induction q using QuotientGroup.induction_on with
    | H g₀ =>
      apply Subtype.ext
      apply hmono
      change i.hom.toLinearMap (seamPre i j hexact y.1 hfix g₀)
        = i.hom.toLinearMap ((x (QuotientGroup.mk g₀)).1)
      rw [seamPre_spec]
      exact (hspec g₀).symm
  rw [seamLayerClass, hcoceq, hx,
    CategoryTheory.Iso.hom_inv_id_apply]

/-- **General-`k` finite-layer seam realisation of `δ⁰`** (general-`k` port of
`exists_tateδ0_eq_layerInfl_of_layer_coeff_eq_zero`, stated against `tateδ0Gen` and
without `IsDiscrete A` — the discreteness of `A` used by the layer lift is supplied
by `hA.isDiscrete`).  A layer class `cV ∈ Ĥ¹(G/V,(A')ᵛ)` whose coefficient push
vanishes already at the finite layer `G/V` is `δ⁰(x)` for some `x ∈ Θ⁰(G,A'')`. -/
-- blueprint.tex cf:tate-les-lc (ii) (finite-layer seam = δ_V realises killed class, gen. k)
theorem exists_tateδ0Gen_eq_layerInfl_of_layer_coeff_eq_zero
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact)
    (V : OpenNormalSubgroup G)
    (cV : (tateCohomologyFunctor (1 : ℤ)).obj
          (Rep.quotientToInvariants A' (V : Subgroup G)))
    (hcV : (tateCohomologyFunctor (1 : ℤ)).map
            (fixedRepMap A' A i (V : Subgroup G)) cV = 0) :
    ∃ x : ↥(tateProfinite A'' 0),
      (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom x
        = layerInfl A' V cV := by
  obtain ⟨m, hmV, hfix, hseam⟩ :=
    exists_layer_lift_seamLayerClass_eq_of_layer_coeff_eq_zeroGen
      i j hij hexact hmono hA.isDiscrete hSE V cV hcV
  refine ⟨tateZeroFromInvariantsGen A'' ⟨j.hom m, fun g => hfix g⟩, ?_⟩
  rw [tateδ0Gen_tateZeroFromInvariantsGen i j hij hexact hmono hA' hA hA'' hi hj h hSE
      ⟨j.hom m, fun g => hfix g⟩,
    seamGlobal_apply,
    seamGlobalVal_eq i j hij hexact hmono hA.isDiscrete hSE ⟨j.hom m, fun g => hfix g⟩
      V m hmV hfix rfl,
    hseam]

/-- **General-`k` residual core of exactness at `Θ¹(G,A')`** (general-`k` port of
`exists_tateδ0_eq_of_coeff_layerInfl_eq_zero`, against `tateδ0Gen`).  A finite-layer
class `c ∈ Ĥ¹(G/U,(A')ᵁ)` whose coefficient-pushed inflation vanishes in `Θ¹(G,A)`
is `δ⁰(x)` for some `x ∈ Θ⁰(G,A'')`. -/
-- blueprint.tex cf:tate-les-lc (ii) (layer class killed by Θ¹(i) from δ⁰, deg 0, gen. k)
theorem exists_tateδ0Gen_eq_of_coeff_layerInfl_eq_zero
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact)
    (U : OpenNormalSubgroup G)
    (c : (tateCohomologyFunctor (1 : ℤ)).obj
          (Rep.quotientToInvariants A' (U : Subgroup G)))
    (hc : layerInfl A U ((tateCohomologyFunctor (1 : ℤ)).map
            (fixedRepMap A' A i (U : Subgroup G)) c) = 0) :
    ∃ x : ↥(tateProfinite A'' 0),
      (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom x
        = layerInfl A' U c := by
  obtain ⟨V, cV, hcompat, hcoeff⟩ :=
    exists_refine_layerInfl_eq_of_coeff_layerInfl_eq_zeroGen i U c hc
  obtain ⟨x, hx⟩ := exists_tateδ0Gen_eq_layerInfl_of_layer_coeff_eq_zero
    i j hij hexact hmono hA' hA hA'' hi hj h hSE V cV hcoeff
  exact ⟨x, by rw [hx, hcompat]⟩

/-- **General-`k` exactness at `Θ¹(G,A')`, degree `0`** (general-`k` port of
`tateδ0_exact_at_A'`; blueprint `\label{cf:tate-les-lc}`(ii), degree-`0`).  The
seam short complex `Θ⁰(G,A'') →ᵟ⁰ Θ¹(G,A') →ⁱ Θ¹(G,A)` for the general-`k`
boundary `tateδ0Gen` is exact at `Θ¹(G,A')`, with NO `IsDiscrete A`. -/
-- blueprint.tex cf:tate-les-lc (ii) (exactness at Θ¹(G,A'), degree 0, general k)
theorem tateδ0Gen_exact_at_A'
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact) :
    (ShortComplex.mk (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE)
        (tateLESMapι A' A i 1)
        (tateδ0Gen_comp_tateLESMapι i j hij hexact hmono hA' hA hA'' hi hj h hSE)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro y hy
  obtain ⟨U, c, rfl⟩ := exists_eq_layerInflGen A' y
  refine exists_tateδ0Gen_eq_of_coeff_layerInfl_eq_zero i j hij hexact hmono
    hA' hA hA'' hi hj h hSE U c ?_
  rw [← layerInfl_naturalityGen i U c]
  exact hy

omit [TotallyDisconnectedSpace G] in
/-- **General-`k` vanishing inflated seam class ⇒ finite-layer coboundary**
(blueprint `\label{cf:tate-les-lc}`(ii); general-`k` port of
`exists_seamPre_eq_coboundary`).  If the inflated seam class
`layerInfl A' U (seamLayerClass … U m)` vanishes in `Θ¹(G,A')`, then the seam
cocycle `σ ↦ σ•m − m` (valued in `A'` via `seamPre`) is the coboundary of some
`a' ∈ A'` on all of `G`.  The proof is the ℤ argument with `k` in place of `ℤ`
in the colimit-vanishing step (`Concrete.colimit_rep_eq_zero (R := k)`). -/
-- blueprint.tex cf:tate-les-lc (ii) (vanishing inflated seam class ⇒ finite-layer cobdry, gen. k)
theorem exists_seamPre_eq_coboundaryGen
    (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (m : A.V)
    (hmU : m ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m)
    (h0 : layerInfl A' U (seamLayerClass i j hexact hmono U m hmU hfix) = 0) :
    ∃ a' : A'.V, ∀ g : G, seamPre i j hexact m hfix g = A'.ρ g a' - a' := by
  classical
  have : NeZero (1 : ℕ) := ⟨one_ne_zero⟩
  -- Unfold `layerInfl (seamLayerClass …)` (bridge `hom (inv …)` cancels) to the
  -- `eqToHom`-composed inflation-colimit inclusion of `H1π (seamLayerCocycle …)`.
  rw [seamLayerClass] at h0
  simp only [layerInfl, ModuleCat.comp_apply, CategoryTheory.Iso.inv_hom_id_apply] at h0
  -- The `H1π`-class of the seam cocycle dies at the colimit apex.
  have hcol :=
    eq_zero_of_eqToHom_apply_eq_zeroGen (tateProfinite_of_pos A' 1 (by norm_num)).symm _ h0
  -- Filteredness: some inflation transition `inflationMap (V ≤ U) 1` already kills it.
  obtain ⟨W, f, hf0⟩ := Concrete.colimit_rep_eq_zero (R := k) (finiteLayerSystem A' 1)
    (Opposite.op U)
    (groupCohomology.H1π (Rep.quotientToInvariants A' (U : Subgroup G))
      (seamLayerCocycle i j hexact hmono U m hmU hfix)) hcol
  obtain ⟨V, rfl⟩ : ∃ V, Opposite.op V = W := ⟨W.unop, rfl⟩
  -- The layer inclusion `(V : Subgroup G) ≤ U` and `m ∈ A^V ⊇ A^U`.
  have hVU : (V : Subgroup G) ≤ (U : Subgroup G) := fun _ hx => (leOfHom f.unop) hx
  have hmV : m ∈ invariants (A.ρ.comp (V : Subgroup G).subtype) :=
    invariants_comp_subtype_mono (A := A) hVU hmU
  -- `(finiteLayerSystem A' 1).map f` is defeq `inflationMap hVU 1`; rewrite the
  -- inflated `H1π`-class to the `V`-layer seam cocycle (`inflationMap_H1π_seamLayerCocycle`).
  have hinfl : inflationMap (A := A') hVU 1
      (groupCohomology.H1π (Rep.quotientToInvariants A' (U : Subgroup G))
        (seamLayerCocycle i j hexact hmono U m hmU hfix)) = 0 := hf0
  have hV0 : groupCohomology.H1π (Rep.quotientToInvariants A' (V : Subgroup G))
      (seamLayerCocycle i j hexact hmono V m hmV hfix) = 0 := by
    rw [← inflationMap_H1π_seamLayerCocycle i j hexact hmono hVU m hmU hmV hfix]
    exact hinfl
  -- `H1π = 0` ⇒ the `V`-layer seam cocycle is a coboundary `d₀₁ y`, `y ∈ (A')ᵛ`.
  obtain ⟨y, hy⟩ := (groupCohomology.H1π_eq_zero_iff _).1 hV0
  refine ⟨(y : A'.V), fun g => ?_⟩
  -- Read the coboundary identity `d₀₁ y = seam cocycle` at the coset `mk g` on
  -- underlying `A'`-values: `A'.ρ g ↑y − ↑y = seamPre … g`.
  have h3 := congr_fun hy (QuotientGroup.mk g)
  rw [groupCohomology.d₀₁_hom_apply] at h3
  have h4 := congrArg (Subtype.val) h3
  rw [Submodule.coe_sub] at h4
  exact h4.symm

/-- **General-`k` seam-vanishing ⇒ `G`-fixed lift mod norms** (blueprint
`\label{cf:tate-les-lc}`(ii), degree-`0`; general-`k`, `IsDiscrete`-free port of
`exists_isGInvariant_lift_of_seamGlobal_eq_zero`).  A `G`-fixed representative
`m'' ∈ (A'')^G` with vanishing global seam value lifts to a `G`-fixed element
`n ∈ (A)^G` modulo universal norms.  Discreteness of `A` is supplied by
`hA.isDiscrete`. -/
-- blueprint.tex cf:tate-les-lc (ii) (seam-vanishing ⇒ G-fixed lift mod norms, degree 0, gen. k)
theorem exists_isGInvariant_lift_of_seamGlobal_eq_zeroGen
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA : IsLevelCompact A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (m'' : (A''.ρ).invariants)
    (hsg : seamGlobal i j hij hexact hmono hA.isDiscrete hSE m'' = 0) :
    ∃ n : (A.ρ).invariants,
      (j.hom (n : A) - (m'' : A''.V)) ∈ universalNorms A'' := by
  -- Layer-lift datum `(U, m)` of `m''`: `m ∈ A^U`, `j(m) = m''`.
  obtain ⟨U, m, hjm, hmU⟩ := seamLayerLift i j hij hA.isDiscrete hSE m''.val
  have hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m := fun g => by rw [hjm]; exact m''.2 g
  -- The vanishing hypothesis is exactly `layerInfl A' U (seamLayerClass …) = 0`.
  rw [seamGlobal_apply,
    seamGlobalVal_eq i j hij hexact hmono hA.isDiscrete hSE m'' U m hmU hfix hjm] at hsg
  -- Finite-layer coboundary: `seamPre σ = σ•a' − a'` for some `a' ∈ A'`.
  obtain ⟨a', ha'⟩ := exists_seamPre_eq_coboundaryGen i j hexact hmono U m hmU hfix hsg
  -- `n := m − i(a')` is `G`-invariant, from `i(σ•a' − a') = σ•m − m`.
  have hinv : ∀ g : G, A.ρ g (m - i.hom.toLinearMap a') = m - i.hom.toLinearMap a' := by
    intro g
    have hs := seamPre_spec i j hexact m hfix g
    rw [ha' g, map_sub] at hs
    have hcomm : i.hom.toLinearMap (A'.ρ g a') = A.ρ g (i.hom.toLinearMap a') :=
      Rep.hom_comm_apply i g a'
    rw [hcomm] at hs
    -- hs : `A.ρ g (i a') − i a' = A.ρ g m − m`.
    have hgm : A.ρ g m
        = A.ρ g (i.hom.toLinearMap a') - i.hom.toLinearMap a' + m := by
      rw [hs]; abel
    rw [map_sub, hgm]; abel
  refine ⟨⟨m - i.hom.toLinearMap a', (A.ρ.mem_invariants _).2 hinv⟩, ?_⟩
  -- `j(n) − m'' = 0 ∈ N_G A''`; here in fact `j(n) = m''` exactly.
  have hji : j.hom (i.hom.toLinearMap a') = 0 := hexact.apply_apply_eq_zero a'
  have hz : j.hom (m - i.hom.toLinearMap a') - (m'' : A''.V) = 0 := by
    rw [map_sub, hjm, hji, sub_zero, sub_self]
  change j.hom (m - i.hom.toLinearMap a') - (m'' : A''.V) ∈ universalNorms A''
  rw [hz]
  exact Submodule.zero_mem _

/-- **General-`k` exactness at `Θ⁰(G,A'')`, degree `0`** (deliverable; blueprint
`\label{cf:tate-les-lc}`(ii), degree-`0`; general-`k`, `IsDiscrete`-free port of
`tateδ0_exact_at_A''`).  The short complex `Θ⁰(G,A) →ʲ Θ⁰(G,A'') →ᵟ Θ¹(G,A')`
for the general-`k` seam boundary `tateδ0Gen` is exact at `Θ⁰(G,A'')`, with NO
standalone `IsDiscrete A` hypothesis (discreteness supplied by `hA.isDiscrete`). -/
-- blueprint.tex cf:tate-les-lc (ii) (exactness at Θ⁰(G,A''), degree 0, general k)
theorem tateδ0Gen_exact_at_A''
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (hSE : (ShortComplex.mk i j hij).ShortExact) :
    (ShortComplex.mk (tateLESMapj A A'' j 0)
        (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE)
        (tateLESMapj_comp_tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE)).Exact := by
  -- Reduce `ShortComplex.Exact` to the elementwise `ker ⊆ range` statement.
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  -- `x` has a `G`-fixed representative `m'' ∈ (A'')^G` (compact surjectivity).
  obtain ⟨m'', rfl⟩ := tateZeroFromInvariantsGen_surjective A'' hA'' x
  -- The kernel condition `δ⁰(q₀ m'') = 0` is the vanishing of the seam value.
  have hsg : seamGlobal i j hij hexact hmono hA.isDiscrete hSE m'' = 0 := by
    rw [← tateδ0Gen_tateZeroFromInvariantsGen i j hij hexact hmono hA' hA hA'' hi hj h hSE m'']
    exact hx
  -- Descent: `m''` lifts to a `G`-fixed `n ∈ (A)^G` modulo universal norms.
  obtain ⟨n, hn⟩ := exists_isGInvariant_lift_of_seamGlobal_eq_zeroGen i j hij hexact hmono
    hA hSE m'' hsg
  -- `j n ∈ (A'')^G`: naturality of `j` plus invariance of `n`.
  have hinv : j.hom (n : A) ∈ (A''.ρ).invariants :=
    (A''.ρ.mem_invariants _).2 (fun g => by
      rw [← Rep.hom_comm_apply j g (n : A)]; exact congrArg j.hom (n.2 g))
  refine ⟨tateZeroFromInvariantsGen A n, ?_⟩
  -- The preimage: `Θ⁰(j)(q_A n) = q_{A''}(j n) = q_{A''}(m'')` mod norms.
  change (tateLESMapj A A'' j 0).hom (tateZeroFromInvariantsGen A n)
      = tateZeroFromInvariantsGen A'' m''
  rw [tateProfiniteMap_zero_tateZeroFromInvariantsGen j n hinv, ← sub_eq_zero, ← map_sub,
    tateZeroFromInvariantsGen_apply]
  -- `q₀(⟨j n⟩ − m'') = 0` since `j n − m'' ∈ N_G A'' = ker q₀`.
  have hker : tateZeroFromInvariantsToInvLimGen A'' (⟨j.hom (n : A), hinv⟩ - m'') = 0 := by
    rw [← AddMonoidHom.mem_ker, tateZeroFromInvariantsToInvLimGen_ker]
    simpa only [AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype,
      Submodule.mem_toAddSubgroup, Submodule.coe_sub] using hn
  rw [hker, map_zero]

end GenK

end ClassFieldTheory
