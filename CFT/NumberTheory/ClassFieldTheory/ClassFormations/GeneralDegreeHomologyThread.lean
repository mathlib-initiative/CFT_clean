/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Topology.Category.TopCat.Limits.Konig
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.GeneralDegreePresentation

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.WholeLayerHomologyCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.HomologyFibreSet

public import CFT.RepresentationTheory.Homological.ContCohomology.CompactTateLimitExact


/-!
# General-degree (`n ≥ 1`) homology-carrier König thread existence

This module provides the **degree-`n` (`NeZero n`) analogue on the group-homology
carrier `Hₙ(G/U, A^U)` of the König thread-existence step** used at the module
carrier `A^U` in `universalNorms_limit_surjective` (`UNSurjective.lean`,
`UNFibreSystem.lean`).

The deliverable is `exists_layerNormTransitionHomology_thread`: given a homology
class `x ∈ Hₙ(G/U, A^U)` in the categorical intersection of the ranges of the
homology-transition maps `layerNormTransitionHomology hVU n`, there is a coherent
family (a *König thread*) `(y_V)_{V}` of homology classes with
`y_V ∈ Hₙ(G/V, A^V)`, coherent under the norm-transitions
(`layerNormTransitionHomology hWV n (y_W) = y_V` for `W ≤ V`) and with `y_U = x`
at the top.  Consumed by the descent-identification task
`class-formations-5-2-1-1-1-2-2-1-1-2` to discharge
`iInf_layerNormTransitionHomology_range_le_universalNorms`.

## Status

This file both *states* and *proves* the thread-existence lemma
`exists_layerNormTransitionHomology_thread`.  The proof builds the degree-`n`
homology-carrier fibre inverse system `homologyFibreFunctor`, its per-object König
inputs (`homologyFibreFunctor_obj_{nonempty,compactSpace,t2Space}`) and applies
`nonempty_sections_of_compact_t2_cofiltered_system`, then repackages the section
as the coherent thread — mirroring `unFibreFunctor` / `universalNorms_limit_surjective`
at the homology carrier.  The compactness of the degree-`n` homology carriers
`Hₙ(G/V, A^V)` (`homologyCarrierTopology_compactSpace`) and the continuity of the
transitions (`layerNormTransitionHomology_continuous`) come from
`WholeLayerHomologyCompact.lean`; the fibre-set infrastructure from
`HomologyFibreSet.lean`.

## Reuse

`layerNormTransitionHomology` (`GeneralDegreePresentation.lean`),
`nonempty_sections_of_compact_t2_cofiltered_system`, and the degree-`(-1)`
siblings `unFibreFunctor` / `unFibreSet` / `unFibreFunctor_obj_*`
(`UNFibreSystem.lean`), `universalNorms_limit_surjective` (`UNSurjective.lean`).
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {A : Rep k G}

/-! ## The degree-`n` homology-carrier fibre inverse system

This mirrors `unFibreObj` / `unFibreFunctor` / `unFibreFunctor_obj_*`
(`UNFibreSystem.lean`) at the group-homology carrier, using the meet-based fibre
set `homologyFibreSet` (`HomologyFibreSet.lean`) and the compact-Hausdorff
carrier topology `homologyCarrierTopology` (`WholeLayerHomologyCompact.lean`). -/

/-- The fibre object as a bundled topological space: the subspace
`↥(homologyFibreSet x V)` of the homology carrier `Hₙ(G/V, A^V)`, with the
compact-Hausdorff carrier topology `homologyCarrierTopology hlc V n`.  The
homology-carrier analogue of `unFibreObj` (`UNFibreSystem.lean`). -/
-- blueprint.tex cf:flexibility (homology-carrier fibre object, degree-n)
-- Transparent wrapper (`TopCat.of` of a subspace):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def homologyFibreObj (hlc : IsLevelCompact A)
    {U : OpenNormalSubgroup G} {n : ℕ} [NeZero n]
    (x : groupHomology (Rep.quotientToInvariants A U.toSubgroup) n)
    (V : OpenNormalSubgroup G) : TopCat.{u} :=
  letI : TopologicalSpace (groupHomology (Rep.quotientToInvariants A V.toSubgroup) n) :=
    homologyCarrierTopology hlc V n
  TopCat.of ↥(homologyFibreSet (A := A) x V)

/-- The **fibre inverse system** `F : OpenNormalSubgroup G ⥤ TopCat`, sending
`V ↦ ↥(homologyFibreSet x V)` (with the carrier subspace topology) and a morphism
`W ⟶ V` (`W ≤ V`) to the norm-transition `layerNormTransitionHomology hWV n`
restricted to the fibres — well defined into `homologyFibreSet x V` by
`homologyFibreMap_mem`, continuous by `layerNormTransitionHomology_continuous`.
Functoriality (`map_id`, `map_comp`) uses `layerNormTransitionHomology_self` /
`layerNormTransitionHomology_comp_apply`.  Homology-carrier analogue of
`unFibreFunctor` (`UNFibreSystem.lean`). -/
-- blueprint.tex cf:flexibility (homology-carrier fibre inverse system, degree-n)
-- Transparent wrapper (a structure-literal functor of known maps; precedent `unFibreFunctor`):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def homologyFibreFunctor (hlc : IsLevelCompact A)
    {U : OpenNormalSubgroup G} {n : ℕ} [NeZero n]
    (x : groupHomology (Rep.quotientToInvariants A U.toSubgroup) n) :
    OpenNormalSubgroup G ⥤ TopCat.{u} where
  obj V := homologyFibreObj hlc x V
  map {W V} f :=
    letI tW : TopologicalSpace (groupHomology (Rep.quotientToInvariants A W.toSubgroup) n) :=
      homologyCarrierTopology hlc W n
    letI tV : TopologicalSpace (groupHomology (Rep.quotientToInvariants A V.toSubgroup) n) :=
      homologyCarrierTopology hlc V n
    TopCat.ofHom
      { toFun := fun z =>
          ⟨(layerNormTransitionHomology (A := A) (leOfHom f) n).hom z.val,
            homologyFibreMap_mem (leOfHom f) z.property⟩
        continuous_toFun :=
          Continuous.subtype_mk
            (f := fun z : ↥(homologyFibreSet (A := A) x W) =>
              (layerNormTransitionHomology (A := A) (leOfHom f) n).hom z.val)
            ((layerNormTransitionHomology_continuous hlc (leOfHom f) n).comp
              continuous_subtypeVal)
            (fun z : ↥(homologyFibreSet (A := A) x W) =>
              homologyFibreMap_mem (leOfHom f) z.property) }
  map_id V := by
    apply TopCat.ext
    intro z
    have hid : layerNormTransitionHomology (A := A) (leOfHom (𝟙 V)) n
        = 𝟙 (groupHomology (Rep.quotientToInvariants A V.toSubgroup) n) :=
      layerNormTransitionHomology_self n
    have h2 := congrArg (fun m => (ModuleCat.Hom.hom m) z.val) hid
    refine Subtype.ext ?_
    simp only [ModuleCat.id_apply] at h2
    exact h2
  map_comp {W V₂ V₃} f g := by
    apply TopCat.ext
    intro z
    exact Subtype.ext (layerNormTransitionHomology_comp_apply (leOfHom f) (leOfHom g) n z.val).symm

/-! ## Per-object König inputs -/

omit [TotallyDisconnectedSpace G] in
/-- Each fibre object is **nonempty** (`homologyFibreSet_nonempty`). -/
-- blueprint.tex cf:flexibility (homology fibre nonempty)
theorem homologyFibreFunctor_obj_nonempty (hlc : IsLevelCompact A)
    {U : OpenNormalSubgroup G} {n : ℕ} [NeZero n]
    {x : groupHomology (Rep.quotientToInvariants A U.toSubgroup) n}
    (hx : x ∈ ⨅ (V : OpenNormalSubgroup G) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)),
        LinearMap.range (layerNormTransitionHomology (A := A) hVU n).hom)
    (V : OpenNormalSubgroup G) :
    Nonempty ((homologyFibreFunctor hlc x).obj V) :=
  (homologyFibreSet_nonempty (A := A) x hx V).to_subtype

omit [TotallyDisconnectedSpace G] in
/-- Each fibre object is a **compact space**: the fibre set is the continuous
image under `N_{V/(V⊓U)}` of the closed preimage `N_{U/(V⊓U)}⁻¹({x})` inside the
compact carrier `Hₙ(G/(V⊓U), A^{V⊓U})`, hence compact. -/
-- blueprint.tex cf:flexibility (homology fibre compact)
theorem homologyFibreFunctor_obj_compactSpace (hlc : IsLevelCompact A)
    {U : OpenNormalSubgroup G} {n : ℕ} [NeZero n]
    (x : groupHomology (Rep.quotientToInvariants A U.toSubgroup) n)
    (V : OpenNormalSubgroup G) :
    CompactSpace ((homologyFibreFunctor hlc x).obj V) := by
  let tVU : TopologicalSpace
      (groupHomology (Rep.quotientToInvariants A (V ⊓ U).toSubgroup) n) :=
    homologyCarrierTopology hlc (V ⊓ U) n
  let tV : TopologicalSpace
      (groupHomology (Rep.quotientToInvariants A V.toSubgroup) n) :=
    homologyCarrierTopology hlc V n
  let tU : TopologicalSpace
      (groupHomology (Rep.quotientToInvariants A U.toSubgroup) n) :=
    homologyCarrierTopology hlc U n
  have : @CompactSpace _ tVU := homologyCarrierTopology_compactSpace hlc (V ⊓ U) n
  have : @T2Space _ tU := homologyCarrierTopology_t2Space hlc U n
  -- The inner preimage `{ w | N_{U/(V⊓U)}(w) = x }` is closed (a singleton
  -- preimage under a continuous map into a Hausdorff carrier), hence compact.
  have hcont_right : @Continuous _ _ tVU tU
      ⇑(layerNormTransitionHomology (A := A)
        (inf_le_right : (V ⊓ U : OpenNormalSubgroup G) ≤ U) n).hom :=
    layerNormTransitionHomology_continuous hlc
      (inf_le_right : (V ⊓ U : OpenNormalSubgroup G) ≤ U) n
  have hSclosed : @IsClosed _ tVU
      { w | (layerNormTransitionHomology (A := A)
          (inf_le_right : (V ⊓ U : OpenNormalSubgroup G) ≤ U) n).hom w = x } := by
    have : { w | (layerNormTransitionHomology (A := A)
          (inf_le_right : (V ⊓ U : OpenNormalSubgroup G) ≤ U) n).hom w = x }
        = (⇑(layerNormTransitionHomology (A := A)
          (inf_le_right : (V ⊓ U : OpenNormalSubgroup G) ≤ U) n).hom) ⁻¹' {x} := rfl
    rw [this]
    exact (@isClosed_singleton _ tU _ x).preimage hcont_right
  have hScompact : @IsCompact _ tVU
      { w | (layerNormTransitionHomology (A := A)
          (inf_le_right : (V ⊓ U : OpenNormalSubgroup G) ≤ U) n).hom w = x } :=
    hSclosed.isCompact
  have hcont_left : @Continuous _ _ tVU tV
      ⇑(layerNormTransitionHomology (A := A)
        (inf_le_left : (V ⊓ U : OpenNormalSubgroup G) ≤ V) n).hom :=
    layerNormTransitionHomology_continuous hlc
      (inf_le_left : (V ⊓ U : OpenNormalSubgroup G) ≤ V) n
  have hcompact : @IsCompact _ tV (homologyFibreSet (A := A) x V) := by
    rw [homologyFibreSet]
    exact hScompact.image hcont_left
  exact @isCompact_iff_compactSpace _ tV _ |>.mp hcompact

omit [TotallyDisconnectedSpace G] in
/-- Each fibre object is **Hausdorff** — a subspace of the Hausdorff homology
carrier `Hₙ(G/V, A^V)` (`homologyCarrierTopology_t2Space`). -/
-- blueprint.tex cf:flexibility (homology fibre Hausdorff)
theorem homologyFibreFunctor_obj_t2Space (hlc : IsLevelCompact A)
    {U : OpenNormalSubgroup G} {n : ℕ} [NeZero n]
    (x : groupHomology (Rep.quotientToInvariants A U.toSubgroup) n)
    (V : OpenNormalSubgroup G) :
    T2Space ((homologyFibreFunctor hlc x).obj V) := by
  let tV : TopologicalSpace
      (groupHomology (Rep.quotientToInvariants A V.toSubgroup) n) :=
    homologyCarrierTopology hlc V n
  have : @T2Space _ tV := homologyCarrierTopology_t2Space hlc V n
  exact inferInstanceAs (T2Space ↥(homologyFibreSet (A := A) x V))

omit [TotallyDisconnectedSpace G] in
/-- **König thread existence on the degree-`n` homology carrier**
(`\label{cf:universal-norms-lc}`, `\label{cf:flexibility}` homology-carrier core,
`i ≤ -2`).  Let `U : OpenNormalSubgroup G`, `n ≥ 1`, and let

  `x ∈ ⨅ (V) (hVU : V ≤ U), range (layerNormTransitionHomology hVU n).hom`

be a homology class in the categorical intersection of the norm-transition ranges.
Then there is a coherent family `(y_V)_V` of homology classes
`y_V ∈ Hₙ(G/V, A^V)` with:

* **top compatibility** `y_U = x`; and
* **norm-transition coherence** `layerNormTransitionHomology hWV n (y_W) = y_V`
  whenever `W ≤ V`.

Together these give `layerNormTransitionHomology hVU n (y_V) = x` for every
`V ≤ U`, exhibiting `x` as a coherent thread of homology norm-preimages — the
degree-`n` analogue of the coherent norm family produced by
`universalNorms_limit_surjective` at the module carrier `A^U`.

The proof is the König compact-fibre / inverse-limit descent transported to the
group-homology carrier via `homologyFibreFunctor` and
`nonempty_sections_of_compact_t2_cofiltered_system`. -/
-- blueprint.tex cf:universal-norms-lc (König thread existence, degree-n homology carrier)
-- blueprint.tex cf:flexibility (homology-carrier norm-image core, i ≤ -2)
theorem exists_layerNormTransitionHomology_thread
    (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n]
    (x : groupHomology (Rep.quotientToInvariants A U.toSubgroup) n)
    (hx : x ∈ ⨅ (V : OpenNormalSubgroup G) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)),
        LinearMap.range (layerNormTransitionHomology (A := A) hVU n).hom) :
    ∃ y : ∀ V : OpenNormalSubgroup G,
        groupHomology (Rep.quotientToInvariants A V.toSubgroup) n,
      y U = x ∧
      ∀ (V W : OpenNormalSubgroup G) (hWV : (W : Subgroup G) ≤ (V : Subgroup G)),
        (layerNormTransitionHomology (A := A) hWV n).hom (y W) = y V := by
  -- The fibre system as a `Type u`-valued cofiltered inverse system.
  set F := homologyFibreFunctor hlc x ⋙ forget TopCat with hF
  -- Apply the compact cofiltered-limit König lemma to obtain a section.
  have hsec : F.sections.Nonempty :=
    nonempty_sections_of_compact_t2_cofiltered_system F
      (fun V => (homologyFibreFunctor hlc x).obj V |>.str)
      (fun V => homologyFibreFunctor_obj_compactSpace hlc x V)
      (fun V => homologyFibreFunctor_obj_t2Space hlc x V)
      (fun V => homologyFibreFunctor_obj_nonempty hlc hx V)
      (fun {V W} f => ((homologyFibreFunctor hlc x).map f).hom.continuous)
  obtain ⟨s, hs⟩ := hsec
  refine ⟨fun V => (s V).val, ?_, ?_⟩
  · -- Top compatibility `y U = x`: at `V = U`, `V ⊓ U = U`, so `(s U).2` says
    -- `N_{U/U}((s U).1) = x`, and `N_{U/U}` is the identity.
    have hpre := homologyFibreSet_eq_preimage (A := A) x (le_refl (U : Subgroup G))
    have h := (Set.ext_iff.mp hpre ((s U).val)).mp (s U).property
    simp only [Set.mem_ofPred_eq] at h
    have hid : layerNormTransitionHomology (A := A) (le_refl (U : Subgroup G)) n
        = 𝟙 (groupHomology (Rep.quotientToInvariants A U.toSubgroup) n) :=
      layerNormTransitionHomology_self n
    rw [hid] at h
    simpa using h
  · -- Norm-transition coherence from section compatibility on `W ⟶ V`.
    intro V W hWV
    have hcoh := hs (homOfLE hWV : W ⟶ V)
    exact congrArg Subtype.val hcoh

end ClassFieldTheory
