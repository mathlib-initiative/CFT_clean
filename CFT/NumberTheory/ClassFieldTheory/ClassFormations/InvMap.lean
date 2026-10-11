/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.WholeGroupLayers

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteLayerClassModule

public import CFT.RepresentationTheory.Homological.ContCohomology.Colimit

public import CFT.RepresentationTheory.Homological.ContCohomology.ColimitBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.AdditiveColimitDescent

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupIso

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.Theorem


/-!
# Part 9: the invariant map and finite-layer class modules (`cf:inv-map`)

This module states the proposition `cf:inv-map` (blueprint `\label{cf:inv-map}`)
for a class formation `(G, C)` — i.e. a `FormationModule A`
(`CFT/ClassFormations/Axioms.lean`).  **Statement only**: every proof is deferred
to the proof task `class-formations-7`.

## Part (i): the invariant map

The invariant isomorphisms `inv_{G/V} : Ĥ²(G/V, C^V) ≃ (1/[G:V])ℤ/ℤ`
(`invLayer A fm V`, `CFT/ClassFormations/WholeGroupLayers.lean`), as `V` ranges
over open normal subgroups of `G`, form a direct system over the inflation maps
(`invLayer_inf_compat`).  Composing each with the inclusion
`cyclicTarget [G:V] ↪ ℚ/ℤ` produces a cocone over the finite-layer inflation
system `finiteLayerSystem A 2` whose apex is `Ĥ²(G, C) = groupCohomology A 2`
(`profinite-cohom:colim`, `isColimit_finiteLayerCocone`).  The induced map on the
colimit is an **injective** homomorphism `inv : Ĥ²(G, C) ↪ ℚ/ℤ` with image the
union `⋃_V (1/[G:V])ℤ/ℤ = (1/#G)ℤ/ℤ`.  This part is independent of `tn`.

* `ClassFieldTheory.FormationModule.invMap_exists` — the existence of `inv`
  together with (a) its compatibility `inv ∘ canonicalInf_V = incl ∘ inv_{G/V}`
  with the colimit legs (which characterises it as the colimit map), (b)
  injectivity, and (c) its image `⨆_V cyclicTarget [G:V]`.

## Part (ii): finite-layer class modules and fundamental classes

For every open normal `U ◁ G`, the module of invariants `C^U` is a **class
module** for the finite group `G/U`
(`FormationModule.isClassModule_fixed`, `CFT/ClassFormations/FiniteLayerClassModule.lean`,
imported — **not** restated here).  The distinguished element
`γ_U := inv_{G/U}⁻¹(1/[G:U] mod ℤ)` is a **fundamental class**, and the `γ_U`
form a compatible system under inflation: `inf(γ_U) = [U:V]·γ_V` for `V ⊆ U`.

* `ClassFieldTheory.fundamentalClassLayer fm U` — the class
  `γ_U ∈ Ĥ²(G/U, C^U)` (ordinary cohomology of `Rep.quotientToInvariants A U`).
* `ClassFieldTheory.fundamentalClassLayer_isFundamental` — `γ_U` is a
  fundamental class (`IsFundamentalClass`, via the positive-range Tate/ordinary
  comparison `tateCohomologyIsoGroupCohomology`).
* `ClassFieldTheory.inflationMap_fundamentalClassLayer` — `inf(γ_U) =
  [U:V]·γ_V` (`\inf(\gamma_U)=[U:V]\gamma_V`).

## The cup/inv-inverse relation (`cf:inv-map-lean`)

The Lean-facing note `cf:inv-map-lean` — that `inv_{G/U}` is the inverse of the
cup-with-`γ_U` isomorphism of `tn:cup-delta-gamma` (`tate-nakayama-4-1`,
`CFT/TateNakayama/Theorem.lean`) — is a separate bridging statement identifying
`invLayer A fm U` with `TateCohomology.inv` under `ZMod #(G/U) ≅ cyclicTarget
[G:U]`.  It is stated below as `invLayer_eq_tateNakayamaInv` (Part Three,
statement task `class-formations-3-3-3`); its proof is deferred to
`class-formations-7`.

## Reuse

`invLayer`/`cyclicTarget`/`cyclicGen`/`QModZ` are from Part 9's
`WholeGroupLayers`/`AxiomsSubstrate`; `canonicalInf`, `finiteLayerSystem` and the
colimit are Part 7 (`ProfiniteCohomology`); `IsClassModule`/`IsFundamentalClass`
are Part 5 (`TateCohomology.ClassModule`); the Tate/ordinary comparison is Part 1
(`TateCohomology.Tate`).  Nothing is redefined locally.
-/

@[expose] public section

open CategoryTheory Rep groupCohomology
open ContinuousCohomology (canonicalInf finiteLayerSystem IsDiscrete
  discreteModel continuousInf forgetTopModuleCat bridgeU bridgeG
  finiteLayerCochainSystem finiteLayerCochainCocone contCochainInflation inflationMap
  isColimit_homology_finiteLayerCochainCocone bridgeU_comp_contCochainInflation)
open ContinuousCohomology.AdditiveColimitDescent
open TateCohomology (IsClassModule IsFundamentalClass)
open TateCohomology (tateCohomologyIsoGroupCohomology)

namespace ClassFieldTheory

universe u

/-! ## Part (i): the invariant map `inv : Ĥ²(G,C) ↪ ℚ/ℤ` -/

section PartOne

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- The range of an additive isomorphism onto a subgroup `S`, followed by the inclusion
`S ↪ Q`, is `S`. -/
private theorem range_subtype_comp_addEquiv {X Q : Type*} [AddCommGroup X] [AddCommGroup Q]
    (S : AddSubgroup Q) (e : X ≃+ S) : (S.subtype.comp e.toAddMonoidHom).range = S := by
  rw [AddMonoidHom.range_comp, AddMonoidHom.range_eq_top.mpr e.surjective,
    ← AddMonoidHom.range_eq_map, AddSubgroup.range_subtype]

omit [T2Space G] in
/-- **The invariant map** (`cf:inv-map`(i)).  For a class formation `(G, C)` (a
`FormationModule A` on a discrete `G`-module `A`) the invariant isomorphisms
`inv_{G/V}` assemble, over the inflation direct system, into an injective
homomorphism `inv : Ĥ²(G, C) ↪ ℚ/ℤ` with image `⋃_V (1/[G:V])ℤ/ℤ = (1/#G)ℤ/ℤ`.

The invariant map `inv` is stated on the continuous colimit apex
`continuousCohomology 2 (discreteModel A)` (forgotten to `ModuleCat k`),
with the colimit legs `continuousInf (discreteModel A) 2 V` out of the finite layers
`continuousCohomology 2 ((relInvariantsFunctor k V).obj (discreteModel A))`.

Statement only; proof deferred to `class-formations-7-4`. -/
-- blueprint.tex cf:inv-map (i) (continuous colimit apex, profinite-cohom:colim)
-- Length (~85 lines): necessary — the statement has three clauses (leg compatibility,
-- injectivity, image) plus the cocone data `φ`/`hφ` for `addDesc`; each clause is a short
-- reduction to an existing lemma (`bridgeU_comp_contCochainInflation`, `addDesc_injective`,
-- `addDesc_range`). The generic piece (range of `S.subtype ∘ e` for `e : X ≃+ S`) is extracted
-- as `range_subtype_comp_addEquiv`; the rest is specific to this cocone. Strategy is direct
-- (descend over the colimit, transport along `bridgeG`), not circular.
theorem FormationModule.invMap_exists {A : Rep k G} (fm : FormationModule A)
    (hA : IsDiscrete A) :
    ∃ inv : (forgetTopModuleCat k).obj
          (continuousCohomology 2 (discreteModel A)) →+ QModZ,
      (∀ (V : OpenNormalSubgroup G)
          (x : (forgetTopModuleCat k).obj
              (continuousCohomology 2
                ((TopRep.relInvariantsFunctor k (V : Subgroup G)).obj (discreteModel A)))),
        inv (((forgetTopModuleCat k).map
            (continuousInf (discreteModel A) 2 (V : Subgroup G))).hom x)
          = ((invLayer A fm V.toOpenSubgroup ((bridgeU A V 2).hom.hom x) : QModZ))) ∧
      Function.Injective inv ∧
      AddMonoidHom.range inv
        = ⨆ V : OpenNormalSubgroup G,
            cyclicTarget (V.toOpenSubgroup : Subgroup G).index := by
  classical
  -- The `ModuleCat`-level colimit of the finite-layer cohomologies
  -- (`isColimit_homology_finiteLayerCochainCocone`): apex
  -- `(contCochainComplex A).homology 2`, legs
  -- `homologyFunctor.map (contCochainInflation U.unop)`.
  obtain ⟨HC⟩ := isColimit_homology_finiteLayerCochainCocone A hA 2
  -- The per-layer additive maps `H²(G/U,C^U) →+ ℚ/ℤ`: `inv_{G/U}` followed by the
  -- cyclic-subgroup inclusion `cyclicTarget [G:U] ↪ ℚ/ℤ`.
  let φ : (U : (OpenNormalSubgroup G)ᵒᵖ) →
      ((finiteLayerCochainSystem A ⋙
          HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) 2).obj U →+ QModZ) :=
    fun U => (cyclicTarget ((U.unop.toOpenSubgroup : Subgroup G).index)).subtype.comp
      (invLayer A fm U.unop.toOpenSubgroup).toAddMonoidHom
  -- Cocone compatibility of `φ`: the whole-group inflation square
  -- `invLayer_inf_compat` + `cyclicIncl` naturality.
  have hφ : ∀ {U V : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ V)
      (x : (finiteLayerCochainSystem A ⋙
          HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) 2).obj U),
      φ V ((finiteLayerCochainSystem A ⋙
          HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) 2).map f x)
        = φ U x := by
    intro U V f x
    have hWV : V.unop.toOpenSubgroup ≤ U.unop.toOpenSubgroup :=
      fun _ ha => (leOfHom f.unop) ha
    have hsub : (V.unop.toOpenSubgroup : Subgroup G) ≤ (U.unop.toOpenSubgroup : Subgroup G) := hWV
    change ((invLayer A fm V.unop.toOpenSubgroup
            ((finiteLayerCochainSystem A ⋙
                HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) 2).map f x)
            : cyclicTarget _) : QModZ)
        = ((invLayer A fm U.unop.toOpenSubgroup x : cyclicTarget _) : QModZ)
    -- `F.map f` is definitionally `inflationMap`, so `invLayer_inf_compat` applies.
    rw [show (finiteLayerCochainSystem A ⋙
          HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) 2).map f x
          = inflationMap (A := A) hsub 2 x from rfl,
      invLayer_inf_compat A fm U.unop.toOpenSubgroup V.unop.toOpenSubgroup hWV x]
    simp only [cyclicIncl, AddSubgroup.coe_inclusion]
  -- The invariant map: descend `φ` over the colimit, then bridge the apex to the
  -- continuous-cohomology model with `bridgeG`.  We annotate the bridge's codomain
  -- as the colimit apex `cF.pt` (definitionally the homology object) so that the
  -- `AddCommGroup` instances agree syntactically with `addDesc`'s domain.
  let bg :
      ((forgetTopModuleCat k).obj (continuousCohomology 2 (discreteModel A)))
        ⟶ ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) 2).mapCocone
            (finiteLayerCochainCocone A)).pt :=
    (bridgeG A hA 2).hom
  refine ⟨(addDesc HC φ hφ).comp bg.hom.toAddMonoidHom, ?_, ?_, ?_⟩
  · -- Clause (a): compatibility with the `continuousInf` legs.
    intro V x
    have e1 : bg.hom.toAddMonoidHom
          (((forgetTopModuleCat k).map
            (continuousInf (discreteModel A) 2 (V : Subgroup G))).hom x)
        = ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) 2).mapCocone
            (finiteLayerCochainCocone A)).ι.app (Opposite.op V) ((bridgeU A V 2).hom.hom x) := by
      exact (ConcreteCategory.congr_hom
        (bridgeU_comp_contCochainInflation A hA V 2) x).symm
    change addDesc HC φ hφ (bg.hom.toAddMonoidHom
        (((forgetTopModuleCat k).map
            (continuousInf (discreteModel A) 2 (V : Subgroup G))).hom x)) = _
    rw [e1]
    exact addDesc_ι HC φ hφ (Opposite.op V) ((bridgeU A V 2).hom.hom x)
  · -- Injectivity: each `φ U` is injective and `bridgeG` is an iso.
    have hφinj : ∀ U, Function.Injective (φ U) := fun U a b hab =>
      (invLayer A fm U.unop.toOpenSubgroup).injective (Subtype.ext hab)
    have hli : Function.LeftInverse (bridgeG A hA 2).inv.hom (bridgeG A hA 2).hom.hom := by
      intro y
      have := ConcreteCategory.congr_hom (bridgeG A hA 2).hom_inv_id y
      simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using this
    rw [AddMonoidHom.coe_comp]
    exact (addDesc_injective HC φ hφ hφinj).comp hli.injective
  · -- Image: `⨆_U range (φ U) = ⨆_U cyclicTarget [G:U]`, reindexed over `V`.
    have hri : Function.RightInverse (bridgeG A hA 2).inv.hom (bridgeG A hA 2).hom.hom := by
      intro y
      have := ConcreteCategory.congr_hom (bridgeG A hA 2).inv_hom_id y
      simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using this
    have hesurj : Function.Surjective ⇑(bg.hom.toAddMonoidHom) := hri.surjective
    have hrangeφ : ∀ U : (OpenNormalSubgroup G)ᵒᵖ,
        AddMonoidHom.range (φ U) = cyclicTarget ((U.unop.toOpenSubgroup : Subgroup G).index) :=
      fun U => range_subtype_comp_addEquiv _ (invLayer A fm U.unop.toOpenSubgroup)
    rw [AddMonoidHom.range_comp, AddMonoidHom.range_eq_top.mpr hesurj,
      ← AddMonoidHom.range_eq_map, addDesc_range HC φ hφ, iSup_congr hrangeφ]
    exact (Opposite.equivToOpposite.iSup_comp
      (g := fun U : (OpenNormalSubgroup G)ᵒᵖ =>
        cyclicTarget ((U.unop.toOpenSubgroup : Subgroup G).index))).symm

end PartOne

/-! ## Part (ii): finite-layer class modules and fundamental classes -/

section PartTwo

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The **fundamental class** `γ_U := inv_{G/U}⁻¹(1/[G:U] mod ℤ) ∈ Ĥ²(G/U, C^U)`
of a class formation, in the ordinary cohomology of `Rep.quotientToInvariants A U`
(`cf:inv-map`(ii)).  Here `1/[G:U] mod ℤ` is the generator `cyclicGen [G:U]` of
the cyclic target `(1/[G:U])ℤ/ℤ`, and `inv_{G/U} = invLayer A fm U`. -/
-- blueprint.tex cf:inv-map (ii) (`γ_U := inv_{G/U}⁻¹(1/[G:U])`)
noncomputable def fundamentalClassLayer {k : Type} [CommRing k] {A : Rep k G}
    (fm : FormationModule A) (U : OpenSubgroup G) [(U : Subgroup G).Normal] :
    groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) 2 :=
  (invLayer A fm U).symm
    ⟨cyclicGen (U : Subgroup G).index, AddSubgroup.mem_zmultiples _⟩

omit [IsTopologicalGroup G] in
/-- Unfolding lemma for `fundamentalClassLayer` (its interface: consumers rewrite with this
instead of unfolding the definition). -/
-- blueprint.tex cf:inv-map (ii) (`γ_U := inv_{G/U}⁻¹(1/[G:U])`)
theorem fundamentalClassLayer_eq {k : Type} [CommRing k] {A : Rep k G}
    (fm : FormationModule A) (U : OpenSubgroup G) [(U : Subgroup G).Normal] :
    fundamentalClassLayer fm U =
      (invLayer A fm U).symm
        ⟨cyclicGen (U : Subgroup G).index, AddSubgroup.mem_zmultiples _⟩ :=
  rfl

omit [IsTopologicalGroup G] in
/-- `inv_{G/U}(γ_U) = 1/[G:U] mod ℤ`: the invariant of the fundamental class is the
distinguished generator of the cyclic target. -/
-- blueprint.tex cf:inv-map (ii) (`inv_{G/U}(γ_U) = 1/[G:U]`)
theorem invLayer_fundamentalClassLayer {k : Type} [CommRing k] {A : Rep k G}
    (fm : FormationModule A) (U : OpenSubgroup G) [(U : Subgroup G).Normal] :
    invLayer A fm U (fundamentalClassLayer fm U) =
      ⟨cyclicGen (U : Subgroup G).index, AddSubgroup.mem_zmultiples _⟩ := by
  rw [fundamentalClassLayer_eq, AddEquiv.apply_symm_apply]

omit [IsTopologicalGroup G] in
/-- `γ_U` generates `Ĥ²(G/U, C^U)`: it is `inv_{G/U}⁻¹` of the generator `1/[G:U]` of the
cyclic target, and `inv_{G/U}` is an additive isomorphism. -/
-- blueprint.tex cf:inv-map (ii) (`γ_U` generates `Ĥ²(G/U, C^U)`)
theorem zmultiples_fundamentalClassLayer {k : Type} [CommRing k] {A : Rep k G}
    (fm : FormationModule A) (U : OpenSubgroup G) [(U : Subgroup G).Normal] :
    AddSubgroup.zmultiples (fundamentalClassLayer fm U) = ⊤ := by
  set g : cyclicTarget (U : Subgroup G).index :=
    ⟨cyclicGen (U : Subgroup G).index, AddSubgroup.mem_zmultiples _⟩ with hg
  have hgen_g : AddSubgroup.zmultiples g = ⊤ := by
    rw [AddSubgroup.eq_top_iff']
    rintro ⟨y, hy⟩
    rw [cyclicTarget, AddSubgroup.mem_zmultiples_iff] at hy
    obtain ⟨m, hm⟩ := hy
    rw [AddSubgroup.mem_zmultiples_iff]
    exact ⟨m, Subtype.ext (by simpa [hg] using hm)⟩
  have hmap := (invLayer A fm U).symm.toAddMonoidHom.map_zmultiples g
  rw [hgen_g, AddSubgroup.map_top_of_surjective _ (invLayer A fm U).symm.surjective] at hmap
  rw [fundamentalClassLayer_eq]
  exact hmap.symm

omit [IsTopologicalGroup G] in
/-- **`γ_U` is a fundamental class** (`cf:inv-map`(ii)).  For a class formation on
`A : Rep ℤ G` and an open normal `U ◁ G` with `G/U` finite, `γ_U` (transported to
Tate cohomology by the positive-range comparison `tateCohomologyIsoGroupCohomology`)
generates `Ĥ²(G/U, C^U)`, i.e. it is an `IsFundamentalClass` for the class module
`C^U` of `G/U`.  Statement only; proof deferred to `class-formations-7`. -/
-- blueprint.tex cf:inv-map (ii) (`γ_U` is a fundamental class)
theorem fundamentalClassLayer_isFundamental {A : Rep ℤ G} (fm : FormationModule A)
    (U : OpenSubgroup G) [(U : Subgroup G).Normal]
    [Finite (G ⧸ (U : Subgroup G))] :
    IsFundamentalClass (Rep.quotientToInvariants A (U : Subgroup G))
      ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) 2).inv.hom
        (fundamentalClassLayer fm U)) := by
  classical
  set C := Rep.quotientToInvariants A (U : Subgroup G) with hC
  set e := tateCohomologyIsoGroupCohomology C 2 with he
  -- `γ_U` generates `Ĥ²(G/U, C^U)` (`zmultiples_fundamentalClassLayer`).
  have hgenγ := zmultiples_fundamentalClassLayer fm U
  -- The positive-range comparison `e = tateCohomologyIsoGroupCohomology` is an
  -- isomorphism; its inverse is surjective, hence sends `γ_U` to a generator.
  have hsurj : Function.Surjective (e.inv.hom) := by
    intro y
    refine ⟨e.hom.hom y, ?_⟩
    have h2 := congrArg (fun m => m.hom y) e.hom_inv_id
    simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
      LinearMap.id_apply] at h2
    exact h2
  rw [TateCohomology.isFundamentalClass_iff]
  have hmap := e.inv.hom.toAddMonoidHom.map_zmultiples (fundamentalClassLayer fm U)
  rw [hgenγ, AddSubgroup.map_top_of_surjective _ hsurj] at hmap
  exact hmap.symm

omit [IsTopologicalGroup G] in
/-- **Inflation compatibility of the fundamental classes** (`cf:inv-map`(ii)).
For `V ⊆ U` open normal in `G`, `inf(γ_U) = [U:V]·γ_V`, where
`inf : Ĥ²(G/U, C^U) → Ĥ²(G/V, C^V)` is `inflationMap` and `[U:V]` is the relative
index `(V : Subgroup G).relIndex (U : Subgroup G)`.  Statement only; proof
deferred to `class-formations-7`. -/
-- blueprint.tex cf:inv-map (ii) (`\inf(\gamma_U) = [U:V]\,\gamma_V`)
theorem inflationMap_fundamentalClassLayer {k : Type} [CommRing k] {A : Rep k G}
    (fm : FormationModule A) (U V : OpenSubgroup G) (hVU : V ≤ U)
    [(U : Subgroup G).Normal] [(V : Subgroup G).Normal] :
    (ContinuousCohomology.inflationMap (A := A)
        (show (V : Subgroup G) ≤ (U : Subgroup G) from hVU) 2).hom
        (fundamentalClassLayer fm U)
      = ((V : Subgroup G).relIndex (U : Subgroup G)) • fundamentalClassLayer fm V := by
  -- The two ambient indices are nonzero (finiteness of the layers, `fm.index_ne_zero`).
  have hVne : (V : Subgroup G).index ≠ 0 := by
    have := fm.index_ne_zero (⊤ : OpenSubgroup G) V le_top
    rwa [layerIndex_top] at this
  have hUne : (U : Subgroup G).index ≠ 0 := by
    have := fm.index_ne_zero (⊤ : OpenSubgroup G) U le_top
    rwa [layerIndex_top] at this
  -- `[U:V]·[G:U] = [G:V]`, hence `[U:V] ≠ 0`.
  have hidx : (V : Subgroup G).relIndex (U : Subgroup G) * (U : Subgroup G).index
      = (V : Subgroup G).index := Subgroup.relIndex_mul_index hVU
  have hrne : (V : Subgroup G).relIndex (U : Subgroup G) ≠ 0 := by
    intro h; rw [h, zero_mul] at hidx; exact hVne hidx.symm
  -- The generator identity in `ℚ/ℤ`: `1/[G:U] = [U:V]·(1/[G:V])` since
  -- `[G:V] = [U:V]·[G:U]` (`nsmul_cyclicGen_mul`).
  have key : cyclicGen (U : Subgroup G).index
      = ((V : Subgroup G).relIndex (U : Subgroup G)) • cyclicGen (V : Subgroup G).index := by
    conv_rhs => rw [← hidx]
    exact (nsmul_cyclicGen_mul hrne hUne).symm
  -- `inv_{G/V}` is injective, so it suffices to compare invariants.
  apply (invLayer A fm V).injective
  -- RHS: `inv_{G/V}([U:V]·γ_V) = [U:V]·⟨1/[G:V]⟩`.
  rw [map_nsmul]
  -- LHS: the whole-group inflation square `inv_{G/V}(inf γ_U) = cyclicIncl (inv_{G/U} γ_U)`.
  rw [invLayer_inf_compat A fm U V hVU (fundamentalClassLayer fm U)]
  -- `inv_{G/U} γ_U = ⟨1/[G:U]⟩` and `inv_{G/V} γ_V = ⟨1/[G:V]⟩`.
  rw [invLayer_fundamentalClassLayer, invLayer_fundamentalClassLayer]
  -- Compare underlying elements of `cyclicTarget [G:V]`.
  apply Subtype.ext
  simp only [cyclicIncl, AddSubgroup.coe_inclusion]
  exact key

/-- **The class-module clause** of `cf:inv-map`(ii): for every open normal `U ◁ G`
the invariants `C^U` form a class module for `G/U`.  This is exactly
`FormationModule.isClassModule_fixed`
(`CFT/ClassFormations/FiniteLayerClassModule.lean`, task `class-formations-3-3-2`),
re-exported here for the `cf:inv-map` coverage. -/
-- blueprint.tex cf:inv-map (ii) (`C^U` is a class module for `G/U`)
theorem fixedRep_isClassModule {A : Rep ℤ G} (fm : FormationModule A)
    (U : OpenSubgroup G) [(U : Subgroup G).Normal]
    [Finite (G ⧸ (U : Subgroup G))] :
    IsClassModule (Rep.quotientToInvariants A (U : Subgroup G)) :=
  fm.isClassModule_fixed U

end PartTwo

/-! ## The cup/inv-inverse relation (`cf:inv-map-lean`) -/

section PartThree

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The `#G'`-torsion identification `cyclicTargetAddEquivZMod` sends the
distinguished generator `1/n mod ℤ = cyclicGen n` of `(1/n)ℤ/ℤ` to `1 ∈ ZMod n`.
This is the `symm` normalisation of `zmodAddEquivOfGenerator` (which sends
`1 ↦ cyclicGen n`). -/
-- blueprint.tex cf:axioms ((1/n)ℤ/ℤ ≅ ℤ/nℤ; generator ↦ 1)
theorem cyclicTargetAddEquivZMod_cyclicGen {n : ℕ} (hn : n ≠ 0) :
    cyclicTargetAddEquivZMod hn
        (⟨cyclicGen n, AddSubgroup.mem_zmultiples _⟩ : cyclicTarget n) = 1 := by
  rw [cyclicTargetAddEquivZMod]
  exact zmodAddEquivOfGenerator_symm_apply_generator _ _

/-- Transport of an integer multiple across a `ZMod` index equality: the cast
`h ▸ -` commutes with `m • -`. -/
private theorem zmod_eqRec_zsmul_one {a b : ℕ} (h : a = b) (m : ℤ) :
    (h ▸ (m • (1 : ZMod a)) : ZMod b) = m • (1 : ZMod b) := by
  subst h; rfl

omit [IsTopologicalGroup G] in
/-- **`cf:inv-map-lean` — `inv_{G/U}` is the inverse of cup-with-`γ_U`.**

The final sentence of `cf:inv-map`(ii)'s proof (blueprint `\label{cf:inv-map-lean}`):
by the invariant maps of `tn:cup-delta-gamma`, the invariant isomorphism
`inv_{G/U} = invLayer A fm U` is the inverse of the degree-`0` cup-with-`γ_U`
isomorphism `Ĥ⁰(G/U, ℤ) ≃ Ĥ²(G/U, C^U)` — i.e. it agrees with
`TateCohomology.inv` (which is *defined* as the inverse of that cup iso `δ²`,
`tn:cup-delta-gamma`), under the identifications
`Ĥ²(G/U, C^U) ≅ Ĥ²_Tate(G/U, C^U)` (`tateCohomologyIsoGroupCohomology`, and the
full-subgroup restriction `tateCohomologyResTopIso` for `H = ⊤`) and
`ZMod #(G/U) ≅ (1/[G:U])ℤ/ℤ = cyclicTarget [G:U]` (`cyclicTargetAddEquivZMod`).

Concretely, for a class formation on `A : Rep ℤ G` and an open normal `U ◁ G`
with `G/U` finite, taking any 2-cocycle `c` on `C^U = Rep.quotientToInvariants A U` representing
the fundamental class `γ_U = fundamentalClassLayer fm U` (hypothesis `hc`; such
`c` exists as `H2π` is surjective), and the class-module / fundamental-class
witnesses `hC`, `hγ` (which hold by `fixedRep_isClassModule` and
`fundamentalClassLayer_isFundamental`): for every `y ∈ Ĥ²(G/U, C^U)`, applying
`TateCohomology.inv … ⊤` to `y` (transported to Tate cohomology) agrees, under
the `ZMod ↔ cyclicTarget` identification, with `invLayer A fm U y`.

Proof (`dual-4-3-2-2-1-3-2`): both sides are additive in `y`, and `γ_U`
generates `Ĥ²(G/U, C^U)` (it is `inv_{G/U}⁻¹` of the target generator), so it
suffices to check the two normalisations at `y = γ_U`.  There `hc` identifies
`(Ĥ² ≅ H²).inv γ_U` with `tateClassOfCocycle`, and the `H = ⊤` restriction form
`inv_resTopIso_inv_tateClass` gives value `1`; on the cyclic side
`inv_{G/U} γ_U = 1/[G:U]` and `cyclicTargetAddEquivZMod` sends `1/[G:U] ↦ 1`.
Reuse: `invLayer` / `fundamentalClassLayer` / `cyclicTarget` from Part 9;
`TateCohomology.inv` and the cup machinery from `CFT/TateNakayama/Theorem.lean`.
No local proxy for the cup iso is introduced. -/
-- blueprint.tex cf:inv-map-lean (final sentence of cf:inv-map(ii); cf. tn:cup-delta-gamma)
theorem invLayer_eq_tateNakayamaInv {A : Rep ℤ G} (fm : FormationModule A)
    (U : OpenSubgroup G) [(U : Subgroup G).Normal]
    [Finite (G ⧸ (U : Subgroup G))] [DecidableEq (G ⧸ (U : Subgroup G))]
    [Finite ↥(⊤ : Subgroup (G ⧸ (U : Subgroup G)))]
    (c : cocycles₂ (Rep.quotientToInvariants A (U : Subgroup G)))
    (hc : (H2π (Rep.quotientToInvariants A (U : Subgroup G))).hom c = fundamentalClassLayer fm U)
    (hC : IsClassModule (Rep.quotientToInvariants A (U : Subgroup G)))
    (hγ : IsFundamentalClass (Rep.quotientToInvariants A (U : Subgroup G))
        (TateCohomology.tateClassOfCocycle (Rep.quotientToInvariants A (U : Subgroup G)) c))
    (y : groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) 2) :
    TateCohomology.inv (Rep.quotientToInvariants A (U : Subgroup G)) c hC hγ
        (⊤ : Subgroup (G ⧸ (U : Subgroup G)))
        ((TateCohomology.tateCohomologyResTopIso
            (Rep.quotientToInvariants A (U : Subgroup G)) 2).inv.hom
          ((tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants A (U : Subgroup G)) 2).inv.hom y))
      = (show (U : Subgroup G).index
            = Nat.card ↥(⊤ : Subgroup (G ⧸ (U : Subgroup G))) from
          (Nat.card_congr (Subgroup.topEquiv).toEquiv).symm) ▸
          (cyclicTargetAddEquivZMod
            (by
              have : Finite (G ⧸ (U : Subgroup G)) := Finite.of_fintype _
              exact Subgroup.index_ne_zero_of_finite)
            (invLayer A fm U y)) := by
  classical
  set γ := fundamentalClassLayer fm U with hγdef
  have hn : (U : Subgroup G).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  -- **Base case at `γ_U`, invariant side.**  Under `hc` (`H2π c = γ_U`),
  -- `(Ĥ² ≅ H²).inv γ_U = tateClassOfCocycle C c`, and the `H = ⊤` restriction
  -- form of the `inv`-normalisation `inv_resTopIso_inv_tateClass` gives `= 1`.
  have hL : TateCohomology.inv (Rep.quotientToInvariants A (U : Subgroup G)) c hC hγ
        (⊤ : Subgroup (G ⧸ (U : Subgroup G)))
        ((TateCohomology.tateCohomologyResTopIso
            (Rep.quotientToInvariants A (U : Subgroup G)) 2).inv.hom
          ((tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants A (U : Subgroup G)) 2).inv.hom γ)) = 1 := by
    rw [← hc]
    exact TateCohomology.inv_resTopIso_inv_tateClass
      (Rep.quotientToInvariants A (U : Subgroup G)) c hC hγ
  -- **Base case at `γ_U`, cyclic-target side.**  `inv_{G/U} γ_U = 1/[G:U]`
  -- (definition of `γ_U`), and `cyclicTargetAddEquivZMod` sends `1/[G:U] ↦ 1`.
  have hR : cyclicTargetAddEquivZMod hn (invLayer A fm U γ) = 1 := by
    rw [hγdef, invLayer_fundamentalClassLayer]
    exact cyclicTargetAddEquivZMod_cyclicGen hn
  -- `γ_U` generates `Ĥ²(G/U, C^U)` (it is `inv_{G/U}⁻¹` of the target generator).
  have hgenγ : AddSubgroup.zmultiples γ = ⊤ := by
    rw [hγdef]
    exact zmultiples_fundamentalClassLayer fm U
  -- Reduce to the generator: `y = m • γ_U`.
  have hy : y ∈ AddSubgroup.zmultiples γ := by rw [hgenγ]; exact AddSubgroup.mem_top y
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
  subst hm
  -- Both sides are additive in `y`; push the `m • -` outward everywhere.
  simp only [map_zsmul]
  rw [hL, hR, zmod_eqRec_zsmul_one]

end PartThree

end ClassFieldTheory
