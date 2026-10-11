/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures
public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportCokerCoeff

public import CFT.RepresentationTheory.Homological.ContCohomology.USideCochainColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportTermKernel


/-!
# Part 7: coker-side finite-layer cochain colimit and vanishing of `colim Hⁱ(coker_U)`

Proof half of `triviality-2-3-2-2-4-2-1-1-1-3-1`
(`triviality-2-3-2-2-4-2-1-1-1-3-1-2`).

The coker-side continuous-cohomology system `coeffCokerLayerSystem A H i`
(`LayerTransportCokerCoeff.lean`, `U ↦ Hⁱ_cont(HU/U, coker_U)`) has each layer
group `HU/U = (layerHom H U).range` **finite**, so — exactly as the domain-side
`uSideLayerSystem` (`USideCochainColimit.lean`) — its filtered colimit over the
open normal subgroups `U ⊴ G` is the degree-`i` homology of the filtered colimit
of the *coker* finite-layer cochain complexes `C^•(HU/U, coker_U) =
inhomogeneousCochains (cokerRep A H U)`.

The final vanishing

    IsZero (colimit (coeffCokerLayerSystem A H i))

is then: `colim Hⁱ(coker_U) ≅ Hⁱ(colim C^•(coker_U))`, and the colimit of the
coker cochain complexes is `0` (its coefficient colimit is `colim_U coker_U = 0`
by part (a) `colim_coeffCoker_isZero`, `LayerTransportTermKernel.lean`), so
`Hⁱ(0) = 0`.

## Main definitions / results

* `cokerCochainSystem A H n` — the coker-side finite-layer cochain diagram
  `U ↦ inhomogeneousCochains (cokerRep A H U)` with transitions `cochainsMap
  (layerRangeMap H h) (cokerCoeffMap A H h)`; analogue of `uSideCochainSystem`.
* `cokerCochainCocone`, `isColimit_homology_cokerCochainCocone`,
  `cokerCochainBridgeNatIso` — the tautological colimit cocone, its homology-level
  colimit, and the bridge nat-iso to `coeffCokerLayerSystem`, all mirroring the
  domain-side constructions.
* `coeffCokerLayerColimHomologyIso` — `colimit (coeffCokerLayerSystem A H n) ≅
  Hⁿ(colimit (cokerCochainSystem A H n))`; mirror of `uSideLayerColimHomologyIso`.
* `colim_cokerCochain_isZero` — `IsZero (colimit (cokerCochainSystem A H i))`
  (deferred to the follow-up proof task).
* `colim_coeffCokerLayerSystem_isZero` — the deliverable
  `IsZero (colimit (coeffCokerLayerSystem A H i))`.

## Reuse

`cokerRep`, `cokerCoeffMap`(`_π_apply`), `cokerProj_surjective`, `cokerRangeInflMap`,
`cokerInflationMap`, `coeffCokerLayerSystem` (`LayerTransportCokerCoeff.lean`);
`cochainsMap_hom_congr'`, `CofilteredSystem.preservesColimitsOfShape_homologyFunctor`
(`USideCochainColimit.lean`); `finiteGroupCohomologyIso` (`FiniteGroupCohomology.lean`);
`layerRangeMap_refl/_comp` (`LayerTransportSystems.lean`);
`colim_coeffCoker_isZero` (`LayerTransportTermKernel.lean`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep groupCohomology

namespace ContinuousCohomology

universe u

section CokerCochain

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G)

/-- **The coker-side chain-level inflation** `C^•(HU/U, coker_U) ⟶ C^•(HV/V,
coker_V)` for `V ≤ U` (both open normal): the `cochainsMap` of the layer-group
tower map `layerRangeMap H h` and the coker coefficient morphism
`cokerCoeffMap A H h`.  Chain-level lift of `cokerRangeInflMap A H h n`.

`@[implicit_reducible]`: a transparent wrapper — one `cochainsMap` of known maps. -/
-- blueprint.tex triviality:sylow (2) (coker-side chain-level inflation)
@[implicit_reducible]
noncomputable def cokerCochainMap {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    inhomogeneousCochains (cokerRep A H U) ⟶ inhomogeneousCochains (cokerRep A H V) :=
  groupCohomology.cochainsMap (layerRangeMap H h) (cokerCoeffMap A H h)

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- Coker-side chain-level inflation of a subgroup into itself is the identity. -/
@[simp]
theorem cokerCochainMap_refl {U : OpenNormalSubgroup G} :
    cokerCochainMap A H (le_refl (U : Subgroup G)) = 𝟙 _ := by
  rw [cokerCochainMap]
  refine Eq.trans
    (cochainsMap_hom_congr' (layerRangeMap_refl H) (cokerCoeffMap A H (le_refl _))
      (𝟙 _) ?_) groupCohomology.cochainsMap_id
  apply LinearMap.ext
  intro m
  obtain ⟨y, rfl⟩ := cokerProj_surjective A H U m
  rw [cokerCoeffMap_π_apply A H (le_refl (U : Subgroup G)) y]
  rfl

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- Transitivity of the coker-side chain-level inflation for `W ≤ V ≤ U`. -/
theorem cokerCochainMap_comp {W V U : OpenNormalSubgroup G}
    (h₁ : (V : Subgroup G) ≤ (U : Subgroup G))
    (h₂ : (W : Subgroup G) ≤ (V : Subgroup G)) :
    cokerCochainMap A H h₁ ≫ cokerCochainMap A H h₂
      = cokerCochainMap A H (h₂.trans h₁) := by
  have hcomp := groupCohomology.cochainsMap_comp
    (layerRangeMap H h₁) (layerRangeMap H h₂)
    (A := cokerRep A H U) (B := cokerRep A H V) (C := cokerRep A H W)
    (cokerCoeffMap A H h₁) (cokerCoeffMap A H h₂)
  rw [cokerCochainMap, cokerCochainMap, cokerCochainMap]
  refine hcomp.symm.trans ?_
  refine cochainsMap_hom_congr' (layerRangeMap_comp H h₁ h₂) _ _ ?_
  apply LinearMap.ext
  intro m
  obtain ⟨y, rfl⟩ := cokerProj_surjective A H U m
  have hL : (((Rep.resFunctor (layerRangeMap H h₂)).map (cokerCoeffMap A H h₁) ≫
        cokerCoeffMap A H h₂).hom.toLinearMap)
        ((cokernel.π (coeffComparison A H U)).hom.toLinearMap y)
      = (cokerCoeffMap A H h₂).hom.toLinearMap ((cokerCoeffMap A H h₁).hom.toLinearMap
        ((cokernel.π (coeffComparison A H U)).hom.toLinearMap y)) := rfl
  rw [hL, cokerCoeffMap_π_apply A H h₁ y,
    cokerCoeffMap_π_apply A H h₂ ((codCoeffIncl A H h₁).hom.toLinearMap y),
    cokerCoeffMap_π_apply A H (h₂.trans h₁) y]
  congr 1

/-- **The coker-side finite-layer cochain diagram** as a functor on the poset of
open normal subgroups of `G` (opposite category), `U ↦ C^•(HU/U, coker_U) =
inhomogeneousCochains (cokerRep A H U)` with the coker-side chain-level inflation
maps as transitions.  Analogue of `uSideCochainSystem`.

`@[implicit_reducible]`: a transparent wrapper — `Functor.mk` of known objects and of the maps
`cokerCochainMap`, the functor laws `Prop` fields. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (coker-side cochain diagram over `U`)
@[implicit_reducible]
noncomputable def cokerCochainSystem (n : ℕ) :
    (OpenNormalSubgroup G)ᵒᵖ ⥤ CochainComplex (ModuleCat k) ℕ where
  obj U := inhomogeneousCochains (cokerRep A H U.unop)
  map {U V} f := cokerCochainMap A H
    (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx)
  map_id _ := have _ := n; cokerCochainMap_refl A H
  map_comp _ _ := (cokerCochainMap_comp A H _ _).symm

/-- **The tautological colimit cocone** of the coker-side cochain diagram
(`colimit.cocone`, a colimit by construction).  Analogue of `uSideCochainCocone`.

`@[implicit_reducible]`: a transparent wrapper — literally
`colimit.cocone (cokerCochainSystem A H n)`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (coker-side cochain colimit cocone)
@[implicit_reducible]
noncomputable def cokerCochainCocone (n : ℕ) : Cocone (cokerCochainSystem A H n) :=
  colimit.cocone (cokerCochainSystem A H n)

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **The homology functor sends the coker-side cochain colimit cocone to a
colimit cocone** (`profinite-cohom:colim`).  Mirror of
`isColimit_homology_uSideCochainCocone`. -/
-- blueprint.tex profinite-cohom:colim, triviality:sylow (2) (homology of coker-side colimit)
theorem isColimit_homology_cokerCochainCocone (n : ℕ) :
    Nonempty (IsColimit
      ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapCocone
        (cokerCochainCocone A H n))) := by
  have := CofilteredSystem.preservesColimitsOfShape_homologyFunctor
    (k := k) (J := (OpenNormalSubgroup G)ᵒᵖ) (ComplexShape.up ℕ) n
  exact ⟨isColimitOfPreserves _ (colimit.isColimit (cokerCochainSystem A H n))⟩

/-- **Coker-side finite-layer bridge natural isomorphism** identifying the
degree-`n` homology of the coker cochain system with the coker-side
continuous-cohomology layer system `coeffCokerLayerSystem A H n`.  Componentwise
`(finiteGroupCohomologyIso (cokerRep A H U) n).symm`; naturality is the definition
of `cokerInflationMap` together with the definitional identity
`cokerRangeInflMap = groupCohomology.map = homologyMap (cochainsMap …) =
homologyFunctor n .map (cokerCochainMap …)`.  Mirror of
`uSideCochainBridgeNatIso`. -/
-- blueprint.tex triviality:sylow (2), profinite-cohom:colim (coker-side finite-layer bridge iso)
noncomputable def cokerCochainBridgeNatIso (n : ℕ) :
    cokerCochainSystem A H n ⋙
        HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n
      ≅ coeffCokerLayerSystem A H n :=
  NatIso.ofComponents
    (fun U => (finiteGroupCohomologyIso (cokerRep A H U.unop) n).symm)
    (by
      intro U V f
      have h : (V.unop : Subgroup G) ≤ U.unop := fun _ hx => (leOfHom f.unop) hx
      change HomologicalComplex.homologyMap (cokerCochainMap A H h) n
            ≫ (finiteGroupCohomologyIso (cokerRep A H V.unop) n).inv
          = (finiteGroupCohomologyIso (cokerRep A H U.unop) n).inv
            ≫ cokerInflationMap A H h n
      rw [cokerInflationMap, Iso.inv_hom_id_assoc]
      rfl)

/-- **Coker-side finite-layer colimit-comparison iso** (`profinite-cohom:colim` /
`triviality:sylow` (2)): the filtered colimit over `U ⊴ G` of the coker-side
continuous-cohomology system `coeffCokerLayerSystem A H n` is the degree-`n`
homology of the filtered colimit of the coker finite-layer cochain complexes.
Mirror of `uSideLayerColimHomologyIso`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite, profinite-cohom:colim
noncomputable def coeffCokerLayerColimHomologyIso (n : ℕ) :
    colimit (coeffCokerLayerSystem A H n) ≅
      (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).obj
        (colimit (cokerCochainSystem A H n)) := by
  have hcoch := (isColimit_homology_cokerCochainCocone A H n).some
  have hpre : IsColimit
      ((Cocone.precompose (cokerCochainBridgeNatIso A H n).inv).obj
        ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapCocone
          (cokerCochainCocone A H n))) :=
    (IsColimit.precomposeInvEquiv (cokerCochainBridgeNatIso A H n) _).symm hcoch
  exact (colimit.isColimit (coeffCokerLayerSystem A H n)).coconePointUniqueUpToIso hpre

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **Identity law (underlying linear map) for the coker coefficient transition.**
At a subgroup into itself the coker coefficient morphism has underlying linear
map the identity; the underlying-map version of `cokerCochainMap_refl`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (coker coeff transition, refl law)
theorem cokerCoeffMap_refl_toLinearMap {U : OpenNormalSubgroup G} :
    (cokerCoeffMap A H (le_refl (U : Subgroup G))).hom.toLinearMap = LinearMap.id := by
  apply LinearMap.ext
  intro m
  obtain ⟨y, rfl⟩ := cokerProj_surjective A H U m
  rw [cokerCoeffMap_π_apply A H (le_refl (U : Subgroup G)) y]
  rfl

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **Composition law (underlying linear map) for the coker coefficient
transition** for `W ≤ V ≤ U`; the underlying-map version of
`cokerCochainMap_comp`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (coker coeff transition, comp law)
theorem cokerCoeffMap_comp_toLinearMap {W V U : OpenNormalSubgroup G}
    (h₁ : (V : Subgroup G) ≤ (U : Subgroup G))
    (h₂ : (W : Subgroup G) ≤ (V : Subgroup G)) :
    (cokerCoeffMap A H (h₂.trans h₁)).hom.toLinearMap
      = (cokerCoeffMap A H h₂).hom.toLinearMap ∘ₗ (cokerCoeffMap A H h₁).hom.toLinearMap := by
  apply LinearMap.ext
  intro m
  obtain ⟨y, rfl⟩ := cokerProj_surjective A H U m
  rw [LinearMap.comp_apply, cokerCoeffMap_π_apply A H h₁ y,
    cokerCoeffMap_π_apply A H h₂ ((codCoeffIncl A H h₁).hom.toLinearMap y),
    cokerCoeffMap_π_apply A H (h₂.trans h₁) y]
  congr 1

/-- **The coker coefficient (module) system** `U ↦ coker_U` as a functor to
`ModuleCat k`, with the underlying linear maps of the coker coefficient
transitions `cokerCoeffMap A H h` as transitions.  This is the degree-`0` object
system of `cokerCochainSystem` (the singleton `Fin 0 → HU/U`), and its filtered
colimit vanishes (`colim_cokerCoeffModuleSystem_isZero`, from part (a)).

`@[implicit_reducible]`: a transparent wrapper — `Functor.mk` of the known objects
`ModuleCat.of k (cokerRep A H U).V` and the maps `ModuleCat.ofHom` of `cokerCoeffMap`, the functor
laws `Prop` fields; consumers read `C.obj U` as the coker module and `C.map` as `cokerCoeffMap`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (coker coefficient module system)
@[implicit_reducible]
noncomputable def cokerCoeffModuleSystem :
    (OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat.{u} k where
  obj U := ModuleCat.of k (cokerRep A H U.unop).V
  map {U V} f := ModuleCat.ofHom (cokerCoeffMap A H
    (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx)).hom.toLinearMap
  map_id U := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_ofHom, ModuleCat.hom_id, cokerCoeffMap_refl_toLinearMap]
  map_comp {U V W} f g := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
      cokerCoeffMap_comp_toLinearMap]

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- **Vanishing of the coker coefficient (module) colimit** (`triviality:sylow`
clause (2), `prop:colim-finite`): the filtered colimit over `U ⊴ G` of the coker
coefficient system `U ↦ coker_U` vanishes.  This is the bridge to part (a)
`colim_coeffCoker_isZero` (`LayerTransportTermKernel.lean`): `cokerCoeffModuleSystem`
is the underlying-module system of the `Rep`-level cokernels `cokerRep A H U`,
which agrees with the `ModuleCat`-level cokernel system `coeffCokerSystem A H`
(the `forget₂ (Rep k G) (ModuleCat k)` preserves the cokernel of `coeffComparison`),
whose colimit is `0`.  Deferred to the follow-up bridge task. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (colim_U coker_U = 0, module system)
theorem colim_cokerCoeffModuleSystem_isZero (hA : IsDiscrete A)
    (hHc : IsClosed (H : Set G)) :
    IsZero (colimit (cokerCoeffModuleSystem A H)) := by
  -- The cokernel-projection natural transformation from the codomain module
  -- system `(res A)^{H∩U}` onto `cokerCoeffModuleSystem`; componentwise the
  -- underlying map of `cokernel.π (coeffComparison A H U)`.
  let P : (restrictionIndexFunctor H ⋙ fixedModuleSystem (Rep.res H.subtype A)) ⟶
      cokerCoeffModuleSystem A H :=
    { app := fun U => ModuleCat.ofHom (cokernel.π (coeffComparison A H U.unop)).hom.toLinearMap
      naturality := fun U V f => by
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun y => ?_
        exact (cokerCoeffMap_π_apply A H
          (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx) y).symm }
  -- `P` is a pointwise epi (each `cokernel.π` is surjective).
  have hPepi : Epi P := by
    rw [NatTrans.epi_iff_epi_app]
    intro U
    rw [ModuleCat.epi_iff_surjective]
    exact cokerProj_surjective A H U.unop
  -- The comparison natTrans followed by the projection is zero, componentwise
  -- `cokernel.π ∘ coeffComparison = 0`.
  have hPzero : coeffComparisonModuleNatTrans A H ≫ P = 0 := by
    ext U x
    exact congrArg (fun m => m.hom.toLinearMap x)
      (cokernel.condition (coeffComparison A H U.unop))
  -- Mirror of `colim_coeffCoker_isZero`: the colimit comparison is an iso, so the
  -- colimit projection (an epi) is annihilated by it, hence zero.
  have : IsIso (colim.map (coeffComparisonModuleNatTrans A H)) :=
    colimMap_coeffComparison_isIso A H hA hHc
  have hcomp : colim.map (coeffComparisonModuleNatTrans A H) ≫ colim.map P = 0 := by
    rw [← Functor.map_comp, hPzero, Functor.map_zero]
  have hproj0 : colim.map P = 0 :=
    (cancel_epi (colim.map (coeffComparisonModuleNatTrans A H))).mp
      (by rw [hcomp, comp_zero])
  have : Epi (colim.map P) := inferInstance
  have := IsZero.of_epi_eq_zero (colim.map P) hproj0
  simpa using this

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- **Degreewise vanishing of the colimit of the coker cochain complexes.** In
each cohomological degree `p`, the filtered colimit over `U ⊴ G` of the coker
finite-layer cochain module `C^p(HU/U, coker_U) = ((Fin p → HU/U) → coker_U)`
vanishes.

Proof: a filtered colimit in `ModuleCat k` is zero iff each of its elements is
zero.  A representative `a : (Fin p → HU/U) → coker_U` at layer `U` has finite
domain (`HU/U = (layerHom H U).range` is finite), so its finitely many values
`a s ∈ coker_U` are, one by one, killed by the coker coefficient transition to
some deeper layer `V_s ⊴ G` (the coker coefficient colimit
`colim_cokerCoeffModuleSystem_isZero` vanishes, so each class `[a s]` is `0`).
Taking `W := ⨅_s V_s ⊴ G` (a finite meet of open normal subgroups), the transition
`cokerCoeffMap : coker_U → coker_W` kills *every* value `a s` (functoriality of
`cokerCoeffModuleSystem` factors it through `coker_{V_s}`), hence the cochain
transition `a ↦ (g ↦ cokerCoeffMap (a (layerRangeMap ∘ g)))` sends `a` to `0` at
layer `W`.  So the colimit injection of `a` is `0`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (degreewise colim C^p(coker_U) = 0)
-- Long proof (≈43 tactic lines), PORT_STANDARD rule 7. Is the length necessary? Mostly: the
-- argument is the docstring's four steps (pick a representative, kill each of its finitely many
-- values at some layer, take the finite meet `W`, push through the cochain transition), each a
-- few lines of `Concrete.colimit_*` / `Finset.inf'` bookkeeping. Is there a general lemma to
-- extract? "Finitely many elements of a filtered diagram with zero colimit die at a common stage"
-- is general, but this is its only consumer here, so it stays inline. Is the strategy
-- suboptimal or circular? No: it is the elementwise description of filtered colimits in
-- `ModuleCat`, and it uses only `colim_cokerCoeffModuleSystem_isZero`, proved above.
theorem colim_cokerCochain_degree_isZero (hA : IsDiscrete A)
    (hHc : IsClosed (H : Set G)) (i p : ℕ) :
    IsZero (colimit (cokerCochainSystem A H i ⋙
      HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) p)) := by
  classical
  set F := cokerCochainSystem A H i ⋙
    HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) p
  set C := cokerCoeffModuleSystem A H
  have hCzero : IsZero (colimit C) := colim_cokerCoeffModuleSystem_isZero A H hA hHc
  have : Subsingleton ((colimit C : ModuleCat.{u} k) : Type u) :=
    ModuleCat.subsingleton_of_isZero hCzero
  have hvanish : ∀ (U : (OpenNormalSubgroup G)ᵒᵖ) (y : C.obj U),
      ∃ (V : (OpenNormalSubgroup G)ᵒᵖ) (m : U ⟶ V), (C.map m).hom y = 0 := by
    intro U y
    exact Concrete.colimit_rep_eq_zero (R := k) C U y (Subsingleton.elim _ _)
  suffices h : ∀ z : ((colimit F : ModuleCat.{u} k) : Type u), z = 0 by
    have : Subsingleton ((colimit F : ModuleCat.{u} k) : Type u) := ⟨fun x y => by rw [h x, h y]⟩
    exact ModuleCat.isZero_of_subsingleton (colimit F)
  intro z
  obtain ⟨U, a, rfl⟩ := Concrete.colimit_exists_rep F z
  have : Fintype ((layerHom H U.unop).range) := Fintype.ofFinite _
  have : Nonempty (Fin p → (layerHom H U.unop).range) := ⟨fun _ => 1⟩
  have hchoice : ∀ s : Fin p → (layerHom H U.unop).range,
      ∃ (V : (OpenNormalSubgroup G)ᵒᵖ) (m : U ⟶ V), (C.map m).hom (a s) = 0 :=
    fun s => hvanish U (a s)
  choose Vfun mfun hmfun using hchoice
  set W : OpenNormalSubgroup G :=
    Finset.univ.inf' Finset.univ_nonempty (fun s => (Vfun s).unop) with hW
  have hWle : ∀ s, W ≤ (Vfun s).unop := fun s =>
    Finset.inf'_le _ (Finset.mem_univ s)
  have hWU : (W : Subgroup G) ≤ U.unop := by
    obtain ⟨s0⟩ := (inferInstance : Nonempty (Fin p → (layerHom H U.unop).range))
    exact le_trans (hWle s0) (fun _ hx => (leOfHom (mfun s0).unop) hx)
  set m : U ⟶ Opposite.op W := (homOfLE hWU).op with hm
  have hkill : ∀ s, (C.map m).hom (a s) = 0 := by
    intro s
    have hfac : m = mfun s ≫ (homOfLE (hWle s)).op := Subsingleton.elim _ _
    rw [hfac, C.map_comp, ModuleCat.comp_apply, hmfun s, map_zero]
  have hFa : (F.map m).hom a = 0 := by
    refine funext (fun g => ?_)
    change (cokerCoeffMap A H _).hom.toLinearMap (a _) = 0
    exact hkill (fun j => layerRangeMap H hWU (g j))
  calc (colimit.ι F U) a
      = (F.map m ≫ colimit.ι F (Opposite.op W)) a := by rw [colimit.w]
    _ = (colimit.ι F (Opposite.op W)) ((F.map m) a) := by rw [ModuleCat.comp_apply]
    _ = (colimit.ι F (Opposite.op W)) 0 := by rw [show (F.map m) a = 0 from hFa]
    _ = 0 := map_zero _

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- **Vanishing of the colimit of the coker cochain complexes.** Its coefficient
colimit is `colim_U coker_U = 0` (part (a) `colim_coeffCoker_isZero`), and the
continuous cochains on a zero coefficient vanish.

A cochain complex is zero iff each of its degree objects is zero
(`IsZero.iff_id_eq_zero`, applied degreewise), and the degree-`p` object of the
colimit is the colimit of the degree-`p` objects because
`HomologicalComplex.eval … p` preserves filtered colimits
(`preservesColimitIso`); each such degree colimit vanishes by
`colim_cokerCochain_degree_isZero`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (colim of coker cochain complexes = 0)
theorem colim_cokerCochain_isZero (hA : IsDiscrete A) (hHc : IsClosed (H : Set G)) (i : ℕ) :
    IsZero (colimit (cokerCochainSystem A H i)) := by
  rw [IsZero.iff_id_eq_zero]
  refine HomologicalComplex.hom_ext _ _ (fun p => ?_)
  have hz : IsZero ((colimit (cokerCochainSystem A H i)).X p) :=
    IsZero.of_iso (colim_cokerCochain_degree_isZero A H hA hHc i p)
      (preservesColimitIso
        (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) p)
        (cokerCochainSystem A H i))
  simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f]
  exact hz.eq_of_src _ _

/-- **Vanishing of the cokernel-cohomology filtered colimit** (`triviality:sylow`
clause (2), `prop:colim-finite`): for a discrete `G`-module `A` and closed `H`,
the filtered colimit over `U ⊴ G` of the coker-side continuous-cohomology system
vanishes in every degree.

`colim Hⁱ(coker_U) ≅ Hⁱ(colim C^•(coker_U))` (`coeffCokerLayerColimHomologyIso`),
and `colim C^•(coker_U) = 0` (`colim_cokerCochain_isZero`, from part (a)), so
`Hⁱ(0) = 0`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (colim Hⁱ(coker_U) = 0)
theorem colim_coeffCokerLayerSystem_isZero (hA : IsDiscrete A)
    (hHc : IsClosed (H : Set G)) (i : ℕ) :
    IsZero (colimit (coeffCokerLayerSystem A H i)) := by
  refine IsZero.of_iso ?_ (coeffCokerLayerColimHomologyIso A H i)
  exact Functor.map_isZero _ (colim_cokerCochain_isZero A H hA hHc i)

end CokerCochain

end ContinuousCohomology
