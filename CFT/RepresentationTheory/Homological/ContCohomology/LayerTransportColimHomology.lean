/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HSideColimitModule

public import CFT.RepresentationTheory.Homological.ContCohomology.Colimit

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousCochain

public import CFT.RepresentationTheory.Homological.ContCohomology.USideCochainColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.CoeffColimitIso


/-!
# Part 7 (P3): homology preserves the filtered colimit — codomain (`H`-side) iso

This module builds the **non-circular** finite-layer colimit-comparison
isomorphism for the codomain (`H/(H∩U)`-side) system
`hSideLayerSystem A H hHc n`, identifying its filtered colimit over the open
normal subgroups `U ⊴ G` with the **degree-`n` homology of the filtered colimit
of the `H`-side finite-layer continuous cochain complexes**.

This is a sub-lemma (P3) of the Route-A proof of
`colimMap_layerTransportNatTrans_isIso`
(`LayerTransportColimitHomologyIdentify.lean`).  It is deliberately built
*without* using `uSideLayerColimitIso` / `layerTransport_colimMap_isIso` (those
are built FROM the very iso being proved — see the parent task's `notes:`), only
from the profinite colimit description infrastructure of `Colimit.lean`.

## Construction (`H`-side)

`isColimit_homology_finiteLayerCochainCocone (Rep.res H.subtype A)` gives a
colimit cocone over `finiteLayerCochainSystem (res A) ⋙ homologyFunctor n`, whose
apex is the degree-`n` homology `Hⁿ(C^•(H, res A))` of the filtered colimit of
the finite-layer cochain complexes (`contCochainComplex (res A)`).  Precomposing
along the bridge natural iso `finiteLayerBridgeNatIso (res A) n` turns this into a
colimit over the forgotten continuous finite-layer inflation system
`finiteLayerSystemCont (res A) n ⋙ forgetTopModuleCat k`, with the same apex.
Whiskering along the cofinal reindexing `restrictionIndexFunctor H`
(`restrictionIndexFunctor_final`) lands on the codomain-side system
`hSideLayerSystem A H hHc n`.  Comparing with the tautological colimit cocone
via `IsColimit.coconePointUniqueUpToIso` yields the iso.

## Main statement

* `ContinuousCohomology.hSideLayerColimHomologyIso` —
  `colimit (hSideLayerSystem A H hHc n) ≅
     (homologyFunctor n).obj (contCochainComplex (Rep.res H.subtype A))`.

The domain-side (`HU/U`-side) analogue for `uSideLayerSystem` is filed as a
follow-up child (it needs the domain-side finite-layer cochain system, a heavier
build not yet present).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep

namespace ContinuousCohomology

universe u

section HSide

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G)

/-- The degree-`n` homology functor on `CochainComplex (ModuleCat k) ℕ`. -/
noncomputable abbrev homologyFunctorN (n : ℕ) :=
  HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n

/-- **`H`-side finite-layer colimit-comparison iso (P3, non-circular),
`profinite-cohom:colim` / `triviality:sylow` (2).**

For a **closed** subgroup `H ⊆ G` of a profinite group and a **discrete**
`G`-module `A`, the filtered colimit over `U ⊴ G` of the codomain-side system
`hSideLayerSystem A H hHc n` is identified with the degree-`n` homology of the
filtered colimit of the `H`-side finite-layer continuous cochain complexes:

  `colimit (hSideLayerSystem A H hHc n)
     ≅ Hⁿ(colim_U C^•(H/(H∩U), (res A)^{H∩U})) = Hⁿ(C^•(H, res A))`.

This is one of the two finite-layer colimit-comparison isos the Route-A
conjugation (`triviality-2-3-2-2-4-2-2-2-1-1-5`) needs.  It is built purely from
the profinite colimit description (`Colimit.lean`) and finality of the reindexing
`U ↦ H ∩ U`, with no dependence on `layerTransport_colimMap_isIso`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite, profinite-cohom:colim
noncomputable def hSideLayerColimHomologyIso (hHc : IsClosed (H : Set G))
    (hA : IsDiscrete A) (n : ℕ) :
    haveI : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
    colimit (hSideLayerSystem A H hHc n) ≅
      (homologyFunctorN (k := k) n).obj (contCochainComplex (Rep.res H.subtype A)) := by
  haveI : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
  -- Homology-level colimit cocone over `finiteLayerCochainSystem (res A) ⋙ Hⁿ`.
  have hcoch :=
    (isColimit_homology_finiteLayerCochainCocone (Rep.res H.subtype A)
      (isDiscrete_res A H hA) n).some
  -- Precompose along the bridge iso of diagrams to a colimit over the forgotten
  -- continuous finite-layer inflation system, with the same apex.
  have hpre : IsColimit
      ((Cocone.precompose (finiteLayerBridgeNatIso (Rep.res H.subtype A) n).hom).obj
        ((homologyFunctorN (k := k) n).mapCocone
          (finiteLayerCochainCocone (Rep.res H.subtype A)))) :=
    (IsColimit.precomposeHomEquiv (finiteLayerBridgeNatIso (Rep.res H.subtype A) n) _).symm hcoch
  -- Whisker along the cofinal reindexing functor `U ↦ H ∩ U` to reach
  -- `hSideLayerSystem A H hHc n` (definitionally equal diagram).
  have hwhisk : IsColimit
      (((Cocone.precompose (finiteLayerBridgeNatIso (Rep.res H.subtype A) n).hom).obj
        ((homologyFunctorN (k := k) n).mapCocone
          (finiteLayerCochainCocone (Rep.res H.subtype A)))).whisker
        (restrictionIndexFunctor H)) :=
    (Functor.Final.isColimitWhiskerEquiv (restrictionIndexFunctor H) _).symm hpre
  -- Compare with the tautological colimit cocone of `hSideLayerSystem`.
  exact (colimit.isColimit (hSideLayerSystem A H hHc n)).coconePointUniqueUpToIso hwhisk

omit [T2Space G] in
/-- Layer component of `hSideLayerColimHomologyIso`: the colimit insertion at `j`
followed by the comparison iso is the finite-layer bridge followed by `Hⁿ` of the
finite-layer cocone leg at `H ∩ j`.  Consumers rewrite with this instead of unfolding
the `coconePointUniqueUpToIso` construction. -/
theorem ι_hSideLayerColimHomologyIso_hom (hHc : IsClosed (H : Set G)) (hA : IsDiscrete A)
    (n : ℕ) (j : (OpenNormalSubgroup G)ᵒᵖ) :
    haveI : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
    colimit.ι (hSideLayerSystem A H hHc n) j ≫ (hSideLayerColimHomologyIso A H hHc hA n).hom
      = (finiteLayerBridgeNatIso (Rep.res H.subtype A) n).hom.app
            ((restrictionIndexFunctor H).obj j)
          ≫ (homologyFunctorN (k := k) n).map
              ((finiteLayerCochainCocone (Rep.res H.subtype A)).ι.app
                ((restrictionIndexFunctor H).obj j)) := by
  rw [hSideLayerColimHomologyIso, colimit.comp_coconePointUniqueUpToIso_hom]
  rfl

end HSide

section USide

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G)

/-- **Domain-side (`HU/U`-side) finite-layer colimit-comparison iso (P3b,
non-circular), `profinite-cohom:colim` / `triviality:sylow` (2).**

The domain-side analogue of `hSideLayerColimHomologyIso`: for a **discrete**
`G`-module `A` and a subgroup `H ⊆ G`, the filtered colimit over `U ⊴ G` of the
domain-side system `uSideLayerSystem A H n` (base groups `HU/U =
(layerHom H U).range`, coefficients `A^U = Rep.quotientToInvariants A U`) is identified with the
degree-`n` homology of the filtered colimit of the domain-side finite-layer
cochain complexes `uSideCochainSystem A H n`:

  `colimit (uSideLayerSystem A H n)
     ≅ Hⁿ(colim_U C^•(HU/U, A^U))`.

This is the second of the two finite-layer colimit-comparison isos the Route-A
conjugation needs (the first is `hSideLayerColimHomologyIso`).  Unlike the
H-side, the domain-side systems are already indexed over `(OpenNormalSubgroup
G)ᵒᵖ` directly, so there is **no** cofinal reindexing step: the construction is a
three-step reuse — the homology-level colimit cocone
`isColimit_homology_uSideCochainCocone`, precomposed along the domain-side bridge
nat-iso `uSideCochainBridgeNatIso`, compared with the tautological colimit cocone
of `uSideLayerSystem`.  It is built without any dependence on
`uSideLayerColimitIso` / `layerTransport_colimMap_isIso`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite, profinite-cohom:colim
noncomputable def uSideLayerColimHomologyIso (n : ℕ) :
    colimit (uSideLayerSystem A H n) ≅
      (homologyFunctorN (k := k) n).obj (colimit (uSideCochainSystem A H n)) := by
  -- Homology-level colimit cocone over `uSideCochainSystem ⋙ Hⁿ`.
  have hcoch := (isColimit_homology_uSideCochainCocone A H n).some
  -- Precompose along the domain-side bridge iso of diagrams to a colimit over
  -- `uSideLayerSystem A H n`, with the same apex.
  have hpre : IsColimit
      ((Cocone.precompose (uSideCochainBridgeNatIso A H n).inv).obj
        ((homologyFunctorN (k := k) n).mapCocone (uSideCochainCocone A H n))) :=
    (IsColimit.precomposeInvEquiv (uSideCochainBridgeNatIso A H n) _).symm hcoch
  -- Compare with the tautological colimit cocone of `uSideLayerSystem`.
  exact (colimit.isColimit (uSideLayerSystem A H n)).coconePointUniqueUpToIso hpre

omit [TotallyDisconnectedSpace G] in
/-- Layer component of `uSideLayerColimHomologyIso`: the colimit insertion at `U`
followed by the comparison iso is the inverse bridge followed by `Hⁿ` of the colimit
insertion of the cochain system.  Consumers rewrite with this instead of unfolding the
`coconePointUniqueUpToIso` construction. -/
theorem ι_uSideLayerColimHomologyIso_hom (n : ℕ) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    colimit.ι (uSideLayerSystem A H n) U ≫ (uSideLayerColimHomologyIso A H n).hom
      = (uSideCochainBridgeNatIso A H n).inv.app U
        ≫ (homologyFunctorN (k := k) n).map (colimit.ι (uSideCochainSystem A H n) U) := by
  rw [uSideLayerColimHomologyIso, colimit.comp_coconePointUniqueUpToIso_hom]
  rfl

end USide

section ContCochainsMapFunctoriality

/-!
### Functoriality helpers for `contCochainsMap`

The continuous-cochain pushforward `contCochainsMap`
(`ContinuousCochain.lean`) does not yet come with identity/composition/congruence
lemmas.  We supply them here (generic over arbitrary topological groups), mirror
of the ordinary `groupCohomology.cochainsMap_id` / `cochainsMap_comp` and the
chain-level `cochainInflationMap_refl` / `cochainInflationMap_comp`
(`ContinuousCochain.lean`).  They are what the two `U`-indexed continuous-cochain
systems `hSideContCochainSystem` / `uSideContCochainSystem` need to prove their
functor laws.
-/

variable {k : Type u} [CommRing k]

/-- **Congruence for `contCochainsMap`.**  If two continuous group homs are equal
and two coefficient morphisms have equal underlying linear maps, the induced
continuous-cochain pushforwards agree.  Continuous analogue of
`ContinuousCochain.cochainsMap_hom_congr` / `cochainsMap_hom_congr'`. -/
-- blueprint.tex profinite-cohom:colim (congruence for the continuous cochain pushforward)
theorem contCochainsMap_hom_congr {G₁ G₂ : Type u} [Group G₁] [Group G₂]
    [TopologicalSpace G₁] [TopologicalSpace G₂]
    {A' : Rep k G₂} {B' : Rep k G₁} {f₁ f₂ : G₁ →* G₂} (hf : f₁ = f₂)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (φ : Rep.res f₁ A' ⟶ B') (ψ : Rep.res f₂ A' ⟶ B')
    (hφ : φ.hom.toLinearMap = ψ.hom.toLinearMap) :
    contCochainsMap f₁ hf₁ φ = contCochainsMap f₂ hf₂ ψ := by
  subst hf
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext g
  rw [contCochainsMap_f_hom_apply, contCochainsMap_f_hom_apply]
  exact DFunLike.congr_fun hφ (x.val (fun t => f₁ (g t)))

/-- **Identity law for `contCochainsMap`.**  Continuous analogue of
`groupCohomology.cochainsMap_id`. -/
-- blueprint.tex profinite-cohom:colim (identity law for the continuous cochain pushforward)
theorem contCochainsMap_id {G₁ : Type u} [Group G₁] [TopologicalSpace G₁]
    (A' : Rep k G₁) :
    contCochainsMap (MonoidHom.id G₁) continuous_id (𝟙 A') = 𝟙 (contCochainComplex A') := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext g
  rw [contCochainsMap_f_hom_apply]
  rfl

/-- **Composition law for `contCochainsMap`.**  Continuous analogue of
`groupCohomology.cochainsMap_comp`. -/
-- blueprint.tex profinite-cohom:colim (composition law for the continuous cochain pushforward)
theorem contCochainsMap_comp {G₁ G₂ G₃ : Type u} [Group G₁] [Group G₂] [Group G₃]
    [TopologicalSpace G₁] [TopologicalSpace G₂] [TopologicalSpace G₃]
    {A' : Rep k G₃} {B' : Rep k G₂} {C' : Rep k G₁}
    (f : G₂ →* G₃) (hf : Continuous f) (g : G₁ →* G₂) (hg : Continuous g)
    (φ : Rep.res f A' ⟶ B') (ψ : Rep.res g B' ⟶ C') :
    contCochainsMap (f.comp g) (hf.comp hg) ((Rep.resFunctor g).map φ ≫ ψ)
      = contCochainsMap f hf φ ≫ contCochainsMap g hg ψ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext c
  rw [contCochainsMap_f_hom_apply]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp,
    Function.comp_apply]
  rw [contCochainsMap_f_hom_apply, contCochainsMap_f_hom_apply]
  rfl

end ContCochainsMapFunctoriality

section ContFiniteLayerSystem

/-!
### The generic continuous finite-layer cochain system

For a profinite (here: topological) group `H'` we assemble the
`(OpenNormalSubgroup H')ᵒᵖ`-indexed diagram
`N ↦ contCochainComplex (Rep.quotientToInvariants B N)` of *continuous* cochain complexes over
the finite discrete quotients `H' ⧸ N`, with the layer inflation transitions
given by `contCochainsMap` of the quotient map `H' ⧸ N₁ ↠ H' ⧸ N₂` and the
fixed-submodule inclusion `fixedIncl` (`FiniteLayers.lean`).  This is the
`contCochainComplex`-based analogue of the `inhomogeneousCochains`-based
`finiteLayerCochainSystem` (`ContinuousCochain.lean`); we need the
`contCochainComplex` version so that the natTrans component
`contCochainComplexPost (transportCoeff A H U)` (the sibling scaffold) typechecks
against its objects.  The functor laws are proved from the generic
`contCochainsMap_id` / `contCochainsMap_comp` / `contCochainsMap_hom_congr`
helpers above, mirroring `cochainInflationMap_refl` / `cochainInflationMap_comp`.
-/

variable {k H' : Type u} [CommRing k] [Group H'] [TopologicalSpace H']
  [IsTopologicalGroup H'] (B : Rep k H')

/-- The finite discrete quotient `H' ⧸ N` of an open normal subgroup carries the
discrete topology (`N` is open). -/
-- blueprint.tex profinite-cohom:colim (the finite discrete layers `H'/N`)
instance discreteTopologyQuotientONS (N : OpenNormalSubgroup H') :
    DiscreteTopology (H' ⧸ (N : Subgroup H')) :=
  QuotientGroup.discreteTopology_iff.mpr N.isOpen'

/-- **Continuous layer inflation** `C^•(H' ⧸ U, Bᵁ) ⟶ C^•(H' ⧸ V, Bⱽ)` for
`V ≤ U` (both normal, with discrete quotients): the `contCochainsMap` of the
quotient map `H' ⧸ V ↠ H' ⧸ U` (continuous, out of a discrete space) and the
coefficient inclusion `fixedIncl h : Bᵁ ↪ Bⱽ`.  Continuous analogue of
`cochainInflationMap` (`ContinuousCochain.lean`). -/
-- blueprint.tex profinite-cohom:colim (layer inflation on continuous cochains)
noncomputable def contLayerInflationMap {V U : Subgroup H'} [V.Normal] [U.Normal]
    [DiscreteTopology (H' ⧸ V)] (h : V ≤ U) :
    contCochainComplex (Rep.quotientToInvariants B U) ⟶
      contCochainComplex (Rep.quotientToInvariants B V) :=
  contCochainsMap (QuotientGroup.map (N := V) U (MonoidHom.id H') (by simpa using h))
    continuous_of_discreteTopology (fixedIncl h)

omit [IsTopologicalGroup H'] in
/-- Continuous layer inflation of a subgroup into itself is the identity (mirror
of `cochainInflationMap_refl`). -/
-- blueprint.tex profinite-cohom:colim (functoriality of the continuous transitions)
theorem contLayerInflationMap_refl {U : Subgroup H'} [U.Normal]
    [DiscreteTopology (H' ⧸ U)] :
    contLayerInflationMap B (le_refl U) = 𝟙 _ := by
  have hf : QuotientGroup.map U U (MonoidHom.id H') (by simp) = MonoidHom.id (H' ⧸ U) := by
    ext g; rfl
  rw [contLayerInflationMap]
  refine (contCochainsMap_hom_congr hf continuous_of_discreteTopology continuous_id
    (fixedIncl (le_refl U)) (𝟙 (Rep.quotientToInvariants B U)) ?_).trans (contCochainsMap_id _)
  ext x; rfl

omit [IsTopologicalGroup H'] in
/-- Transitivity of continuous layer inflation for `W ≤ V ≤ U` (mirror of
`cochainInflationMap_comp`). -/
-- blueprint.tex profinite-cohom:colim (functoriality of the continuous transitions)
theorem contLayerInflationMap_comp {W V U : Subgroup H'} [W.Normal] [V.Normal] [U.Normal]
    [DiscreteTopology (H' ⧸ W)] [DiscreteTopology (H' ⧸ V)] (h₁ : V ≤ U) (h₂ : W ≤ V) :
    contLayerInflationMap B h₁ ≫ contLayerInflationMap B h₂
      = contLayerInflationMap B (h₂.trans h₁) := by
  have hf : (QuotientGroup.map V U (MonoidHom.id H') (by simpa using h₁)).comp
      (QuotientGroup.map W V (MonoidHom.id H') (by simpa using h₂))
      = QuotientGroup.map W U (MonoidHom.id H') (by simpa using h₂.trans h₁) := by
    ext g; rfl
  have hcomp := contCochainsMap_comp
    (QuotientGroup.map V U (MonoidHom.id H') (by simpa using h₁))
    continuous_of_discreteTopology
    (QuotientGroup.map W V (MonoidHom.id H') (by simpa using h₂))
    continuous_of_discreteTopology
    (A' := Rep.quotientToInvariants B U) (B' := Rep.quotientToInvariants B V)
    (C' := Rep.quotientToInvariants B W)
    (fixedIncl h₁) (fixedIncl h₂)
  rw [contLayerInflationMap, contLayerInflationMap, contLayerInflationMap]
  refine hcomp.symm.trans ?_
  refine contCochainsMap_hom_congr hf continuous_of_discreteTopology
    continuous_of_discreteTopology _ _ ?_
  ext x; rfl

/-- The **continuous finite-layer cochain system** over `H'`:
`N ↦ contCochainComplex (Rep.quotientToInvariants B N)` with the continuous layer inflations as
transitions.  Continuous analogue of `finiteLayerCochainSystem`. -/
-- blueprint.tex profinite-cohom:colim, prop:colim-finite (the continuous finite-layer diagram)
@[implicit_reducible]
noncomputable def contFiniteLayerCochainSystem :
    (OpenNormalSubgroup H')ᵒᵖ ⥤ CochainComplex (ModuleCat k) ℕ where
  obj U := contCochainComplex (Rep.quotientToInvariants B (U.unop : Subgroup H'))
  map {U V} f := contLayerInflationMap B
    (show (V.unop : Subgroup H') ≤ U.unop from fun _ hx => (leOfHom f.unop) hx)
  map_id _ := contLayerInflationMap_refl B
  map_comp _ _ := (contLayerInflationMap_comp B _ _).symm

end ContFiniteLayerSystem

section HSideAndUSideContSystem

open Representation groupCohomology

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G)

/-- **The domain-side continuous-cochain `U`-object rep** `A^U` over the finite
discrete layer group `↥H ⧸ (U.subgroupOf H)`.  It is `A^U ⊆ (res A)^{H∩U}`
(a `Rep.quotientToInvariants` over the range layer group `HU/U`) pulled back along the
second-isomorphism iso `layerGroupEquiv H U : ↥H ⧸ (U.subgroupOf H) ≅ HU/U`.

An `abbrev` so the `U`-object of `uSideContCochainSystem` is *definitionally*
the domain of `contCochainComplexPost (transportCoeff A H U)`. -/
-- blueprint.tex triviality:sylow (2), profinite-cohom:colim (`A^U` over `H/(H∩U)`)
noncomputable abbrev uSideContRep (U : OpenNormalSubgroup G) :
    Rep k (↥H ⧸ (U : Subgroup G).subgroupOf H) :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  Rep.res (layerGroupEquiv H U).toMonoidHom
    (Rep.res ((layerHom H U).range).subtype (Rep.quotientToInvariants A (U : Subgroup G)))

/-- **The domain-side transition group hom** `↥H ⧸ (V.subgroupOf H) →* ↥H ⧸
(U.subgroupOf H)` for `V ≤ U`: the sub-quotient tower map `layerRangeMap H h :
HV/V →* HU/U` conjugated by the layer-group isos to the `subgroupOf`-quotients,
i.e. `(layerGroupEquiv H U)⁻¹ ∘ layerRangeMap H h ∘ (layerGroupEquiv H V)`. -/
-- blueprint.tex triviality:sylow (2) (domain-side transition, conjugated tower map)
noncomputable def uSideContTransHom {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    (↥H ⧸ (V : Subgroup G).subgroupOf H) →* (↥H ⧸ (U : Subgroup G).subgroupOf H) :=
  ((layerGroupEquiv H U).symm.toMonoidHom).comp
    ((layerRangeMap H h).comp (layerGroupEquiv H V).toMonoidHom)

omit [T2Space G] in
omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [TopologicalSpace k] [DiscreteTopology k] in
theorem uSideContTransHom_continuous {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    Continuous (uSideContTransHom H h) := by
  have : DiscreteTopology (↥H ⧸ (V : Subgroup G).subgroupOf H) :=
    QuotientGroup.discreteTopology_iff.mpr (restrictionONS H V).isOpen'
  exact continuous_of_discreteTopology

/-- **The domain-side coefficient inclusion** `A^U ↪ A^V` over the conjugated
transition hom `uSideContTransHom H h`.  Underlying map is the monotone
fixed-submodule inclusion (`invariants_comp_subtype_mono`), the same submodule
inclusion as `domCoeffIncl` / `fixedIncl`, oriented for the `subgroupOf`
quotients. -/
-- blueprint.tex triviality:sylow (2) (domain-side coefficient inclusion `A^U ↪ A^V`)
noncomputable def uSideContCoeff {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    Rep.res (uSideContTransHom H h) (uSideContRep A H U) ⟶ uSideContRep A H V :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : (V : Subgroup G).Normal := V.isNormal'
  Rep.ofHom ⟨Submodule.inclusion (invariants_comp_subtype_mono (A := A) h), fun g => by
    refine QuotientGroup.induction_on g fun a => ?_
    have hkey : uSideContTransHom H h (QuotientGroup.mk a) = QuotientGroup.mk a := by
      apply (layerGroupEquiv H U).injective
      rw [uSideContTransHom]
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
      rw [layerGroupEquiv_mk, layerGroupEquiv_mk]
      apply Subtype.ext
      rw [layerRangeMap_coe]
      rfl
    ext x
    simp only [MonoidHom.comp_apply, hkey]
    rfl⟩

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] in
/-- **API for `uSideContCoeff`**: its underlying linear map is the fixed-submodule inclusion
`A^U ↪ A^V` (`invariants_comp_subtype_mono`).  Consumers rewrite with this instead of
unfolding the definition. -/
-- blueprint.tex triviality:sylow (2) (domain-side coefficient inclusion `A^U ↪ A^V`)
theorem uSideContCoeff_hom_toLinearMap {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    (uSideContCoeff A H h).hom.toLinearMap
      = Submodule.inclusion (invariants_comp_subtype_mono (A := A) h) :=
  rfl

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] in
/-- **API for `uSideContCoeff`**, element form of `uSideContCoeff_hom_toLinearMap`. -/
-- blueprint.tex triviality:sylow (2) (domain-side coefficient inclusion `A^U ↪ A^V`)
theorem uSideContCoeff_hom_apply {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) (x : (uSideContRep A H U).V) :
    (uSideContCoeff A H h).hom x
      = Submodule.inclusion (invariants_comp_subtype_mono (A := A) h) x :=
  rfl

/-- **The domain-side continuous-cochain inflation** `C^•(H/(H∩U), A^U) ⟶
C^•(H/(H∩V), A^V)` for `V ≤ U`: the `contCochainsMap` of the conjugated tower map
`uSideContTransHom H h` and coefficient inclusion `uSideContCoeff A H h`.  The
continuous analogue of `uSideCochainMap` / `layerRangeInflMap`. -/
-- blueprint.tex triviality:sylow (2) (domain-side continuous cochain inflation)
noncomputable def uSideContCochainMap {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    contCochainComplex (uSideContRep A H U) ⟶ contCochainComplex (uSideContRep A H V) :=
  contCochainsMap (uSideContTransHom H h) (uSideContTransHom_continuous H h)
    (uSideContCoeff A H h)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem uSideContTransHom_refl {U : OpenNormalSubgroup G} :
    uSideContTransHom H (le_refl (U : Subgroup G)) = MonoidHom.id _ := by
  rw [uSideContTransHom, layerRangeMap_refl]
  ext x
  simp

omit [TopologicalSpace k] [DiscreteTopology k] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
theorem uSideContCochainMap_refl {U : OpenNormalSubgroup G} :
    uSideContCochainMap A H (le_refl (U : Subgroup G)) = 𝟙 _ := by
  rw [uSideContCochainMap]
  refine Eq.trans (contCochainsMap_hom_congr (uSideContTransHom_refl H)
    (uSideContTransHom_continuous H _) continuous_id
    (uSideContCoeff A H (le_refl _)) (𝟙 _) ?_) (contCochainsMap_id _)
  rw [uSideContCoeff_hom_toLinearMap]
  ext x
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem uSideContTransHom_comp {W V U : OpenNormalSubgroup G}
    (h₁ : (V : Subgroup G) ≤ (U : Subgroup G))
    (h₂ : (W : Subgroup G) ≤ (V : Subgroup G)) :
    (uSideContTransHom H h₁).comp (uSideContTransHom H h₂)
      = uSideContTransHom H (h₂.trans h₁) := by
  rw [uSideContTransHom, uSideContTransHom, uSideContTransHom, ← layerRangeMap_comp H h₁ h₂]
  ext x
  simp

omit [TopologicalSpace k] [DiscreteTopology k] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
theorem uSideContCochainMap_comp {W V U : OpenNormalSubgroup G}
    (h₁ : (V : Subgroup G) ≤ (U : Subgroup G))
    (h₂ : (W : Subgroup G) ≤ (V : Subgroup G)) :
    uSideContCochainMap A H h₁ ≫ uSideContCochainMap A H h₂
      = uSideContCochainMap A H (h₂.trans h₁) := by
  have hcomp := contCochainsMap_comp
    (A' := uSideContRep A H U) (B' := uSideContRep A H V) (C' := uSideContRep A H W)
    (uSideContTransHom H h₁) (uSideContTransHom_continuous H h₁)
    (uSideContTransHom H h₂) (uSideContTransHom_continuous H h₂)
    (uSideContCoeff A H h₁) (uSideContCoeff A H h₂)
  rw [uSideContCochainMap, uSideContCochainMap, uSideContCochainMap]
  refine hcomp.symm.trans ?_
  refine contCochainsMap_hom_congr (uSideContTransHom_comp H h₁ h₂) _
    (uSideContTransHom_continuous H _) _ _ ?_
  rw [Rep.hom_comp_toLinearMap, uSideContCoeff_hom_toLinearMap, uSideContCoeff_hom_toLinearMap]
  ext x
  rw [LinearMap.comp_apply, Submodule.coe_inclusion, Submodule.coe_inclusion]
  change ((uSideContCoeff A H h₁).hom.toLinearMap x).val = _
  rw [uSideContCoeff_hom_toLinearMap, Submodule.coe_inclusion]

/-- **The domain-side `U`-indexed continuous-cochain system** `U ↦ C^•(H/(H∩U),
A^U)` on the opposite poset of open normal subgroups of `G`, transitions the
continuous inflation `uSideContCochainMap`.  The `U`-object is *definitionally*
the domain of `contCochainComplexPost (transportCoeff A H U)`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite, profinite-cohom:colim (domain system)
@[implicit_reducible]
noncomputable def uSideContCochainSystem :
    (OpenNormalSubgroup G)ᵒᵖ ⥤ CochainComplex (ModuleCat k) ℕ where
  obj U := contCochainComplex (uSideContRep A H U.unop)
  map {U V} f := uSideContCochainMap A H
    (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx)
  map_id _ := uSideContCochainMap_refl A H
  map_comp _ _ := (uSideContCochainMap_comp A H _ _).symm

/-- **The codomain (`H`-side) continuous finite-layer cochain system**
(`triviality:sylow` (2)).  Indexed by `U ⊴ G` (opposite category), the
`U`-object is `contCochainComplex (Rep.quotientToInvariants (Rep.res H.subtype A) (U.subgroupOf H))`
— the continuous cochain complex over the finite discrete layer group
`↥H ⧸ (U.subgroupOf H)`.  It is the reindexing along `U ↦ H ∩ U`
(`restrictionIndexFunctor H`) of the generic continuous finite-layer system
`contFiniteLayerCochainSystem (Rep.res H.subtype A)` over `↥H`; the transitions
are the continuous layer inflations `contLayerInflationMap`
(`contCochainsMap` of the layer quotient map `↥H ⧸ (V.subgroupOf H) ↠
↥H ⧸ (U.subgroupOf H)` and `fixedIncl`).

The `U`-object is definitionally the codomain of
`contCochainComplexPost (transportCoeff A H U)`, so the sibling natTrans scaffold
typechecks against it.  Uses only `IsDiscrete A` / `H` closed-free data: neither
hypothesis is needed to *state* the system. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite, profinite-cohom:colim
@[implicit_reducible]
noncomputable def hSideContCochainSystem :
    (OpenNormalSubgroup G)ᵒᵖ ⥤ CochainComplex (ModuleCat k) ℕ :=
  restrictionIndexFunctor H ⋙ contFiniteLayerCochainSystem (Rep.res H.subtype A)

end HSideAndUSideContSystem

section CoeffContCochainNatTrans

open Representation groupCohomology

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G)

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- Degreewise evaluation formula for the coefficient chain map
`contCochainComplexPost`: on a continuous cochain `x`, its value at `g` is the
coefficient morphism applied pointwise, `f.hom (x g)`. -/
-- blueprint.tex profinite-cohom:colim (degreewise formula of the coefficient chain map)
theorem contCochainComplexPost_f_hom_apply {H' : Type u} [Group H'] [TopologicalSpace H']
    {M N : Rep k H'} (f : M ⟶ N) (n : ℕ) (x : contCochainSubmodule M n) (g : Fin n → H') :
    (((contCochainComplexPost f).f n).hom x).val g = f.hom (x.val g) := rfl

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- **The domain-side conjugated tower map is the layer quotient projection.**
For `V ≤ U` (open normal in `G`), the conjugated tower map `uSideContTransHom H h`
(built from `layerRangeMap` and the layer-group isos) coincides with the plain
layer quotient projection `↥H ⧸ (V∩H) ↠ ↥H ⧸ (U∩H)`.  This is the group-hom
square underlying the coefficient-cochain naturality (mirror of the ordinary
version in `LayerTransportNaturalityOrdinary.lean`). -/
-- blueprint.tex triviality:sylow (2) (domain-side transition = the layer quotient projection)
theorem uSideContTransHom_eq_quotientMap {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    haveI : ((V : Subgroup G).subgroupOf H).Normal := V.isNormal'.subgroupOf H
    haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
    uSideContTransHom H h
      = QuotientGroup.map ((V : Subgroup G).subgroupOf H) ((U : Subgroup G).subgroupOf H)
          (MonoidHom.id ↥H) (by simpa using Subgroup.subgroupOf_mono H h) := by
  have : ((V : Subgroup G).subgroupOf H).Normal := V.isNormal'.subgroupOf H
  have : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
  refine MonoidHom.ext fun q => ?_
  refine QuotientGroup.induction_on q fun a => ?_
  -- Both homs send `[a] ↦ [a]`: the conjugated tower map by `layerGroupEquiv`
  -- cancellation, the projection by `QuotientGroup.map_mk`.
  have hkey : uSideContTransHom H h (QuotientGroup.mk a) = QuotientGroup.mk a := by
    apply (layerGroupEquiv H U).injective
    rw [uSideContTransHom]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
    rw [layerGroupEquiv_mk, layerGroupEquiv_mk]
    apply Subtype.ext
    rw [layerRangeMap_coe]
    rfl
  rw [hkey, QuotientGroup.map_mk]
  rfl

omit [TopologicalSpace k] [DiscreteTopology k] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
/-- **The coefficient-cochain naturality square.**  For `V ≤ U`, the domain-side
continuous inflation followed by the level-`V` coefficient cochain map equals the
level-`U` coefficient cochain map followed by the `H`-side continuous layer
inflation, for the restriction subgroups `V∩H ≤ U∩H`.  The continuous-cochain
analogue of `layerRangeInflMap_layerTransportMap_naturality`
(`LayerTransportNaturalityOrdinary.lean`). -/
-- blueprint.tex triviality:sylow (2) (coefficient-cochain naturality square)
theorem uSideContCochainMap_transportCoeff_naturality {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    uSideContCochainMap A H h ≫ contCochainComplexPost (transportCoeff A H V)
      = contCochainComplexPost (transportCoeff A H U)
          ≫ contLayerInflationMap (Rep.res H.subtype A)
              (Subgroup.subgroupOf_mono H h) := by
  have : ((V : Subgroup G).subgroupOf H).Normal := V.isNormal'.subgroupOf H
  have : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext g
  -- Evaluate both composites degreewise on the continuous cochain `x` at `g`.
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp,
    Function.comp_apply]
  rw [uSideContCochainMap, contCochainComplexPost_f_hom_apply,
    contCochainsMap_f_hom_apply]
  rw [contLayerInflationMap, contCochainsMap_f_hom_apply,
    contCochainComplexPost_f_hom_apply]
  -- The two group homs agree (both are the layer quotient projection), so the
  -- inner cochain arguments coincide; the outer coefficient morphisms are all
  -- `Submodule.inclusion`s, hence agree on underlying elements.
  have hhom : (fun t => uSideContTransHom H h (g t))
      = fun t => QuotientGroup.map ((V : Subgroup G).subgroupOf H)
          ((U : Subgroup G).subgroupOf H) (MonoidHom.id ↥H)
          (by simpa using Subgroup.subgroupOf_mono H h) (g t) := by
    rw [uSideContTransHom_eq_quotientMap H h]
  rw [hhom, uSideContCoeff_hom_apply]
  rfl

/-- **The coefficient-cochain natural transformation** (`triviality:sylow` (2)).
The natural transformation between the two `(OpenNormalSubgroup G)ᵒᵖ`-indexed
continuous-cochain systems whose `U`-component is
`contCochainComplexPost (transportCoeff A H U)`, the coefficient chain map induced
degreewise by the equivariant coefficient inclusion `A^U ↪ (res A)^{H∩U}`
(`transportCoeff` / `coeffComparison`).  Naturality is the square
`uSideContCochainMap_transportCoeff_naturality`, the continuous-cochain analogue
of the naturality of `coeffComparisonModuleNatTrans` (`CoeffColimitIso.lean`). -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite, profinite-cohom:colim
@[implicit_reducible]
noncomputable def coeffContCochainNatTrans :
    uSideContCochainSystem A H ⟶ hSideContCochainSystem A H where
  app U := contCochainComplexPost (transportCoeff A H U.unop)
  naturality U V f := by
    exact uSideContCochainMap_transportCoeff_naturality A H
      (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx)


end CoeffContCochainNatTrans

end ContinuousCohomology
