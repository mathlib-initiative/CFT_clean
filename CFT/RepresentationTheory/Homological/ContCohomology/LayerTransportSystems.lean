/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportCont

public import CFT.RepresentationTheory.Homological.ContCohomology.HSideColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayerCocone


/-!
# Part 7: the two `U`-indexed direct systems bridged by the layer transport map

This module assembles the two `U`-indexed direct systems that the continuous
layer transport map `continuousLayerTransportMap A H U n`
(`CFT/ProfiniteCohomology/LayerTransportCont.lean`) is a morphism between, for the
profinite triviality node (`triviality:sylow` clause (2), citing
`prop:colim-finite`).

## Faithfulness — two DIFFERENT systems

These are **two different** `U`-indexed direct systems: the coefficient modules
`A^U` (domain side, over `HU/U ⊆ G ⧸ U`) and `(res A)^{H∩U}` (codomain side, over
`H/(H∩U)`) are **not** term-wise isomorphic — there is only the strict-in-general
coefficient inclusion `A^U ↪ (res A)^{H∩U}`.  Do **not** identify them.  The
transport map becomes an isomorphism only after passing to the colimit over `U`
(handled by `triviality-2-3-2-2`).

## Main definitions

* `ContinuousCohomology.hSideLayerSystem A H hHc n` — the **codomain side**
  (`H/(H∩U)`-side) system.  It is the `H`-side finite-layer continuous inflation
  system `finiteLayerSystemCont (Rep.res H.subtype A) n` reindexed over `U ⊴ G`
  along the cofinal functor `restrictionIndexFunctor H` (`U ↦ H ∩ U`), then viewed
  in `ModuleCat k` through `forgetTopModuleCat k`.  Its degree-`U` object is the
  codomain of `continuousLayerTransportMap A H U n`.

The **domain side** system `U ↦ Hⁿ_cont(HU/U, A^U)` (whose degree-`U` object is
the *domain* of `continuousLayerTransportMap A H U n`) is the heavier build — it
requires new inflation transition maps for the sub-quotient tower
`HV/V ↠ HU/U` — and is carried out in the follow-up
`triviality-2-3-2-2-3-3-2-1-1-1`.

## Reuse

* `finiteLayerSystemCont` (`FiniteLayerCocone.lean`) — the continuous finite-layer
  inflation direct system, with its transition maps `continuousInflationMap` and
  fully proved functor laws (`continuousInflationMap_refl`,
  `continuousInflationMap_comp`).
* `restrictionIndexFunctor`, `restrictionONS` (`HSideColimit.lean`) — the cofinal
  reindexing `U ↦ H ∩ U`.
* `forgetTopModuleCat` (`ColimitBridge.lean`).
-/

@[expose] public section

open CategoryTheory Rep TopRep

namespace ContinuousCohomology

universe u

section Systems

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G)

/-- **Codomain-side (`H/(H∩U)`-side) `U`-indexed direct system** for the layer
transport map (`triviality:sylow` clause (2)).

For a **closed** subgroup `H ⊆ G` of a profinite group and a discrete `G`-module
`A`, this is the `H`-side finite-layer continuous inflation system
`finiteLayerSystemCont (Rep.res H.subtype A) n` (indexed by the open normal
subgroups of `↥H`) **reindexed over `U ⊴ G`** along the cofinal functor
`restrictionIndexFunctor H` (`U ↦ H ∩ U = U.subgroupOf H`), then viewed in
`ModuleCat k` through the forgetful functor `forgetTopModuleCat k`.

Its degree-`U` object is
`Hⁿ_cont(H/(H∩U), (res A)^{H∩U})`, exactly the codomain of
`continuousLayerTransportMap A H U n` (through `forgetTopModuleCat`); see
`hSideLayerSystem_obj`.  This reuses the fully proved functor laws of
`finiteLayerSystemCont`, so no new functor-law bookkeeping is needed.

**Codomain, not the domain**: this system carries `(res A)^{H∩U}`, which is in
general strictly larger than the domain side's `A^U` (module docstring).

`@[implicit_reducible]`: a transparent wrapper — the functor composite
`restrictionIndexFunctor H ⋙ finiteLayerSystemCont _ n ⋙ forgetTopModuleCat k`. -/
-- blueprint.tex triviality:sylow (2) (the `H/(H∩U)`-side direct system over `U`)
@[implicit_reducible]
noncomputable def hSideLayerSystem (hHc : IsClosed (H : Set G)) (n : ℕ) :
    (OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat k :=
  haveI : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
  restrictionIndexFunctor H ⋙ finiteLayerSystemCont (Rep.res H.subtype A) n ⋙
    forgetTopModuleCat k

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The degree-`U` object of the codomain-side system `hSideLayerSystem` is the
continuous cohomology `Hⁿ_cont(H/(H∩U), (res A)^{H∩U})` viewed through
`forgetTopModuleCat`, i.e. exactly the codomain of
`continuousLayerTransportMap A H U n`. -/
-- blueprint.tex triviality:sylow (2) (degree-`U` object matches the transport codomain)
theorem hSideLayerSystem_obj (hHc : IsClosed (H : Set G)) (n : ℕ)
    (U : (OpenNormalSubgroup G)ᵒᵖ) :
    haveI : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
    (hSideLayerSystem A H hHc n).obj U =
      (forgetTopModuleCat k).obj
        (continuousCohomology n
          ((relInvariantsFunctor k (restrictionONS H U.unop : Subgroup H)).obj
            (discreteModel (Rep.res H.subtype A)))) := rfl

end Systems

section DomainSystem

open Representation groupCohomology

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G)

/-- **The sub-quotient layer-group map** `HV/V →* HU/U` for `V ≤ U` (both open
normal): the quotient projection `G ⧸ V ↠ G ⧸ U` (`QuotientGroup.map … (MonoidHom.id G)`)
restricts to a group homomorphism between the two layer subgroups `HV/V = (layerHom H V).range`
and `HU/U = (layerHom H U).range`.  It is well-defined because for `g ∈ H` we
have `q (mk'_V g) = mk'_U g = layerHom H U g`, so the image of `HV/V` lands in
`HU/U`.

`@[implicit_reducible]`: a transparent wrapper — `MonoidHom.codRestrict` of the known composite
`QuotientGroup.map … ∘ subtype`, the membership a `Prop` side goal. -/
-- blueprint.tex triviality:sylow (2) (the layer-group tower `HV/V ↠ HU/U`)
@[implicit_reducible]
noncomputable def layerRangeMap {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    (layerHom H V).range →* (layerHom H U).range :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : (V : Subgroup G).Normal := V.isNormal'
  MonoidHom.codRestrict
    ((QuotientGroup.map (V : Subgroup G) (U : Subgroup G) (MonoidHom.id G) (by simpa using h)).comp
      (layerHom H V).range.subtype)
    (layerHom H U).range (by
      rintro ⟨_, g, rfl⟩
      exact ⟨g, rfl⟩)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem layerRangeMap_coe {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) (x : (layerHom H V).range) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : (V : Subgroup G).Normal := V.isNormal'
    ((layerRangeMap H h x : (layerHom H U).range) : G ⧸ (U : Subgroup G))
      = QuotientGroup.map (V : Subgroup G) (U : Subgroup G) (MonoidHom.id G) (by simpa using h)
          (x : G ⧸ (V : Subgroup G)) := rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Identity law for the layer-group tower map: `layerRangeMap H (le_refl U)` is
the identity of `HU/U = (layerHom H U).range`. -/
theorem layerRangeMap_refl {U : OpenNormalSubgroup G} :
    layerRangeMap H (le_refl (U : Subgroup G)) = MonoidHom.id _ := by
  ext ⟨q, hq⟩
  induction q using QuotientGroup.induction_on with
  | _ g => rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Composition law for the layer-group tower map (transitivity for
`W ≤ V ≤ U`). -/
theorem layerRangeMap_comp {W V U : OpenNormalSubgroup G}
    (h₁ : (V : Subgroup G) ≤ (U : Subgroup G))
    (h₂ : (W : Subgroup G) ≤ (V : Subgroup G)) :
    (layerRangeMap H h₁).comp (layerRangeMap H h₂)
      = layerRangeMap H (h₂.trans h₁) := by
  ext ⟨q, hq⟩
  induction q using QuotientGroup.induction_on with
  | _ g => rfl

/-- **Domain-side coefficient inclusion** `A^U ↪ A^V` for `V ≤ U`, as an
equivariant morphism for the layer-group tower map `layerRangeMap H h`.  Its
underlying map is the monotone inclusion of fixed submodules
(`invariants_comp_subtype_mono`), the same submodule inclusion as `fixedIncl`,
oriented for the sub-quotient groups `HV/V →* HU/U`.

Equivariance: on the class `mk'_V a` of `HV/V` the source acts through
`layerRangeMap H h (mk'_V a) = mk'_U a ∈ HU/U`, i.e. by `A.ρ a`, and the target
by the `A^V`-action `A.ρ a`; the fixed-submodule inclusion intertwines these.

`@[implicit_reducible]`: a transparent wrapper — `Rep.ofHom` of `Submodule.inclusion`, the
intertwining a `Prop` side goal. -/
-- blueprint.tex triviality:sylow (2) (coefficient inclusion `A^U ↪ A^V`, domain side)
@[implicit_reducible]
noncomputable def domCoeffIncl {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : (V : Subgroup G).Normal := V.isNormal'
    Rep.res (layerRangeMap H h)
        (Rep.res ((layerHom H U).range).subtype (Rep.quotientToInvariants A (U : Subgroup G))) ⟶
      Rep.res ((layerHom H V).range).subtype (Rep.quotientToInvariants A (V : Subgroup G)) :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : (V : Subgroup G).Normal := V.isNormal'
  Rep.ofHom ⟨Submodule.inclusion (invariants_comp_subtype_mono (A := A) h), fun g => by
    obtain ⟨q, hq⟩ := g
    revert hq
    refine QuotientGroup.induction_on q (fun a hq => ?_)
    ext x
    rfl⟩

/-- **Ordinary-group-cohomology domain-side inflation**
`Hⁿ(HU/U, A^U) ⟶ Hⁿ(HV/V, A^V)` for `V ≤ U` (both open normal), via
`groupCohomology.map` applied to the layer-group tower map `layerRangeMap H h`
and the coefficient inclusion `domCoeffIncl A H h`.  Both layer groups are finite,
so this is the ordinary-cohomology transition map that lifts to continuous
cohomology through `finiteGroupCohomologyIso`.

`@[implicit_reducible]`: a transparent wrapper — one `groupCohomology.map` of known maps. -/
-- blueprint.tex triviality:sylow (2) (ordinary domain-side inflation)
@[implicit_reducible]
noncomputable def layerRangeInflMap {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : (V : Subgroup G).Normal := V.isNormal'
    groupCohomology
        (Rep.res ((layerHom H U).range).subtype (Rep.quotientToInvariants A (U : Subgroup G))) n ⟶
      groupCohomology
        (Rep.res ((layerHom H V).range).subtype (Rep.quotientToInvariants A (V : Subgroup G))) n :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : (V : Subgroup G).Normal := V.isNormal'
  groupCohomology.map (layerRangeMap H h) (domCoeffIncl A H h) n

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- Identity law for the ordinary domain-side inflation. -/
theorem layerRangeInflMap_refl {U : OpenNormalSubgroup G} (n : ℕ) :
    layerRangeInflMap A H (le_refl (U : Subgroup G)) n = 𝟙 _ := by
  rw [layerRangeInflMap]
  refine Eq.trans (groupCohomology.map_congr (ψ := 𝟙 _) (layerRangeMap_refl H) ?_ n)
    (groupCohomology.map_id
      (B := Rep.res ((layerHom H U).range).subtype
        (Rep.quotientToInvariants A (U : Subgroup G))) (n := n))
  ext x
  rfl

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- Composition law for the ordinary domain-side inflation (transitivity for
`W ≤ V ≤ U`). -/
theorem layerRangeInflMap_comp {W V U : OpenNormalSubgroup G}
    (h₁ : (V : Subgroup G) ≤ (U : Subgroup G))
    (h₂ : (W : Subgroup G) ≤ (V : Subgroup G)) (n : ℕ) :
    layerRangeInflMap A H h₁ n ≫ layerRangeInflMap A H h₂ n
      = layerRangeInflMap A H (h₂.trans h₁) n := by
  have hcomp := groupCohomology.map_comp
    (A := Rep.res ((layerHom H U).range).subtype (Rep.quotientToInvariants A (U : Subgroup G)))
    (B := Rep.res ((layerHom H V).range).subtype (Rep.quotientToInvariants A (V : Subgroup G)))
    (C := Rep.res ((layerHom H W).range).subtype (Rep.quotientToInvariants A (W : Subgroup G)))
    (layerRangeMap H h₁) (layerRangeMap H h₂) (domCoeffIncl A H h₁) (domCoeffIncl A H h₂) n
  rw [layerRangeInflMap, layerRangeInflMap, layerRangeInflMap]
  refine hcomp.symm.trans ?_
  refine groupCohomology.map_congr (layerRangeMap_comp H h₁ h₂) ?_ n
  ext x
  rfl

/-- **Continuous-cohomology domain-side inflation**
`Hⁿ_cont(HU/U, A^U) ⟶ Hⁿ_cont(HV/V, A^V)` for `V ≤ U`, the transition map of the
domain-side `U`-indexed direct system.  It is the ordinary inflation
`layerRangeInflMap` transported through `finiteGroupCohomologyIso` (both layer
groups are finite discrete), exactly as `continuousLayerTransportMap` transports
`layerTransportMap`.

Its degree-`U` domain object is the DOMAIN of `continuousLayerTransportMap A H U n`
(`LayerTransportCont.lean`); it is NOT term-wise isomorphic to the codomain-side
system `hSideLayerSystem`.

`@[implicit_reducible]`: a transparent wrapper — the composite of `layerRangeInflMap` with the
two known isos `finiteGroupCohomologyIso`. -/
-- blueprint.tex triviality:sylow (2) (continuous domain-side inflation)
@[implicit_reducible]
noncomputable def uSideInflationMap {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) :
    (forgetTopModuleCat k).obj
        (continuousCohomology n
          (discreteModel (Rep.res ((layerHom H U).range).subtype
            (Rep.quotientToInvariants A (U : Subgroup G))))) ⟶
      (forgetTopModuleCat k).obj
        (continuousCohomology n
          (discreteModel (Rep.res ((layerHom H V).range).subtype
            (Rep.quotientToInvariants A (V : Subgroup G))))) :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : (V : Subgroup G).Normal := V.isNormal'
  (finiteGroupCohomologyIso
      (Rep.res ((layerHom H U).range).subtype
        (Rep.quotientToInvariants A (U : Subgroup G))) n).hom ≫
    layerRangeInflMap A H h n ≫
    (finiteGroupCohomologyIso
      (Rep.res ((layerHom H V).range).subtype (Rep.quotientToInvariants A (V : Subgroup G))) n).inv

omit [TotallyDisconnectedSpace G] in
theorem uSideInflationMap_refl {U : OpenNormalSubgroup G} (n : ℕ) :
    uSideInflationMap A H (le_refl (U : Subgroup G)) n = 𝟙 _ := by
  rw [uSideInflationMap, layerRangeInflMap_refl, Category.id_comp, Iso.hom_inv_id]

omit [TotallyDisconnectedSpace G] in
theorem uSideInflationMap_comp {W V U : OpenNormalSubgroup G}
    (h₁ : (V : Subgroup G) ≤ (U : Subgroup G))
    (h₂ : (W : Subgroup G) ≤ (V : Subgroup G)) (n : ℕ) :
    uSideInflationMap A H h₁ n ≫ uSideInflationMap A H h₂ n
      = uSideInflationMap A H (h₂.trans h₁) n := by
  have key : ∀ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : ModuleCat.{u} k} (e₁ : X₁ ≅ X₂) (e₂ : Y₁ ≅ Y₂) (e₃ : Z₁ ≅ Z₂)
      (f : X₂ ⟶ Y₂) (g : Y₂ ⟶ Z₂),
      (e₁.hom ≫ f ≫ e₂.inv) ≫ (e₂.hom ≫ g ≫ e₃.inv) = e₁.hom ≫ (f ≫ g) ≫ e₃.inv := by
    intros
    simp
  exact (key _ _ _ _ _).trans (by rw [layerRangeInflMap_comp]; rfl)

/-- **Domain-side (`HU/U`-side) `U`-indexed direct system** for the layer
transport map (`triviality:sylow` clause (2)).

For a closed subgroup `H ⊆ G` of a profinite group and a discrete `G`-module `A`,
this is the functor `U ↦ Hⁿ_cont(HU/U, A^U)` on the poset of open normal
subgroups of `G` (opposite category), with the continuous sub-quotient inflation
maps `uSideInflationMap` as transition morphisms.

Its degree-`U` object is the DOMAIN of `continuousLayerTransportMap A H U n`
(`LayerTransportCont.lean`); see `uSideLayerSystem_obj`.

**Domain, not the codomain**: this system carries the smaller coefficient `A^U`
(over `HU/U ⊆ G ⧸ U`), which is NOT term-wise isomorphic to the codomain-side
`hSideLayerSystem`'s `(res A)^{H∩U}`.

`@[implicit_reducible]`: a transparent wrapper — `Functor.mk` of known objects and of the maps
`uSideInflationMap`, the functor laws `Prop` fields. -/
-- blueprint.tex triviality:sylow (2) (the `HU/U`-side direct system over `U`)
@[implicit_reducible]
noncomputable def uSideLayerSystem (n : ℕ) :
    (OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat k where
  obj U :=
    (forgetTopModuleCat k).obj
      (continuousCohomology n
        (discreteModel (Rep.res ((layerHom H U.unop).range).subtype
          (Rep.quotientToInvariants A (U.unop : Subgroup G)))))
  map {U V} f := uSideInflationMap A H
    (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx) n
  map_id _ := uSideInflationMap_refl A H n
  map_comp _ _ := (uSideInflationMap_comp A H _ _ n).symm

omit [TotallyDisconnectedSpace G] in
/-- The degree-`U` object of the domain-side system `uSideLayerSystem` is exactly
the DOMAIN of `continuousLayerTransportMap A H U n`. -/
-- blueprint.tex triviality:sylow (2) (degree-`U` object matches the transport domain)
theorem uSideLayerSystem_obj (n : ℕ) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    (uSideLayerSystem A H n).obj U =
      (forgetTopModuleCat k).obj
        (continuousCohomology n
          (discreteModel (Rep.res ((layerHom H U.unop).range).subtype
            (Rep.quotientToInvariants A (U.unop : Subgroup G))))) := rfl

omit [TotallyDisconnectedSpace G] in
/-- The transition map of the domain-side system `uSideLayerSystem` is the sub-quotient
inflation `uSideInflationMap`. -/
-- blueprint.tex triviality:sylow (2) (transition maps of the `HU/U`-side system)
theorem uSideLayerSystem_map (n : ℕ) {U V : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ V) :
    (uSideLayerSystem A H n).map f = uSideInflationMap A H
      (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx) n := rfl

end DomainSystem

end ContinuousCohomology
