/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.MixedTargetCocone
import CFT.ProfiniteCohomology.LayerTransportNaturality
import CFT.ProfiniteCohomology.ContinuousCohomologyTransportFinite

/-!
# Part 1 (foundations): forgetful identification of the mixed target machinery

This module connects the `TopModuleCat` **mixed target** machinery
(`MixedTargetCocone.lean`, `MixedLayerRes.lean`) to the already-proved
`ModuleCat` **layer-transport** machinery (`LayerTransport*.lean`), through the
forgetful functor `forgetTopModuleCat k`.  It is the forgetful-identification
prerequisite for the iso-on-colimits crux
(`foundations-13-3-4-2-1-3-1-2-3-4-1-2-2-2`): once the mixed target system, the
H-side whisker system, and the comparison natural transformation are identified
(forgetfully) with `uSideLayerSystem`, `hSideLayerSystem`, and
`layerTransportNatTrans`, the crux transports the ModuleCat colimit-iso result
`layerTransport_colimMap_isIso` (`LayerTransportColimitIso.lean`) back to the
mixed cocone.

For a discrete `G`-module `A`, a closed subgroup `Gₚ`, and `n : ℕ` we assemble
three pieces (writing `H := Gₚ.toSubgroup`):

* `mixedTargetForgetUSideIso` — a natural isomorphism
    `mixedLayerTargetSystem A Gₚ n ⋙ forgetTopModuleCat k
       ≅ uSideLayerSystem A Gₚ.toSubgroup n`.
  Per object these are the continuous cohomology of the *same* finite layer
  group under the two presentations `layerImage Gₚ V` and `(layerHom Gₚ V).range`,
  reconciled by `layerImage_eq_range` / `mixedTargetGroupEquiv`
  (`MixedTargetCocone.lean`).  The genuine per-object transport +
  naturality is deferred to child
  `foundations-13-3-4-2-1-3-1-2-3-4-1-2-2-2-1-1`.

* `hSideWhiskerForgetIso` — a natural isomorphism
    `(restrictionIndexFunctor Gₚ.toSubgroup ⋙
        finiteLayerSystemCont (Rep.res Gₚ.toSubgroup.subtype A) n) ⋙
          forgetTopModuleCat k
       ≅ hSideLayerSystem A Gₚ.toSubgroup Gₚ.isClosed' n`.
  This is DEFINITIONAL: `hSideLayerSystem A H hHc n = restrictionIndexFunctor H ⋙
  finiteLayerSystemCont (Rep.res H.subtype A) n ⋙ forgetTopModuleCat k`
  (`LayerTransportSystems.lean`), so it is `Iso.refl` up to the
  associativity/whisker packaging.  The source functor is exactly the source
  functor of the H-side whisker cocone
  `(finiteLayerCocone (Rep.res H.subtype A) n).whisker (restrictionIndexFunctor H)`.

* `mixedTargetComparison_forget_eq_layerTransport` — the COMPATIBILITY square:
  under these two isos, the `forgetTopModuleCat k`-whiskering of
  `mixedTargetComparison A Gₚ n` equals `layerTransportNatTrans A Gₚ.toSubgroup
  Gₚ.isClosed' n`.  Per layer this is the identity of the composite
  (b)∘(a) = group transport ∘ coefficient map with `continuousLayerTransportMap`
  (both built from the same `transportCoeff`/`layerTransportMap` primitives).
  Deferred to child `foundations-13-3-4-2-1-3-1-2-3-4-1-2-2-2-1-2`.

## Reuse (do NOT redefine)

`mixedLayerTargetSystem`, `mixedTargetComparison`, `layerImage_eq_range`,
`mixedTargetGroupEquiv` (`MixedTargetCocone.lean`/`MixedLayerRes.lean`);
`uSideLayerSystem`, `hSideLayerSystem`, `layerTransportNatTrans`
(`LayerTransportSystems.lean`/`LayerTransportNaturality.lean`);
`finiteLayerSystemCont`, `finiteLayerCocone`, `restrictionIndexFunctor`
(`FiniteLayerCocone.lean`/`HSideColimit.lean`); `forgetTopModuleCat`
(`ColimitBridge.lean`).
-/

open CategoryTheory Rep

namespace CFT.ProfiniteCohomology

universe u

section ForgetfulIdentification

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (A : Rep.{u} k G) (Gₚ : ClosedSubgroup G) (n : ℕ)

/-- The discrete topological group isomorphism `layerImage Gₚ V ≃ₜ* (layerHom Gₚ V).range`
reconciling the two presentations of the finite layer group `GₚV/V`.

`@[implicit_reducible]`: a transparent wrapper — the known `MulEquiv.subgroupCongr
(layerImage_eq_range Gₚ V)` with the two continuity `Prop` fields. -/
-- blueprint.tex foundations:res-sylow (layerImage Gₚ V ≃ₜ* (layerHom Gₚ V).range)
@[implicit_reducible]
noncomputable def layerImageRangeContEquiv (V : OpenNormalSubgroup G) :
    layerImage Gₚ.toSubgroup V ≃ₜ* (layerHom Gₚ.toSubgroup V).range := by
  haveI : DiscreteTopology (G ⧸ (V : Subgroup G)) :=
    QuotientGroup.discreteTopology_iff.mpr V.isOpen'
  exact
    { MulEquiv.subgroupCongr (layerImage_eq_range Gₚ V) with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- The identity coefficient iso of the per-object transport: the discrete model of `A^V` over
the layer image is, on the nose, the restriction along `layerImageRangeContEquiv` of the discrete
model of `A^V` over the layer range (same carrier, and `(φ l : G ⧸ V) = (l : G ⧸ V)`).

`@[implicit_reducible]`: a transparent wrapper — `Iso.refl` relabelled at the two (definitionally
equal) objects. -/
-- blueprint.tex foundations:res-sylow (identity coefficient of the per-object transport)
@[implicit_reducible]
noncomputable def mixedTargetForgetUSideCoeffIso (V : OpenNormalSubgroup G) :
    discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
        (Rep.quotientToInvariants A (V : Subgroup G))) ≅
      TopRep.res ((contHom (layerImageRangeContEquiv Gₚ V) :
          layerImage Gₚ.toSubgroup V →ₜ* (layerHom Gₚ.toSubgroup V).range) :
          layerImage Gₚ.toSubgroup V →* (layerHom Gₚ.toSubgroup V).range)
        (discreteModel (Rep.res ((layerHom Gₚ.toSubgroup V).range).subtype
          (Rep.quotientToInvariants A (V : Subgroup G)))) :=
  Iso.refl _

/-- **Per-object transport iso** of the forgetful identification
(`blueprint.tex foundations:res-sylow`): for a fixed open normal `V`, the
continuous cohomology of the same finite layer group under the two subgroup
presentations, obtained by `continuousCohomologyTransport` along the discrete
`ContinuousMulEquiv` `layerImageRangeContEquiv` with the identity coefficient
iso. -/
-- blueprint.tex foundations:res-sylow (per-object mixed target ≅ uSide transport)
noncomputable def mixedTargetForgetUSideObjIso (V : OpenNormalSubgroup G) :
    continuousCohomology n
        (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
          (Rep.quotientToInvariants A (V : Subgroup G)))) ≅
      continuousCohomology n
        (discreteModel (Rep.res ((layerHom Gₚ.toSubgroup V).range).subtype
          (Rep.quotientToInvariants A (V : Subgroup G)))) :=
  continuousCohomologyTransport (layerImageRangeContEquiv Gₚ V) n
    (mixedTargetForgetUSideCoeffIso A Gₚ V)

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- The per-object transport iso is a single continuous-cohomology pullback map along the
inverse presentation change, with the identity-carrier round-trip coefficient (API lemma:
consumers rewrite with it instead of unfolding `mixedTargetForgetUSideObjIso` /
`continuousCohomologyTransport`). -/
-- blueprint.tex foundations:res-sylow (per-object transport as one group-pullback)
theorem mixedTargetForgetUSideObjIso_hom (V : OpenNormalSubgroup G) :
    (mixedTargetForgetUSideObjIso A Gₚ n V).hom =
      ContinuousCohomology.map (contHom (layerImageRangeContEquiv Gₚ V).symm)
        ((TopRep.resFunctor ((contHom (layerImageRangeContEquiv Gₚ V).symm :
              (layerHom Gₚ.toSubgroup V).range →ₜ* layerImage Gₚ.toSubgroup V) :
              (layerHom Gₚ.toSubgroup V).range →* layerImage Gₚ.toSubgroup V)).map
            (X := discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
              (Rep.quotientToInvariants A (V : Subgroup G))))
            (mixedTargetForgetUSideCoeffIso A Gₚ V).hom ≫
          (continuousCohomologyResRoundTrip (layerImageRangeContEquiv Gₚ V)
            (discreteModel (Rep.res ((layerHom Gₚ.toSubgroup V).range).subtype
              (Rep.quotientToInvariants A (V : Subgroup G))))).hom) n := by
  rw [mixedTargetForgetUSideObjIso, continuousCohomologyTransport, Functor.mapIso_hom,
    HomologicalComplex.homologyFunctor_map, continuousCohomologyCochainsTransport]

/-- **Coefficient inclusion `A^U ↪ A^V`, layer-image side, inhomogeneous form.**
Rep-level (inhomogeneous) analogue of `mixedCoeffInfl` and of `domCoeffIncl`
(`LayerTransportSystems.lean`), oriented for the layer-image transition hom
`mixedLayerProj A Gₚ h : layerImage Gₚ V →* layerImage Gₚ U`.  Underlying map is
the monotone fixed-submodule inclusion `A^U ↪ A^V`.

`@[implicit_reducible]`: a transparent wrapper — `Rep.ofHom` of `Submodule.inclusion`, the
intertwining a `Prop` side goal (the shape of `domCoeffIncl`). -/
-- blueprint.tex foundations:res-sylow (inhomogeneous coeff inclusion, layer-image side)
@[implicit_reducible]
noncomputable def mixedCoeffInclRep {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    Rep.res (mixedLayerProj A Gₚ h)
        (Rep.res (layerImage Gₚ.toSubgroup U).subtype
          (Rep.quotientToInvariants A (U : Subgroup G))) ⟶
      Rep.res (layerImage Gₚ.toSubgroup V).subtype (Rep.quotientToInvariants A (V : Subgroup G)) :=
  Rep.ofHom ⟨Submodule.inclusion (invariants_comp_subtype_mono (A := A) h), fun g => by
    obtain ⟨q, hq⟩ := g
    revert hq
    refine QuotientGroup.induction_on q (fun a hq => ?_)
    ext x
    rfl⟩

/-- The group iso `(layerHom Gₚ W).range ≃* layerImage Gₚ W` (`layerImage_eq_range`,
orientation `range → image`), as a `MonoidHom`.  Used to intertwine the two
presentations of the finite layer group at the `groupCohomology.map` level.

`@[implicit_reducible]`: a transparent wrapper — a relabel of the known
`(MulEquiv.subgroupCongr (layerImage_eq_range Gₚ W)).symm.toMonoidHom`. -/
-- blueprint.tex foundations:res-sylow (range → image subgroupCongr)
@[implicit_reducible]
noncomputable def rangeImageCongrHom (W : OpenNormalSubgroup G) :
    (layerHom Gₚ.toSubgroup W).range →* layerImage Gₚ.toSubgroup W :=
  (MulEquiv.subgroupCongr (layerImage_eq_range Gₚ W)).symm.toMonoidHom

/-- Coefficient iso `A^W ↪ A^W` intertwining the two presentations of the layer
group, oriented for `rangeImageCongrHom` (identity underlying map).

`@[implicit_reducible]`: a transparent wrapper — `Rep.ofHom` of `LinearMap.id`, the intertwining a
`Prop` side goal. -/
-- blueprint.tex foundations:res-sylow (coeff iso across the range/image presentations)
@[implicit_reducible]
noncomputable def congrCoeffRep (W : OpenNormalSubgroup G) :
    Rep.res (rangeImageCongrHom Gₚ W)
        (Rep.res (layerImage Gₚ.toSubgroup W).subtype
          (Rep.quotientToInvariants A (W : Subgroup G))) ⟶
      Rep.res (layerHom Gₚ.toSubgroup W).range.subtype
        (Rep.quotientToInvariants A (W : Subgroup G)) :=
  Rep.ofHom ⟨LinearMap.id, fun g => by
    obtain ⟨q, hq⟩ := g
    revert hq
    refine QuotientGroup.induction_on q (fun a hq => ?_)
    ext x
    rfl⟩

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Helper -1** (`foundations-13-3-4-2-1-3-1-2-3-4-1-2-2-2-1-1-1-1`): under
`finiteGroupCohomologyIso`, `forget (mixedLayerInflationMap)` is the abstract
change-of-group map `groupCohomology.map (mixedLayerProj) (mixedCoeffInclRep)`. -/
-- blueprint.tex foundations:res-sylow (left leg via finiteGroupCohomologyIso)
theorem forget_mixedLayerInflationMap_fgcIso {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    (forgetTopModuleCat k).map (mixedLayerInflationMap A Gₚ n h)
        ≫ (finiteGroupCohomologyIso (Rep.res (layerImage Gₚ.toSubgroup V).subtype
              (Rep.quotientToInvariants A (V : Subgroup G))) n).hom
      = (finiteGroupCohomologyIso (Rep.res (layerImage Gₚ.toSubgroup U).subtype
              (Rep.quotientToInvariants A (U : Subgroup G))) n).hom
        ≫ groupCohomology.map (mixedLayerProj A Gₚ h) (mixedCoeffInclRep A Gₚ h) n := by
  -- `mixedLayerInflationMap` is by definition the homology of the group-pullback
  -- `continuousGroupPullbackCochains (mixedLayerProj) ≫ (homogeneousCochains).map
  -- (mixedCoeffInfl)`, so this is a direct instance of the general group-hom
  -- naturality of `finiteGroupCohomologyIso` with `φ := mixedLayerProj`,
  -- `cfHom := mixedCoeffInfl`, `cf := mixedCoeffInclRep`. Both coefficient maps
  -- are the fixed-submodule inclusion `A^U ↪ A^V`, so `hcf` is `rfl`.
  exact finiteGroupCohomologyIso_groupHom_naturality
    (Rep.res (layerImage Gₚ.toSubgroup U).subtype (Rep.quotientToInvariants A (U : Subgroup G)))
    (Rep.res (layerImage Gₚ.toSubgroup V).subtype (Rep.quotientToInvariants A (V : Subgroup G)))
    (mixedLayerProj A Gₚ h) continuous_of_discreteTopology
    (mixedCoeffInfl A Gₚ h) (mixedCoeffInclRep A Gₚ h) (fun _ => rfl) n

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Helper -2** (`foundations-13-3-4-2-1-3-1-2-3-4-1-2-2-2-1-1-1-2`): the
per-object transport iso `mixedTargetForgetUSideObjIso`, postcomposed by
`finiteGroupCohomologyIso` on the range side, equals `finiteGroupCohomologyIso`
on the image side followed by the `groupCohomology.map` of the range/image
presentation change. -/
-- blueprint.tex foundations:res-sylow (transport leg via finiteGroupCohomologyIso)
theorem mixedTargetForgetUSideObjIso_fgcIso (W : OpenNormalSubgroup G) :
    (forgetTopModuleCat k).map (mixedTargetForgetUSideObjIso A Gₚ n W).hom
        ≫ (finiteGroupCohomologyIso (Rep.res (layerHom Gₚ.toSubgroup W).range.subtype
              (Rep.quotientToInvariants A (W : Subgroup G))) n).hom
      = (finiteGroupCohomologyIso (Rep.res (layerImage Gₚ.toSubgroup W).subtype
              (Rep.quotientToInvariants A (W : Subgroup G))) n).hom
        ≫ groupCohomology.map (rangeImageCongrHom Gₚ W) (congrCoeffRep A Gₚ W) n := by
  -- The transport iso is one group-pullback along `φ⁻¹` with an identity-carrier coefficient,
  -- so this is the group-hom naturality of `finiteGroupCohomologyIso` along `φ⁻¹`.
  rw [mixedTargetForgetUSideObjIso_hom]
  exact finiteGroupCohomologyIso_groupHom_naturality
    (Rep.res (layerImage Gₚ.toSubgroup W).subtype (Rep.quotientToInvariants A (W : Subgroup G)))
    (Rep.res ((layerHom Gₚ.toSubgroup W).range).subtype
      (Rep.quotientToInvariants A (W : Subgroup G)))
    (layerImageRangeContEquiv Gₚ W).symm.toMulEquiv.toMonoidHom
    (map_continuous (layerImageRangeContEquiv Gₚ W).symm) _
    (congrCoeffRep A Gₚ W) (fun _ => rfl) n

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Helper -3** (`foundations-13-3-4-2-1-3-1-2-3-4-1-2-2-2-1-1-1-3`): the
ordinary `groupCohomology.map` naturality square intertwining `mixedLayerProj`
(image side) with `layerRangeMap` (range side) through the presentation-change
maps `rangeImageCongrHom`. -/
-- blueprint.tex foundations:res-sylow (functorial group-cohomology square)
theorem mixedLayerProj_layerRangeMap_gc_square {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    groupCohomology.map (mixedLayerProj A Gₚ h) (mixedCoeffInclRep A Gₚ h) n
        ≫ groupCohomology.map (rangeImageCongrHom Gₚ V) (congrCoeffRep A Gₚ V) n
      = groupCohomology.map (rangeImageCongrHom Gₚ U) (congrCoeffRep A Gₚ U) n
        ≫ groupCohomology.map (layerRangeMap Gₚ.toSubgroup h)
            (domCoeffIncl A Gₚ.toSubgroup h) n := by
  -- Collapse each composite into a single `groupCohomology.map` (via `map_comp`),
  -- then reduce to the underlying group-hom square and coefficient square.
  rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ n
  · -- Group-hom square: both `(layerHom Gₚ V).range →* layerImage Gₚ U` send a
    -- class `x` to `quotientProj/quotQuotMap h x` (the same quotient transition,
    -- reinterpreted through the two `subgroupCongr` presentation isos).
    refine MonoidHom.ext fun x => Subtype.ext ?_
    -- Reduce both sides to the underlying element of `G ⧸ U`.
    change (mixedLayerProj A Gₚ h ((rangeImageCongrHom Gₚ V) x) : G ⧸ (U : Subgroup G))
      = (((rangeImageCongrHom Gₚ U) (layerRangeMap Gₚ.toSubgroup h x)) : G ⧸ (U : Subgroup G))
    rw [mixedLayerProj_coe]
    -- `rangeImageCongrHom` is `subgroupCongr.symm`, an identity on underlying values.
    change quotientProj h ((rangeImageCongrHom Gₚ V x : layerImage Gₚ.toSubgroup V) :
        G ⧸ (V : Subgroup G)) = ((layerRangeMap Gₚ.toSubgroup h x :
          (layerHom Gₚ.toSubgroup U).range) : G ⧸ (U : Subgroup G))
    rw [layerRangeMap_coe]
    have hx : ((rangeImageCongrHom Gₚ V x : layerImage Gₚ.toSubgroup V) :
        G ⧸ (V : Subgroup G)) = x := rfl
    rw [hx]
    induction (x : G ⧸ (V : Subgroup G)) using QuotientGroup.induction_on with
    | H y => exact (quotientProj_mk h y).trans rfl
  · -- Coefficient square: all four morphisms have underlying `Submodule.inclusion`s
    -- of `A^U` into `A^V`, so the composites agree pointwise.
    ext x
    rfl

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Naturality of the per-object transport isos** against the two systems'
transition maps `mixedLayerInflationMap` vs `uSideInflationMap`
(`blueprint.tex foundations:res-sylow`).  Deferred to child
`foundations-13-3-4-2-1-3-1-2-3-4-1-2-2-2-1-1-1`. -/
-- blueprint.tex foundations:res-sylow (naturality of mixed target ≅ uSide transport)
theorem mixedTargetForgetUSide_naturality {U V : (OpenNormalSubgroup G)ᵒᵖ}
    (f : U ⟶ V) :
    (mixedLayerTargetSystem A Gₚ n ⋙ forgetTopModuleCat k).map f ≫
        ((forgetTopModuleCat k).mapIso (mixedTargetForgetUSideObjIso A Gₚ n V.unop)).hom =
      ((forgetTopModuleCat k).mapIso (mixedTargetForgetUSideObjIso A Gₚ n U.unop)).hom ≫
        (uSideLayerSystem A Gₚ.toSubgroup n).map f := by
  have h : (V.unop : Subgroup G) ≤ (U.unop : Subgroup G) :=
    fun _ hx => (leOfHom f.unop) hx
  change (forgetTopModuleCat k).map (mixedLayerInflationMap A Gₚ n h)
        ≫ (forgetTopModuleCat k).map (mixedTargetForgetUSideObjIso A Gₚ n V.unop).hom
      = (forgetTopModuleCat k).map (mixedTargetForgetUSideObjIso A Gₚ n U.unop).hom
        ≫ uSideInflationMap A Gₚ.toSubgroup h n
  rw [← cancel_mono (finiteGroupCohomologyIso (Rep.res (layerHom Gₚ.toSubgroup V.unop).range.subtype
        (Rep.quotientToInvariants A (V.unop : Subgroup G))) n).hom]
  -- LHS
  rw [Category.assoc, Category.assoc, mixedTargetForgetUSideObjIso_fgcIso,
    ← Category.assoc, forget_mixedLayerInflationMap_fgcIso, Category.assoc,
    mixedLayerProj_layerRangeMap_gc_square]
  -- RHS
  rw [uSideInflationMap]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [show layerRangeInflMap A Gₚ.toSubgroup h n
        = groupCohomology.map (layerRangeMap Gₚ.toSubgroup h)
            (domCoeffIncl A Gₚ.toSubgroup h) n from rfl,
    ← Category.assoc
      ((forgetTopModuleCat k).map (mixedTargetForgetUSideObjIso A Gₚ n U.unop).hom),
    mixedTargetForgetUSideObjIso_fgcIso, Category.assoc]

/-- **Forgetful identification of the mixed target system with the domain-side
layer-transport system** (`blueprint.tex foundations:res-sylow`).

The mixed target inflation system, viewed in `ModuleCat k` through
`forgetTopModuleCat k`, is naturally isomorphic to the domain-side
`U`-indexed system `uSideLayerSystem A Gₚ.toSubgroup n`:

  `mixedLayerTargetSystem A Gₚ n ⋙ forgetTopModuleCat k
     ≅ uSideLayerSystem A Gₚ.toSubgroup n`.

Per object `V` both sides are the continuous cohomology of the same finite layer
group `GₚV/V` with coefficients `A^V`, under the two presentations
`layerImage Gₚ V` (mixed target side) and `(layerHom Gₚ V).range` (layer-transport
side); the two presentations are reconciled by `layerImage_eq_range` /
`mixedTargetGroupEquiv` (`MixedTargetCocone.lean`), so per-object the iso is the
continuous-cohomology transport along that group iso (with the identity
coefficient iso).  The per-object transport is `mixedTargetForgetUSideObjIso`
(constructed above via `continuousCohomologyTransport`); naturality in `V`
against the transition maps `mixedLayerInflationMap`/`uSideInflationMap` is the
remaining smaller obligation `mixedTargetForgetUSide_naturality`, deferred to
child `foundations-13-3-4-2-1-3-1-2-3-4-1-2-2-2-1-1-1`. -/
-- blueprint.tex foundations:res-sylow (mixed target ⋙ forget ≅ uSideLayerSystem)
noncomputable def mixedTargetForgetUSideIso :
    mixedLayerTargetSystem A Gₚ n ⋙ forgetTopModuleCat k
      ≅ uSideLayerSystem A Gₚ.toSubgroup n :=
  NatIso.ofComponents
    (fun V => (forgetTopModuleCat k).mapIso
      (mixedTargetForgetUSideObjIso A Gₚ n V.unop))
    (by
      -- Naturality against the two systems' transition maps
      -- (`mixedLayerInflationMap` vs `uSideInflationMap`); deferred as a strictly
      -- smaller obligation than the object-level transport, which is done above.
      intro U V f
      exact mixedTargetForgetUSide_naturality A Gₚ n f)

/-- **Forgetful identification of the H-side whisker system with the codomain-side
layer-transport system** (`blueprint.tex foundations:res-sylow`).

The source functor of the H-side whisker cocone
`(finiteLayerCocone (Rep.res Gₚ.toSubgroup.subtype A) n).whisker
  (restrictionIndexFunctor Gₚ.toSubgroup)`, viewed in `ModuleCat k` through
`forgetTopModuleCat k`, is naturally isomorphic to the codomain-side system
`hSideLayerSystem A Gₚ.toSubgroup Gₚ.isClosed' n`.

This identification is DEFINITIONAL: by construction
`hSideLayerSystem A H hHc n = restrictionIndexFunctor H ⋙
  finiteLayerSystemCont (Rep.res H.subtype A) n ⋙ forgetTopModuleCat k`
(`LayerTransportSystems.lean`), which is exactly the source functor of the
whisker cocone composed with `forgetTopModuleCat k`; hence `Iso.refl`. -/
-- blueprint.tex foundations:res-sylow (H-side whisker ⋙ forget ≅ hSideLayerSystem)
noncomputable def hSideWhiskerForgetIso :
    (restrictionIndexFunctor Gₚ.toSubgroup ⋙
        finiteLayerSystemCont (Rep.res Gₚ.toSubgroup.subtype A) n) ⋙ forgetTopModuleCat k
      ≅ hSideLayerSystem A Gₚ.toSubgroup Gₚ.isClosed' n :=
  Iso.refl _

-- Seam lemma (ELABORATION.md technique 1): the RHS coefficient/group-hom
-- reconciliation `map rangeImageCongrHom congrCoeffRep ≫ layerTransportMap =
-- map φ.symm mixedTargetCoeffRep` owns the heavy `groupCohomology.map_comp` +
-- `groupCohomology.map_congr` unification once, so the main bridge below no longer
-- pays it.  Measured cost of this unification in isolation is well under the
-- default budget once extracted from the large ambient tactic context.
omit [TopologicalSpace k] [DiscreteTopology k] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
-- blueprint.tex foundations:res-sylow (RHS coefficient/group-hom reconciliation)
theorem mixedTargetLayerCoeff_map_eq (V : OpenNormalSubgroup G) :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    haveI : ((V : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := V.isNormal'.subgroupOf _
    groupCohomology.map (rangeImageCongrHom Gₚ V) (congrCoeffRep A Gₚ V) n
        ≫ layerTransportMap A Gₚ.toSubgroup V n
      = groupCohomology.map (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom
          (mixedTargetCoeffRep A Gₚ V) n := by
  have : (V : Subgroup G).Normal := V.isNormal'
  have : ((V : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := V.isNormal'.subgroupOf _
  rw [layerTransportMap, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ n
  · rfl
  · ext x; rfl

omit [DiscreteTopology k] in
/-- The transport iso `continuousCohomologyResNatIso φ m X` is the homology functor applied to
the cochain-level pull `continuousCohomologyHomogeneousCochainsPull φ X` (API lemma: consumers
rewrite with it instead of unfolding).  (Reshaped, `CONTCOHOM_TOPREP.md` §2: at `port-source`
`continuousCohomologyResNatIso` was a natural iso of functors and this lemma was stated on its
component `.hom.app X`; upstream it is object-level.) -/
-- blueprint.tex sec:profinite-cohom (transport nat iso = homology of cochain pull)
lemma continuousCohomologyResNatIso_hom_app_eq {P Q : Type u}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (φ : P ≃ₜ* Q) (m : ℕ) (X : TopRep.{u} k Q) :
    (continuousCohomologyResNatIso φ m X).hom
      = (HomologicalComplex.homologyFunctor (TopModuleCat k) (ComplexShape.up ℕ) m).map
          (continuousCohomologyHomogeneousCochainsPull φ X).hom :=
  rfl

omit [DiscreteTopology k] in
/-- The continuous-cohomology functor acts on a coefficient morphism as the homology of the
cochain-level map `ContinuousCohomology.cochainsMap (id) g`.  (Reshaped, `CONTCOHOM_TOPREP.md`
§2: `continuousCohomology k Q m` → `ContinuousCohomology.functor k Q m`,
`(homogeneousCochains k Q).map g` →
`ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id Q) g`.) -/
-- blueprint.tex sec:profinite-cohom (continuous cohomology = homology of homogeneous cochains)
lemma continuousCohomology_map_eq_homologyFunctor {Q : Type u}
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (m : ℕ)
    {X Y : TopRep.{u} k Q} (g : X ⟶ Y) :
    (ContinuousCohomology.functor k Q m).map g
      = (HomologicalComplex.homologyFunctor (TopModuleCat k) (ComplexShape.up ℕ) m).map
          (ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id Q) g) :=
  rfl

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Domain-side bridge of the per-layer compatibility square** (`blueprint.tex
foundations:res-sylow`).  The `forgetTopModuleCat k`-image of the comparison
component — factor (b) `mixedTargetGroupTransport` followed by factor (a)
`mixedTargetCoeffCohMap` — read in the discrete-model presentation of the `Gₚ∩V` layer through
the H-side coefficient identification `hSideCoeffIso` and postcomposed by
`finiteGroupCohomologyIso`, is the conjugate of the ordinary `groupCohomology.map` composite.

(Reshaped, `CONTCOHOM_TOPREP.md` §2: at `port-source` the codomain of `mixedTargetCoeffCohMap`
was `fixedRepTop (res A) (Gₚ∩V) = discreteModel (fixedRep (res A) (Gₚ∩V))` definitionally, so the
coefficient identification `(hSideCoeffIso …).inv` was the identity and did not appear.)

Proof: the three continuous-cohomology factors (transport, coefficient inclusion, coefficient
identification) merge into one group-pullback along `φ⁻¹` with coefficient
`discreteModelResMap φ⁻¹ mixedTargetCoeffRep`; that is the group-hom naturality of
`finiteGroupCohomologyIso`, and the right side collapses by `mixedTargetLayerCoeff_map_eq`. -/
-- blueprint.tex foundations:res-sylow (domain-side bridge of the compatibility square)
theorem mixedTargetGroupTransport_coeffCohMap_forget_fgcIso (V : OpenNormalSubgroup G) :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    haveI : ((V : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := V.isNormal'.subgroupOf _
    (forgetTopModuleCat k).map
          (mixedTargetGroupTransport Gₚ n V
            (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
              (Rep.quotientToInvariants A (V : Subgroup G))))).hom
        ≫ (forgetTopModuleCat k).map (mixedTargetCoeffCohMap A Gₚ V n)
        ≫ (hSideCoeffIso A Gₚ.toSubgroup Gₚ.isClosed' n (Opposite.op V)).inv
        ≫ (finiteGroupCohomologyIso
            (Rep.quotientToInvariants (Rep.res Gₚ.toSubgroup.subtype A)
              ((V : Subgroup G).subgroupOf Gₚ.toSubgroup)) n).hom
      = (finiteGroupCohomologyIso
            (Rep.res (layerImage Gₚ.toSubgroup V).subtype
              (Rep.quotientToInvariants A (V : Subgroup G))) n).hom
        ≫ groupCohomology.map (rangeImageCongrHom Gₚ V) (congrCoeffRep A Gₚ V) n
        ≫ layerTransportMap A Gₚ.toSubgroup V n := by
  have : (V : Subgroup G).Normal := V.isNormal'
  have : ((V : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := V.isNormal'.subgroupOf _
  -- The three continuous-cohomology factors are one group-pullback along `φ⁻¹`.
  have hmerge :
      (mixedTargetGroupTransport Gₚ n V
            (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
              (Rep.quotientToInvariants A (V : Subgroup G))))).hom
        ≫ mixedTargetCoeffCohMap A Gₚ V n
        ≫ (ContinuousCohomology.functor k
            (↥Gₚ.toSubgroup ⧸ (V : Subgroup G).subgroupOf Gₚ.toSubgroup) n).map
            (relInvariantsDiscreteModelIso (Rep.res Gₚ.toSubgroup.subtype A)
              (restrictionONS Gₚ.toSubgroup V : Subgroup Gₚ.toSubgroup)).hom
      = ContinuousCohomology.map
          ⟨(mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom,
            map_continuous (mixedTargetGroupContEquiv Gₚ V).symm⟩
          (discreteModelResMap (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom
            (mixedTargetCoeffRep A Gₚ V)) n := by
    rw [mixedTargetCoeffCohMap, ← Functor.map_comp, mixedTargetCoeffIncl, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, ContinuousCohomology.functor_map,
      mixedTargetGroupTransport_hom]
    exact map_comp_map_congr_map (ContinuousMonoidHom.ext fun _ => rfl) (by ext; rfl) n
  have key := finiteGroupCohomologyIso_groupHom_naturality
    (Rep.res (layerImage Gₚ.toSubgroup V).subtype (Rep.quotientToInvariants A (V : Subgroup G)))
    (Rep.quotientToInvariants (Rep.res Gₚ.toSubgroup.subtype A)
      ((V : Subgroup G).subgroupOf Gₚ.toSubgroup))
    (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom
    (map_continuous (mixedTargetGroupContEquiv Gₚ V).symm)
    (discreteModelResMap (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom
      (mixedTargetCoeffRep A Gₚ V))
    (mixedTargetCoeffRep A Gₚ V) (fun _ => rfl) n
  rw [← hmerge, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc] at key
  rw [hSideCoeffIso, Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_hom,
    mixedTargetLayerCoeff_map_eq]
  exact key

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Per-layer form of the compatibility square** (`blueprint.tex
foundations:res-sylow`).  For a fixed open normal `V`, the `forgetTopModuleCat
k`-image of the comparison component `(mixedTargetComparison A Gₚ n).app (op V)`
(= factor (b) `mixedTargetGroupTransport` ∘ factor (a) `mixedTargetCoeffCohMap`)
factors as the per-object transport iso `mixedTargetForgetUSideObjIso` followed by
the continuous layer transport map `continuousLayerTransportMap` and the H-side coefficient
identification `hSideCoeffIso`.

(Reshaped, `CONTCOHOM_TOPREP.md` §2: `hSideCoeffIso` was the identity at `port-source`, where the
H-side layer coefficient `fixedRepTop` was definitionally a discrete model; it is the
`hSideCoeffIso` factor of the landed `layerTransportNatTrans`.)

This is the mathematical heart of `mixedTargetComparison_forget_eq_layerTransport`.  Proof:
cancel the iso `hSideCoeffIso` and the mono `finiteGroupCohomologyIso` of the `Gₚ∩V` layer;
the codomain side becomes `mixedTargetForgetUSideObjIso_fgcIso`, the domain side
`mixedTargetGroupTransport_coeffCohMap_forget_fgcIso`. -/
-- blueprint.tex foundations:res-sylow (per-layer form of the compatibility square)
theorem mixedTargetComparison_forget_eq_layerTransport_app (V : OpenNormalSubgroup G) :
    (forgetTopModuleCat k).map ((mixedTargetComparison A Gₚ n).app (Opposite.op V))
      = ((forgetTopModuleCat k).mapIso (mixedTargetForgetUSideObjIso A Gₚ n V)).hom
          ≫ continuousLayerTransportMap A Gₚ.toSubgroup V n
          ≫ (hSideCoeffIso A Gₚ.toSubgroup Gₚ.isClosed' n (Opposite.op V)).hom := by
  have : (V : Subgroup G).Normal := V.isNormal'
  have : ((V : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := V.isNormal'.subgroupOf _
  rw [← cancel_mono (hSideCoeffIso A Gₚ.toSubgroup Gₚ.isClosed' n (Opposite.op V)).inv,
    ← cancel_mono (finiteGroupCohomologyIso
      (Rep.quotientToInvariants (Rep.res Gₚ.toSubgroup.subtype A)
        ((V : Subgroup G).subgroupOf Gₚ.toSubgroup)) n).hom]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Functor.mapIso_hom]
  -- Codomain side: unfold `continuousLayerTransportMap` and bridge the object iso.
  rw [continuousLayerTransportMap, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← Category.assoc
        ((forgetTopModuleCat k).map (mixedTargetForgetUSideObjIso A Gₚ n V).hom),
    mixedTargetForgetUSideObjIso_fgcIso, Category.assoc]
  -- Domain side.
  rw [mixedTargetComparison_app, Functor.map_comp, Category.assoc]
  exact mixedTargetGroupTransport_coeffCohMap_forget_fgcIso A Gₚ n V

omit [T2Space G] in
/-- **Compatibility square of the forgetful identification** (`blueprint.tex
foundations:res-sylow`).

Under the two forgetful identifications `mixedTargetForgetUSideIso` and
`hSideWhiskerForgetIso`, the `forgetTopModuleCat k`-whiskering of the comparison
natural transformation `mixedTargetComparison A Gₚ n` corresponds to the
layer-transport morphism of systems `layerTransportNatTrans A Gₚ.toSubgroup
Gₚ.isClosed' n`:

  `(mixedTargetForgetUSideIso A Gₚ n).inv ≫
      Functor.whiskerRight (mixedTargetComparison A Gₚ n) (forgetTopModuleCat k) ≫
        (hSideWhiskerForgetIso A Gₚ n).hom
    = layerTransportNatTrans A Gₚ.toSubgroup Gₚ.isClosed' n`.

Per layer `V` this is `mixedTargetComparison_forget_eq_layerTransport_app`: the mixed target
machinery was deliberately assembled from the same `transportCoeff`/`layerTransportMap`
primitives. -/
-- blueprint.tex foundations:res-sylow (forget(mixedTargetComparison) = layerTransportNatTrans)
theorem mixedTargetComparison_forget_eq_layerTransport :
    (mixedTargetForgetUSideIso A Gₚ n).inv ≫
        Functor.whiskerRight (mixedTargetComparison A Gₚ n) (forgetTopModuleCat k) ≫
          (hSideWhiskerForgetIso A Gₚ n).hom
      = layerTransportNatTrans A Gₚ.toSubgroup Gₚ.isClosed' n := by
  refine NatTrans.ext (funext fun X => ?_)
  obtain ⟨V⟩ := X
  simp only [NatTrans.comp_app, mixedTargetForgetUSideIso, NatIso.ofComponents_inv_app,
    Functor.whiskerRight_app, hSideWhiskerForgetIso, Iso.refl_hom, NatTrans.id_app,
    layerTransportNatTrans_app, Opposite.unop_op]
  rw [mixedTargetComparison_forget_eq_layerTransport_app, Category.comp_id, Iso.inv_hom_id_assoc]

end ForgetfulIdentification

end CFT.ProfiniteCohomology
