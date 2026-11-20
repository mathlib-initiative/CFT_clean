/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransport

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerIso

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayerResSquare

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyTransport

public import CFT.RepresentationTheory.Homological.ContCohomology.MixedLayerRes

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayerCocone

public import CFT.RepresentationTheory.Homological.ContCohomology.HSideColimit

public import CFT.RepresentationTheory.Homological.TateCohomology.Sylow


/-!
# Part 1 (foundations): coefficient-inclusion factor of the mixed target leg

This module contributes **factor (a)** of the per-layer mixed target leg
`mixedTargetLeg` (blueprint node `foundations:res-sylow`, ~lines 1278–1320): the
coefficient inclusion

`A^V ↪ (res A)^{Gₚ∩V}`

realised as a genuine `TopRep k Q` morphism over the quotient
group `Q := ↥Gₚ ⧸ (V.subgroupOf Gₚ)`, together with its image on continuous cohomology
(`ContinuousCohomology.functor k Q n`).

Here `A^V = Rep.quotientToInvariants A V` is the module of invariants under **all** of `V`, and
`(res A)^{Gₚ∩V} = Rep.quotientToInvariants (Rep.res Gₚ.subtype A) (V.subgroupOf Gₚ)` is the module
of invariants under the smaller group `Gₚ ∩ V`; the first sits inside the second
(`invariants_le_res`), so the map is a (non-iso in general) inclusion of fixed
submodules.  Both modules carry the discrete topology, so the underlying linear
inclusion is automatically continuous, and the map is `Q`-equivariant because
both are `Q`-modules — this is exactly the coefficient morphism `transportCoeff`
(`LayerTransport.lean`) upgraded to a `TopRep` morphism via
`discreteModelResMap` (`FiniteLayerResSquare.lean`).

The layer group `Q` is identified with the finite image `layerImage Gₚ V = HU/U`
in the finite quotient `G ⧸ V` via the second-isomorphism iso `layerGroupEquiv`
(`LayerIso.lean`), whose range presentation `(layerHom Gₚ V).range` is reconciled
with the `Gₚ.map (mk' V)` presentation `layerImage` by `layerImage_eq_range`.

## Main definitions

* `ContinuousCohomology.mixedTargetCoeffIncl A Gₚ V` — the coefficient
  inclusion `A^V ↪ (res A)^{Gₚ∩V}` as a `TopRep k Q` morphism,
  from the group-iso image of `discreteModel (Rep.res (layerImage Gₚ V).subtype
  (Rep.quotientToInvariants A V))` to
  `(relInvariantsFunctor k (restrictionONS Gₚ V)).obj (discreteModel (Rep.res Gₚ.subtype A))`.
* `ContinuousCohomology.mixedTargetCoeffCohMap A Gₚ n V` — its image on continuous
  cohomology, a genuine `TopModuleCat k` morphism between the two continuous-cohomology objects.

(Reshaped onto Mathlib's continuous cohomology, `tasks/sources/CONTCOHOM_TOPREP.md` §2:
`Action (TopModuleCat k) Q` → `TopRep k Q`, `Action.res` → `TopRep.res`,
`(continuousCohomology k Q n).obj X` → `continuousCohomology n X`, `fixedRepTop A U` →
`(relInvariantsFunctor k U).obj (discreteModel A)`, and the hand-built group-pullback engine
(`continuousGroupPullbackCochains`, `cgpc_congr`) → `ContinuousCohomology.map φ f n` with
`map_comp` / `map_congr` (through the variable-level `map_comp_map_congr`,
`map_comp_map_congr_map`). Since `fixedRepTop A V` is no longer definitionally
`discreteModel (fixedRep A V)`, the coefficient inclusion ends with the layer iso
`relInvariantsDiscreteModelIso`, and the coefficient coherence `mixedTargetCoeffRes_res_heq`
starts with it, exactly as `mixedLayerRes` does (`ResSylow.lean`). The cochain-level merge
`mixedLayerRes_comp_mixedTargetLeg_key` is dropped: on the upstream API it is
`ContinuousCohomology.map_comp` + `map_congr`, done inside `mixedLayerRes_comp_mixedTargetLeg`.)

## Reuse (do NOT redefine)

`relInvariantsFunctor`, `relInvariantsDiscreteModelIso`, `discreteModel`
(`Inflation.lean`, `ColimitBridge.lean`, `TopologicalModels.lean`);
`restrictionONS` (`HSideColimit.lean`); `transportCoeff`, `layerTransportMap`
(`LayerTransport.lean`); `discreteModelResMap` (`FiniteLayerResSquare.lean`);
`layerImage` (`Foundations/Sylow.lean`); `layerHom`, `layerGroupEquiv`
(`LayerIso.lean`).
-/

@[expose] public section

open CategoryTheory TopRep TateCohomology

namespace ContinuousCohomology

universe u

section MixedTargetGroupTransport

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (H : Subgroup G) (V : OpenNormalSubgroup G)

omit [IsTopologicalGroup G] in
/-- **Reconciliation of the two presentations of the layer image `HV/V`.** The
image `layerImage H V = H.map (QuotientGroup.mk' V)` of `H` in the finite quotient
`G ⧸ V` coincides with the range of `layerHom H V = (mk' V).comp H.subtype`. -/
-- blueprint.tex foundations:res-sylow (the layer image `HV/V` is `range (H ↪ G → G/V)`)
theorem layerImage_eq_layerHomRange :
    layerImage H V = (layerHom H V).range := by
  ext x
  simp only [layerImage, Subgroup.mem_map, MonoidHom.mem_range, layerHom_apply]
  constructor
  · rintro ⟨g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩
  · rintro ⟨⟨g, hg⟩, rfl⟩; exact ⟨g, hg, rfl⟩

/-- **The layer-image / layer-quotient topological group iso**
`φ : GₚV/V ≅ Gₚ/(Gₚ∩V)`, i.e. `layerImage H V ≃ₜ* (↥H ⧸ (V.subgroupOf H))`.

It is the inverse of `layerContinuousMulEquiv H V` (which goes
`↥H ⧸ (V.subgroupOf H) ≃ₜ* (layerHom H V).range`), precomposed with the
subgroup-congruence iso `layerImage H V ≃ₜ* (layerHom H V).range` from
`layerImage_eq_layerHomRange`. Both `layerImage H V` and `(layerHom H V).range`
carry the discrete topology (subtypes of the finite discrete `G ⧸ V`), so the
congruence is automatically a homeomorphism.

`@[implicit_reducible]`: a transparent wrapper — the `trans` of a `subgroupCongr` structure
literal (continuity `Prop` fields) with the known `(layerContinuousMulEquiv H V).symm`. -/
-- blueprint.tex foundations:res-sylow (`GₚV/V ≅ Gₚ/(Gₚ∩V)` topologically)
@[implicit_reducible]
noncomputable def layerImageQuotientContinuousMulEquiv :
    layerImage H V ≃ₜ* (↥H ⧸ (V : Subgroup G).subgroupOf H) := by
  haveI : DiscreteTopology (G ⧸ (V : Subgroup G)) :=
    QuotientGroup.discreteTopology_iff.mpr V.isOpen'
  exact
    (show layerImage H V ≃ₜ* (layerHom H V).range from
      { MulEquiv.subgroupCongr (layerImage_eq_layerHomRange H V) with
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }).trans
      (layerContinuousMulEquiv H V).symm

end MixedTargetGroupTransport

section MixedTargetCoeff

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (Gₚ : ClosedSubgroup G) (V : OpenNormalSubgroup G)

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- Reconciliation of the two presentations of the finite layer group `GₚV/V`:
the `layerImage` presentation `Gₚ.map (mk' V)` (used by the mixed target system)
equals the `(layerHom Gₚ V).range` presentation (used by the layer transport
machinery). -/
-- blueprint.tex foundations:res-sylow (layer image = layer-hom range)
theorem layerImage_eq_range :
    layerImage Gₚ.toSubgroup V = (layerHom Gₚ.toSubgroup V).range := by
  ext x
  constructor
  · rintro hx
    rw [layerImage, Subgroup.mem_map] at hx
    obtain ⟨g, hg, rfl⟩ := hx
    exact ⟨⟨g, hg⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    rw [layerImage, Subgroup.mem_map]
    exact ⟨(g : G), g.property, rfl⟩

/-- The group isomorphism `Q ≅ layerImage Gₚ V` where
`Q := ↥Gₚ ⧸ (V.subgroupOf Gₚ)`, obtained from the second-isomorphism iso
`layerGroupEquiv` (landing in `(layerHom Gₚ V).range`) reconciled with the
`layerImage` presentation (`layerImage_eq_range` / `layerImage_eq_layerHomRange`).

It is defined as the underlying group iso of the inverse of the topological iso
`layerImageQuotientContinuousMulEquiv Gₚ V` (which is built from exactly those two pieces), so
that the coefficients `res (mixedTargetGroupEquiv Gₚ V) _` of factor (a) and
`res (mixedTargetGroupContEquiv Gₚ V).symm _` of factor (b) are the same object.

`@[implicit_reducible]`: a transparent wrapper — a relabel of the known iso
`(layerImageQuotientContinuousMulEquiv Gₚ V).symm.toMulEquiv`. -/
-- blueprint.tex foundations:res-sylow (GₚV/V ≅ Gₚ/(Gₚ∩V) as groups)
@[implicit_reducible]
noncomputable def mixedTargetGroupEquiv :
    (↥Gₚ.toSubgroup ⧸ (V : Subgroup G).subgroupOf Gₚ.toSubgroup) ≃*
      layerImage Gₚ.toSubgroup V :=
  (layerImageQuotientContinuousMulEquiv Gₚ.toSubgroup V).symm.toMulEquiv

/-- The `Q`-equivariant coefficient inclusion `A^V ↪ (res A)^{Gₚ∩V}` as a
`Rep`-morphism, with the layer group iso `mixedTargetGroupEquiv` oriented so it
can feed `discreteModelResMap`. Underlying map is the fixed-submodule inclusion
`Submodule.inclusion invariants_le_res`, the same as `transportCoeff`.

`@[implicit_reducible]`: a transparent wrapper — `Rep.ofHom` of `Submodule.inclusion`, the
intertwining a `Prop` side goal (the shape of `domCoeffIncl`). -/
-- blueprint.tex foundations:res-sylow (coefficient inclusion A^V ↪ (res A)^{Gₚ∩V})
@[implicit_reducible]
noncomputable def mixedTargetCoeffRep :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    haveI : ((V : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := V.isNormal'.subgroupOf _
    Rep.res (mixedTargetGroupEquiv Gₚ V).toMonoidHom
        (Rep.res (layerImage Gₚ.toSubgroup V).subtype
          (Rep.quotientToInvariants A (V : Subgroup G))) ⟶
      Rep.quotientToInvariants (Rep.res Gₚ.toSubgroup.subtype A)
        ((V : Subgroup G).subgroupOf Gₚ.toSubgroup) :=
  haveI : (V : Subgroup G).Normal := V.isNormal'
  haveI : ((V : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := V.isNormal'.subgroupOf _
  Rep.ofHom ⟨Submodule.inclusion invariants_le_res, fun g => by
    refine QuotientGroup.induction_on g fun g => ?_
    ext a
    rfl⟩

/-- **Coefficient-inclusion factor (a) of the mixed target leg**
(`foundations:res-sylow`): the `Q`-equivariant inclusion
`A^V ↪ (res A)^{Gₚ∩V}` of topological `Q`-representations over `Q = ↥Gₚ ⧸ (V.subgroupOf Gₚ)`,
from the group-iso image of the transported layer coefficient
`discreteModel (Rep.res (layerImage Gₚ V).subtype (Rep.quotientToInvariants A V))` to
`(relInvariantsFunctor k (restrictionONS Gₚ V)).obj (discreteModel (Rep.res Gₚ.subtype A))`.

This is `discreteModelResMap` applied to `mixedTargetCoeffRep`, followed by the layer iso
`relInvariantsDiscreteModelIso` (reshaped, `CONTCOHOM_TOPREP.md` §2: at `port-source` the
codomain `fixedRepTop` was definitionally the discrete model of the fixed module): the
underlying linear map is the fixed-submodule inclusion (continuous by discreteness) and
equivariance is inherited from the `Rep`-morphism.  **NOT an iso** in general
(`A^V ⊊ (res A)^{Gₚ∩V}`).

`@[implicit_reducible]`: a transparent wrapper — the composite of the two known morphisms
`discreteModelResMap … (mixedTargetCoeffRep A Gₚ V)` and the inverse of
`relInvariantsDiscreteModelIso …`. -/
-- blueprint.tex foundations:res-sylow (factor (a): A^V ↪ (res A)^{Gₚ∩V} over Q)
@[implicit_reducible]
noncomputable def mixedTargetCoeffIncl :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    res (mixedTargetGroupEquiv Gₚ V).toMonoidHom
        (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
          (Rep.quotientToInvariants A (V : Subgroup G)))) ⟶
      (relInvariantsFunctor k (restrictionONS Gₚ.toSubgroup V : Subgroup Gₚ.toSubgroup)).obj
        (discreteModel (Rep.res Gₚ.toSubgroup.subtype A)) :=
  haveI : (V : Subgroup G).Normal := V.isNormal'
  haveI : ((V : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := V.isNormal'.subgroupOf _
  discreteModelResMap (mixedTargetGroupEquiv Gₚ V).toMonoidHom (mixedTargetCoeffRep A Gₚ V) ≫
    (relInvariantsDiscreteModelIso (Rep.res Gₚ.toSubgroup.subtype A)
      (restrictionONS Gₚ.toSubgroup V : Subgroup Gₚ.toSubgroup)).inv

variable (n : ℕ)

/-- **Continuous-cohomology image of the coefficient inclusion factor (a)**
(`foundations:res-sylow`): the image of `mixedTargetCoeffIncl` under
`ContinuousCohomology.functor k Q n`, a genuine `TopModuleCat k` morphism
`Hⁿ_cont(Q, transported A^V) ⟶ Hⁿ_cont(Q, (res A)^{Gₚ∩V})`.

`@[implicit_reducible]`: a transparent wrapper — one functor map of a known morphism. -/
-- blueprint.tex foundations:res-sylow (factor (a) on continuous cohomology)
@[implicit_reducible]
noncomputable def mixedTargetCoeffCohMap :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    continuousCohomology n
        (res (mixedTargetGroupEquiv Gₚ V).toMonoidHom
          (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
            (Rep.quotientToInvariants A (V : Subgroup G))))) ⟶
      continuousCohomology n
        ((relInvariantsFunctor k (restrictionONS Gₚ.toSubgroup V : Subgroup Gₚ.toSubgroup)).obj
          (discreteModel (Rep.res Gₚ.toSubgroup.subtype A))) :=
  haveI : (V : Subgroup G).Normal := V.isNormal'
  (ContinuousCohomology.functor k (↥Gₚ.toSubgroup ⧸ (V : Subgroup G).subgroupOf Gₚ.toSubgroup)
    n).map (mixedTargetCoeffIncl A Gₚ V)

end MixedTargetCoeff

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]



section Transport

variable (Gₚ : ClosedSubgroup G) (n : ℕ) (V : OpenNormalSubgroup G)

/-- Abbreviation for factor (b)'s group iso `φ : GₚV/V ≅ Gₚ/(Gₚ∩V)`. -/
noncomputable abbrev mixedTargetGroupContEquiv :
    layerImage Gₚ.toSubgroup V ≃ₜ* (Gₚ.toSubgroup ⧸ (V : Subgroup G).subgroupOf Gₚ.toSubgroup) :=
  layerImageQuotientContinuousMulEquiv Gₚ.toSubgroup V

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Group-hom reconciliation for the mixed target cocone-morphism square.**
The inclusion `(layerImage Gₚ V).subtype : GₚV/V ↪ G ⧸ V` precomposed with the
inverse group iso `φ⁻¹ : Gₚ/(Gₚ∩V) → GₚV/V` (factor (b)'s
`mixedTargetGroupContEquiv`) equals the injective layer restriction map
`restrictionQuotientMap Gₚ V : Gₚ/(Gₚ∩V) →* G ⧸ V`. Both send the class `[h]`
(`h : ↥Gₚ`) to `↑h mod V`: on the LHS, `φ⁻¹ [h] = cong⁻¹ (layerGroupEquiv [h])`
whose underlying `G ⧸ V` value is `layerHom Gₚ V h = ↑h mod V`
(`layerGroupEquiv_mk`, `subgroupCongr` only reinterprets the value); on the RHS,
`restrictionQuotientMap Gₚ V [h] = ↑h mod V` by `restrictionQuotientMap_comp_mk'`.
This is the group-hom half of the coefficient square in
`mixedLayerRes_comp_mixedTargetLeg`. -/
-- blueprint.tex foundations:res-sylow (group-hom reconciliation `L.subtype ∘ φ⁻¹ = resQuotientMap`)
theorem layerImage_subtype_comp_symm
    (Gₚ : ClosedSubgroup G) (V : OpenNormalSubgroup G) :
    (layerImage Gₚ.toSubgroup V).subtype.comp
        (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom
      = restrictionQuotientMap Gₚ.toSubgroup (V : Subgroup G) := by
  have : (V : Subgroup G).Normal := V.isNormal'
  ext h
  have hR := DFunLike.congr_fun
    (restrictionQuotientMap_comp_mk' (H := Gₚ.toSubgroup) (U := (V : Subgroup G))) h
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, Subgroup.coe_subtype] at hR ⊢
  rw [hR]
  -- Reduce `φ⁻¹ [h] = cong⁻¹ (layerContinuousMulEquiv [h])`.
  change ((layerImageQuotientContinuousMulEquiv Gₚ.toSubgroup V).symm
        (QuotientGroup.mk h) : G ⧸ (V : Subgroup G)) = _
  unfold layerImageQuotientContinuousMulEquiv
  rw [ContinuousMulEquiv.symm_trans_apply, ContinuousMulEquiv.symm_symm]
  -- `layerContinuousMulEquiv [h] = layerGroupEquiv [h] = ⟨layerHom h, _⟩`.
  change ((MulEquiv.subgroupCongr (layerImage_eq_layerHomRange Gₚ.toSubgroup V)).symm
        (layerGroupEquiv Gₚ.toSubgroup V (QuotientGroup.mk h)) : G ⧸ (V : Subgroup G)) = _
  rw [layerGroupEquiv_mk, MulEquiv.subgroupCongr_symm_apply]
  rfl

/-- The coefficient round-trip iso `C ≅ res φ (res φ⁻¹ C)` of the group-transport factor (b),
for an arbitrary coefficient `C` over the layer image (`φ = mixedTargetGroupContEquiv Gₚ V`):
identity underlying vectors, equivariance `φ⁻¹ (φ g) = g`.  Named so that the coefficient
coherence below and `mixedTargetGroupTransport_hom` see the same morphism the transport
consumes.

`@[implicit_reducible]`: a transparent wrapper — an `Iso` literal whose two maps are `ofHom` of
`ContinuousLinearMap.id` (all other fields `Prop`). -/
-- blueprint.tex foundations:res-sylow (factor (b) coefficient round-trip glue)
@[implicit_reducible]
noncomputable def mixedTargetTransportRoundTripIso
    (C : TopRep.{u} k (layerImage Gₚ.toSubgroup V)) :
    C ≅ res (contHom (mixedTargetGroupContEquiv Gₚ V) :
        layerImage Gₚ.toSubgroup V →* _)
      (res (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom C) where
  hom := ofHom ⟨ContinuousLinearMap.id k C.V, fun g => by
    ext x
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_id',
      id_eq]
    exact congrArg (fun h => C.ρ h x) ((mixedTargetGroupContEquiv Gₚ V).symm_apply_apply g).symm⟩
  inv := ofHom ⟨ContinuousLinearMap.id k C.V, fun g => by
    ext x
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_id',
      id_eq]
    exact congrArg (fun h => C.ρ h x) ((mixedTargetGroupContEquiv Gₚ V).symm_apply_apply g)⟩
  hom_inv_id := by apply TopRep.hom_ext; rfl
  inv_hom_id := by apply TopRep.hom_ext; rfl

/-- **Group-transport iso for the mixed target leg (factor (b)).** For an
arbitrary coefficient `C : TopRep k (layerImage Gₚ V)`, the
continuous cohomology of the layer-image group `GₚV/V` is isomorphic to the
continuous cohomology of the layer quotient `Gₚ/(Gₚ∩V)` with `C` pulled back along
the inverse group iso `φ⁻¹`:

  `Hⁿ_cont(GₚV/V, C) ≅ Hⁿ_cont(Gₚ/(Gₚ∩V), C ∘ φ⁻¹)`.

This is a genuine isomorphism (not a `sorry`): it is `continuousCohomologyTransport`
along `φ = layerImageQuotientContinuousMulEquiv`, fed the round-trip coefficient
iso `C ≅ res φ (res φ⁻¹ C)` whose underlying map is the identity
(equivariance is `φ⁻¹(φ g) = g`; `mixedTargetTransportRoundTripIso`).

`@[implicit_reducible]`: a transparent wrapper — one application of
`continuousCohomologyTransport` to known data. -/
-- blueprint.tex foundations:res-sylow (factor (b): group transport of Hⁿ_cont along GₚV/V ≅ Gₚ/G∩V)
@[implicit_reducible]
noncomputable def mixedTargetGroupTransport
    (C : TopRep.{u} k (layerImage Gₚ.toSubgroup V)) :
    continuousCohomology n C ≅
      continuousCohomology n (res (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom C) :=
  continuousCohomologyTransport (mixedTargetGroupContEquiv Gₚ V) n
    (mixedTargetTransportRoundTripIso Gₚ V C)

omit [DiscreteTopology k] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- The group-transport factor (b) is a single continuous-cohomology pullback map, along
`φ⁻¹`, of the round-trip coefficient glue (API lemma: consumers rewrite with it instead of
unfolding `mixedTargetGroupTransport` / `continuousCohomologyTransport`). -/
-- blueprint.tex foundations:res-sylow (factor (b) as one group-pullback)
theorem mixedTargetGroupTransport_hom (C : TopRep.{u} k (layerImage Gₚ.toSubgroup V)) :
    (mixedTargetGroupTransport Gₚ n V C).hom =
      ContinuousCohomology.map (contHom (mixedTargetGroupContEquiv Gₚ V).symm)
        ((resFunctor ((contHom (mixedTargetGroupContEquiv Gₚ V).symm :
              (Gₚ.toSubgroup ⧸ (V : Subgroup G).subgroupOf Gₚ.toSubgroup) →ₜ*
                layerImage Gₚ.toSubgroup V) :
              (Gₚ.toSubgroup ⧸ (V : Subgroup G).subgroupOf Gₚ.toSubgroup) →*
                layerImage Gₚ.toSubgroup V)).map
            (mixedTargetTransportRoundTripIso Gₚ V C).hom ≫
          (continuousCohomologyResRoundTrip (mixedTargetGroupContEquiv Gₚ V)
            (res (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom C)).hom) n := by
  rw [mixedTargetGroupTransport, continuousCohomologyTransport, Functor.mapIso_hom,
    HomologicalComplex.homologyFunctor_map, continuousCohomologyCochainsTransport]

/-- **The per-layer mixed target leg** (`foundations:res-sylow`), the final
assembly of factors (a), (b), (c):

  `Hⁿ_cont(GₚV/V, A^V) ⟶ Hⁿ_cont(Gₚ, A)`.

It is the composite of
* (b) `mixedTargetGroupTransport` (`.hom`): the group-transport iso
  `Hⁿ_cont(GₚV/V, A^V) ≅ Hⁿ_cont(Gₚ/(Gₚ∩V), transported A^V)`;
* (a) `mixedTargetCoeffCohMap`: the coefficient-inclusion-induced map
  `Hⁿ_cont(Gₚ/(Gₚ∩V), transported A^V) ⟶ Hⁿ_cont(Gₚ/(Gₚ∩V), (res A)^{Gₚ∩V})`;
* (c) `continuousInf`: the continuous inflation
  `Hⁿ_cont(Gₚ/(Gₚ∩V), (res A)^{Gₚ∩V}) ⟶ Hⁿ_cont(Gₚ, res A)`.

The layer group `Gₚ/(Gₚ∩V) = ↥Gₚ.toSubgroup ⧸ (V.subgroupOf Gₚ.toSubgroup)` is
the target of factor (b) and the domain of factor (c) (via
`restrictionONS_toSubgroup`, `restrictionONS Gₚ.toSubgroup V = (V).subgroupOf Gₚ`). -/
-- blueprint.tex foundations:res-sylow (per-layer mixed target leg, final assembly)
noncomputable def mixedTargetLeg (A : Rep k G) (Gₚ : ClosedSubgroup G) (n : ℕ)
    (V : OpenNormalSubgroup G) :
    continuousCohomology n
        (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
          (Rep.quotientToInvariants A (V : Subgroup G)))) ⟶
      continuousCohomology n (discreteModel (Rep.res Gₚ.toSubgroup.subtype A)) :=
  haveI : (V : Subgroup G).Normal := V.isNormal'
  (mixedTargetGroupTransport Gₚ n V
        (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
          (Rep.quotientToInvariants A (V : Subgroup G))))).hom ≫
    mixedTargetCoeffCohMap A Gₚ V n ≫
    continuousInf (discreteModel (Rep.res Gₚ.toSubgroup.subtype A)) n
      (restrictionONS Gₚ.toSubgroup V : Subgroup Gₚ.toSubgroup)

/-- **Coefficient round-trip iso of the group-transport factor (b)** at the
mixed layer coefficient `C = A^V ∘ (layerImage Gₚ V).subtype`.  This is the
identity-on-vectors compatibility iso `C ≅ res φ (res φ⁻¹ C)` that
`mixedTargetGroupTransport` feeds to `continuousCohomologyTransport`
(`φ = mixedTargetGroupContEquiv Gₚ V`): `mixedTargetTransportRoundTripIso` at `C`.
Exposed as a named definition so that the coefficient-coherence lemma
`mixedTargetCoeffRes_res_heq` can reference the same morphism the transport factor
produces.

`@[implicit_reducible]`: a transparent wrapper — an instance of
`mixedTargetTransportRoundTripIso`. -/
-- blueprint.tex foundations:res-sylow (factor (b) coefficient round-trip glue)
@[implicit_reducible]
noncomputable def mixedTargetTransportCoeffIso (A : Rep k G) (Gₚ : ClosedSubgroup G)
    (V : OpenNormalSubgroup G) :
    discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
        (Rep.quotientToInvariants A (V : Subgroup G))) ≅
      res (mixedTargetGroupContEquiv Gₚ V).toMulEquiv.toMonoidHom
        (res (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom
          (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
            (Rep.quotientToInvariants A (V : Subgroup G))))) :=
  mixedTargetTransportRoundTripIso Gₚ V _

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Coefficient coherence for the mixed `A^V` cocone-morphism square**
(`foundations:res-sylow`).  The `A^V`-both-sides analogue of
`continuousCoeffRes_res_heq` (`ContinuousRestriction.lean`).  The two coefficient
composites over `↥Gₚ` obtained by going around the mixed target square — the
LHS path (the layer iso `relInvariantsDiscreteModelIso` and `continuousCoeffRes` for the
finite layer, then the transport round-trip glue
`mixedTargetTransportCoeffIso`/`continuousCohomologyResRoundTrip`, then the
coefficient inclusion `mixedTargetCoeffIncl`, then `coeffInf`) versus the RHS path
(`coeffInf A V` pulled back along `Gₚ.subtype`, then `continuousCoeffRes A Gₚ`) —
have the same underlying continuous linear map: their domains are the restrictions of `A^V`
along the two equal-but-not-defeq group homs `(layerImage Gₚ V).subtype ∘ φ⁻¹ ∘ mk'(V∩Gₚ)`
and `mk' V ∘ Gₚ.subtype` (reconciled by `layerImage_subtype_comp_symm` +
`restrictionQuotientMap_comp_mk'`), with the same carrier, and both underlying maps are the
inclusion `A^V ↪ A`.  (Reshaped, `CONTCOHOM_TOPREP.md` §2: at `port-source` an `HEq` for
`cgpc_congr`; here the hypothesis of `ContinuousCohomology.map_congr`, and the LHS starts with
the layer iso `relInvariantsDiscreteModelIso`, see `mixedLayerRes_eq_map`.) -/
-- blueprint.tex foundations:res-sylow (coefficient coherence of the mixed A^V square)
lemma mixedTargetCoeffRes_res_heq (A : Rep k G) (Gₚ : ClosedSubgroup G)
    (V : OpenNormalSubgroup G) :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    ((resFunctor (QuotientTopGroup.mk (restrictionONS Gₚ.toSubgroup V : Subgroup Gₚ.toSubgroup) :
          Gₚ.toSubgroup →*
            Gₚ.toSubgroup ⧸ (restrictionONS Gₚ.toSubgroup V : Subgroup Gₚ.toSubgroup))).map
        ((resFunctor (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom).map
            ((resFunctor (contSubtype (layerImage Gₚ.toSubgroup V) :
                  layerImage Gₚ.toSubgroup V →* G ⧸ (V : Subgroup G))).map
                (relInvariantsDiscreteModelIso A (V : Subgroup G)).hom ≫
              continuousCoeffRes (Rep.quotientToInvariants A (V : Subgroup G))
                (layerImage Gₚ.toSubgroup V) ≫
              (mixedTargetTransportCoeffIso A Gₚ V).hom) ≫
          (continuousCohomologyResRoundTrip (mixedTargetGroupContEquiv Gₚ V)
              (res (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom
                (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
                  (Rep.quotientToInvariants A (V : Subgroup G)))))).hom ≫
          mixedTargetCoeffIncl A Gₚ V) ≫
        coeffInf (discreteModel (Rep.res Gₚ.toSubgroup.subtype A))
          (restrictionONS Gₚ.toSubgroup V : Subgroup Gₚ.toSubgroup)).hom.toContinuousLinearMap
      = ((resFunctor (contSubtype Gₚ.toSubgroup : Gₚ.toSubgroup →* G)).map
          (coeffInf (discreteModel A) (V : Subgroup G)) ≫
        continuousCoeffRes A Gₚ.toSubgroup).hom.toContinuousLinearMap := by
  ext
  rfl

end Transport

section QSideGroupSquare

variable (A : Rep.{u} k G) (Gₚ : ClosedSubgroup G)

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Value of the layer-quotient iso `φ_W` on a class** (`foundations:res-sylow`).
For `h : ↥Gₚ` and `z : layerImage Gₚ W` whose underlying `G ⧸ W`-value is the
class `[↑h]`, the iso `φ_W = mixedTargetGroupContEquiv Gₚ W` sends `z` to the
class `[h]` in `Q_W = ↥Gₚ ⧸ (W.subgroupOf Gₚ)`.  This is the class-level readoff
of `φ_W`, dual to `layerImage_subtype_comp_symm` (which computes `φ_W.symm`). -/
theorem mixedTargetGroupContEquiv_apply (V : OpenNormalSubgroup G)
    (h : ↥Gₚ.toSubgroup) (z : layerImage Gₚ.toSubgroup V)
    (hz : (z : G ⧸ (V : Subgroup G)) = QuotientGroup.mk (h : G)) :
    mixedTargetGroupContEquiv Gₚ V z = QuotientGroup.mk h := by
  have hmem : (QuotientGroup.mk (h : G) : G ⧸ (V : Subgroup G))
      ∈ layerImage Gₚ.toSubgroup V := hz ▸ z.property
  have hzeq : z = ⟨QuotientGroup.mk (h : G), hmem⟩ := Subtype.ext hz
  have hsymm : (mixedTargetGroupContEquiv Gₚ V).symm (QuotientGroup.mk h)
      = (⟨QuotientGroup.mk (h : G), hmem⟩ : layerImage Gₚ.toSubgroup V) := by
    apply Subtype.ext
    exact DFunLike.congr_fun (layerImage_subtype_comp_symm Gₚ V) (QuotientGroup.mk h)
  rw [hzeq, ← hsymm, ContinuousMulEquiv.apply_symm_apply]

omit [TopologicalSpace k] [DiscreteTopology k] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
/-- **Concrete group square** (`foundations:res-sylow`, deliverable 1). For open
normal `V ≤ U`, the layer-image transition `mixedLayerProj A Gₚ h` and the
`↥Gₚ`-quotient transition `Q_V →* Q_U` (`QuotientTopGroup.map … (.id _)` of
`subgroupOf_mono Gₚ h`; `port-source`'s `quotQuotMap`, retired with the hand-built
inflation engine) intertwine the layer-quotient isos `φ_W = mixedTargetGroupContEquiv Gₚ W`:
`φ_U ∘ mixedLayerProj = quotQuotMap ∘ φ_V`.  Reduces to the element computation
`[↑h] ↦ [h]` on quotient classes via `mixedTargetGroupContEquiv_apply` and
`mixedLayerProj_coe`.  This is the `hsq` instance consumed by Sq1. -/
-- blueprint.tex foundations:res-sylow (concrete group square:
-- φ_U ∘ mixedLayerProj = quotQuotMap ∘ φ_V)
theorem mixedTargetGroupContEquiv_comp_mixedLayerProj
    {V U : OpenNormalSubgroup G} (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    haveI : ((V : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := V.isNormal'.subgroupOf _
    haveI : ((U : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := U.isNormal'.subgroupOf _
    (mixedTargetGroupContEquiv Gₚ U).toMulEquiv.toMonoidHom.comp (mixedLayerProj A Gₚ h)
      = (QuotientTopGroup.map ((V : Subgroup G).subgroupOf Gₚ.toSubgroup)
            ((U : Subgroup G).subgroupOf Gₚ.toSubgroup) (.id _)
            (Subgroup.subgroupOf_mono Gₚ.toSubgroup h) :
          (Gₚ.toSubgroup ⧸ (V : Subgroup G).subgroupOf Gₚ.toSubgroup) →*
            Gₚ.toSubgroup ⧸ (U : Subgroup G).subgroupOf Gₚ.toSubgroup).comp
          (mixedTargetGroupContEquiv Gₚ V).toMulEquiv.toMonoidHom := by
  refine MonoidHom.ext fun x => ?_
  -- Represent `x = ⟨[↑a], _⟩` with `a := ⟨g, hg⟩ : ↥Gₚ`.
  obtain ⟨y, hy⟩ := x
  rw [layerImage, Subgroup.mem_map] at hy
  obtain ⟨g, hg, rfl⟩ := hy
  set a : ↥Gₚ.toSubgroup := ⟨g, hg⟩ with ha
  have e1 : (mixedTargetGroupContEquiv Gₚ U).toMulEquiv.toMonoidHom
        (mixedLayerProj A Gₚ h ⟨QuotientGroup.mk' (V : Subgroup G) g, hy⟩)
      = QuotientGroup.mk a :=
    mixedTargetGroupContEquiv_apply Gₚ U a _ (by rw [mixedLayerProj_coe]; exact quotientProj_mk h g)
  have e2 : (mixedTargetGroupContEquiv Gₚ V).toMulEquiv.toMonoidHom
        ⟨QuotientGroup.mk' (V : Subgroup G) g, hy⟩
      = QuotientGroup.mk a :=
    mixedTargetGroupContEquiv_apply Gₚ V a _ rfl
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, e1, e2]
  -- RHS: `quotQuotMap [a] = [a]`.
  rfl

/-- **Q-side coefficient inclusion** (`foundations:res-sylow`, deliverable 2), the
analogue of `mixedCoeffInfl` (`MixedLayerRes.lean`) transported to the Q-side via
the layer-quotient isos `φ_W = mixedTargetGroupContEquiv Gₚ W`.  A morphism in
`TopRep k Q_V` (`Q_W = ↥Gₚ ⧸ (W).subgroupOf Gₚ`) from the pullback
of `φ_U⁻¹ A^U` along the quotient transition `Q_V ↠ Q_U` to `φ_V⁻¹ A^V`.  Its underlying map is
the same fixed-submodule inclusion `Submodule.inclusion (invariants_comp_subtype_mono h)`
as `mixedCoeffInfl` (`TopRep.res` along a homeo does not change the underlying
module); equivariance holds class by class (`QuotientGroup.induction_on`).

`@[implicit_reducible]`: a transparent wrapper — `ConcreteCategory.ofHom` of the submodule
inclusion, the continuity and the intertwining `Prop` side goals (the shape of
`mixedCoeffInfl`). -/
-- blueprint.tex foundations:res-sylow (Q-side coefficient inclusion `A^U ↪ A^V`)
@[implicit_reducible]
noncomputable def mixedCoeffInflQ {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    haveI : ((V : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := V.isNormal'.subgroupOf _
    haveI : ((U : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := U.isNormal'.subgroupOf _
    res (QuotientTopGroup.map ((V : Subgroup G).subgroupOf Gₚ.toSubgroup)
          ((U : Subgroup G).subgroupOf Gₚ.toSubgroup) (.id _)
          (Subgroup.subgroupOf_mono Gₚ.toSubgroup h))
        (res (mixedTargetGroupContEquiv Gₚ U).symm.toMulEquiv.toMonoidHom
          (discreteModel (Rep.res (layerImage Gₚ.toSubgroup U).subtype
            (Rep.quotientToInvariants A (U : Subgroup G))))) ⟶
      res (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom
        (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
          (Rep.quotientToInvariants A (V : Subgroup G)))) :=
  ConcreteCategory.ofHom
    ⟨{ toLinearMap := Submodule.inclusion (invariants_comp_subtype_mono (A := A) h)
       cont := continuous_def.2 fun _ _ => isOpen_discrete _ }, fun g => by
      induction g using QuotientGroup.induction_on with
      | _ a =>
        ext x
        rfl⟩

/-- **Q-side transported inflation map `M`** (`foundations:res-sylow`,
deliverable 3), the self-standing Q-side analogue of `mixedLayerInflationMap`
(`MixedLayerRes.lean`) / `continuousInflationMap` (`Inflation.lean`).  For
`V ≤ U` (both open normal in `G`) it is the map

`Hⁿ_cont(Q_U, φ_U⁻¹ A^U) ⟶ Hⁿ_cont(Q_V, φ_V⁻¹ A^V)`

with `Q_W = ↥Gₚ ⧸ (W).subgroupOf Gₚ` and `φ_W = mixedTargetGroupContEquiv Gₚ W`,
the **independent** Q-side group-pullback `ContinuousCohomology.map` along the quotient
transition `Q_V →ₜ* Q_U` (`QuotientTopGroup.map … (.id _)`) with the Q-side
coefficient inclusion `mixedCoeffInflQ` (deliverable 2).

Crucially this is **not** `T_U.inv ≫ mixedLayerInflationMap ≫ T_V.hom`; it is
assembled directly from Q-side data, so the downstream square `Sq1` is a
genuine (non-tautological) comparison.

`@[implicit_reducible]`: a transparent wrapper — one `ContinuousCohomology.map` of known maps
(the shape of `mixedLayerInflationMap`). -/
-- blueprint.tex foundations:res-sylow (Q-side transported inflation map `M`)
@[implicit_reducible]
noncomputable def mixedLayerInflationMapQ (n : ℕ) {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    haveI : ((U : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := U.isNormal'.subgroupOf _
    haveI : ((V : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := V.isNormal'.subgroupOf _
    continuousCohomology n
        (res (mixedTargetGroupContEquiv Gₚ U).symm.toMulEquiv.toMonoidHom
          (discreteModel (Rep.res (layerImage Gₚ.toSubgroup U).subtype
            (Rep.quotientToInvariants A (U : Subgroup G))))) ⟶
      continuousCohomology n
        (res (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom
          (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
            (Rep.quotientToInvariants A (V : Subgroup G))))) :=
  ContinuousCohomology.map
    (QuotientTopGroup.map ((V : Subgroup G).subgroupOf Gₚ.toSubgroup)
      ((U : Subgroup G).subgroupOf Gₚ.toSubgroup) (.id _)
      (Subgroup.subgroupOf_mono Gₚ.toSubgroup h))
    (mixedCoeffInflQ A Gₚ h) n

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
-- Declared seam: the coefficient `ext; rfl` and the group-hom argument types identify
-- `mixedLayerProj` (built from `quotientProj`) with the Q-side quotient map through
-- `layerGroupEquiv`; see dashboard/annotations.json.
set_option backward.isDefEq.respectTransparency false in
/-- **Sq1: group-transport intertwining** (`foundations:res-sylow`). For open
normal `V ≤ U`, the layer-image inflation transition `mixedLayerInflationMap`
followed by the `V`-side group-transport iso `mixedTargetGroupTransport …V` agrees
with the `U`-side group-transport iso followed by the independent Q-side inflation
map `M = mixedLayerInflationMapQ`:

  `mixedLayerInflationMap A Gₚ n h ≫ (mixedTargetGroupTransport Gₚ n V …).hom`
    `= (mixedTargetGroupTransport Gₚ n U …).hom ≫ mixedLayerInflationMapQ A Gₚ n h`.

This is the genuine "transport intertwines the two group-pullbacks along the
conjugating iso `φ`" statement (NOT iso-cancellation: `M` is assembled
independently from Q-side data, `mixedLayerInflationMapQ`). Each transport `.hom` is one
group-pullback along `φ⁻¹` (`mixedTargetGroupTransport_hom`), so both sides are two
`ContinuousCohomology.map`s, merged by `map_comp_map_congr`: the composite group homs
`mixedLayerProj ∘ φ_V⁻¹` and `φ_U⁻¹ ∘ quotQuotMap` agree by the concrete group square
`mixedTargetGroupContEquiv_comp_mixedLayerProj`, and both coefficient composites are the
fixed-submodule inclusion `A^U ↪ A^V`. -/
-- blueprint.tex foundations:res-sylow (Sq1: group-transport intertwining)
theorem mixedLayerInflationMap_comp_mixedTargetGroupTransport (n : ℕ)
    {V U : OpenNormalSubgroup G} (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    mixedLayerInflationMap A Gₚ n h ≫
        (mixedTargetGroupTransport Gₚ n V
          (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
            (Rep.quotientToInvariants A (V : Subgroup G))))).hom
      = (mixedTargetGroupTransport Gₚ n U
          (discreteModel (Rep.res (layerImage Gₚ.toSubgroup U).subtype
            (Rep.quotientToInvariants A (U : Subgroup G))))).hom ≫
        mixedLayerInflationMapQ A Gₚ n h := by
  have hsq := mixedTargetGroupContEquiv_comp_mixedLayerProj A Gₚ h
  rw [mixedTargetGroupTransport_hom, mixedTargetGroupTransport_hom, mixedLayerInflationMap,
    mixedLayerInflationMapQ]
  refine map_comp_map_congr (ContinuousMonoidHom.ext fun y => ?_) (by ext; rfl) n
  -- `mixedLayerProj (φ_V⁻¹ y) = φ_U⁻¹ (quotQuotMap y)`: apply `φ_U` and use the square.
  apply (mixedTargetGroupContEquiv Gₚ U).injective
  have := DFunLike.congr_fun hsq ((mixedTargetGroupContEquiv Gₚ V).symm y)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at this
  refine this.trans ?_
  simp only [ContinuousMonoidHom.comp_toFun]
  exact (congrArg _ ((mixedTargetGroupContEquiv Gₚ V).apply_symm_apply y)).trans
    ((mixedTargetGroupContEquiv Gₚ U).apply_symm_apply _).symm

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Sq2: coefficient-inclusion half of the mixed target front square**
(`foundations:res-sylow`).  The Q-side transported inflation map
`M = mixedLayerInflationMapQ` followed by the coefficient-cohomology map
`mixedTargetCoeffCohMap` (factor (a)) over `Q_V` agrees with `mixedTargetCoeffCohMap`
over `Q_U` followed by the ordinary continuous inflation `continuousInflationMap`
for the closed subgroup `Gₚ` with coefficient `res A`.  Both routes live over the
`↥Gₚ` quotients `Q_W = ↥Gₚ ⧸ (W).subgroupOf Gₚ`; the group homs on both routes are the same
quotient transition, so — unlike `mixedTargetCoeffRes_res_heq` — no group reconciliation is
needed beyond `restrictionONS_toSubgroup`.  Both sides are two `ContinuousCohomology.map`s,
merged by `map_comp_map_congr`; both coefficient composites are the submodule inclusion
`A^U ↪ A`. -/
-- blueprint.tex foundations:res-sylow (Sq2: coefficient-inclusion half of the front square)
theorem mixedLayerInflationMapQ_comp_mixedTargetCoeffCohMap (n : ℕ)
    {V U : OpenNormalSubgroup G} (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    mixedLayerInflationMapQ A Gₚ n h ≫ mixedTargetCoeffCohMap A Gₚ V n
      = mixedTargetCoeffCohMap A Gₚ U n ≫
        continuousInflationMap (discreteModel (Rep.res Gₚ.toSubgroup.subtype A)) n
          (V := (restrictionONS Gₚ.toSubgroup V : Subgroup Gₚ.toSubgroup))
          (U := (restrictionONS Gₚ.toSubgroup U : Subgroup Gₚ.toSubgroup))
          (Subgroup.subgroupOf_mono Gₚ.toSubgroup h) := by
  rw [mixedLayerInflationMapQ, mixedTargetCoeffCohMap, mixedTargetCoeffCohMap,
    ContinuousCohomology.functor_map, ContinuousCohomology.functor_map]
  exact map_comp_map_congr (by ext ⟨_⟩; rfl) (by ext; rfl) n

end QSideGroupSquare

section MixedTargetCoconeAssembly

variable (A : Rep.{u} k G) (Gₚ : ClosedSubgroup G) (n : ℕ)

open CategoryTheory.Limits

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Front-half naturality square of the mixed target leg** (`foundations:res-sylow`).
For open normal `V ≤ U`, the composite of factors (b)+(a) — the group-transport iso
`mixedTargetGroupTransport` followed by the coefficient-cohomology map
`mixedTargetCoeffCohMap` — intertwines the layer-image inflation transition
`mixedLayerInflationMap` (on the `GₚV/V`-side) with the ordinary continuous
inflation `continuousInflationMap` for the closed subgroup `Gₚ` with coefficient
`res A` (on the `Gₚ/(Gₚ∩V)`-side).  This is the transport/coefficient half of the
cocone-naturality; gluing it with `continuousInflationMap_comp_continuousInf` for
`Rep.res Gₚ.subtype A` (the naturality of `finiteLayerCocone (res A) n`) discharges
the full `mixedTargetCocone` naturality. -/
-- blueprint.tex foundations:res-sylow (transport/coefficient half of the mixed leg naturality)
@[reassoc]
theorem mixedLayerInflationMap_comp_mixedTargetFront (A : Rep.{u} k G) (Gₚ : ClosedSubgroup G)
    (n : ℕ) {V U : OpenNormalSubgroup G} (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    mixedLayerInflationMap A Gₚ n h ≫
        ((mixedTargetGroupTransport Gₚ n V
              (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
                (Rep.quotientToInvariants A (V : Subgroup G))))).hom ≫
          mixedTargetCoeffCohMap A Gₚ V n)
      = ((mixedTargetGroupTransport Gₚ n U
              (discreteModel (Rep.res (layerImage Gₚ.toSubgroup U).subtype
                (Rep.quotientToInvariants A (U : Subgroup G))))).hom ≫
          mixedTargetCoeffCohMap A Gₚ U n) ≫
        continuousInflationMap (discreteModel (Rep.res Gₚ.toSubgroup.subtype A)) n
          (V := (restrictionONS Gₚ.toSubgroup V : Subgroup Gₚ.toSubgroup))
          (U := (restrictionONS Gₚ.toSubgroup U : Subgroup Gₚ.toSubgroup))
          (Subgroup.subgroupOf_mono Gₚ.toSubgroup h) := by
  -- Pure associativity glue of the two group/coefficient sub-squares Sq1 and Sq2.
  rw [← Category.assoc, mixedLayerInflationMap_comp_mixedTargetGroupTransport,
    Category.assoc, mixedLayerInflationMapQ_comp_mixedTargetCoeffCohMap, Category.assoc]

/-- The **mixed target inflation cocone** over `mixedLayerTargetSystem A Gₚ n` with
apex the continuous cohomology `Hⁿ_cont(Gₚ, res A)` and structure maps the per-layer
mixed target legs `mixedTargetLeg`. Layer-image analogue of `finiteLayerCocone`
(`FiniteLayerCocone.lean`): the transition `(mixedLayerTargetSystem A Gₚ n).map f`
is `mixedLayerInflationMap A Gₚ n` and cocone compatibility is the front-half square
`mixedLayerInflationMap_comp_mixedTargetFront` glued with
`continuousInflationMap_comp_continuousInf`.

`@[implicit_reducible]`: a transparent wrapper — a `Cocone` literal: apex a known object, legs
`mixedTargetLeg`, naturality a `Prop` field. -/
-- blueprint.tex foundations:res-sylow (~lines 1278-1320): the cocone over the mixed
-- target inflation system `mixedLayerTargetSystem` with apex Hⁿ_cont(Gₚ, A).
@[implicit_reducible]
noncomputable def mixedTargetCocone :
    Cocone (mixedLayerTargetSystem A Gₚ n) where
  pt := continuousCohomology n (discreteModel (Rep.res Gₚ.toSubgroup.subtype A))
  ι :=
    { app := fun V => mixedTargetLeg A Gₚ n V.unop
      naturality := fun U V f => by
        have h : (V.unop : Subgroup G) ≤ U.unop := fun _ hx => (leOfHom f.unop) hx
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
        change mixedLayerInflationMap A Gₚ n h ≫ _ = _
        rw [Category.comp_id, mixedTargetLeg, mixedTargetLeg,
          mixedLayerInflationMap_comp_mixedTargetFront_assoc A Gₚ n h,
          continuousInflationMap_comp_continuousInf] }

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
@[simp]
theorem mixedTargetCocone_pt :
    (mixedTargetCocone A Gₚ n).pt =
      continuousCohomology n (discreteModel (Rep.res Gₚ.toSubgroup.subtype A)) := rfl

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
@[simp]
theorem mixedTargetCocone_ι_app (V : (OpenNormalSubgroup G)ᵒᵖ) :
    (mixedTargetCocone A Gₚ n).ι.app V = mixedTargetLeg A Gₚ n V.unop := rfl

-- blueprint.tex foundations:res-sylow (~lines 1278-1320): comparison natural
-- transformation from the mixed target system `{Hⁿ_cont(GₚV/V, A^V)}_V` to the
-- H-side reindexed system `{Hⁿ_cont(Gₚ/(Gₚ∩V), (res A)^{Gₚ∩V})}_V`, given per
-- layer by factors (b)∘(a) of `mixedTargetLeg`.
/-- **Comparison natural transformation** (`foundations:res-sylow`) from the mixed
target inflation system to the H-side reindexed finite-layer system

  `mixedLayerTargetSystem A Gₚ n ⟶
     restrictionIndexFunctor Gₚ.toSubgroup ⋙
       finiteLayerSystemCont (Rep.res Gₚ.toSubgroup.subtype A) n`,

whose per-layer `V` component is the composite of the first two factors of
`mixedTargetLeg`, i.e. factor (b) `mixedTargetGroupTransport` (`.hom`) followed by
factor (a) `mixedTargetCoeffCohMap`:

  `Hⁿ_cont(GₚV/V, A^V) ⟶ Hⁿ_cont(Gₚ/(Gₚ∩V), (res A)^{Gₚ∩V})`.

The H-side reindexed system's `V`-object is exactly the codomain
`Hⁿ_cont(Gₚ/(Gₚ∩V), (res A)^{Gₚ∩V})` (since
`(restrictionIndexFunctor Gₚ).obj (op V) = op (restrictionONS Gₚ V)`), and its leg is the
continuous inflation `continuousInf` = factor (c). Composing this comparison with
the H-side cocone leg reproduces `mixedTargetLeg` (see
`mixedTargetLeg_eq_comparison_comp_hSideLeg`). Naturality is the front-half square
`mixedLayerInflationMap_comp_mixedTargetFront`. -/
noncomputable def mixedTargetComparison :
    mixedLayerTargetSystem A Gₚ n ⟶
      restrictionIndexFunctor Gₚ.toSubgroup ⋙
        finiteLayerSystemCont (Rep.res Gₚ.toSubgroup.subtype A) n where
  app V :=
    (mixedTargetGroupTransport Gₚ n V.unop
          (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V.unop).subtype
            (Rep.quotientToInvariants A (V.unop : Subgroup G))))).hom ≫
      mixedTargetCoeffCohMap A Gₚ V.unop n
  naturality {U V} f := by
    -- blueprint.tex foundations:res-sylow: the layer-image (b)∘(a) naturality square.
    have h : (V.unop : Subgroup G) ≤ U.unop := fun _ hx => (leOfHom f.unop) hx
    exact mixedLayerInflationMap_comp_mixedTargetFront A Gₚ n h

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
@[simp]
theorem mixedTargetComparison_app (V : (OpenNormalSubgroup G)ᵒᵖ) :
    (mixedTargetComparison A Gₚ n).app V =
      (mixedTargetGroupTransport Gₚ n V.unop
          (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V.unop).subtype
            (Rep.quotientToInvariants A (V.unop : Subgroup G))))).hom ≫
        mixedTargetCoeffCohMap A Gₚ V.unop n := rfl

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Per-layer cocone factorisation** (`foundations:res-sylow`): the mixed target
leg factors through the comparison and the H-side reindexed cocone leg. For open
normal `V ⊴ G`,

  `mixedTargetLeg A Gₚ n V
     = (mixedTargetComparison A Gₚ n).app (op V) ≫
         ((finiteLayerCocone (Rep.res Gₚ.toSubgroup.subtype A) n).whisker
            (restrictionIndexFunctor Gₚ.toSubgroup)).ι.app (op V)`.

Proof: `mixedTargetLeg = (b) ≫ ((a) ≫ (c))`, the comparison is `(b) ≫ (a)`, and
the H-side whisker cocone's `V`-leg is `continuousInf ... (restrictionONS Gₚ V)`,
precisely factor (c); the identity is `Category.assoc`. -/
-- blueprint.tex foundations:res-sylow (mixed leg = comparison ≫ H-side inflation leg)
theorem mixedTargetLeg_eq_comparison_comp_hSideLeg (V : OpenNormalSubgroup G) :
    mixedTargetLeg A Gₚ n V
      = (mixedTargetComparison A Gₚ n).app (Opposite.op V) ≫
          ((finiteLayerCocone (Rep.res Gₚ.toSubgroup.subtype A) n).whisker
            (restrictionIndexFunctor Gₚ.toSubgroup)).ι.app (Opposite.op V) := by
  rw [mixedTargetComparison_app]
  exact (Category.assoc _ _ _).symm

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Cocone factorisation** (`foundations:res-sylow`): the mixed target cocone is
the precomposition of the H-side reindexed whisker cocone by the comparison
natural transformation. Both cocones live over `mixedLayerTargetSystem A Gₚ n`
with the same apex `Hⁿ_cont(Gₚ, res A)`; the leg identity is
`mixedTargetLeg_eq_comparison_comp_hSideLeg`. This is what lets the eventual
`IsColimit` glue transport the H-side colimit. -/
-- blueprint.tex foundations:res-sylow (mixed cocone = Cocone.precompose comparison (H-side cocone))
theorem mixedTargetCocone_eq_precompose :
    mixedTargetCocone A Gₚ n
      = (Cocone.precompose (mixedTargetComparison A Gₚ n)).obj
          ((finiteLayerCocone (Rep.res Gₚ.toSubgroup.subtype A) n).whisker
            (restrictionIndexFunctor Gₚ.toSubgroup)) := by
  refine congrArg (Cocone.mk
    (continuousCohomology n (discreteModel (Rep.res Gₚ.toSubgroup.subtype A)))) ?_
  refine NatTrans.ext (funext fun V => ?_)
  exact mixedTargetLeg_eq_comparison_comp_hSideLeg A Gₚ n V.unop

-- blueprint.tex foundations:res-sylow (~lines 1278-1320): the mixed target inflation
-- system `{Hⁿ_cont(GₚV/V, A^V)}_V` is a filtered colimit whose apex is
-- `Hⁿ_cont(Gₚ, A)`. Target analogue of `isColimit_whisker_finiteLayerCocone`
-- (`HSideColimit.lean`) but for the MIXED (`A^V`, not `A^{Gₚ∩V}`) coefficients.
-- **The mixed target inflation cocone is a colimit** (`foundations:res-sylow`):
-- `isColimit_mixedTargetCocone` is stated and proved DOWNSTREAM in
-- `MixedTargetColimitReflect.lean`, where the iso-on-colimits witness
-- `isColimit_precompose_mixedTargetComparison` is available. It concludes by rewriting
-- along `mixedTargetCocone_eq_precompose` (above) and applying that witness.

end MixedTargetCoconeAssembly

section MixedResPackaged

variable (A : Rep.{u} k G) (Gₚ : ClosedSubgroup G) (n : ℕ)

open CategoryTheory.Limits

omit [DiscreteTopology k] in
/-- Four continuous-cohomology pullback maps compose to two when the composite group
homomorphisms agree and the composite coefficient morphisms have the same underlying
continuous linear map: `ContinuousCohomology.map_comp` three times on the left, once on the
right, then `ContinuousCohomology.map_congr`. Stated over variables for the reason recorded at
`map_comp_map_congr` (`ContinuousRestriction.lean`): at the concrete coefficients of the mixed
leg the dependent matching of `map_congr`'s coefficient argument unfolds the coefficient
representations. It replaces `port-source`'s cochain-level `mixedLayerRes_comp_mixedTargetLeg_key`
(three `continuousGroupPullbackCochains` merges and `cgpc_congr`). -/
theorem map_comp_map_comp_map_comp_map_congr {G₁ G₂ G₃ G₄ G₅ G₆ : Type u}
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [Group G₃] [TopologicalSpace G₃] [IsTopologicalGroup G₃]
    [Group G₄] [TopologicalSpace G₄] [IsTopologicalGroup G₄]
    [Group G₅] [TopologicalSpace G₅] [IsTopologicalGroup G₅]
    [Group G₆] [TopologicalSpace G₆] [IsTopologicalGroup G₆]
    {X : TopRep.{u} k G₁} {Y₁ : TopRep.{u} k G₂} {Y₂ : TopRep.{u} k G₃}
    {Y₃ : TopRep.{u} k G₄} {Z : TopRep.{u} k G₅} {W : TopRep.{u} k G₆}
    {φ₁ : G₂ →ₜ* G₁} {φ₂ : G₃ →ₜ* G₂} {φ₃ : G₄ →ₜ* G₃} {φ₄ : G₅ →ₜ* G₄}
    {ψ₁ : G₆ →ₜ* G₁} {ψ₂ : G₅ →ₜ* G₆}
    {f₁ : res φ₁ X ⟶ Y₁} {f₂ : res φ₂ Y₁ ⟶ Y₂} {f₃ : res φ₃ Y₂ ⟶ Y₃} {f₄ : res φ₄ Y₃ ⟶ Z}
    {g₁ : res ψ₁ X ⟶ W} {g₂ : res ψ₂ W ⟶ Z}
    (h : φ₁.comp (φ₂.comp (φ₃.comp φ₄)) = ψ₁.comp ψ₂)
    (hfg : ((resFunctor ((φ₂.comp (φ₃.comp φ₄) : G₅ →ₜ* G₂) : G₅ →* G₂)).map f₁ ≫
        (resFunctor ((φ₃.comp φ₄ : G₅ →ₜ* G₃) : G₅ →* G₃)).map f₂ ≫
        (resFunctor (φ₄ : G₅ →* G₄)).map f₃ ≫ f₄).hom.toContinuousLinearMap =
      ((resFunctor (ψ₂ : G₅ →* G₆)).map g₁ ≫ g₂).hom.toContinuousLinearMap) (n : ℕ) :
    ContinuousCohomology.map φ₁ f₁ n ≫ ContinuousCohomology.map φ₂ f₂ n ≫
        ContinuousCohomology.map φ₃ f₃ n ≫ ContinuousCohomology.map φ₄ f₄ n =
      ContinuousCohomology.map ψ₁ g₁ n ≫ ContinuousCohomology.map ψ₂ g₂ n := by
  rw [← ContinuousCohomology.map_comp, ← ContinuousCohomology.map_comp,
    ← ContinuousCohomology.map_comp, ← ContinuousCohomology.map_comp]
  exact ContinuousCohomology.map_congr h hfg n

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
-- Declared seam: the coefficient `ext; rfl` identifies the `relInvariants` carrier with the
-- transported `A^V` through `layerGroupEquiv`; see dashboard/annotations.json.
set_option backward.isDefEq.respectTransparency false in
/-- **Per-layer cocone-morphism square for the mixed (A^V) restriction**
(`foundations:res-sylow`). For an open normal `V ⊴ G`, the mixed finite-layer
leg `mixedLayerRes A Gₚ V n : Hⁿ_cont(G⧸V, A^V) ⟶ Hⁿ_cont(GₚV/V, A^V)` followed
by the mixed target inflation leg `mixedTargetLeg A Gₚ n V` (down to the apex
`Hⁿ_cont(Gₚ, A)`) agrees with the G-side inflation leg `continuousInf A n V`
followed by the total continuous restriction `continuousRes A Gₚ.toSubgroup n`.
Passing to the colimit over `V` yields the packaged mixed-restriction clause
`continuousRes_eq_isColimitMap_mixedLayerRes`. This is the `A^V`-both-sides
analogue of `continuousLayerRes_comp_continuousInf` (`ContinuousRestriction.lean`):
each factor is one `ContinuousCohomology.map` (`mixedLayerRes_eq_map`,
`mixedTargetGroupTransport_hom`), so the square is `map_comp_map_comp_map_comp_map_congr`, fed
the group-hom reconciliation `layerImage_subtype_comp_symm` +
`restrictionQuotientMap_comp_mk'` and the coefficient coherence (both underlying maps are the
inclusion `A^V ↪ A`, `mixedTargetCoeffRes_res_heq`). -/
-- blueprint.tex foundations:res-sylow (mixed A^V res is the colimit of the mixed legs, per layer)
theorem mixedLayerRes_comp_mixedTargetLeg (V : OpenNormalSubgroup G) :
    mixedLayerRes A Gₚ V n ≫ mixedTargetLeg A Gₚ n V
      = continuousInf (discreteModel A) n (V : Subgroup G) ≫ continuousRes A Gₚ.toSubgroup n := by
  have : (V : Subgroup G).Normal := V.isNormal'
  rw [mixedLayerRes_eq_map, mixedTargetLeg, mixedTargetGroupTransport_hom, mixedTargetCoeffCohMap,
    ContinuousCohomology.functor_map, continuousRes]
  refine map_comp_map_comp_map_comp_map_congr (ContinuousMonoidHom.ext fun g => ?_)
    (by ext; rfl) n
  exact (DFunLike.congr_fun (layerImage_subtype_comp_symm Gₚ V) (QuotientGroup.mk g)).trans
    (DFunLike.congr_fun restrictionQuotientMap_comp_mk' g)

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Packaged mixed (A^V) restriction clause** (`foundations:res-sylow`).
Given the G-side continuous finite-layer colimit witness `hcolG` (apex
`Hⁿ_cont(G, A)`) and the mixed target colimit witness `hcolGₚ` (apex
`Hⁿ_cont(Gₚ, A)`, `isColimit_mixedTargetCocone`), the map on colimits induced by
the mixed natural transformation `mixedLayerResNatTrans A Gₚ n` (legs
`{mixedLayerRes A Gₚ V n}_V`) equals the total continuous restriction
`continuousRes A Gₚ.toSubgroup n`. As in `res_eq_isColimitMap_layerRes`
(`ContinuousRestriction.lean`), this reduces via `hcolG.hom_ext` /
`IsColimit.ι_map` to the per-layer cocone-morphism square
`mixedLayerRes_comp_mixedTargetLeg`. The two colimit witnesses are taken as
hypotheses; downstream (`exists_layer_res_zero_mixed`, `ResSylow.lean`) supplies
them via `isColimit_finiteLayerCocone` / `isColimit_mixedTargetCocone`. This is
the `A^V`-mixed analogue of `res_eq_isColimitMap_layerRes`. -/
-- blueprint.tex foundations:res-sylow (packaged: res^G_Gₚ = varinjlim of the mixed legs)
theorem continuousRes_eq_isColimitMap_mixedLayerRes
    (hcolG : IsColimit (finiteLayerCocone A n))
    (_hcolGₚ : IsColimit (mixedTargetCocone A Gₚ n)) :
      IsColimit.map hcolG (mixedTargetCocone A Gₚ n) (mixedLayerResNatTrans A Gₚ n)
        = continuousRes A Gₚ.toSubgroup n := by
  refine hcolG.hom_ext (fun V => ?_)
  rw [IsColimit.ι_map]
  -- goal (after ι_map): `(mixedLayerResNatTrans).app V ≫ (mixedTargetCocone).ι.app V`
  --   = `(finiteLayerCocone A n).ι.app V ≫ continuousRes`, i.e. the per-layer square.
  exact mixedLayerRes_comp_mixedTargetLeg A Gₚ n V.unop

end MixedResPackaged

end ContinuousCohomology
