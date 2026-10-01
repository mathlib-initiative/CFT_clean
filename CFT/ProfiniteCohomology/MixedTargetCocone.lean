/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.LayerTransport
import CFT.ProfiniteCohomology.LayerIso
import CFT.ProfiniteCohomology.FiniteLayerResSquare
import CFT.ProfiniteCohomology.ContinuousCohomologyTransport
import CFT.ProfiniteCohomology.MixedLayerRes
import CFT.ProfiniteCohomology.FiniteLayerCocone
import CFT.ProfiniteCohomology.HSideColimit
import CFT.Foundations.Sylow

/-!
# Part 1 (foundations): coefficient-inclusion factor of the mixed target leg

This module contributes **factor (a)** of the per-layer mixed target leg
`mixedTargetLeg` (blueprint node `foundations:res-sylow`, ~lines 1278–1320): the
coefficient inclusion

`A^V ↪ (res A)^{Gₚ∩V}`

realised as a genuine `Action (TopModuleCat k) Q` morphism over the quotient
group `Q := ↥Gₚ ⧸ (V.subgroupOf Gₚ)`, together with its image under the
continuous-cohomology functor `continuousCohomology k Q n`.

Here `A^V = fixedRep A V` is the module of invariants under **all** of `V`, and
`(res A)^{Gₚ∩V} = fixedRep (Rep.res Gₚ.subtype A) (V.subgroupOf Gₚ)` is the module
of invariants under the smaller group `Gₚ ∩ V`; the first sits inside the second
(`invariants_le_res`), so the map is a (non-iso in general) inclusion of fixed
submodules.  Both modules carry the discrete topology, so the underlying linear
inclusion is automatically continuous, and the map is `Q`-equivariant because
both are `Q`-modules — this is exactly the coefficient morphism `transportCoeff`
(`LayerTransport.lean`) upgraded to a `TopModuleCat`-level `Action` morphism via
`discreteModelResMap` (`FiniteLayerResSquare.lean`).

The layer group `Q` is identified with the finite image `layerImage Gₚ V = HU/U`
in the finite quotient `G ⧸ V` via the second-isomorphism iso `layerGroupEquiv`
(`LayerIso.lean`), whose range presentation `(layerHom Gₚ V).range` is reconciled
with the `Gₚ.map (mk' V)` presentation `layerImage` by `layerImage_eq_range`.

## Main definitions

* `CFT.ProfiniteCohomology.mixedTargetCoeffIncl A Gₚ V` — the coefficient
  inclusion `A^V ↪ (res A)^{Gₚ∩V}` as an `Action (TopModuleCat k) Q` morphism,
  from the group-iso image of `discreteModel (Rep.res (layerImage Gₚ V).subtype
  (fixedRep A V))` to `fixedRepTop (Rep.res Gₚ.subtype A) (restrictionONS Gₚ V)`.
* `CFT.ProfiniteCohomology.mixedTargetCoeffCohMap A Gₚ n V` — its image under
  `continuousCohomology k Q n`, a genuine `TopModuleCat k` morphism between the
  two continuous-cohomology objects.

## Reuse (do NOT redefine)

`fixedRepTop`, `fixedRep`, `discreteModel` (`TopologicalModels.lean`);
`restrictionONS` (`HSideColimit.lean`); `transportCoeff`, `layerTransportMap`
(`LayerTransport.lean`); `discreteModelResMap` (`FiniteLayerResSquare.lean`);
`layerImage` (`Foundations/Sylow.lean`); `layerHom`, `layerGroupEquiv`
(`LayerIso.lean`).
-/

set_option linter.unusedSectionVars false

open CategoryTheory Rep Representation groupCohomology ContinuousCohomology

namespace CFT.ProfiniteCohomology

universe u

section MixedTargetCoeff

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (Gₚ : ClosedSubgroup G) (V : OpenNormalSubgroup G)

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
    exact ⟨(g : G), g.2, rfl⟩

/-- The group isomorphism `Q ≅ layerImage Gₚ V` where
`Q := ↥Gₚ ⧸ (V.subgroupOf Gₚ)`, obtained from the second-isomorphism iso
`layerGroupEquiv` (landing in `(layerHom Gₚ V).range`) reconciled with the
`layerImage` presentation via `layerImage_eq_range`. -/
-- blueprint.tex foundations:res-sylow (GₚV/V ≅ Gₚ/(Gₚ∩V) as groups)
noncomputable def mixedTargetGroupEquiv :
    (↥Gₚ.toSubgroup ⧸ (V : Subgroup G).subgroupOf Gₚ.toSubgroup) ≃*
      layerImage Gₚ.toSubgroup V :=
  (layerGroupEquiv Gₚ.toSubgroup V).trans
    (MulEquiv.subgroupCongr (layerImage_eq_range Gₚ V)).symm

/-- The `Q`-equivariant coefficient inclusion `A^V ↪ (res A)^{Gₚ∩V}` as a
`Rep`-morphism, with the layer group iso `mixedTargetGroupEquiv` oriented so it
can feed `discreteModelResMap`. Underlying map is the fixed-submodule inclusion
`Submodule.inclusion invariants_le_res`, the same as `transportCoeff`. -/
-- blueprint.tex foundations:res-sylow (coefficient inclusion A^V ↪ (res A)^{Gₚ∩V})
noncomputable def mixedTargetCoeffRep :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    haveI : ((V : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := V.isNormal'.subgroupOf _
    Rep.res (mixedTargetGroupEquiv Gₚ V).toMonoidHom
        (Rep.res (layerImage Gₚ.toSubgroup V).subtype (fixedRep A (V : Subgroup G))) ⟶
      fixedRep (Rep.res Gₚ.toSubgroup.subtype A)
        ((V : Subgroup G).subgroupOf Gₚ.toSubgroup) :=
  haveI : (V : Subgroup G).Normal := V.isNormal'
  haveI : ((V : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := V.isNormal'.subgroupOf _
  Rep.ofHom ⟨Submodule.inclusion invariants_le_res, fun g => by
    refine QuotientGroup.induction_on g fun g => ?_
    ext a
    rfl⟩

/-- **Coefficient-inclusion factor (a) of the mixed target leg**
(`foundations:res-sylow`): the `Q`-equivariant `TopModuleCat` inclusion
`A^V ↪ (res A)^{Gₚ∩V}` over `Q = ↥Gₚ ⧸ (V.subgroupOf Gₚ)`, from the group-iso
image of the transported layer coefficient
`discreteModel (Rep.res (layerImage Gₚ V).subtype (fixedRep A V))` to
`fixedRepTop (Rep.res Gₚ.subtype A) (restrictionONS Gₚ V)`.

This is `discreteModelResMap` applied to `mixedTargetCoeffRep`: the underlying
linear map is the fixed-submodule inclusion (continuous by discreteness) and
equivariance is inherited from the `Rep`-morphism.  **NOT an iso** in general
(`A^V ⊊ (res A)^{Gₚ∩V}`). -/
-- blueprint.tex foundations:res-sylow (factor (a): A^V ↪ (res A)^{Gₚ∩V} over Q)
noncomputable def mixedTargetCoeffIncl :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    (Action.res (TopModuleCat k) (mixedTargetGroupEquiv Gₚ V).toMonoidHom).obj
        (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
          (fixedRep A (V : Subgroup G)))) ⟶
      fixedRepTop (Rep.res Gₚ.toSubgroup.subtype A) (restrictionONS Gₚ.toSubgroup V) :=
  haveI : (V : Subgroup G).Normal := V.isNormal'
  haveI : ((V : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := V.isNormal'.subgroupOf _
  discreteModelResMap (mixedTargetGroupEquiv Gₚ V).toMonoidHom
    (mixedTargetCoeffRep A Gₚ V)

variable (n : ℕ)

/-- **Continuous-cohomology image of the coefficient inclusion factor (a)**
(`foundations:res-sylow`): the image of `mixedTargetCoeffIncl` under
`continuousCohomology k Q n`, a genuine `TopModuleCat k` morphism
`Hⁿ_cont(Q, transported A^V) ⟶ Hⁿ_cont(Q, (res A)^{Gₚ∩V})`. -/
-- blueprint.tex foundations:res-sylow (factor (a) on continuous cohomology)
noncomputable def mixedTargetCoeffCohMap :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    (continuousCohomology k (↥Gₚ.toSubgroup ⧸ (V : Subgroup G).subgroupOf Gₚ.toSubgroup)
        n).obj
        ((Action.res (TopModuleCat k) (mixedTargetGroupEquiv Gₚ V).toMonoidHom).obj
          (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
            (fixedRep A (V : Subgroup G))))) ⟶
      (continuousCohomology k (↥Gₚ.toSubgroup ⧸ (V : Subgroup G).subgroupOf Gₚ.toSubgroup)
        n).obj
        (fixedRepTop (Rep.res Gₚ.toSubgroup.subtype A) (restrictionONS Gₚ.toSubgroup V)) :=
  haveI : (V : Subgroup G).Normal := V.isNormal'
  (continuousCohomology k (↥Gₚ.toSubgroup ⧸ (V : Subgroup G).subgroupOf Gₚ.toSubgroup) n).map
    (mixedTargetCoeffIncl A Gₚ V)

end MixedTargetCoeff

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

section MixedTargetGroupTransport

variable (H : Subgroup G) (V : OpenNormalSubgroup G)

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
congruence is automatically a homeomorphism. -/
-- blueprint.tex foundations:res-sylow (`GₚV/V ≅ Gₚ/(Gₚ∩V)` topologically)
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

section Transport

variable (Gₚ : ClosedSubgroup G) (n : ℕ) (V : OpenNormalSubgroup G)

/-- Abbreviation for factor (b)'s group iso `φ : GₚV/V ≅ Gₚ/(Gₚ∩V)`. -/
noncomputable abbrev mixedTargetGroupContEquiv :
    layerImage Gₚ.toSubgroup V ≃ₜ* (Gₚ.toSubgroup ⧸ (V : Subgroup G).subgroupOf Gₚ.toSubgroup) :=
  layerImageQuotientContinuousMulEquiv Gₚ.toSubgroup V

/-- **Group-hom reconciliation for the mixed target cocone-morphism square.**
The inclusion `(layerImage Gₚ V).subtype : GₚV/V ↪ G ⧸ V` precomposed with the
inverse group iso `φ⁻¹ : Gₚ/(Gₚ∩V) → GₚV/V` (factor (b)'s
`mixedTargetGroupContEquiv`) equals the injective layer restriction map
`restrictionQuotientMap Gₚ V : Gₚ/(Gₚ∩V) →* G ⧸ V`. Both send the class `[h]`
(`h : ↥Gₚ`) to `↑h mod V`: on the LHS, `φ⁻¹ [h] = cong⁻¹ (layerGroupEquiv [h])`
whose underlying `G ⧸ V` value is `layerHom Gₚ V h = ↑h mod V`
(`layerGroupEquiv_mk`, `subgroupCongr` only reinterprets the value); on the RHS,
`restrictionQuotientMap Gₚ V [h] = ↑h mod V` by `restrictionQuotientMap_comp_mk'`.
This is the group-hom half of the cochain `key` in
`mixedLayerRes_comp_mixedTargetLeg`. -/
-- blueprint.tex foundations:res-sylow (group-hom reconciliation `L.subtype ∘ φ⁻¹ = resQuotientMap`)
theorem layerImage_subtype_comp_symm
    (Gₚ : ClosedSubgroup G) (V : OpenNormalSubgroup G) :
    (layerImage Gₚ.toSubgroup V).subtype.comp
        (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom
      = restrictionQuotientMap Gₚ.toSubgroup (V : Subgroup G) := by
  haveI : (V : Subgroup G).Normal := V.isNormal'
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

/-- **Group-transport iso for the mixed target leg (factor (b)).** For an
arbitrary coefficient `C : Action (TopModuleCat k) (layerImage Gₚ V)`, the
continuous cohomology of the layer-image group `GₚV/V` is isomorphic to the
continuous cohomology of the layer quotient `Gₚ/(Gₚ∩V)` with `C` pulled back along
the inverse group iso `φ⁻¹`:

  `Hⁿ_cont(GₚV/V, C) ≅ Hⁿ_cont(Gₚ/(Gₚ∩V), C ∘ φ⁻¹)`.

This is a genuine isomorphism (not a `sorry`): it is `continuousCohomologyTransport`
along `φ = layerImageQuotientContinuousMulEquiv`, fed the round-trip coefficient
iso `C ≅ (res φ).obj ((res φ⁻¹).obj C)` whose underlying map is the identity
(equivariance is `φ⁻¹(φ g) = g`). -/
-- blueprint.tex foundations:res-sylow (factor (b): group transport of Hⁿ_cont along GₚV/V ≅ Gₚ/G∩V)
noncomputable def mixedTargetGroupTransport
    (C : Action (TopModuleCat k) (layerImage Gₚ.toSubgroup V)) :
    (continuousCohomology k (layerImage Gₚ.toSubgroup V) n).obj C ≅
      (continuousCohomology k (Gₚ.toSubgroup ⧸ (V : Subgroup G).subgroupOf Gₚ.toSubgroup) n).obj
        ((Action.res (TopModuleCat k)
            (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom).obj C) :=
  continuousCohomologyTransport (mixedTargetGroupContEquiv Gₚ V) n
    (Action.mkIso (Iso.refl _) (fun g => by
      -- Underlying map is the identity; equivariance reduces to `C.ρ g = C.ρ (φ⁻¹ (φ g))`.
      have hg : ((mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom).comp
          (mixedTargetGroupContEquiv Gₚ V).toMulEquiv.toMonoidHom = MonoidHom.id _ :=
        MonoidHom.ext fun y => (mixedTargetGroupContEquiv Gₚ V).symm_apply_apply y
      simp only [Iso.refl_hom, Action.res_obj_ρ]
      change C.ρ g = ((C.ρ.comp _).comp _) g
      rw [MonoidHom.comp_assoc, hg, MonoidHom.comp_id]))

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
`restrictionONS_toSubgroup`, `restrictionONS Gₚ.toSubgroup V = (V).subgroupOf Gₚ`);
`continuousInf` only requires the `Group`/`TopologicalSpace`/`IsTopologicalGroup`
instances on `↥Gₚ.toSubgroup`, which are available automatically for a subgroup. -/
-- blueprint.tex foundations:res-sylow (per-layer mixed target leg, final assembly)
noncomputable def mixedTargetLeg (A : Rep k G) (Gₚ : ClosedSubgroup G) (n : ℕ)
    (V : OpenNormalSubgroup G) :
    (continuousCohomology k (layerImage Gₚ.toSubgroup V) n).obj
        (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
          (fixedRep A (V : Subgroup G)))) ⟶
      (continuousCohomology k Gₚ.toSubgroup n).obj
        (discreteModel (Rep.res Gₚ.toSubgroup.subtype A)) :=
  haveI : (V : Subgroup G).Normal := V.isNormal'
  (mixedTargetGroupTransport Gₚ n V
        (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
          (fixedRep A (V : Subgroup G))))).hom ≫
    mixedTargetCoeffCohMap A Gₚ V n ≫
    continuousInf (Rep.res Gₚ.toSubgroup.subtype A) n (restrictionONS Gₚ.toSubgroup V)

/-- **Coefficient round-trip iso of the group-transport factor (b)** at the
mixed layer coefficient `C = A^V ∘ (layerImage Gₚ V).subtype`.  This is the
identity-on-vectors compatibility iso `C ≅ (res φ)((res φ⁻¹) C)` that
`mixedTargetGroupTransport` feeds to `continuousCohomologyTransport`
(`φ = mixedTargetGroupContEquiv Gₚ V`).  Exposed as a named definition so that
the coefficient-coherence lemma `mixedTargetCoeffRes_res_heq` can reference the
same morphism the transport factor produces. -/
-- blueprint.tex foundations:res-sylow (factor (b) coefficient round-trip glue)
noncomputable def mixedTargetTransportCoeffIso (A : Rep k G) (Gₚ : ClosedSubgroup G)
    (V : OpenNormalSubgroup G) :
    discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype (fixedRep A (V : Subgroup G))) ≅
      (Action.res (TopModuleCat k) (mixedTargetGroupContEquiv Gₚ V).toMulEquiv.toMonoidHom).obj
        ((Action.res (TopModuleCat k)
            (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom).obj
          (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
            (fixedRep A (V : Subgroup G))))) :=
  Action.mkIso (Iso.refl _) (fun g => by
    have hg : ((mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom).comp
        (mixedTargetGroupContEquiv Gₚ V).toMulEquiv.toMonoidHom = MonoidHom.id _ :=
      MonoidHom.ext fun y => (mixedTargetGroupContEquiv Gₚ V).symm_apply_apply y
    simp only [Iso.refl_hom, Action.res_obj_ρ]
    change (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
        (fixedRep A (V : Subgroup G)))).ρ g = (((discreteModel _).ρ.comp _).comp _) g
    rw [MonoidHom.comp_assoc, hg, MonoidHom.comp_id])

-- `respectTransparency false`: the mixed `A^V` coefficient composite merges four
-- group-pullback coefficient factors through `eqToHom` transport; relaxed
-- transparency keeps that defeq check within the default heartbeat budget
-- (measured: 3912 heartbeats, well under the 200000 default).
set_option backward.isDefEq.respectTransparency false in
/-- **Coefficient coherence for the mixed `A^V` cocone-morphism square**
(`foundations:res-sylow`).  The `A^V`-both-sides analogue of
`continuousCoeffRes_res_heq` (`ContinuousRestriction.lean`).  The two coefficient
composites over `↥Gₚ` obtained by going around the mixed target square — the
LHS path (factors (b)+(a) after the bridge rewrite: `continuousCoeffRes` for the
finite layer, then the transport round-trip glue
`mixedTargetTransportCoeffIso`/`continuousCohomologyResRoundTrip`, then the
coefficient inclusion `mixedTargetCoeffIncl`, then `coeffInf`) versus the RHS path
(`coeffInf A V` pulled back along `Gₚ.subtype`, then `continuousCoeffRes A Gₚ`) —
agree up to the reindexing of the underlying group: their domains are the
pullback of `A^V` along the two equal-but-not-defeq group homs
`(layerImage Gₚ V).subtype ∘ φ⁻¹ ∘ mk'(V∩Gₚ)` and `mk' V ∘ Gₚ.subtype`
(reconciled by `layerImage_subtype_comp_symm` + `restrictionQuotientMap_comp_mk'`),
so they are `HEq`.  Both underlying maps are the submodule inclusion `A^V ↪ A`
(through the fixed submodules).  This is the coefficient-coherence input to
`cgpc_congr` in the assembly of `mixedLayerRes_comp_mixedTargetLeg`. -/
-- blueprint.tex foundations:res-sylow (coefficient coherence of the mixed A^V square)
lemma mixedTargetCoeffRes_res_heq (A : Rep k G) (Gₚ : ClosedSubgroup G)
    (V : OpenNormalSubgroup G) :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    HEq
      ((Action.res (TopModuleCat k)
            (QuotientGroup.mk' ((V : Subgroup G).subgroupOf Gₚ.toSubgroup))).map
          ((Action.res (TopModuleCat k)
                (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom).map
              (continuousCoeffRes (fixedRep A (V : Subgroup G)) (layerImage Gₚ.toSubgroup V) ≫
                (mixedTargetTransportCoeffIso A Gₚ V).hom) ≫
            (continuousCohomologyResRoundTrip (mixedTargetGroupContEquiv Gₚ V)
                ((Action.res (TopModuleCat k)
                    (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom).obj
                  (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
                    (fixedRep A (V : Subgroup G)))))).hom ≫
            mixedTargetCoeffIncl A Gₚ V) ≫
        coeffInf (Rep.res Gₚ.toSubgroup.subtype A) (restrictionONS Gₚ.toSubgroup V))
      ((Action.res (TopModuleCat k) Gₚ.toSubgroup.subtype).map (coeffInf A V) ≫
        continuousCoeffRes A Gₚ.toSubgroup) := by
  haveI : (V : Subgroup G).Normal := V.isNormal'
  have hgrp :
      (layerImage Gₚ.toSubgroup V).subtype.comp
          (((mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom).comp
            (QuotientGroup.mk' ((V : Subgroup G).subgroupOf Gₚ.toSubgroup)))
        = (QuotientGroup.mk' (V : Subgroup G)).comp Gₚ.toSubgroup.subtype := by
    rw [← MonoidHom.comp_assoc, layerImage_subtype_comp_symm, restrictionQuotientMap_comp_mk']
  have hobj :
      (Action.res (TopModuleCat k)
          ((layerImage Gₚ.toSubgroup V).subtype.comp
            (((mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom).comp
              (QuotientGroup.mk' ((V : Subgroup G).subgroupOf Gₚ.toSubgroup))))).obj
            (fixedRepTop A V)
        = (Action.res (TopModuleCat k)
          ((QuotientGroup.mk' (V : Subgroup G)).comp Gₚ.toSubgroup.subtype)).obj
            (fixedRepTop A V) :=
    congrArg (fun ψ => (Action.res (TopModuleCat k) ψ).obj (fixedRepTop A V)) hgrp
  refine (conj_eqToHom_iff_heq _ _ hobj rfl).mp ?_
  simp only [eqToHom_refl, Category.comp_id]
  apply Action.hom_ext
  simp only [Action.comp_hom]
  apply ConcreteCategory.ext
  apply ContinuousLinearMap.ext
  intro x
  rfl

end Transport

section QSideGroupSquare

variable (A : Rep.{u} k G) (Gₚ : ClosedSubgroup G)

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
      ∈ layerImage Gₚ.toSubgroup V := hz ▸ z.2
  have hzeq : z = ⟨QuotientGroup.mk (h : G), hmem⟩ := Subtype.ext hz
  have hsymm : (mixedTargetGroupContEquiv Gₚ V).symm (QuotientGroup.mk h)
      = (⟨QuotientGroup.mk (h : G), hmem⟩ : layerImage Gₚ.toSubgroup V) := by
    apply Subtype.ext
    exact DFunLike.congr_fun (layerImage_subtype_comp_symm Gₚ V) (QuotientGroup.mk h)
  rw [hzeq, ← hsymm, ContinuousMulEquiv.apply_symm_apply]

/-- **Concrete group square** (`foundations:res-sylow`, deliverable 1). For open
normal `V ≤ U`, the layer-image transition `mixedLayerProj A Gₚ h` and the
`↥Gₚ`-quotient transition `quotQuotMap (subgroupOf_mono Gₚ h) : Q_V →* Q_U`
intertwine the layer-quotient isos `φ_W = mixedTargetGroupContEquiv Gₚ W`:
`φ_U ∘ mixedLayerProj = quotQuotMap ∘ φ_V`.  Reduces to the element computation
`[↑h] ↦ [h]` on quotient classes via `mixedTargetGroupContEquiv_apply` and
`mixedLayerProj_coe`.  This is the `hsq` instance consumed by the reusable
transport lemma (child -1-1-1) and by Sq1 (-1-2). -/
-- blueprint.tex foundations:res-sylow (concrete group square:
-- φ_U ∘ mixedLayerProj = quotQuotMap ∘ φ_V)
theorem mixedTargetGroupContEquiv_comp_mixedLayerProj
    {V U : OpenNormalSubgroup G} (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    haveI : ((V : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := V.isNormal'.subgroupOf _
    haveI : ((U : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := U.isNormal'.subgroupOf _
    (mixedTargetGroupContEquiv Gₚ U).toMulEquiv.toMonoidHom.comp (mixedLayerProj A Gₚ h)
      = (quotQuotMap (Subgroup.subgroupOf_mono Gₚ.toSubgroup h)).comp
          (mixedTargetGroupContEquiv Gₚ V).toMulEquiv.toMonoidHom := by
  haveI : ((V : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := V.isNormal'.subgroupOf _
  haveI : ((U : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := U.isNormal'.subgroupOf _
  refine MonoidHom.ext fun x => ?_
  -- Represent `x = ⟨[↑a], _⟩` with `a := ⟨g, hg⟩ : ↥Gₚ`.
  obtain ⟨y, hy⟩ := x
  rw [layerImage, Subgroup.mem_map] at hy
  obtain ⟨g, hg, rfl⟩ := hy
  set a : ↥Gₚ.toSubgroup := ⟨g, hg⟩ with ha
  have e1 : (mixedTargetGroupContEquiv Gₚ U).toMulEquiv.toMonoidHom
        (mixedLayerProj A Gₚ h ⟨QuotientGroup.mk' (V : Subgroup G) g, hy⟩)
      = QuotientGroup.mk a :=
    mixedTargetGroupContEquiv_apply Gₚ U a _ (by rw [mixedLayerProj_coe]; rfl)
  have e2 : (mixedTargetGroupContEquiv Gₚ V).toMulEquiv.toMonoidHom
        ⟨QuotientGroup.mk' (V : Subgroup G) g, hy⟩
      = QuotientGroup.mk a :=
    mixedTargetGroupContEquiv_apply Gₚ V a _ rfl
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, e1, e2]
  -- RHS: `quotQuotMap [a] = [a]`.
  rfl

-- `respectTransparency false`: heavy `Action`/`res` defeq elaboration of the
-- transported coefficient inclusion; relaxed transparency keeps it within the
-- default heartbeat budget (measured: 7038 heartbeats; mirrors `mixedCoeffInfl`).
set_option backward.isDefEq.respectTransparency false in
/-- **Q-side coefficient inclusion** (`foundations:res-sylow`, deliverable 2), the
analogue of `mixedCoeffInfl` (`MixedLayerRes.lean`) transported to the Q-side via
the layer-quotient isos `φ_W = mixedTargetGroupContEquiv Gₚ W`.  A morphism in
`Action (TopModuleCat k) Q_V` (`Q_W = ↥Gₚ ⧸ (W).subgroupOf Gₚ`) from the pullback
of `φ_U⁻¹ A^U` along `quotQuotMap` to `φ_V⁻¹ A^V`.  Its underlying map is the same
fixed-submodule inclusion `Submodule.inclusion (invariants_comp_subtype_mono h)`
as `mixedCoeffInfl` (`Action.res` along a homeo does not change the underlying
module).  Equivariance w.r.t. `quotQuotMap` on `Q` reduces, via the concrete group
square `mixedTargetGroupContEquiv_comp_mixedLayerProj`, to the equivariance of
`mixedCoeffInfl` w.r.t. `mixedLayerProj` (layer-side element `φ_V.symm g`). -/
-- blueprint.tex foundations:res-sylow (Q-side coefficient inclusion `A^U ↪ A^V`)
noncomputable def mixedCoeffInflQ {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    haveI : ((V : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := V.isNormal'.subgroupOf _
    haveI : ((U : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := U.isNormal'.subgroupOf _
    (Action.res (TopModuleCat k)
          (quotQuotMap (Subgroup.subgroupOf_mono Gₚ.toSubgroup h))).obj
        ((Action.res (TopModuleCat k)
            (mixedTargetGroupContEquiv Gₚ U).symm.toMulEquiv.toMonoidHom).obj
          (discreteModel (Rep.res (layerImage Gₚ.toSubgroup U).subtype
            (fixedRep A (U : Subgroup G))))) ⟶
      (Action.res (TopModuleCat k)
          (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom).obj
        (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
          (fixedRep A (V : Subgroup G)))) := by
  haveI : ((V : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := V.isNormal'.subgroupOf _
  haveI : ((U : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := U.isNormal'.subgroupOf _
  exact
  { hom :=
      letI : TopologicalSpace (fixedRep A (U : Subgroup G)) := ⊥
      letI : TopologicalSpace (fixedRep A (V : Subgroup G)) := ⊥
      haveI : DiscreteTopology (fixedRep A (U : Subgroup G)) := ⟨rfl⟩
      haveI : DiscreteTopology (fixedRep A (V : Subgroup G)) := ⟨rfl⟩
      haveI : ContinuousAdd (fixedRep A (U : Subgroup G)) := ⟨continuous_of_discreteTopology⟩
      haveI : ContinuousSMul k (fixedRep A (U : Subgroup G)) := ⟨continuous_of_discreteTopology⟩
      haveI : ContinuousAdd (fixedRep A (V : Subgroup G)) := ⟨continuous_of_discreteTopology⟩
      haveI : ContinuousSMul k (fixedRep A (V : Subgroup G)) := ⟨continuous_of_discreteTopology⟩
      TopModuleCat.ofHom
      { toLinearMap := Submodule.inclusion (invariants_comp_subtype_mono (A := A) h)
        cont := continuous_of_discreteTopology }
    comm := fun g => by
      apply ConcreteCategory.ext
      apply ContinuousLinearMap.ext
      intro x
      induction g using QuotientGroup.induction_on with
      | _ a => rfl }

/-- **Q-side transported inflation map `M`** (`foundations:res-sylow`,
deliverable 3), the self-standing Q-side analogue of `mixedLayerInflationMap`
(`MixedLayerRes.lean`) / `continuousInflationMap` (`Inflation.lean`).  For
`V ≤ U` (both open normal in `G`) it is the map

`Hⁿ_cont(Q_U, φ_U⁻¹ A^U) ⟶ Hⁿ_cont(Q_V, φ_V⁻¹ A^V)`

with `Q_W = ↥Gₚ ⧸ (W).subgroupOf Gₚ` and `φ_W = mixedTargetGroupContEquiv Gₚ W`,
built as `homologyFunctor.map` of the **independent** Q-side group-pullback
`continuousGroupPullbackCochains` along the quotient transition
`quotQuotMap (subgroupOf_mono Gₚ h) : Q_V →* Q_U` composed with the Q-side
coefficient inclusion `mixedCoeffInflQ` (deliverable 2).  `Q_V` is discrete
(quotient of the profinite `↥Gₚ` by the open subgroup `(V).subgroupOf Gₚ`), so
`continuous_of_discreteTopology` supplies continuity of `quotQuotMap`.

Crucially this is **not** `T_U.inv ≫ mixedLayerInflationMap ≫ T_V.hom`; it is
assembled directly from Q-side cochains, so the downstream square `Sq1` is a
genuine (non-tautological) comparison. -/
-- blueprint.tex foundations:res-sylow (Q-side transported inflation map `M`)
noncomputable def mixedLayerInflationMapQ (n : ℕ) {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    haveI : ((U : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := U.isNormal'.subgroupOf _
    haveI : ((V : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := V.isNormal'.subgroupOf _
    (continuousCohomology k (↥Gₚ.toSubgroup ⧸ ((U : Subgroup G).subgroupOf Gₚ.toSubgroup)) n).obj
        ((Action.res (TopModuleCat k)
            (mixedTargetGroupContEquiv Gₚ U).symm.toMulEquiv.toMonoidHom).obj
          (discreteModel (Rep.res (layerImage Gₚ.toSubgroup U).subtype
            (fixedRep A (U : Subgroup G))))) ⟶
      (continuousCohomology k (↥Gₚ.toSubgroup ⧸ ((V : Subgroup G).subgroupOf Gₚ.toSubgroup)) n).obj
        ((Action.res (TopModuleCat k)
            (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom).obj
          (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
            (fixedRep A (V : Subgroup G))))) := by
  haveI : ((U : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := U.isNormal'.subgroupOf _
  haveI : ((V : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := V.isNormal'.subgroupOf _
  haveI : DiscreteTopology (↥Gₚ.toSubgroup ⧸ ((V : Subgroup G).subgroupOf Gₚ.toSubgroup)) :=
    QuotientGroup.discreteTopology_iff.mpr (restrictionONS Gₚ.toSubgroup V).isOpen'
  exact
    (HomologicalComplex.homologyFunctor (TopModuleCat k) (ComplexShape.up ℕ) n).map
      (continuousGroupPullbackCochains (quotQuotMap (Subgroup.subgroupOf_mono Gₚ.toSubgroup h))
          continuous_of_discreteTopology
          ((Action.res (TopModuleCat k)
              (mixedTargetGroupContEquiv Gₚ U).symm.toMulEquiv.toMonoidHom).obj
            (discreteModel (Rep.res (layerImage Gₚ.toSubgroup U).subtype
              (fixedRep A (U : Subgroup G))))) ≫
        (homogeneousCochains k (↥Gₚ.toSubgroup ⧸ ((V : Subgroup G).subgroupOf Gₚ.toSubgroup))).map
          (mixedCoeffInflQ A Gₚ h))

-- maxHeartbeats: measured this defeq check needs (200000, 400000] heartbeats,
-- driven by a `whnf` on the transport-iso -> group-pullback bridge that merges
-- four continuous-cohomology cochain composites (not covered by the transport
-- API, which packages the seam-δ/degree-cast patterns, not this group-pullback
-- bridge merge). 400000 sits just above the deterministic threshold.
set_option maxHeartbeats 400000 in
-- `respectTransparency false`: needed so the two transport `.hom` factors and both
-- group-pullback inflation maps unify (mirrors `mixedLayerRes_comp_mixedTargetLeg`).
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
independently from Q-side cochains, `mixedLayerInflationMapQ`). Proved exactly as
`mixedLayerRes_comp_mixedTargetLeg`: both transport `.hom` factors are unfolded to
group-pullbacks along `φ⁻¹` via the bridge
`continuousCohomologyHomogeneousCochainsPull_hom_app`, the two inflation maps are
`homologyFunctor.map` of group-pullback cochains, and everything collapses under
`Functor.map_comp` to a single `homologyFunctor.map` on each side.  The residual
pure-cochain group-square merge — three LHS group-pullbacks (`mixedLayerProj`,
`φ_V⁻¹`) versus the RHS (`φ_U⁻¹`, `quotQuotMap`), closed by the group-side
naturality lemma `continuousCohomologyHomogeneousCochainsPull_square` applied to
the concrete group square `mixedTargetGroupContEquiv_comp_mixedLayerProj` plus the
coefficient compatibility of `mixedCoeffInfl` with `mixedCoeffInflQ` — is deferred
to its own cochain-level proof task. -/
-- blueprint.tex foundations:res-sylow (Sq1: group-transport intertwining)
theorem mixedLayerInflationMap_comp_mixedTargetGroupTransport (n : ℕ)
    {V U : OpenNormalSubgroup G} (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    mixedLayerInflationMap A Gₚ n h ≫
        (mixedTargetGroupTransport Gₚ n V
          (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
            (fixedRep A (V : Subgroup G))))).hom
      = (mixedTargetGroupTransport Gₚ n U
          (discreteModel (Rep.res (layerImage Gₚ.toSubgroup U).subtype
            (fixedRep A (U : Subgroup G))))).hom ≫
        mixedLayerInflationMapQ A Gₚ n h := by
  haveI : ((V : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := V.isNormal'.subgroupOf _
  haveI : ((U : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := U.isNormal'.subgroupOf _
  -- Two-factor form of each transport `.hom` (coefficient round-trip glue, then the
  -- group-transport natural iso), keeping the coefficient iso folded.
  have htransV : (mixedTargetGroupTransport Gₚ n V
        (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
          (fixedRep A (V : Subgroup G))))).hom
      = (continuousCohomology k (layerImage Gₚ.toSubgroup V) n).map
            (mixedTargetTransportCoeffIso A Gₚ V).hom
          ≫ ((continuousCohomologyResNatIso (mixedTargetGroupContEquiv Gₚ V) n).app
              ((Action.res (TopModuleCat k)
                  (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom).obj
                (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
                  (fixedRep A (V : Subgroup G)))))).hom := rfl
  have htransU : (mixedTargetGroupTransport Gₚ n U
        (discreteModel (Rep.res (layerImage Gₚ.toSubgroup U).subtype
          (fixedRep A (U : Subgroup G))))).hom
      = (continuousCohomology k (layerImage Gₚ.toSubgroup U) n).map
            (mixedTargetTransportCoeffIso A Gₚ U).hom
          ≫ ((continuousCohomologyResNatIso (mixedTargetGroupContEquiv Gₚ U) n).app
              ((Action.res (TopModuleCat k)
                  (mixedTargetGroupContEquiv Gₚ U).symm.toMulEquiv.toMonoidHom).obj
                (discreteModel (Rep.res (layerImage Gₚ.toSubgroup U).subtype
                  (fixedRep A (U : Subgroup G)))))).hom := rfl
  rw [mixedLayerInflationMap, mixedLayerInflationMapQ, htransV, htransU]
  simp only [Iso.app_hom, continuousCohomologyResNatIso, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, continuousCohomologyHomogeneousCochainsPull_hom_app,
    continuousCohomology, Functor.comp_map, ← Functor.map_comp]
  -- Homology-functor descent complete: reduce to the residual pure-cochain
  -- group-square merge (deferred).
  congr 1
  -- Residual pure-cochain group-square merge: two LHS group-pullbacks
  -- (`mixedLayerProj`, then `φ_V⁻¹`) versus two RHS group-pullbacks (`φ_U⁻¹`, then
  -- `quotQuotMap`), with coefficient inclusions interspersed. Mirrors
  -- `mixedLayerRes_comp_mixedTargetLeg_key` / `continuousCohomologyHomogeneousCochainsPull_square`.
  -- The group square `φ_U ∘ mixedLayerProj = quotQuotMap ∘ φ_V`, transported to the
  -- inverse homs, reconciles the two merged composite group homs; the coefficient
  -- composites agree by `HEq` (both underlying maps `A^U ↪ A^V`).
  haveI : DiscreteTopology (↥Gₚ.toSubgroup ⧸ ((V : Subgroup G).subgroupOf Gₚ.toSubgroup)) :=
    QuotientGroup.discreteTopology_iff.mpr (restrictionONS Gₚ.toSubgroup V).isOpen'
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc,
    ← continuousGroupPullbackCochains_naturality_assoc,
    ← Functor.map_comp,
    ← continuousGroupPullbackCochains_naturality_assoc,
    ← Functor.map_comp_assoc,
    ← continuousGroupPullbackCochains_naturality_assoc,
    ← Functor.map_comp]
  rw [← Category.assoc, ← continuousGroupPullbackCochains_comp_assoc,
    ← Category.assoc, ← continuousGroupPullbackCochains_comp_assoc]
  -- The two composite group homs `mixedLayerProj ∘ φ_V⁻¹` and `φ_U⁻¹ ∘ quotQuotMap`
  -- agree via the concrete group square transported to the inverse homs.
  have hsq := mixedTargetGroupContEquiv_comp_mixedLayerProj A Gₚ h
  have hUinv : ((mixedTargetGroupContEquiv Gₚ U).symm.toMulEquiv.toMonoidHom).comp
        (mixedTargetGroupContEquiv Gₚ U).toMulEquiv.toMonoidHom = MonoidHom.id _ :=
    MonoidHom.ext fun x => (mixedTargetGroupContEquiv Gₚ U).symm_apply_apply x
  have hVinv : ((mixedTargetGroupContEquiv Gₚ V).toMulEquiv.toMonoidHom).comp
        (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom = MonoidHom.id _ :=
    MonoidHom.ext fun y => (mixedTargetGroupContEquiv Gₚ V).apply_symm_apply y
  have e' : (mixedLayerProj A Gₚ h).comp
        (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom
      = ((mixedTargetGroupContEquiv Gₚ U).symm.toMulEquiv.toMonoidHom).comp
          (quotQuotMap (Subgroup.subgroupOf_mono Gₚ.toSubgroup h)) := by
    calc (mixedLayerProj A Gₚ h).comp
            (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom
        = (((mixedTargetGroupContEquiv Gₚ U).symm.toMulEquiv.toMonoidHom).comp
            ((mixedTargetGroupContEquiv Gₚ U).toMulEquiv.toMonoidHom.comp
              (mixedLayerProj A Gₚ h))).comp
            (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom := by
          rw [← MonoidHom.comp_assoc, hUinv, MonoidHom.id_comp]
      _ = (((mixedTargetGroupContEquiv Gₚ U).symm.toMulEquiv.toMonoidHom).comp
            ((quotQuotMap (Subgroup.subgroupOf_mono Gₚ.toSubgroup h)).comp
              (mixedTargetGroupContEquiv Gₚ V).toMulEquiv.toMonoidHom)).comp
            (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom := by
          rw [hsq]
      _ = ((mixedTargetGroupContEquiv Gₚ U).symm.toMulEquiv.toMonoidHom).comp
            (quotQuotMap (Subgroup.subgroupOf_mono Gₚ.toSubgroup h)) := by
          rw [MonoidHom.comp_assoc, MonoidHom.comp_assoc, hVinv, MonoidHom.comp_id]
  refine cgpc_congr _ _ e' _ _ ?_
  -- The coefficient composites agree up to the group-hom reindexing (`e'`); both
  -- underlying maps are the fixed-submodule inclusion `A^U ↪ A^V`.
  refine (conj_eqToHom_iff_heq _ _
    (congrArg (fun ψ => (Action.res (TopModuleCat k) ψ).obj
      (discreteModel (Rep.res (layerImage Gₚ.toSubgroup U).subtype
        (fixedRep A (U : Subgroup G))))) e') rfl).mp ?_
  simp only [eqToHom_refl, Category.comp_id]
  apply Action.hom_ext
  simp only [Action.comp_hom, Action.res_map_hom, action_eqToHom_hom, eqToHom_map, eqToHom_refl]
  apply ConcreteCategory.ext
  apply ContinuousLinearMap.ext
  intro x
  rfl

-- `respectTransparency false`: heavy `Action`/`res` defeq elaboration of the
-- transported coefficient inclusions merged through the group-pullback engine;
-- relaxed transparency keeps it within the default heartbeat budget (measured:
-- 17455 heartbeats; mirrors `mixedInflationMap_comp_mixedLayerRes`).
set_option backward.isDefEq.respectTransparency false in
/-- **Sq2: coefficient-inclusion half of the mixed target front square**
(`foundations:res-sylow`).  The Q-side transported inflation map
`M = mixedLayerInflationMapQ` followed by the coefficient-cohomology map
`mixedTargetCoeffCohMap` (factor (a)) over `Q_V` agrees with `mixedTargetCoeffCohMap`
over `Q_U` followed by the ordinary continuous inflation `continuousInflationMap`
for the closed subgroup `Gₚ` with coefficient `res A`.  Both routes live over the
`↥Gₚ` quotients `Q_W = ↥Gₚ ⧸ (W).subgroupOf Gₚ`; the group homs on both routes are
literally the same `quotQuotMap (subgroupOf_mono Gₚ h)`, so — unlike
`mixedTargetCoeffRes_res_heq` — no group reconciliation is needed.  The proof
reduces (as in `mixedInflationMap_comp_mixedLayerRes`, `MixedLayerRes.lean`) through
`continuousGroupPullbackCochains_naturality` to the element-level coefficient
identity `mixedCoeffInflQ ≫ mixedTargetCoeffIncl V = (res qq).map (mixedTargetCoeffIncl U)
≫ coeffInfl (res A)` (both underlying maps the submodule inclusion `A^U ↪ A`,
so `rfl`). -/
-- blueprint.tex foundations:res-sylow (Sq2: coefficient-inclusion half of the front square)
theorem mixedLayerInflationMapQ_comp_mixedTargetCoeffCohMap (n : ℕ)
    {V U : OpenNormalSubgroup G} (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    mixedLayerInflationMapQ A Gₚ n h ≫ mixedTargetCoeffCohMap A Gₚ V n
      = mixedTargetCoeffCohMap A Gₚ U n ≫
        continuousInflationMap (Rep.res Gₚ.toSubgroup.subtype A) n
          (V := restrictionONS Gₚ.toSubgroup V) (U := restrictionONS Gₚ.toSubgroup U)
          (Subgroup.subgroupOf_mono Gₚ.toSubgroup h) := by
  haveI : ((U : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := U.isNormal'.subgroupOf _
  haveI : ((V : Subgroup G).subgroupOf Gₚ.toSubgroup).Normal := V.isNormal'.subgroupOf _
  haveI : DiscreteTopology (↥Gₚ.toSubgroup ⧸ ((V : Subgroup G).subgroupOf Gₚ.toSubgroup)) :=
    QuotientGroup.discreteTopology_iff.mpr (restrictionONS Gₚ.toSubgroup V).isOpen'
  -- The element-level coefficient identity over `Q_V` (same group hom on both routes,
  -- so a genuine equality, not `HEq`).  Both underlying maps are `A^U ↪ A`.
  have coeff_eq :
      mixedCoeffInflQ A Gₚ h ≫ mixedTargetCoeffIncl A Gₚ V
        = (Action.res (TopModuleCat k)
              (quotQuotMap (Subgroup.subgroupOf_mono Gₚ.toSubgroup h))).map
            (mixedTargetCoeffIncl A Gₚ U) ≫
          coeffInfl (Rep.res Gₚ.toSubgroup.subtype A)
            (V := restrictionONS Gₚ.toSubgroup V) (U := restrictionONS Gₚ.toSubgroup U)
            (Subgroup.subgroupOf_mono Gₚ.toSubgroup h) := by
    apply Action.hom_ext
    simp only [Action.comp_hom, Action.res_map_hom]
    apply ConcreteCategory.ext
    apply ContinuousLinearMap.ext
    intro x
    rfl
  -- Reduce all three factors to `homologyFunctor.map` of cochain composites.
  rw [mixedLayerInflationMapQ, mixedTargetCoeffCohMap, mixedTargetCoeffCohMap,
    continuousInflationMap]
  simp only [continuousCohomology, Functor.comp_map]
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  -- Cochain-level naturality square.
  rw [Category.assoc, ← Functor.map_comp, coeff_eq, Functor.map_comp, ← Category.assoc,
    continuousGroupPullbackCochains_naturality, Category.assoc]
  -- The residual difference is only the quotient index `(V).subgroupOf Gₚ` vs
  -- `restrictionONS Gₚ V` on the `coeffInfl` factor, closed by `restrictionONS_toSubgroup`.
  rfl

end QSideGroupSquare

section MixedTargetCoconeAssembly

variable (A : Rep.{u} k G) (Gₚ : ClosedSubgroup G) (n : ℕ)

open CategoryTheory.Limits

-- BUMP (A.1): `@[reassoc]` normalises its generated lemma with `Category.assoc`, which no
-- longer fires across the `discreteModel`/`Action.res` carrier seam (only `default`-defeq)
-- under Lean's new `backward.isDefEq.respectTransparency` default; without the option the
-- `_assoc` lemma is left un-reassociated and `mixedTargetCocone` cannot use it.
set_option backward.isDefEq.respectTransparency false in
/-- **Front-half naturality square of the mixed target leg** (`foundations:res-sylow`).
For open normal `V ≤ U`, the composite of factors (b)+(a) — the group-transport iso
`mixedTargetGroupTransport` followed by the coefficient-cohomology map
`mixedTargetCoeffCohMap` — intertwines the layer-image inflation transition
`mixedLayerInflationMap` (on the `GₚV/V`-side) with the ordinary continuous
inflation `continuousInflationMap` for the closed subgroup `Gₚ` with coefficient
`res A` (on the `Gₚ/(Gₚ∩V)`-side).  This is the transport/coefficient half of the
cocone-naturality; gluing it with `continuousInflationMap_comp_continuousInf` for
`Rep.res Gₚ.subtype A` (the naturality of `finiteLayerCocone (res A) n`) discharges
the full `mixedTargetCocone` naturality. Deferred to its own proof task. -/
-- blueprint.tex foundations:res-sylow (transport/coefficient half of the mixed leg naturality)
@[reassoc]
theorem mixedLayerInflationMap_comp_mixedTargetFront (A : Rep.{u} k G) (Gₚ : ClosedSubgroup G)
    (n : ℕ) {V U : OpenNormalSubgroup G} (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    mixedLayerInflationMap A Gₚ n h ≫
        ((mixedTargetGroupTransport Gₚ n V
              (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
                (fixedRep A (V : Subgroup G))))).hom ≫
          mixedTargetCoeffCohMap A Gₚ V n)
      = ((mixedTargetGroupTransport Gₚ n U
              (discreteModel (Rep.res (layerImage Gₚ.toSubgroup U).subtype
                (fixedRep A (U : Subgroup G))))).hom ≫
          mixedTargetCoeffCohMap A Gₚ U n) ≫
        continuousInflationMap (Rep.res Gₚ.toSubgroup.subtype A) n
          (V := restrictionONS Gₚ.toSubgroup V) (U := restrictionONS Gₚ.toSubgroup U)
          (Subgroup.subgroupOf_mono Gₚ.toSubgroup h) := by
  -- Pure associativity glue of the two group/coefficient sub-squares:
  --   Sq1 (`mixedLayerInflationMap_comp_mixedTargetGroupTransport`) rewrites
  --       `infl ≫ T_V = T_U ≫ M`, and
  --   Sq2 (`mixedLayerInflationMapQ_comp_mixedTargetCoeffCohMap`) rewrites
  --       `M ≫ coeffCoh_V = coeffCoh_U ≫ continuousInflationMap`.
  -- transparency relaxed inside the proof only (keeping the
  -- `@[reassoc]`-generated lemma in its default normal form): the associativity
  -- `rw` motive manipulates continuous-cohomology objects whose ↑Gₚ-quotient
  -- indices agree only up to `restrictionONS_toSubgroup` (measured: 6969
  -- heartbeats for the whole lemma, under the 200000 default).
  set_option backward.isDefEq.respectTransparency false in
  rw [← Category.assoc, mixedLayerInflationMap_comp_mixedTargetGroupTransport,
    Category.assoc, mixedLayerInflationMapQ_comp_mixedTargetCoeffCohMap]
  exact (Category.assoc _ _ _).symm

-- blueprint.tex foundations:res-sylow (~lines 1278-1320): the cocone over the mixed
-- target inflation system `mixedLayerTargetSystem` with apex Hⁿ_cont(Gₚ, A).
set_option backward.isDefEq.respectTransparency false in
-- transparency relaxed: the cocone-naturality `rw` of the tail
-- `continuousInflationMap_comp_continuousInf` glues two continuous-cohomology
-- objects whose layer quotients agree only up to `restrictionONS_toSubgroup`
-- (`↥Gₚ ⧸ (V).subgroupOf Gₚ` vs `↥Gₚ ⧸ (restrictionONS Gₚ V)`), so the motive
-- typechecks only under relaxed transparency (measured: 12144 heartbeats, under
-- the 200000 default).
-- BUMP (A.1): the cocone legs meet at `discreteModel`/`Action.res` carriers that are only
-- `default`-defeq; the `_assoc`/`Category.assoc` rewrites in `naturality` no longer unify
-- across them (Lean's `backward.isDefEq.respectTransparency` now defaults to `true`).
set_option backward.isDefEq.respectTransparency false in
/-- The **mixed target inflation cocone** over `mixedLayerTargetSystem A Gₚ n` with
apex the continuous cohomology `Hⁿ_cont(Gₚ, res A)` and structure maps the per-layer
mixed target legs `mixedTargetLeg`. Layer-image analogue of `finiteLayerCocone`
(`FiniteLayerCocone.lean`): the transition `(mixedLayerTargetSystem A Gₚ n).map f`
is `mixedLayerInflationMap A Gₚ n` and cocone compatibility is the layer-image
analogue of `continuousInflationMap_comp_continuousInf`. The naturality is
separable and deferred to child `foundations:...-1-2-1-2-1`. -/
noncomputable def mixedTargetCocone :
    Cocone (mixedLayerTargetSystem A Gₚ n) where
  pt := (continuousCohomology k Gₚ.toSubgroup n).obj
    (discreteModel (Rep.res Gₚ.toSubgroup.subtype A))
  ι :=
    { app := fun V => mixedTargetLeg A Gₚ n V.unop
      naturality := fun U V f => by
        have h : (V.unop : Subgroup G) ≤ U.unop := fun _ hx => (leOfHom f.unop) hx
        change mixedLayerInflationMap A Gₚ n h ≫ mixedTargetLeg A Gₚ n V.unop
          = mixedTargetLeg A Gₚ n U.unop ≫ 𝟙 _
        rw [Category.comp_id, mixedTargetLeg, mixedTargetLeg,
          mixedLayerInflationMap_comp_mixedTargetFront_assoc A Gₚ n h,
          -- BUMP: the `_assoc` lemma already delivers the right-associated form.
          continuousInflationMap_comp_continuousInf (Rep.res Gₚ.toSubgroup.subtype A) n
            (V := restrictionONS Gₚ.toSubgroup V.unop) (U := restrictionONS Gₚ.toSubgroup U.unop)
            (Subgroup.subgroupOf_mono Gₚ.toSubgroup h)]
      }

@[simp]
theorem mixedTargetCocone_pt :
    (mixedTargetCocone A Gₚ n).pt = (continuousCohomology k Gₚ.toSubgroup n).obj
      (discreteModel (Rep.res Gₚ.toSubgroup.subtype A)) := rfl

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
`(restrictionIndexFunctor Gₚ).obj (op V) = op (restrictionONS Gₚ V)` and
`(restrictionONS Gₚ V : Subgroup ↥Gₚ) = V.subgroupOf Gₚ`), and its leg is the
continuous inflation `continuousInf` = factor (c). Composing this comparison with
the H-side cocone leg reproduces `mixedTargetLeg` (see
`mixedTargetLeg_eq_comparison_comp_hSideLeg`).

Naturality (the layer-image analogue of the mixed-restriction naturality squares
of `MixedLayerRes.lean`) is a genuinely separable square and is deferred to child
`foundations-13-3-4-2-1-3-1-2-3-4-1-2-2-1-1`. -/
noncomputable def mixedTargetComparison :
    mixedLayerTargetSystem A Gₚ n ⟶
      restrictionIndexFunctor Gₚ.toSubgroup ⋙
        finiteLayerSystemCont (Rep.res Gₚ.toSubgroup.subtype A) n where
  app V :=
    (mixedTargetGroupTransport Gₚ n V.unop
          (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V.unop).subtype
            (fixedRep A (V.unop : Subgroup G))))).hom ≫
      mixedTargetCoeffCohMap A Gₚ V.unop n
  naturality {U V} f := by
    -- blueprint.tex foundations:res-sylow: the layer-image (b)∘(a) naturality square.
    -- The LHS transition `(mixedLayerTargetSystem).map f` is `mixedLayerInflationMap`
    -- and the RHS transition `(restrictionIndexFunctor ⋙ finiteLayerSystemCont).map f`
    -- is the reindexed `continuousInflationMap` for `Rep.res Gₚ.subtype A`; the square
    -- is exactly the front-half lemma `mixedLayerInflationMap_comp_mixedTargetFront`.
    have h : (V.unop : Subgroup G) ≤ U.unop := fun _ hx => (leOfHom f.unop) hx
    exact mixedLayerInflationMap_comp_mixedTargetFront A Gₚ n h

@[simp]
theorem mixedTargetComparison_app (V : (OpenNormalSubgroup G)ᵒᵖ) :
    (mixedTargetComparison A Gₚ n).app V =
      (mixedTargetGroupTransport Gₚ n V.unop
          (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V.unop).subtype
            (fixedRep A (V.unop : Subgroup G))))).hom ≫
        mixedTargetCoeffCohMap A Gₚ V.unop n := rfl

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

/-- **Cocone factorisation** (`foundations:res-sylow`): the mixed target cocone is
the precomposition of the H-side reindexed whisker cocone by the comparison
natural transformation. Both cocones live over `mixedLayerTargetSystem A Gₚ n`
with the same apex `Hⁿ_cont(Gₚ, res A)`; the leg identity is
`mixedTargetLeg_eq_comparison_comp_hSideLeg`. This is what lets the eventual
`IsColimit` glue transport the H-side colimit (child …-2-2-3). -/
-- blueprint.tex foundations:res-sylow (mixed cocone = Cocone.precompose comparison (H-side cocone))
theorem mixedTargetCocone_eq_precompose :
    mixedTargetCocone A Gₚ n
      = (Cocone.precompose (mixedTargetComparison A Gₚ n)).obj
          ((finiteLayerCocone (Rep.res Gₚ.toSubgroup.subtype A) n).whisker
            (restrictionIndexFunctor Gₚ.toSubgroup)) := by
  refine congrArg (Cocone.mk
    ((continuousCohomology k Gₚ.toSubgroup n).obj
      (discreteModel (Rep.res Gₚ.toSubgroup.subtype A)))) ?_
  refine NatTrans.ext (funext fun V => ?_)
  exact mixedTargetLeg_eq_comparison_comp_hSideLeg A Gₚ n V.unop

-- blueprint.tex foundations:res-sylow (~lines 1278-1320): the mixed target inflation
-- system `{Hⁿ_cont(GₚV/V, A^V)}_V` is a filtered colimit whose apex is
-- `Hⁿ_cont(Gₚ, A)`. Target analogue of `isColimit_whisker_finiteLayerCocone`
-- (`HSideColimit.lean`) but for the MIXED (`A^V`, not `A^{Gₚ∩V}`) coefficients:
-- the non-injective coefficient change `A^V ↪ A^{Gₚ∩V}` becomes an iso in the
-- limit (`colim_V A^V = A = colim_V A^{Gₚ∩V}` for the discrete module `A`, and
-- `⋂_V GₚV = Gₚ` for the closed subgroup `Gₚ`). The proof is deferred through
-- Lean to its covering children: the comparison natural transformation to the
-- H-side reindexed system and the iso-on-colimits crux.
-- **The mixed target inflation cocone is a colimit** (`foundations:res-sylow`):
-- `isColimit_mixedTargetCocone` is stated and proved DOWNSTREAM in
-- `MixedTargetColimitReflect.lean`, where the iso-on-colimits witness
-- `isColimit_precompose_mixedTargetComparison` (which requires the layer-transport
-- colimit-iso machinery imported there) is available. It concludes by rewriting
-- along `mixedTargetCocone_eq_precompose` (above) and applying that witness.

end MixedTargetCoconeAssembly

section MixedResPackaged

variable (A : Rep.{u} k G) (Gₚ : ClosedSubgroup G) (n : ℕ)

open CategoryTheory.Limits

set_option maxHeartbeats 600000 in
-- maxHeartbeats: measured this cochain-level naturality merge needs 431275
-- heartbeats (> 400000), driven by a `whnf` collapsing three adjacent
-- `continuousGroupPullbackCochains` into one along a composite group hom over the
-- nested `Action.res` coefficient objects. This group-pullback merge is not one of
-- the seam-δ/degree-cast patterns packaged by the transport API, so it cannot be
-- routed through it; 600000 leaves ~39% margin above the deterministic threshold.
set_option backward.isDefEq.respectTransparency false in
-- blueprint.tex foundations:res-sylow (cochain-level naturality merge for the mixed
-- A^V restriction square). Isolated in its own lemma (own heartbeat budget); the
-- `respectTransparency false` is needed so the group-pullback `comp` merges unify
-- the nested `Action.res` coefficient objects (defeq via `Action.resComp`), per the
-- reference strategy of `continuousLayerRes_comp_continuousInf` (extended with one
-- extra group-pullback factor on the LHS). Consumed by `mixedLayerRes_comp_mixedTargetLeg`
-- after its `congr 1`.
/-- **Cochain-level naturality merge for the mixed (A^V) restriction square**
(`foundations:res-sylow`). The residual pure-cochain equality after the
homology-functor descent and the transport-iso -> group-pullback bridge inside
`mixedLayerRes_comp_mixedTargetLeg`: three LHS group-pullbacks along
`(layerImage Gₚ V).subtype`, `φ⁻¹` and `mk'(V∩Gₚ)` versus two RHS group-pullbacks
along `mk' V` and `Gₚ.subtype`. Proved exactly as
`continuousLayerRes_comp_continuousInf` (`ContinuousRestriction.lean`): merge the
coefficient maps in each gap (`← Functor.map_comp`), push each past the following
pullback (`continuousGroupPullbackCochains_naturality`), collapse adjacent
pullbacks (`continuousGroupPullbackCochains_comp`) into a single pullback along the
composite group hom, and close with `cgpc_congr` fed the group-hom reconciliation
`layerImage_subtype_comp_symm`/`restrictionQuotientMap_comp_mk'` and the
coefficient coherence `mixedTargetCoeffRes_res_heq`. -/
lemma mixedLayerRes_comp_mixedTargetLeg_key (V : OpenNormalSubgroup G)
    [hVN : (V : Subgroup G).Normal]
    (h1 : Continuous ⇑(layerImage Gₚ.toSubgroup V).subtype)
    (h2 : Continuous ⇑(mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom)
    (h3 : Continuous ⇑(QuotientGroup.mk'
        ((V : Subgroup G).subgroupOf Gₚ.toSubgroup)))
    (h4 : Continuous ⇑(QuotientGroup.mk' (V : Subgroup G)))
    (h5 : Continuous ⇑Gₚ.toSubgroup.subtype) :
    (continuousGroupPullbackCochains (layerImage Gₚ.toSubgroup V).subtype h1
          (discreteModel (fixedRep A (V : Subgroup G))) ≫
        (homogeneousCochains k (layerImage Gₚ.toSubgroup V)).map
          (continuousCoeffRes (fixedRep A (V : Subgroup G)) (layerImage Gₚ.toSubgroup V))) ≫
      ((homogeneousCochains k (layerImage Gₚ.toSubgroup V)).map
              (mixedTargetTransportCoeffIso A Gₚ V).hom ≫
            continuousGroupPullbackCochains
                (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom h2
                ((Action.res (TopModuleCat k)
                    (mixedTargetGroupContEquiv Gₚ V).toMulEquiv.toMonoidHom).obj
                  ((Action.res (TopModuleCat k)
                      (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom).obj
                    (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
                      (fixedRep A (V : Subgroup G)))))) ≫
              (homogeneousCochains k
                    (Gₚ.toSubgroup ⧸ (V : Subgroup G).subgroupOf Gₚ.toSubgroup)).map
                (continuousCohomologyResRoundTrip (mixedTargetGroupContEquiv Gₚ V)
                    ((Action.res (TopModuleCat k)
                        (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom).obj
                      (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
                        (fixedRep A (V : Subgroup G)))))).hom) ≫
          (homogeneousCochains k
                (Gₚ.toSubgroup ⧸ (V : Subgroup G).subgroupOf Gₚ.toSubgroup)).map
              (mixedTargetCoeffIncl A Gₚ V) ≫
            continuousGroupPullbackCochains
                (QuotientGroup.mk' ((V : Subgroup G).subgroupOf Gₚ.toSubgroup)) h3
                (fixedRepTop (Rep.res Gₚ.toSubgroup.subtype A)
                  (restrictionONS Gₚ.toSubgroup V)) ≫
              (homogeneousCochains k Gₚ.toSubgroup).map
                (coeffInf (Rep.res Gₚ.toSubgroup.subtype A) (restrictionONS Gₚ.toSubgroup V)) =
    (continuousGroupPullbackCochains (QuotientGroup.mk' (V : Subgroup G)) h4
          (discreteModel (fixedRep A (V : Subgroup G))) ≫
        (homogeneousCochains k G).map (coeffInf A V)) ≫
      continuousGroupPullbackCochains Gₚ.toSubgroup.subtype h5 (discreteModel A) ≫
        (homogeneousCochains k Gₚ.toSubgroup).map (continuousCoeffRes A Gₚ.toSubgroup) := by
  -- Fully right-associate so the coefficient maps in each gap become adjacent.
  simp only [Category.assoc]
  -- LHS: merge each coefficient-map pair (`← Functor.map_comp_assoc`), push each merged
  -- coefficient map past the following pullback
  -- (`← continuousGroupPullbackCochains_naturality_assoc`) so the three pullbacks become
  -- adjacent, and merge the last coefficient pair -- leaving
  -- `cgpc_s ≫ cgpc_φ ≫ cgpc_m ≫ M(bigL)`.
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    ← continuousGroupPullbackCochains_naturality_assoc,
    ← Functor.map_comp_assoc,
    ← continuousGroupPullbackCochains_naturality_assoc,
    ← Functor.map_comp]
  -- Collapse the three adjacent pullbacks *inner-first* (`φ⁻¹` with `mk'`, then
  -- `subtype`): in this order every `← _comp` merge matches the arising nested
  -- `Action.res` coefficient objects syntactically (the outer-first order would need
  -- an expensive `Action.resComp` whnf defeq that blows the heartbeat budget).
  -- `nth_rewrite 2` left-associates the *inner* `cgpc_φ ≫ cgpc_m` pair before merging.
  nth_rewrite 2 [← Category.assoc]
  rw [← continuousGroupPullbackCochains_comp, ← Category.assoc,
    ← continuousGroupPullbackCochains_comp]
  -- RHS (focused via `conv_rhs`, so the `← Category.assoc` cannot stray into the LHS
  -- coefficient composite): push `coeffInf A V` past `Gₚ.subtype` (naturality), merge the
  -- coefficient maps, then merge the two pullbacks.
  conv_rhs =>
    rw [← continuousGroupPullbackCochains_naturality_assoc, ← Functor.map_comp,
      ← Category.assoc, ← continuousGroupPullbackCochains_comp]
  -- The composite group homs agree by `layerImage_subtype_comp_symm` +
  -- `restrictionQuotientMap_comp_mk'`; the coefficient composites by
  -- `mixedTargetCoeffRes_res_heq`.
  refine cgpc_congr _ _ ?_ _ _ (mixedTargetCoeffRes_res_heq A Gₚ V)
  rw [← MonoidHom.comp_assoc, layerImage_subtype_comp_symm]
  exact restrictionQuotientMap_comp_mk'

set_option backward.isDefEq.respectTransparency false in
-- blueprint.tex foundations:res-sylow (per-layer cocone-morphism square for the
-- mixed A^V restriction): the A^V analogue of `continuousLayerRes_comp_continuousInf`
-- (`ContinuousRestriction.lean`).
/-- **Per-layer cocone-morphism square for the mixed (A^V) restriction**
(`foundations:res-sylow`). For an open normal `V ⊴ G`, the mixed finite-layer
leg `mixedLayerRes A Gₚ V n : Hⁿ_cont(G⧸V, A^V) ⟶ Hⁿ_cont(GₚV/V, A^V)` followed
by the mixed target inflation leg `mixedTargetLeg A Gₚ n V` (down to the apex
`Hⁿ_cont(Gₚ, A)`) agrees with the G-side inflation leg `continuousInf A n V`
followed by the total continuous restriction `continuousRes A Gₚ.toSubgroup n`.
Passing to the colimit over `V` yields the packaged mixed-restriction clause
`continuousRes_eq_isColimitMap_mixedLayerRes`. This is the `A^V`-both-sides
analogue of `continuousLayerRes_comp_continuousInf`
(`ContinuousRestriction.lean`); the proof is deferred through Lean to its child
task, mirroring the cochain-level naturality-square strategy used there. -/
-- blueprint.tex foundations:res-sylow (mixed A^V res is the colimit of the mixed legs, per layer)
theorem mixedLayerRes_comp_mixedTargetLeg (V : OpenNormalSubgroup G) :
    mixedLayerRes A Gₚ V n ≫ mixedTargetLeg A Gₚ n V
      = continuousInf A n V ≫ continuousRes A Gₚ.toSubgroup n := by
  haveI : (V : Subgroup G).Normal := V.isNormal'
  -- Express the transport factor `(mixedTargetGroupTransport …).hom` in its two-factor
  -- form (coefficient round-trip glue then group-transport natural iso), keeping the
  -- coefficient iso *folded* (so we never expose the fragile inline `Action.mkIso`).
  have htrans : (mixedTargetGroupTransport Gₚ n V
        (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
          (fixedRep A (V : Subgroup G))))).hom
      = (continuousCohomology k (layerImage Gₚ.toSubgroup V) n).map
            (mixedTargetTransportCoeffIso A Gₚ V).hom
          ≫ ((continuousCohomologyResNatIso (mixedTargetGroupContEquiv Gₚ V) n).app
              ((Action.res (TopModuleCat k)
                  (mixedTargetGroupContEquiv Gₚ V).symm.toMulEquiv.toMonoidHom).obj
                (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
                  (fixedRep A (V : Subgroup G)))))).hom := rfl
  -- Unfold both mixed legs to `homologyFunctor.map` of cochain composites, using the
  -- bridge lemma to rewrite the transport natural iso as a group-pullback along `φ⁻¹`.
  rw [mixedTargetLeg, htrans, Iso.app_hom, continuousCohomologyResNatIso,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    continuousCohomologyHomogeneousCochainsPull_hom_app]
  simp only [mixedLayerRes, mixedTargetCoeffCohMap, continuousRes, continuousInf,
    continuousCohomology, fixedRepTop, Functor.comp_map, ← Functor.map_comp]
  -- Reduce to the cochain-level `key` equality: a pure group-pullback naturality merge.
  -- Everything above is machine-checked (homology-functor descent via `Functor.map_comp`,
  -- the transport-iso -> group-pullback bridge, and the leg unfoldings); the residual
  -- cochain obligation (merge the three LHS / two RHS group-pullbacks via
  -- `continuousGroupPullbackCochains_naturality`/`_comp`, then `cgpc_congr` fed the
  -- group-hom reconciliation `layerImage_subtype_comp_symm`/`restrictionQuotientMap_comp_mk'`
  -- and the coefficient coherence `mixedTargetCoeffRes_res_heq`) is deferred.
  congr 1
  exact mixedLayerRes_comp_mixedTargetLeg_key A Gₚ V _ _ _ _ _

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


end CFT.ProfiniteCohomology
