/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Sylow

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInflation

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers

public import CFT.RepresentationTheory.Homological.ContCohomology.ResSylow


/-!
# Mixed (A^V) finite-layer target inflation transition system

This module builds the *target-side* inflation transition system for the mixed
`A^V`-coefficient finite-layer restriction of the profinite non-open Sylow
proposition `-- blueprint.tex foundations:res-sylow (Prop)`.

Unlike the `A^{H∩V}`-coefficient route, the mixed system keeps the coefficients
`A^V` on the finite layer-image group `GₚV/V = layerImage Gₚ.toSubgroup V ⊆
G ⧸ V`. This is the exact layer-image-side analogue of the inflation section of
`CFT/ProfiniteCohomology/Inflation.lean`, whose group is a finite quotient
`G ⧸ U`; here the group is a finite *subgroup* `layerImage Gₚ V` of `G ⧸ V`.

This file provides the two *ingredients* of the transition inflation (first of
three children of `foundations-13-3-4-2-1-3-1-2-3-4-1-1-2`):

* `mixedLayerProj` — the surjective transition group hom
  `layerImage Gₚ V →* layerImage Gₚ U` for open normal `V ≤ U`, obtained by
  restricting `quotientProj h : G ⧸ V →* G ⧸ U` (`Sylow.lean`) to the finite
  subgroup `layerImage Gₚ V`, whose image is exactly `layerImage Gₚ U`
  (`layerImage_quotientProj`), with `refl`/`comp` functoriality lemmas.
* `mixedCoeffInfl` — the `layerImage Gₚ V`-equivariant coefficient inclusion
  morphism `A^U ↪ A^V` (the layer-image analogue of `coeffInfl`), with the
  transitivity `mixedCoeffInfl_comp_heq` and identity `mixedCoeffInfl_refl_eqToHom`.

(Reshaped onto Mathlib's continuous cohomology, `tasks/sources/CONTCOHOM_TOPREP.md` §2: the
coefficients are objects of `TopRep k _`, the group-pullback engine is
`ContinuousCohomology.map φ f n` along a `→ₜ*` — hence the continuous bundling
`contMixedLayerProj` of `mixedLayerProj` — and the functoriality statements are
`ContinuousCohomology.map_comp` followed by `ContinuousCohomology.map_congr`, whose coefficient
hypothesis compares underlying continuous linear maps instead of an `HEq`.)

The transition cohomology map `mixedLayerInflationMap` and the packaged functor
`mixedLayerTargetSystem` are built in the sibling children `-2-2` / `-2-3`.
-/

@[expose] public section

open CategoryTheory TopRep TateCohomology

namespace ContinuousCohomology

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

section MixedTargetInflation

-- `A` is a bystander parameter of the layer-image transition hom (it fixes the
-- coefficient module the sibling children build against); it is threaded through
-- every declaration so they share the uniform signature `… A Gₚ h`.

/-- **Transition group hom `GₚV/V ↠ GₚU/U`** for open normal `V ≤ U`.

Restriction of the quotient projection `quotientProj h : G ⧸ V →* G ⧸ U`
(`Sylow.lean`) to the finite subgroup `layerImage Gₚ V ⊆ G ⧸ V`. It lands in
`layerImage Gₚ U` because `(layerImage Gₚ V).map (quotientProj h) = layerImage
Gₚ U` (`layerImage_quotientProj`, `Sylow.lean`). Built via `.codRestrict` (the
image lies inside `layerImage Gₚ U`). Continuous since both groups are finite /
discrete (`contMixedLayerProj`). Layer-image analogue of the quotient map
`QuotientTopGroup.map V U (.id G) h` of `Inflation.lean`.

`@[implicit_reducible]`: a transparent wrapper — `MonoidHom.codRestrict` of the known composite
`quotientProj h ∘ subtype`, the membership a `Prop` side goal. -/
-- blueprint.tex foundations:res-sylow (Prop): the layer-image transition maps `GₚV/V ↠ GₚU/U`.
@[implicit_reducible]
noncomputable def mixedLayerProj (_A : Rep.{u} k G) (Gₚ : ClosedSubgroup G)
    {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    layerImage Gₚ.toSubgroup V →* layerImage Gₚ.toSubgroup U :=
  ((quotientProj h).comp (layerImage Gₚ.toSubgroup V).subtype).codRestrict
    (layerImage Gₚ.toSubgroup U) (fun x => by
      rw [← layerImage_quotientProj h Gₚ.toSubgroup]
      exact Subgroup.mem_map_of_mem _ x.property)

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] in
@[simp]
lemma mixedLayerProj_coe (A : Rep.{u} k G) (Gₚ : ClosedSubgroup G) {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) (x : layerImage Gₚ.toSubgroup V) :
    ((mixedLayerProj A Gₚ h x : (G ⧸ (U : Subgroup G))))
      = quotientProj h (x : G ⧸ (V : Subgroup G)) :=
  rfl

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] in
/-- The transition hom `mixedLayerProj` is surjective (`GₚV/V ↠ GₚU/U`), since
`layerImage Gₚ U` is exactly the image of `layerImage Gₚ V` under `quotientProj`. -/
-- blueprint.tex foundations:res-sylow (Prop): surjectivity of the layer-image transition maps.
theorem mixedLayerProj_surjective (A : Rep.{u} k G) (Gₚ : ClosedSubgroup G)
    {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    Function.Surjective (mixedLayerProj A Gₚ h) := by
  rintro ⟨y, hy⟩
  rw [← layerImage_quotientProj h Gₚ.toSubgroup, Subgroup.mem_map] at hy
  obtain ⟨z, hz, hzy⟩ := hy
  exact ⟨⟨z, hz⟩, Subtype.ext hzy⟩

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] in
/-- `mixedLayerProj` along a reflexive inclusion is the identity. -/
-- blueprint.tex foundations:res-sylow (Prop): identity case of the transition maps.
theorem mixedLayerProj_refl (A : Rep.{u} k G) (Gₚ : ClosedSubgroup G) {U : OpenNormalSubgroup G}
    (h : (U : Subgroup G) ≤ (U : Subgroup G)) :
    mixedLayerProj A Gₚ h = MonoidHom.id _ := by
  refine MonoidHom.ext fun g => Subtype.ext ?_
  rw [mixedLayerProj_coe, quotientProj_refl]
  rfl

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] in
/-- The transition homs compose: `GₚW/W ↠ GₚV/V ↠ GₚU/U` equals `GₚW/W ↠ GₚU/U`. -/
-- blueprint.tex foundations:res-sylow (Prop): composition of the transition maps.
theorem mixedLayerProj_comp (A : Rep.{u} k G) (Gₚ : ClosedSubgroup G) {W V U : OpenNormalSubgroup G}
    (h₁ : (V : Subgroup G) ≤ (U : Subgroup G)) (h₂ : (W : Subgroup G) ≤ (V : Subgroup G)) :
    (mixedLayerProj A Gₚ h₁).comp (mixedLayerProj A Gₚ h₂)
      = mixedLayerProj A Gₚ (h₂.trans h₁) := by
  refine MonoidHom.ext fun g => Subtype.ext ?_
  rw [MonoidHom.comp_apply, mixedLayerProj_coe, mixedLayerProj_coe, mixedLayerProj_coe,
    ← quotientProj_comp h₂ h₁, MonoidHom.comp_apply]

/-- The transition hom `mixedLayerProj A Gₚ h` as a **continuous** monoid homomorphism: Mathlib's
group-pullback engine `ContinuousCohomology.map` (Mathlib #41144) takes a `→ₜ*`, where
`port-source`'s `continuousGroupPullbackCochains` took a `→*` and a continuity proof
(`tasks/sources/CONTCOHOM_TOPREP.md` §2). Continuity is automatic: `layerImage Gₚ V` is a
subgroup of the discrete `G ⧸ V`.

`@[implicit_reducible]`: a transparent wrapper — `mixedLayerProj A Gₚ h` bundled with the
`Prop` field `continuous_of_discreteTopology` (the shape of `contSubtype`). -/
-- blueprint.tex foundations:res-sylow (Prop): the layer-image transition maps are continuous.
@[implicit_reducible]
noncomputable def contMixedLayerProj (A : Rep.{u} k G) (Gₚ : ClosedSubgroup G)
    {V U : OpenNormalSubgroup G} (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    layerImage Gₚ.toSubgroup V →ₜ* layerImage Gₚ.toSubgroup U where
  toMonoidHom := mixedLayerProj A Gₚ h
  continuous_toFun := by
    have : DiscreteTopology (G ⧸ (V : Subgroup G)) := QuotientGroup.discreteTopology V.isOpen
    exact continuous_of_discreteTopology

/-- **Coefficient inflation `A^U ↪ A^V`, layer-image side.**

The `layerImage Gₚ V`-equivariant coefficient inclusion, the layer-image
analogue of `coeffInfl` (`Inflation.lean`): a morphism in
`TopRep k (layerImage Gₚ V)` from the restriction of `A^U`
(pulled back along `contMixedLayerProj`) to `A^V`. Its underlying map is the
monotone submodule inclusion `A^U ↪ A^V` (`Submodule.inclusion
(invariants_comp_subtype_mono h)`), continuous as a map out of a discrete module.
Equivariance holds through `mixedLayerProj`. (Reshaped, `CONTCOHOM_TOPREP.md` §2:
`Action (TopModuleCat k) _` → `TopRep k _`, `Action.res` → `TopRep.res`.)

`@[implicit_reducible]`: a transparent wrapper — `ConcreteCategory.ofHom` of the submodule
inclusion, the continuity and the intertwining `Prop` side goals (the shape of `coeffInfl`). -/
-- blueprint.tex foundations:res-sylow (Prop): coefficient inclusion `A^U ↪ A^V` (layer-image side).
@[implicit_reducible]
noncomputable def mixedCoeffInfl (A : Rep.{u} k G) (Gₚ : ClosedSubgroup G)
    {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    res (contMixedLayerProj A Gₚ h)
        (discreteModel (Rep.res (layerImage Gₚ.toSubgroup U).subtype
          (Rep.quotientToInvariants A (U : Subgroup G)))) ⟶
      discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
        (Rep.quotientToInvariants A (V : Subgroup G))) :=
  ConcreteCategory.ofHom
    ⟨{ toLinearMap := Submodule.inclusion (invariants_comp_subtype_mono (A := A) h)
       cont := continuous_def.2 fun _ _ => isOpen_discrete _ }, fun g => by
      obtain ⟨q, hq⟩ := g
      revert hq
      refine QuotientGroup.induction_on q (fun a hq => ?_)
      ext x
      rfl⟩

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Transitivity of the layer-image coefficient inclusions.** For `W ≤ V ≤ U`
open normal, the pullback along `GₚW/W ↠ GₚV/V` of the inclusion `A^U ↪ A^V`,
followed by `A^V ↪ A^W`, has the underlying continuous linear map of the inclusion
`A^U ↪ A^W`. Layer-image analogue of the coefficient step of
`continuousInflationMap_comp` (`Inflation.lean`). (Reshaped, `CONTCOHOM_TOPREP.md` §2: at
`port-source` an `HEq` of the two morphisms for `cgpc_comp_congr'`; on `TopRep` the restriction
changes only the action, not the carrier, so the comparison is the hypothesis of
`ContinuousCohomology.map_congr` — an equality of underlying continuous linear maps, no `HEq`.) -/
-- blueprint.tex foundations:res-sylow (Prop): coefficient inclusions compose (layer-image side).
lemma mixedCoeffInfl_comp_heq (A : Rep.{u} k G) (Gₚ : ClosedSubgroup G)
    {W V U : OpenNormalSubgroup G}
    (h₁ : (V : Subgroup G) ≤ (U : Subgroup G))
    (h₂ : (W : Subgroup G) ≤ (V : Subgroup G)) :
    ((resFunctor (contMixedLayerProj A Gₚ h₂ :
          layerImage Gₚ.toSubgroup W →* layerImage Gₚ.toSubgroup V)).map
          (mixedCoeffInfl A Gₚ h₁) ≫ mixedCoeffInfl A Gₚ h₂).hom.toContinuousLinearMap
      = (mixedCoeffInfl A Gₚ (h₂.trans h₁)).hom.toContinuousLinearMap := by
  ext
  rfl

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- The layer-image coefficient inclusion `A^U ↪ A^U` in the identity case is the
coherence isomorphism `eqToHom`. Layer-image analogue of `coeffInfl_refl_eqToHom`
(`Inflation.lean`). -/
-- blueprint.tex foundations:res-sylow (Prop): coefficient inclusion, identity case (layer-image).
lemma mixedCoeffInfl_refl_eqToHom (A : Rep.{u} k G) (Gₚ : ClosedSubgroup G)
    (U : OpenNormalSubgroup G)
    (hobj : res (contMixedLayerProj A Gₚ (le_refl (U : Subgroup G)))
          (discreteModel (Rep.res (layerImage Gₚ.toSubgroup U).subtype
            (Rep.quotientToInvariants A (U : Subgroup G))))
        = discreteModel (Rep.res (layerImage Gₚ.toSubgroup U).subtype
            (Rep.quotientToInvariants A (U : Subgroup G)))) :
    mixedCoeffInfl A Gₚ (le_refl (U : Subgroup G)) = eqToHom hobj := by
  have key : ∀ {Y Z : TopRep.{u} k (layerImage Gₚ.toSubgroup U)} (e : Y = Z) (y : Y),
      (eqToHom e).hom.toContinuousLinearMap y = cast (congrArg TopRep.V e) y := by
    intro Y Z e y
    subst e
    rfl
  ext x
  rw [key]
  rfl

omit [DiscreteTopology k] in
/-- **Group-pullback composite congruence** along a *propositional* equality of
the group homomorphism. General (arbitrary groups / coefficients) congruence for
Mathlib's cochain map `ContinuousCohomology.cochainsMap` (Mathlib #41144), used to reconcile
`contMixedLayerProj (h₂.trans h₁)` with `(contMixedLayerProj h₁).comp (contMixedLayerProj h₂)`,
which are equal but not defeq. (Reshaped, `CONTCOHOM_TOPREP.md` §2: `port-source`'s
`continuousGroupPullbackCochains φ hφ B ≫ (homogeneousCochains k H₁).map c` is
`ContinuousCohomology.cochainsMap φ c` with `φ : H₁ →ₜ* H₂`, the continuity hypotheses `hφ`, `hψ`
being part of `φ`, `ψ`.) -/
lemma cgpc_comp_congr' {H₁ H₂ : Type u} [Group H₁] [TopologicalSpace H₁]
    [IsTopologicalGroup H₁] [Group H₂] [TopologicalSpace H₂] [IsTopologicalGroup H₂]
    {φ ψ : H₁ →ₜ* H₂} (e : φ = ψ)
    (B : TopRep.{u} k H₂) (C : TopRep.{u} k H₁)
    (cφ : res φ B ⟶ C) (cψ : res ψ B ⟶ C)
    (hc : HEq cφ cψ) :
    ContinuousCohomology.cochainsMap φ cφ = ContinuousCohomology.cochainsMap ψ cψ := by
  subst e
  obtain rfl : cφ = cψ := eq_of_heq hc
  rfl

omit [DiscreteTopology k] in
/-- A composite of two continuous-cohomology pullback maps is a third one when the composite
group homomorphism is the third group homomorphism and the composite coefficient morphism has
the underlying continuous linear map of the third coefficient morphism:
`ContinuousCohomology.map_comp`, then `ContinuousCohomology.map_congr`. The triangle-shaped twin
of `map_comp_map_congr` (`ContinuousRestriction.lean`), stated for arbitrary coefficients for the
same reason: at the concrete coefficients of this file the dependent matching of `map_congr`'s
coefficient argument against the composite `(resFunctor ψ).map f ≫ g` unfolds the coefficient
representations and times out (measured: `whnf` heartbeat timeout in
`mixedLayerInflationMap_comp`). It replaces `port-source`'s use of `cgpc_comp_congr'`. -/
theorem map_comp_map_congr_map {G₁ G₂ G₃ : Type u} [Group G₁] [TopologicalSpace G₁]
    [IsTopologicalGroup G₁] [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [Group G₃] [TopologicalSpace G₃] [IsTopologicalGroup G₃]
    {X : TopRep.{u} k G₁} {Y : TopRep.{u} k G₂} {Z : TopRep.{u} k G₃}
    {φ : G₂ →ₜ* G₁} {ψ : G₃ →ₜ* G₂} {χ : G₃ →ₜ* G₁}
    {f : res φ X ⟶ Y} {g : res ψ Y ⟶ Z} {c : res χ X ⟶ Z} (h : φ.comp ψ = χ)
    (hfg : ((resFunctor (ψ : G₃ →* G₂)).map f ≫ g).hom.toContinuousLinearMap =
      c.hom.toContinuousLinearMap) (n : ℕ) :
    ContinuousCohomology.map φ f n ≫ ContinuousCohomology.map ψ g n =
      ContinuousCohomology.map χ c n := by
  rw [← ContinuousCohomology.map_comp]
  exact ContinuousCohomology.map_congr h hfg n

variable (A : Rep.{u} k G) (Gₚ : ClosedSubgroup G) (n : ℕ)

/-- **Mixed target inflation cohomology map** `Hⁿ_cont(GₚU/U, A^U) ⟶ Hⁿ_cont(GₚV/V, A^V)`
for open normal `V ≤ U`. Layer-image (`layerImage Gₚ V ⊆ G ⧸ V`) analogue of
`continuousInflationMap` (`Inflation.lean`): the group-pullback along the
transition hom `contMixedLayerProj : GₚV/V ↠ GₚU/U`, together with the coefficient
inclusion `A^U ↪ A^V` (`mixedCoeffInfl`), passed to cohomology
(`ContinuousCohomology.map`, Mathlib #41144).

`@[implicit_reducible]`: a transparent wrapper — one `ContinuousCohomology.map` of known maps
(the shape of `continuousLayerRes`). -/
-- blueprint.tex foundations:res-sylow (Prop): mixed (A^V) target inflation transition map.
@[implicit_reducible]
noncomputable def mixedLayerInflationMap {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    continuousCohomology n
        (discreteModel (Rep.res (layerImage Gₚ.toSubgroup U).subtype
          (Rep.quotientToInvariants A (U : Subgroup G)))) ⟶
      continuousCohomology n
        (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
          (Rep.quotientToInvariants A (V : Subgroup G)))) :=
  ContinuousCohomology.map (contMixedLayerProj A Gₚ h) (mixedCoeffInfl A Gₚ h) n

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- Functoriality of the mixed target inflation tower: the identity inflation is
the identity map. Layer-image analogue of `continuousInflationMap_refl`. -/
-- blueprint.tex foundations:res-sylow (Prop): identity case of the mixed target inflation map.
theorem mixedLayerInflationMap_refl (U : OpenNormalSubgroup G) :
    mixedLayerInflationMap A Gₚ n (le_refl (U : Subgroup G)) = 𝟙 _ := by
  rw [mixedLayerInflationMap, ← ContinuousCohomology.map_id]
  exact ContinuousCohomology.map_congr
    (ContinuousMonoidHom.ext fun x => by exact DFunLike.congr_fun (mixedLayerProj_refl A Gₚ _) x)
    (by ext; rfl) n

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- Functoriality of the mixed target inflation tower: transitivity for
`W ≤ V ≤ U`. Layer-image analogue of `continuousInflationMap_comp`. -/
-- blueprint.tex foundations:res-sylow (Prop): composition of the mixed target inflation maps.
theorem mixedLayerInflationMap_comp {W V U : OpenNormalSubgroup G}
    (h₁ : (V : Subgroup G) ≤ (U : Subgroup G))
    (h₂ : (W : Subgroup G) ≤ (V : Subgroup G)) :
    mixedLayerInflationMap A Gₚ n h₁ ≫ mixedLayerInflationMap A Gₚ n h₂
      = mixedLayerInflationMap A Gₚ n (h₂.trans h₁) := by
  rw [mixedLayerInflationMap, mixedLayerInflationMap, mixedLayerInflationMap]
  exact map_comp_map_congr_map
    (ContinuousMonoidHom.ext fun x => by
      exact DFunLike.congr_fun (mixedLayerProj_comp A Gₚ h₁ h₂) x)
    (mixedCoeffInfl_comp_heq A Gₚ h₁ h₂) n

/-- The **mixed target inflation system** as a functor on the opposite of the
poset of open normal subgroups, sending `V` to the continuous cohomology
`Hⁿ_cont(GₚV/V, A^V)` of the finite layer-image group `layerImage Gₚ V ⊆ G ⧸ V`
with coefficients `A^V`, and using the mixed target inflation maps
`mixedLayerInflationMap` as transition morphisms. Layer-image analogue of
`finiteLayerSystemCont` (`FiniteLayerCocone.lean`), keeping the same
opposite-category orientation and functor-law wiring.

`@[implicit_reducible]`: a transparent wrapper — `Functor.mk` of known objects and maps, the
functor laws `Prop` fields (the shape of `finiteLayerSystemCont`). -/
-- blueprint.tex foundations:res-sylow (Prop): mixed target inflation transition system.
@[implicit_reducible]
noncomputable def mixedLayerTargetSystem :
    (OpenNormalSubgroup G)ᵒᵖ ⥤ TopModuleCat k where
  obj V := continuousCohomology n
    (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V.unop).subtype
      (Rep.quotientToInvariants A (V.unop : Subgroup G))))
  map {U V} f := mixedLayerInflationMap A Gₚ n
    (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx)
  map_id U := mixedLayerInflationMap_refl A Gₚ n U.unop
  map_comp _ _ := (mixedLayerInflationMap_comp A Gₚ n _ _).symm

end MixedTargetInflation

section MixedLayerResNatTrans

variable (A : Rep.{u} k G) (Gₚ : ClosedSubgroup G) (n : ℕ)

omit [TopologicalSpace k] [DiscreteTopology k] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
/-- **Group-hom square for the mixed restriction naturality.** For open normal
`V ≤ U`, projecting `GₚV/V ↪ G ⧸ V ↠ G ⧸ U` agrees with `GₚV/V ↠ GₚU/U ↪ G ⧸ U`.
This is exactly the `codRestrict` defining property of `mixedLayerProj`
(`mixedLayerProj_coe`); it is the layer-image analogue of the group-hom square of
`continuousInflationMap_comp_continuousLayerRes` and feeds `ContinuousCohomology.map_congr`.
(Reshaped, `CONTCOHOM_TOPREP.md` §2: stated for the continuous homs the engine takes —
`quotQuotMap h` is `QuotientTopGroup.map V U (.id G) h`, as in `Inflation.lean`, the
inclusions are `contSubtype`, and `mixedLayerProj` is `contMixedLayerProj`.) -/
-- blueprint.tex foundations:res-sylow (Prop): group-hom square of the mixed restriction.
lemma quotQuotMap_comp_layerImage_subtype {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    (QuotientTopGroup.map (V : Subgroup G) (U : Subgroup G) (.id G) h).comp
        (contSubtype (layerImage Gₚ.toSubgroup V))
      = (contSubtype (layerImage Gₚ.toSubgroup U)).comp (contMixedLayerProj A Gₚ h) := by
  ext ⟨q, hq⟩
  induction q using QuotientGroup.induction_on with
  | _ g => exact (quotientProj_mk h g).symm

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- The mixed leg `mixedLayerRes A Gₚ V n` (`ResSylow.lean`) as **one** continuous-cohomology
pullback map: along the inclusion `GₚV/V ↪ G ⧸ V` (`contSubtype`), with the coefficient
morphism the layer iso `relInvariantsDiscreteModelIso A V` (restricted) followed by the identity
coefficient `continuousCoeffRes`. (New on the upstream API, `CONTCOHOM_TOPREP.md` §2: at
`port-source` the leg was a single pullback already, because `fixedRepTop A V` was
definitionally `discreteModel (fixedRep A V)`; here the layer iso sits in between, and this is the
lemma that merges it, so the naturality square below is one `map_comp_map_congr`.) -/
-- blueprint.tex foundations:res-sylow (Prop) — mixed (A^V) finite-layer leg
theorem mixedLayerRes_eq_map (V : OpenNormalSubgroup G) :
    mixedLayerRes A Gₚ V n =
      ContinuousCohomology.map (contSubtype (layerImage Gₚ.toSubgroup V))
        ((resFunctor (contSubtype (layerImage Gₚ.toSubgroup V) :
            layerImage Gₚ.toSubgroup V →* G ⧸ (V : Subgroup G))).map
            (relInvariantsDiscreteModelIso A (V : Subgroup G)).hom ≫
          continuousCoeffRes (Rep.quotientToInvariants A (V : Subgroup G))
            (layerImage Gₚ.toSubgroup V)) n := by
  rw [mixedLayerRes, ContinuousCohomology.functor_map, continuousRes]
  exact map_comp_map_congr_map (by ext; rfl) (by ext; rfl) n

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Coefficient coherence for the mixed restriction naturality square.** The two
coefficient composites over `GₚV/V` obtained by going around the square —
`A^U ↪ A^V` (inflate on `G ⧸ V`, then the mixed leg's `A^V = A^V`) versus `A^U = A^U`
(the mixed leg on `G ⧸ U`) `↪ A^V` (inflate on the layer-image side) — have the same
underlying continuous linear map (their domains are the restrictions of `A^U` along the two
equal-but-not-defeq group homs `quotQuotMap h ∘ (GₚV/V).subtype` and
`(GₚU/U).subtype ∘ mixedLayerProj`, with the same carrier). Both are the submodule inclusion
`A^U ↪ A^V`. Layer-image analogue of `continuousCoeffLayerRes_infl_heq`. (Reshaped,
`CONTCOHOM_TOPREP.md` §2: at `port-source` an `HEq` for `cgpc_congr`; here the hypothesis of
`ContinuousCohomology.map_congr`, and each mixed leg carries the layer iso
`relInvariantsDiscreteModelIso` in front of `continuousCoeffRes`, see `mixedLayerRes_eq_map`.) -/
-- blueprint.tex foundations:res-sylow (Prop): coefficient coherence of the mixed square.
lemma mixedCoeffRes_infl_heq {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    ((resFunctor (contSubtype (layerImage Gₚ.toSubgroup V) :
          layerImage Gₚ.toSubgroup V →* G ⧸ (V : Subgroup G))).map
          (coeffInfl (discreteModel A) h) ≫
        ((resFunctor (contSubtype (layerImage Gₚ.toSubgroup V) :
            layerImage Gₚ.toSubgroup V →* G ⧸ (V : Subgroup G))).map
            (relInvariantsDiscreteModelIso A (V : Subgroup G)).hom ≫
          continuousCoeffRes (Rep.quotientToInvariants A (V : Subgroup G))
            (layerImage Gₚ.toSubgroup V))).hom.toContinuousLinearMap
      = ((resFunctor (contMixedLayerProj A Gₚ h :
            layerImage Gₚ.toSubgroup V →* layerImage Gₚ.toSubgroup U)).map
            ((resFunctor (contSubtype (layerImage Gₚ.toSubgroup U) :
                layerImage Gₚ.toSubgroup U →* G ⧸ (U : Subgroup G))).map
                (relInvariantsDiscreteModelIso A (U : Subgroup G)).hom ≫
              continuousCoeffRes (Rep.quotientToInvariants A (U : Subgroup G))
                (layerImage Gₚ.toSubgroup U)) ≫
          mixedCoeffInfl A Gₚ h).hom.toContinuousLinearMap := by
  ext
  rfl

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Mixed (A^V) restriction naturality square** (deliverable (1)). For open
normal `V ≤ U`, inflating `G ⧸ V ↠ G ⧸ U` then applying the mixed leg
`mixedLayerRes` (down to `GₚV/V`, keeping `A^V`) agrees with applying the mixed
leg on the `U`-layer then inflating on the layer-image side `GₚV/V ↠ GₚU/U`. This
is the `A^V`-both-sides analogue of
`continuousInflationMap_comp_continuousLayerRes`; it reduces to the group-hom
square (`quotQuotMap_comp_layerImage_subtype`) plus the coefficient coherence
(`mixedCoeffRes_infl_heq`) through `ContinuousCohomology.map_comp` / `map_congr`
(`map_comp_map_congr`), once each mixed leg is one pullback (`mixedLayerRes_eq_map`). -/
-- blueprint.tex foundations:res-sylow (Prop): naturality of the mixed (A^V) restriction.
theorem mixedInflationMap_comp_mixedLayerRes {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    continuousInflationMap (discreteModel A) n h ≫ mixedLayerRes A Gₚ V n
      = mixedLayerRes A Gₚ U n ≫ mixedLayerInflationMap A Gₚ n h := by
  rw [mixedLayerRes_eq_map, mixedLayerRes_eq_map, mixedLayerInflationMap]
  exact map_comp_map_congr (quotQuotMap_comp_layerImage_subtype A Gₚ h)
    (mixedCoeffRes_infl_heq A Gₚ h) n

/-- **Mixed (A^V) finite-layer restriction natural transformation** (deliverable
(2)). Assembles the per-layer mixed legs `mixedLayerRes A Gₚ V n` into a morphism
of finite-layer systems from the source system `finiteLayerSystemCont A n` (apex
`Hⁿ_cont(G, A)`) to the mixed target inflation system
`mixedLayerTargetSystem A Gₚ n` (apex-side `Hⁿ_cont(GₚV/V, A^V)`), with naturality
given by `mixedInflationMap_comp_mixedLayerRes`. Layer-image `A^V`-both-sides
analogue of `continuousLayerResNatTrans`.

`@[implicit_reducible]`: a transparent wrapper — `NatTrans.mk` of the known components
`mixedLayerRes A Gₚ V.unop n`, naturality a `Prop` field (the shape of
`continuousLayerResNatTrans`). -/
-- blueprint.tex foundations:res-sylow (Prop): mixed (A^V) restriction natural transformation.
@[implicit_reducible]
noncomputable def mixedLayerResNatTrans :
    finiteLayerSystemCont A n ⟶ mixedLayerTargetSystem A Gₚ n where
  app V := mixedLayerRes A Gₚ V.unop n
  naturality {U V} f :=
    mixedInflationMap_comp_mixedLayerRes A Gₚ n
      (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx)

end MixedLayerResNatTrans

end ContinuousCohomology
