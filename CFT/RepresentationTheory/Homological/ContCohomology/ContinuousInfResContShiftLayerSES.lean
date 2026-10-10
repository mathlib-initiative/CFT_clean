/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInvariantsShortExact

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResDiagram

public import CFT.RepresentationTheory.Homological.ContCohomology.RepForgetExact


/-!
# The contShiftUp-side layer invariants SES as a ShortComplex of layer functors

This module packages the *continuous*-shift layer invariants short exact
sequence

  `(V)   0 → A^V → (contInd A)^V → (contShiftUp A)^V → 0`

(`contShiftUpInvariants_shortExact`, task `-4-1`) as a
`ShortComplex (LayerInfResIndexCat U ⥤ ModuleCat.{u} k)` over the layer index
category `J = LayerInfResIndexCat U`, and proves it is **short exact levelwise**:
at each layer `V ≤ U`, evaluating the `ShortComplex` at `V` gives the `forget₂`
(to `ModuleCat k`) of the finite invariants SES of `-4-1`.

This is the **functorial-SES-naturality half** of task
`triviality-2-3-1-1-1-3-1-1-1-3-1-1-2-1-4-3` (task
`-4-3-1`), mirroring the finite-side apparatus
`layerInfResSESaDiagram` / `layerInfResSESaDiagram_shortExact` in
`ContinuousInfResDimShiftSES.lean`.  Unlike the finite side — which takes a
*second* round of `U/V`-invariants over `(G/V)/(U/V)` (`invSESa`) — the
continuous side lives over the whole quotient group `G/V`: the three term
functors are the underlying modules of the `V`-invariants `B^V = fixedRep B V`
of `B ∈ {A, contInd A, contShiftUp A}`, with the equivariant coefficient
inclusions `B^V ↪ B^{V'}` (for `V' ≤ V`) as transition maps.

## Main definitions / results

* `layerFixedMod B U` — the term functor `V ↦ B^V = fixedRep B V` (underlying
  module), with coefficient-inclusion transition maps.  Instantiated at
  `B = A`, `B = contInd A`, `B = contShiftUp A` this is `X₁ / X₂ / X₃`.
* `layerFixedModNat φ U` — for a `G`-map `φ : B ⟶ C`, the induced natural
  transformation `layerFixedMod B U ⟶ layerFixedMod C U` (the layer-`V`
  invariants of `φ`).
* `contShiftUpLayerSESDiagram A U` — the `ShortComplex` of layer functors
  `X₁ → X₂ → X₃`, assembled from `layerFixedModNat` of the two maps of
  `contShiftUpShortComplex A`.
* `contShiftUpLayerSESDiagram_shortExact` — its levelwise short-exactness, at
  each layer `V ≤ U` from `contShiftUpInvariants_shortExact A V hVc hA h1`
  (`-4-1`), threading the layer supply `h1` exactly, transported to modules via
  `repForget_exact` + `Rep.mono_iff_injective` / `Rep.epi_iff_surjective`.

-- blueprint.tex foundations:les / foundations:dim-shift (contShiftUp-side layer SES, functorial)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ContinuousCohomology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]

/-! ## The generic layer coefficient functor `V ↦ B^V`

For a `G`-representation `B` we build the functor `V ↦ (forget₂) (fixedRep B V)`
over `LayerInfResIndexCat U`, with the equivariant coefficient inclusions
`B^V ↪ B^{V'}` (for `V' ≤ V`, `invariants_comp_subtype_mono`) as transition
maps.  Instantiated at `B ∈ {A, contInd A, contShiftUp A}` these are the three
term functors of the layer invariants SES. -/

/-- **The layer coefficient functor at the module level**, packaged as the
composite `Rep.quotientToInvariantsFunctor V ⋙ forget₂` at each layer `V`.
Its object value `B ↦ B^V = fixedRep B V` (underlying module) and its map
`φ ↦ (φ on `V`-invariants)` are exactly the pieces of the `V`-invariants of the
defining SES, so that the assembled layer `ShortComplex`, evaluated at `V`, is
`forget₂` of the mapped SES `(-).map (Rep.quotientToInvariantsFunctor V)`. -/
-- blueprint.tex foundations:les — layer-`V` invariants coefficient functor at module level
@[implicit_reducible]
noncomputable def layerQTIForget (U : OpenNormalSubgroup G) (V : LayerInfResIndexCat U) :
    Rep.{u} k G ⥤ ModuleCat.{u} k :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  Rep.quotientToInvariantsFunctor (k := k) (V.obj.unop : Subgroup G) ⋙
    forget₂ (Rep k (G ⧸ (V.obj.unop : Subgroup G))) (ModuleCat k)

/-- The **object value** of the layer coefficient functor: `B^V = fixedRep B V`
(underlying module of the `V`-invariants). -/
-- blueprint.tex foundations:les — layer term object `B^V`
@[implicit_reducible]
noncomputable def layerFixedModObj (B : Rep.{u} k G) (U : OpenNormalSubgroup G)
    (V : LayerInfResIndexCat U) : ModuleCat.{u} k :=
  (layerQTIForget U V).obj B

/-- **The transition map of the layer coefficient functor** `B^V ⟶ B^{V'}` for
`V' ≤ V ≤ U`: the equivariant coefficient inclusion `B^V ↪ B^{V'}` at the module
level (`Submodule.inclusion (invariants_comp_subtype_mono h)`), i.e. viewing a
`V`-invariant vector as a `V'`-invariant vector (`V' ≤ V ⇒ B^V ⊆ B^{V'}`). -/
-- blueprint.tex foundations:les — layer term transition map (coefficient inclusion)
@[implicit_reducible]
noncomputable def layerFixedModMap (B : Rep.{u} k G) (U : OpenNormalSubgroup G)
    {P Q : LayerInfResIndexCat U} (h : (Q.obj.unop : Subgroup G) ≤ P.obj.unop) :
    layerFixedModObj B U P ⟶ layerFixedModObj B U Q :=
  ModuleCat.ofHom (Submodule.inclusion (invariants_comp_subtype_mono (A := B) h))

@[simp]
theorem layerFixedModMap_refl (B : Rep.{u} k G) (U : OpenNormalSubgroup G)
    {V : LayerInfResIndexCat U} :
    layerFixedModMap B U (le_refl (V.obj.unop : Subgroup G)) = 𝟙 _ := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => Subtype.ext ?_
  rfl

theorem layerFixedModMap_comp (B : Rep.{u} k G) (U : OpenNormalSubgroup G)
    {P Q W : LayerInfResIndexCat U}
    (h₁ : (Q.obj.unop : Subgroup G) ≤ P.obj.unop)
    (h₂ : (W.obj.unop : Subgroup G) ≤ Q.obj.unop) :
    layerFixedModMap B U h₁ ≫ layerFixedModMap B U h₂
      = layerFixedModMap B U (h₂.trans h₁) := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => Subtype.ext ?_
  rfl

/-- **The layer coefficient functor** `V ↦ B^V = fixedRep B V` (underlying
module) over `LayerInfResIndexCat U`, with the coefficient-inclusion transition
maps `layerFixedModMap` (functoriality `layerFixedModMap_refl` /
`layerFixedModMap_comp`).  Instantiated at `B ∈ {A, contInd A, contShiftUp A}`
these are `X₁ / X₂ / X₃` of the layer invariants SES. -/
-- blueprint.tex foundations:les — layer coefficient term functor
@[implicit_reducible]
noncomputable def layerFixedMod (B : Rep.{u} k G) (U : OpenNormalSubgroup G) :
    LayerInfResIndexCat U ⥤ ModuleCat.{u} k where
  obj V := layerFixedModObj B U V
  map {P Q} f := layerFixedModMap B U
    (show (Q.obj.unop : Subgroup G) ≤ P.obj.unop from
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)
  map_id _ := layerFixedModMap_refl B U
  map_comp _ _ := (layerFixedModMap_comp B U _ _).symm

@[simp]
theorem layerFixedMod_obj (B : Rep.{u} k G) (U : OpenNormalSubgroup G)
    (V : LayerInfResIndexCat U) :
    (layerFixedMod B U).obj V = layerFixedModObj B U V := rfl

/-! ## The natural transformation induced by a `G`-map `φ : B ⟶ C` -/

/-- **Component of the induced natural transformation** at a layer `V`: the
layer-`V` invariants of a `G`-map `φ : B ⟶ C`, i.e. `(layerQTIForget U V).map φ`
(`forget₂` of `(Rep.quotientToInvariantsFunctor V).map φ`).  On underlying
vectors it sends `⟨x, hx⟩ ↦ ⟨φ.hom x, _⟩`. -/
-- blueprint.tex foundations:les — layer-`V` invariants of a `G`-map
@[implicit_reducible]
noncomputable def layerFixedModNatApp {B C : Rep.{u} k G} (φ : B ⟶ C)
    (U : OpenNormalSubgroup G) (V : LayerInfResIndexCat U) :
    layerFixedModObj B U V ⟶ layerFixedModObj C U V :=
  (layerQTIForget U V).map φ

/-- **Naturality** of the induced components against the coefficient-inclusion
transition maps: for `V' ≤ V ≤ U`, both routes `B^V → C^{V'}` send a
`V`-invariant vector `⟨x, hx⟩` to `⟨φ.hom x, _⟩` (the coefficient inclusion only
re-witnesses invariance; `φ.hom` is the same fixed linear map). -/
-- blueprint.tex foundations:les — naturality of the layer invariants of `φ`
theorem layerFixedModNatApp_naturality {B C : Rep.{u} k G} (φ : B ⟶ C)
    (U : OpenNormalSubgroup G) {P Q : LayerInfResIndexCat U}
    (h : (Q.obj.unop : Subgroup G) ≤ P.obj.unop) :
    layerFixedModMap B U h ≫ layerFixedModNatApp φ U Q
      = layerFixedModNatApp φ U P ≫ layerFixedModMap C U h := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => Subtype.ext ?_
  rfl

/-- **The natural transformation** `layerFixedMod B U ⟶ layerFixedMod C U`
induced by a `G`-map `φ : B ⟶ C`, componentwise the layer-`V` invariants of `φ`
(`layerFixedModNatApp`).  Naturality is `layerFixedModNatApp_naturality`. -/
-- blueprint.tex foundations:les — natural transformation of layer coefficient functors
@[implicit_reducible]
noncomputable def layerFixedModNat {B C : Rep.{u} k G} (φ : B ⟶ C)
    (U : OpenNormalSubgroup G) : layerFixedMod B U ⟶ layerFixedMod C U where
  app V := layerFixedModNatApp φ U V
  naturality {P Q} f := layerFixedModNatApp_naturality φ U
    (show (Q.obj.unop : Subgroup G) ≤ P.obj.unop from
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)

@[simp]
theorem layerFixedModNat_app {B C : Rep.{u} k G} (φ : B ⟶ C)
    (U : OpenNormalSubgroup G) (V : LayerInfResIndexCat U) :
    (layerFixedModNat φ U).app V = layerFixedModNatApp φ U V := rfl

/-- Compatibility of the induced components with composition of `G`-maps:
`(φ ≫ ψ)`-component factors as `φ`-component then `ψ`-component (functoriality of
`layerQTIForget U V`). -/
-- blueprint.tex foundations:les — functoriality of the layer invariants
theorem layerFixedModNatApp_comp {B C D : Rep.{u} k G} (φ : B ⟶ C) (ψ : C ⟶ D)
    (U : OpenNormalSubgroup G) (V : LayerInfResIndexCat U) :
    layerFixedModNatApp φ U V ≫ layerFixedModNatApp ψ U V
      = layerFixedModNatApp (φ ≫ ψ) U V :=
  (Functor.map_comp (layerQTIForget U V) φ ψ).symm

/-- The induced component of the zero `G`-map is the zero map (the layer
coefficient functor preserves zero morphisms). -/
-- blueprint.tex foundations:les — the layer invariants preserves zero
theorem layerFixedModNatApp_zero {B C : Rep.{u} k G} (U : OpenNormalSubgroup G)
    (V : LayerInfResIndexCat U) :
    layerFixedModNatApp (0 : B ⟶ C) U V = 0 := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => Subtype.ext ?_
  rfl

variable [IsTopologicalGroup G]

/-! ## The contShiftUp-side layer invariants ShortComplex of functors -/

/-- **Componentwise zero-composite** `f_V ≫ g_V = 0` at each layer `V ≤ U`, from
the `G`-level zero-composite `(contShiftUpShortComplex A).zero` pushed through the
layer coefficient functor `layerQTIForget U V`. -/
-- blueprint.tex foundations:les — contShiftUp layer SES zero-composite
theorem contShiftUpLayerSESApp_zero (A : Rep.{u} k G) (U : OpenNormalSubgroup G)
    (V : LayerInfResIndexCat U) :
    layerFixedModNatApp (contShiftUpShortComplex A).f U V
        ≫ layerFixedModNatApp (contShiftUpShortComplex A).g U V = 0 := by
  rw [layerFixedModNatApp_comp, (contShiftUpShortComplex A).zero,
    layerFixedModNatApp_zero]

/-- **The contShiftUp-side layer invariants ShortComplex of functors**
`X₁ = A^V → X₂ = (contInd A)^V → X₃ = (contShiftUp A)^V` over
`LayerInfResIndexCat U`, assembled from the two natural transformations
`layerFixedModNat (contShiftUpShortComplex A).f U` and
`layerFixedModNat (contShiftUpShortComplex A).g U` with the componentwise
zero-composite `contShiftUpLayerSESApp_zero`.  Mirrors `layerInfResSESaDiagram`,
but the continuous-shift SES at whole-quotient `G/V` level. -/
-- blueprint.tex foundations:les — contShiftUp-side layer SES ShortComplex
@[implicit_reducible]
noncomputable def contShiftUpLayerSESDiagram (A : Rep.{u} k G) (U : OpenNormalSubgroup G) :
    ShortComplex (LayerInfResIndexCat U ⥤ ModuleCat.{u} k) :=
  ShortComplex.mk (layerFixedModNat (contShiftUpShortComplex A).f U)
    (layerFixedModNat (contShiftUpShortComplex A).g U) (by
      refine NatTrans.ext (funext fun V => ?_)
      rw [NatTrans.comp_app, Limits.zero_app]
      exact contShiftUpLayerSESApp_zero A U V)

/-- **Levelwise short-exactness of the contShiftUp-side layer SES.**  At each
layer `V ≤ U`, evaluating `contShiftUpLayerSESDiagram` at `V` gives the `forget₂`
(to `ModuleCat k`) of the finite invariants SES `contShiftUpInvariants_shortExact
A V hVc hA h1` (`-4-1`)

  `0 → A^V → (contInd A)^V → (contShiftUp A)^V → 0`,

which is short exact by threading the layer continuous-cohomology supply `h1`
(`H¹_cont(V, res A) = 0`) exactly as `-4-1` does — no strengthening.  Exactness
transports across the forgetful functor via `repForget_exact`; `mono_f` / `epi_g`
transport via `Rep.mono_iff_injective` / `Rep.epi_iff_surjective`. -/
-- blueprint.tex foundations:les — levelwise short-exactness of the contShiftUp layer SES
theorem contShiftUpLayerSESDiagram_shortExact [TopologicalSpace k] [DiscreteTopology k]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (A : Rep.{u} k G) (U : OpenNormalSubgroup G)
    (V : LayerInfResIndexCat U)
    (hVc : IsClosed ((V.obj.unop : Subgroup G) : Set G)) (hA : IsDiscrete A)
    (h1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} (V.obj.unop : Subgroup G).subtype A)))) :
    ((contShiftUpLayerSESDiagram A U).map
        ((CategoryTheory.evaluation (LayerInfResIndexCat U)
          (ModuleCat.{u} k)).obj V)).ShortExact := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have hSE := contShiftUpInvariants_shortExact A (V.obj.unop : Subgroup G) hVc hA h1
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · exact repForget_exact hSE.exact
  · exact (ModuleCat.mono_iff_injective _).2 ((Rep.mono_iff_injective _).1 hSE.mono_f)
  · exact (ModuleCat.epi_iff_surjective _).2 ((Rep.epi_iff_surjective _).1 hSE.epi_g)

end ContinuousCohomology
