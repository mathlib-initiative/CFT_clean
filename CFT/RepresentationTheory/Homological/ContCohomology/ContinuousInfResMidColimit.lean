/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResDiagram

public import CFT.RepresentationTheory.Homological.ContCohomology.CupColimitCont

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerAgreement

public import CFT.RepresentationTheory.Homological.ContCohomology.Colimit

public import Mathlib.CategoryTheory.Filtered.Final

/-!
# Middle-term colimit identification for the continuous inflation–restriction diagram

This module supplies **Part 1 of the colimit iso** of the finite-layer abstract
inflation–restriction diagram `layerInfResDiagram A n U`
(`ContinuousInfResDiagram.lean`): the term-wise identification of the colimit of
its *middle* functor `layerInfResMid A n U` (`V ↦ Hⁿ(G/V, A^V)`) with the
forgotten continuous cohomology of `G`,

    colimit (layerInfResMid A n U)
      ≅ (forgetTopModuleCat k).obj (Hⁿ_cont(G, A)).

## Strategy

The middle functor is `layerInfResMid A n U = (layerInfResIndex U).ι ⋙
finiteLayerSystem A n`, the restriction of the finite-layer inflation system
`finiteLayerSystem A n` along the full subcategory inclusion of the layers
`V ≤ U`.  Two ingredients assemble the iso:

* **Coinitiality (cofinality).**  The `V ≤ U` full subcategory inclusion
  `(layerInfResIndex U).ι` into the filtered index `(OpenNormalSubgroup G)ᵒᵖ` is
  a `Functor.Final` functor: every open normal `V` admits `V ⊓ U ≤ U` (which is
  `≤ V`) below it, so `final_of_exists_of_isFiltered_of_fullyFaithful` applies.
  Hence `Functor.Final.colimitIso` identifies
  `colimit (layerInfResMid A n U) ≅ colimit (finiteLayerSystem A n)`.

* **Continuous↔discrete finite-layer identification.**  The per-layer iso
  `contLayerIso` (`CupColimitCont.lean`) assembles into a natural iso of
  diagrams `finiteLayerSystemCont A n ⋙ forgetTopModuleCat k ≅
  finiteLayerSystem A n` (`finiteLayerContDiscreteNatIso`); combined with the
  `ModuleCat`-level forgotten colimit `isColimit_forget_finiteLayerCocone`
  (`Colimit.lean`, needs `IsDiscrete A`), this identifies
  `colimit (finiteLayerSystem A n)` with `(forgetTopModuleCat k).obj Hⁿ_cont(G, A)`.

The apex `(forgetTopModuleCat k).obj (continuousCohomology n
(discreteModel A))` is definitionally the middle term `X₂` of
`continuousInfResShortComplex A n U hn` (`ContinuousInfResExact.lean`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep TopRep

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep.{u, u, u} k G) (n : ℕ) (U : OpenNormalSubgroup G)

/-- **Coinitiality of the `V ≤ U` layer subcategory.** The full subcategory
inclusion `(layerInfResIndex U).ι : LayerInfResIndexCat U ⥤ (OpenNormalSubgroup
G)ᵒᵖ` on the layers `V ≤ U` is `Functor.Final`: the target index category is
filtered, the inclusion is fully faithful, and every open normal `V` admits the
open normal `V ⊓ U ≤ U` below it (`V ⊓ U ≤ V` gives the morphism), so the
cofinality criterion `final_of_exists_of_isFiltered_of_fullyFaithful` applies. -/
-- blueprint.tex profinite-cohom:colim (the `V ≤ U` subcategory is coinitial/cofinal)
instance layerInfResIndex_ι_final : (layerInfResIndex U).ι.Final := by
  apply Functor.final_of_exists_of_isFiltered_of_fullyFaithful
  intro d
  -- `d = op V`; the layer `V ⊓ U` lies in the subcategory (`≤ U`) and below `V`.
  set V := d.unop with hV
  refine ⟨⟨Opposite.op (V ⊓ U), ?_⟩, ⟨?_⟩⟩
  · -- membership: `(V ⊓ U : Subgroup G) ≤ U`.
    change ((Opposite.op (V ⊓ U)).unop : Subgroup G) ≤ (U : Subgroup G)
    exact_mod_cast (inf_le_right : V ⊓ U ≤ U)
  · -- morphism `d ⟶ op (V ⊓ U)` in `ᵒᵖ`, i.e. `V ⊓ U ≤ V`.
    exact (homOfLE (inf_le_left : V ⊓ U ≤ V)).op

/-- **The natural iso of finite-layer diagrams** `finiteLayerSystemCont A n ⋙
forgetTopModuleCat k ≅ finiteLayerSystem A n`, assembled component-wise from the
per-layer continuous↔discrete cohomology identification `contLayerIso`.
Naturality is the change-of-group intertwining
`contLayerIso_inflation_intertwine`. -/
-- blueprint.tex profinite-cohom:functor-limit (d) / profinite-cohom:colim
noncomputable def finiteLayerContDiscreteNatIso :
    finiteLayerSystemCont A n ⋙ forgetTopModuleCat k ≅ finiteLayerSystem A n :=
  NatIso.ofComponents (fun U => contLayerIso A U n) (by
    intro U V f
    apply ModuleCat.hom_ext
    ext a
    exact (contLayerIso_inflation_intertwine A n f a).symm)

/-- The components of `finiteLayerContDiscreteNatIso` (API lemma): the per-layer
identification `contLayerIso`. -/
@[simp]
theorem finiteLayerContDiscreteNatIso_hom_app (V : (OpenNormalSubgroup G)ᵒᵖ) :
    (finiteLayerContDiscreteNatIso A n).hom.app V = (contLayerIso A V n).hom := by
  simp only [finiteLayerContDiscreteNatIso, NatIso.ofComponents_hom_app]

/-- The inverse components of `finiteLayerContDiscreteNatIso` (API lemma): the inverse of the
per-layer identification `contLayerIso`. -/
@[simp]
theorem finiteLayerContDiscreteNatIso_inv_app (V : (OpenNormalSubgroup G)ᵒᵖ) :
    (finiteLayerContDiscreteNatIso A n).inv.app V = (contLayerIso A V n).inv := by
  simp only [finiteLayerContDiscreteNatIso, NatIso.ofComponents_inv_app]

/-- **Middle-term colimit identification** (Part 1 of the colimit iso of
`layerInfResDiagram A n U`).  For a profinite group `G`, a discrete `G`-module
`A` (`hA : IsDiscrete A`), an open normal `U ⊴ G` and `n : ℕ`, the colimit of the
middle functor `layerInfResMid A n U` (`V ↦ Hⁿ(G/V, A^V)`) is identified with the
forgotten continuous cohomology `(forgetTopModuleCat k).obj Hⁿ_cont(G, A)`.

This is the middle-term component of the short-complex colimit iso assembled in
`triviality-2-3-1-1-1-3-1-1-1-2-4`; its apex is definitionally the middle term
`X₂` of `continuousInfResShortComplex A n U hn`. -/
-- blueprint.tex profinite-cohom:colim (colim Hⁿ(G/V,A^V) ≅ Hⁿ_cont(G,A), middle term)
noncomputable def layerInfResMidColimIso (hA : IsDiscrete A) :
    colimit (layerInfResMid A n U) ≅
      (forgetTopModuleCat k).obj (continuousCohomology n (discreteModel A)) :=
  -- Step 1: cofinality of the `V ≤ U` inclusion.
  (Functor.Final.colimitIso (layerInfResIndex U).ι (finiteLayerSystem A n)) ≪≫
  -- Step 2: continuous↔discrete finite-layer diagram iso.
  (HasColimit.isoOfNatIso (finiteLayerContDiscreteNatIso A n).symm) ≪≫
  -- Step 3: the forgotten `ModuleCat`-level finite-layer colimit.
  (((isColimit_forget_finiteLayerCocone A hA n).some).coconePointUniqueUpToIso
      (colimit.isColimit (finiteLayerSystemCont A n ⋙ forgetTopModuleCat k))).symm

/-- The colimit leg of `layerInfResMidColimIso` at a layer `V ≤ U` (API lemma): the inverse
of the per-layer identification `contLayerIso`, followed by the forgotten continuous inflation
`continuousInf (discreteModel A) n V`. -/
theorem ι_layerInfResMidColimIso_hom (hA : IsDiscrete A) (V : LayerInfResIndexCat U) :
    colimit.ι (layerInfResMid A n U) V ≫ (layerInfResMidColimIso A n U hA).hom
      = (contLayerIso A V.obj n).inv
          ≫ (forgetTopModuleCat k).map
            (continuousInf (discreteModel A) n (V.obj.unop : Subgroup G)) := by
  rw [layerInfResMidColimIso]
  simp only [Iso.trans_hom, Iso.symm_hom]
  change colimit.ι ((layerInfResIndex U).ι ⋙ finiteLayerSystem A n) V ≫ _ = _
  rw [Functor.Final.ι_colimitIso_hom_assoc, HasColimit.ι_isoOfNatIso_hom_assoc,
    colimit.comp_coconePointUniqueUpToIso_inv]
  simp only [Iso.symm_hom, finiteLayerContDiscreteNatIso_inv_app,
    Functor.mapCocone_ι_app, finiteLayerCocone_ι_app]
  rfl

/-! ### Colimit identification of the left (constant) term

The left term functor `layerInfResLeft A n U` of the finite-layer abstract
inflation–restriction diagram is the **constant** functor with value
`Hⁿ(G ⧸ U, A^U) = groupCohomology (Rep.quotientToInvariants A U) n`.  Over the index category
`LayerInfResIndexCat U` — which is *connected*, since the top layer `U` maps to
every layer `V ≤ U` — the colimit of a constant functor is its value.  Composing
with the finite-layer continuous↔ordinary agreement isomorphism
`layerContAgreementIso` identifies that value with the forgotten continuous
cohomology `Hⁿ_cont(G ⧸ U, A^U)`, i.e. the domain of
`continuousInf (discreteModel A) n (U : Subgroup G)` in
`continuousInfResShortComplex`. -/

/-- **Connectedness of the layer index category.** `LayerInfResIndexCat U` (the
full subcategory of `(OpenNormalSubgroup G)ᵒᵖ` on the layers `V ≤ U`) is
connected: it is nonempty (the top layer `U` belongs to it) and, in the opposite
category, the top layer `U` admits a morphism to every layer `V ≤ U`, so any two
layers are joined by the zigzag `V ← U → V'`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — the layer index category is connected
instance isConnected_layerInfResIndexCat :
    IsConnected (LayerInfResIndexCat U) := by
  have : Nonempty (LayerInfResIndexCat U) :=
    ⟨⟨Opposite.op U, le_refl _⟩⟩
  -- The top layer `U`, and its canonical morphism to every layer `V ≤ U`.
  set top : LayerInfResIndexCat U := ⟨Opposite.op U, le_refl _⟩ with htop
  have hmap : ∀ j : LayerInfResIndexCat U, top ⟶ j := by
    intro j
    refine ObjectProperty.homMk (Quiver.Hom.op (homOfLE ?_))
    -- morphism `j.obj.unop ⟶ U` in `OpenNormalSubgroup G`, i.e. `j.obj.unop ≤ U`
    exact fun x hx => j.property hx
  apply zigzag_isConnected
  intro j₁ j₂
  exact Zigzag.of_inv_hom (hmap j₁) (hmap j₂)

/-- **Colimit of the left (constant) term of the layer inf–res diagram.**
The colimit of `layerInfResLeft A n U : LayerInfResIndexCat U ⥤ ModuleCat k`
(the constant functor with value `Hⁿ(G ⧸ U, A^U)`) is identified with the
forgotten continuous cohomology `Hⁿ_cont(G ⧸ U, A^U)` — the domain of the
continuous inflation `continuousInf (discreteModel A) n (U : Subgroup G)` appearing as the left
term of
`continuousInfResShortComplex A n U hn`.

Construction: the colimit of the constant functor over the connected index
category is its constant value `groupCohomology (Rep.quotientToInvariants A U) n`
(`isColimitConstCocone`), which the finite-layer agreement isomorphism
`layerContAgreementIso A U n` matches with the forgotten continuous cohomology. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
--   colim of the constant left term = Hⁿ_cont(G⧸U,A^U)
noncomputable def layerInfResLeftColimIso :
    colimit (layerInfResLeft A n U) ≅
      (forgetTopModuleCat k).obj
        (continuousCohomology n
          ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A))) :=
  (colimit.isColimit (layerInfResLeft A n U)).coconePointUniqueUpToIso
      (isColimitConstCocone (LayerInfResIndexCat U)
        (groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) n)) ≪≫
    (layerContAgreementIso A U n).symm
/-- **Left compatibility square** for the colimit short-complex iso: through the
left/middle term colimit isos, the colimit of the finite-layer inflation natural
transformation `layerInfResInf` matches the forgotten continuous inflation
`(forget).map (continuousInf (discreteModel A) n (U : Subgroup G))`. -/
-- blueprint.tex foundations:inf-res / profinite-cohom:colim (left compatibility square)
theorem layerInfResColimSquareLeft (hA : IsDiscrete A) :
    (layerInfResLeftColimIso A n U).hom
        ≫ (forgetTopModuleCat k).map (continuousInf (discreteModel A) n (U : Subgroup G))
      = colimMap (layerInfResInf A n U) ≫ (layerInfResMidColimIso A n U hA).hom := by
  -- Length (≈50 lines): necessary — the left colimit leg (`hL`; the middle leg is the extracted
  -- `ι_layerInfResMidColimIso_hom`), the identification of the agreement isos with `contLayerIso`
  -- (`hagree`, `hVagree`), and the change-of-group intertwining (`hkey`); each step is one
  -- Mathlib/API lemma. No further general lemma to extract beyond the existing
  -- `contLayerIso_inflation_intertwine`; strategy direct (colimit.hom_ext), not circular.
  have hUN : (U : Subgroup G).Normal := U.isNormal'
  refine colimit.hom_ext (fun V => ?_)
  have hVN : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have hle : (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) := V.property
  -- Left colimit-leg: through the constant-cocone identification (`ι ≫ hom = 𝟙`)
  -- the leg is the inverse of the finite-layer agreement iso.
  have hL : colimit.ι (layerInfResLeft A n U) V ≫ (layerInfResLeftColimIso A n U).hom
      = (layerContAgreementIso A U n).inv := by
    rw [layerInfResLeftColimIso, Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
      colimit.comp_coconePointUniqueUpToIso_hom]
    exact Category.id_comp _
  -- Middle colimit-leg: cofinality ≫ continuous↔discrete diagram iso ≫ forgotten
  -- finite-layer colimit identify the leg with `contLayerIso⁻¹ ≫ forget continuousInf`.
  have hM := ι_layerInfResMidColimIso_hom A n U hA V
  -- Change-of-group intertwining: `contLayerIso` carries the discrete inflation
  -- `inflationMap` to the forgotten continuous inflation `continuousInflationMap`.
  -- The left agreement iso is the layer identification at the top layer `U`.
  have hagree : layerContAgreementIso A U n = contLayerIso A (Opposite.op U) n := by
    have : T2Space G := inferInstance
    rw [contLayerIso_eq_bridgeU]; rfl
  -- The `V`-layer agreement iso coincides with the layer identification `contLayerIso`.
  have hVagree : contLayerIso A V.obj n = layerContAgreementIso A (V.obj.unop) n := by
    have : T2Space G := inferInstance
    rw [contLayerIso_eq_bridgeU]; rfl
  have hkey : (layerContAgreementIso A U n).hom ≫ inflationMap (A := A) hle n
      = (forgetTopModuleCat k).map (continuousInflationMap (discreteModel A) n hle)
          ≫ (layerContAgreementIso A (V.obj.unop) n).hom := by
    rw [hagree, ← hVagree]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun a => ?_
    exact contLayerIso_inflation_intertwine A n ((homOfLE hle).op) a
  have hexp : inflationMap (A := A) hle n
      = (layerContAgreementIso A U n).inv
          ≫ ((forgetTopModuleCat k).map (continuousInflationMap (discreteModel A) n hle)
              ≫ (layerContAgreementIso A (V.obj.unop) n).hom) := (Iso.eq_inv_comp _).2 hkey
  -- The core algebraic identity, proven in a clean (concrete-typed) context so that
  -- the iso/functor cancellations are not obstructed by the colimit-leg object types.
  have hcore : (layerContAgreementIso A U n).inv
        ≫ (forgetTopModuleCat k).map (continuousInf (discreteModel A) n (U : Subgroup G))
      = inflationMap (A := A) hle n ≫ (layerContAgreementIso A (V.obj.unop) n).inv
          ≫ (forgetTopModuleCat k).map
            (continuousInf (discreteModel A) n (V.obj.unop : Subgroup G)) := by
    rw [hexp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Functor.map_comp, continuousInflationMap_comp_continuousInf]
  -- Assemble via the colimit universal property on the leg at `V`.
  rw [ι_colimMap_assoc, layerInfResInf_app, layerInfResInfApp_eq_inflationMap,
    ← Category.assoc, hL, hM, hVagree]
  exact hcore

end ContinuousCohomology
