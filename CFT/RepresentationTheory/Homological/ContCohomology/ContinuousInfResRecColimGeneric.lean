/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResRecColim

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResErrorLayerColimGeneric


/-!
# Coefficient-generic STEP A: transport of the Foundations δ-epi to the layer diagram

This module builds the **coefficient-generic** analogue of the STEP A transport
`exists_epi_errorLayer_groupCohomology_layerKerInfLeft`
(`ContinuousInfResRecColim.lean`), generic in a per-layer coefficient system
`sys : LayerKerInfCoeffSystem U` (`ContinuousInfResRecSESGeneric.lean`).

For any `m : ℕ`, we produce a natural epimorphism
`errorLayerΦ sys U 1 ⋙ Hᵐ(G/U, −) ⟶ layerKerInfLeftΦ U sys m`, i.e. from the
finite-error diagram `V ↦ Hᵐ(G/U, H¹(U/V, Φ V))` onto the generic LEFT term
functor `V ↦ (kerInfShiftKerPcatFunctor (U⧸V) m).obj (Φ V)`.

Per layer `V ≤ U` this is the Foundations δ-epimorphism
`kerInfShiftLeftEpi (Φ V) (U⧸V) m` transported along Noether's third isomorphism
`(G/V)/(U/V) ≅ G/U` — exactly the transport producing `errorLayerΦ sys U 1 V`.
Naturality in the layer transition maps makes it a genuine natural transformation,
hence an epi via `NatTrans.epi_of_epi_app`.

The underlying δ-epi and its change-of-group transport are already
coefficient-generic in the Foundations engine (`kerInfShiftLeftEpi`,
`kerInfShiftLeftEpiNatTrans`, `kerInfShiftLeftEpi_change_square`); only the layer
assembly is redone at `sys.Φ V` / `sys.ι h` instead of `fixedRep A V` /
`fixedIncl h`.

## A-instance

At `sys := fixedRepCoeffSystem U A` the produced epi reduces to the existing
`exists_epi_errorLayer_groupCohomology_layerKerInfLeft A U m` via the
identification isos `errorLayerΦ_fixedRep_iso` and `layerKerInfLeftΦ_fixedRep_iso`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (U : OpenNormalSubgroup G)

/-! ### STEP A (generic): transport of the Foundations δ-epi to the layer diagram -/

-- blueprint.tex foundations:inf-res (Prop. 1.29) — STEP A (generic), change-of-group iso per layer
/-- **Per-layer change-of-group isomorphism** (generic in `sys`) identifying the value of
the finite-error diagram `Hᵐ(G/U, errorLayerObjΦ U 1 sys V)` with the source
`Hᵐ((G/V)/(U/V), conjQuotientRepresentation (Φ V) (U/V) 1)` of the Foundations
δ-epimorphism `kerInfShiftLeftEpi (Φ V) (U/V) m`.  Generic analogue of
`errorLayerLeftCohIso`. -/
@[implicit_reducible]
noncomputable def errorLayerLeftCohIsoΦ (sys : LayerKerInfCoeffSystem (k := k) U) (m : ℕ)
    (V : LayerInfResIndexCat U) :
    (errorLayerΦ U 1 sys ⋙ groupCohomology.functor k (G ⧸ (↑U : Subgroup G)) m).obj V ≅
      haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
      (groupCohomology.functor k
          ((G ⧸ (V.obj.unop : Subgroup G)) ⧸ layerImgQuot U (V.obj.unop : Subgroup G)) m).obj
        (Rep.of (TateCohomology.conjQuotientRepresentation (sys.Φ V)
          (layerImgQuot U (V.obj.unop : Subgroup G)) 1)) :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  -- Noether's third group iso `e_V : (G/V)/(U/V) ≃* G/U` (valid `V ≤ U`).
  let e_V := QuotientGroup.quotientQuotientEquivQuotient (V.obj.unop : Subgroup G)
    (U : Subgroup G) (show (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) from V.property)
  -- Compatible coefficient iso: `Rep.res e_V (errorLayerObjΦ) ≅ Rep.of conjRep` is the
  -- identity on the common carrier, since `errorLayerObjΦ = Rep.of (conjRep ∘ e_V.symm)`.
  let φ : Rep.res e_V.toMonoidHom (errorLayerObjΦ U 1 sys V) ≅
      Rep.of (TateCohomology.conjQuotientRepresentation (sys.Φ V)
        (layerImgQuot U (V.obj.unop : Subgroup G)) 1) :=
    Rep.mkIso <| Representation.Equiv.mk (LinearEquiv.refl k _) <| fun g => by
      refine LinearMap.ext fun x => ?_
      change (TateCohomology.conjQuotientRepresentation (sys.Φ V)
          (layerImgQuot U (V.obj.unop : Subgroup G)) 1) (e_V.symm (e_V g)) x
        = (TateCohomology.conjQuotientRepresentation (sys.Φ V)
          (layerImgQuot U (V.obj.unop : Subgroup G)) 1) g x
      rw [e_V.symm_apply_apply]
  (TateCohomology.groupCohomologyIsoOfCompatiblePair e_V φ m).symm

-- blueprint.tex foundations:inf-res (Prop. 1.29) — STEP A (generic), per-layer transported δ-epi
/-- **Per-layer component of the generic STEP A transported epimorphism.**  The change-of-group
iso `errorLayerLeftCohIsoΦ` composed with the Foundations δ-epimorphism
`kerInfShiftLeftEpi (Φ V) (U/V) m`.  Its codomain is definitionally the generic LEFT-term
value `(layerKerInfLeftΦ U sys m).obj V` (`layerKerInfLeftΦ_obj`). -/
noncomputable def errorLayerLeftEpiAppΦ (sys : LayerKerInfCoeffSystem (k := k) U) (m : ℕ)
    (V : LayerInfResIndexCat U) :
    (errorLayerΦ U 1 sys ⋙ groupCohomology.functor k (G ⧸ (↑U : Subgroup G)) m).obj V ⟶
      (layerKerInfLeftΦ U sys m).obj V :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  (errorLayerLeftCohIsoΦ U sys m V).hom ≫
    TateCohomology.kerInfShiftLeftEpi (sys.Φ V)
      (layerImgQuot U (V.obj.unop : Subgroup G)) m

-- No transparency marker: `epi_comp` is applied to the δ-epi term directly (instance search
-- would unify `kerInfShiftLeftEpi_epi` at instances transparency and miss it).  The residual
-- `(layerKerInfLeftΦ).obj V ≡ kernel (kerInfShiftPcat …)` boundary is Mathlib's
-- `ShortComplex.functorEquivalence.inverse` (annotated `upstream`).
-- blueprint.tex foundations:inf-res (Prop. 1.29) — generic per-layer transported δ-epi is epi
/-- Each per-layer component `errorLayerLeftEpiAppΦ` is an epimorphism: an isomorphism
followed by the Foundations δ-epimorphism `kerInfShiftLeftEpi` (`kerInfShiftLeftEpi_epi`). -/
instance errorLayerLeftEpiAppΦ_epi (sys : LayerKerInfCoeffSystem (k := k) U) (m : ℕ)
    (V : LayerInfResIndexCat U) :
    Epi (errorLayerLeftEpiAppΦ U sys m V) := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  rw [errorLayerLeftEpiAppΦ]
  have : Epi (errorLayerLeftCohIsoΦ U sys m V).hom := inferInstance
  exact epi_comp _ (TateCohomology.kerInfShiftLeftEpi (sys.Φ V)
      (layerImgQuot U (V.obj.unop : Subgroup G)) m)

-- blueprint.tex foundations:inf-res (Prop. 1.29) — STEP A (generic): the layer change map
/-- **The intermediate change-of-group + coefficient-change map on the source-`H¹`
cohomology of the Foundations δ-epi** (generic in `sys`), transporting the layer
transition `V → V'` (`V' ≤ V ≤ U`) onto the `(G/V)/(U/V)`-cohomology side.  Generic
analogue of `errorLayerLeftChangeMid`, with `sys.Φ V` / `sys.ι h` in place of
`fixedRep A V` / `fixedIncl h`. -/
@[implicit_reducible]
noncomputable def errorLayerLeftChangeMidΦ (sys : LayerKerInfCoeffSystem (k := k) U) (m : ℕ)
    {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    (groupCohomology.functor k
        ((G ⧸ (V.obj.unop : Subgroup G)) ⧸ layerImgQuot U (V.obj.unop : Subgroup G)) m).obj
      (Rep.of (TateCohomology.conjQuotientRepresentation (sys.Φ V)
        (layerImgQuot U (V.obj.unop : Subgroup G)) 1)) ⟶
    haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
    (groupCohomology.functor k
        ((G ⧸ (V'.obj.unop : Subgroup G)) ⧸ layerImgQuot U (V'.obj.unop : Subgroup G)) m).obj
      (Rep.of (TateCohomology.conjQuotientRepresentation (sys.Φ V')
        (layerImgQuot U (V'.obj.unop : Subgroup G)) 1)) :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  groupCohomology.map
      (TateCohomology.quotMap
        (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
          (MonoidHom.id G) (by simpa using h))
        (layerImgQuot U (V'.obj.unop : Subgroup G)) (layerImgQuot U (V.obj.unop : Subgroup G))
        (layerImgQuot_le_comap U h))
      (TateCohomology.invSESbChangeτ₃
        (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
          (MonoidHom.id G) (by simpa using h))
        (layerImgQuot U (V'.obj.unop : Subgroup G)) (layerImgQuot U (V.obj.unop : Subgroup G))
        (layerImgQuot_le_comap U h) (sys.Φ V)) m
    ≫ (groupCohomology.functor k
          ((G ⧸ (V'.obj.unop : Subgroup G)) ⧸ layerImgQuot U (V'.obj.unop : Subgroup G)) m).map
        ((TateCohomology.conjQuotientFunctor (layerImgQuot U (V'.obj.unop : Subgroup G)) 1).map
          (sys.ι h))

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **Degree-1 core of the generic domain square** (extracted from
`errorLayerLeftEpiNatTransΦ_domain_square`; generic analogue of
`layerInfResRawInfl_one_eq_conjH1Change_comp`): the generic layer inflation
`layerInfResRawInflΦ` on `H¹(U∕V, Φ V) → H¹(U∕V', Φ V')` is the `H¹` change of group
`conjH1Change` along the tower map followed by the coefficient map `sys.ι h` — both sides one
`groupCohomology.map` (`map_comp` + `map_congr`). -/
theorem layerInfResRawInflΦ_one_eq_conjH1Change_comp (sys : LayerKerInfCoeffSystem (k := k) U)
    {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
    layerInfResRawInflΦ U sys h 1
        = TateCohomology.conjH1Change
            (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
              (MonoidHom.id G) (by simpa using h))
            (layerImgQuot U (V'.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G)) (layerImgQuot_le_comap U h)
            (sys.Φ V)
          ≫ (Rep.resFunctor (layerImgQuot U (V'.obj.unop : Subgroup G)).subtype
                ⋙ groupCohomology.functor k (layerImgQuot U (V'.obj.unop : Subgroup G)) 1).map
              (sys.ι h) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  have hc := groupCohomology.map_comp
    (TateCohomology.qSubgroupRestrict
      (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
        (MonoidHom.id G) (by simpa using h))
      (layerImgQuot U (V'.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G)) (layerImgQuot_le_comap U h))
    (MonoidHom.id (layerImgQuot U (V'.obj.unop : Subgroup G)))
    (TateCohomology.conjH1ChangeCoeff
      (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
        (MonoidHom.id G) (by simpa using h))
      (layerImgQuot U (V'.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G)) (layerImgQuot_le_comap U h)
      (sys.Φ V))
    ((Rep.resFunctor (layerImgQuot U (V'.obj.unop : Subgroup G)).subtype).map
      (sys.ι h)) 1
  rw [layerInfResRawInflΦ, TateCohomology.conjH1Change, Functor.comp_map,
    groupCohomology.functor_map]
  refine Eq.trans ?_ hc
  refine groupCohomology.map_congr ?_ ?_ 1
  · rw [MonoidHom.comp_id]
    ext s
    rw [layerInfResRangeMap_coe, TateCohomology.qSubgroupRestrict_coe]
  · rw [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap, Rep.resMap_hom_toLinearMap,
      TateCohomology.conjH1ChangeCoeff_hom_toLinearMap, coeffInclΦ_hom_toLinearMap,
      LinearMap.comp_id]

-- No transparency marker: the compatible-pair iso is read through `rw` with its `_hom` lemma
-- and the coefficient legs through their `_hom_toLinearMap` lemmas (the route of the
-- `A`-specialised twin `errorLayerLeftEpiNatTrans_domain_square`); seamcheck's residual
-- load-bearing set is Mathlib-only (`Rep.mkIso`, `LinearEquiv.refl`, `groupCohomology`, …).
omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
-- blueprint.tex foundations:inf-res (Prop. 1.29) — STEP A (generic) domain change-of-group square
/-- **Domain square** of the `errorLayerLeftEpiNatTransΦ` naturality (generic in `sys`): the
`Hᵐ(G/U,−)`-image of the layer inflation `errorLayerMapΦ` intertwines the per-layer
change-of-group isos `errorLayerLeftCohIsoΦ` with the `(G/V)/(U/V)`-side layer change map
`errorLayerLeftChangeMidΦ`.  Generic analogue of `errorLayerLeftEpiNatTrans_domain_square`
(same compatible-pair-cohomology-iso proof pattern, with the coefficient identity now
`layerInfResRawInflΦ = conjH1Change ≫ conjQuotientHom (sys.ι h)` at degree 1). -/
theorem errorLayerLeftEpiNatTransΦ_domain_square (sys : LayerKerInfCoeffSystem (k := k) U) (m : ℕ)
    {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    (groupCohomology.functor k (G ⧸ (↑U : Subgroup G)) m).map (errorLayerMapΦ U 1 sys h)
        ≫ (errorLayerLeftCohIsoΦ U sys m V').hom
      = (errorLayerLeftCohIsoΦ U sys m V).hom ≫ errorLayerLeftChangeMidΦ U sys m h := by
  -- Length (≈50 lines after extracting the degree-1 core
  -- `layerInfResRawInflΦ_one_eq_conjH1Change_comp`): necessary — one `map_comp` fusion, then
  -- `map_congr` with two genuinely different goals (the Noether third-iso group homs agree on
  -- `⟦σ⟧`; the coefficient maps agree via the extracted core). Mirrors the `A`-hard-wired
  -- `errorLayerLeftEpiNatTrans_domain_square`; strategy direct, not circular.
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  -- Work with the `.inv`-form equation, where both change-of-group isos are the *forward*
  -- `groupCohomology.map` of a compatible pair (`errorLayerLeftCohIsoΦ = giso.symm`, so
  -- `.inv = giso.hom`); this keeps everything a `groupCohomology.map`, avoiding the
  -- non-`map` `giso.inv`.
  have key : (errorLayerLeftCohIsoΦ U sys m V).inv
        ≫ (groupCohomology.functor k (G ⧸ (↑U : Subgroup G)) m).map (errorLayerMapΦ U 1 sys h)
      = errorLayerLeftChangeMidΦ U sys m h ≫ (errorLayerLeftCohIsoΦ U sys m V').inv := by
    simp only [errorLayerLeftCohIsoΦ, Iso.symm_inv, groupCohomology.functor_map,
      errorLayerLeftChangeMidΦ]
    rw [TateCohomology.groupCohomologyIsoOfCompatiblePair_hom,
      TateCohomology.groupCohomologyIsoOfCompatiblePair_hom]
    change groupCohomology.map _ _ m ≫ groupCohomology.map _ _ m
        = (groupCohomology.map _ _ m ≫ groupCohomology.map _ _ m) ≫ groupCohomology.map _ _ m
    rw [← groupCohomology.map_comp, ← groupCohomology.map_comp, ← groupCohomology.map_comp]
    refine groupCohomology.map_congr ?_ ?_ m
    · -- the two group homs `G/U →* (G/V)/(U/V)` agree: both send `⟦σ⟧ ↦ ⟦⟦σ⟧_V⟧`.
      refine MonoidHom.ext fun x => ?_
      induction x using QuotientGroup.induction_on with
      | H σ =>
        have hV : (QuotientGroup.quotientQuotientEquivQuotient
              (V.obj.unop : Subgroup G) (U : Subgroup G) V.property).symm
              (σ : G ⧸ (U : Subgroup G))
            = (((σ : G ⧸ (V.obj.unop : Subgroup G)) :
                (G ⧸ (V.obj.unop : Subgroup G)) ⧸ layerImgQuot U (V.obj.unop : Subgroup G))) := by
          rw [MulEquiv.symm_apply_eq]
          exact (QuotientGroup.quotientQuotientEquivQuotientAux_mk_mk _ _ V.property σ).symm
        have hV' : (QuotientGroup.quotientQuotientEquivQuotient
              (V'.obj.unop : Subgroup G) (U : Subgroup G) V'.property).symm
              (σ : G ⧸ (U : Subgroup G))
            = (((σ : G ⧸ (V'.obj.unop : Subgroup G)) :
                (G ⧸ (V'.obj.unop : Subgroup G)) ⧸ layerImgQuot U (V'.obj.unop : Subgroup G))) := by
          rw [MulEquiv.symm_apply_eq]
          exact (QuotientGroup.quotientQuotientEquivQuotientAux_mk_mk _ _ V'.property σ).symm
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom, hV, hV',
          TateCohomology.quotMap, QuotientGroup.map_mk, MonoidHom.id_apply]
    · -- Coefficient linear maps agree: `layerInfResRawInflΦ`'s underlying `H¹` inflation vs
      -- `invSESbChangeτ₃` (`= conjH1Change`) followed by `conjQuotientHom (sys.ι h)`.  Reduce
      -- the outer coefficient identity to the degree-1 core identity
      -- `layerInfResRawInflΦ = conjH1Change ≫ conjQuotient-inclusion` (see `hkey`).
      have hkey := layerInfResRawInflΦ_one_eq_conjH1Change_comp U sys h
      -- Both outer coefficient composites act on underlying `H¹`-vectors through the
      -- change-of-group iso legs as the identity, so the claimed linear-map identity is
      -- `hkey` evaluated pointwise.
      rw [Rep.hom_comp_toLinearMap, Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap,
        Rep.resMap_hom_toLinearMap, Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap,
        TateCohomology.compatResSymmHom_hom_toLinearMap,
        TateCohomology.compatResSymmHom_hom_toLinearMap,
        TateCohomology.conjQuotientFunctor_map, TateCohomology.conjQuotientHom_hom,
        TateCohomology.invSESbChangeτ₃_hom_toLinearMap]
      refine LinearMap.ext fun x => ?_
      have hk := congrArg (fun m => (ModuleCat.Hom.hom m) x) hkey
      exact hk
  -- Derive the `.hom`-form goal from `key` purely by `Iso` cancellation lemmas.
  exact (Iso.eq_comp_inv (errorLayerLeftCohIsoΦ U sys m V')).mp
    (((Iso.inv_comp_eq (errorLayerLeftCohIsoΦ U sys m V)).mp key).trans
      (Category.assoc _ _ _).symm)

-- `respectTransparency false`: as in the A-hard-wired codomain square, the δ-epi
-- coefficient-naturality `hnat` and the change square match the folded composite only
-- up to `Normal`-instance/`conjQuotientRepresentation` defeq boundaries.
omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
-- blueprint.tex foundations:inf-res (Prop. 1.29) — STEP A (generic) codomain (δ-epi change) square
/-- **Codomain square** of the `errorLayerLeftEpiNatTransΦ` naturality (generic in `sys`): the
`(G/V)/(U/V)`-side layer change map `errorLayerLeftChangeMidΦ` intertwines the Foundations
δ-epimorphisms `kerInfShiftLeftEpi` with the generic LEFT-term layer transition
`(layerKerInfSCMapΦ U sys m h).τ₁`.  Generic analogue of
`errorLayerLeftEpiNatTrans_codomain_square`: fold the coefficient naturality of
`kerInfShiftLeftEpiNatTrans` on `sys.ι h` with the change-of-group square
`kerInfShiftLeftEpi_change_square`. -/
theorem errorLayerLeftEpiNatTransΦ_codomain_square (sys : LayerKerInfCoeffSystem (k := k) U) (m : ℕ)
    {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
    errorLayerLeftChangeMidΦ U sys m h
        ≫ TateCohomology.kerInfShiftLeftEpi (sys.Φ V')
            (layerImgQuot U (V'.obj.unop : Subgroup G)) m
      = TateCohomology.kerInfShiftLeftEpi (sys.Φ V)
            (layerImgQuot U (V.obj.unop : Subgroup G)) m
        ≫ (layerKerInfSCMapΦ U sys m h).τ₁ := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  -- `(layerKerInfSCMapΦ …).τ₁` reduces (rfl) to the generic LEFT transition
  -- `kerInfShiftKerPcatFunctorChange q … (Φ V) m ≫ (kerInfShiftKerPcatFunctor (U/V') m).map (ι h)`.
  have hτ1 : (layerKerInfSCMapΦ U sys m h).τ₁
      = TateCohomology.kerInfShiftKerPcatFunctorChange
          (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
            (MonoidHom.id G) (by simpa using h))
          (layerImgQuot U (V'.obj.unop : Subgroup G)) (layerImgQuot U (V.obj.unop : Subgroup G))
          (layerImgQuot_le_comap U h) (sys.Φ V) m
        ≫ (TateCohomology.kerInfShiftKerPcatFunctor
            (layerImgQuot U (V'.obj.unop : Subgroup G)) m).map (sys.ι h) := by
    rw [layerKerInfSCMapΦ, ShortComplex.comp_τ₁,
      TateCohomology.kerInflationRecShortComplexChange_τ₁]
    rfl
  rw [hτ1]
  -- Coefficient-naturality of the δ-epi `kerInfShiftLeftEpiNatTrans` on `sys.ι h`.
  have hnat := (TateCohomology.kerInfShiftLeftEpiNatTrans
      (layerImgQuot U (V'.obj.unop : Subgroup G)) m).naturality (sys.ι h)
  rw [TateCohomology.kerInfShiftLeftEpiNatTrans_app,
    TateCohomology.kerInfShiftLeftEpiNatTrans_app, Functor.comp_map] at hnat
  -- Fold: split changeMid into its δ-epi change-of-group leg and its coefficient leg,
  -- move the coefficient leg past the δ-epi via `hnat`, then apply the change-of-group square.
  rw [errorLayerLeftChangeMidΦ, Category.assoc, hnat,
    ← Category.assoc, TateCohomology.kerInfShiftLeftEpi_change_square, Category.assoc]

-- No transparency marker: the squares are folded in their own `kernel (kerInfShiftPcat …)`
-- spelling (`key`), and only the final `exact` crosses the Mathlib-only
-- `(layerKerInfLeftΦ).obj Q ≡ kernel (kerInfShiftPcat …)` boundary (annotated `upstream`).
-- blueprint.tex foundations:inf-res (Prop. 1.29) — STEP A (generic): transport δ-epi to layer
/-- **STEP A (generic): the natural transformation** transporting the Foundations
δ-epimorphism to the U-layer diagram at the coefficient system `sys`,
`app V = errorLayerLeftEpiAppΦ U sys m V`.  Its naturality is the change-of-group
compatibility of the δ-epi with the layer transitions, split through
`errorLayerLeftChangeMidΦ` into the domain square and the codomain square. -/
@[implicit_reducible]
noncomputable def errorLayerLeftEpiNatTransΦ (sys : LayerKerInfCoeffSystem (k := k) U) (m : ℕ) :
    (errorLayerΦ U 1 sys ⋙ groupCohomology.functor k (G ⧸ (↑U : Subgroup G)) m) ⟶
      layerKerInfLeftΦ U sys m where
  app V := errorLayerLeftEpiAppΦ U sys m V
  naturality {P Q} f := by
    have : (P.obj.unop : Subgroup G).Normal := P.obj.unop.isNormal'
    have : (Q.obj.unop : Subgroup G).Normal := Q.obj.unop.isNormal'
    have h : (Q.obj.unop : Subgroup G) ≤ (P.obj.unop : Subgroup G) :=
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx
    change (groupCohomology.functor k (G ⧸ (↑U : Subgroup G)) m).map (errorLayerMapΦ U 1 sys h)
          ≫ errorLayerLeftEpiAppΦ U sys m Q
        = errorLayerLeftEpiAppΦ U sys m P ≫ (layerKerInfSCMapΦ U sys m h).τ₁
    -- Fold the two squares in the `kernel (kerInfShiftPcat …)` spelling the squares are
    -- stated in, then re-associate onto the goal's `(layerKerInfLeftΦ).obj` spelling.
    have key : (groupCohomology.functor k (G ⧸ (↑U : Subgroup G)) m).map (errorLayerMapΦ U 1 sys h)
          ≫ (errorLayerLeftCohIsoΦ U sys m Q).hom ≫ TateCohomology.kerInfShiftLeftEpi (sys.Φ Q)
            (layerImgQuot U (Q.obj.unop : Subgroup G)) m
        = (errorLayerLeftCohIsoΦ U sys m P).hom ≫ TateCohomology.kerInfShiftLeftEpi (sys.Φ P)
            (layerImgQuot U (P.obj.unop : Subgroup G)) m ≫ (layerKerInfSCMapΦ U sys m h).τ₁ := by
      rw [← Category.assoc, errorLayerLeftEpiNatTransΦ_domain_square, Category.assoc,
        errorLayerLeftEpiNatTransΦ_codomain_square]
    simp only [errorLayerLeftEpiAppΦ]
    exact key.trans (Category.assoc _ _ _).symm

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
-- blueprint.tex foundations:inf-res (Prop. 1.29) — STEP A (generic): δ-epi to the layer diagram
/-- **Coefficient-generic STEP A**: a natural epimorphism from the finite-error diagram
`V ↦ Hᵐ(G/U, H¹(U/V, Φ V))` onto the generic LEFT term functor `layerKerInfLeftΦ U sys m`.
Generalises `exists_epi_errorLayer_groupCohomology_layerKerInfLeft` over the coefficient
system `sys`. -/
theorem exists_epi_errorLayerΦ_groupCohomology_layerKerInfLeftΦ
    (sys : LayerKerInfCoeffSystem (k := k) U) (m : ℕ) :
    ∃ τ : (errorLayerΦ U 1 sys ⋙
        groupCohomology.functor k (G ⧸ (↑U : Subgroup G)) m) ⟶ layerKerInfLeftΦ U sys m,
      Epi τ :=
  haveI : ∀ V : LayerInfResIndexCat U, Epi ((errorLayerLeftEpiNatTransΦ U sys m).app V) :=
    fun V => errorLayerLeftEpiAppΦ_epi U sys m V
  ⟨errorLayerLeftEpiNatTransΦ U sys m, NatTrans.epi_of_epi_app _⟩

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **A-instance reduction.**  At `sys := fixedRepCoeffSystem U A`, the coefficient-generic
STEP A epi recovers the existing `A`-hard-wired
`exists_epi_errorLayer_groupCohomology_layerKerInfLeft A U m`: transport the latter's epi
`τ` across the identification isos `errorLayerΦ_fixedRep_iso` (source) and
`layerKerInfLeftΦ_fixedRep_iso` (target).  This shows the generic statement is not a
weakening: at the `A`-instance it is exactly the existing STEP A transport. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — STEP A (generic), A-instance reduction
theorem exists_epi_errorLayerΦ_groupCohomology_layerKerInfLeftΦ_fixedRep
    (A : Rep.{u, u, u} k G) (m : ℕ) :
    ∃ τ : (errorLayerΦ U 1 (fixedRepCoeffSystem U A) ⋙
        groupCohomology.functor k (G ⧸ (↑U : Subgroup G)) m) ⟶
        layerKerInfLeftΦ U (fixedRepCoeffSystem U A) m,
      Epi τ := by
  obtain ⟨τ, hτ⟩ := exists_epi_errorLayer_groupCohomology_layerKerInfLeft A U m
  have := hτ
  refine ⟨(Functor.whiskerRight (errorLayerΦ_fixedRep_iso U 1 A).hom
        (groupCohomology.functor k (G ⧸ (↑U : Subgroup G)) m)) ≫ τ
      ≫ (layerKerInfLeftΦ_fixedRep_iso (m := m) (U := U) A).inv, ?_⟩
  have : Epi (Functor.whiskerRight (errorLayerΦ_fixedRep_iso U 1 A).hom
      (groupCohomology.functor k (G ⧸ (↑U : Subgroup G)) m)) := by
    infer_instance
  have : Epi (layerKerInfLeftΦ_fixedRep_iso (m := m) (U := U) A).inv := by infer_instance
  exact epi_comp _ _

/-! ### Final assembly: coefficient-generic LEFT-term colimit vanishing -/

omit [TopologicalSpace k] [DiscreteTopology k] [TotallyDisconnectedSpace G] in
/-- **Coefficient-generic LEFT-term colimit vanishing** (`ker Pcat` term of the
generic layer recursion SES).  Mirror of `isZero_colimit_layerKerInfLeft`
(`ContinuousInfResRecColim.lean`), generic in the per-layer coefficient system
`sys : LayerKerInfCoeffSystem U`.

Given the coefficient-level colimit vanishing `hcoeff : IsZero (colim errorH1LayerΦ)`,
an epi out of the (zero) STEP C+D source colimit forces the generic LEFT-term
colimit to vanish.

*Placement note.*  The parent task planned this in `ContinuousInfResRecColim.lean`,
but the STEP A epi `exists_epi_errorLayerΦ_groupCohomology_layerKerInfLeftΦ` lives
in this module, which imports `ContinuousInfResRecColim`; placing the assembly
there would create an import cycle.  This module already imports both prerequisite
generic layers (STEP A here + STEP C+D via `ContinuousInfResErrorLayerColimGeneric`),
so it is the faithful home for the assembly.  The `A`-instance
witness `isZero_colimit_layerKerInfLeftΦ_fixedRep` remains in
`ContinuousInfResRecColim.lean`, kept consistent with this generic statement (see
`isZero_colimit_layerKerInfLeftΦ_fixedRep_ofGeneric` below). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — generic LEFT term colimit vanishing
theorem isZero_colimit_layerKerInfLeftΦ (sys : LayerKerInfCoeffSystem (k := k) U)
    (m : ℕ) (hcoeff : IsZero (colimit (errorH1LayerΦ U sys))) :
    IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
      (layerKerInfLeftΦ U sys m)) := by
  -- STEP A: a natural epimorphism from the finite-error diagram
  -- `V ↦ Hᵐ(G/U, H¹(U/V, Φ V))` (= `errorLayerΦ U 1 sys ⋙ Hᵐ(G/U, −)`) onto the
  -- generic LEFT term `layerKerInfLeftΦ U sys m`.
  obtain ⟨τ, hτ⟩ := exists_epi_errorLayerΦ_groupCohomology_layerKerInfLeftΦ U sys m
  -- STEP C+D: the source colimit `colim (errorLayerΦ U 1 sys ⋙ Hᵐ(G/U, −))` is a
  -- zero object — `Hᵐ(G/U, −)` commutes with the filtered colimit (`G/U` finite)
  -- and the coefficient colimit `colim errorH1LayerΦ` vanishes by `hcoeff`.
  have hZ : IsZero (colimit (errorLayerΦ U 1 sys ⋙
      groupCohomology.functor k (G ⧸ (↑U : Subgroup G)) m)) :=
    errorH1LayerΦ_groupCohomology_colim_isZero U sys m hcoeff
  -- STEP B: `colim` is a left adjoint, so it preserves epis; hence `colim.map τ`
  -- is an epi whose *source* is the zero object `hZ`.
  have := hτ
  set g := (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).map τ with hg
  have : Epi g := by rw [hg]; infer_instance
  -- CONCLUDE: an epi out of a zero object forces its target to be a zero object.
  rw [IsZero.iff_id_eq_zero]
  have h1 : g ≫ 𝟙 _ = g ≫ 0 := by
    rw [Category.comp_id, comp_zero]
    exact hZ.eq_zero_of_src g
  exact (cancel_epi g).1 h1

/-- **A-instance reduction of `isZero_colimit_layerKerInfLeftΦ`.**  Confirms that
the generic vanishing recovers the existing `A`-hard-wired
`isZero_colimit_layerKerInfLeft A U m hA hvanish`
(`ContinuousInfResRecColim.lean`) at `sys := fixedRepCoeffSystem U A`.

The coefficient hypothesis is transported from `hvanish 1` via
`isZero_colimit_errorH1Layer` and the identification iso `errorH1LayerΦ_fixedRep_iso`;
the conclusion is transported across the colimit of `layerKerInfLeftΦ_fixedRep_iso`.
This matches — and is derivable from — the existing
`isZero_colimit_layerKerInfLeftΦ_fixedRep`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — generic LEFT vanishing, A-instance reduction
theorem isZero_colimit_layerKerInfLeftΦ_fixedRep_ofGeneric
    (A : Rep.{u, u, u} k G) (m : ℕ) (hA : IsDiscrete A)
    (hvanish : ∀ i : ℕ, 1 ≤ i → i < m + 2 →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
      (layerKerInfLeftΦ U (fixedRepCoeffSystem U A) m)) := by
  -- Transport the `A`-hard-wired coefficient vanishing to the generic hypothesis.
  have hcoeff : IsZero (colimit (errorH1LayerΦ U (fixedRepCoeffSystem U A))) :=
    IsZero.of_iso (isZero_colimit_errorH1Layer A U hA (hvanish 1 (le_refl 1) (by omega)))
      (HasColimit.isoOfNatIso (errorH1LayerΦ_fixedRep_iso U A))
  exact isZero_colimit_layerKerInfLeftΦ U (fixedRepCoeffSystem U A) m hcoeff

end ContinuousCohomology
