/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResRecSES

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResShiftLayerLeft

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResRecSESGeneric

public import CFT.RepresentationTheory.Homological.ContCohomology.FilteredColimitExact

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResErrorLayerColim

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousDimensionShiftIso

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResShiftLayerDeltaNat

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInflationDelta

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerAgreementDelta

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResShiftLayerLeftMatchWholeU

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResInflationIntertwine

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResMidColimit


/-!
# Part 8: colimit assembly of the layer recursive inflation-kernel SES

This module carries out the **AB5 filtered-colimit assembly** of the layer
recursive inflation-kernel short exact sequence
`ContinuousCohomology.layerKerInfRecShortComplex A m U`
(`ContinuousInfResRecSES.lean`), for `n = m + 2`, into the degree-`≥ 2` inflation
kernel colimit vanishing
`IsZero (colim.obj (kernel (layerInfResInf A n U)))`
consumed by `ContinuousCohomology.isZero_colimit_kernel_layerInfResInf_two_le`
(`ContinuousInfResExact.lean`, `sorry -- proof: triviality-…-2-1-1`).

## The reduction (this file, task `triviality-…-2-2-2-2`)

Filtered colimits in `ModuleCat k` are exact (AB5): `colim (J := LayerInfResIndexCat U)`
sends the objectwise-exact `layerKerInfRecShortComplex A m U` to an exact short
complex `colim L → colim M → colim R` in `ModuleCat k`
(`colim_mapShortComplex_exact`, `FilteredColimitExact.lean`, fed the objectwise
exactness `layerKerInfRecShortComplex_eval_exact`).  The middle term is
`colim M = colim.obj (layerKerInfMid A m U) = colim.obj (kernel (layerInfResInf A
(m+2) U))` — exactly the target object.  Given the two outer colimit vanishings
`colim L = 0` and `colim R = 0`, exactness forces `colim M = 0` via
`ShortComplex.Exact.isZero_X₂` (left map is zero because its source is zero, right
map is zero because its target is zero).

This reduction is machine-checked (`lake build`); the two outer vanishings are the
strictly smaller residual obligations, deferred to children:

* `isZero_colimit_layerKerInfLeft` — the **LEFT** (`ker Pcat`) colimit vanishing,
  the `↥U`-side `H¹`-type term killed by the whole-`↥U` intermediate vanishing
  `hvanish` (child `triviality-…-2-2-2-2-1`).
* `isZero_colimit_layerKerInfRight` — the **RIGHT** (per-layer shifted degree-`(m+1)`
  inflation kernel) colimit vanishing, the genuine recursion content
  (child `triviality-…-2-2-2-2-2`).

## Consuming this in `ContinuousInfResExact.lean`

`isZero_colimit_kernel_layerInfResInf_two_le_rec` has exactly the signature of the
`sorry`d `isZero_colimit_kernel_layerInfResInf_two_le`
(`(hn2 : 2 ≤ n) (hA : IsDiscrete A) (hvanish …) : IsZero (colim.obj (kernel
(layerInfResInf A n U)))`), so the discharge task `triviality-…-2-1-1` can relocate
that theorem here / `exact` this lemma.  It lives downstream of the consumed
`layerKerInfRecShortComplex` (which is downstream of `ContinuousInfResExact.lean`),
so it cannot be stated inside `ContinuousInfResExact.lean` itself.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopRep

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Rep.{u, u, u} k G) (U : OpenNormalSubgroup G)

/-! ### STEP A: transport of the Foundations δ-epi to the U-layer diagram

A natural epimorphism from the finite-error diagram
`V ↦ Hᵐ(G/U, H¹(U/V, A^V))` (`errorLayer A U 1 ⋙ groupCohomology.functor k (G/U) m`)
onto the LEFT term functor `layerKerInfLeft A m U`
(`V ↦ kernel (kerInfShiftPcat (A^V) (U⧸V) m)`).  Per layer `V ≤ U` this is the
Foundations δ-epimorphism `kerInfShiftLeftEpi (A^V) (U⧸V) m` (child
`triviality-…-1-1`, `Epi (kerInfShiftLeftEpiNatTrans …)`), whose ambient group
`(G/V)/(U/V)` is identified with `G/U` (fixed across the filtered index) via
Noether's third isomorphism `(G/V)/(U/V) ≅ G/U` — exactly the transport that turns
the source `Hᵐ((G/V)/(U/V), conjQuotientRepresentation (A^V) (U/V) 1)` into the value
`errorLayerObj A U 1 V` of the error-layer functor.  Naturality of this transported
epi in the layer transition maps makes it a genuine natural transformation, hence
an epimorphism of `LayerInfResIndexCat U`-diagrams (`NatTrans.epi_of_epi_app`).

This is the change-of-group transport singled out by the parent task; deferred to
the scaffold child `triviality-…-2-2-2-2-1-2-1`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — STEP A, change-of-group iso per layer
/-- **Per-layer change-of-group isomorphism** identifying the value of the finite-error
diagram `Hᵐ(G/U, errorLayerObj A U 1 V)` with the source `Hᵐ((G/V)/(U/V),
conjQuotientRepresentation (A^V) (U/V) 1)` of the Foundations δ-epimorphism
`kerInfShiftLeftEpi (A^V) (U/V) m`.  It is the change-of-group map on cohomology
`groupCohomology.map (e_V) (𝟙-cast) m` along Noether's third group iso
`e_V : (G/V)/(U/V) ≅ G/U` (`QuotientGroup.quotientQuotientEquivQuotient`, valid `V ≤ U`);
since `e_V` is a group isomorphism and the coefficient map is the identity (`errorLayerObj
A U 1 V = Rep.res e_V.symm (Rep.of conjRep)` is `Rep.res e_V.toMonoidHom`-restricted back to
`Rep.of conjRep`), this `map` is an isomorphism.  Construction recipe (see child
`…-1-2-1-1`): the inverse is `map e_V.symm (𝟙)`; `map e_V ≫ map e_V.symm = map id id = 𝟙`
via `groupCohomology.map_comp` + `TateCohomology.map_hom_congr` (`e_V.comp e_V.symm = id`,
coefficient composite the identity) and symmetrically.  Deferred to child `…-1-2-1-1`. -/
@[implicit_reducible]
noncomputable def errorLayerLeftCohIso (m : ℕ) (V : LayerInfResIndexCat U) :
    (errorLayer A U 1 ⋙ groupCohomology.functor k (G ⧸ (↑U : Subgroup G)) m).obj V ≅
      haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
      (groupCohomology.functor k
          ((G ⧸ (V.obj.unop : Subgroup G)) ⧸ layerImgQuot U (V.obj.unop : Subgroup G)) m).obj
        (Rep.of (TateCohomology.conjQuotientRepresentation
          (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
          (layerImgQuot U (V.obj.unop : Subgroup G)) 1)) :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  -- Noether's third group iso `e_V : (G/V)/(U/V) ≃* G/U` (valid `V ≤ U`).
  let e_V := QuotientGroup.quotientQuotientEquivQuotient (V.obj.unop : Subgroup G)
    (U : Subgroup G) (show (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) from V.property)
  -- Compatible coefficient iso: `Rep.res e_V (errorLayerObj) ≅ Rep.of conjRep` is the
  -- identity on the common carrier, since `errorLayerObj = Rep.of (conjRep ∘ e_V.symm)`
  -- and `e_V.symm ∘ e_V = id` (propositionally, via `symm_apply_apply`).
  let φ : Rep.res e_V.toMonoidHom (errorLayerObj A U 1 V) ≅
      Rep.of (TateCohomology.conjQuotientRepresentation
        (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
        (layerImgQuot U (V.obj.unop : Subgroup G)) 1) :=
    Rep.mkIso <| Representation.Equiv.mk (LinearEquiv.refl k _) <| fun g => by
      refine LinearMap.ext fun x => ?_
      change (TateCohomology.conjQuotientRepresentation
        (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
          (layerImgQuot U (V.obj.unop : Subgroup G)) 1) (e_V.symm (e_V g)) x
        = (TateCohomology.conjQuotientRepresentation
          (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
          (layerImgQuot U (V.obj.unop : Subgroup G)) 1) g x
      rw [e_V.symm_apply_apply]
  -- `groupCohomologyIsoOfCompatiblePair e_V φ m : Hᵐ(conjRep) ≅ Hᵐ(errorLayerObj)`; take `.symm`.
  (TateCohomology.groupCohomologyIsoOfCompatiblePair e_V φ m).symm

-- blueprint.tex foundations:inf-res (Prop. 1.29) — STEP A, per-layer transported δ-epi
/-- **Per-layer component of the STEP A transported epimorphism.**  The change-of-group
iso `errorLayerLeftCohIso` composed with the Foundations δ-epimorphism
`kerInfShiftLeftEpi (A^V) (U/V) m` (child `…-1-1`).  Its codomain
`kernel (kerInfShiftPcat (A^V) (U/V) m)` is definitionally the LEFT-term value
`(layerKerInfLeft A m U).obj V` (`layerKerInfLeftObj_eq`). -/
noncomputable def errorLayerLeftEpiApp (m : ℕ) (V : LayerInfResIndexCat U) :
    (errorLayer A U 1 ⋙ groupCohomology.functor k (G ⧸ (↑U : Subgroup G)) m).obj V ⟶
      (layerKerInfLeft A m U).obj V :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  (errorLayerLeftCohIso A U m V).hom ≫
    TateCohomology.kerInfShiftLeftEpi (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G)) m

-- `respectTransparency false`: the goal's `kerInfShiftLeftEpi …` carries the Normal
-- instance from `errorLayerLeftEpiApp`'s def body, which is only defeq (not syntactic)
-- to the one `kerInfShiftLeftEpi_epi` synthesizes; the found instance is otherwise
-- rejected at default transparency (mirrors `kerInfShiftKerPcatFunctorChange_naturality`).
-- blueprint.tex foundations:inf-res (Prop. 1.29) — per-layer transported δ-epi is epi
/-- Each per-layer component `errorLayerLeftEpiApp` is an epimorphism: an isomorphism
(`errorLayerLeftCohIso`, hence `.hom` epi) followed by the Foundations δ-epimorphism
`kerInfShiftLeftEpi` (`kerInfShiftLeftEpi_epi`). -/
instance errorLayerLeftEpiApp_epi (m : ℕ) (V : LayerInfResIndexCat U) :
    Epi (errorLayerLeftEpiApp A U m V) := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  rw [errorLayerLeftEpiApp]
  have : Epi (errorLayerLeftCohIso A U m V).hom := inferInstance
  have : Epi (TateCohomology.kerInfShiftLeftEpi
    (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G)) m) := inferInstance
  exact epi_comp _ _

-- blueprint.tex foundations:inf-res (Prop. 1.29) — STEP A: the (G/-)/(U/-)-side layer change map
/-- **The intermediate change-of-group + coefficient-inclusion map on the source-`H¹`
cohomology of the Foundations δ-epi**, transporting the layer transition `V → V'`
(`V' ≤ V ≤ U`) onto the `(G/V)/(U/V)`-cohomology side.  Mirrors `layerKerInfLeftMap`
(the codomain transition) one level up, at the *source* `Hᵐ((G∕V)∕(U∕V), H¹(U∕V, A^V))`
of the δ-epi rather than the kernel: the abstract SES-`(b)` change-of-group leg
`invSESbChangeτ₃` (the `H¹(H,A)`-term change map along `q̄ = QuotientGroup.map V' V id`)
followed by the coefficient-inclusion functoriality of the `H¹`-factor functor
`conjQuotientFunctor (U/V') 1` on the whole-quotient inclusion `A^V ↪ A^{V'}`
(`fixedIncl`).  It is the intermediate object of the naturality square of
`errorLayerLeftEpiNatTrans`: the domain (change-of-group iso) square identifies
`Hᵐ(G/U,-)`-inflation with this map (`errorLayerLeftEpiNatTrans_domain_square`), and the
codomain (δ-epi change) square identifies it with `layerKerInfLeftMap`
(`errorLayerLeftEpiNatTrans_codomain_square`). -/
@[implicit_reducible]
noncomputable def errorLayerLeftChangeMid (m : ℕ) {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    (groupCohomology.functor k
        ((G ⧸ (V.obj.unop : Subgroup G)) ⧸ layerImgQuot U (V.obj.unop : Subgroup G)) m).obj
      (Rep.of (TateCohomology.conjQuotientRepresentation
        (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
        (layerImgQuot U (V.obj.unop : Subgroup G)) 1)) ⟶
    haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
    (groupCohomology.functor k
        ((G ⧸ (V'.obj.unop : Subgroup G)) ⧸ layerImgQuot U (V'.obj.unop : Subgroup G)) m).obj
      (Rep.of (TateCohomology.conjQuotientRepresentation
        (Rep.quotientToInvariants A (V'.obj.unop : Subgroup G))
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
        (layerImgQuot_le_comap U h) (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))) m
    ≫ (groupCohomology.functor k
          ((G ⧸ (V'.obj.unop : Subgroup G)) ⧸ layerImgQuot U (V'.obj.unop : Subgroup G)) m).map
        ((TateCohomology.conjQuotientFunctor (layerImgQuot U (V'.obj.unop : Subgroup G)) 1).map
          (fixedIncl (A := A) h))

section FoundationsAPI

variable {k₀ : Type u} [CommRing k₀] {G₁ G₂ : Type u} [Group G₁] [Group G₂]

/-- The underlying linear map of the identity coefficient `conjH1ChangeCoeff` (API lemma, the
spelling consumers rewrite with instead of unfolding the `Rep.ofHom`). -/
theorem _root_.TateCohomology.conjH1ChangeCoeff_hom_toLinearMap (q : G₂ →* G₁)
    (H₂ : Subgroup G₂) (H₁ : Subgroup G₁) (h : H₂ ≤ H₁.comap q) (B : Rep k₀ G₁) :
    (TateCohomology.conjH1ChangeCoeff q H₂ H₁ h B).hom.toLinearMap = LinearMap.id :=
  rfl

/-- The underlying linear map of the right leg `invSESbChangeτ₃` of the SES-`(b)` change is
the `H¹` change-of-group map `conjH1Change` (API lemma, the spelling consumers rewrite with
instead of unfolding the `Rep.ofHom`). -/
theorem _root_.TateCohomology.invSESbChangeτ₃_hom_toLinearMap (q : G₂ →* G₁)
    (H₂ : Subgroup G₂) (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q)
    (B : Rep k₀ G₁) :
    (TateCohomology.invSESbChangeτ₃ q H₂ H₁ h B).hom.toLinearMap
      = (TateCohomology.conjH1Change q H₂ H₁ h B).hom :=
  rfl

end FoundationsAPI

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **Degree-1 core of the domain square** (extracted from
`errorLayerLeftEpiNatTrans_domain_square`): the layer inflation `layerInfResRawInfl` on
`H¹(U∕V, A^V) → H¹(U∕V', A^V')` is the `H¹` change of group `conjH1Change` along the tower map
followed by the coefficient inclusion `fixedIncl h` — both sides one `groupCohomology.map`
(`map_comp` + `map_congr`: the tower group homs agree, the coefficient inclusions agree). -/
theorem layerInfResRawInfl_one_eq_conjH1Change_comp {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
    layerInfResRawInfl A U h 1
        = TateCohomology.conjH1Change
            (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
              (MonoidHom.id G) (by simpa using h))
            (layerImgQuot U (V'.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G)) (layerImgQuot_le_comap U h)
            (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
          ≫ (Rep.resFunctor (layerImgQuot U (V'.obj.unop : Subgroup G)).subtype
                ⋙ groupCohomology.functor k (layerImgQuot U (V'.obj.unop : Subgroup G)) 1).map
              (fixedIncl (A := A) h) := by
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
      (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)))
    ((Rep.resFunctor (layerImgQuot U (V'.obj.unop : Subgroup G)).subtype).map
      (fixedIncl (A := A) h)) 1
  rw [layerInfResRawInfl, TateCohomology.conjH1Change, Functor.comp_map,
    groupCohomology.functor_map]
  refine Eq.trans ?_ hc
  refine groupCohomology.map_congr ?_ ?_ 1
  · rw [MonoidHom.comp_id]
    ext s
    rw [layerInfResRangeMap_coe, TateCohomology.qSubgroupRestrict_coe]
  · rw [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap, Rep.resMap_hom_toLinearMap,
      TateCohomology.conjH1ChangeCoeff_hom_toLinearMap, fixedIncl_hom_toLinearMap,
      LinearMap.comp_id]
    rfl

-- blueprint.tex foundations:inf-res (Prop. 1.29) — STEP A domain (change-of-group iso) square
omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **Domain square** of the `errorLayerLeftEpiNatTrans` naturality: the `Hᵐ(G/U,-)`-image
of the layer inflation `errorLayerMap` intertwines the per-layer change-of-group isos
`errorLayerLeftCohIso` with the `(G∕V)∕(U∕V)`-side layer change map `errorLayerLeftChangeMid`.
This is the compatibility of the compatible-pair cohomology iso
`groupCohomologyIsoOfCompatiblePair` (Noether's third iso `(G/V)/(U/V) ≅ G/U`) with the
change of group `q̄` — the pattern of `deflationLayerCohH2Iso_naturality_inf`
(`groupCohomologyIsoOfCompatiblePair_hom` + `groupCohomology.map_comp` + `map_hom_congr`),
lifted to the `H¹`-source coefficient (where the coefficient identity is
`layerInfResRawInfl` vs `invSESbChangeτ₃`-then-`fixedIncl`, both `H¹` change maps). -/
theorem errorLayerLeftEpiNatTrans_domain_square (m : ℕ) {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    (groupCohomology.functor k (G ⧸ (↑U : Subgroup G)) m).map (errorLayerMap A U 1 h)
        ≫ (errorLayerLeftCohIso A U m V').hom
      = (errorLayerLeftCohIso A U m V).hom ≫ errorLayerLeftChangeMid A U m h := by
  -- Length (≈70 lines after extracting the degree-1 core
  -- `layerInfResRawInfl_one_eq_conjH1Change_comp`): necessary — one `map_comp` fusion, then
  -- `map_congr` with two genuinely different goals (Noether's third-iso group homs agree on
  -- `⟦σ⟧`; the coefficient maps agree via the extracted core). The group-hom goal is the
  -- remaining bulk (two `quotientQuotientEquivQuotient` evaluations); no further general lemma
  -- is reused elsewhere. Strategy direct (work in the `.inv` form, cancel isos), not circular.
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  -- Work with the `.inv`-form equation, where both change-of-group isos are the *forward*
  -- `groupCohomology.map` of a compatible pair (`errorLayerLeftCohIso = giso.symm`, so
  -- `.inv = giso.hom`); this keeps everything a `groupCohomology.map`, avoiding the
  -- non-`map` `giso.inv`.
  have key : (errorLayerLeftCohIso A U m V).inv
        ≫ (groupCohomology.functor k (G ⧸ (↑U : Subgroup G)) m).map (errorLayerMap A U 1 h)
      = errorLayerLeftChangeMid A U m h ≫ (errorLayerLeftCohIso A U m V').inv := by
    simp only [errorLayerLeftCohIso, Iso.symm_inv, groupCohomology.functor_map,
      errorLayerLeftChangeMid]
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
    · -- Coefficient linear maps agree: `layerInfResRawInfl`'s underlying `H¹` inflation vs
      -- `invSESbChangeτ₃` (`= conjH1Change`) followed by `conjQuotientHom (fixedIncl h)`.  Both
      -- the `compatResSymm` legs reduce to the identity (`LinearEquiv.refl`), so this is the
      -- degree-1 identity `layerInfResRawInfl = conjH1Change ≫ conjQuotientHom (fixedIncl h)`
      -- on `H¹(U∕V, A^V) → H¹(U∕V', A^V')` — itself a `map_comp`/`map_hom_congr` at degree 1
      -- (tower group homs `U∕V' → U∕V` agree; coefficient inclusions `A^V ↪ A^V'` agree).
      -- Reduce the outer coefficient identity to the degree-1 core identity
      -- `layerInfResRawInfl = conjH1Change ≫ conjQuotient-inclusion` (see `hkey`).
      have hkey := layerInfResRawInfl_one_eq_conjH1Change_comp A U h
      -- Both outer coefficient composites act on underlying `H¹`-vectors through the
      -- change-of-group iso legs (`compatResSymm`/`mkIso refl`) as the identity, so the
      -- claimed linear-map identity is `hkey` evaluated pointwise.
      rw [Rep.hom_comp_toLinearMap, Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap,
        Rep.resMap_hom_toLinearMap, Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap,
        TateCohomology.compatResSymmHom_hom_toLinearMap,
        TateCohomology.compatResSymmHom_hom_toLinearMap,
        TateCohomology.conjQuotientFunctor_map, TateCohomology.conjQuotientHom_hom,
        TateCohomology.invSESbChangeτ₃_hom_toLinearMap]
      refine LinearMap.ext fun x => ?_
      have hk := congrArg (fun m => (ModuleCat.Hom.hom m) x) hkey
      exact hk
  -- Derive the `.hom`-form goal from `key` purely by `Iso` cancellation lemmas
  -- (`exact` bridges the `functor.obj`/`groupCohomology` defeq).
  exact (Iso.eq_comp_inv (errorLayerLeftCohIso A U m V')).mp
    (((Iso.inv_comp_eq (errorLayerLeftCohIso A U m V)).mp key).trans
      (Category.assoc _ _ _).symm)

-- blueprint.tex foundations:inf-res (Prop. 1.29) — STEP A codomain (δ-epi change) square
-- `respectTransparency false`: the δ-epi coefficient-naturality `hnat` and the change square
-- match the folded composite only up to the `Normal`-instance/`conjQuotientRepresentation`
-- defeq boundaries (mirrors the nat-trans def and `layerKerInfMono_naturality`).
omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **Codomain square** of the `errorLayerLeftEpiNatTrans` naturality: the
`(G∕V)∕(U∕V)`-side layer change map `errorLayerLeftChangeMid` intertwines the Foundations
δ-epimorphisms `kerInfShiftLeftEpi` with the LEFT-term layer transition `layerKerInfLeftMap`.
The LEFT/`(b)`-δ analog of `layerKerInfMono_naturality`'s abstract `core` square: fold the
coefficient naturality of `kerInfShiftLeftEpiNatTrans` (on `fixedIncl`) with the
change-of-group naturality of the δ-epi along `invSESbChange` — the latter reducing (via
`cancel_mono (kernel.ι …)`, `kerInfShiftLeftEpi_comp_ι`, `kerInfShiftKerPcatFunctorChange_comp_ι`)
to the cross-group connecting-map naturality `TateCohomology.map_comm_δ` on the `(b)`-SES
morphism `invSESbChange`. -/
theorem errorLayerLeftEpiNatTrans_codomain_square (m : ℕ) {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
    errorLayerLeftChangeMid A U m h
        ≫ TateCohomology.kerInfShiftLeftEpi (Rep.quotientToInvariants A (V'.obj.unop : Subgroup G))
            (layerImgQuot U (V'.obj.unop : Subgroup G)) m
      = TateCohomology.kerInfShiftLeftEpi (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G)) m
        ≫ layerKerInfLeftMap A m U h := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  -- Coefficient-naturality of the δ-epi `kerInfShiftLeftEpiNatTrans` (over `G∕V'`) on the
  -- coefficient inclusion `fixedIncl h : Res q̄ (A^V) ↪ A^V'`.
  have hnat := (TateCohomology.kerInfShiftLeftEpiNatTrans
      (layerImgQuot U (V'.obj.unop : Subgroup G)) m).naturality (fixedIncl (A := A) h)
  rw [TateCohomology.kerInfShiftLeftEpiNatTrans_app,
    TateCohomology.kerInfShiftLeftEpiNatTrans_app, Functor.comp_map] at hnat
  -- Fold: split the changeMid into its δ-epi change-of-group leg and its coefficient leg,
  -- move the coefficient leg past the δ-epi via `hnat`, then apply the change-of-group
  -- square `kerInfShiftLeftEpi_change_square` (the `(b)`-δ analogue of the mono `core`).
  rw [errorLayerLeftChangeMid, layerKerInfLeftMap, Category.assoc, hnat,
    ← Category.assoc, TateCohomology.kerInfShiftLeftEpi_change_square, Category.assoc]

-- blueprint.tex foundations:inf-res (Prop. 1.29) — STEP A: transport δ-epi to layer diagram
-- `respectTransparency false`: the app codomain `(layerKerInfLeft).obj Q` is only defeq (not
-- syntactic) to `kernel (kerInfShiftPcat …)` that `errorLayerLeftEpiApp`'s body ends on, so the
-- associativity `rw`s need reduced transparency (mirrors `errorLayerLeftEpiApp_epi`).
/-- **STEP A: the natural transformation** transporting the Foundations δ-epimorphism to
the U-layer diagram, `app V = errorLayerLeftEpiApp A U m V`.  Its naturality square is the
change-of-group compatibility of the δ-epi with the layer transition maps
(`errorLayerMap` on the domain side via `Hᵐ(G/U,-)`, `layerKerInfLeftMap` on the codomain
side); split through the intermediate `errorLayerLeftChangeMid` into the domain square
(`errorLayerLeftEpiNatTrans_domain_square`) and the codomain square
(`errorLayerLeftEpiNatTrans_codomain_square`), reassembled here by associativity. -/
noncomputable def errorLayerLeftEpiNatTrans (m : ℕ) :
    (errorLayer A U 1 ⋙ groupCohomology.functor k (G ⧸ (↑U : Subgroup G)) m) ⟶
      layerKerInfLeft A m U where
  app V := errorLayerLeftEpiApp A U m V
  naturality {P Q} f := by
    have : (P.obj.unop : Subgroup G).Normal := P.obj.unop.isNormal'
    have : (Q.obj.unop : Subgroup G).Normal := Q.obj.unop.isNormal'
    have h : (Q.obj.unop : Subgroup G) ≤ (P.obj.unop : Subgroup G) :=
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx
    change (groupCohomology.functor k (G ⧸ (↑U : Subgroup G)) m).map (errorLayerMap A U 1 h)
          ≫ errorLayerLeftEpiApp A U m Q
        = errorLayerLeftEpiApp A U m P ≫ layerKerInfLeftMap A m U h
    simp only [errorLayerLeftEpiApp]
    rw [← Category.assoc,
      errorLayerLeftEpiNatTrans_domain_square, Category.assoc,
      errorLayerLeftEpiNatTrans_codomain_square, ← Category.assoc]

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- The components of `errorLayerLeftEpiNatTrans` (API lemma): the per-layer transported
δ-epimorphism `errorLayerLeftEpiApp`. -/
@[simp]
theorem errorLayerLeftEpiNatTrans_app (m : ℕ) (V : LayerInfResIndexCat U) :
    (errorLayerLeftEpiNatTrans A U m).app V = errorLayerLeftEpiApp A U m V := rfl

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
-- blueprint.tex foundations:inf-res (Prop. 1.29) — STEP A: transport δ-epi to layer diagram
theorem exists_epi_errorLayer_groupCohomology_layerKerInfLeft (m : ℕ) :
    ∃ τ : (errorLayer A U 1 ⋙
        groupCohomology.functor k (G ⧸ (↑U : Subgroup G)) m) ⟶ layerKerInfLeft A m U,
      Epi τ :=
  haveI : ∀ V : LayerInfResIndexCat U, Epi ((errorLayerLeftEpiNatTrans A U m).app V) :=
    fun V => by rw [errorLayerLeftEpiNatTrans_app]; exact errorLayerLeftEpiApp_epi A U m V
  ⟨errorLayerLeftEpiNatTrans A U m, NatTrans.epi_of_epi_app _⟩

/-- **LEFT-term colimit vanishing** (`ker Pcat` term of the layer recursion SES):
the assembly of the STEP A transport residual with the STEP C+D finite-error
colimit vanishing.  See `exists_epi_errorLayer_groupCohomology_layerKerInfLeft`
and `errorH1Layer_groupCohomology_colim_isZero`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — LEFT term colimit vanishing
theorem isZero_colimit_layerKerInfLeft (m : ℕ) (hA : IsDiscrete A)
    (hvanish : ∀ i : ℕ, 1 ≤ i → i < m + 2 →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
      (layerKerInfLeft A m U)) := by
  -- STEP A (the residual transport obligation): a natural epimorphism from the
  -- finite-error diagram `V ↦ Hᵐ(G/U, H¹(U/V, A^V))` (= `errorLayer A U 1 ⋙ Hᵐ(G/U,-)`)
  -- onto the LEFT term `layerKerInfLeft A m U`.
  obtain ⟨τ, hτ⟩ := exists_epi_errorLayer_groupCohomology_layerKerInfLeft A U m
  -- STEP C+D: the source colimit `colim (errorLayer A U 1 ⋙ Hᵐ(G/U,-))` is a zero
  -- object — `Hᵐ(G/U,-)` commutes with the filtered colimit (`G/U` finite) and the
  -- coefficient colimit is `H¹_cont(↥U, res A) = 0` by `hvanish` at `i = 1`.
  have hZ : IsZero (colimit (errorLayer A U 1 ⋙
      groupCohomology.functor k (G ⧸ (↑U : Subgroup G)) m)) :=
    errorH1Layer_groupCohomology_colim_isZero A U hA m
      (hvanish 1 (le_refl 1) (by omega))
  -- STEP B: `colim` is a left adjoint, so it preserves epis; hence `colim.map τ` is
  -- an epi whose *source* is the zero object `hZ`.
  have := hτ
  set g := (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).map τ with hg
  have : Epi g := by rw [hg]; infer_instance
  -- CONCLUDE: an epi out of a zero object forces its target to be a zero object.
  rw [IsZero.iff_id_eq_zero]
  have h1 : g ≫ 𝟙 _ = g ≫ 0 := by
    rw [Category.comp_id, comp_zero]
    exact hZ.eq_zero_of_src g
  exact (cancel_epi g).1 h1

/-- **A-instance of the coefficient-generic LEFT-term colimit vanishing.**

The deliverable requires that the coefficient-generic LEFT-term vanishing reduce,
at the `A`-instance `Φ V := Rep.quotientToInvariants A V` (`fixedRepCoeffSystem U A`), to the
existing `A`-hard-wired statement `isZero_colimit_layerKerInfLeft`.  This lemma
records that reduction: the generic LEFT term functor
`layerKerInfLeftΦ U (fixedRepCoeffSystem U A) m` is identified with the
`A`-hard-wired `layerKerInfLeft A m U` by `layerKerInfLeftΦ_fixedRep_iso`
(`ContinuousInfResRecSESGeneric.lean`), and `IsZero` transports across the
colimit of that iso.  Hence the generic vanishing at the `A`-instance is exactly
the existing vanishing. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — generic LEFT vanishing, A-instance reduction
theorem isZero_colimit_layerKerInfLeftΦ_fixedRep (m : ℕ) (hA : IsDiscrete A)
    (hvanish : ∀ i : ℕ, 1 ≤ i → i < m + 2 →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
      (layerKerInfLeftΦ U (fixedRepCoeffSystem U A) m)) :=
  IsZero.of_iso (isZero_colimit_layerKerInfLeft A U m hA hvanish)
    ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).mapIso
      (layerKerInfLeftΦ_fixedRep_iso (m := m) (U := U) A))

/-- **Colimit-level source δ-bridge** for the RIGHT-term recursion step.  The
colimit over `LayerInfResIndexCat U` of the shifted-coefficient inflation SOURCE
functor `layerInfResShiftLeft B (m+2) U` (per layer `V`,
`Hᵐ⁺²(G⧸V, shiftUp (B^V))`-flavoured source term) is isomorphic to the colimit of
the inflation SOURCE functor at the *continuous* dimension shift
`layerInfResLeft (contShiftUp B) (m+2) U`.

Crucially this is a **colimit-level** identification built from the whole-`↥U`
degree-`1` vanishing `h1` alone (`H¹_cont(↥U, res B) = 0`), NOT from any per-layer
degree-`1` vanishing: the per-layer δ-bridges
`contShiftUpFiniteShiftLeftNatIso` require the per-layer `h1`, which is
provably unavailable from the whole-`↥U` hypothesis (a filtered-colimit vanishing
does not force any term to vanish).  The colimit of the flanking per-layer
degree-`1` cohomology equals `H¹_cont(↥U, res B) = h1 = 0`, and *that* makes the
colimit-level bridge an iso.  Construction deferred to the follow-up child. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — colimit source δ-bridge (from whole-↥U h1)
-- blueprint.tex foundations:dim-shift
@[implicit_reducible]
noncomputable def layerInfResShiftLeftColimIso (B : Rep.{u, u, u} k G) (m : ℕ)
    (hB : IsDiscrete B)
    (h1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res (U : Subgroup G).subtype B)))) :
    (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
        (layerInfResShiftLeft B (m + 2) U) ≅
      (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
        (layerInfResLeft (contShiftUp.{u} B) (m + 2) U) :=
  -- The per-layer source-term δ-bridge `WholeU.contShiftUpFiniteShiftLeftNatIso`
  -- is built from the whole-`↥U` `h1` ALONE: the per-layer degree-`1` vanishing
  -- threaded through the parent chain is vestigial (never used — the finite SES
  -- right-exactness input `H¹(U⧸V, res B) = 0` is derived from the whole-`↥U`
  -- `h1` via `mono_continuousInf`).  The colimit-level bridge is therefore just
  -- `colim.mapIso` of that whole-`↥U` NatIso; no per-layer vanishing is required.
  (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).mapIso
    (WholeU.contShiftUpFiniteShiftLeftNatIso B m U hB h1)

-- blueprint.tex foundations:inf-res (Prop. 1.29) — colimit contShiftUp connecting δ-iso
-- blueprint.tex foundations:dim-shift
/-- **Colimit-level `contShiftUp`-side connecting isomorphism** for `1 ≤ n`:
`colim (layerInfResMid (contShiftUp B) n U) ≅ colim (layerInfResMid B (n+1) U)`.

### Route (revised — whole-group `G` dimension shift, `h1` unused for `1 ≤ n`)

Cofinality of the `V ≤ U` layer subcategory identifies each colimit apex with
whole-group continuous cohomology (`layerInfResMidColimIso`, needs discreteness of
the coefficient — supplied by `isDiscrete_contShiftUp` / `hB`):

* `colim (layerInfResMid (contShiftUp B) n U) ≅ Hⁿ_cont(G, contShiftUp B)`,
* `colim (layerInfResMid B (n+1) U) ≅ Hⁿ⁺¹_cont(G, B)`.

The middle iso is then the **whole-group** connecting map `δ` of the defining
continuous dimension-shift SES `0 → B → contInd B → contShiftUp B → 0`
(`contShiftUpShortComplex_shortExact`); it is an isomorphism because `contInd B`
is `G`-acyclic in the positive degrees `n, n+1 ≥ 1`
(`isZero_continuousCohomology_contInd`, unconditional — no vanishing hypothesis),
so `isIso_δ_of_isZero_continuousCohomology` applies.

### Why the per-layer `contShiftUpLayerδNatIso` and the whole-`↥U` `h1` route fail

The per-layer `contShiftUpLayerδNatIso` (`ContinuousInfResContShiftLayerDeltaNat`)
is *not* usable here: its per-layer components are the connecting maps of the
layer-`V` invariants SES `0 → B^V → (contInd B)^V → (contShiftUp B)^V → 0`
(`contShiftUpInvariants_shortExact`), only exact under the *per-layer* vanishing
`H¹_cont(V, res B) = 0`, which is provably unavailable from the whole-`↥U` `h1`.
The parent (`-4-2`) route proposed rebuilding the iso from `h1` through a
`↥U`-continuous invariants SES, but cofinality forces the two colimit apexes to be
whole-group `Hⁿ_cont(G, ·)`, so the connecting iso is the *whole-group* `δ`, which
is unconditional for `1 ≤ n`; the whole-`↥U` `h1` never enters (and could not: it
is a statement about `↥U`, not `G`).  The `h1` hypothesis is retained in the
signature only to keep the recursion's threading uniform; it is unused here.

### Refutation of the general-`n` statement (`n = 0` is false)

The original signature quantified over all `n` with `h1` alone.  That statement is
**false at `n = 0`**: `H⁰_cont(G, contShiftUp B) ≅ H¹_cont(G, B)` would require the
constants map `B ≅ H⁰(G, contInd B) → H⁰(G, contShiftUp B)` to be zero, i.e.
`B/B^G = 0`, which fails whenever `G` acts nontrivially on `B` (and `h1` at `↥U`
cannot rescue a `G`-level statement).  Hence the hypothesis `hn : 1 ≤ n` was added
(the sole consumer `layerInfResShiftMidColimIso` instantiates `n = m + 2 ≥ 2`, so
it supplies `hn` by `omega`). -/
-- blueprint.tex foundations:dim-shift — whole-group δ-iso, transported across cofinality
noncomputable def contShiftUpLayerδColimIso (B : Rep.{u, u, u} k G) (n : ℕ)
    (hn : 1 ≤ n) (hB : IsDiscrete B)
    (h1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res (U : Subgroup G).subtype B)))) :
    (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
        (layerInfResMid (contShiftUp.{u} B) n U) ≅
      (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
        (layerInfResMid B (n + 1) U) :=
  -- The whole-group `G` connecting map `δ : Hⁿ_cont(G, contShiftUp B) → Hⁿ⁺¹_cont(G, B)`
  -- of `0 → B → contInd B → contShiftUp B → 0` is an iso: `contInd B` is `G`-acyclic
  -- in the positive degrees `n, n+1`.
  have _ := h1
  have hδ : IsIso (δ (contShiftUpShortComplex_shortExact B)
      (isDiscrete_contInd hB) n (n + 1) rfl) :=
    isIso_δ_of_isZero_continuousCohomology (contShiftUpShortComplex_shortExact B)
      (isDiscrete_contInd hB) n
      (isZero_continuousCohomology_contInd hB n hn)
      (isZero_continuousCohomology_contInd hB (n + 1) (by omega))
  layerInfResMidColimIso (contShiftUp.{u} B) n U (isDiscrete_contShiftUp hB) ≪≫
    (forgottenContCohomologyObjIso n (contShiftUp.{u} B)).symm ≪≫
    (@asIso _ _ _ _ (δ (contShiftUpShortComplex_shortExact B)
      (isDiscrete_contInd hB) n (n + 1) rfl) hδ) ≪≫
    forgottenContCohomologyObjIso (n + 1) B ≪≫
    (layerInfResMidColimIso B (n + 1) U hB).symm

/-- The forward map of `contShiftUpLayerδColimIso` (API lemma): the whole-group
dimension-shift connecting map `δ`, conjugated by the cofinality colimit isos
`layerInfResMidColimIso` and the forgotten-cohomology bridges. -/
theorem contShiftUpLayerδColimIso_hom (B : Rep.{u, u, u} k G) (n : ℕ)
    (hn : 1 ≤ n) (hB : IsDiscrete B)
    (h1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res (U : Subgroup G).subtype B)))) :
    (contShiftUpLayerδColimIso U B n hn hB h1).hom
      = (layerInfResMidColimIso (contShiftUp.{u} B) n U (isDiscrete_contShiftUp hB)).hom
        ≫ (forgottenContCohomologyObjIso n (contShiftUp.{u} B)).inv
        ≫ δ (contShiftUpShortComplex_shortExact B) (isDiscrete_contInd hB) n (n + 1) rfl
        ≫ (forgottenContCohomologyObjIso (n + 1) B).hom
        ≫ (layerInfResMidColimIso B (n + 1) U hB).inv := by
  rw [contShiftUpLayerδColimIso]
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom]

-- blueprint.tex foundations:inf-res (Prop. 1.29) — colimit middle δ-bridge (from whole-↥U h1)
-- blueprint.tex foundations:dim-shift
/-- Machine-checked reduction of the middle δ-bridge.  The bridge factors as the
composite of two colimit-level connecting isos through the common target
`colim (layerInfResMid B (m+3) U)`:
* the **finite-shift** half `colim.mapIso (layerInfResShiftδNatIso B (m+2) U)`,
  which is *unconditional* (the finite dimension-shift connecting map
  `shiftUp_δ_G_iso` is an iso for `0 < n` with no vanishing hypothesis), and
* the inverse of the **`contShiftUp`-side** half `contShiftUpLayerδColimIso`,
  the colimit-level connecting iso (discharged in child `-4-2-1` via the
  whole-group `G` dimension-shift `δ`, transported across cofinality; the
  whole-`↥U` `h1` is unused for `1 ≤ n`).
This peels off the completed finite-shift half; the only residual obligation is
the `contShiftUp`-side colimit connecting iso. -/
@[implicit_reducible]
noncomputable def layerInfResShiftMidColimIso (B : Rep.{u, u, u} k G) (m : ℕ)
    (hB : IsDiscrete B)
    (h1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res (U : Subgroup G).subtype B)))) :
    (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
        (layerInfResShiftMid B (m + 2) U) ≅
      (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
        (layerInfResMid (contShiftUp.{u} B) (m + 2) U) :=
  (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).mapIso
      (layerInfResShiftδNatIso B (m + 2) U (by omega)) ≪≫
    (contShiftUpLayerδColimIso U B (m + 2) (by omega) hB h1).symm

/-- **P1 — whole-group reduction of the RIGHT (`contShiftUp`) leg.**  Pure algebra
over the already-proved whole-group left compatibility square
`layerInfResColimSquareLeft` (now upstream in `ContinuousInfResMidColimit`) and
the definitional unfolding of the whole-group δ-bridge `contShiftUpLayerδColimIso`:
the colimit of the inflation at the continuous dimension shift, followed by the
middle δ-bridge, equals the whole-group continuous inflation of `contShiftUp B`
followed by the whole-group dimension-shift connecting map `δ_G`, conjugated by
the term-wise colimit isos.  Consumed by the P3 glue of
`layerInfResShiftInf_colim_intertwine`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — RHS whole-group reduction (P1)
theorem layerInfResInf_contShiftUp_colim_δ_reduce (B : Rep.{u, u, u} k G) (m : ℕ)
    (hB : IsDiscrete B)
    (h1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res (U : Subgroup G).subtype B)))) :
    (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).map
          (layerInfResInf (contShiftUp.{u} B) (m + 2) U)
        ≫ (contShiftUpLayerδColimIso U B (m + 2) (by omega) hB h1).hom
      = (layerInfResLeftColimIso (contShiftUp.{u} B) (m + 2) U).hom
        ≫ (forgetTopModuleCat k).map (continuousInf (discreteModel (contShiftUp.{u} B)) (m + 2)
          (U : Subgroup G))
        ≫ (forgottenContCohomologyObjIso (m + 2) (contShiftUp.{u} B)).inv
        ≫ δ (contShiftUpShortComplex_shortExact B) (isDiscrete_contInd hB) (m + 2) (m + 3) rfl
        ≫ (forgottenContCohomologyObjIso (m + 3) B).hom
        ≫ (layerInfResMidColimIso B (m + 3) U hB).inv := by
  have hsq := layerInfResColimSquareLeft (contShiftUp.{u} B) (m + 2) U
    (isDiscrete_contShiftUp hB)
  rw [contShiftUpLayerδColimIso_hom, colim_map]
  exact ((reassoc_of% hsq) _).symm

-- `backward.isDefEq.respectTransparency false` (as on `contShiftUpFiniteShiftLeftIso_hom_eq`
-- and `contShiftUpInflationIntertwine_app`): keeps the elaborator from `whnf`-ing the
-- colimit object `contShiftUp B = cokernel (contShiftUpHom B)` when reconciling the
-- `.X₁`/`.X₃` short-complex projection forms produced by `continuousInf_comm_δ` with the
-- reduced `B`/`contShiftUp B` forms of the goal.  No transport-API seam covers this junction.
set_option backward.isDefEq.respectTransparency false in
/-- **Step 1 of the P2 per-layer core** (extracted from
`layerInfResShiftInf_colim_δ_source_core`): the whole-`↥U` continuous source composite
(continuous inflation of `contShiftUp B`, then the whole-group dimension-shift connecting map)
is the finite `G ⧸ U` invariants connecting map followed by the continuous inflation of `B`,
conjugated by the forgotten-cohomology and `relInvariantsDiscreteModelIso` bridges — the
inflation-`δ` naturality `continuousInf_comm_δ` whiskered by its flanking bridges. -/
theorem continuousInf_contShiftUp_δ_eq (B : Rep.{u, u, u} k G) (m : ℕ) (hB : IsDiscrete B)
    (h1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res (U : Subgroup G).subtype B)))) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    (forgetTopModuleCat k).map (continuousInf (discreteModel (contShiftUp.{u} B)) (m + 2)
        (U : Subgroup G))
      ≫ (forgottenContCohomologyObjIso (m + 2) (contShiftUp.{u} B)).inv
      ≫ δ (contShiftUpShortComplex_shortExact B) (isDiscrete_contInd hB) (m + 2) (m + 3) rfl
      ≫ (forgottenContCohomologyObjIso (m + 3) B).hom
    = (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ (m + 2)).map
          (relInvariantsDiscreteModelIso (contShiftUp.{u} B) (U : Subgroup G)).hom)
      ≫ (forgottenContCohomologyObjIso (m + 2)
            (Rep.quotientToInvariants (contShiftUp.{u} B) (U : Subgroup G))).inv
      ≫ δ (contShiftUpInvariants_shortExact B (U : Subgroup G)
            U.toOpenSubgroup.isClosed hB h1) (crossInfSourceQ_isDiscrete_X₂ B U)
            (m + 2) (m + 3) rfl
      ≫ (forgottenContCohomologyObjIso (m + 3) (Rep.quotientToInvariants B (U : Subgroup G))).hom
      ≫ (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ (m + 3)).map
          (relInvariantsDiscreteModelIso B (U : Subgroup G)).inv)
      ≫ (forgetTopModuleCat k).map
          (continuousInf (discreteModel B) (m + 3) (U : Subgroup G)) := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have hB' := continuousInf_comm_δ (A := B) (U := U) hB h1 (m + 2)
  simp only [contShiftUpInvariants_X1_eq, contShiftUpInvariants_X3_eq] at hB'
  have key := ((forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ (m + 2)).map
        (relInvariantsDiscreteModelIso (contShiftUp.{u} B) (U : Subgroup G)).hom)
      ≫ (forgottenContCohomologyObjIso (m + 2)
        (Rep.quotientToInvariants (contShiftUp.{u} B) (U : Subgroup G))).inv) ≫=
    (hB' =≫ (forgottenContCohomologyObjIso (m + 2 + 1) B).hom)
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at key
  have hX₃ : (relInvariantsDiscreteModelIso (contShiftUp.{u} B) (U : Subgroup G)).hom
      ≫ (relInvariantsDiscreteModelIso (contShiftUpShortComplex B).X₃ (U : Subgroup G)).inv
      = 𝟙 _ := Iso.hom_inv_id _
  simp only [← Functor.map_comp_assoc, ← Functor.map_comp] at key
  rw [hX₃] at key
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Functor.map_comp] at key
  convert key.symm using 3 <;> rfl

-- `backward.isDefEq.respectTransparency false`: this step sat inside the declared
-- `layerInfResShiftInf_colim_δ_source_core` at `port-source`; extracted, it keeps the marker. The
-- closing `inf_comm_δ` meets the change-of-group iso `layerInfResLeftIso` only up to
-- `groupCohomologyIsoOfCompatiblePair` (verdict `restructured`: its `_hom` lemma is the API).
set_option backward.isDefEq.respectTransparency false in
/-- **V-side inflation-δ compatibility** (extracted from
`layerInfResShiftInf_colim_δ_source_core`; the WholeU analog of
`shiftUpFinite_δ_inflation_comm`, using the sub-quotient SES built from `h1`): the finite
`G ⧸ V` shiftUp connecting map of `B^V`, precomposed with the shifted layer inflation, factors
through the sub-quotient step `WholeU.shiftLeftMoveBLHSStep`, the change-of-group
`layerInfResLeftIso`, and the finite-layer inflation of `B`. -/
theorem layerInfResShiftInfApp_comp_δ (B : Rep.{u, u, u} k G) (m : ℕ)
    (V : LayerInfResIndexCat U) (hB : IsDiscrete B)
    (h1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res (U : Subgroup G).subtype B)))) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI : (U : Subgroup G).Normal := U.isNormal'
    layerInfResShiftInfApp B (m + 2) U V
        ≫ groupCohomology.δ (TateCohomology.shiftUpShortComplex_shortExact
            (Rep.quotientToInvariants B (V.obj.unop : Subgroup G))) (m + 2) (m + 2 + 1) rfl
      = (WholeU.shiftLeftMoveBLHSStep B V.property m
            (V.obj.unop).toOpenSubgroup.isClosed (V.obj.unop).isOpen'
            U.toOpenSubgroup.isClosed U.isOpen' hB h1).hom
        ≫ (layerInfResLeftIso (A := B) V.property (m + 3)).hom
        ≫ inflationMap (A := B) V.property (m + 3) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  have hle : (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) := V.property
  rw [WholeU.shiftLeftMoveBLHSStep_hom]
  have hinf3 : TateCohomology.inf (Rep.quotientToInvariants B (V.obj.unop : Subgroup G))
        ((U : Subgroup G).map (QuotientGroup.mk' (V.obj.unop : Subgroup G))) (m + 3)
      = (layerInfResLeftIso (A := B) hle (m + 3)).hom
          ≫ inflationMap (A := B) hle (m + 3) :=
    (Iso.inv_comp_eq _).mp (inf_comp_layerInfResLeftIso_inv (A := B) hle (m + 3))
  rw [← hinf3]
  exact (TateCohomology.inf_comm_δ (TateCohomology.shiftUpShortComplex_shortExact
      (Rep.quotientToInvariants B (V.obj.unop : Subgroup G)))
      ((U : Subgroup G).map (QuotientGroup.mk' (V.obj.unop : Subgroup G)))
      (WholeU.shiftLeftMoveBLHSStepSES B hle m
        (V.obj.unop).toOpenSubgroup.isClosed (V.obj.unop).isOpen'
        U.toOpenSubgroup.isClosed U.isOpen' hB h1)
      (m + 2) (m + 3) rfl).symm

/-- **Target change-of-group** (extracted from `layerInfResShiftInf_colim_δ_source_core`; the
`hcore` of `layerInfResColimSquareLeft` in `ContinuousInfResMidColimit`): the finite inflation
`B^U → B^V`, threaded through the finite ↔ continuous layer bridges and the cocone maps
`continuousInf`, is `V`-independent. -/
theorem inflationMap_contLayerIso_inv_continuousInf (B : Rep.{u, u, u} k G) (n : ℕ)
    (V : LayerInfResIndexCat U) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI : (U : Subgroup G).Normal := U.isNormal'
    inflationMap (A := B) V.property n ≫ (contLayerIso B V.obj n).inv
        ≫ (forgetTopModuleCat k).map
          (continuousInf (discreteModel B) n (V.obj.unop : Subgroup G))
      = (layerContAgreementIso B U n).inv
        ≫ (forgetTopModuleCat k).map (continuousInf (discreteModel B) n (U : Subgroup G)) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  have : T2Space G := inferInstance
  have hle : (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) := V.property
  have hagree : layerContAgreementIso B U n = contLayerIso B (Opposite.op U) n := by
    rw [contLayerIso_eq_bridgeU]; rfl
  have hVagree : contLayerIso B V.obj n = layerContAgreementIso B (V.obj.unop) n := by
    rw [contLayerIso_eq_bridgeU]; rfl
  have hcore : (layerContAgreementIso B U n).inv
        ≫ (forgetTopModuleCat k).map (continuousInf (discreteModel B) n (U : Subgroup G))
      = inflationMap (A := B) hle n
          ≫ (layerContAgreementIso B (V.obj.unop) n).inv
          ≫ (forgetTopModuleCat k).map
            (continuousInf (discreteModel B) n (V.obj.unop : Subgroup G)) := by
    have hkey : (layerContAgreementIso B U n).hom ≫ inflationMap (A := B) hle n
        = (forgetTopModuleCat k).map (continuousInflationMap (discreteModel B) n hle)
            ≫ (layerContAgreementIso B (V.obj.unop) n).hom := by
      rw [hagree, ← hVagree]
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun a => ?_
      exact contLayerIso_inflation_intertwine B n ((homOfLE hle).op) a
    have hexp : inflationMap (A := B) hle n
        = (layerContAgreementIso B U n).inv
            ≫ ((forgetTopModuleCat k).map (continuousInflationMap (discreteModel B) n hle)
                ≫ (layerContAgreementIso B (V.obj.unop) n).hom) :=
      (Iso.eq_inv_comp _).2 hkey
    rw [hexp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Functor.map_comp, continuousInflationMap_comp_continuousInf]
  rw [hVagree]
  exact hcore.symm

-- `backward.isDefEq.respectTransparency false` (as on `contShiftUpFiniteShiftLeftIso_hom_eq`
-- and `contShiftUpInflationIntertwine_app`): keeps the elaborator from `whnf`-ing the
-- colimit object `contShiftUp B = cokernel (contShiftUpHom B)` when reconciling the
-- `.X₁`/`.X₃` short-complex projection forms produced by `continuousInf_comm_δ` with the
-- reduced `B`/`contShiftUp B` forms of the goal.  No transport-API seam covers this junction.
-- After the extractions only the `hcollapse` step needs it: `shiftLeftMoveBRHS`'s target
-- `groupCohomology (B^U) (m + 3)` meets the δ target `(contShiftUpInvariants …).X₁` at `m + 2 + 1`.
set_option backward.isDefEq.respectTransparency false in
/-- **P2 per-layer core — the h1V-free shift-side identification at a single layer.**
This is the fully-reduced per-layer content of `layerInfResShiftInf_colim_δ_source`
(the crux `sorry`), obtained after the `colimit.hom_ext` assembly cancels all the
colimit universal-property legs (`ι_colimMap`, the left/mid colimit iso legs `hL`,
`hM`).  It states, at a layer `V ≤ U`, that the finite `G⧸V` shifted inflation
`layerInfResShiftInfApp` followed by the finite dimension-shift connecting map
`δ` (of the shift-up SES of `B^V`) and the middle continuous-inflation leg equals
the whole-`↥U` source δ-bridge component `WholeU.contShiftUpFiniteShiftLeftIso`
followed by the *whole-group* source composite (continuous inflation of
`contShiftUp B`, then the whole-group dimension-shift connecting map `δ_G`),
reconciled through the layer/forgotten-cohomology bridge isos.  It consumes only
the whole-`↥U` `h1` (no per-layer `h1V`): the finite right-exactness input
`H¹(U⧸V, res B) = 0` is derived from `h1` inside `WholeU.*`.

Proof route (child `-4-3-2-1`): the whole-group inflation-commutes-with-`δ`
naturality `continuousInf_comm_δ B U hB h1 (m+2)`
(`ContinuousInflationDelta.lean`), reconciled with the finite-layer `δ` through
`layerContAgreementIso_groupCohomologyδ_eq_contδ` and the
`forgottenContCohomologyObjIso` bridges; cf. the already-proved whole-group
analog `continuousInfResShiftStep_comm_left`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) / foundations:dim-shift — P2 per-layer core
theorem layerInfResShiftInf_colim_δ_source_core (B : Rep.{u, u, u} k G) (m : ℕ)
    (V : LayerInfResIndexCat U) (hB : IsDiscrete B)
    (h1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res (U : Subgroup G).subtype B)))) :
    layerInfResShiftInfApp B (m + 2) U V
        ≫ (layerInfResShiftδNatTrans B (m + 2) U).app V
        ≫ (contLayerIso B V.obj (m + 3)).inv
        ≫ (forgetTopModuleCat k).map
          (continuousInf (discreteModel B) (m + 3) (V.obj.unop : Subgroup G))
      = (WholeU.contShiftUpFiniteShiftLeftIso B m U V hB h1).hom
        ≫ (layerContAgreementIso (contShiftUp.{u} B) U (m + 2)).inv
        ≫ (forgetTopModuleCat k).map (continuousInf (discreteModel (contShiftUp.{u} B)) (m + 2)
          (U : Subgroup G))
        ≫ (forgottenContCohomologyObjIso (m + 2) (contShiftUp.{u} B)).inv
        ≫ δ (contShiftUpShortComplex_shortExact B) (isDiscrete_contInd hB) (m + 2) (m + 3) rfl
        ≫ (forgottenContCohomologyObjIso (m + 3) B).hom := by
  -- Length (≈85 lines, half of them comments): after extracting Step 1
  -- (`continuousInf_contShiftUp_δ_eq`), the V-side inflation-δ step
  -- (`layerInfResShiftInfApp_comp_δ`) and the target change of group
  -- (`inflationMap_contLayerIso_inv_continuousInf`), what remains is the assembly: one
  -- δ-bridge rewrite, the `relInvariantsDiscreteModelIso` cancellations of the reshaped bridge
  -- (`hcancel`) and the `shiftLeftMoveBRHS` collapse. No construction is wrong; the strategy is
  -- the direct reduction of the parent's per-layer goal, not circular.
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  -- **Partial reduction (Session 1).** Expose the honest legs of both sides:
  --  * the finite-shift δ NatTrans component is the finite `G ⧸ V` shiftUp δ
  --    (`layerInfResShiftδNatTrans_app`);
  --  * the whole-`↥U` source δ-bridge component `WholeU.contShiftUpFiniteShiftLeftIso`
  --    unfolds (h1V-free) to `shiftLeftMoveBLHSStep.hom ≫ layerInfResLeftIso.hom ≫
  --    shiftLeftMoveBRHS.inv` (`WholeU.contShiftUpFiniteShiftLeftIso_hom_eq`).
  -- The residual identity is discharged by this task; see the module `notes:` for the
  -- full route (Step 1: `continuousInf_comm_δ` + `layerContAgreementIso_groupCohomologyδ_eq_contδ`
  -- to rewrite the whole-`↥U` continuous δ into the finite `G⧸U` δ ≫ `continuousInf B (m+3) U`;
  -- Step 2: the finite layer-`V` → layer-`U` inflation-restriction compatibility via
  -- `continuousInflationMap_comp_continuousInf`).
  rw [layerInfResShiftδNatTrans_app, WholeU.contShiftUpFiniteShiftLeftIso_hom_eq]
  -- **Step 1** (`continuousInf_contShiftUp_δ_eq`): the whole-`↥U` continuous source
  -- composite collapses to the finite `G ⧸ U` invariants connecting map `δ_Q` followed by
  -- `continuousInf B (m+3) U`.
  rw [continuousInf_contShiftUp_δ_eq U B m hB h1]
  -- **Step 2a**: rewrite the continuous invariants `δ_Q` into the finite-layer
  -- `groupCohomology.δ` of the `U`-invariants shiftUp SES, conjugated by the
  -- `forgottenContCohomologyObjIso ≫ layerContAgreementIso` bridges
  -- (`layerContAgreementIso_groupCohomologyδ_eq_contδ`); the leading
  -- `layerContAgreementIso (contShiftUp B) U (m+2)` / `forgottenContCohomologyObjIso` legs
  -- (from `htail`'s `↥U`-source side) and the trailing `forgottenContCohomologyObjIso
  -- (m+3) (Rep.quotientToInvariants B U)` leg cancel against the bridge, leaving a purely finite
  -- group-cohomology inflation-restriction identity (only the structural
  -- `contLayerIso`/`layerContAgreementIso` continuous↔finite layer bridges and
  -- `continuousInf B (m+3) ·` remain).
  rw [← layerContAgreementIso_groupCohomologyδ_eq_contδ B U (m + 2) hB
      (contShiftUpInvariants_shortExact B (U : Subgroup G) U.toOpenSubgroup.isClosed hB h1)
      (crossInfSourceQ_isDiscrete_X₂ B U)]
  -- The `relInvariantsDiscreteModelIso` legs of the reshaped bridge cancel pairwise.
  have hcancel : ∀ (p : ℕ) {X Y : TopRep.{u} k (G ⧸ (U : Subgroup G))} (e : X ≅ Y)
      {W : ModuleCat.{u} k}
      (g : (forgetTopModuleCat k).obj ((ContinuousCohomology.functor k _ p).obj X) ⟶ W),
      (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ p).map e.hom)
        ≫ (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ p).map e.inv) ≫ g
        = g := by
    intro p X Y e W g
    rw [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [Category.assoc, contShiftUpInvariants_X3_eq, contShiftUpInvariants_X1_eq,
    eqToHom_refl, Category.id_comp, Category.comp_id, Iso.inv_hom_id_assoc, hcancel]
  -- **Step 2b** (residual finite crux, deferred to child `-4-3-2-1-1`): the finite
  -- layer-`V` → layer-`U` inflation-restriction compatibility of the finite shiftUp
  -- dimension-shift `δ`s, relating the whole-`G ⧸ V` shiftUp `les_δ` of `B^V` (LHS) to the
  -- `G ⧸ U`-invariants shiftUp `groupCohomology.δ` (RHS) through the sub-quotient step
  -- `WholeU.shiftLeftMoveBLHSStep`, the change-of-group `layerInfResLeftIso`, and the
  -- `↥U` source δ-bridge `shiftLeftMoveBRHS`.  h1V-free (WholeU sub-quotient structure).
  -- The proof has three ingredients, all h1V-free (using only the whole-`↥U` `h1`).
  have : T2Space G := inferInstance
  have hle : (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) := V.property
  -- **(1) V-side inflation-δ compatibility** (the WholeU analog of
  -- `shiftUpFinite_δ_inflation_comm`, using the sub-quotient SES built from `h1`):
  -- the finite `G ⧸ V` shiftUp `les_δ` of `B^V`, precomposed with the shifted layer
  -- inflation, factors through the sub-quotient step `WholeU.shiftLeftMoveBLHSStep`,
  -- the change-of-group `layerInfResLeftIso`, and the finite-layer inflation of `B`.
  have hstep := layerInfResShiftInfApp_comp_δ U B m V hB h1
  -- **(2) RHS δ collapse**: on the `↥U` side, `shiftLeftMoveBRHS(U).inv ≫ δ_U = 𝟙`,
  -- because `shiftLeftMoveBRHS(U).hom` is exactly the `U`-invariants shiftUp connecting
  -- map `groupCohomology.δ` (`shiftLeftMoveBRHS_hom_eq`, and `les_δ = groupCohomology.δ`).
  have hbrhs : (shiftLeftMoveBRHS B m U.toOpenSubgroup.isClosed U.isOpen' hB h1).hom
      = groupCohomology.δ (contShiftUpInvariants_shortExact B (U : Subgroup G)
          U.toOpenSubgroup.isClosed hB h1) (m + 2) (m + 2 + 1) rfl :=
    shiftLeftMoveBRHS_hom_eq B (W := (U : Subgroup G)) m U.toOpenSubgroup.isClosed U.isOpen' hB h1
  have hcollapse : (shiftLeftMoveBRHS B m U.toOpenSubgroup.isClosed U.isOpen' hB h1).inv
        ≫ groupCohomology.δ (contShiftUpInvariants_shortExact B (U : Subgroup G)
          U.toOpenSubgroup.isClosed hB h1) (m + 2) (m + 2 + 1) rfl
      = 𝟙 _ := by
    rw [← hbrhs, Iso.inv_hom_id]
  -- **(3) Target change-of-group** (the `hcore` of `ContinuousInfResMidColimit` at
  -- degree `m + 3`): the finite inflation `B^U → B^V` threaded through the finite ↔
  -- continuous layer bridges and the cocone maps `continuousInf` is `V`-independent.
  -- Assemble: rewrite the LHS via (1), collapse the RHS δ via (2), then close with (3).
  rw [reassoc_of% hstep, reassoc_of% hcollapse]
  have hres : inflationMap (A := B) hle (m + 3)
        ≫ (contLayerIso B V.obj (m + 3)).inv
        ≫ (forgetTopModuleCat k).map
          (continuousInf (discreteModel B) (m + 3) (V.obj.unop : Subgroup G))
      = (layerContAgreementIso B U (m + 2 + 1)).symm.hom
        ≫ (forgetTopModuleCat k).map
          (continuousInf (discreteModel B) (m + 3) (U : Subgroup G)) := by
    rw [Iso.symm_hom]
    exact inflationMap_contLayerIso_inv_continuousInf U B (m + 3) V
  rw [hres]

/-- **P2 — shift-side source identification** (the crux, deferred).  The colimit
of the shifted inflation `layerInfResShiftInf B (m+2) U` followed by the finite
dimension-shift δ-bridge `layerInfResShiftδNatIso B (m+2) U` equals the colimit of
the whole-`↥U` source δ-bridge `WholeU.contShiftUpFiniteShiftLeftNatIso`, followed
by the *whole-group* source composite — the continuous inflation of `contShiftUp
B` and the whole-group dimension-shift connecting map `δ_G` — conjugated by the
term-wise colimit isos.  This is the **LHS shift-side** half of the pre-inversion
commuting square `R`; its RHS is exactly `P1`'s reduced whole-group composite, so
rewriting the main square's RHS with `P1` reduces the whole obligation to this one.

Proof route (child): assemble by `colimit.hom_ext` from the per-layer template
`shiftUpFinite_δ_inflation_comm` / `contShiftUpInflationIntertwine_app`, so that
the flanking per-layer degree-`1` vanishing cancels into the whole-`↥U` `h1` at
the apex (as in `layerInfResShiftLeftColimIso` via
`WholeU.contShiftUpFiniteShiftLeftNatIso`), and combine with the whole-group
inflation-commutes-with-`δ` naturality `continuousInf_comm_δ B U hB h1 (m+2)`.  No
per-layer vanishing is added to the signature; `h1` is the sole `↥U` hypothesis. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — shift-side source identification (P2)
-- blueprint.tex foundations:dim-shift
theorem layerInfResShiftInf_colim_δ_source (B : Rep.{u, u, u} k G) (m : ℕ)
    (hB : IsDiscrete B)
    (h1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res (U : Subgroup G).subtype B)))) :
    (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).map
          (layerInfResShiftInf B (m + 2) U)
        ≫ (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).map
          (layerInfResShiftδNatIso B (m + 2) U (by omega)).hom
      = (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).map
          (WholeU.contShiftUpFiniteShiftLeftNatIso B m U hB h1).hom
        ≫ (layerInfResLeftColimIso (contShiftUp.{u} B) (m + 2) U).hom
        ≫ (forgetTopModuleCat k).map (continuousInf (discreteModel (contShiftUp.{u} B)) (m + 2)
          (U : Subgroup G))
        ≫ (forgottenContCohomologyObjIso (m + 2) (contShiftUp.{u} B)).inv
        ≫ δ (contShiftUpShortComplex_shortExact B) (isDiscrete_contInd hB) (m + 2) (m + 3) rfl
        ≫ (forgottenContCohomologyObjIso (m + 3) B).hom
        ≫ (layerInfResMidColimIso B (m + 3) U hB).inv := by
  -- Length (≈55 lines, mostly comments): necessary — `colimit.hom_ext`, the three colimit legs
  -- (`ι_colimMap`, `hL`, the API lemma `ι_layerInfResMidColimIso_hom`), then the extracted
  -- per-layer core `layerInfResShiftInf_colim_δ_source_core`. Nothing further to extract;
  -- strategy direct, not circular.
  -- **Machine-checked reduction** of the colimit identity to the h1V-free per-layer
  -- core `layerInfResShiftInf_colim_δ_source_core`.  We compute both sides leg-by-leg
  -- against the colimit `ι` over the layers `V ≤ U`: `ι_colimMap` peels the two
  -- `colim.map`s, `hL`/`hM` collapse the flanking left/mid colimit-iso legs, and the
  -- trailing middle δ-bridge inverse cancels against a `cancel_mono` of its `.hom`.
  -- Normalise the ambient colimit functor `colim.map`/`colim.obj` to the primitive
  -- `colimMap`/`colimit` so the universal-property lemmas match on the nose.
  simp only [colim_map, colim_obj]
  refine colimit.hom_ext (fun V => ?_)
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  -- Left colimit-leg (`contShiftUp` side): through the constant-cocone identification.
  have hL : colimit.ι (layerInfResLeft (contShiftUp.{u} B) (m + 2) U) V
        ≫ (layerInfResLeftColimIso (contShiftUp.{u} B) (m + 2) U).hom
      = (layerContAgreementIso (contShiftUp.{u} B) U (m + 2)).inv := by
    rw [layerInfResLeftColimIso, Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
      colimit.comp_coconePointUniqueUpToIso_hom]
    exact Category.id_comp _
  -- Middle colimit-leg at degree `m+3`: cofinality ≫ continuous↔discrete iso ≫ forget.
  have hM := ι_layerInfResMidColimIso_hom B (m + 3) U hB V
  -- Peel all three `colim.map`s to `colimMap`, then the colimit universal-property
  -- legs `ι_colimMap` (LHS shifted inflation + finite δ) and `reassoc_of% hL`
  -- (RHS source δ-bridge + left colimit iso), reducing both sides to per-layer maps.
  rw [ι_colimMap_assoc, ι_colimMap, ι_colimMap_assoc]
  have hLr : ∀ {W : ModuleCat.{u} k}
      (g : (forgetTopModuleCat k).obj
        (continuousCohomology (m + 2)
          ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel (contShiftUp.{u} B)))) ⟶ W),
      colimit.ι (layerInfResLeft (contShiftUp.{u} B) (m + 2) U) V
          ≫ (layerInfResLeftColimIso (contShiftUp.{u} B) (m + 2) U).hom ≫ g
        = (layerContAgreementIso (contShiftUp.{u} B) U (m + 2)).inv ≫ g :=
    fun g => by rw [← Category.assoc]; exact congrArg (· ≫ g) hL
  rw [hLr]
  rw [layerInfResShiftInf_app]
  rw [WholeU.contShiftUpFiniteShiftLeftNatIso_hom_app]
  -- Move the trailing middle δ-bridge inverse to the LHS as its `.hom`, then cancel
  -- the colimit inclusion via `hM`; what remains is exactly the per-layer core.
  -- Append `midColimIso.hom` (a mono) on the right; on the LHS this exposes the
  -- middle colimit leg `colimit.ι ≫ midColimIso.hom` handled by `hM` (the shifted
  -- target `m+2+1` is definitionally `m+3`), on the RHS the `inv ≫ hom` collapses.
  -- Normalise the shifted target degree `m+2+1` to its definitional value `m+3`
  -- (a `change` under `conv`) so the middle colimit leg is type-correct at `m+3`.
  -- Replace the middle colimit inclusion by `hM` transported across `midColimIso`
  -- (`congrArg` avoids a `rw` motive over the definitional degree `m+2+1 = m+3`),
  -- then associate and finish with the h1V-free per-layer core.
  have key' : colimit.ι (layerInfResMid B (m + 2 + 1) U) V
      = ((contLayerIso B V.obj (m + 3)).inv
            ≫ (forgetTopModuleCat k).map
              (continuousInf (discreteModel B) (m + 3) (V.obj.unop : Subgroup G)))
          ≫ (layerInfResMidColimIso B (m + 3) U hB).inv :=
    (Iso.eq_comp_inv (layerInfResMidColimIso B (m + 3) U hB)).mpr hM
  refine (congrArg (fun x => layerInfResShiftInfApp B (m + 2) U V
      ≫ (layerInfResShiftδNatIso B (m + 2) U (by omega)).hom.app V ≫ x) key').trans ?_
  simp only [Category.assoc]
  exact congrArg (· ≫ (layerInfResMidColimIso B (m + 3) U hB).inv)
    (layerInfResShiftInf_colim_δ_source_core U B m V hB h1)

/-- **Colimit-level inflation-intertwining square** for the RIGHT-term recursion
step.  The colimit of the shifted inflation `layerInfResShiftInf B (m+2) U`,
conjugated by the middle δ-bridge `layerInfResShiftMidColimIso`, equals the source
δ-bridge `layerInfResShiftLeftColimIso` followed by the colimit of the inflation
at the continuous dimension shift `layerInfResInf (contShiftUp B) (m+2) U`.

**Machine-checked reduction** (this file): the two flanking colimit-level isos are
unfolded and the middle δ-bridge inverse is moved to the RHS, exposing the
pre-inversion commuting square `R`.  The RHS whole-group leg
`colim(layerInfResInf (contShiftUp B)) ≫ contShiftUpLayerδColimIso.hom` is
discharged by `P1` (`layerInfResInf_contShiftUp_colim_δ_reduce`, sorry-free); the
residual LHS shift-side leg is exactly `P2`
(`layerInfResShiftInf_colim_δ_source`, deferred to child `-4-3-2`).  The glue that
combines them and cancels the middle δ-bridge is verified here by `lake build`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — colimit inflation-intertwining square
theorem layerInfResShiftInf_colim_intertwine (B : Rep.{u, u, u} k G) (m : ℕ)
    (hB : IsDiscrete B)
    (h1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res (U : Subgroup G).subtype B)))) :
    (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).map
          (layerInfResShiftInf B (m + 2) U)
        ≫ (layerInfResShiftMidColimIso U B m hB h1).hom
      = (layerInfResShiftLeftColimIso U B m hB h1).hom
        ≫ (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).map
          (layerInfResInf (contShiftUp.{u} B) (m + 2) U) := by
  simp only [layerInfResShiftMidColimIso, layerInfResShiftLeftColimIso,
    Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom]
  have hR : (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).map
          (layerInfResShiftInf B (m + 2) U)
        ≫ (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).map
          (layerInfResShiftδNatIso B (m + 2) U (by omega)).hom
      = ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).map
            (WholeU.contShiftUpFiniteShiftLeftNatIso B m U hB h1).hom
          ≫ (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).map
            (layerInfResInf (contShiftUp.{u} B) (m + 2) U))
        ≫ (contShiftUpLayerδColimIso U B (m + 2) (by omega) hB h1).hom := by
    rw [Category.assoc, layerInfResInf_contShiftUp_colim_δ_reduce U B m hB h1]
    exact layerInfResShiftInf_colim_δ_source U B m hB h1
  rw [reassoc_of% hR, Iso.hom_inv_id, Category.comp_id]

/-- **Colimit-level dimension-shift bridge** for the RIGHT-term recursion step.
Unlike the (impossible) per-layer form, this identifies the colimit of the RIGHT
term `layerKerInfRight B (m+1) U` with the colimit of the MIDDLE term at the
continuous dimension shift `layerKerInfMid (contShiftUp B) m U` using the
whole-`↥U` degree-`1` vanishing `h1` alone.

Route (all machine-checked here; only the flanking colimit-level δ-bridges are
deferred):
* `colim (layerKerInfRight B (m+1) U) ≅ colim (kernel (layerInfResShiftInf B (m+2) U))`
  by `colim.mapIso` of the hypothesis-free `layerKerInfRightKernelIso`;
* `colim (kernel f) ≅ kernel (colim f)` for the shifted inflation, since filtered
  colimits in `ModuleCat k` preserve kernels (AB5, `PreservesKernel.iso`);
* `kernel (colim shiftInf) ≅ kernel (colim inf)` via `kernel.mapIso` of the
  colimit-level intertwining square, whose flanking source/mid isos are the
  colimit-level δ-bridges (isos because the colimit of the flanking per-layer
  degree-`1` cohomology equals `H¹_cont(↥U, res B) = h1 = 0`);
* `kernel (colim inf) ≅ colim (kernel inf) = colim (layerKerInfMid (contShiftUp B) m U)`
  by the inverse `PreservesKernel.iso`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
--   colimit RIGHT(B,m+1) ≅ MID(contShiftUp B,m) bridge
noncomputable def layerKerInfRightSuccMidColimIso (B : Rep.{u, u, u} k G) (m : ℕ)
    (hB : IsDiscrete B)
    (h1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res (U : Subgroup G).subtype B)))) :
    (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
        (layerKerInfRight B (m + 1) U) ≅
      (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
        (layerKerInfMid (contShiftUp.{u} B) m U) :=
  (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).mapIso
      (layerKerInfRightKernelIso B U m) ≪≫
    PreservesKernel.iso (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k))
      (layerInfResShiftInf B (m + 2) U) ≪≫
    kernel.mapIso
      (f := (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).map
        (layerInfResShiftInf B (m + 2) U))
      (f' := (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).map
        (layerInfResInf (contShiftUp.{u} B) (m + 2) U))
      (p := layerInfResShiftLeftColimIso U B m hB h1)
      (q := layerInfResShiftMidColimIso U B m hB h1)
      (w := layerInfResShiftInf_colim_intertwine U B m hB h1) ≪≫
    (PreservesKernel.iso (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k))
      (layerInfResInf (contShiftUp.{u} B) (m + 2) U)).symm

/-- **Coefficient-generalised RIGHT-term colimit vanishing**, the strong-induction
carrier of the recursion step.  For every discrete coefficient `B` and every
degree `m`, under the whole-`↥U` intermediate vanishing `hvanish` (degrees
`1 ≤ i < m + 2`), the colimit of the RIGHT term `layerKerInfRight B m U` is a zero
object.

Proof by (structural) induction on the degree `m`, generalised over the
coefficient `B`:
* `m = 0`: the RIGHT term is the *degree-`1`* per-layer shifted inflation kernel,
  which is levelwise a zero object unconditionally
  (`isZero_kerInflationFunctor_obj_one`), so the whole functor is a zero object of
  the functor category and the additive `colim` preserves it — the same base case
  as `isZero_colimit_layerKerInfRight`.
* `m + 1`: apply the layer recursion SES at the continuous dimension shift
  `contShiftUp B` in degree `m`.  AB5 filtered-colimit exactness
  (`colim_mapShortComplex_exact`) turns the objectwise-exact SES into an exact
  colimit short complex whose MIDDLE term `colim (layerKerInfMid (contShiftUp B) m U)`
  vanishes because its LEFT colimit vanishes (`isZero_colimit_layerKerInfLeft`) and
  its RIGHT colimit vanishes (the induction hypothesis `ih` at `contShiftUp B`).
  The colimit-level dimension-shift bridge `layerKerInfRightSuccMidColimIso`
  (consuming only the whole-`↥U` degree-`1` vanishing `hvanish 1`) identifies this
  middle colimit with `colim (layerKerInfRight B (m+1) U)`.  The shifted intermediate
  vanishing `hvB'` is supplied by the degree-shift transfer
  `hvanish_contShiftUp_transfer`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — RIGHT term colimit vanishing, degree induction
theorem isZero_colimit_layerKerInfRight_aux (B : Rep.{u, u, u} k G) (m : ℕ)
    (hB : IsDiscrete B)
    (hvanish : ∀ i : ℕ, 1 ≤ i → i < m + 2 →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res (U : Subgroup G).subtype B)))) :
    IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
      (layerKerInfRight B m U)) := by
  induction m generalizing B with
  | zero =>
    -- Base case: degree-`1` per-layer shifted inflation kernel is levelwise zero.
    refine Functor.map_isZero _ ?_
    rw [Functor.isZero_iff]
    intro V
    have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    exact TateCohomology.isZero_kerInflationFunctor_obj_one _ _
  | succ m ih =>
    -- Shift the coefficient to `contShiftUp B` and transfer the vanishing one degree.
    have hB' : IsDiscrete (contShiftUp.{u} B) := isDiscrete_contShiftUp hB
    have hvB' : ∀ i : ℕ, 1 ≤ i → i < m + 2 →
        IsZero (continuousCohomology i
          (discreteModel (Rep.res (U : Subgroup G).subtype (contShiftUp.{u} B)))) :=
      hvanish_contShiftUp_transfer B (U : Subgroup G) hB
        (OpenNormalSubgroup.isClosed_coe U) (m + 2) hvanish
    -- AB5: the colimit of the objectwise-exact recursion SES at `contShiftUp B`
    -- (degree `m`) is exact.
    have hExact := colim_mapShortComplex_exact
      (layerKerInfRecShortComplex (contShiftUp.{u} B) m U)
      (layerKerInfRecShortComplex_eval_exact (contShiftUp.{u} B) m U)
    have hLeft := isZero_colimit_layerKerInfLeft (contShiftUp.{u} B) U m hB' hvB'
    have hRight := ih (contShiftUp.{u} B) hB' hvB'
    have hf0 : ((layerKerInfRecShortComplex (contShiftUp.{u} B) m U).map
        (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k))).f = 0 :=
      hLeft.eq_of_src _ _
    have hg0 : ((layerKerInfRecShortComplex (contShiftUp.{u} B) m U).map
        (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k))).g = 0 :=
      hRight.eq_of_tgt _ _
    have hMid : IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
        (layerKerInfMid (contShiftUp.{u} B) m U)) := hExact.isZero_X₂ hf0 hg0
    -- Bridge the shifted MIDDLE colimit back to the degree-`(m+1)` RIGHT colimit.
    -- The bridge is COLIMIT-level and consumes only the whole-`↥U` degree-`1`
    -- vanishing `hvanish 1` (no per-layer vanishing enters the recursion).
    exact IsZero.of_iso hMid
      (layerKerInfRightSuccMidColimIso U B m hB (hvanish 1 (le_refl 1) (by omega)))

/-- **Recursion step (`m ≥ 1`) of the RIGHT-term colimit vanishing.**

The genuine recursive content of `isZero_colimit_layerKerInfRight`: for the
degree-`(m+2)` per-layer shifted inflation kernel (`layerKerInfRight A (m+1) U`,
per layer `V`, `(kerInflationFunctor (U⧸V) (m+2)).obj (shiftUp (A^V))`, degree
`m + 2 ≥ 2`), the colimit over `LayerInfResIndexCat U` vanishes under the
whole-`↥U` intermediate vanishing `hvanish` (degrees `1 ≤ i < m + 3`).

Unlike the base case `m = 0` (handled inline in `isZero_colimit_layerKerInfRight`
by the *unconditional* degree-`1` inflation-kernel vanishing
`isZero_kerInflationFunctor_obj_one`), here the levelwise inflation is not mono, so
the kernel is nonzero pointwise and the colimit-level recursion must be argued.
Route (a) of the parent task: an induction on the degree at the per-layer-shifted
term (mirror the `∀ B` generalisation of `layerInfResDiagram_homology_colim_isZero`),
re-supplying the shifted intermediate vanishing — the per-layer shift
`shiftUp (A^V)` is *not* `(shiftUp A)^V`, so this is not literally an instance of
`isZero_colimit_kernel_layerInfResInf` at `shiftUp A`.  Deferred to
`triviality-…-2-2-2-2-2-1`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — RIGHT term colimit vanishing, recursion step
theorem isZero_colimit_layerKerInfRight_succ (m : ℕ) (hA : IsDiscrete A)
    (hvanish : ∀ i : ℕ, 1 ≤ i → i < (m + 1) + 2 →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
      (layerKerInfRight A (m + 1) U)) :=
  -- Specialise the degree-induction carrier at degree `m + 1`; the shifted
  -- intermediate vanishings are re-supplied inside `isZero_colimit_layerKerInfRight_aux`.
  isZero_colimit_layerKerInfRight_aux U A (m + 1) hA hvanish

/-- **RIGHT-term colimit vanishing** (per-layer shifted inflation kernel of the
layer recursion SES).

The filtered colimit over `LayerInfResIndexCat U` of the RIGHT term functor
`layerKerInfRight A m U` (per layer `V`, `(kerInflationFunctor (U⧸V) (m+1)).obj
(shiftUp (A^V)) = kernel (inf (shiftUp (A^V)) (U⧸V) (m+1))`) is a zero object under
the whole-`↥U` intermediate vanishing `hvanish`.

Proof by cases on the degree `m + 1`.  For `m = 0` the RIGHT term is the
degree-`1` inflation kernel `ker (inf (shiftUp (A^V)) (U⧸V) 1)`, which is a zero
object at *every* layer without any hypothesis (`isZero_kerInflationFunctor_obj_one`,
since `inf ·  1` is mono), so the whole functor is a zero object of the functor
category (`Functor.isZero_iff`) and the additive `colim` preserves it.  For
`m = m' + 1` the levelwise inflation is not mono and the genuine colimit-level
recursion is deferred to `isZero_colimit_layerKerInfRight_succ`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — RIGHT term colimit vanishing
theorem isZero_colimit_layerKerInfRight (m : ℕ) (hA : IsDiscrete A)
    (hvanish : ∀ i : ℕ, 1 ≤ i → i < m + 2 →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
      (layerKerInfRight A m U)) := by
  -- Base case `m = 0`: the RIGHT term is the *degree-`1`* per-layer shifted
  -- inflation kernel, which is levelwise a zero object unconditionally
  -- (`isZero_kerInflationFunctor_obj_one` — `inf (shiftUp (A^V)) (U⧸V) 1` is mono),
  -- so the whole functor is a zero object of the functor category (`Functor.isZero_iff`)
  -- and the additive `colim` sends it to a zero object.
  -- Step case `m = m' + 1`: the genuine recursion, deferred to
  -- `isZero_colimit_layerKerInfRight_succ`.
  obtain _ | m := m
  · refine Functor.map_isZero _ ?_
    rw [Functor.isZero_iff]
    intro V
    have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    exact TateCohomology.isZero_kerInflationFunctor_obj_one _ _
  · exact isZero_colimit_layerKerInfRight_succ A U m hA hvanish

/-- **Degree `≥ 2` inflation-kernel colimit vanishing, colimit-recursion form.**

For `2 ≤ n`, under the whole-`↥U` intermediate vanishing `hvanish`, the filtered
colimit of the inflation-kernel diagram `kernel (layerInfResInf A n U)` over
`LayerInfResIndexCat U` is a zero object.

Proof: write `n = m + 2` and apply the AB5 filtered-colimit-exactness bridge
`colim_mapShortComplex_exact` to the objectwise-exact layer recursion SES
`layerKerInfRecShortComplex A m U`.  The middle term is definitionally
`colim.obj (kernel (layerInfResInf A (m+2) U))`; the exact colimit short complex
`colim L → colim M → colim R` then has zero middle term (`Exact.isZero_X₂`), since
`colim L = 0` (`isZero_colimit_layerKerInfLeft`) makes its left leg zero and
`colim R = 0` (`isZero_colimit_layerKerInfRight`) makes its right leg zero.

This is precisely the statement of the `sorry`d
`isZero_colimit_kernel_layerInfResInf_two_le` (`ContinuousInfResExact.lean`),
exported downstream of the consumed recursion SES. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — degree ≥ 2 inflation-kernel colimit vanishing
theorem isZero_colimit_kernel_layerInfResInf_two_le_rec (n : ℕ) (hn2 : 2 ≤ n)
    (hA : IsDiscrete A)
    (hvanish : ∀ i : ℕ, 1 ≤ i → i < n →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
      (kernel (layerInfResInf A n U))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  -- AB5: the colimit of the objectwise-exact recursion SES is exact.
  have hExact := colim_mapShortComplex_exact (layerKerInfRecShortComplex A m U)
    (layerKerInfRecShortComplex_eval_exact A m U)
  -- Both outer colimit terms vanish (the residual obligations).
  have hLeft := isZero_colimit_layerKerInfLeft A U m hA hvanish
  have hRight := isZero_colimit_layerKerInfRight A U m hA hvanish
  -- The left leg is zero because its source `colim L` is a zero object; the right
  -- leg is zero because its target `colim R` is a zero object; exactness at the
  -- middle then forces the middle term `colim M = colim.obj (kernel …)` to vanish.
  have hf0 : ((layerKerInfRecShortComplex A m U).map
      (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k))).f = 0 :=
    hLeft.eq_of_src _ _
  have hg0 : ((layerKerInfRecShortComplex A m U).map
      (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k))).g = 0 :=
    hRight.eq_of_tgt _ _
  exact hExact.isZero_X₂ hf0 hg0

end ContinuousCohomology
