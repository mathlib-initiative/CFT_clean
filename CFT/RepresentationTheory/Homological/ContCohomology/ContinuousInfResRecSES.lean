/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResShiftLayerFunctor

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResUSideColimitConj

public import CFT.RepresentationTheory.Homological.TateCohomology.InflationRestrictionGroupChange


/-!
# Part 7: term functors of the layer recursive inflation-kernel SES

This module builds the term functors of the **layer recursive inflation-kernel
short exact sequence** over the finite-layer index category
`LayerInfResIndexCat U`, for `n = m + 2` (task
`triviality-2-3-1-1-1-3-1-1-1-3-2-2-2-1-2`).  The abstract recursion engine —
`kerInflationRecShortComplexFunctor H m` and its group-functorial change maps
(`kerInflationFunctorChange`, `kerInflationShiftFunctorChange`,
`kerInfShiftKerPcatFunctorChange`) — lives in `TateCohomology`
(`InflationRestriction.lean`, `InflationRestrictionGroupChange.lean`); this file
transports the three SES terms to the profinite layer diagram over
`LayerInfResIndexCat U`.

## Main definitions (this file — MIDDLE term)

* `ContinuousCohomology.layerKerInfMid A m U` — the **middle** term functor,
  the pointwise kernel `kernel (layerInfResInf A (m+2) U)` in the abelian functor
  category `LayerInfResIndexCat U ⥤ ModuleCat k` (the same object consumed by
  `isZero_colimit_kernel_layerInfResInf`, `ContinuousInfResExact.lean`).  It is a
  functor for free — no group-functoriality is needed.
* `ContinuousCohomology.layerKerInfMidObjIso` — the per-layer identification
  `(layerKerInfMid A m U).obj V ≅ (kerInflationFunctor (U⧸V) (m+2)).obj (A^V)
     = kernel (inf (Rep.quotientToInvariants A V) (U⧸V) (m+2))`, via evaluation preserving
  kernels (`PreservesKernel.iso`) and cancelling the left iso
  `layerInfResLeftIso` from `layerInfResInfApp = leftIso.inv ≫ inf`
  (`layerInfResInfApp_eq_inflationMap`'s underlying decomposition).

## The RIGHT and LEFT terms

The **LEFT** term `layerKerInfLeft` (`V ↦ kernel (kerInfShiftPcat (A^V) (U⧸V) m)`,
transition maps from `kerInfShiftKerPcatFunctorChange` + coefficient-inclusion
functoriality on `fixedIncl`) is built in this file (task `…-2-2-2-1-2-2`); its
transition maps `layerKerInfLeftMap` are complete, and the `map_id`/`map_comp`
functoriality laws (`layerKerInfLeftMap_refl`/`layerKerInfLeftMap_comp`) are
deferred to sub-children `…-2-2-2-1-2-2-1`/`…-2-2-2-1-2-2-2`, consuming the
abstract change-map id/comp laws (prerequisite `…-2-2-2-1-2-3`).

The **RIGHT** term `layerKerInfRight` (per-layer shifted inflation kernel
`V ↦ (kerInflationFunctor (U⧸V) (m+1)).obj (shiftUp (A^V))`, transition maps from
`kerInflationShiftFunctorChange` + coefficient-inclusion functoriality) is carried
out in the child task `triviality-…-2-2-2-1-2-1` (RIGHT); see the decomposition.

## The assembled short complex (task `…-2-2-2-1-4`)

* `ContinuousCohomology.layerKerInfRecShortComplex A m U` — the assembled
  `ShortComplex (LayerInfResIndexCat U ⥤ ModuleCat k)`,
  `ShortComplex.mk (layerKerInfMono …) (layerKerInfπ …) (layerKerInfMono_comp_π …)`.
  This is the FINAL deliverable of the parent task `…-2-2-2-1`.
* `ContinuousCohomology.layerKerInfRecShortComplex_eval_exact A m U V` —
  objectwise (per layer `V`) exactness, transported per layer from the abstract
  `kerInflationRecShortComplexFunctor_eval_exact (U⧸V) m (A^V)`
  (`InflationRestriction.lean`) across `layerKerInfMidObjIso` (an iso on the
  middle term, identities on the outer terms).
* `ContinuousCohomology.layerKerInfRecShortComplex_f_app_mono` — objectwise
  mono of the assembled left leg (from `layerKerInfMono_app_mono`).

## Faithfulness / spec note (right-term shift convention)

The parent deliverable's phrasing of the right term as `V ↦ kernel
(layerInfResInf (shiftUp A) (m+1) U)` (the AMBIENT shift `shiftUp_G A` fixed to
`V`) is corrected in the RIGHT child to the **per-layer** shift
`shiftUp_{G⧸V}(A^V)`, matching the abstract engine
(`kerInflationRecShortComplexFunctor` uses `shiftUpFunctor` over `G⧸V`) and the
sibling `layerInfResShiftMid`.  There is no in-tree iso `shiftUp_{G⧸V}(A^V) ≅
(shiftUp_G A)^V`; only the change-of-group *map* `shiftUpChange`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
variable (A : Rep.{u, u, u} k G) (m : ℕ) (U : OpenNormalSubgroup G)

/-! ## The middle term functor (pointwise inflation kernel) -/

/-- **The middle term functor** of the layer recursive inflation-kernel SES:
the pointwise kernel `kernel (layerInfResInf A (m+2) U)` in the abelian functor
category `LayerInfResIndexCat U ⥤ ModuleCat k`.  Middle term of the recursion SES
`kerInflationRecShortComplexFunctor (U⧸V) m` is literally
`kerInflationFunctor (U⧸V) (m+2)`, so per layer the value is the degree-`(m+2)`
inflation kernel `kernel (inf (A^V) (U⧸V) (m+2))` (see `layerKerInfMidObjIso`).
This is exactly the object consumed by `isZero_colimit_kernel_layerInfResInf`
(`ContinuousInfResExact.lean`); it is a functor for free (kernel in the functor
category), needing no group-functoriality. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — layer middle term ker(inf ·,m+2)
@[implicit_reducible]
noncomputable def layerKerInfMid : LayerInfResIndexCat U ⥤ ModuleCat.{u} k :=
  kernel (layerInfResInf A (m + 2) U)

/-- **Per-layer identification of the middle term.**  At a layer `V ≤ U`, the
pointwise kernel `(layerKerInfMid A m U).obj V` is isomorphic to the abstract
degree-`(m+2)` inflation kernel `(kerInflationFunctor (U⧸V) (m+2)).obj (A^V)
= kernel (inf (Rep.quotientToInvariants A V) (U⧸V) (m+2))`.

The iso is the composite: evaluation at `V` preserves the kernel
(`PreservesKernel.iso`), giving `(kernel η).obj V ≅ kernel (η.app V)`; and
`η.app V = layerInfResInfApp A (m+2) U V = layerInfResLeftIso.inv ≫ inf …`, so
cancelling the (iso) left leg with `kernelIsIsoComp` lands on
`kernel (inf (A^V) (U⧸V) (m+2))`, which is `(kerInflationFunctor (U⧸V) (m+2)).obj
(A^V)` by `kerInflationFunctor_obj`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — middle term per-layer identification
@[implicit_reducible]
noncomputable def layerKerInfMidObjIso (V : LayerInfResIndexCat U) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    (layerKerInfMid A m U).obj V ≅
      (TateCohomology.kerInflationFunctor (k := k)
          (layerImgQuot U (V.obj.unop : Subgroup G)) (m + 2)).obj
        (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)) :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  (PreservesKernel.iso ((evaluation (LayerInfResIndexCat U) (ModuleCat.{u} k)).obj V)
      (layerInfResInf A (m + 2) U)) ≪≫
    (kernelIsoOfEq (layerInfResInf_app A (m + 2) U V)) ≪≫
    kernelIsIsoComp
      (layerInfResLeftIso (A := A) (V := (V.obj.unop : Subgroup G)) (U := (U : Subgroup G))
        V.property (m + 2)).inv
      (TateCohomology.inf (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
        (layerImgQuot U (V.obj.unop : Subgroup G)) (m + 2))

@[simp]
theorem layerKerInfMid_obj (V : LayerInfResIndexCat U) :
    (layerKerInfMid A m U).obj V = (kernel (layerInfResInf A (m + 2) U)).obj V :=
  rfl

/-! ## The LEFT term functor (per-layer inflation-shift-kernel `ker Pcat`)

The left term of the abstract recursion SES is `kerInfShiftKerPcatFunctor H m`,
`A ↦ kernel (kerInfShiftPcat A H m)` (`InflationRestriction.lean:4888`).  Per
layer `V ≤ U` we evaluate it over the quotient `G ⧸ V` at the layer subgroup
`U ⧸ V = layerImgQuot U V` and coefficient `A^V = Rep.quotientToInvariants A V`, giving
`kernel (kerInfShiftPcat (A^V) (U⧸V) m)`.

The transition maps for `V' ≤ V ≤ U` combine the abstract change-of-group map
`kerInfShiftKerPcatFunctorChange` along the quotient surjection
`q = QuotientGroup.map V' V id : G ⧸ V' ↠ G ⧸ V` (carrying `U⧸V' ↠ U⧸V`) with the
coefficient-inclusion functoriality of `kerInfShiftKerPcatFunctor (U⧸V') m` on the
whole-quotient inclusion `A^V ↪ A^{V'}` (`fixedIncl`, `FiniteLayers.lean`).  This
mirrors the RIGHT term `layerKerInfRight` and the MIDDLE term above. -/

/-- The quotient surjection `q = QuotientGroup.map V' V id : G ⧸ V' ↠ G ⧸ V`
carries the layer subgroup `U ⧸ V'` into `U ⧸ V`, i.e. `layerImgQuot U V' ≤
(layerImgQuot U V).comap q`.  This is the `h : H₂ ≤ H₁.comap q` hypothesis of the
abstract change maps (same content as `layerInfResRangeMap`'s well-definedness).
-/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — layer subgroup carried by quotient surjection
theorem layerImgQuot_le_comap {V' V : Subgroup G} [V.Normal] [V'.Normal] (h : V' ≤ V) :
    layerImgQuot U V' ≤
      (layerImgQuot U V).comap (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h)) := by
  rintro x ⟨u, hu, rfl⟩
  exact ⟨u, hu, rfl⟩

omit [TopologicalSpace G] in
/-- The layer quotient tower composes: `G⧸W ↠ G⧸V' ↠ G⧸V` is `G⧸W ↠ G⧸V`.  The quotient-map
step shared by the three legs of `layerKerInfSCMapΦ_comp`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — layer quotient tower composition
theorem layerQuotMap_comp {W V' V : Subgroup G} [W.Normal] [V'.Normal] [V.Normal]
    (h₁ : V' ≤ V) (h₂ : W ≤ V') :
    (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h₁)).comp
        (QuotientGroup.map W V' (MonoidHom.id G) (by simpa using h₂))
      = QuotientGroup.map W V (MonoidHom.id G) (by simpa using h₂.trans h₁) := by
  ext g
  simp

/-- The layer image subgroups are compatible with the composite quotient map `G⧸W ↠ G⧸V`;
the `comap` hypothesis of the three `*_change_comp` laws in `layerKerInfSCMapΦ_comp`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — layer image compatibility, composite
theorem layerImgQuot_le_comap_comp {W V' V : Subgroup G} [W.Normal] [V'.Normal] [V.Normal]
    (h₁ : V' ≤ V) (h₂ : W ≤ V') :
    layerImgQuot U W ≤ (layerImgQuot U V).comap
      ((QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h₁)).comp
        (QuotientGroup.map W V' (MonoidHom.id G) (by simpa using h₂))) := by
  rw [layerQuotMap_comp h₁ h₂]
  exact layerImgQuot_le_comap U (h₂.trans h₁)

omit [TopologicalSpace G] in
/-- The whole-quotient coefficient inclusions compose along the layer tower `W ≤ V' ≤ V`:
`Res (A^V ↪ A^{V'}) ≫ (A^{V'} ↪ A^W)` and `A^V ↪ A^W` have the same underlying linear map.
The coefficient half of the `*_hom_congr` match in `layerKerInfLeftMap_comp` /
`layerKerInfRightMap_compAssemble`, stated once so their proof terms stay small. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coefficient inclusions compose
theorem fixedIncl_res_comp_toLinearMap {W V' V : Subgroup G} [W.Normal] [V'.Normal] [V.Normal]
    (h₁ : V' ≤ V) (h₂ : W ≤ V') :
    ((Rep.resFunctor (QuotientGroup.map W V' (MonoidHom.id G) (by simpa using h₂))).map
        (fixedIncl (A := A) h₁) ≫ fixedIncl (A := A) h₂).hom.toLinearMap
      = (fixedIncl (A := A) (h₂.trans h₁)).hom.toLinearMap := by
  ext x; rfl

/-- **The object value of the LEFT term functor** at a layer `V ≤ U`:
`(kerInfShiftKerPcatFunctor (U⧸V) m).obj (A^V) = kernel (kerInfShiftPcat (A^V) (U⧸V) m)`,
the per-layer inflation-shift-kernel of the abstract recursion SES. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — LEFT term per-layer value
@[implicit_reducible]
noncomputable def layerKerInfLeftObj (V : LayerInfResIndexCat U) : ModuleCat.{u} k :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  (TateCohomology.kerInfShiftKerPcatFunctor (k := k)
      (layerImgQuot U (V.obj.unop : Subgroup G)) m).obj
    (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))

/-- Faithfulness of the LEFT term object value: it is *definitionally* the
kernel `kernel (kerInfShiftPcat (A^V) (U⧸V) m)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — LEFT term value is kernel(kerInfShiftPcat)
theorem layerKerInfLeftObj_eq (V : LayerInfResIndexCat U) :
    layerKerInfLeftObj A m U V
      = haveI : (U : Subgroup G).Normal := U.isNormal'
        haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
        kernel (TateCohomology.kerInfShiftPcat
          (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
          (layerImgQuot U (V.obj.unop : Subgroup G)) m) :=
  rfl

/-- **The transition map of the LEFT term functor** for `V' ≤ V ≤ U`: the abstract
change-of-group map `kerInfShiftKerPcatFunctorChange` along the quotient surjection
`q = QuotientGroup.map V' V id : G ⧸ V' ↠ G ⧸ V`, applied at the coefficient
`A^V = Rep.quotientToInvariants A V`, then post-composed with the coefficient-inclusion
functoriality of `kerInfShiftKerPcatFunctor (U⧸V') m` on the whole-quotient
inclusion `A^V ↪ A^{V'}` (`fixedIncl`).  Mirrors `layerInfResShiftMidMap`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — LEFT term transition map
@[implicit_reducible]
noncomputable def layerKerInfLeftMap {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    layerKerInfLeftObj A m U V ⟶ layerKerInfLeftObj A m U V' :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  TateCohomology.kerInfShiftKerPcatFunctorChange
      (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
        (MonoidHom.id G) (by simpa using h))
      (layerImgQuot U (V'.obj.unop : Subgroup G)) (layerImgQuot U (V.obj.unop : Subgroup G))
      (layerImgQuot_le_comap U h) (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)) m
    ≫ (TateCohomology.kerInfShiftKerPcatFunctor
        (layerImgQuot U (V'.obj.unop : Subgroup G)) m).map (fixedIncl (A := A) h)

/-- Identity law for the LEFT term transition map.  At `V' = V` the quotient
surjection is the identity, the change map collapses to `𝟙` by
`kerInfShiftKerPcatFunctorChange_change_id`, and the coefficient inclusion
`fixedIncl (le_refl V)` is the identity, so its functoriality factor is `𝟙`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — LEFT term transition identity law
theorem layerKerInfLeftMap_refl {V : LayerInfResIndexCat U} :
    layerKerInfLeftMap A m U (le_refl (V.obj.unop : Subgroup G)) = 𝟙 _ := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  -- Generalize the quotient projection `q = QuotientGroup.map V V id` so that the
  -- identity law `kerInfShiftKerPcatFunctorChange_change_id` (stated for the *literal*
  -- `MonoidHom.id`) applies after `subst`.  Mirrors `layerKerInfRightMap_refl`.
  have key : ∀ (q : G ⧸ (V.obj.unop : Subgroup G) →* G ⧸ (V.obj.unop : Subgroup G))
      (_ : q = MonoidHom.id (G ⧸ (V.obj.unop : Subgroup G)))
      (hc : layerImgQuot U (V.obj.unop : Subgroup G)
              ≤ (layerImgQuot U (V.obj.unop : Subgroup G)).comap q)
      (ψ : Rep.res q (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
              ⟶ Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (_ : ψ.hom.toLinearMap = LinearMap.id),
      TateCohomology.kerInfShiftKerPcatFunctorChange q
            (layerImgQuot U (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G)) hc
            (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)) m
          ≫ (TateCohomology.kerInfShiftKerPcatFunctor
              (layerImgQuot U (V.obj.unop : Subgroup G)) m).map ψ
        = 𝟙 _ := by
    intro q hf hc ψ hψ
    subst hf
    rw [TateCohomology.kerInfShiftKerPcatFunctorChange_change_id, Category.id_comp]
    have hψid : ψ = 𝟙 (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)) :=
      Rep.hom_ext (Representation.IntertwiningMap.ext (by rw [hψ]; rfl))
    rw [hψid]
    exact CategoryTheory.Functor.map_id _ _
  rw [layerKerInfLeftMap]
  refine key _ ?_ _ _ ?_
  · ext g; rfl
  · ext x; rfl

section LeftChangeNaturality
variable {G₂ G₁ : Type u} [Group G₂] [Group G₁]

-- `respectTransparency false`: `(kerInfShiftKerPcatFunctor H₂ m).obj (Rep.res q N)` is only
-- defeq (not syntactically) to `kernel (kerInfShiftPcat (Rep.res q N) H₂ m)`, so the
-- `cancel_mono (kernel.ι …)` reduction needs reduced transparency (mirrors
-- `kerInflationFunctorChange_naturality`).
set_option backward.isDefEq.respectTransparency false in
/-- **Coefficient-naturality of the left-leg (`kerInfShiftKerPcat`) inflation-kernel
change map.**  For `q : G₂ →* G₁` carrying `H₂ ≤ H₁` and a coefficient morphism
`φ : M ⟶ N` over `G₁`, the change map `kerInfShiftKerPcatFunctorChange q H₂ H₁ h`
is natural in the coefficient: applying `(kerInfShiftKerPcatFunctor H₁ m)`-functoriality
to `φ` then the change map at `N` equals the change map at `M` followed by
`(kerInfShiftKerPcatFunctor H₂ m)`-functoriality applied to the restricted coefficient
morphism `Rep.res q φ`.  This is the naturality of `kerInfShiftKerPcatFunctorChange` in
its coefficient argument — the commuting step needed to interleave the two change
factors when composing left-term transition maps (used in `layerKerInfLeftMap_comp`),
the LEFT analog of `kerInflationFunctorChange_naturality`.  Its home is abstract
(`TateCohomology.InflationRestrictionGroupChange`); stated here at the consuming site
pending relocation.  Reduces (via `cancel_mono (kernel.ι …)`,
`kerInfShiftKerPcatFunctorChange_comp_ι` and `kernel.lift_ι` on the `kernel.map`
functoriality) to the coefficient-naturality of `groupCohomology.map` on the source
`B`-term, which needs the coefficient-naturality of the `(b)`-SES change leg
`invSESbChange.τ₁`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coefficient-naturality, left-leg ker(inf) change
theorem kerInfShiftKerPcatFunctorChange_naturality (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q)
    {M N : Rep.{u, u, u} k G₁} (φ : M ⟶ N) (m : ℕ) :
    (TateCohomology.kerInfShiftKerPcatFunctor (k := k) H₁ m).map φ
        ≫ TateCohomology.kerInfShiftKerPcatFunctorChange q H₂ H₁ h N m
      = TateCohomology.kerInfShiftKerPcatFunctorChange q H₂ H₁ h M m
        ≫ (TateCohomology.kerInfShiftKerPcatFunctor (k := k) H₂ m).map
            ((Rep.resFunctor q).map φ) := by
  -- Cancel the mono `kernel.ι` on the source `B`-term; both sides are `kernel.map`s.
  refine (cancel_mono
    (kernel.ι (TateCohomology.kerInfShiftPcat (Rep.res q N) H₂ m))).1 ?_
  rw [Category.assoc, Category.assoc,
      TateCohomology.kerInfShiftKerPcatFunctorChange_comp_ι q H₂ H₁ h N m,
      TateCohomology.kerInfShiftKerPcatFunctor_map_comp_ι H₂ m ((Rep.resFunctor q).map φ),
      ← Category.assoc, TateCohomology.kerInfShiftKerPcatFunctor_map_comp_ι H₁ m φ]
  -- BUMP (A.1): the `@[reassoc]` form `kerInfShiftKerPcatFunctorChange_comp_ι_assoc` is emitted
  -- left-associated across the `Rep.res q M ≡ (Rep.resFunctor q).obj M` seam; reassociate by hand.
  rw [← Category.assoc (TateCohomology.kerInfShiftKerPcatFunctorChange q H₂ H₁ h M m),
    TateCohomology.kerInfShiftKerPcatFunctorChange_comp_ι q H₂ H₁ h M m]
  simp only [Category.assoc]
  -- Both sides are now `kernel.ι (kerInfShiftPcat M H₁ m) ≫ <middle>`; discharge the middle
  -- equality on the source `B`-term cohomology.
  refine congrArg (kernel.ι (TateCohomology.kerInfShiftPcat M H₁ m) ≫ ·) ?_
  simp only [Functor.comp_map, groupCohomology.functor_map]
  rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
  -- Reduce to the coefficient-naturality of the `(b)`-SES change leg `invSESbChange.τ₁`.
  refine groupCohomology.map_congr (by ext g; rfl) ?_ (m + 1)
  exact TateCohomology.invSESbChangeτ₁_naturality q H₂ H₁ h φ

/-- **`congr`-in-`q` bookkeeping for the left-leg (`kerInfShiftKerPcat`) inflation-kernel
change map post-composed with a coefficient morphism.**  If two quotient maps `q = q'`
agree and two coefficient morphisms `ψ`, `ψ'` (out of the restricted coefficients
`Res q B`, `Res q' B` respectively, into a common `N`) have equal underlying linear
maps, then the change map at `q` followed by `F₂.map ψ` equals the change map at `q'`
followed by `F₂.map ψ'`.  The LEFT analog of `kerInflationShiftFunctorChange_hom_congr`;
discharged by `subst` on the group-hom identity and `Rep.hom_ext` on the coefficient
identity.  Used in `layerKerInfLeftMap_comp`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — congr-in-q for left-leg ker(inf) change
theorem kerInfShiftKerPcatFunctorChange_hom_congr
    {q q' : G₂ →* G₁} (hq : q = q') (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (h' : H₂ ≤ H₁.comap q')
    (B : Rep.{u, u, u} k G₁) (m : ℕ) {N : Rep.{u, u, u} k G₂}
    (ψ : Rep.res q B ⟶ N) (ψ' : Rep.res q' B ⟶ N)
    (hψ : ψ.hom.toLinearMap = ψ'.hom.toLinearMap) :
    TateCohomology.kerInfShiftKerPcatFunctorChange q H₂ H₁ h B m
        ≫ (TateCohomology.kerInfShiftKerPcatFunctor (k := k) H₂ m).map ψ
      = TateCohomology.kerInfShiftKerPcatFunctorChange q' H₂ H₁ h' B m
        ≫ (TateCohomology.kerInfShiftKerPcatFunctor (k := k) H₂ m).map ψ' := by
  subst hq
  obtain rfl : ψ = ψ' := Rep.hom_ext (Representation.IntertwiningMap.ext hψ)
  rfl

end LeftChangeNaturality

/-- Composition law for the LEFT term transition map (transitivity for
`W ≤ V' ≤ V ≤ U`): the change maps compose group-functorially
(`kerInfShiftKerPcatFunctorChange_change_comp`) and the coefficient inclusions
compose (`fixedIncl` transitivity + `kerInfShiftKerPcatFunctor` functoriality),
with the change/coefficient legs interchanged by naturality of the change map in
the coefficient (`kerInfShiftKerPcatFunctorChange_naturality`).

**Machine-checked reduction.**  The proof interleaves the two LEFT-term transition
composites by `Category.assoc`, moves the inner coefficient map past the second
change factor via `kerInfShiftKerPcatFunctorChange_naturality`, collapses the two
change factors along the composed quotient map via
`kerInfShiftKerPcatFunctorChange_change_comp`, and the two coefficient inclusions via
`Functor.map_comp`; the remaining group-hom + coefficient-inclusion composition
identification is discharged by `kerInfShiftKerPcatFunctorChange_hom_congr`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — LEFT term transition composition law
theorem layerKerInfLeftMap_comp {V V' W : LayerInfResIndexCat U}
    (h₁ : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (h₂ : (W.obj.unop : Subgroup G) ≤ (V'.obj.unop : Subgroup G)) :
    layerKerInfLeftMap A m U h₁ ≫ layerKerInfLeftMap A m U h₂
      = layerKerInfLeftMap A m U (h₂.trans h₁) := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  have : (W.obj.unop : Subgroup G).Normal := W.obj.unop.isNormal'
  simp only [layerKerInfLeftMap, layerKerInfLeftObj, Category.assoc]
  -- interchange the inner coefficient inclusion past the second change factor
  slice_lhs 2 3 =>
    rw [kerInfShiftKerPcatFunctorChange_naturality
      (QuotientGroup.map (W.obj.unop : Subgroup G) (V'.obj.unop : Subgroup G)
        (MonoidHom.id G) (by simpa using h₂))
      (layerImgQuot U (W.obj.unop : Subgroup G)) (layerImgQuot U (V'.obj.unop : Subgroup G))
      (layerImgQuot_le_comap U h₂) (fixedIncl (A := A) h₁) m]
  simp only [Category.assoc]
  -- combine the two change factors via the composition law (at the base coefficient)
  have hcc := TateCohomology.kerInfShiftKerPcatFunctorChange_change_comp
      (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
        (MonoidHom.id G) (by simpa using h₁))
      (QuotientGroup.map (W.obj.unop : Subgroup G) (V'.obj.unop : Subgroup G)
        (MonoidHom.id G) (by simpa using h₂))
      (layerImgQuot U (W.obj.unop : Subgroup G)) (layerImgQuot U (V'.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G))
      (layerImgQuot_le_comap U h₁) (layerImgQuot_le_comap U h₂)
      (layerImgQuot_le_comap_comp U h₁ h₂)
      (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)) m
  slice_lhs 1 2 => rw [← hcc]
  slice_lhs 2 3 => rw [← Functor.map_comp]
  -- assemble against the direct transition map along the composed quotient surjection
  refine kerInfShiftKerPcatFunctorChange_hom_congr ?_ _ _ _
    (layerImgQuot_le_comap U (h₂.trans h₁))
    (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)) m _ _ ?_
  · exact layerQuotMap_comp h₁ h₂
  · exact fixedIncl_res_comp_toLinearMap A h₁ h₂

/-- **The LEFT term functor** of the layer recursive inflation-kernel SES over
`LayerInfResIndexCat U`, `V ↦ kernel (kerInfShiftPcat (A^V) (U⧸V) m)`, with the
change-of-group + coefficient-inclusion transition maps.  Mirrors
`layerInfResShiftMid` (RIGHT/MIDDLE analog) and `layerKerInfMid`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — LEFT term functor of the recursion SES
@[implicit_reducible]
noncomputable def layerKerInfLeft : LayerInfResIndexCat U ⥤ ModuleCat.{u} k where
  obj V := layerKerInfLeftObj A m U V
  map {P Q} f := layerKerInfLeftMap A m U
    (show (Q.obj.unop : Subgroup G) ≤ P.obj.unop from
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)
  map_id _ := layerKerInfLeftMap_refl A m U
  map_comp _ _ := (layerKerInfLeftMap_comp A m U _ _).symm

@[simp]
theorem layerKerInfLeft_obj (V : LayerInfResIndexCat U) :
    (layerKerInfLeft A m U).obj V = layerKerInfLeftObj A m U V :=
  rfl

/-! ## The RIGHT term functor (per-layer shifted inflation kernel)

We build the **RIGHT** term functor of the layer recursive inflation-kernel SES
(`n = m + 2`), the per-layer shifted inflation kernel
`V ↦ (kerInflationFunctor (U⧸V) (m+1)).obj (shiftUp (A^V))`.

**Shift convention (faithfulness).**  Per the spec correction (parent notes
SESSION 2, module header) we use the *per-layer* shift `shiftUp_{G⧸V}(A^V)`, NOT
the ambient shift `(shiftUp_G A)^V`.  This matches the abstract recursion engine
(`kerInflationRecShortComplexFunctor`, whose right term applies `shiftUpFunctor`
over `G⧸V`) and the sibling `layerInfResShiftMid`
(`ContinuousInfResShiftLayerFunctor.lean`, `V ↦ Hⁿ(G⧸V, shiftUp(A^V))`).  There
is no in-tree iso `shiftUp_{G⧸V}(A^V) ≅ (shiftUp_G A)^V`; only the
change-of-group map `shiftUpChange`.

**Transition maps.**  For `V' ≤ V` (subgroups; the source layer is the *bigger*
subgroup `V`, the target the *smaller* `V'`, matching the `LayerInfResIndexCat`
full-subcategory-of-`ᵒᵖ` orientation) the transition
`obj V ⟶ obj V'` is the abstract shifted change map
`kerInflationShiftFunctorChange` at the quotient surjection
`q = QuotientGroup.map V' V id : G⧸V' ↠ G⧸V` and coefficient `A^V`, post-composed
with the `(shiftUpFunctor ⋙ kerInflationFunctor (U⧸V') (m+1))`-functoriality of
the coefficient inclusion `A^V ↪ A^{V'}` (`fixedIncl`, the whole-quotient analog
of `layerInfResCoeffIncl`).
-/

open TateCohomology
  (kerInflationFunctor kerInflationShiftFunctorChange kerInflationShiftFunctorChange_change_id
    kerInflationShiftFunctorChange_change_comp shiftUpFunctor shiftUp
    kerInflationFunctorChange_naturality shiftUpChange_naturality shiftUpFunctor_map
    shiftUpMap)

/-- **The object value of the RIGHT term functor** at a layer `V ≤ U`: the
per-layer shifted degree-`(m+1)` inflation kernel
`(kerInflationFunctor (U⧸V) (m+1)).obj (shiftUp (A^V))
 = kernel (inf (shiftUp (A^V)) (U⧸V) (m+1))`.  Written through the composite
`shiftUpFunctor ⋙ kerInflationFunctor (U⧸V) (m+1)` so its type matches the
source/target of the abstract change map `kerInflationShiftFunctorChange` used
for the transition maps. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — RIGHT term ker(inf (shiftUp A^V), m+1)
@[implicit_reducible]
noncomputable def layerKerInfRightObj (V : LayerInfResIndexCat U) : ModuleCat.{u} k :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  (shiftUpFunctor ⋙
      kerInflationFunctor (layerImgQuot U (V.obj.unop : Subgroup G)) (m + 1)).obj
    (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))

/-- **The subgroup-level transition map** of the RIGHT term functor for `V' ≤ V`
(both normal): the abstract shifted inflation-kernel change map
`kerInflationShiftFunctorChange` along `q = QuotientGroup.map V' V id : G⧸V' ↠ G⧸V`
at coefficient `A^V`, post-composed with the coefficient-inclusion functoriality
of `shiftUpFunctor ⋙ kerInflationFunctor (U⧸V') (m+1)` applied to the whole-quotient
inclusion `A^V ↪ A^{V'}` (`fixedIncl h`).  The `q`-compatibility hypothesis
`U⧸V' ≤ (U⧸V).comap q` holds because `q` carries the image of `U` in `G⧸V'` to
the image of `U` in `G⧸V`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — RIGHT term transition (per-layer shift)
@[implicit_reducible]
noncomputable def layerKerInfRightMap {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) :
    (shiftUpFunctor ⋙ kerInflationFunctor (layerImgQuot U V) (m + 1)).obj
      (Rep.quotientToInvariants A V) ⟶
      (shiftUpFunctor ⋙ kerInflationFunctor (layerImgQuot U V') (m + 1)).obj
        (Rep.quotientToInvariants A V') :=
  kerInflationShiftFunctorChange (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))
      (layerImgQuot U V') (layerImgQuot U V)
      (by rintro _ ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩)
      (Rep.quotientToInvariants A V) m
    ≫ (shiftUpFunctor ⋙ kerInflationFunctor (layerImgQuot U V') (m + 1)).map
        (fixedIncl (A := A) h)

/-- Identity law of the RIGHT-term transition map: for `V' = V` the change map is
`𝟙` (`kerInflationShiftFunctorChange_change_id`) and `fixedIncl (le_refl)` is the
identity coefficient morphism, whose functor image is `𝟙`.  Mirrors
`layerInfResShiftInflMap_refl`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerKerInfRightMap_refl {V : Subgroup G} [V.Normal] :
    layerKerInfRightMap A m U (le_refl V) = 𝟙 _ := by
  have : (U : Subgroup G).Normal := U.isNormal'
  -- Generalize the quotient projection `q = QuotientGroup.map V V id` so that the
  -- identity law `kerInflationShiftFunctorChange_change_id` (which is stated for the
  -- *literal* `MonoidHom.id`) applies after `subst`.  This is the `kerInflationShift`
  -- analog of the `map_hom_congr` bookkeeping used in `layerInfResShiftInflMap_refl`.
  have key : ∀ (q : G ⧸ V →* G ⧸ V) (_ : q = MonoidHom.id (G ⧸ V))
      (hc : layerImgQuot U V ≤ (layerImgQuot U V).comap q)
      (ψ : Rep.res q (Rep.quotientToInvariants A V) ⟶ Rep.quotientToInvariants A V)
      (_ : ψ.hom.toLinearMap = LinearMap.id),
      kerInflationShiftFunctorChange q (layerImgQuot U V) (layerImgQuot U V) hc
            (Rep.quotientToInvariants A V) m
          ≫ (shiftUpFunctor ⋙ kerInflationFunctor (layerImgQuot U V) (m + 1)).map ψ
        = 𝟙 _ := by
    intro q hf hc ψ hψ
    subst hf
    rw [kerInflationShiftFunctorChange_change_id, Category.id_comp]
    have hψid : ψ = 𝟙 (Rep.quotientToInvariants A V) :=
      Rep.hom_ext (Representation.IntertwiningMap.ext (by rw [hψ]; rfl))
    rw [hψid]
    exact CategoryTheory.Functor.map_id _ _
  rw [layerKerInfRightMap]
  refine key _ ?_ _ _ ?_
  · ext g; rfl
  · ext x; rfl

section ShiftChangeNaturality
variable {G₂ G₁ : Type u} [Group G₂] [Group G₁]

/-- **Coefficient-naturality of the shifted (right-leg) inflation-kernel change
map.**  For `q : G₂ →* G₁` carrying `H₂ ≤ H₁` and a coefficient morphism
`φ : M ⟶ N` over `G₁`, the change map `kerInflationShiftFunctorChange q H₂ H₁ h`
is natural: applying `(shiftUpFunctor ⋙ kerInflationFunctor H₁ (m+1))`-functoriality
to `φ` then the change map at `N` equals the change map at `M` followed by
`(shiftUpFunctor ⋙ kerInflationFunctor H₂ (m+1))`-functoriality applied to the
restricted coefficient morphism `Rep.res q φ`.  This is the naturality of
`kerInflationShiftFunctorChange` in its coefficient argument — the commuting step
needed to interleave the two change factors when composing right-term transition
maps (used in `layerKerInfRightMap_comp`).  Its home is abstract
(`TateCohomology.InflationRestrictionGroupChange`); stated here as the consuming
site pending relocation. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coefficient-naturality, shifted ker(inf) change
theorem kerInflationShiftFunctorChange_naturality (q : G₂ →* G₁) (H₂ : Subgroup G₂)
    (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q)
    {M N : Rep.{u, u, u} k G₁} (φ : M ⟶ N) (m : ℕ) :
    (shiftUpFunctor ⋙ kerInflationFunctor H₁ (m + 1)).map φ
        ≫ kerInflationShiftFunctorChange q H₂ H₁ h N m
      = kerInflationShiftFunctorChange q H₂ H₁ h M m
        ≫ (shiftUpFunctor ⋙ kerInflationFunctor H₂ (m + 1)).map ((Rep.resFunctor q).map φ) :=
  TateCohomology.kerInflationShiftFunctorChange_naturality q H₂ H₁ h φ m

end ShiftChangeNaturality

/-- **`congr`-in-`q` bookkeeping for the shifted (right-leg) inflation-kernel change
map post-composed with a coefficient morphism.**  If two quotient maps `q = q'`
agree and two coefficient morphisms `ψ`, `ψ'` (out of the restricted coefficients
`Res q A`, `Res q' A` respectively, into a common `N`) have equal underlying linear
maps, then the change map at `q` followed by `F₂.map ψ` equals the change map at
`q'` followed by `F₂.map ψ'`.  This is the `kerInflationShiftFunctorChange` analog
of `map_hom_congr` for `groupCohomology.map`; it sidesteps the `eqToHom` object
bridge (the codomain `Res q A` moves with `q`) by discharging the group-hom
identity via `subst` and the coefficient identity via `Rep.hom_ext`.  Used in
`layerKerInfRightMap_compAssemble`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — congr-in-q for shifted ker(inf) change
theorem kerInflationShiftFunctorChange_hom_congr {G₂ G₁ : Type u} [Group G₂] [Group G₁]
    {q q' : G₂ →* G₁} (hq : q = q') (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (h' : H₂ ≤ H₁.comap q')
    (B : Rep.{u, u, u} k G₁) (m : ℕ) {N : Rep.{u, u, u} k G₂}
    (ψ : Rep.res q B ⟶ N) (ψ' : Rep.res q' B ⟶ N)
    (hψ : ψ.hom.toLinearMap = ψ'.hom.toLinearMap) :
    kerInflationShiftFunctorChange q H₂ H₁ h B m
        ≫ (shiftUpFunctor ⋙ kerInflationFunctor H₂ (m + 1)).map ψ
      = kerInflationShiftFunctorChange q' H₂ H₁ h' B m
        ≫ (shiftUpFunctor ⋙ kerInflationFunctor H₂ (m + 1)).map ψ' := by
  subst hq
  obtain rfl : ψ = ψ' := Rep.hom_ext (Representation.IntertwiningMap.ext hψ)
  rfl

/-- **Assembly step for the RIGHT-term composition law.**  After interleaving the
two change factors (naturality) and collapsing them along the composed quotient
surjection `q₂ ∘ q₁` (`kerInflationShiftFunctorChange_change_comp`) plus the two
coefficient inclusions (`Functor.map_comp`), the composite of two RIGHT-term
transition maps is expressed at the *composed* quotient map
`(QuotientGroup.map V' V id) ∘ (QuotientGroup.map W V' id)` with coefficient
inclusion `Rep.res (…W V' id) (fixedIncl h₁) ≫ fixedIncl h₂`.  This lemma bridges
that form to the direct `layerKerInfRightMap (h₂.trans h₁)` at
`QuotientGroup.map W V id` with `fixedIncl (h₂.trans h₁)`: it packages the
quotient-map composition identity
`(map V' V id) ∘ (map W V' id) = map W V id` (`ext; rfl`) transported through the
change map's group argument, together with the whole-quotient coefficient
inclusion composition law
`Rep.res (…) (fixedIncl h₁) ≫ fixedIncl h₂ = fixedIncl (h₂.trans h₁)`
(underlying maps are `Submodule.inclusion` composites — `ext; rfl`).  Both sides
have the same type `F_V.obj (A^V) ⟶ F_W.obj (A^W)`, so no `eqToHom` bridge is
needed at the composite level. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — RIGHT-term comp assembly (hom+coeff composition)
theorem layerKerInfRightMap_compAssemble {W V' V : Subgroup G}
    [W.Normal] [V'.Normal] [V.Normal] (h₁ : V' ≤ V) (h₂ : W ≤ V')
    (hc₁₃ : layerImgQuot U W ≤ (layerImgQuot U V).comap
        ((QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h₁)).comp
          (QuotientGroup.map W V' (MonoidHom.id G) (by simpa using h₂)))) :
    kerInflationShiftFunctorChange
        ((QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h₁)).comp
          (QuotientGroup.map W V' (MonoidHom.id G) (by simpa using h₂)))
        (layerImgQuot U W) (layerImgQuot U V) hc₁₃ (Rep.quotientToInvariants A V) m
      ≫ (shiftUpFunctor ⋙ kerInflationFunctor (layerImgQuot U W) (m + 1)).map
          ((Rep.resFunctor (QuotientGroup.map W V' (MonoidHom.id G) (by simpa using h₂))).map
              (fixedIncl (A := A) h₁) ≫ fixedIncl (A := A) h₂)
      = layerKerInfRightMap A m U (h₂.trans h₁) := by
  rw [layerKerInfRightMap]
  refine kerInflationShiftFunctorChange_hom_congr ?_ _ _ hc₁₃ _
    (Rep.quotientToInvariants A V) m _ _ ?_
  · exact layerQuotMap_comp h₁ h₂
  · exact fixedIncl_res_comp_toLinearMap A h₁ h₂

/-- Composition law of the RIGHT-term transition map (transitivity for
`W ≤ V' ≤ V`): combines `kerInflationShiftFunctorChange_change_comp` (the
group-functorial composition of the shifted change map, at the shifted coefficient)
with the composition law `fixedIncl_comp` of the whole-quotient coefficient
inclusion under the functoriality of `shiftUpFunctor ⋙ kerInflationFunctor`.
Mirrors `layerInfResShiftInflMap_comp`.

**Machine-checked reduction.**  The proof interleaves the two RIGHT-term
transition composites by `Category.assoc`, moves the inner coefficient map past
the second change factor via `kerInflationShiftFunctorChange_naturality`, collapses
the two change factors along the composed quotient map via
`kerInflationShiftFunctorChange_change_comp`, and the two coefficient inclusions via
`Functor.map_comp`; the remaining group-hom composition + coefficient-inclusion
composition identification is discharged by `layerKerInfRightMap_compAssemble`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerKerInfRightMap_comp {W V' V : Subgroup G} [W.Normal] [V'.Normal] [V.Normal]
    (h₁ : V' ≤ V) (h₂ : W ≤ V') :
    layerKerInfRightMap A m U h₁ ≫ layerKerInfRightMap A m U h₂
      = layerKerInfRightMap A m U (h₂.trans h₁) := by
  -- Rewrite only with stated equations (no `simp` on the target, which turned the target's
  -- `(Rep.resFunctor q).map` into `Rep.resMap` and left the closing defeq to the checker:
  -- a > 4M-heartbeat `whnf` at `.implicit`).  Interchange the inner coefficient inclusion past
  -- the second change factor, merge the change factors, and fold into the composed-quotient form.
  have hnat := kerInflationShiftFunctorChange_naturality
      (QuotientGroup.map W V' (MonoidHom.id G) (by simpa using h₂))
      (layerImgQuot U W) (layerImgQuot U V')
      (layerImgQuot_le_comap U h₂) (fixedIncl (A := A) h₁) m
  have hcc := kerInflationShiftFunctorChange_change_comp
      (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h₁))
      (QuotientGroup.map W V' (MonoidHom.id G) (by simpa using h₂))
      (layerImgQuot U W) (layerImgQuot U V') (layerImgQuot U V)
      (layerImgQuot_le_comap U h₁) (layerImgQuot_le_comap U h₂)
      (layerImgQuot_le_comap_comp U h₁ h₂)
      (Rep.quotientToInvariants A V) m
  rw [← layerKerInfRightMap_compAssemble A m U h₁ h₂ (layerImgQuot_le_comap_comp U h₁ h₂),
    layerKerInfRightMap, layerKerInfRightMap, Category.assoc,
    ← Category.assoc (CategoryTheory.Functor.map _ _), hnat, CategoryTheory.Functor.map_comp, hcc]
  simp only [Category.assoc]

/-- **The RIGHT term functor** of the layer recursive inflation-kernel SES over
`LayerInfResIndexCat U`, `V ↦ (kerInflationFunctor (U⧸V) (m+1)).obj (shiftUp (A^V))`
(the per-layer shifted inflation kernel), with the abstract shifted change maps as
transition maps.  Mirrors the sibling `layerInfResShiftMid`
(`ContinuousInfResShiftLayerFunctor.lean`); it is the right leg of the recursion
SES `kerInflationRecShortComplexFunctor (U⧸V) m` transported to the profinite
layer diagram. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — RIGHT term functor (per-layer shifted ker(inf))
@[implicit_reducible]
noncomputable def layerKerInfRight : LayerInfResIndexCat U ⥤ ModuleCat.{u} k where
  obj V := layerKerInfRightObj A m U V
  map {P Q} f :=
    haveI : (P.obj.unop : Subgroup G).Normal := P.obj.unop.isNormal'
    haveI : (Q.obj.unop : Subgroup G).Normal := Q.obj.unop.isNormal'
    layerKerInfRightMap A m U
      (show (Q.obj.unop : Subgroup G) ≤ P.obj.unop from
        fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)
  map_id V := by
    have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    exact layerKerInfRightMap_refl A m U
  map_comp {P Q R} f g := by
    have : (P.obj.unop : Subgroup G).Normal := P.obj.unop.isNormal'
    have : (Q.obj.unop : Subgroup G).Normal := Q.obj.unop.isNormal'
    have : (R.obj.unop : Subgroup G).Normal := R.obj.unop.isNormal'
    exact (layerKerInfRightMap_comp A m U _ _).symm

/-- **Per-layer identification of the RIGHT term** (spec deliverable): at a layer
`V ≤ U` the object value is the per-layer shifted degree-`(m+1)` inflation kernel
`(kerInflationFunctor (U⧸V) (m+1)).obj (shiftUp (A^V))`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — RIGHT term per-layer identification
@[simp]
theorem layerKerInfRight_obj (V : LayerInfResIndexCat U) :
    (layerKerInfRight A m U).obj V =
      haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
      (kerInflationFunctor (layerImgQuot U (V.obj.unop : Subgroup G)) (m + 1)).obj
        (shiftUp (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))) :=
  rfl

/-! ## The mono and π natural transformations of the layer recursion SES

We now assemble the two natural transformations of the **layer recursive
inflation-kernel SES** over `LayerInfResIndexCat U` (for `n = m + 2`):

  * `layerKerInfMono : layerKerInfLeft A m U ⟶ layerKerInfMid A m U`
    (LEFT ↪ MIDDLE), and
  * `layerKerInfπ    : layerKerInfMid A m U ⟶ layerKerInfRight A m U`
    (MIDDLE ↠ RIGHT),

together with objectwise-mono of the left leg (`layerKerInfMono_app_mono`) and
the zero-composite condition (`layerKerInfMono_comp_π`).  Per layer `V ≤ U` the
components are the abstract recursion natural transformations
`(kerInflationRecMonoNatTrans (U⧸V) m).app (A^V)` /
`(kerInflationRecπNatTrans (U⧸V) m).app (A^V)`, transported across the per-layer
identification `layerKerInfMidObjIso` of the middle term.

**Naturality in `V`.**  The naturality squares (for `V' ≤ V` in
`LayerInfResIndexCat U`) fold together the abstract change-of-group squares
`kerInflationRecMono_change_square` / `kerInflationRecπ_change_square`
(`InflationRestrictionGroupChange.lean`) with the coefficient-inclusion
functoriality leg (naturality of `kerInflationRecMonoNatTrans` /
`kerInflationRecπNatTrans` in the coefficient `A`), matching how child `-2`'s
term-functor transition maps `layerKerInfLeftMap` / `layerKerInfRightMap` are
built.  Those proofs are deferred to sub-children
`triviality-…-2-2-2-1-3-1` (mono) and `triviality-…-2-2-2-1-3-2` (π). -/

/-- **Component of the LEFT↪MIDDLE mono at a layer `V ≤ U`.**  The abstract
recursion mono `(kerInflationRecMonoNatTrans (U⧸V) m).app (A^V)`
(`InflationRestriction.lean`), transported across the per-layer identification
`layerKerInfMidObjIso` of the middle term. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — LEFT↪MIDDLE mono component at layer V
@[implicit_reducible]
noncomputable def layerKerInfMonoApp (V : LayerInfResIndexCat U) :
    (layerKerInfLeft A m U).obj V ⟶ (layerKerInfMid A m U).obj V :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  (TateCohomology.kerInflationRecMonoNatTrans
        (layerImgQuot U (V.obj.unop : Subgroup G)) m).app
      (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
    ≫ (layerKerInfMidObjIso A m U V).inv

/-- **Component of the MIDDLE↠RIGHT projection at a layer `V ≤ U`.**  The
per-layer identification `layerKerInfMidObjIso` of the middle term followed by
the abstract recursion projection `(kerInflationRecπNatTrans (U⧸V) m).app (A^V)`,
whose codomain `(kerInfShiftKerQFunctor (U⧸V) m).obj (A^V)` is definitionally the
per-layer shifted inflation kernel `(shiftUpFunctor ⋙ kerInflationFunctor (U⧸V)
(m+1)).obj (A^V) = (layerKerInfRight A m U).obj V` (`kerInfShiftKerQFunctor_eq`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — MIDDLE↠RIGHT projection component at layer V
@[implicit_reducible]
noncomputable def layerKerInfπApp (V : LayerInfResIndexCat U) :
    (layerKerInfMid A m U).obj V ⟶ (layerKerInfRight A m U).obj V :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  (layerKerInfMidObjIso A m U V).hom
    ≫ (TateCohomology.kerInflationRecπNatTrans
        (layerImgQuot U (V.obj.unop : Subgroup G)) m).app
      (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))

/-- **`kernelIsoOfEq_hom_comp_ι` at the spelling `layerKerInfMidObjIso` carries.**
The kernel-inclusion identity for the middle leg `kernelIsoOfEq (layerInfResInf_app …)` of
`layerKerInfMidObjIso`, restated with the target kernel inclusion written as the composite
`(layerInfResLeftIso …).inv ≫ inf …` over the cohomology objects (the spelling the third leg
`kernelIsIsoComp` produces), rather than over the functor values `(layerInfResLeft …).obj V`,
`(layerInfResMid …).obj V` of Mathlib's `Functor.const`/`Functor.comp`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — middle-iso kernel junction
theorem layerInfResInf_kernelIsoOfEq_hom_comp_ι (V : LayerInfResIndexCat U) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    (kernelIsoOfEq (layerInfResInf_app A (m + 2) U V)).hom
        ≫ kernel.ι ((layerInfResLeftIso (A := A) (V := (V.obj.unop : Subgroup G))
            (U := (U : Subgroup G)) V.property (m + 2)).inv
          ≫ TateCohomology.inf (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G)) (m + 2))
      = kernel.ι (((evaluation (LayerInfResIndexCat U) (ModuleCat.{u} k)).obj V).map
          (layerInfResInf A (m + 2) U)) :=
  kernelIsoOfEq_hom_comp_ι _

/-- **Kernel-inclusion decomposition of the middle-term identification.**
Composing the per-layer identification `layerKerInfMidObjIso` with the kernel
inclusion `kernel.ι (inf (A^V) (U⧸V) (m+2))` of the abstract inflation kernel
unwinds all three legs of `layerKerInfMidObjIso` (evaluation preserving the
kernel via `kernelComparison_comp_ι`, `kernel.congr`, and `kernelIsIsoComp` on
the left iso `layerInfResLeftIso`), leaving the pointwise kernel inclusion
`(kernel.ι (layerInfResInf …)).app V` of the functor-category middle term
post-composed with the left iso inverse.  This is the kernel-peeling half of the
MIDDLE-iso naturality bridge. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — middle-iso vs. kernel.ι decomposition
theorem layerKerInfMidObjIso_hom_comp_ι (V : LayerInfResIndexCat U) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    (layerKerInfMidObjIso A m U V).hom
        ≫ kernel.ι (TateCohomology.inf (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G)) (m + 2))
      = (kernel.ι (layerInfResInf A (m + 2) U)).app V
        ≫ (layerInfResLeftIso (A := A) (V := (V.obj.unop : Subgroup G))
            (U := (U : Subgroup G)) V.property (m + 2)).inv := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  rw [layerKerInfMidObjIso, Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
    kernelIsIsoComp_hom, kernel.lift_ι, ← Category.assoc (kernelIsoOfEq _).hom]
  rw [layerInfResInf_kernelIsoOfEq_hom_comp_ι, ← Category.assoc, ← PreservesKernel.iso_inv_ι,
    Iso.hom_inv_id_assoc, evaluation_obj_map]

set_option backward.isDefEq.respectTransparency false in
/-- **Change-of-group compatibility of the per-layer left iso `layerInfResLeftIso`.**
The underlying-cohomology half of the MIDDLE-iso naturality bridge.  For `f : V ⟶ V'`
in `LayerInfResIndexCat U` (giving `h : V'.unop ≤ V.unop`, `q = G⧸V' ↠ G⧸V`), the
left-iso inverse at the finer layer `V'` factors as the left-iso inverse at `V`
followed by the abstract inflation-kernel change-of-group map on the invariants
cohomology (`groupCohomology.map (quotMap q) (quotInvariantsChange q …)`) and the
coefficient-inclusion functoriality on `fixedIncl h`.  Both sides are maps
`Hⁿ(G⧸U, A^U) ⟶ Hⁿ((G⧸V')/(U⧸V'), (A^{V'})^{U⧸V'})`; the identity is the
`inf_comp_layerInfResLeftIso_inv` / `layerInfResSESaX1CohMap_eq_map`-style
change-of-group compatibility of `groupCohomologyIsoOfCompatiblePair`, matched to
a single `groupCohomology.map` via `map_hom_congr`.  This is the residual
obligation of the machine-checked reduction that discharges the kernel-peeling
glue of `layerKerInfMidObjIso_naturality`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — left-iso change-of-group compatibility
theorem layerInfResLeftIso_inv_change {V V' : LayerInfResIndexCat U} (f : V ⟶ V') :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
    (layerInfResLeftIso (A := A) (V := (V'.obj.unop : Subgroup G)) (U := (U : Subgroup G))
        V'.property (m + 2)).inv
      = (layerInfResLeftIso (A := A) (V := (V.obj.unop : Subgroup G)) (U := (U : Subgroup G))
          V.property (m + 2)).inv
        ≫ groupCohomology.map
            (TateCohomology.quotMap
              (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
                (MonoidHom.id G)
                (by simpa using (show (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G) from
                  fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)))
              (layerImgQuot U (V'.obj.unop : Subgroup G))
              (layerImgQuot U (V.obj.unop : Subgroup G))
              (layerImgQuot_le_comap U
                (show (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)
                  from fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)))
            (TateCohomology.quotInvariantsChange
              (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
                (MonoidHom.id G)
                (by simpa using (show (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G) from
                  fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)))
              (layerImgQuot U (V'.obj.unop : Subgroup G))
              (layerImgQuot U (V.obj.unop : Subgroup G))
              (layerImgQuot_le_comap U
                (show (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)
                  from fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx))
              (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))) (m + 2)
        ≫ (Rep.quotientToInvariantsFunctor (k := k) (layerImgQuot U (V'.obj.unop : Subgroup G))
            ⋙ groupCohomology.functor k
                ((G ⧸ (V'.obj.unop : Subgroup G)) ⧸ layerImgQuot U (V'.obj.unop : Subgroup G))
                (m + 2)).map
            (fixedIncl (A := A) (show (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)
              from fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)) := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  have h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G) :=
    fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx
  -- Cancel the SOURCE iso on the left (`Iso.eq_inv_comp`): the goal becomes
  --   `leftIso_V.hom ≫ leftIso_{V'}.inv = gcmap ≫ Qmap`.
  rw [Iso.eq_inv_comp]
  -- The LHS composite is *literally* `layerInfResSESaX1CohMap A (m+1) U h`
  -- (`ContinuousInfResDimShiftSES.lean`, with `n + 1 = m + 2`), which
  -- `layerInfResSESaX1CohMap_eq_map` rewrites to a single `groupCohomology.map`.
  have key : (layerInfResLeftIso (A := A) (V := (V.obj.unop : Subgroup G))
        (U := (U : Subgroup G)) V.property (m + 2)).hom
      ≫ (layerInfResLeftIso (A := A) (V := (V'.obj.unop : Subgroup G))
          (U := (U : Subgroup G)) V'.property (m + 2)).inv
      = layerInfResSESaX1CohMap A (m + 1) U h := rfl
  rw [key, layerInfResSESaX1CohMap_eq_map A (m + 1) U h]
  -- The RHS coefficient-functoriality leg is `groupCohomology.map (id) (quotToInv.map fixedIncl)`;
  -- fuse it with the abstract change map into one `groupCohomology.map` (`map_comp`).
  rw [Functor.comp_map, groupCohomology.functor_map, ← groupCohomology.map_comp]
  -- Match the two single `groupCohomology.map`s (`map_hom_congr`): the group homs agree
  -- on coset representatives, and both coefficient morphisms are underlying-vector inclusions.
  refine groupCohomology.map_congr ?_ ?_ (m + 2)
  · refine MonoidHom.ext fun x => ?_
    induction x using QuotientGroup.induction_on with
    | _ q0 =>
      induction q0 using QuotientGroup.induction_on with
      | _ g =>
        rw [layerInfResSESaLayerHom_mk_mk]
        rfl
  · ext x
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Naturality of the middle-term identification `layerKerInfMidObjIso`.**
The MIDDLE transition map `(layerKerInfMid A m U).map f` (kernel functoriality in
the abelian functor category), transported across the per-layer identification
`layerKerInfMidObjIso`, is the abstract MIDDLE change map
`kerInflationFunctorChange q … A^V (m+2)` (the recursion middle term at coefficient
`A^V`) post-composed with the coefficient-inclusion functoriality of
`kerInflationFunctor (U⧸V') (m+2)` on `fixedIncl h : Res q (A^V) ⟶ A^{V'}`.

This is the bridge between the functor-category kernel map (built pointwise from
`layerInfResInf.map f`) and the abstract change-of-group map on inflation kernels;
its proof mirrors how `layerKerInfMidObjIso` is assembled from `layerInfResInf_app`
/ `PreservesKernel.iso` and how `kerInflationFunctorChange_comp_ι` peels the kernel
inclusion.  Deferred to a follow-up child. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — middle-iso naturality bridge (V-transition)
theorem layerKerInfMidObjIso_naturality {V V' : LayerInfResIndexCat U} (f : V ⟶ V') :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
    (layerKerInfMid A m U).map f ≫ (layerKerInfMidObjIso A m U V').hom
      = (layerKerInfMidObjIso A m U V).hom
        ≫ TateCohomology.kerInflationFunctorChange
            (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
              (MonoidHom.id G)
              (by simpa using (show (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G) from
                fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)))
            (layerImgQuot U (V'.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G))
            (layerImgQuot_le_comap U (show (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)
              from fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx))
            (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)) (m + 2)
          ≫ (kerInflationFunctor (layerImgQuot U (V'.obj.unop : Subgroup G)) (m + 2)).map
              (fixedIncl (A := A) (show (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)
                from fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)) := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  have h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G) :=
    fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx
  -- MACHINE-CHECKED REDUCTION.  Cancel the codomain kernel inclusion
  -- `kernel.ι (inf (A^{V'}) (U⧸V') (m+2))`; peel the two abstract change maps
  -- (`kerInflationFunctor_map_comp_ι`, `kerInflationFunctorChange_comp_ι`) and both
  -- middle-iso legs (`layerKerInfMidObjIso_hom_comp_ι`), use the naturality of the
  -- functor-category kernel inclusion `kernel.ι (layerInfResInf …)` (a `NatTrans`),
  -- and the constant left functor.  The residual is the underlying-cohomology
  -- change-of-group compatibility `layerInfResLeftIso_inv_change`.
  refine (cancel_mono (kernel.ι (TateCohomology.inf
    (Rep.quotientToInvariants A (V'.obj.unop : Subgroup G))
      (layerImgQuot U (V'.obj.unop : Subgroup G)) (m + 2)))).1 ?_
  -- LHS: peel the `V'` middle iso, then apply `kernel.ι`-naturality + constant functor.
  rw [Category.assoc, layerKerInfMidObjIso_hom_comp_ι A m U V',
    ← Category.assoc ((layerKerInfMid A m U).map f),
    show (layerKerInfMid A m U).map f = (kernel (layerInfResInf A (m + 2) U)).map f from rfl,
    (kernel.ι (layerInfResInf A (m + 2) U)).naturality f,
    show (layerInfResLeft A (m + 2) U).map f = 𝟙 _ from rfl, Category.comp_id]
  -- RHS: peel the coefficient-functoriality and change legs, then the `V` middle iso.
  rw [Category.assoc, Category.assoc, TateCohomology.kerInflationFunctor_map_comp_ι,
    ← Category.assoc (TateCohomology.kerInflationFunctorChange _ _ _ _ _ _),
    TateCohomology.kerInflationFunctorChange_comp_ι, Category.assoc,
    ← Category.assoc (layerKerInfMidObjIso A m U V).hom, layerKerInfMidObjIso_hom_comp_ι A m U V]
  -- Residual: the underlying-cohomology change-of-group compatibility of the left iso.
  rw [layerInfResLeftIso_inv_change A m U f]
  simp only [Category.assoc]

/-- **Naturality in `V` of the LEFT↪MIDDLE mono.**  For `V' ≤ V` in
`LayerInfResIndexCat U` (with `q = G⧸V' ↠ G⧸V`), the square combining the LEFT
transition `layerKerInfLeftMap` and the MIDDLE transition (kernel functoriality)
with the components `layerKerInfMonoApp` commutes.  Its content is the abstract
change-of-group square `kerInflationRecMono_change_square` folded with the
coefficient-inclusion functoriality of `kerInflationRecMonoNatTrans` on
`fixedIncl`, transported across `layerKerInfMidObjIso`.

MACHINE-CHECKED REDUCTION.  The glue below completes the abstract change-square +
coefficient-naturality + iso-cancellation argument; the one remaining obligation
is the MIDDLE-iso naturality bridge `layerKerInfMidObjIso_naturality` (its own
child `…-3-1-1`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — naturality in V of the LEFT↪MIDDLE mono
-- Length (46 lines): necessary in this form — 24 of them spell the type of `core`, the abstract
-- square at the coefficient inclusion `fixedIncl h`; the argument itself is 3 rewrites plus the
-- iso cancellation.  No general lemma to extract: `core` is the instance at `fixedIncl h` of the
-- two Foundations lemmas it cites, and as a separate declaration its statement would be as long.
-- Not circular: `layerKerInfMidObjIso_naturality` is proved independently above.
theorem layerKerInfMono_naturality {V V' : LayerInfResIndexCat U} (f : V ⟶ V') :
    (layerKerInfLeft A m U).map f ≫ layerKerInfMonoApp A m U V'
      = layerKerInfMonoApp A m U V ≫ (layerKerInfMid A m U).map f := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  have h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G) :=
    fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx
  -- `core`: the abstract (iso-free) LEFT↪MIDDLE naturality square, obtained by folding
  -- coefficient-naturality of `kerInflationRecMonoNatTrans` (on `fixedIncl h`) with the
  -- change-of-group square `kerInflationRecMono_change_square`.
  have core :
      TateCohomology.kerInfShiftKerPcatFunctorChange
          (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
            (MonoidHom.id G) (by simpa using h))
          (layerImgQuot U (V'.obj.unop : Subgroup G)) (layerImgQuot U (V.obj.unop : Subgroup G))
          (layerImgQuot_le_comap U h) (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)) m
        ≫ (TateCohomology.kerInfShiftKerPcatFunctor
            (layerImgQuot U (V'.obj.unop : Subgroup G)) m).map (fixedIncl (A := A) h)
        ≫ (TateCohomology.kerInflationRecMonoNatTrans
            (layerImgQuot U (V'.obj.unop : Subgroup G)) m).app
            (Rep.quotientToInvariants A (V'.obj.unop : Subgroup G))
      = (TateCohomology.kerInflationRecMonoNatTrans
            (layerImgQuot U (V.obj.unop : Subgroup G)) m).app
            (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
        ≫ TateCohomology.kerInflationFunctorChange
            (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
              (MonoidHom.id G) (by simpa using h))
            (layerImgQuot U (V'.obj.unop : Subgroup G)) (layerImgQuot U (V.obj.unop : Subgroup G))
            (layerImgQuot_le_comap U h)
            (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)) (m + 2)
        ≫ (kerInflationFunctor (layerImgQuot U (V'.obj.unop : Subgroup G)) (m + 2)).map
            (fixedIncl (A := A) h) := by
    rw [(TateCohomology.kerInflationRecMonoNatTrans
          (layerImgQuot U (V'.obj.unop : Subgroup G)) m).naturality (fixedIncl (A := A) h),
      ← Category.assoc, TateCohomology.kerInflationRecMono_change_square, Category.assoc]
  -- `mapEq`: solve the MIDDLE transition map for `(layerKerInfMid).map f` using the bridge.
  have bridge := layerKerInfMidObjIso_naturality A m U f
  have mapEq := (Iso.eq_comp_inv (layerKerInfMidObjIso A m U V')).mpr bridge
  -- Unfold the components and the LEFT transition, then fold `mapEq`, cancel the iso, and
  -- close with the abstract square `core`.
  rw [show (layerKerInfLeft A m U).map f = layerKerInfLeftMap A m U h from rfl]
  simp only [layerKerInfMonoApp, layerKerInfLeftMap]
  rw [mapEq]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_assoc]
  have core' := congrArg (· ≫ (layerKerInfMidObjIso A m U V').inv) core
  simp only [Category.assoc] at core'
  exact core'

/-- The naturality square of `kerInflationRecπNatTrans` with its codomain spelled
`shiftUpFunctor ⋙ kerInflationFunctor H (m+1)` (definitionally `kerInfShiftKerQFunctor H m`,
`kerInfShiftKerQFunctor_eq`).  Stated over free variables so that the respelling is checked once,
cheaply, instead of at the concrete layer coefficients of `layerKerInfπ_naturality`. -/
private theorem kerInflationRecπNatTrans_naturality_shift {Q : Type u} [Group Q] (H : Subgroup Q)
    [H.Normal] (m : ℕ) {M N : Rep.{u, u, u} k Q} (φ : M ⟶ N) :
    (kerInflationFunctor H (m + 2)).map φ ≫ (TateCohomology.kerInflationRecπNatTrans H m).app N
      = (TateCohomology.kerInflationRecπNatTrans H m).app M
        ≫ (shiftUpFunctor ⋙ kerInflationFunctor H (m + 1)).map φ :=
  (TateCohomology.kerInflationRecπNatTrans H m).naturality φ

/-- The change-of-group square of the recursion projection folded with its coefficient
naturality, over free variables (the residual of `layerKerInfπ_naturality` once the middle iso
is cancelled): checked once here instead of at the concrete layer coefficients. -/
private theorem kerInflationRecπ_change_square_comp {G₂ G₁ : Type u} [Group G₂] [Group G₁]
    (q : G₂ →* G₁) (H₂ : Subgroup G₂) (H₁ : Subgroup G₁) [H₂.Normal] [H₁.Normal]
    (h : H₂ ≤ H₁.comap q) (B : Rep.{u, u, u} k G₁) (m : ℕ) {N : Rep.{u, u, u} k G₂}
    (ψ : Rep.res q B ⟶ N) :
    TateCohomology.kerInflationFunctorChange q H₂ H₁ h B (m + 2)
        ≫ (kerInflationFunctor H₂ (m + 2)).map ψ
        ≫ (TateCohomology.kerInflationRecπNatTrans H₂ m).app N
      = (TateCohomology.kerInflationRecπNatTrans H₁ m).app B
        ≫ kerInflationShiftFunctorChange q H₂ H₁ h B m
        ≫ (shiftUpFunctor ⋙ kerInflationFunctor H₂ (m + 1)).map ψ := by
  rw [kerInflationRecπNatTrans_naturality_shift, ← Category.assoc,
    TateCohomology.kerInflationRecπ_change_square, Category.assoc]

-- blueprint.tex foundations:inf-res (Prop. 1.29) — naturality in V of the MIDDLE↠RIGHT projection
-- The respelling `kerInfShiftKerQFunctor` = `shiftUpFunctor ⋙ kerInflationFunctor (m+1)` is
-- checked once over free variables (`kerInflationRecπ_change_square_comp`), not at the concrete
-- layer coefficients: the strict re-check of this proof drops from a failing 30-min minimisation
-- to an `.implicit` pass.
/-- **Naturality in `V` of the MIDDLE↠RIGHT projection.**  For `V' ≤ V` in
`LayerInfResIndexCat U` (with `q = G⧸V' ↠ G⧸V`), the square combining the MIDDLE
transition (kernel functoriality) and the RIGHT transition `layerKerInfRightMap`
with the components `layerKerInfπApp` commutes.  Its content is the abstract
change-of-group square `kerInflationRecπ_change_square` folded with the
coefficient-inclusion functoriality of `kerInflationRecπNatTrans` on `fixedIncl`,
transported across `layerKerInfMidObjIso`. -/
theorem layerKerInfπ_naturality {V V' : LayerInfResIndexCat U} (f : V ⟶ V') :
    (layerKerInfMid A m U).map f ≫ layerKerInfπApp A m U V'
      = layerKerInfπApp A m U V ≫ (layerKerInfRight A m U).map f := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  -- The subgroup inequality `h : V'.unop ≤ V.unop` induced by `f`.
  set h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G) :=
    (fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx) with hh
  -- `(layerKerInfRight A m U).map f` is `layerKerInfRightMap A m U h` (defeq).
  have hRmap : (layerKerInfRight A m U).map f = layerKerInfRightMap A m U h := rfl
  rw [hRmap, layerKerInfπApp, layerKerInfπApp, layerKerInfRightMap, ← Category.assoc,
    layerKerInfMidObjIso_naturality A m U f]
  simp only [Category.assoc]
  -- Drop the common leading iso `(layerKerInfMidObjIso A m U V).hom`.
  refine congrArg ((layerKerInfMidObjIso A m U V).hom ≫ ·) ?_
  -- The abstract change-of-group square folded with the coefficient naturality at `fixedIncl h`.
  exact kerInflationRecπ_change_square_comp _ _ _ (layerImgQuot_le_comap U h) _ m
    (fixedIncl (A := A) h)

/-- **The LEFT↪MIDDLE mono natural transformation** of the layer recursive
inflation-kernel SES over `LayerInfResIndexCat U`.  Per layer `V ≤ U` its
component is the transported abstract recursion mono
`(kerInflationRecMonoNatTrans (U⧸V) m).app (A^V)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — LEFT↪MIDDLE mono natural transformation
@[implicit_reducible]
noncomputable def layerKerInfMono : layerKerInfLeft A m U ⟶ layerKerInfMid A m U where
  app V := layerKerInfMonoApp A m U V
  naturality _ _ f := layerKerInfMono_naturality A m U f

/-- **The MIDDLE↠RIGHT projection natural transformation** of the layer recursive
inflation-kernel SES over `LayerInfResIndexCat U`.  Per layer `V ≤ U` its
component is the transported abstract recursion projection
`(kerInflationRecπNatTrans (U⧸V) m).app (A^V)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — MIDDLE↠RIGHT projection natural transformation
@[implicit_reducible]
noncomputable def layerKerInfπ : layerKerInfMid A m U ⟶ layerKerInfRight A m U where
  app V := layerKerInfπApp A m U V
  naturality _ _ f := layerKerInfπ_naturality A m U f

@[simp]
theorem layerKerInfMono_app (V : LayerInfResIndexCat U) :
    (layerKerInfMono A m U).app V = layerKerInfMonoApp A m U V :=
  rfl

@[simp]
theorem layerKerInfπ_app (V : LayerInfResIndexCat U) :
    (layerKerInfπ A m U).app V = layerKerInfπApp A m U V :=
  rfl

/-- **Objectwise mono of the left leg.**  Per layer `V ≤ U` the component of
`layerKerInfMono` is a monomorphism: the abstract recursion mono
`kerInflationRecMonoNatTrans_app_mono` (`InflationRestriction.lean`) postcomposed
with the iso `layerKerInfMidObjIso.inv`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — objectwise mono of the LEFT leg
instance layerKerInfMono_app_mono (V : LayerInfResIndexCat U) :
    Mono ((layerKerInfMono A m U).app V) := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (layerImgQuot U (V.obj.unop : Subgroup G)).Normal := inferInstance
  rw [layerKerInfMono_app, layerKerInfMonoApp]
  exact mono_comp'
    (TateCohomology.kerInflationRecMonoNatTrans_app_mono
      (layerImgQuot U (V.obj.unop : Subgroup G)) m
        (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)))
    inferInstance

/-- **The zero-composite condition** of the layer recursive inflation-kernel SES:
`layerKerInfMono ≫ layerKerInfπ = 0`.  Per layer `V ≤ U` the middle identification
`layerKerInfMidObjIso` cancels (`Iso.inv_hom_id`), reducing to the abstract
zero-composite `kerInflationRec_comp_zero (U⧸V) m`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — zero-composite condition of the layer SES
theorem layerKerInfMono_comp_π :
    layerKerInfMono A m U ≫ layerKerInfπ A m U = 0 := by
  refine NatTrans.ext (funext fun V => ?_)
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  rw [NatTrans.comp_app, CategoryTheory.Limits.zero_app, layerKerInfMono_app,
    layerKerInfπ_app, layerKerInfMonoApp, layerKerInfπApp, Category.assoc,
    ← Category.assoc (layerKerInfMidObjIso A m U V).inv, Iso.inv_hom_id, Category.id_comp]
  have h : _ := congrArg
    (fun t : (TateCohomology.kerInfShiftKerPcatFunctor
        (layerImgQuot U (V.obj.unop : Subgroup G)) m) ⟶
        TateCohomology.kerInfShiftKerQFunctor
          (layerImgQuot U (V.obj.unop : Subgroup G)) m =>
      t.app (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)))
    (TateCohomology.kerInflationRec_comp_zero (k := k)
      (layerImgQuot U (V.obj.unop : Subgroup G)) m)
  simp only [NatTrans.comp_app, CategoryTheory.Limits.zero_app] at h
  exact h

/-! ## The assembled layer recursive inflation-kernel short complex -/

/-- **The layer recursive inflation-kernel short complex** over
`LayerInfResIndexCat U`, for `n = m + 2`.  Assembled from the LEFT↪MIDDLE mono
`layerKerInfMono`, the MIDDLE↠RIGHT projection `layerKerInfπ`, and the
zero-composite condition `layerKerInfMono_comp_π`.  This is the FINAL deliverable
of the parent task `triviality-2-3-1-1-1-3-1-1-1-3-2-2-2-1`: the profinite/layer
realisation of the abstract recursion SES `kerInflationRecShortComplexFunctor`
(`InflationRestriction.lean`) transported to the finite-layer index category. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — layer recursive inflation-kernel SES
@[implicit_reducible]
noncomputable def layerKerInfRecShortComplex :
    ShortComplex (LayerInfResIndexCat U ⥤ ModuleCat.{u} k) :=
  ShortComplex.mk (layerKerInfMono A m U) (layerKerInfπ A m U)
    (layerKerInfMono_comp_π A m U)

@[simp]
theorem layerKerInfRecShortComplex_f :
    (layerKerInfRecShortComplex A m U).f = layerKerInfMono A m U :=
  rfl

@[simp]
theorem layerKerInfRecShortComplex_g :
    (layerKerInfRecShortComplex A m U).g = layerKerInfπ A m U :=
  rfl

/-- **Objectwise (per layer `V`) exactness** of the layer recursive
inflation-kernel short complex.  Transported per layer, across the per-layer
middle-term identification `layerKerInfMidObjIso` (an iso on the middle term;
identities on the outer terms), from the abstract objectwise exactness
`kerInflationRecShortComplexFunctor_eval_exact (U⧸V) m (A^V)`
(`InflationRestriction.lean`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — objectwise exactness of the layer SES
lemma layerKerInfRecShortComplex_eval_exact (V : LayerInfResIndexCat U) :
    ((layerKerInfRecShortComplex A m U).map
        ((CategoryTheory.evaluation (LayerInfResIndexCat U)
          (ModuleCat.{u} k)).obj V)).Exact := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  -- The layer SES evaluated at `V` is isomorphic to the abstract recursion SES
  -- evaluated at `(U⧸V, A^V)`, via `layerKerInfMidObjIso` on the middle term and
  -- the identity on the two outer terms; transport exactness across that iso.
  refine (ShortComplex.exact_iff_of_iso
    (S₁ := (layerKerInfRecShortComplex A m U).map
        ((CategoryTheory.evaluation (LayerInfResIndexCat U) (ModuleCat.{u} k)).obj V))
    (S₂ := (TateCohomology.kerInflationRecShortComplexFunctor
        (layerImgQuot U (V.obj.unop : Subgroup G)) m).map
        ((CategoryTheory.evaluation (Rep k (G ⧸ (V.obj.unop : Subgroup G)))
            (ModuleCat.{u} k)).obj (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))))
    ?_).2
    (TateCohomology.kerInflationRecShortComplexFunctor_eval_exact
      (layerImgQuot U (V.obj.unop : Subgroup G)) m
      (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)))
  refine ShortComplex.isoMk (Iso.refl _) (layerKerInfMidObjIso A m U V) (Iso.refl _)
    ?_ ?_
  · -- comm₁₂ : 𝟙 ≫ abstract mono = layerKerInfMonoApp ≫ midObjIso.hom
    change 𝟙 _ ≫ _ = layerKerInfMonoApp A m U V ≫ (layerKerInfMidObjIso A m U V).hom
    rw [Category.id_comp, layerKerInfMonoApp, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    rfl
  · -- comm₂₃ : midObjIso.hom ≫ abstract π = layerKerInfπApp
    change (layerKerInfMidObjIso A m U V).hom ≫ _ = layerKerInfπApp A m U V ≫ 𝟙 _
    rw [Category.comp_id, layerKerInfπApp]
    rfl

/-- **Objectwise mono of the left leg** of the assembled short complex.  Per
layer `V ≤ U` the `f` of `layerKerInfRecShortComplex` is a monomorphism
(`layerKerInfMono_app_mono`, from the abstract `kerInflationRecMonoNatTrans_app_mono`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — objectwise mono of the assembled left leg
instance layerKerInfRecShortComplex_f_app_mono (V : LayerInfResIndexCat U) :
    Mono ((layerKerInfRecShortComplex A m U).f.app V) := by
  rw [layerKerInfRecShortComplex_f]
  exact layerKerInfMono_app_mono A m U V

end ContinuousCohomology
