/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.ContinuousInfResErrorLayer
import CFT.ProfiniteCohomology.ContinuousInfResUSideColimitConj
import CFT.ProfiniteCohomology.FiniteGroupCohomologyColimit

/-!
# Colimit identification of the error-term layer functor

Building on `ContinuousInfResErrorLayer.lean` (which constructs the residual
`G/U`-representation error-term functor `errorLayer A U n : LayerInfResIndexCat U ⥤
Rep k (G ⧸ U)`, `V ↦ Hⁿ(U/V, A^V)`), this module identifies the **filtered
colimit** of `errorLayer` with the residual-`G/U` representation
`uSideColimConjRepresentation A U n` on the colimit apex of the plain `↥U`-side
finite-layer system (`ContinuousInfResUSideColimitConj.lean`), whose underlying
module is `colim_V Hⁿ(U/V, A^V) ≅ Hⁿ_cont(↥U, res A)`.

The identification is built in two layers:

* **Underlying `ModuleCat` level.**  The underlying-module diagram of `errorLayer
  A U n` is the raw layer system `V ↦ Hⁿ(U/V, A^V) = groupCohomology (Rep.res
  (layerImgQuot U V).subtype (A^V)) n` with transitions `layerInfResRawInfl`.  It
  is termwise isomorphic to the plain `↥U`-side diagram `uSideColimDiagram A U n`
  through `finiteGroupCohomologyIso` (after reconciling the two encodings of the
  layer subgroup `U/V ⊴ G ⧸ V` via `layerHom_range_eq_layerImgQuot`).  The
  naturality of this termwise iso is the *raw* commuting square
  `layerRangeInflMap_eq_infResRaw_sq` (`ContinuousInfResRightUSide.lean`),
  transported through `finiteGroupCohomologyIso`.  Assembled via `NatIso.ofComponents`
  and `HasColimit.isoOfNatIso` into
  `errorLayerColimModuleIso : colimit (errorLayer ⋙ forget₂) ≅ colimit (uSideColimDiagram)`.

* **`G/U`-equivariance (the crux).**  The termwise iso intertwines the residual
  `G/U`-conjugation action `errorLayerObj.ρ ⟦σ⟧ = conjEndo (A^V) (layerImgQuot U V)
  ⟦σ⟧` with the per-layer conjugation `uSideLayerConjEndo A U n σ V` used by
  `uSideColimConjRepresentation`.  This reduces, level by level, to
  `conjEndo_grpCohRes_transport`: the conjugation endomorphism transports along the
  subgroup equality `layerImgQuot U V = (layerHom ↑U V).range` (proved by `subst`).

## Main definitions

* `CFT.ProfiniteCohomology.conjEndo_grpCohRes_transport` — the crux equivariance
  ingredient: `conjEndo` transports along a subgroup equality.
* `CFT.ProfiniteCohomology.errorLayerModuleIsoObj` — the termwise underlying-module
  iso `Hⁿ(U/V, A^V) ≅ uSideColimDiagram.obj V`.
* `CFT.ProfiniteCohomology.errorLayerModuleDiagramIso` — the natural iso of
  underlying-module diagrams `errorLayer ⋙ forget₂ ≅ uSideColimDiagram`.
* `CFT.ProfiniteCohomology.errorLayerColimModuleIso` — the colimit iso
  `colimit (errorLayer ⋙ forget₂) ≅ colimit (uSideColimDiagram)` (= the underlying
  module of `uSideColimConjRepresentation A U n`).
-/

open CategoryTheory CategoryTheory.Limits Rep

namespace CFT.ProfiniteCohomology

universe u

section ErrorLayerColim

open Representation groupCohomology

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (U : OpenNormalSubgroup G) (n : ℕ)

omit [TopologicalSpace k] in
/-- **Transport of the conjugation endomorphism along an equality of subgroups**
(the crux of the `G/U`-equivariance of the error-layer colimit identification).
For equal normal subgroups `S = S'` of an ambient group `W` and a conjugating
element `σ : W`, the conjugation endomorphisms `σ_*` on `Hⁿ(S, B)` and `Hⁿ(S', B)`
agree up to the cohomology transport `eqToHom (grpCohRes_of_eq …)`.  Proved by
`subst`ing the subgroup equality. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — conjEndo transports along subgroup equality
theorem conjEndo_grpCohRes_transport {W : Type u} [Group W] (B : Rep.{u, u, u} k W)
    {S S' : Subgroup W} [S.Normal] [S'.Normal] (h : S = S') (σ : W) :
    CFT.Foundations.conjEndo B S σ n ≫ eqToHom (grpCohRes_of_eq B h n)
      = eqToHom (grpCohRes_of_eq B h n) ≫ CFT.Foundations.conjEndo B S' σ n := by
  subst h
  simp

/-- **The termwise underlying-module isomorphism** of the error-layer colimit
identification at a layer `V ≤ U`: the error-term value
`Hⁿ(U/V, A^V) = groupCohomology (Rep.res (layerImgQuot U V).subtype (A^V)) n`
(underlying `errorLayerObj A U n V`) is isomorphic to the plain `↥U`-side layer
value `uSideColimDiagram.obj V`, by reconciling the two encodings of `U/V ⊴ G ⧸ V`
(`layerHom_range_eq_layerImgQuot`, an `eqToIso`) and transporting through the
finite-group comparison iso `finiteGroupCohomologyIso`.

`@[implicit_reducible]`: an iso relabel — `eqToIso` of the subgroup-encoding equality composed
with the inverse of the known `finiteGroupCohomologyIso`. -/
-- blueprint.tex triviality:sylow (2) — termwise iso error value ≅ ↥U-side value
@[implicit_reducible]
noncomputable def errorLayerModuleIsoObj (V : LayerInfResIndexCat U) :
    (errorLayer A U n ⋙
        forget₂ (Rep.{u, u, u} k (G ⧸ (↑U : Subgroup G))) (ModuleCat.{u} k)).obj V
      ≅ (uSideColimDiagram A U n).obj V :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI := layerHom_range_normal U V.obj.unop
  eqToIso (grpCohRes_of_eq (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (layerHom_range_eq_layerImgQuot U V.obj.unop).symm n)
    ≪≫ (finiteGroupCohomologyIso
        (Rep.res ((layerHom (↑U : Subgroup G) V.obj.unop).range).subtype
          (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))) n).symm

omit [TotallyDisconnectedSpace G] in
/-- Explicit form of `(errorLayerModuleIsoObj A U n V).hom` as `eqToHom` of the
subgroup-encoding equality followed by `finiteGroupCohomologyIso⁻¹`, with the
*explicit* transport proof `grpCohRes_of_eq …` (so it matches the raw commuting
square `layerRangeInflMap_eq_infResRaw_sq`). -/
theorem errorLayerModuleIsoObj_hom (V : LayerInfResIndexCat U) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI := layerHom_range_normal U V.obj.unop
    (errorLayerModuleIsoObj A U n V).hom
      = eqToHom (grpCohRes_of_eq (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
          (layerHom_range_eq_layerImgQuot U V.obj.unop).symm n)
        ≫ (finiteGroupCohomologyIso
            (Rep.res ((layerHom (↑U : Subgroup G) V.obj.unop).range).subtype
              (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))) n).inv :=
  rfl

/-- Generic category-theoretic cancellation used to finish
`errorLayerModuleIsoObj_naturality`: given the raw commuting square `hsq` and the
iso cancellation `hid : fPinv ≫ fPhom = 𝟙`, the transported square commutes.  Stated
over abstract objects/morphisms so it can be applied by `exact` (using defeq to
bridge the two — syntactically distinct but defeq — `finiteGroupCohomologyIso`
components). -/
private theorem errorLayerNaturalityCancel {C : Type*} [Category C]
    {O1 O2 O3 O4 O5 O6 : C}
    (raw : O1 ⟶ O2) (eQ : O2 ⟶ O3) (fQinv : O3 ⟶ O4)
    (eP : O1 ⟶ O5) (fPinv : O5 ⟶ O6) (fPhom : O6 ⟶ O5) (g : O5 ⟶ O3)
    (hid : fPinv ≫ fPhom = 𝟙 O5)
    (hsq : raw ≫ eQ = eP ≫ g) :
    raw ≫ eQ ≫ fQinv = (eP ≫ fPinv) ≫ fPhom ≫ g ≫ fQinv := by
  have hR : (eP ≫ fPinv) ≫ fPhom ≫ g ≫ fQinv = eP ≫ g ≫ fQinv := by
    rw [Category.assoc, ← Category.assoc fPinv, hid, Category.id_comp]
  rw [hR, ← Category.assoc, hsq, Category.assoc]

omit [TotallyDisconnectedSpace G] in
/-- **Naturality of the termwise iso** `errorLayerModuleIsoObj`: the error-layer
inflation `layerInfResRawInfl` (underlying `errorLayer.map`) and the `↥U`-side
inflation `uSideInflationMap` (`uSideColimDiagram.map`) are intertwined by the
termwise isos.  This reduces to the raw commuting square
`layerRangeInflMap_eq_infResRaw_sq` transported through `finiteGroupCohomologyIso`.

The proof spells the whole equation out in the raw (`forgetTopModuleCat`) types
as a local `have key`, where all occurrences of `finiteGroupCohomologyIso` are
syntactically consistent, so `Iso.inv_hom_id_assoc` cancels `fgc_P.inv ≫ fgc_P.hom`
and `hsq` applies; the ambient goal (phrased through `(uSideColimDiagram _).obj _`,
a `def` that does not reduce to the `forgetTop` form at `instances` transparency)
then follows by `exact key` up to definitional unfolding. -/
-- blueprint.tex triviality:sylow (2) — naturality of the termwise error-layer iso
theorem errorLayerModuleIsoObj_naturality {P Q : LayerInfResIndexCat U} (f : P ⟶ Q) :
    (errorLayer A U n ⋙
        forget₂ (Rep.{u, u, u} k (G ⧸ (↑U : Subgroup G))) (ModuleCat.{u} k)).map f ≫
        (errorLayerModuleIsoObj A U n Q).hom
      = (errorLayerModuleIsoObj A U n P).hom ≫ (uSideColimDiagram A U n).map f := by
  have h : (Q.obj.unop : Subgroup G) ≤ P.obj.unop :=
    fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx
  have : (P.obj.unop : Subgroup G).Normal := P.obj.unop.isNormal'
  have : (Q.obj.unop : Subgroup G).Normal := Q.obj.unop.isNormal'
  have := layerHom_range_normal U P.obj.unop
  have := layerHom_range_normal U Q.obj.unop
  have hL : (errorLayer A U n ⋙
      forget₂ (Rep.{u, u, u} k (G ⧸ (↑U : Subgroup G))) (ModuleCat.{u} k)).map f
      = layerInfResRawInfl A U h n := rfl
  have hR : (uSideColimDiagram A U n).map f = uSideInflationMap A (↑U : Subgroup G) h n := rfl
  have hsq := layerRangeInflMap_eq_infResRaw_sq A U n (V := P) (V' := Q) h
  rw [hL, hR, uSideInflationMap, errorLayerModuleIsoObj_hom, errorLayerModuleIsoObj_hom]
  exact errorLayerNaturalityCancel _ _ _ _ _ _ _ (Iso.inv_hom_id _) hsq

/-- **The natural iso of underlying-module diagrams**
`errorLayer A U n ⋙ forget₂ ≅ uSideColimDiagram A U n`, assembled from the
termwise isos `errorLayerModuleIsoObj` via `NatIso.ofComponents`.

`@[implicit_reducible]`: a transparent wrapper — `NatIso.ofComponents` of the known
`errorLayerModuleIsoObj`, the naturality being a `Prop` field. -/
-- blueprint.tex triviality:sylow (2) — natural iso of underlying-module diagrams
@[implicit_reducible]
noncomputable def errorLayerModuleDiagramIso :
    errorLayer A U n ⋙
        forget₂ (Rep.{u, u, u} k (G ⧸ (↑U : Subgroup G))) (ModuleCat.{u} k)
      ≅ uSideColimDiagram A U n :=
  NatIso.ofComponents (fun V => errorLayerModuleIsoObj A U n V)
    (fun f => errorLayerModuleIsoObj_naturality A U n f)

/-- **The colimit isomorphism** of the underlying-module diagrams:
`colimit (errorLayer A U n ⋙ forget₂) ≅ colimit (uSideColimDiagram A U n)`.  The
RHS apex is the underlying module of the residual-`G/U` representation
`uSideColimConjRepresentation A U n`, itself `≅ Hⁿ_cont(↥U, res A)` via
`uSideLayerColimitIso`.  Obtained by `HasColimit.isoOfNatIso` from
`errorLayerModuleDiagramIso`. -/
-- blueprint.tex triviality:sylow (2) — colimit iso of underlying-module diagrams
noncomputable def errorLayerColimModuleIso :
    colimit (errorLayer A U n ⋙
        forget₂ (Rep.{u, u, u} k (G ⧸ (↑U : Subgroup G))) (ModuleCat.{u} k))
      ≅ colimit (uSideColimDiagram A U n) :=
  HasColimit.isoOfNatIso (errorLayerModuleDiagramIso A U n)

end ErrorLayerColim

section ErrorLayerVanishing

open Representation groupCohomology

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (U : OpenNormalSubgroup G)

/-- `Rep k (G ⧸ U)` has colimits of shape the layer index category, transported from
`Action (ModuleCat k) (G ⧸ U)` across the equivalence `Rep.RepToAction`.  Needed so
that `colimit (errorH1Layer A U)` (a `Rep k (G ⧸ U)`-valued diagram) elaborates. -/
instance hasColimitsOfShape_layerInfResIndexCat_rep :
    HasColimitsOfShape (LayerInfResIndexCat U)
      (Rep.{u, u, u} k (G ⧸ (↑U : Subgroup G))) :=
  Adjunction.hasColimitsOfShape_of_equivalence
    (Rep.RepToAction k (G ⧸ (↑U : Subgroup G)))

/-- **The underlying module of the error-layer colimit vanishes** under the
degree-`1` whole-`↥U` continuous vanishing hypothesis.

The underlying module of `colimit (errorH1Layer A U)` is `colimit (errorLayer A U 1
⋙ forget₂)` (`forget₂ (Rep k (G ⧸ U)) (ModuleCat k)` preserves colimits), which the
underlying-module colimit iso `errorLayerColimModuleIso` identifies with
`colimit (uSideColimDiagram A U 1)`, in turn identified by `uSideLayerInfResColimIso`
with the forgotten continuous cohomology `H¹_cont(↥U, res A)`; the latter is a zero
object by `hvanish1`. -/
-- blueprint.tex triviality:sylow (2) — underlying module of colim errorH1Layer is zero
theorem isZero_forget₂_colimit_errorH1Layer (hA : IsDiscrete A)
    (hvanish1 : IsZero
      (continuousCohomology 1 (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    IsZero ((forget₂ (Rep.{u, u, u} k (G ⧸ (↑U : Subgroup G))) (ModuleCat.{u} k)).obj
      (colimit (errorH1Layer A U))) := by
  refine IsZero.of_iso ?_
    (preservesColimitIso (forget₂ (Rep.{u, u, u} k (G ⧸ (↑U : Subgroup G))) (ModuleCat.{u} k))
      (errorH1Layer A U))
  refine IsZero.of_iso ?_
    ((errorLayerColimModuleIso A U 1).trans (uSideLayerInfResColimIso A 1 U hA))
  exact Functor.map_isZero _ hvanish1

/-- **The error-layer colimit is a zero object in `Rep k (G ⧸ U)`** under the
degree-`1` whole-`↥U` continuous vanishing hypothesis.  Reflected from
`isZero_forget₂_colimit_errorH1Layer` through the faithful additive forgetful
functor `forget₂ (Rep k (G ⧸ U)) (ModuleCat k)`. -/
-- blueprint.tex triviality:sylow (2) — colim errorH1Layer is a zero Rep
theorem isZero_colimit_errorH1Layer (hA : IsDiscrete A)
    (hvanish1 : IsZero
      (continuousCohomology 1 (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    IsZero (colimit (errorH1Layer A U)) := by
  rw [IsZero.iff_id_eq_zero]
  apply (forget₂ (Rep.{u, u, u} k (G ⧸ (↑U : Subgroup G))) (ModuleCat.{u} k)).map_injective
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
  exact (IsZero.iff_id_eq_zero _).mp (isZero_forget₂_colimit_errorH1Layer A U hA hvanish1)

/-- **Finite-error colimit-vanishing lemma**
(`triviality-2-3-1-1-1-3-1-1-1-3-1-1-2-1-3`): under the degree-`1` whole-`↥U`
continuous vanishing hypothesis, the filtered colimit over the layer index `V ≤ U`
of the finite error terms `Hᵖ(G ⧸ U, H¹(U/V, A^V))` is a zero object, for every
`p`.

The residual quotient `(G/V)/(U/V) ≅ G ⧸ U` is fixed across the filtered index
`V`, so the error terms are the values of `errorH1Layer A U ⋙ groupCohomology.functor
k (G ⧸ U) p`.  Since `G ⧸ U` is finite, `Hᵖ(G ⧸ U, −)` commutes with the filtered
colimit (`preservesColimitsOfShape_groupCohomologyFunctor`), so the colimit is
`Hᵖ(G ⧸ U, colim_V H¹(U/V, A^V))`; the coefficient colimit `colim errorH1Layer` is
a zero object (`isZero_colimit_errorH1Layer`, via
`colim_V H¹(U/V, A^V) ≅ H¹_cont(↥U, res A) = 0`), hence so is its cohomology. -/
-- blueprint.tex triviality:sylow (2) — colim_V Hᵖ(G/U, H¹(U/V, A^V)) = 0
theorem errorH1Layer_groupCohomology_colim_isZero (hA : IsDiscrete A) (p : ℕ)
    (hvanish1 : IsZero
      (continuousCohomology 1 (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    IsZero (colimit (errorH1Layer A U ⋙
      groupCohomology.functor k (G ⧸ (↑U : Subgroup G)) p)) := by
  have : Finite (G ⧸ (↑U : Subgroup G)) := inferInstance
  have : Fintype (G ⧸ (↑U : Subgroup G)) := Fintype.ofFinite _
  have := preservesColimitsOfShape_groupCohomologyFunctor (k := k)
    (G ⧸ (↑U : Subgroup G)) (J := LayerInfResIndexCat U) p
  refine IsZero.of_iso ?_
    (preservesColimitIso (groupCohomology.functor k (G ⧸ (↑U : Subgroup G)) p)
      (errorH1Layer A U)).symm
  exact Functor.map_isZero _ (isZero_colimit_errorH1Layer A U hA hvanish1)

end ErrorLayerVanishing

section ErrorLayerRepIso

open Representation groupCohomology

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (U : OpenNormalSubgroup G) (n : ℕ)

set_option backward.isDefEq.respectTransparency.types false in
omit [TotallyDisconnectedSpace G] in
/-- **Levelwise equivariance square** (element form) of the error-layer colimit
identification: the termwise underlying-module iso `errorLayerModuleIsoObj`
intertwines the residual `G/U`-conjugation action `errorLayerObj.ρ ⟦σ⟧`
(`errorLayerObj_ρ_apply` = `conjEndo (A^V) (layerImgQuot U V) ⟦σ⟧`) with the
`↥U`-side per-layer conjugation `uSideLayerConjEndo A U n σ V`.  Reduces, level by
level, to `conjEndo_grpCohRes_transport` (conjEndo transports along the subgroup
equality `layerImgQuot U V = (layerHom ↑U V).range`) plus cancellation of
`finiteGroupCohomologyIso`.  Proved element-wise so the two reducibly-defeq object
heads `cohomology`/`groupCohomology` need only agree up to defeq for application,
not for keyed `rw` matching. -/
-- blueprint.tex triviality:sylow (2) — levelwise equivariance (element form)
theorem errorLayerModuleIsoObj_hom_conjEndo (V : LayerInfResIndexCat U) (σ : G)
    (x : (errorLayer A U n ⋙
        forget₂ (Rep.{u, u, u} k (G ⧸ (↑U : Subgroup G))) (ModuleCat.{u} k)).obj V) :
    (errorLayerModuleIsoObj A U n V).hom.hom
        ((errorLayerObj A U n V).ρ (σ : G ⧸ (↑U : Subgroup G)) x)
      = (uSideLayerConjEndo A U n σ V.obj.unop).hom
          ((errorLayerModuleIsoObj A U n V).hom.hom x) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have := layerHom_range_normal U V.obj.unop
  rw [errorLayerObj_ρ_apply]
  -- Abbreviations for the four building-block morphisms.
  set eqh := eqToHom (grpCohRes_of_eq (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
    (layerHom_range_eq_layerImgQuot U V.obj.unop).symm n) with heqh
  set fgc := finiteGroupCohomologyIso
    (Rep.res ((layerHom (↑U : Subgroup G) V.obj.unop).range).subtype
      (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))) n with hfgc
  set cjL := CFT.Foundations.conjEndo (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
    (layerImgQuot U (V.obj.unop : Subgroup G)) (σ : G ⧸ (V.obj.unop : Subgroup G)) n with hcjL
  set cjR := CFT.Foundations.conjEndo (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
    ((layerHom (↑U : Subgroup G) V.obj.unop).range) (σ : G ⧸ (V.obj.unop : Subgroup G)) n with hcjR
  -- Transport (`conjEndo` along the subgroup equality), applied at `x`.
  have htr' : eqh.hom (cjL.hom x) = cjR.hom (eqh.hom x) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (conjEndo_grpCohRes_transport (n := n)
        (B := Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
        (h := (layerHom_range_eq_layerImgQuot U V.obj.unop).symm)
        (σ := (σ : G ⧸ (V.obj.unop : Subgroup G))))) x
  -- Cancellation of the finite-group comparison iso.
  have hcancel : ∀ w, fgc.hom.hom (fgc.inv.hom w) = w := fun w =>
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom fgc.inv_hom_id) w
  -- Both sides reduce definitionally to `fgc.inv`/`eqh`/`conjEndo` composites.
  change fgc.inv.hom (eqh.hom (cjL.hom x))
      = fgc.inv.hom (cjR.hom (fgc.hom.hom (fgc.inv.hom (eqh.hom x))))
  rw [htr', hcancel]

set_option backward.isDefEq.respectTransparency.types false in
/-- **The per-layer equivariant leg** `errorLayerObj A U n V ⟶
Rep.of (uSideColimConjRepresentation A U n)` of the error-layer colimit cocone in
`Rep k (G ⧸ U)`: the underlying module map is the termwise iso
`errorLayerModuleIsoObj` followed by the colimit coprojection
`colimit.ι (uSideColimDiagram A U n) V`.  Equivariance is the levelwise square
`errorLayerModuleIsoObj_hom_conjEndo` combined with
`uSideColimConjRepresentation_mk` and `ι_colimMap`. -/
-- blueprint.tex triviality:sylow (2) — per-layer equivariant leg
noncomputable def errorLayerColimRepLeg (V : LayerInfResIndexCat U) :
    (errorLayer A U n).obj V ⟶ Rep.of (uSideColimConjRepresentation A U n) :=
  haveI : (↑U : Subgroup G).Normal := U.isNormal'
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap
    (errorLayerObj A U n V).ρ (uSideColimConjRepresentation A U n)
    (((errorLayerModuleIsoObj A U n V).hom ≫ colimit.ι (uSideColimDiagram A U n) V).hom)
    (fun g v => by
      induction g using QuotientGroup.induction_on with
      | _ σ =>
        -- `ι_colimMap` applied at `errorLayerModuleIsoObj.hom.hom v`.
        have hic := congrArg
          (fun m => (ModuleCat.Hom.hom m) ((errorLayerModuleIsoObj A U n V).hom.hom v))
          (ι_colimMap (uSideColimConjNatTrans A U n σ) V)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
          uSideColimConjNatTrans_app] at hic
        -- Reduce both sides to `ι`-of-`uSideLayerConjEndo` via the levelwise square,
        -- `uSideColimConjRepresentation_mk`, and `hic`; all remaining steps are defeq.
        change (colimit.ι (uSideColimDiagram A U n) V).hom
            ((errorLayerModuleIsoObj A U n V).hom.hom
              ((errorLayerObj A U n V).ρ (σ : G ⧸ (↑U : Subgroup G)) v))
          = (uSideColimConjRepresentation A U n) (σ : G ⧸ (↑U : Subgroup G))
              ((colimit.ι (uSideColimDiagram A U n) V).hom
                ((errorLayerModuleIsoObj A U n V).hom.hom v))
        rw [errorLayerModuleIsoObj_hom_conjEndo, uSideColimConjRepresentation_mk]
        exact hic.symm))

omit [TotallyDisconnectedSpace G] in
/-- The underlying `ModuleCat` map of the per-layer leg is the termwise iso
followed by the coprojection `colimit.ι (uSideColimDiagram A U n) V`. -/
@[simp]
theorem errorLayerColimRepLeg_forget₂ (V : LayerInfResIndexCat U) :
    (forget₂ (Rep.{u, u, u} k (G ⧸ (↑U : Subgroup G))) (ModuleCat.{u} k)).map
        (errorLayerColimRepLeg A U n V)
      = (errorLayerModuleIsoObj A U n V).hom ≫ colimit.ι (uSideColimDiagram A U n) V := by
  rfl

omit [TotallyDisconnectedSpace G] in
/-- Cocone compatibility of the per-layer legs: for `f : P ⟶ Q`,
`errorLayer.map f ≫ leg Q = leg P`.  Checked on underlying modules (`forget₂`
faithful) via the naturality of the termwise iso
(`errorLayerModuleIsoObj_naturality`) and `colimit.w`. -/
theorem errorLayerColimRepLeg_naturality {P Q : LayerInfResIndexCat U} (f : P ⟶ Q) :
    (errorLayer A U n).map f ≫ errorLayerColimRepLeg A U n Q
      = errorLayerColimRepLeg A U n P := by
  apply (forget₂ (Rep.{u, u, u} k (G ⧸ (↑U : Subgroup G))) (ModuleCat.{u} k)).map_injective
  have key : (errorLayer A U n ⋙
          forget₂ (Rep.{u, u, u} k (G ⧸ (↑U : Subgroup G))) (ModuleCat.{u} k)).map f ≫
        ((errorLayerModuleIsoObj A U n Q).hom ≫ colimit.ι (uSideColimDiagram A U n) Q)
      = (errorLayerModuleIsoObj A U n P).hom ≫ colimit.ι (uSideColimDiagram A U n) P := by
    rw [← Category.assoc, errorLayerModuleIsoObj_naturality, Category.assoc,
      colimit.w (uSideColimDiagram A U n) f]
  refine (Functor.map_comp _ _ _).trans (Eq.trans ?_ (errorLayerColimRepLeg_forget₂ A U n P).symm)
  refine Eq.trans (congrArg (fun z => (forget₂ (Rep.{u, u, u} k (G ⧸ (↑U : Subgroup G)))
    (ModuleCat.{u} k)).map ((errorLayer A U n).map f) ≫ z)
    (errorLayerColimRepLeg_forget₂ A U n Q)) key

/-- **The error-layer colimit cocone in `Rep k (G ⧸ U)`** with apex the residual
representation `Rep.of (uSideColimConjRepresentation A U n)` and per-layer legs
`errorLayerColimRepLeg`.

`@[implicit_reducible]`: a transparent wrapper — the cocone of the known legs
`errorLayerColimRepLeg`, the naturality being a `Prop` field. -/
-- blueprint.tex triviality:sylow (2) — the equivariant error-layer colimit cocone
@[implicit_reducible]
noncomputable def errorLayerColimRepCocone : Cocone (errorLayer A U n) where
  pt := Rep.of (uSideColimConjRepresentation A U n)
  ι :=
    { app := errorLayerColimRepLeg A U n
      naturality := fun P Q f => by
        simp only [Functor.const_obj_map]
        exact errorLayerColimRepLeg_naturality A U n f }

/-- The forward `Rep k (G ⧸ U)` morphism `colimit (errorLayer A U n) ⟶
Rep.of (uSideColimConjRepresentation A U n)` induced by the equivariant cocone.

`@[implicit_reducible]`: a transparent wrapper — `colimit.desc` of the known cocone
`errorLayerColimRepCocone`. -/
@[implicit_reducible]
noncomputable def errorLayerColimRepDesc :
    colimit (errorLayer A U n) ⟶ Rep.of (uSideColimConjRepresentation A U n) :=
  colimit.desc (errorLayer A U n) (errorLayerColimRepCocone A U n)

omit [TotallyDisconnectedSpace G] in
/-- The underlying `ModuleCat` map of `errorLayerColimRepDesc` is the composite of
the colimit-preservation iso of `forget₂` with the underlying-module colimit iso
`errorLayerColimModuleIso` — a composite of isomorphisms.  Checked on the
preserved-colimit coprojections `forget₂.map (colimit.ι (errorLayer A U n) V)`. -/
theorem forget₂_errorLayerColimRepDesc :
    (forget₂ (Rep.{u, u, u} k (G ⧸ (↑U : Subgroup G))) (ModuleCat.{u} k)).map
        (errorLayerColimRepDesc A U n)
      = (preservesColimitIso
          (forget₂ (Rep.{u, u, u} k (G ⧸ (↑U : Subgroup G))) (ModuleCat.{u} k))
          (errorLayer A U n)).hom ≫ (errorLayerColimModuleIso A U n).hom := by
  rw [← Iso.inv_comp_eq]
  refine colimit.hom_ext (fun V => ?_)
  have hleg : colimit.ι (errorLayer A U n) V ≫ errorLayerColimRepDesc A U n
      = errorLayerColimRepLeg A U n V := colimit.ι_desc _ _
  rw [ι_preservesColimitIso_inv_assoc]
  rw [← Functor.map_comp]
  rw [hleg, errorLayerColimRepLeg_forget₂, errorLayerColimModuleIso,
    HasColimit.ι_isoOfNatIso_hom]
  simp only [errorLayerModuleDiagramIso, NatIso.ofComponents_hom_app]

/-- **The `Rep k (G ⧸ U)` colimit identification of the error-layer functor**
(deliverables (1)+(2)): the filtered colimit of the residual `G/U`-representation
error-term functor `errorLayer A U n` is isomorphic, *as a `G ⧸ U`-representation*,
to `Rep.of (uSideColimConjRepresentation A U n)`, the `G ⧸ U`-conjugation
representation on the colimit apex of the plain `↥U`-side finite-layer system
(whose underlying module is `colim_V Hⁿ(U/V, A^V) ≅ Hⁿ_cont(↥U, res A)`).

The underlying map of `errorLayerColimRepDesc` is a composite of the
colimit-preservation iso of `forget₂` and the underlying-module colimit iso
`errorLayerColimModuleIso`, hence an isomorphism; `forget₂` reflects isos. -/
-- blueprint.tex triviality:sylow (2) — Rep k (G/U) iso colim errorLayer ≅ uSideColimConjRep
noncomputable def errorLayerColimRepIso :
    colimit (errorLayer A U n) ≅ Rep.of (uSideColimConjRepresentation A U n) := by
  haveI : IsIso ((forget₂ (Rep.{u, u, u} k (G ⧸ (↑U : Subgroup G))) (ModuleCat.{u} k)).map
      (errorLayerColimRepDesc A U n)) := by
    rw [forget₂_errorLayerColimRepDesc]; infer_instance
  haveI : IsIso (errorLayerColimRepDesc A U n) :=
    isIso_of_reflects_iso _
      (forget₂ (Rep.{u, u, u} k (G ⧸ (↑U : Subgroup G))) (ModuleCat.{u} k))
  exact asIso (errorLayerColimRepDesc A U n)

/-- The degree-`1` case requested by the parent task:
`colimit (errorH1Layer A U) ≅ Rep.of (uSideColimConjRepresentation A U 1)`. -/
-- blueprint.tex triviality:sylow (2) — degree-1 Rep k (G/U) error-layer colimit iso
noncomputable abbrev errorH1LayerColimRepIso :
    colimit (errorH1Layer A U) ≅ Rep.of (uSideColimConjRepresentation A U 1) :=
  errorLayerColimRepIso A U 1

end ErrorLayerRepIso

end CFT.ProfiniteCohomology
