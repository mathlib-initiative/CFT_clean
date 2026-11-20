/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityResidualLimitComparison

public import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# Part 9 (residual): `UN_U A = varprojlim_V N_{U/V} A(V)` at the coefficient level

This module is the **residual-rep analogue** of
`CFT/ClassFormations/NormImageTowerLimit.lean`
(`normImageTowerDiagram`, `normImageTowerCone`, `normImageTowerConeIsLimit`,
and the `ModuleCat`-valued push-forward `coeffModuleDiagram`/`coeffModuleCone`/
`coeffModuleIsLimit`).

For a flexible family `F : FlexibleFamily A`, a level-compactness hypothesis
`hlc : IsLevelCompact A`, and a fixed `U : OpenNormalSubgroup G`, over the
cofiltered poset `normImageHomIndex U = ↥(Set.Iic U)` it builds:

* `residualNormImageTowerDiagram F U : normImageHomIndex U ⥤ Rep k (G ⧸ U)` with
  `obj V := residualNormImageRep F V.2 = N_{U/V} A(V)` and transition maps the
  residual tower inclusions `residualNormImageTowerIncl F (leOfHom f) W.2`;
* `residualNormImageTowerCone F hlc U` — the cone with apex
  `layerUniversalNormsRep A U = UN_U A` and legs
  `residualUniversalNormsToNormImage F hlc V.2`;
* `residualNormImageTowerConeIsLimit F hlc U` — the categorical-limit witness
  (`UN_U A = ⋂_V N_{U/V} A(V)` at the coefficient-module level);
* the `ModuleCat k`-valued push-forward through
  `forget₂ (Rep k (G ⧸ U)) (ModuleCat k)`
  (`residualCoeffModuleDiagram`/`Cone`/`IsLimit`), residual analogue of
  `coeffModuleDiagram`/`Cone`/`IsLimit`, using `Rep.preservesLimits_forget`.

Unlike the layer case where the `A^V`-intersections are exact, the residual
carrier only *embeds* into each residual level via
`residualUniversalNormsToNormImage`, which requires `hlc`.

## Reuse

`residualNormImageRep`, `residualNormImageSubtype`,
`residualNormImageTowerIncl(_self/_comp)`, `residualUniversalNormsToNormImage`
(+ `_comp_subtype`, `_comp_towerIncl`), `layerUniversalNormsRep`,
`normImageHomIndex`; `Rep.preservesLimits_forget`.  Mirrors
`NormImageTowerLimit.lean` closely.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {A : Rep.{u} k G}

/-! ## The residual coefficient tower diagram -/

/-- The **residual coefficient norm-image tower diagram**
`F : {V // V ≤ U} ⥤ Rep k (G ⧸ U)`, `V ↦ residualNormImageRep F V.2 = N_{U/V} A(V)`,
sending a morphism `V ⟶ W` (`V ≤ W`) to the residual tower inclusion
`residualNormImageTowerIncl F (leOfHom f) W.2 : N_{U/V} A(V) ↪ N_{U/W} A(W)`.
Functoriality is the identity/composition laws
`residualNormImageTowerIncl_self`/`_comp`.  Residual analogue of
`normImageTowerDiagram`; needs no compactness hypotheses. -/
-- blueprint.tex cf:universal-norms-lc (residual coefficient varprojlim tower)
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- `@[implicit_reducible]`: a transparent wrapper — a `Functor` literal whose `obj`/`map` are
-- known terms (`residualNormImageRep`, `residualNormImageTowerIncl`) and whose laws are Prop
-- fields (as `normImageTowerDiagram`).
@[implicit_reducible]
noncomputable def residualNormImageTowerDiagram (F : FlexibleFamily A)
    (U : OpenNormalSubgroup G) :
    normImageHomIndex U ⥤ Rep k (G ⧸ U.toSubgroup) where
  obj V := residualNormImageRep F V.property
  map {_ W} f := residualNormImageTowerIncl F (leOfHom f) W.property
  map_id V := residualNormImageTowerIncl_self F V.property
  map_comp {_ _ V₃} f g :=
    (residualNormImageTowerIncl_comp F (leOfHom f) (leOfHom g) V₃.property).symm

omit [TotallyDisconnectedSpace G] in
/-- Definitional unfolding of the residual tower diagram's transition map. -/
-- blueprint.tex cf:universal-norms-lc (residual coefficient varprojlim tower)
theorem residualNormImageTowerDiagram_map (F : FlexibleFamily A)
    (U : OpenNormalSubgroup G) {V W : normImageHomIndex U} (f : V ⟶ W) :
    (residualNormImageTowerDiagram F U).map f
      = residualNormImageTowerIncl F (leOfHom f) W.property :=
  rfl

/-! ## The universal-norms cone -/

/-- The **cone over the residual coefficient norm-image tower from the
universal-norms carrier** (`\label{cf:universal-norms-lc}`, `i ≤ -2`).  Apex
`layerUniversalNormsRep A U = UN_U A`, leg at `V ≤ U` the corestriction
`residualUniversalNormsToNormImage F hlc V.2 : UN_U A ↪ N_{U/V} A(V)`.  Cone
naturality is the compatibility square
`residualUniversalNormsToNormImage_comp_towerIncl`.  Residual analogue of
`normImageTowerCone`. -/
-- blueprint.tex cf:universal-norms-lc (`UN_U A = varprojlim_V N_{U/V} A(V)`)
-- blueprint.tex cf:flexibility
noncomputable def residualNormImageTowerCone (F : FlexibleFamily A)
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    Limits.Cone (residualNormImageTowerDiagram F U) where
  pt := layerUniversalNormsRep A U
  π :=
    { app := fun V => residualUniversalNormsToNormImage F hlc V.property
      naturality := fun V W f => by
        refine (Category.id_comp _).trans ?_
        exact (residualUniversalNormsToNormImage_comp_towerIncl F hlc (leOfHom f) W.property).symm }

/-! ## `UN_U A` is the limit -/

/-- **`UN_U A = layerUniversalNormsRep A U` is the categorical limit of the
residual coefficient norm-image tower** (`\label{cf:universal-norms-lc}`,
`i ≤ -2`; the `⋂_V = varprojlim_V` identification at the coefficient-module
level `UN_U A = ⋂_V N_{U/V} A(V)`).  Limits in `Rep k H` are computed on the
underlying modules; the membership/limit argument — that the top leg of any cone
lands in every residual level `N_{U/V} A(V)` and hence in the `UN_U`-image — is
the residual analogue of `normImageTowerConeIsLimit` and, unlike the layer case,
requires `hlc`.  Proof deferred. -/
-- blueprint.tex cf:universal-norms-lc (`UN_U A = varprojlim_V N_{U/V} A(V)`)
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
noncomputable def residualNormImageTowerConeIsLimit (F : FlexibleFamily A)
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    Limits.IsLimit (residualNormImageTowerCone F hlc U) where
  lift s :=
    -- `w2 := s.π.app (topIdx U) ≫ (N_{U/U} A(U) ↪ A(U)) ≫ (A(U) ↪ A^U)`,
    -- landing in `A^U`, then corestrict to `UN_U A = layerUniversalNorms A U`.
    let w2 : s.pt ⟶ Rep.quotientToInvariants A U.toSubgroup :=
      s.π.app (topIdx U) ≫ residualNormImageSubtype F (topIdx U).property ≫ F.inclusion U
    -- The `A^U`-value of `w2` at `x` is the double-`.val` of every leg `s.π.app V x`,
    -- which lands in `N_{U/V} A(V)`, so its underlying `A^U`-value is a genuine
    -- `layerNormTransition`-norm from `A^V`; hence `w2.hom x ∈ ⋂_V N_{U/V} A^V
    -- = layerUniversalNorms A U`.  Unlike the layer case the residual carrier only
    -- embeds, so we descend residual norms to ambient norms via
    -- `residualNormTransitionMap_coe` (`hlc` enters through the residual objects).
    have hmem : ∀ x, w2.hom x ∈ layerUniversalNorms A U := by
      intro x
      rw [mem_layerUniversalNorms]
      intro V
      -- Double-`.val` extractor: through the residual tower inclusion (a
      -- `Submodule.inclusion`, so `.val` commutes) and into `A^U`.
      have hval := congrArg
        (fun t : s.pt ⟶ (residualNormImageTowerDiagram F U).obj (topIdx U) =>
          ((t.hom x).val : (F.residualRep U).V).val)
        (s.w (homOfLE (le_topIdx V)))
      -- `w2.hom x = (((s.π.app V).hom x).val).val`.
      have hwv : w2.hom x = (((s.π.app V).hom x).val : (F.residualRep U).V).val := hval.symm
      rw [hwv]
      -- `((s.π.app V).hom x).val ∈ range (residualNormTransitionMap V.2)`.
      obtain ⟨c, hc⟩ := ((s.π.app V).hom x).property
      refine ⟨(c : (F.residualRep V).V).val, ?_⟩
      rw [← F.residualNormTransitionMap_coe V.property c, hc]
    Rep.ofHom
      { toLinearMap := LinearMap.codRestrict (layerUniversalNorms A U) w2.hom.toLinearMap hmem
        isIntertwining' := fun g => by
          refine LinearMap.ext (fun x => Subtype.ext ?_)
          exact (Rep.hom_comm_apply w2 g x :
            w2.hom ((s.pt.ρ) g x) = (Rep.quotientToInvariants A U.toSubgroup).ρ g (w2.hom x)) }
  fac s V := by
    refine Rep.hom_ext ?_
    ext x
    apply Subtype.ext
    apply Subtype.ext
    exact (congrArg
      (fun t : s.pt ⟶ (residualNormImageTowerDiagram F U).obj (topIdx U) =>
        ((t.hom x).val : (F.residualRep U).V).val)
      (s.w (homOfLE (le_topIdx V)))).symm
  uniq s m hm := by
    refine Rep.hom_ext ?_
    ext x
    apply Subtype.ext
    have hval := congrArg
      (fun t : s.pt ⟶ (residualNormImageTowerDiagram F U).obj (topIdx U) =>
        ((t.hom x).val : (F.residualRep U).V).val)
      (hm (topIdx U))
    exact hval

/-! ## The `ModuleCat k`-valued push-forward -/

/-- The **residual coefficient tower as a `ModuleCat k`-valued diagram**, the
composite `residualNormImageTowerDiagram F U ⋙ forget₂ (Rep k (G ⧸ U)) (ModuleCat k)`.
Residual analogue of `coeffModuleDiagram`. -/
-- blueprint.tex cf:universal-norms-lc (residual coefficient varprojlim tower, ModuleCat)
-- `@[implicit_reducible]`: a transparent wrapper — the functor composite
-- `residualNormImageTowerDiagram F U ⋙ forget₂ _ _` (as `coeffModuleDiagram`).
@[implicit_reducible]
noncomputable def residualCoeffModuleDiagram (F : FlexibleFamily A)
    (U : OpenNormalSubgroup G) :
    normImageHomIndex U ⥤ ModuleCat.{u} k :=
  residualNormImageTowerDiagram F U ⋙ forget₂ (Rep k (G ⧸ U.toSubgroup)) (ModuleCat k)

/-- The universal-norms cone over `residualCoeffModuleDiagram`, obtained by pushing
`residualNormImageTowerCone` through the forgetful functor.  Residual analogue of
`coeffModuleCone`. -/
-- blueprint.tex cf:universal-norms-lc
noncomputable def residualCoeffModuleCone (F : FlexibleFamily A)
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    Limits.Cone (residualCoeffModuleDiagram F U) :=
  (forget₂ (Rep k (G ⧸ U.toSubgroup)) (ModuleCat k)).mapCone
    (residualNormImageTowerCone F hlc U)

/-- **`UN_U A` is the limit of the `ModuleCat k`-valued residual coefficient
tower.**  Since `forget₂ (Rep k (G ⧸ U)) (ModuleCat k)` preserves limits
(`Rep.preservesLimits_forget`), it sends the `Rep`-level limit
`residualNormImageTowerConeIsLimit` to a `ModuleCat`-level limit.  Residual
analogue of `coeffModuleIsLimit`. -/
-- blueprint.tex cf:universal-norms-lc
noncomputable def residualCoeffModuleIsLimit (F : FlexibleFamily A)
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    Limits.IsLimit (residualCoeffModuleCone F hlc U) :=
  Limits.isLimitOfPreserves (forget₂ (Rep k (G ⧸ U.toSubgroup)) (ModuleCat k))
    (residualNormImageTowerConeIsLimit F hlc U)

end ClassFieldTheory
