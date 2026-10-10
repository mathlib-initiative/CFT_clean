/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualNormImageTowerLimit

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NormImageChainsTermLimit


/-!
# Part 9 (residual): the chain-term functor commutes with the residual coefficient limit

This module is the **residual-rep analogue** of
`CFT/ClassFormations/NormImageChainsTermLimit.lean`
(`chainsTermDiagram`, `chainsTermDiagram_map`, `chainsTermCone`,
`chainsTermConeIsLimit`).  It builds on the residual coefficient-module tower
limit from `ResidualNormImageTowerLimit.lean`
(`residualCoeffModuleDiagram`/`residualCoeffModuleCone`/`residualCoeffModuleIsLimit`,
`residualNormImageTowerConeIsLimit`).

For a flexible family `F : FlexibleFamily A`, a level-compactness hypothesis
`hlc : IsLevelCompact A`, a fixed `U : OpenNormalSubgroup G` with `G ⧸ U`
**finite** (`[Fintype (G ⧸ U.toSubgroup)]`) and a degree `j : ℕ` we build the
`ModuleCat k`-valued cofiltered diagram

  `residualChainsTermDiagram F U j : {V // V ≤ U} ⥤ ModuleCat k`
    obj V := (inhomogeneousChains (residualNormImageRep F V.2)).X j
    map f := (chainsMap (𝟙) (residualNormImageTowerIncl F …)).f j

and exhibit `(inhomogeneousChains (layerUniversalNormsRep A U)).X j` — with cone
legs `(chainsMap (𝟙) (residualUniversalNormsToNormImage F hlc V.2)).f j` — as a
categorical **limit** (`residualChainsTermConeIsLimit`).

The point (no compactness, no König): the chain term is `(Fin j → G ⧸ U) →₀ -`,
and the transition maps are `Finsupp.mapRange.linearMap` of the coefficient
inclusions (`groupHomology.chainsMap_id_f_hom_eq_mapRange`).  With `Fin j → G ⧸ U`
finite, `(Fin j → G ⧸ U) →₀ M` is a finite direct sum `= ∏` of copies of `M`, and
a finite product of a limit cone is a limit cone.  The lift is built
coordinatewise via `Finsupp.lapply` and reassembled through
`Finsupp.linearEquivFunOnFinite`, consuming the residual coefficient limit
`residualCoeffModuleIsLimit`.

## Reuse

`residualNormImageTowerDiagram`/`Cone`/`ConeIsLimit`, `residualCoeffModuleDiagram`
/`Cone`/`IsLimit` (`ResidualNormImageTowerLimit.lean`); the type-generic
`lapply_mapRange` (`NormImageChainsTermLimit.lean`); `residualNormImageRep`,
`residualNormImageTowerIncl(_self/_comp)`, `residualUniversalNormsToNormImage`
(+ `_comp_towerIncl`); `groupHomology.inhomogeneousChains`,
`groupHomology.chainsMap`, `chainsMap_id`, `chainsMap_id_comp`,
`chainsMap_id_f_hom_eq_mapRange`; `Finsupp.lapply`, `Finsupp.mapRange.linearMap`,
`Finsupp.linearEquivFunOnFinite`.  Mirrors `NormImageChainsTermLimit.lean`
closely.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology
open scoped Finsupp

namespace ClassFieldTheory

universe u

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (same idiom as `NormImageChainsTermLimit`).
noncomputable local instance instFintypeOfFiniteResidualNormImageChainsTermLimit (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {A : Rep.{u} k G}

/-! ## The residual chain-term cofiltered diagram -/

/-- The **residual inhomogeneous chain-term cofiltered diagram** in degree `j`:
`F : {V // V ≤ U} ⥤ ModuleCat k`, sending
`V ↦ (inhomogeneousChains (N_{U/V} A(V))).X j` and a morphism `V ⟶ W` (`V ≤ W`)
to the `j`-th component of the induced chain map
`groupHomology.chainsMap (𝟙 (G ⧸ U)) (residualNormImageTowerIncl F …)`.
Functoriality is `chainsMap_id`/`chainsMap_id_comp` and the residual tower laws
`residualNormImageTowerIncl_self`/`_comp`.  Residual analogue of
`chainsTermDiagram`. -/
-- blueprint.tex cf:universal-norms-lc (residual chain-term varprojlim tower)
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- `@[implicit_reducible]`: a transparent wrapper — a `Functor` literal whose `obj`/`map` are
-- known terms (`(inhomogeneousChains _).X j`, `(chainsMap _ _).f j`) and whose laws are Prop
-- fields (as `chainsTermDiagram`).
@[implicit_reducible]
noncomputable def residualChainsTermDiagram (F : FlexibleFamily A)
    (U : OpenNormalSubgroup G) (j : ℕ) :
    normImageHomIndex U ⥤ ModuleCat.{u} k where
  obj V := (groupHomology.inhomogeneousChains (residualNormImageRep F V.2)).X j
  map {V W} f :=
    (groupHomology.chainsMap (MonoidHom.id (G ⧸ U.toSubgroup))
      (residualNormImageTowerIncl F (leOfHom f) W.2)).f j
  map_id V := by
    rw [show residualNormImageTowerIncl F (leOfHom (𝟙 V)) V.2
          = 𝟙 (residualNormImageRep F V.2)
        from residualNormImageTowerIncl_self F V.2]
    rw [groupHomology.chainsMap_id, HomologicalComplex.id_f]
  map_comp {V₁ V₂ V₃} f g := by
    rw [show residualNormImageTowerIncl F (leOfHom (f ≫ g)) V₃.2
          = residualNormImageTowerIncl F (leOfHom f) V₂.2
              ≫ residualNormImageTowerIncl F (leOfHom g) V₃.2
        from (residualNormImageTowerIncl_comp F (leOfHom f) (leOfHom g) V₃.2).symm]
    rw [groupHomology.chainsMap_id_comp, HomologicalComplex.comp_f]

omit [TotallyDisconnectedSpace G] in
/-- Definitional unfolding of the residual chain-term diagram's transition map. -/
-- blueprint.tex cf:universal-norms-lc
theorem residualChainsTermDiagram_map (F : FlexibleFamily A)
    (U : OpenNormalSubgroup G) (j : ℕ)
    {V W : normImageHomIndex U} (f : V ⟶ W) :
    (residualChainsTermDiagram F U j).map f
      = (groupHomology.chainsMap (MonoidHom.id (G ⧸ U.toSubgroup))
          (residualNormImageTowerIncl F (leOfHom f) W.2)).f j :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- The commuting square relating the residual chain-term transition map, the
residual coefficient transition map, and evaluation-at-`x` (`Finsupp.lapply x`):
the chain-term transition is `mapRange` of the coefficient inclusion, which
commutes with evaluation.  Residual analogue of
`chainsTermDiagram_map_comp_lapply`. -/
-- blueprint.tex cf:universal-norms-lc (finite-index Finsupp preserves limits)
theorem residualChainsTermDiagram_map_comp_lapply (F : FlexibleFamily A)
    (U : OpenNormalSubgroup G) (j : ℕ)
    {V W : normImageHomIndex U} (f : V ⟶ W) (x : Fin j → G ⧸ U.toSubgroup) :
    (residualChainsTermDiagram F U j).map f ≫ ModuleCat.ofHom (Finsupp.lapply (R := k) x)
      = ModuleCat.ofHom (Finsupp.lapply (R := k) x)
          ≫ (residualCoeffModuleDiagram F U).map f := by
  refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  have hL := groupHomology.chainsMap_id_f_hom_eq_mapRange (k := k)
    (G := G ⧸ U.toSubgroup) j (residualNormImageTowerIncl F (leOfHom f) W.2)
  change (Finsupp.lapply (R := k) x) (((residualChainsTermDiagram F U j).map f).hom m)
      = ((residualCoeffModuleDiagram F U).map f).hom ((Finsupp.lapply (R := k) x) m)
  exact (congrArg (fun L => (Finsupp.lapply (R := k) x) (L m)) hL).trans
    (lapply_mapRange (k := k) x _ m)

/-! ## The universal-norms cone on the residual chain-term diagram -/

/-- The **cone over the residual chain-term diagram from the universal-norms
carrier**.  Apex `(inhomogeneousChains (UN_U A)).X j`, leg at `V ≤ U` the `j`-th
component `(chainsMap (𝟙) (residualUniversalNormsToNormImage F hlc V.2)).f j`.
Cone naturality is the compatibility square
`residualUniversalNormsToNormImage_comp_towerIncl` transported through
`chainsMap_id_comp`.  Residual analogue of `chainsTermCone`. -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility
-- `@[implicit_reducible]`: a transparent wrapper — a `Cone` literal whose apex and legs are known
-- terms (`(inhomogeneousChains _).X j`, `(chainsMap _ _).f j`); naturality is a Prop field
-- (as `chainsTermCone`).
@[implicit_reducible]
noncomputable def residualChainsTermCone (F : FlexibleFamily A)
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) (j : ℕ) :
    Limits.Cone (residualChainsTermDiagram F U j) where
  pt := (groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)).X j
  π :=
    { app := fun V =>
        (groupHomology.chainsMap (MonoidHom.id (G ⧸ U.toSubgroup))
          (residualUniversalNormsToNormImage F hlc V.2)).f j
      naturality := fun V W f => by
        refine (Category.id_comp _).trans ?_
        have e1 := groupHomology.chainsMap_id_comp
          (residualUniversalNormsToNormImage F hlc V.2)
          (residualNormImageTowerIncl F (leOfHom f) W.2)
        have e2 := residualUniversalNormsToNormImage_comp_towerIncl F hlc (leOfHom f) W.2
        have e3 := congrArg (fun t => HomologicalComplex.Hom.f t j) (e2 ▸ e1)
        exact e3.trans (HomologicalComplex.comp_f _ _ j) }

/-! ## `(inhomogeneousChains (UN_U A)).X j` is the residual limit -/

section
variable (F : FlexibleFamily A) (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G)
  [Finite (G ⧸ U.toSubgroup)] (j : ℕ)

/-- For a cone `s` over the residual chain-term diagram and a fixed
`x : Fin j → G ⧸ U`, the coordinate cone over the residual coefficient diagram
obtained by post-composing every leg with evaluation-at-`x` (`Finsupp.lapply x`).
Residual analogue of `chainsTermCoordCone`. -/
-- blueprint.tex cf:universal-norms-lc (coordinate cone via `lapply x`)
noncomputable def residualChainsTermCoordCone
    (s : Limits.Cone (residualChainsTermDiagram F U j))
    (x : Fin j → G ⧸ U.toSubgroup) : Limits.Cone (residualCoeffModuleDiagram F U) where
  pt := s.pt
  π :=
    { app := fun V => s.π.app V ≫ ModuleCat.ofHom (Finsupp.lapply (R := k) x)
      naturality := fun V W f => by
        have h := residualChainsTermDiagram_map_comp_lapply F U j f x
        refine (Category.id_comp _).trans ?_
        refine (congrArg (· ≫ ModuleCat.ofHom (Finsupp.lapply (R := k) x)) (s.w f).symm).trans ?_
        refine (Category.assoc _ _ _).trans ?_
        exact congrArg (s.π.app V ≫ ·) h }

/-- The lift of a cone `s` over the residual chain-term diagram into the apex
`(inhomogeneousChains (UN_U A)).X j`, built coordinatewise via
`residualCoeffModuleIsLimit` and reassembled through
`Finsupp.linearEquivFunOnFinite`.  Residual analogue of `chainsTermLift`. -/
-- blueprint.tex cf:universal-norms-lc (finite-index Finsupp preserves limits)
noncomputable def residualChainsTermLift
    (s : Limits.Cone (residualChainsTermDiagram F U j)) :
    s.pt ⟶ (residualChainsTermCone F hlc U j).pt :=
  ModuleCat.ofHom <|
    (Finsupp.linearEquivFunOnFinite k (↑(residualCoeffModuleCone F hlc U).pt)
        (Fin j → G ⧸ U.toSubgroup)).symm.toLinearMap ∘ₗ
      LinearMap.pi (fun x => ((residualCoeffModuleIsLimit F hlc U).lift
        (residualChainsTermCoordCone F U j s x)).hom)

omit [TotallyDisconnectedSpace G] in
/-- Coordinate `x` of the lift is exactly the residual coefficient-level lift of
the coordinate cone.  Residual analogue of `lapply_chainsTermLift`. -/
-- blueprint.tex cf:universal-norms-lc (finite-index Finsupp preserves limits)
theorem lapply_residualChainsTermLift
    (s : Limits.Cone (residualChainsTermDiagram F U j))
    (x : Fin j → G ⧸ U.toSubgroup) (m : s.pt) :
    (Finsupp.lapply (R := k) x) ((residualChainsTermLift F hlc U j s).hom m)
      = ((residualCoeffModuleIsLimit F hlc U).lift
          (residualChainsTermCoordCone F U j s x)).hom m := by
  rfl

-- Length (~40 lines over `fac` + `uniq`; each block < 30): necessary — both fields reduce
-- coordinatewise (`Finsupp.ext`) to the residual coefficient limit's `fac`/`uniq`, and the shared
-- step (evaluation commutes with `mapRange`) is already extracted as `lapply_mapRange` /
-- `lapply_residualChainsTermLift`. Not circular: only `residualCoeffModuleIsLimit` is used.
/-- **The residual chain-term functor commutes with the residual coefficient
limit** (`\label{cf:universal-norms-lc}`; `\label{cf:flexibility}`, varprojlim
exactness on compact groups, `i ≤ -2`).  For `G ⧸ U` finite and any degree `j`,
the apex `(inhomogeneousChains (UN_U A)).X j` with the cone
`residualChainsTermCone` is the categorical **limit** of the residual chain-term
tower `V ↦ (inhomogeneousChains (N_{U/V} A(V))).X j`.

Since `Fin j → G ⧸ U` is finite, the chain term `(Fin j → G ⧸ U) →₀ -` is a finite
direct sum `= ∏` of the coefficient module, and a finite product of the residual
coefficient limit `residualCoeffModuleIsLimit` is a limit: the lift is assembled
coordinatewise (`residualChainsTermLift`), and `fac`/`uniq` reduce, coordinate by
coordinate (`Finsupp.ext`), to the coefficient limit's `fac`/`uniq`.  Residual
analogue of `chainsTermConeIsLimit`. -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
noncomputable def residualChainsTermConeIsLimit :
    Limits.IsLimit (residualChainsTermCone F hlc U j) where
  lift s := residualChainsTermLift F hlc U j s
  fac s V := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m => Finsupp.ext fun x => ?_)
    have hmap := groupHomology.chainsMap_id_f_hom_eq_mapRange (k := k)
      (G := G ⧸ U.toSubgroup) j (residualUniversalNormsToNormImage F hlc V.2)
    have hfacm := congrArg (fun t => ModuleCat.Hom.hom t m)
      ((residualCoeffModuleIsLimit F hlc U).fac (residualChainsTermCoordCone F U j s x) V)
    change (Finsupp.lapply (R := k) x)
        (((residualChainsTermCone F hlc U j).π.app V).hom
          ((residualChainsTermLift F hlc U j s).hom m))
      = (Finsupp.lapply (R := k) x) ((s.π.app V).hom m)
    refine (congrArg (fun L => (Finsupp.lapply (R := k) x)
      (L ((residualChainsTermLift F hlc U j s).hom m))) hmap).trans ?_
    rw [lapply_mapRange (k := k) x _ _, lapply_residualChainsTermLift]
    exact hfacm
  uniq s m hm := by
    refine ModuleCat.hom_ext (LinearMap.ext fun y => Finsupp.ext fun x => ?_)
    have hcond : ∀ V, (m ≫ ModuleCat.ofHom (Finsupp.lapply (R := k) x))
          ≫ (residualCoeffModuleCone F hlc U).π.app V
        = (residualChainsTermCoordCone F U j s x).π.app V := by
      intro V
      have hmap := groupHomology.chainsMap_id_f_hom_eq_mapRange (k := k)
        (G := G ⧸ U.toSubgroup) j (residualUniversalNormsToNormImage F hlc V.2)
      refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
      have hmVz := congrArg (fun t : s.pt ⟶ (residualChainsTermDiagram F U j).obj V =>
        (Finsupp.lapply (R := k) x) (ModuleCat.Hom.hom t z)) (hm V)
      change (residualUniversalNormsToNormImage F hlc V.2).hom.toLinearMap
          ((Finsupp.lapply (R := k) x) (m.hom z))
        = (Finsupp.lapply (R := k) x) ((s.π.app V).hom z)
      refine Eq.trans ?_ hmVz
      refine Eq.trans ?_
        (congrArg (fun L => (Finsupp.lapply (R := k) x) (L (m.hom z))) hmap).symm
      exact (lapply_mapRange (k := k) x _ _).symm
    have huniqy := congrArg (fun t => ModuleCat.Hom.hom t y)
      ((residualCoeffModuleIsLimit F hlc U).uniq (residualChainsTermCoordCone F U j s x)
        (m ≫ ModuleCat.ofHom (Finsupp.lapply (R := k) x)) hcond)
    change (Finsupp.lapply (R := k) x) (m.hom y)
      = (Finsupp.lapply (R := k) x) ((residualChainsTermLift F hlc U j s).hom y)
    rw [lapply_residualChainsTermLift]
    exact huniqy

end

end ClassFieldTheory
