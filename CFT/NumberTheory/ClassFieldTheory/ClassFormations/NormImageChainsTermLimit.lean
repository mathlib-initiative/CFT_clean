/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NormImageTowerLimit


/-!
# Part 9: the inhomogeneous chain-term functor commutes with the coefficient limit

Building on the coefficient-level limit identification `normImageTowerConeIsLimit`
(`NormImageTowerLimit.lean`) — `layerUniversalNormsRep A U = UN_U A` is the
categorical limit of the norm-image tower
`normImageTowerDiagram U : {V // V ≤ U} ⥤ Rep k (G ⧸ U)` — this module shows the
degree-`j` inhomogeneous chain-term functor commutes with that limit.

For a fixed `U : OpenNormalSubgroup G` with `G ⧸ U` **finite**
(`[Fintype (G ⧸ U.toSubgroup)]`, available on a compact group from openness of
`U`) and a degree `j : ℕ` (in practice `j = n-1, n, n+1`) we build the
`ModuleCat k`-valued cofiltered diagram

  `chainsTermDiagram U j : {V // V ≤ U} ⥤ ModuleCat k`
    obj V := (inhomogeneousChains (layerNormImageRep V.2)).X j
           = ModuleCat.of k ((Fin j → G ⧸ U) →₀ layerNormImageRep V.2)
    map f := (chainsMap (MonoidHom.id _) (layerNormImageTowerIncl …)).f j

and exhibit `(inhomogeneousChains (layerUniversalNormsRep A U)).X j` — with cone
legs `(chainsMap (id) (layerUniversalNormsToNormImage V.2)).f j` — as a
categorical **limit** (`chainsTermConeIsLimit`).

The point (no compactness, no König): the chain term is `(Fin j → G ⧸ U) →₀ -`,
and the transition maps are `Finsupp.mapRange.linearMap` of the coefficient
inclusions (`groupHomology.chainsMap_id_f_hom_eq_mapRange`).  With `Fin j → G ⧸ U`
finite, `(Fin j → G ⧸ U) →₀ M` is a finite direct sum `= ∏` of copies of `M`, and
a finite product of a limit cone is a limit cone.  Concretely the lift is built
coordinatewise: evaluation at each `x : Fin j → G ⧸ U` (`Finsupp.lapply x`) turns
a cone over `chainsTermDiagram` into a cone over the underlying coefficient
diagram, whose lift `coeffModuleIsLimit` provides, and the coordinate lifts are
reassembled through `Finsupp.linearEquivFunOnFinite`.

## Contents

* `coeffModuleDiagram`, `coeffModuleCone`, `coeffModuleIsLimit` — the coefficient
  tower limit transported from `Rep k (G ⧸ U)` to `ModuleCat k` through the
  limit-preserving forgetful functor `forget₂ (Rep k (G ⧸ U)) (ModuleCat k)`.
* `chainsTermDiagram U j`, `chainsTermDiagram_map` — the chain-term diagram and
  its transition-map unfolding.
* `chainsTermCone U j`, `chainsTermConeIsLimit U j` — the universal-norms cone on
  the chain-term diagram and the `IsLimit` witness.

## Reuse

`normImageTowerDiagram`, `normImageTowerCone`, `normImageTowerConeIsLimit`
(`NormImageTowerLimit.lean`); `groupHomology.inhomogeneousChains`,
`groupHomology.chainsMap`, `chainsMap_id`, `chainsMap_id_comp`,
`chainsMap_id_f_hom_eq_mapRange`; `Rep.preservesLimits_forget`;
`Finsupp.lapply`, `Finsupp.mapRange.linearMap`, `Finsupp.linearEquivFunOnFinite`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology
open scoped Finsupp

namespace ClassFieldTheory

universe u

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules.
noncomputable local instance instFintypeOfFiniteNormImageChainsTermLimit (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-! ## The coefficient tower limit at the level of `ModuleCat` -/

/-- The coefficient norm-image tower diagram transported to `ModuleCat k`:
`normImageTowerDiagram U ⋙ forget₂ (Rep k (G ⧸ U)) (ModuleCat k)`, sending
`V ↦ ModuleCat.of k (N_{U/V} A^V)`.  This is the diagram of underlying coefficient
modules to which the finite-index `Finsupp` chain-term functor is applied. -/
-- blueprint.tex cf:universal-norms-lc (coefficient varprojlim tower, underlying modules)
-- `@[implicit_reducible]`: a transparent wrapper — the functor composite `normImageTowerDiagram
-- U ⋙ forget₂ _ _`.
@[implicit_reducible]
noncomputable def coeffModuleDiagram (U : OpenNormalSubgroup G) :
    normImageHomIndex U ⥤ ModuleCat.{u} k :=
  normImageTowerDiagram (A := A) U ⋙ forget₂ (Rep k (G ⧸ U.toSubgroup)) (ModuleCat k)

/-- The universal-norms cone over `coeffModuleDiagram`, obtained by pushing
`normImageTowerCone` through the forgetful functor. -/
-- blueprint.tex cf:universal-norms-lc
noncomputable def coeffModuleCone (U : OpenNormalSubgroup G) :
    Limits.Cone (coeffModuleDiagram (A := A) U) :=
  (forget₂ (Rep k (G ⧸ U.toSubgroup)) (ModuleCat k)).mapCone (normImageTowerCone (A := A) U)

/-- `ModuleCat.of k (UN_U A)` is the limit of the underlying-module coefficient
tower.  Since `forget₂ (Rep k (G ⧸ U)) (ModuleCat k)` preserves limits
(`Rep.preservesLimits_forget`), it sends the `Rep`-level limit
`normImageTowerConeIsLimit` to a limit. -/
-- blueprint.tex cf:universal-norms-lc
noncomputable def coeffModuleIsLimit (U : OpenNormalSubgroup G) :
    Limits.IsLimit (coeffModuleCone (A := A) U) :=
  Limits.isLimitOfPreserves (forget₂ (Rep k (G ⧸ U.toSubgroup)) (ModuleCat k))
    (normImageTowerConeIsLimit (A := A) U)

/-! ## The finite-index `Finsupp`/`lapply` commutation -/

/-- Evaluation-at-`x` (`Finsupp.lapply x`) commutes with `Finsupp.mapRange.linearMap g`:
`(mapRange g f) x = g (f x)`.  This is why applying `lapply x` to a cone over the
chain-term diagram yields a cone over the coefficient diagram. -/
-- blueprint.tex cf:universal-norms-lc (finite-index Finsupp preserves limits)
theorem lapply_mapRange {ι : Type*} {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [Module k M] [Module k N] (x : ι) (g : M →ₗ[k] N) (f : ι →₀ M) :
    (Finsupp.lapply (R := k) x) (Finsupp.mapRange.linearMap g f)
      = g ((Finsupp.lapply (R := k) x) f) := by
  simp only [Finsupp.lapply_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply]

/-! ## The chain-term cofiltered diagram -/

/-- The **inhomogeneous chain-term cofiltered diagram** in degree `j`:
`F : {V // V ≤ U} ⥤ ModuleCat k`, sending
`V ↦ (inhomogeneousChains (N_{U/V} A^V)).X j = ModuleCat.of k ((Fin j → G ⧸ U) →₀ N_{U/V} A^V)`
and a morphism `V ⟶ W` (`V ≤ W`) to the `j`-th component of the induced chain map
`groupHomology.chainsMap (𝟙 (G ⧸ U)) (layerNormImageTowerIncl …)` of the
norm-image tower inclusion.  Functoriality is `chainsMap_id`/`chainsMap_id_comp`
and the tower laws `layerNormImageTowerIncl_self`/`_comp`, mirroring
`normImageHomologyDiagram` one level below chains. -/
-- blueprint.tex cf:universal-norms-lc (chain-term varprojlim tower)
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- `@[implicit_reducible]`: a transparent wrapper — a `Functor` literal whose `obj`/`map` are
-- known terms (`(inhomogeneousChains _).X j`, `(chainsMap _ _).f j`) and whose laws are Prop
-- fields.
@[implicit_reducible]
noncomputable def chainsTermDiagram (U : OpenNormalSubgroup G) (j : ℕ) :
    normImageHomIndex U ⥤ ModuleCat.{u} k where
  obj V := (groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.2)).X j
  map {V W} f :=
    (groupHomology.chainsMap (MonoidHom.id (G ⧸ U.toSubgroup))
      (layerNormImageTowerIncl (A := A) (leOfHom f) W.2)).f j
  map_id V := by
    rw [show layerNormImageTowerIncl (A := A) (leOfHom (𝟙 V)) V.2
          = 𝟙 (layerNormImageRep (A := A) V.2)
        from layerNormImageTowerIncl_self V.2]
    rw [groupHomology.chainsMap_id, HomologicalComplex.id_f]
  map_comp {V₁ V₂ V₃} f g := by
    rw [show layerNormImageTowerIncl (A := A) (leOfHom (f ≫ g)) V₃.2
          = layerNormImageTowerIncl (A := A) (leOfHom f) V₂.2
              ≫ layerNormImageTowerIncl (A := A) (leOfHom g) V₃.2
        from (layerNormImageTowerIncl_comp (A := A) (leOfHom f) (leOfHom g) V₃.2).symm]
    rw [groupHomology.chainsMap_id_comp, HomologicalComplex.comp_f]

/-- Definitional unfolding of the chain-term diagram's transition map (a
`rfl`-lemma, to rewrite `F.map f` without unfolding the whole functor). -/
-- blueprint.tex cf:universal-norms-lc
theorem chainsTermDiagram_map (U : OpenNormalSubgroup G) (j : ℕ)
    {V W : normImageHomIndex U} (f : V ⟶ W) :
    (chainsTermDiagram (A := A) U j).map f
      = (groupHomology.chainsMap (MonoidHom.id (G ⧸ U.toSubgroup))
          (layerNormImageTowerIncl (A := A) (leOfHom f) W.2)).f j :=
  rfl

/-- The commuting square relating the chain-term transition map, the coefficient
transition map, and evaluation-at-`x` (`Finsupp.lapply x`): the chain-term
transition is `mapRange` of the coefficient inclusion, which commutes with
evaluation. -/
-- blueprint.tex cf:universal-norms-lc (finite-index Finsupp preserves limits)
theorem chainsTermDiagram_map_comp_lapply (U : OpenNormalSubgroup G) (j : ℕ)
    {V W : normImageHomIndex U} (f : V ⟶ W) (x : Fin j → G ⧸ U.toSubgroup) :
    (chainsTermDiagram (A := A) U j).map f ≫ ModuleCat.ofHom (Finsupp.lapply (R := k) x)
      = ModuleCat.ofHom (Finsupp.lapply (R := k) x) ≫ (coeffModuleDiagram (A := A) U).map f := by
  refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  have hL := groupHomology.chainsMap_id_f_hom_eq_mapRange (k := k)
    (G := G ⧸ U.toSubgroup) j (layerNormImageTowerIncl (A := A) (leOfHom f) W.2)
  change (Finsupp.lapply (R := k) x) (((chainsTermDiagram (A := A) U j).map f).hom m)
      = ((coeffModuleDiagram (A := A) U).map f).hom ((Finsupp.lapply (R := k) x) m)
  exact (congrArg (fun L => (Finsupp.lapply (R := k) x) (L m)) hL).trans
    (lapply_mapRange (k := k) x _ m)

/-! ## The universal-norms cone on the chain-term diagram -/

/-- The **cone over the chain-term diagram from the universal-norms carrier**.
Apex `(inhomogeneousChains (UN_U A)).X j`, leg at `V ≤ U` the `j`-th component
`(chainsMap (𝟙) (layerUniversalNormsToNormImage V.2)).f j`.  Cone naturality is
the compatibility square `layerUniversalNormsToNormImage_comp_towerIncl`
transported through `chainsMap_id_comp`. -/
-- blueprint.tex cf:universal-norms-lc
-- `@[implicit_reducible]`: a transparent wrapper — a `Cone` literal whose apex and legs are known
-- terms (`(inhomogeneousChains _).X j`, `(chainsMap _ _).f j`); naturality is a Prop field.
@[implicit_reducible]
noncomputable def chainsTermCone (U : OpenNormalSubgroup G) (j : ℕ) :
    Limits.Cone (chainsTermDiagram (A := A) U j) where
  pt := (groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)).X j
  π :=
    { app := fun V =>
        (groupHomology.chainsMap (MonoidHom.id (G ⧸ U.toSubgroup))
          (layerUniversalNormsToNormImage (A := A) V.2)).f j
      naturality := fun V W f => by
        refine (Category.id_comp _).trans ?_
        have e1 := groupHomology.chainsMap_id_comp
          (layerUniversalNormsToNormImage (A := A) V.2)
          (layerNormImageTowerIncl (A := A) (leOfHom f) W.2)
        have e2 : layerUniversalNormsToNormImage (A := A) V.2
              ≫ layerNormImageTowerIncl (A := A) (leOfHom f) W.2
            = layerUniversalNormsToNormImage (A := A) W.2 := Rep.hom_ext (by ext x; rfl)
        have e3 := congrArg (fun t => HomologicalComplex.Hom.f t j) (e2 ▸ e1)
        exact e3.trans (HomologicalComplex.comp_f _ _ j) }

/-! ## `(inhomogeneousChains (UN_U A)).X j` is the limit -/

section
variable (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (j : ℕ)

/-- For a cone `s` over the chain-term diagram and a fixed
`x : Fin j → G ⧸ U`, the coordinate cone over the coefficient diagram obtained by
post-composing every leg with evaluation-at-`x` (`Finsupp.lapply x`). -/
-- blueprint.tex cf:universal-norms-lc (coordinate cone via `lapply x`)
noncomputable def chainsTermCoordCone (s : Limits.Cone (chainsTermDiagram (A := A) U j))
    (x : Fin j → G ⧸ U.toSubgroup) : Limits.Cone (coeffModuleDiagram (A := A) U) where
  pt := s.pt
  π :=
    { app := fun V => s.π.app V ≫ ModuleCat.ofHom (Finsupp.lapply (R := k) x)
      naturality := fun V W f => by
        have h := chainsTermDiagram_map_comp_lapply (A := A) U j f x
        refine (Category.id_comp _).trans ?_
        refine (congrArg (· ≫ ModuleCat.ofHom (Finsupp.lapply (R := k) x)) (s.w f).symm).trans ?_
        refine (Category.assoc _ _ _).trans ?_
        exact congrArg (s.π.app V ≫ ·) h }

/-- The lift of a cone `s` over the chain-term diagram into the apex
`(inhomogeneousChains (UN_U A)).X j`, built coordinatewise: at each
`x : Fin j → G ⧸ U` take the coefficient-level lift
`coeffModuleIsLimit.lift (chainsTermCoordCone … x)` (a map `s.pt ⟶ UN_U A`), then
assemble the finitely many coordinates through `Finsupp.linearEquivFunOnFinite`. -/
-- blueprint.tex cf:universal-norms-lc (finite-index Finsupp preserves limits)
noncomputable def chainsTermLift (s : Limits.Cone (chainsTermDiagram (A := A) U j)) :
    s.pt ⟶ (chainsTermCone (A := A) U j).pt :=
  ModuleCat.ofHom <|
    (Finsupp.linearEquivFunOnFinite k (↑(coeffModuleCone (A := A) U).pt)
        (Fin j → G ⧸ U.toSubgroup)).symm.toLinearMap ∘ₗ
      LinearMap.pi (fun x => ((coeffModuleIsLimit (A := A) U).lift
        (chainsTermCoordCone (A := A) U j s x)).hom)

/-- Coordinate `x` of the lift is exactly the coefficient-level lift of the
coordinate cone. -/
-- blueprint.tex cf:universal-norms-lc (finite-index Finsupp preserves limits)
theorem lapply_chainsTermLift (s : Limits.Cone (chainsTermDiagram (A := A) U j))
    (x : Fin j → G ⧸ U.toSubgroup) (m : s.pt) :
    (Finsupp.lapply (R := k) x) ((chainsTermLift (A := A) U j s).hom m)
      = ((coeffModuleIsLimit (A := A) U).lift
          (chainsTermCoordCone (A := A) U j s x)).hom m :=
  rfl

-- Length (~45 lines over `fac` + `uniq`; each block < 40): necessary — both fields reduce
-- coordinatewise (`Finsupp.ext`) to the coefficient limit's `fac`/`uniq`, and the shared step
-- (evaluation commutes with `mapRange`) is already extracted as `lapply_mapRange` /
-- `lapply_chainsTermLift`. Not circular: only the coefficient limit `coeffModuleIsLimit` is used.
/-- **The chain-term functor commutes with the coefficient limit**
(`\label{cf:universal-norms-lc}`; `\label{cf:flexibility}`, varprojlim exactness on
compact groups, `i ≤ -2`).  For `G ⧸ U` finite and any degree `j`, the apex
`(inhomogeneousChains (UN_U A)).X j` with the cone `chainsTermCone` is the
categorical **limit** of the chain-term tower
`V ↦ (inhomogeneousChains (N_{U/V} A^V)).X j`.

Since `Fin j → G ⧸ U` is finite, the chain term `(Fin j → G ⧸ U) →₀ -` is a finite
direct sum `= ∏` of the coefficient module, and a finite product of the
coefficient limit `coeffModuleIsLimit` is a limit: the lift is assembled
coordinatewise (`chainsTermLift`), and `fac`/`uniq` reduce, coordinate by
coordinate (`Finsupp.ext`), to the coefficient limit's `fac`/`uniq`. -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
noncomputable def chainsTermConeIsLimit :
    Limits.IsLimit (chainsTermCone (A := A) U j) where
  lift s := chainsTermLift (A := A) U j s
  fac s V := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m => Finsupp.ext fun x => ?_)
    have hmap := groupHomology.chainsMap_id_f_hom_eq_mapRange (k := k)
      (G := G ⧸ U.toSubgroup) j (layerUniversalNormsToNormImage (A := A) V.2)
    have hfacm := congrArg (fun t => ModuleCat.Hom.hom t m)
      ((coeffModuleIsLimit (A := A) U).fac (chainsTermCoordCone (A := A) U j s x) V)
    -- goal (by defeq): lapply x ((chainsTermCone.π V).hom (lift.hom m)) = lapply x (s.π.app V m)
    change (Finsupp.lapply (R := k) x)
        (((chainsTermCone (A := A) U j).π.app V).hom ((chainsTermLift (A := A) U j s).hom m))
      = (Finsupp.lapply (R := k) x) ((s.π.app V).hom m)
    refine (congrArg (fun L => (Finsupp.lapply (R := k) x)
      (L ((chainsTermLift (A := A) U j s).hom m))) hmap).trans ?_
    refine (lapply_mapRange (k := k) x _ _).trans ?_
    rw [lapply_chainsTermLift]
    -- goal (by defeq): incl_V (coeffLift_x m) = lapply x (s.π.app V m)
    exact hfacm
  uniq s m hm := by
    refine ModuleCat.hom_ext (LinearMap.ext fun y => Finsupp.ext fun x => ?_)
    -- the map `m ≫ lapply x` is a cone morphism into the coordinate cone
    have hcond : ∀ V, (m ≫ ModuleCat.ofHom (Finsupp.lapply (R := k) x))
          ≫ (coeffModuleCone (A := A) U).π.app V
        = (chainsTermCoordCone (A := A) U j s x).π.app V := by
      intro V
      have hmap := groupHomology.chainsMap_id_f_hom_eq_mapRange (k := k)
        (G := G ⧸ U.toSubgroup) j (layerUniversalNormsToNormImage (A := A) V.2)
      refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
      have hmVz := congrArg (fun t : s.pt ⟶ (chainsTermDiagram (A := A) U j).obj V =>
        (Finsupp.lapply (R := k) x) (ModuleCat.Hom.hom t z)) (hm V)
      -- goal (by defeq): incl_V (lapply x (m.hom z)) = lapply x (s.π.app V z)
      change (layerUniversalNormsToNormImage (A := A) V.2).hom.toLinearMap
          ((Finsupp.lapply (R := k) x) (m.hom z))
        = (Finsupp.lapply (R := k) x) ((s.π.app V).hom z)
      refine Eq.trans ?_ hmVz
      refine Eq.trans ?_
        (congrArg (fun L => (Finsupp.lapply (R := k) x) (L (m.hom z))) hmap).symm
      exact (lapply_mapRange (k := k) x _ _).symm
    have huniqy := congrArg (fun t => ModuleCat.Hom.hom t y)
      ((coeffModuleIsLimit (A := A) U).uniq (chainsTermCoordCone (A := A) U j s x)
        (m ≫ ModuleCat.ofHom (Finsupp.lapply (R := k) x)) hcond)
    -- goal (by defeq): lapply x (m.hom y) = lapply x (lift.hom y)
    change (Finsupp.lapply (R := k) x) (m.hom y)
      = (Finsupp.lapply (R := k) x) ((chainsTermLift (A := A) U j s).hom y)
    rw [lapply_chainsTermLift]
    -- goal (by defeq): lapply x (m.hom y) = coeffLift_x y
    exact huniqy

end

end ClassFieldTheory

