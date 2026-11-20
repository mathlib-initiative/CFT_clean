/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Order.LatticeIntervals
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.GeneralDegreeNormKernelThread


/-!
# Part 9: the kernel-side norm-image homology cofiltered diagram

This module assembles, for a fixed `U : OpenNormalSubgroup G` and degree `n ≥ 1`
(`[NeZero n]`), the `ModuleCat k`-valued **cofiltered diagram**

  `V ↦ Hₙ(G/U, N_{U/V} A^V) = groupHomology (layerNormImageRep V.2) n`

indexed by the cofiltered poset `J := {V : OpenNormalSubgroup G // V ≤ U}`, with
transition maps the induced homology maps of the norm-image tower inclusions
`layerNormImageTowerIncl` (`N_{U/W} A^W ↪ N_{U/V} A^V` for `W ≤ V ≤ U`).  This is
the diagram feeding the kernel-side Mittag-Leffler (`R¹lim = 0`) exactness of
`\label{cf:flexibility}` (`i ≤ -2`), the exactness twin of the range-side fibre
system in `UNFibreSystem.lean` (but valued in homology `ModuleCat k` rather than
the topological fibre `TopCat`).

## Contents

* `normImageHomIndex U := ↥(Set.Iic U)` — the index category `J`: open normal
  subgroups `V ≤ U`, a `SemilatticeInf` (meet `⊓`) with `OrderTop` (top `U`),
  hence `IsCofiltered` — all König needs.  A morphism `V ⟶ W` corresponds to
  `V ≤ W`, and `F.map` runs covariantly along the tower inclusion.
* `layerNormImageTowerIncl_self`, `layerNormImageTowerIncl_comp` — the identity
  and composition laws of the tower inclusions at the level of `Rep` morphisms.
* `normImageHomologyDiagram U n : normImageHomIndex U ⥤ ModuleCat k` — the
  cofiltered diagram, with `map_id`/`map_comp` from `groupHomology.map_id` /
  `groupHomology.map_id_comp` and the two tower-inclusion laws.

## Reuse

`layerNormImageRep`, `layerNormImageTowerIncl` from
`GeneralDegreeNormKernelThread.lean`/`GeneralDegreeNormImageFactor.lean`;
`ContinuousCohomology.homology`, `groupHomology.map`, `groupHomology.map_id`,
`groupHomology.map_id_comp`; `Set.Iic.semilatticeInf`/`Set.Iic.orderTop`; the
range-side pattern in `UNFibreSystem.lean`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-! ## The cofiltered index category `J = {V // V ≤ U}` -/

/-- The index category `J`: open normal subgroups `V ≤ U`, i.e. `↥(Set.Iic U)`.
As a `SemilatticeInf` (meet `⊓`) with `OrderTop` (top `U`) it is `IsCofiltered`
(hence `IsCofilteredOrEmpty`) — all the (co)König machinery requires: a morphism
`V ⟶ W` is `V ≤ W`, and the intersection `V ⊓ V'` is a common lower bound. -/
-- blueprint.tex cf:flexibility (cofiltered index for the varprojlim-exactness step, i ≤ -2)
abbrev normImageHomIndex (U : OpenNormalSubgroup G) : Type u := ↥(Set.Iic U)

-- `IsCofilteredOrEmpty`/`IsCofiltered` are available from the `SemilatticeInf`
-- (`Set.Iic.semilatticeInf`) structure with a top element (`Set.Iic.orderTop`).
example (U : OpenNormalSubgroup G) : IsCofilteredOrEmpty (normImageHomIndex U) := inferInstance
example (U : OpenNormalSubgroup G) : IsCofiltered (normImageHomIndex U) := inferInstance

/-! ## Identity and composition laws of the tower inclusions -/

/-- The tower inclusion along `le_refl` is the identity `Rep` morphism.  The
underlying `Submodule.inclusion` of `p ≤ p` is the identity linear map. -/
-- blueprint.tex cf:flexibility (norm-image tower inclusion, identity law, i ≤ -2)
theorem layerNormImageTowerIncl_self {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    layerNormImageTowerIncl (A := A) (le_refl (V : Subgroup G)) hVU
      = 𝟙 (layerNormImageRep (A := A) hVU) :=
  Rep.hom_ext (by ext x; rfl)

/-- The tower inclusions compose:
`(N_{U/W} A^W ↪ N_{U/V} A^V) ≫ (N_{U/V} A^V ↪ N_{U/U'} A^{U'})
  = (N_{U/W} A^W ↪ N_{U/U'} A^{U'})`. -/
-- blueprint.tex cf:flexibility (norm-image tower inclusion, composition law, i ≤ -2)
theorem layerNormImageTowerIncl_comp {W V U' U : OpenNormalSubgroup G}
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G))
    (hVU' : (V : Subgroup G) ≤ (U' : Subgroup G))
    (hU'U : (U' : Subgroup G) ≤ (U : Subgroup G)) :
    layerNormImageTowerIncl (A := A) hWV (hVU'.trans hU'U)
        ≫ layerNormImageTowerIncl (A := A) hVU' hU'U
      = layerNormImageTowerIncl (A := A) (hWV.trans hVU') hU'U :=
  Rep.hom_ext (by ext x; rfl)

/-! ## The cofiltered homology diagram -/

/-- The **kernel-side norm-image homology cofiltered diagram**
`F : {V // V ≤ U} ⥤ ModuleCat k`, sending
`V ↦ Hₙ(G/U, N_{U/V} A^V) = homology (layerNormImageRep V.2) n` and a morphism
`V ⟶ W` (`V ≤ W`) to the induced homology map
`groupHomology.map (𝟙 (G/U)) (layerNormImageTowerIncl …) n` of the norm-image
tower inclusion `N_{U/V} A^V ↪ N_{U/W} A^W`.  Functoriality (`map_id`,
`map_comp`) follows from `groupHomology.map_id` / `groupHomology.map_id_comp`
and the tower-inclusion laws `layerNormImageTowerIncl_self`/`_comp`.

The diagram itself needs neither `IsLevelCompact A` nor
`TotallyDisconnectedSpace G`; those enter only in the Mittag-Leffler exactness
consuming it. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- Transparent wrapper (functor literal of known `groupHomology` objects and maps):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def normImageHomologyDiagram (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] :
    normImageHomIndex U ⥤ ModuleCat.{u} k where
  obj V := groupHomology (layerNormImageRep (A := A) (V.property)) n
  map {V W} f :=
    groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
      (layerNormImageTowerIncl (A := A) (leOfHom f) (W.property)) n
  map_id V := by
    rw [show layerNormImageTowerIncl (A := A) (leOfHom (𝟙 V)) (V.property)
          = 𝟙 (layerNormImageRep (A := A) (V.property))
        from layerNormImageTowerIncl_self (V.property), groupHomology.map_id]
  map_comp {V₁ V₂ V₃} f g := by
    rw [← groupHomology.map_id_comp,
      show layerNormImageTowerIncl (A := A) (leOfHom f) (V₂.property)
            ≫ layerNormImageTowerIncl (A := A) (leOfHom g) (V₃.property)
          = layerNormImageTowerIncl (A := A) (leOfHom (f ≫ g)) (V₃.property)
        from layerNormImageTowerIncl_comp (A := A) (leOfHom f) (leOfHom g) (V₃.property)]

/-! ## The limit cone from the universal-norms carrier -/

/-- The definitional unfolding of the norm-image homology diagram's transition
map: for `f : V ⟶ W` in `{V // V ≤ U}` it is the induced homology map of the
tower inclusion `N_{U/V} A^V ↪ N_{U/W} A^W`.  A `rfl`-lemma to rewrite `F.map f`
without unfolding the whole functor (which would strip the `Set.Iic` coercion). -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
theorem normImageHomologyDiagram_map (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n]
    {V W : normImageHomIndex U} (f : V ⟶ W) :
    (normImageHomologyDiagram (A := A) U n).map f
      = groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
          (layerNormImageTowerIncl (A := A) (leOfHom f) W.property) n :=
  rfl

/-- **The universal-norm-to-tower compatibility square** (`\label{cf:universal-norms-lc}`,
`i ≤ -2`).  For `V ≤ W ≤ U` open normal, the inclusion `UN_U(A) ↪ N_{U/V} A^V`
followed by the tower inclusion `N_{U/V} A^V ↪ N_{U/W} A^W` equals the direct
inclusion `UN_U(A) ↪ N_{U/W} A^W`.  All three morphisms are underlain by
`Submodule.inclusion`, and inclusions compose to inclusions definitionally. -/
-- blueprint.tex cf:universal-norms-lc
theorem layerUniversalNormsToNormImage_comp_towerIncl {V W U : OpenNormalSubgroup G}
    (hVW : V ≤ W) (hWU : W ≤ U) :
    layerUniversalNormsToNormImage (A := A) (hVW.trans hWU)
        ≫ layerNormImageTowerIncl (A := A) hVW hWU
      = layerUniversalNormsToNormImage (A := A) hWU :=
  Rep.hom_ext (by ext x; rfl)

/-- **The limit cone over the norm-image homology diagram from the universal-norms
carrier** (`\label{cf:universal-norms-lc}`, `i ≤ -2`).  The apex is the
limit-level homology carrier `Hₙ(G/U, UN_U A) = homology (layerUniversalNormsRep A U) n`,
and the leg at `V ≤ U` is the induced homology map
`groupHomology.map (𝟙) (layerUniversalNormsToNormImage V.2) n :
Hₙ(G/U, UN_U A) ⟶ Hₙ(G/U, N_{U/V} A^V)`.  Cone naturality is the compatibility
square `layerUniversalNormsToNormImage_comp_towerIncl` transported through
`groupHomology.map` functoriality (`map_id_comp`). -/
-- blueprint.tex cf:universal-norms-lc
-- Transparent wrapper (cone literal of known `groupHomology.map` legs):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def layerUniversalNormsCone (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] :
    Limits.Cone (normImageHomologyDiagram (A := A) U n) where
  pt := groupHomology (layerUniversalNormsRep A U) n
  π :=
    { app := fun V =>
        groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
          (layerUniversalNormsToNormImage (A := A) V.property) n
      naturality := fun V W f => by
        refine (Category.id_comp _).trans ?_
        rw [normImageHomologyDiagram_map]
        have hmap := groupHomology.map_id_comp (layerUniversalNormsToNormImage (A := A) V.property)
          (layerNormImageTowerIncl (A := A) (leOfHom f) W.property) n
        rw [show layerUniversalNormsToNormImage (A := A) V.property
                ≫ layerNormImageTowerIncl (A := A) (leOfHom f) W.property
              = layerUniversalNormsToNormImage (A := A) W.property
            from Rep.hom_ext (by ext x; rfl)] at hmap
        exact hmap }

/-- **The comparison map into the limit** (`\label{cf:universal-norms-lc}`,
`i ≤ -2`): the map `Hₙ(G/U, UN_U A) ⟶ lim_V Hₙ(G/U, N_{U/V} A^V)` induced by the
cone `layerUniversalNormsCone` via `limit.lift`.  It is the kernel-side comparison
map whose injectivity is the `R¹lim = 0` conclusion. -/
-- blueprint.tex cf:universal-norms-lc
@[implicit_reducible]
noncomputable def layerUniversalNormsToLimit (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] :
    groupHomology (layerUniversalNormsRep A U) n ⟶
      Limits.limit (normImageHomologyDiagram (A := A) U n) :=
  Limits.limit.lift _ (layerUniversalNormsCone (A := A) U n)

-- `layerUniversalNormsToLimit_injective` (injective half / `R¹lim = 0`) is proved
-- downstream in `ClassFieldTheory.NormImageInjective`, which can consume the
-- chain/cycle limit-identification and compact-cofiltered-exactness infrastructure
-- that itself imports this module.

end ClassFieldTheory
