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
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityUNCarrierBridge

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NormImageHomologyFibreSystem


/-!
# Residual-rep norm-image homology cofiltered diagram + König fibre-limit lift

This module is the **residual-rep analogue** of `NormImageHomologyFibreSystem.lean`
(the kernel/layer-side norm-image homology cofiltered diagram) together with the
König fibre-limit lift `exists_limit_lift_over_class`
(`GeneralDegreeHomologyDescent.lean`).

For a fixed `U : OpenNormalSubgroup G` and degree `n ≥ 1` (`[NeZero n]`) it
assembles the `ModuleCat k`-valued **cofiltered diagram**

  `V ↦ Hₙ(G⧸U, N_{U/V} A(V)) = groupHomology (residualNormImageRep F hVU) n`

indexed by the cofiltered poset `normImageHomIndex U = ↥(Set.Iic U)`, with
transition maps the induced homology maps of the residual norm-image tower
inclusions `residualNormImageTowerIncl` (`N_{U/W} A(W) ↪ N_{U/V} A(V)` for
`W ≤ V ≤ U`).  This is the residual coefficient-filtration diagram feeding the
`\label{cf:flexibility}` varprojlim exactness (`i ≤ -2`).

## Contents

* `residualNormImage_tower_le`, `residualNormImageTowerIncl` — the residual
  norm-image tower monotonicity `N_{U/W} A(W) ⊆ N_{U/V} A(V)` (from residual norm
  transitivity) and the induced `G⧸U`-subrepresentation inclusion.
* `residualNormImageTowerIncl_self`, `residualNormImageTowerIncl_comp` — the
  identity and composition laws.
* `residualNormImageHomologyDiagram U n : normImageHomIndex U ⥤ ModuleCat k` — the
  cofiltered diagram, with `map_id`/`map_comp` from `groupHomology.map_id` /
  `groupHomology.map_id_comp` and the tower-inclusion laws.
* `residualNormImageHomologyDiagram_map` — the `rfl` unfolding lemma.
* `exists_residual_limit_lift_over_class` — the residual König compact-fibre lift
  over a class `x : Hₙ(G⧸U, A(U))`.  Stated and proved in the downstream module
  `ClassFieldTheory.FlexibilityResidualLimitLiftClass` (it must import the
  residual norm-image sub-carrier topology, which in turn imports this module).

## Reuse

`residualNormImageRep`, `residualNormImageSubtype`,
`FlexibleFamily.residualNormTransitionMap`, `residualNormTransitionMap_coe`,
`layerNormTransition_comp` (residual transitivity), `normImageHomIndex`,
`groupHomology.map`, `groupHomology.map_id`, `groupHomology.map_id_comp`; mirrors
`NormImageHomologyFibreSystem.lean` / `exists_limit_lift_over_class`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {A : Rep k G}

/-! ## The residual norm-image tower inclusion -/

omit [TotallyDisconnectedSpace G] in
/-- **Residual norm-image tower monotonicity** (`\label{cf:flexibility}`, `i ≤ -2`).
For a tower `W ≤ V ≤ U` of open normal subgroups, the residual norm images
decrease: `N_{U/W} A(W) ⊆ N_{U/V} A(V)`.  This is residual norm transitivity
`N_{U/W} = N_{U/V} ∘ N_{V/W}` (underlain by `layerNormTransition_comp`).  Residual
analogue of `layerNormImage_tower_le`. -/
-- blueprint.tex cf:flexibility (residual norm-image tower is decreasing, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImage_tower_le (F : FlexibleFamily A) {W V U : OpenNormalSubgroup G}
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    LinearMap.range (F.residualNormTransitionMap (hWV.trans hVU)) ≤
      LinearMap.range (F.residualNormTransitionMap hVU) := by
  rintro _ ⟨b, rfl⟩
  refine ⟨F.residualNormTransitionMap hWV b, ?_⟩
  apply Subtype.ext
  rw [F.residualNormTransitionMap_coe, F.residualNormTransitionMap_coe,
    F.residualNormTransitionMap_coe]
  exact layerNormTransition_comp hWV hVU b.val

/-- **The residual norm-image tower transition inclusion** (`\label{cf:flexibility}`,
`i ≤ -2`): the `G⧸U`-subrepresentation inclusion `N_{U/W} A(W) ↪ N_{U/V} A(V)` for
`W ≤ V ≤ U`, induced by `residualNormImage_tower_le`.  Residual analogue of
`layerNormImageTowerIncl`. -/
-- blueprint.tex cf:flexibility (residual norm-image tower transition inclusion, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
@[implicit_reducible]
noncomputable def residualNormImageTowerIncl (F : FlexibleFamily A)
    {W V U : OpenNormalSubgroup G}
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    residualNormImageRep F (hWV.trans hVU) ⟶ residualNormImageRep F hVU :=
  Rep.ofHom ⟨Submodule.inclusion (residualNormImage_tower_le F hWV hVU), fun _ => rfl⟩

/-! ## Identity and composition laws of the tower inclusions -/

omit [TotallyDisconnectedSpace G] in
/-- The residual tower inclusion along `le_refl` is the identity `Rep` morphism.
Residual analogue of `layerNormImageTowerIncl_self`. -/
-- blueprint.tex cf:flexibility (residual norm-image tower inclusion, identity law, i ≤ -2)
theorem residualNormImageTowerIncl_self (F : FlexibleFamily A) {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    residualNormImageTowerIncl F (le_refl (V : Subgroup G)) hVU
      = 𝟙 (residualNormImageRep F hVU) :=
  Rep.hom_ext (by ext x; rfl)

omit [TotallyDisconnectedSpace G] in
/-- The residual tower inclusions compose.  Residual analogue of
`layerNormImageTowerIncl_comp`. -/
-- blueprint.tex cf:flexibility (residual norm-image tower inclusion, composition law, i ≤ -2)
theorem residualNormImageTowerIncl_comp (F : FlexibleFamily A) {W V U' U : OpenNormalSubgroup G}
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G))
    (hVU' : (V : Subgroup G) ≤ (U' : Subgroup G))
    (hU'U : (U' : Subgroup G) ≤ (U : Subgroup G)) :
    residualNormImageTowerIncl F hWV (hVU'.trans hU'U)
        ≫ residualNormImageTowerIncl F hVU' hU'U
      = residualNormImageTowerIncl F (hWV.trans hVU') hU'U :=
  Rep.hom_ext (by ext x; rfl)

/-! ## The cofiltered residual homology diagram -/

/-- The **residual-rep norm-image homology cofiltered diagram**
`{V // V ≤ U} ⥤ ModuleCat k`, sending
`V ↦ Hₙ(G⧸U, N_{U/V} A(V)) = homology (residualNormImageRep F V.2) n` and a
morphism `V ⟶ W` (`V ≤ W`) to the induced homology map of the residual norm-image
tower inclusion.  Residual analogue of `normImageHomologyDiagram`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
-- Transparent wrapper (functor structure literal): `implicit_reducible`
-- (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def residualNormImageHomologyDiagram (F : FlexibleFamily A)
    (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] :
    normImageHomIndex U ⥤ ModuleCat.{u} k where
  obj V := groupHomology (residualNormImageRep F (V.property)) n
  map {V W} f :=
    groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
      (residualNormImageTowerIncl F (leOfHom f) (W.property)) n
  map_id V := by
    rw [show residualNormImageTowerIncl F (leOfHom (𝟙 V)) (V.property)
          = 𝟙 (residualNormImageRep F (V.property))
        from residualNormImageTowerIncl_self F (V.property), groupHomology.map_id]
  map_comp {V₁ V₂ V₃} f g := by
    rw [← groupHomology.map_id_comp,
      show residualNormImageTowerIncl F (leOfHom f) (V₂.property)
            ≫ residualNormImageTowerIncl F (leOfHom g) (V₃.property)
          = residualNormImageTowerIncl F (leOfHom (f ≫ g)) (V₃.property)
        from residualNormImageTowerIncl_comp F (leOfHom f) (leOfHom g) (V₃.property)]

omit [TotallyDisconnectedSpace G] in
/-- The definitional unfolding of the residual norm-image homology diagram's
transition map.  Residual analogue of `normImageHomologyDiagram_map`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
theorem residualNormImageHomologyDiagram_map (F : FlexibleFamily A)
    (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n]
    {V W : normImageHomIndex U} (f : V ⟶ W) :
    (residualNormImageHomologyDiagram F U n).map f
      = groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
          (residualNormImageTowerIncl F (leOfHom f) W.property) n :=
  rfl

/-! ## The König fibre-limit lift over a class

The residual König compact-fibre lift over a class,
`exists_residual_limit_lift_over_class`, is *stated and proved* in the downstream
module `ClassFieldTheory.FlexibilityResidualLimitLiftClass`.  It cannot live
here: its proof consumes the residual norm-image sub-carrier topology
(`residualNormImageHomologyCarrierTopology` and its compact/Hausdorff/continuity
lemmas) of `ResidualNormImageHomologyCompact.lean`, which itself *imports* this
module (it needs `residualNormImageRep`/`residualNormImageSubtype`/
`residualNormImageTowerIncl`).  Placing the proof here would create an import
cycle, so it lives in a module downstream of the carrier-topology module. -/

end ClassFieldTheory
