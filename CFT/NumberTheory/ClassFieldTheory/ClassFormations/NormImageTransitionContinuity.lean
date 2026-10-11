/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NormImageHomologyCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NormImageHomologyFibreSystem

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.WholeLayerCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TransportTermContinuity


/-!
# Norm-image homology König system, part 3/4: transition continuity

For level-compact `A`, fixed `U : OpenNormalSubgroup G`, `n ≥ 1`, and
`W ≤ V ≤ U` open normal, this module proves that the norm-image homology tower
transition

  `groupHomology.map (𝟙 (G/U)) (layerNormImageTowerIncl hWV hVU) n :`
  `  Hₙ(G/U, N_{U/W}A^W) ⟶ Hₙ(G/U, N_{U/V}A^V)`

is continuous for the per-object carrier topologies
`normImageHomologyCarrierTopology` built in part 2/4.  This is the `cont_map₁`
hypothesis of `ContinuousCohomology.shortComplex_limit_exact_of_compact`.

The proof mirrors `layerNormTransitionHomology_continuous`
(`WholeLayerHomologyCompact.lean`): conjugate the carrier map through the two
presentation homeomorphisms `normImageHomologyCarrierEquiv` (inducing by `rfl`)
and use the presentation naturality square `tateNegIsoHomology_hom_naturality`
to identify the conjugate with the functorial Tate-layer map
`(tateCohomologyFunctor (-(n+1))).map (layerNormImageTowerIncl hWV hVU)`, whose
continuity for `normImageLayerTopology` is the analytic content
(`normImageLayer_continuous_tateMap`, a term-level chain-map continuity coming
from continuity of the closed-submodule coefficient inclusion
`layerNormImageTowerIncl`).
-/

@[expose] public section

open CategoryTheory ContinuousCohomology Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

section NormImageTransitionContinuity

variable {A : Rep k G} (hlc : IsLevelCompact A) {W V U : OpenNormalSubgroup G}
  (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
  [Finite (G ⧸ U.toSubgroup)]

omit [Finite (G ⧸ U.toSubgroup)] in
/-- **Continuity of the norm-image coefficient tower inclusion**
(`cf:flexibility`, `i ≤ -2`).  For `W ≤ V ≤ U` the closed-submodule coefficient
inclusion `layerNormImageTowerIncl hWV hVU : N_{U/W}A^W ↪ N_{U/V}A^V`
(`Submodule.inclusion` of level-compact layers) is continuous for the subspace
coefficient topologies `normImageCoeffTopology`, since both are induced from the
ambient `hlc.topology U` and the inclusion agrees with `Subtype.val` after the
ambient corestriction. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
theorem normImageCoeff_continuous_towerIncl :
    @Continuous _ _ (normImageCoeffTopology hlc (hWV.trans hVU))
      (normImageCoeffTopology hlc hVU)
      ⇑(layerNormImageTowerIncl (A := A) hWV hVU).hom := by
  refine continuous_induced_rng.mpr ?_
  exact @continuous_induced_dom _ _
    (Subtype.val : ↥(layerNormImageRep (A := A) (hWV.trans hVU)) →
      ↥(Rep.quotientToInvariants A U.toSubgroup))
    (hlc.topology U.toOpenSubgroup)

/-- **Term-level continuity of the norm-image tower-inclusion chain map**
(`cf:flexibility`, `i ≤ -2`).  The degree-`i` component
`(tateComplex.map (layerNormImageTowerIncl hWV hVU)).f i` of the Tate chain map
induced by the coefficient inclusion is continuous for the Pi/`Finsupp` term
topologies `normImageTermTopology`.  Instance of the coefficient-wise term-map
continuity engine `tateTermTopo_continuous_map` applied to the continuous
coefficient inclusion `normImageCoeff_continuous_towerIncl`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
theorem normImageTerm_continuous_towerIncl (i : ℤ) :
    @Continuous _ _ (normImageTermTopology hlc (hWV.trans hVU) i)
      (normImageTermTopology hlc hVU i)
      ⇑((tateComplex.map (layerNormImageTowerIncl (A := A) hWV hVU)).f i).hom :=
  tateTermTopo_continuous_map (U := U) (layerNormImageTowerIncl (A := A) hWV hVU)
    (normImageCoeffTopology hlc (hWV.trans hVU)) (normImageCoeffTopology hlc hVU)
    (normImageCoeffTopology_isTopologicalAddGroup hlc (hWV.trans hVU))
    (normImageCoeffTopology_isTopologicalAddGroup hlc hVU)
    (normImageCoeff_continuous_towerIncl hlc hWV hVU) i

/-- **Continuity of the functorial norm-image Tate-layer transition** (analytic
content of `cf:flexibility`, `i ≤ -2`).  For `W ≤ V ≤ U` and `[IsLevelCompact A]`,
the functorial Tate map `Θⁱ.map (layerNormImageTowerIncl hWV hVU)` induced on the
abstract norm-image Tate layers by the closed-submodule coefficient inclusion
`layerNormImageTowerIncl hWV hVU : N_{U/W}A^W ↪ N_{U/V}A^V` is continuous for
`normImageLayerTopology` on source and target.  This descends the map to the
term/cycles/`Zⁱ/Bⁱ` level and reduces to continuity of the coefficient inclusion
(a closed-submodule inclusion of level-compact layers, continuous for the
subspace topologies), exactly as the whole-layer analytic transition continuity
`wholeLayerLayer_continuous_tateProfiniteTransition` does. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
theorem normImageLayer_continuous_tateMap [TotallyDisconnectedSpace G] (i : ℤ) :
    @Continuous _ _ (normImageLayerTopology hlc (hWV.trans hVU) i)
      (normImageLayerTopology hlc hVU i)
      ⇑((tateCohomologyFunctor i).map
          (layerNormImageTowerIncl (A := A) hWV hVU)).hom :=
  scLayer_continuous_homologyMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℤ) i).map
      (tateComplex.map (layerNormImageTowerIncl (A := A) hWV hVU)))
    (normImageTerm_continuous_towerIncl hlc hWV hVU i)

/-- **Continuity of the norm-image homology-carrier tower transition**
(`cf:flexibility`, general-degree, norm-image, the `cont_map₁` hypothesis).  For
`W ≤ V ≤ U` open normal and `[IsLevelCompact A]`, the tower transition
`groupHomology.map (𝟙 (G/U)) (layerNormImageTowerIncl hWV hVU) n :`
`Hₙ(G/U, N_{U/W}A^W) ⟶ Hₙ(G/U, N_{U/V}A^V)` is continuous for
`normImageHomologyCarrierTopology` on source and target.  Norm-image analogue of
`layerNormTransitionHomology_continuous`: transport the functorial Tate-layer
continuity `normImageLayer_continuous_tateMap` (at `i = -(n+1)`) across the two
presentation homeomorphisms `normImageHomologyCarrierEquiv` (inducing by `rfl`),
using the presentation naturality square `tateNegIsoHomology_hom_naturality` to
identify the conjugate of the carrier map with the Tate-layer functorial map. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- Long proof (≈45 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly: the four carriers have no global topology instances, so
--   four topology `letI`s are needed; the rest transports `normImageLayer_continuous_tateMap`
--   across the two presentation homeomorphisms and the naturality square.
-- * General lemma to extract, or a construction to fix?  A "continuity conjugated by
--   homeomorphisms along a commuting square" lemma would shorten this and its whole-layer mirror
--   `layerNormTransitionHomology_continuous` (recorded in the task notes).  The presentation
--   equiv now has `_apply`/`_symm_apply` API lemmas instead of local `rfl` ladders.
-- * Strategy suboptimal or circular?  Direct and not circular.
theorem normImageTransitionHomology_continuous [TotallyDisconnectedSpace G]
    (n : ℕ) [NeZero n] :
    @Continuous _ _ (normImageHomologyCarrierTopology hlc (hWV.trans hVU) n)
      (normImageHomologyCarrierTopology hlc hVU n)
      ⇑(groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
          (layerNormImageTowerIncl (A := A) hWV hVU) n).hom := by
  let tLW : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj
        (layerNormImageRep (A := A) (hWV.trans hVU))) :=
    normImageLayerTopology hlc (hWV.trans hVU) (-((n : ℤ) + 1))
  let tLV : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj
        (layerNormImageRep (A := A) hVU)) :=
    normImageLayerTopology hlc hVU (-((n : ℤ) + 1))
  let tCW : TopologicalSpace
      (groupHomology (layerNormImageRep (A := A) (hWV.trans hVU)) n) :=
    normImageHomologyCarrierTopology hlc (hWV.trans hVU) n
  let tCV : TopologicalSpace
      (groupHomology (layerNormImageRep (A := A) hVU) n) :=
    normImageHomologyCarrierTopology hlc hVU n
  -- The two presentation homeomorphisms (inducing by `rfl`).
  have heW : @Continuous _ _ tCW tLW
      ⇑(normImageHomologyCarrierEquiv (A := A) (hWV.trans hVU) n).symm :=
    (Equiv.toHomeomorphOfIsInducing
      (normImageHomologyCarrierEquiv (A := A) (hWV.trans hVU) n).symm.toEquiv ⟨rfl⟩).continuous
  have heV : @Continuous _ _ tLV tCV ⇑(normImageHomologyCarrierEquiv (A := A) hVU n) :=
    (Equiv.toHomeomorphOfIsInducing
      (normImageHomologyCarrierEquiv (A := A) hVU n).symm.toEquiv ⟨rfl⟩).symm.continuous
  -- The functorial Tate-layer transition is continuous (the analytic content, child task).
  have hmid : @Continuous _ _ tLW tLV
      ⇑((tateCohomologyFunctor (-((n : ℤ) + 1))).map
          (layerNormImageTowerIncl (A := A) hWV hVU)).hom :=
    normImageLayer_continuous_tateMap hlc hWV hVU (-((n : ℤ) + 1))
  have hcomp : @Continuous _ _ tCW tCV
      (fun x => (normImageHomologyCarrierEquiv (A := A) hVU n)
        (((tateCohomologyFunctor (-((n : ℤ) + 1))).map
            (layerNormImageTowerIncl (A := A) hWV hVU)).hom
          ((normImageHomologyCarrierEquiv (A := A) (hWV.trans hVU) n).symm x))) :=
    (heV.comp hmid).comp heW
  -- Function-level conjugation from the presentation naturality square.
  have hconj := tateNegIsoHomology_hom_naturality (layerNormImageTowerIncl (A := A) hWV hVU)
    (-((n : ℤ) + 1)) n rfl
  -- The presentation `AddEquiv` coercions are the presentation iso's `hom`/`inv`.
  refine hcomp.congr (fun x => ?_)
  rw [normImageHomologyCarrierEquiv_apply, normImageHomologyCarrierEquiv_symm_apply]
  have happ := congrArg
    (fun m : (tateCohomologyFunctor (-((n : ℤ) + 1))).obj
          (layerNormImageRep (A := A) (hWV.trans hVU)) ⟶
        groupHomology (layerNormImageRep (A := A) hVU) n =>
      m.hom ((tateNegIsoHomology (layerNormImageRep (A := A) (hWV.trans hVU))
        (-((n : ℤ) + 1)) n rfl).inv.hom x))
    hconj
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  rw [happ]
  congr 1
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]

end NormImageTransitionContinuity

end ClassFieldTheory
