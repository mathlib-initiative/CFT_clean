/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.UNCarrierHomologyCompact
import CFT.ClassFormations.ResidualHomologyCompact

/-!
# Continuity of the residual Tate-layer inclusion `UN_U(A) ↪ A(U)`

This module provides the residual analogue of
`unLayer_continuous_inclusionLayerMap` (`UNCarrierHomologyCompact.lean`): the
functorial image of the residual embedding

  `unInclusion F U : UN_U(A) ↪ A(U) = F.residualRep U`

(`FlexibilityUNCarrierBridge.lean`) on the abstract Tate layer at degree `i` is
continuous from the UN Tate-layer topology `unLayerLayerTopology` into the
abstract flexibility Tate-layer topology `flexLayerTopology`
(`FlexibilityLayerCompact.lean`).

It mirrors `unLayer_continuous_inclusionLayerMap` exactly, with the target the
flexibility layer `A(U) = F.residualRep U` instead of the whole layer
`A^U = fixedRep A U.toSubgroup`.  Whereas the whole-layer inclusion factors as
`UN_U ↪ A(U) ↪ A^U` (`unInclusion_comp_inclusion`), the residual embedding lands
directly in the compact-Hausdorff residual coefficient module `A(U)`, so the
resulting map is continuous into the *compact-Hausdorff* flexibility layer — the
missing analytic handle that makes the residual König fibre a closed
singleton-preimage.

## Main results

* `unFlexScMap` / `unFlexLayerTermIncl` — the Tate short-complex map and its
  degree-`i` term component induced by `unInclusion F U`.
* `unFlexLayerTermIncl_continuous`, `unFlexLayerTermIncl_mapsTo_cycles`,
  `unFlexLayer_homologyEquiv_descent` — the term-continuity, cocycle-preservation,
  and `Zⁱ/Bⁱ` descent ingredients.
* `unLayer_continuous_residualInclusionLayerMap` — the main deliverable.

-- blueprint.tex cf:flexibility (residual Tate-layer inclusion continuous, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
-/

open CategoryTheory CFT.ProfiniteCohomology Representation

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

section ResidualInclusionContinuity

variable {A : Rep k G} (hlc : IsLevelCompact A) (F : FlexibleFamily A)
  (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (i : ℤ)

/-- **Short-complex map of the residual coefficient inclusion `UN_U(A) ↪ A(U)` on
the degree-`i` Tate short complexes.** The image of the Tate chain map
`tateComplex.map (unInclusion F U)` under the degree-`i` short-complex functor; a
morphism `unLayerSc A U i ⟶ flexLayerSc F U i`. Realizes (up to the concrete
homology model) `(tateCohomologyFunctor i).map (unInclusion F U)`. Residual
analogue of `unWholeScMap`. -/
-- blueprint.tex cf:flexibility (Tate short-complex map of `UN_U(A) ↪ A(U)`, i ≤ -2)
noncomputable def unFlexScMap (F : FlexibleFamily A) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (i : ℤ) :
    unLayerSc A U i ⟶ flexLayerSc F U i :=
  (HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℤ) i).map
    (tateComplex.map (unInclusion F U))

/-- **Term-level linear inclusion `φ : UN_U(A)ⁱ ↪ A(U)ⁱ`** on the degree-`i` Tate
terms, induced by the residual coefficient inclusion `unInclusion F U`
(`UN_U(A) ↪ A(U)`). This is `τ₂` of `unFlexScMap`, i.e. the degree-`i` component
of the Tate chain map. Residual analogue of `unWholeLayerTermIncl`. -/
-- blueprint.tex cf:flexibility (term-level `UN_U(A) ↪ A(U)` on Tate terms, i ≤ -2)
noncomputable def unFlexLayerTermIncl (F : FlexibleFamily A) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (i : ℤ) :
    (unLayerSc A U i).X₂ →ₗ[k] (flexLayerSc F U i).X₂ :=
  (unFlexScMap F U i).τ₂.hom

/-- **Continuity of the term-level inclusion `φ`.** The residual coefficient
inclusion `UN_U(A) ↪ A(U)` (`unInclusion F U`) is continuous for the subspace
topologies `layerUniversalNormsCoeffTopology` into `flexCoeffTopology` (both
induced from the ambient level-compact topology on `A^U` via `Subtype.val`, and
the residual embedding is identity on underlying vectors); the term-map
continuity engine `tateTermTopo_continuous_map` lifts this through the
Pi/`Finsupp` tower to the degree-`i` term map. Residual analogue of
`unWholeLayerTermIncl_continuous`. -/
-- blueprint.tex cf:flexibility (term-level `UN_U(A) ↪ A(U)` continuous, i ≤ -2)
theorem unFlexLayerTermIncl_continuous :
    @Continuous _ _ (layerUniversalNormsTermTopology hlc U i)
      (flexTermTopology hlc F U i) ⇑(unFlexLayerTermIncl F U i) := by
  -- Coefficient continuity: `A(U)`'s topology is induced from `A^U`, and the
  -- residual embedding composed with `A(U) ↪ A^U` is the `UN_U ↪ A^U` subtype
  -- inclusion, continuous for `layerUniversalNormsCoeffTopology` (`induced_dom`).
  have hcoeff : @Continuous _ _ (layerUniversalNormsCoeffTopology hlc U)
      (flexCoeffTopology hlc F U) ⇑(unInclusion F U).hom := by
    refine continuous_induced_rng.2 ?_
    exact @continuous_induced_dom _ _
      (Subtype.val : ↥(layerUniversalNormsRep A U) → ↥(A.quotientToInvariants U.toSubgroup))
      (hlc.topology U.toOpenSubgroup)
  exact tateTermTopo_continuous_map (U := U) (unInclusion F U)
    (layerUniversalNormsCoeffTopology hlc U) (flexCoeffTopology hlc F U)
    (layerUniversalNormsCoeffTopology_isTopologicalAddGroup hlc U)
    (flexCoeffTopology_isTopologicalAddGroup hlc F U)
    hcoeff i

/-- **Cocycle preservation of `φ`.** The residual coefficient inclusion is a chain
map, so its degree-`i` term component `φ = unFlexLayerTermIncl` commutes with the
Tate differential (`unFlexScMap.comm₂₃`); hence it carries the cocycles
`Zⁱ = ker g` of `UN_U(A)` into the cocycles `Zⁱ = ker g'` of `A(U)`. Residual
analogue of `unWholeLayerTermIncl_mapsTo_cycles`. -/
-- blueprint.tex cf:flexibility (term-level `UN_U(A) ↪ A(U)` chain map: cocycle preservation)
theorem unFlexLayerTermIncl_mapsTo_cycles :
    ∀ x ∈ unLayerCycles A U i,
      unFlexLayerTermIncl F U i x ∈ flexLayerCycles F U i := by
  intro x hx
  have hx0 : (unLayerSc A U i).g.hom x = 0 := hx
  change (flexLayerSc F U i).g.hom ((unFlexScMap F U i).τ₂.hom x) = 0
  have hc := congrArg
    (fun f : (unLayerSc A U i).X₂ ⟶ (flexLayerSc F U i).X₃ => f.hom x)
    (unFlexScMap F U i).comm₂₃
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
  rw [hc, hx0, map_zero]

-- BUMP (bump-final-green-16): A.1 `.types` seams (`moduleCatCyclesIso`/`homologyπ` naturality
-- `rw`s), mirroring the knob on the same declarations in `WholeLayerCompact` /
-- `UNCarrierHomologyCompact`.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Concrete `Zⁱ/Bⁱ` description of `homologyMap (γ)`** on the concrete quotient
model, re-derived from the moduleCat cycles/homology iso naturality lemmas exactly
as the (private) `un_moduleCatHomologyIso_hom_homologyMap_mkQ` of
`UNCarrierHomologyCompact.lean`. -/
private lemma resun_moduleCatHomologyIso_hom_homologyMap_mkQ
    {S S' : ShortComplex (ModuleCat k)} [S.HasHomology] [S'.HasHomology]
    (γ : S ⟶ S') (z : LinearMap.ker S.g.hom)
    (hz : γ.τ₂.hom z.val ∈ LinearMap.ker S'.g.hom) :
    S'.moduleCatHomologyIso.hom.hom
        ((ShortComplex.homologyMap γ).hom
          (S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk
          (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom) := by
  have hcyceq : (ShortComplex.cyclesMap γ).hom (S.moduleCatCyclesIso.inv.hom z)
      = S'.moduleCatCyclesIso.inv.hom (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom) := by
    apply (ModuleCat.mono_iff_injective S'.iCycles).1 inferInstance
    rw [← ModuleCat.comp_apply, ShortComplex.cyclesMap_i, ModuleCat.comp_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
    rfl
  have hBrel : S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk z)
      = S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom z) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ShortComplex.moduleCatCyclesIso_inv_π, ModuleCat.hom_comp, LinearMap.comp_apply]
    rfl
  have hnat : (ShortComplex.homologyMap γ).hom
        (S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom z))
      = S'.homologyπ.hom ((ShortComplex.cyclesMap γ).hom (S.moduleCatCyclesIso.inv.hom z)) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ShortComplex.homologyπ_naturality,
      ModuleCat.hom_comp, LinearMap.comp_apply]
  have hDrel : S'.homologyπ.hom
        (S'.moduleCatCyclesIso.inv.hom (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom))
      = S'.moduleCatHomologyIso.inv.hom
          (Submodule.Quotient.mk (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom)) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ShortComplex.moduleCatCyclesIso_inv_π, ModuleCat.hom_comp, LinearMap.comp_apply]
    rfl
  rw [hBrel, hnat, hcyceq, hDrel, ← ModuleCat.comp_apply, Iso.inv_hom_id,
    ModuleCat.id_apply]

/-- **Descent identity for the residual UN→flex coefficient inclusion.**
Transporting a cocycle class `mk z ∈ Zⁱ/Bⁱ` of `UN_U(A)` back to the abstract UN
Tate layer via `unLayerHomologyEquiv.symm`, applying the functorial Tate-layer map
`(tateCohomologyFunctor i).map (unInclusion F U)`, and re-identifying with the
concrete flexibility-layer model `Zⁱ/Bⁱ` via `flexLayerHomologyEquiv` yields the
class of `φ = unFlexLayerTermIncl` on the cocycle. Residual analogue of
`unWholeLayer_homologyEquiv_descent`. -/
-- blueprint.tex cf:flexibility (Zⁱ/Bⁱ descent identity for `UN_U(A) ↪ A(U)`, i ≤ -2)
theorem unFlexLayer_homologyEquiv_descent (z : ↥(unLayerCycles A U i)) :
    flexLayerHomologyEquiv F U i
        (((tateCohomologyFunctor i).map (unInclusion F U)).hom
          ((unLayerHomologyEquiv A U i).symm (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk
          (⟨unFlexLayerTermIncl F U i z.val,
            unFlexLayerTermIncl_mapsTo_cycles F U i z.val z.property⟩
            : ↥(flexLayerCycles F U i)) :=
  resun_moduleCatHomologyIso_hom_homologyMap_mkQ (unFlexScMap F U i) z
    (unFlexLayerTermIncl_mapsTo_cycles F U i z.val z.property)

set_option backward.isDefEq.respectTransparency.types false in
/-- **Continuity of the abstract UN→flex residual Tate-layer inclusion map**
(Tate-layer level, degree `i`).  The map
`(tateCohomologyFunctor i).map (unInclusion F U)` (the functorial image of the
residual coefficient inclusion `UN_U(A) ↪ A(U)`) is continuous from the abstract
UN Tate layer `unLayerLayerTopology` into the flexibility Tate layer
`flexLayerTopology`.  Residual analogue of `unLayer_continuous_inclusionLayerMap`
(target = flexibility layer `A(U)` instead of the whole layer `A^U`), assembled
from the continuous cocycle-preserving inclusion `φ = unFlexLayerTermIncl`
(`unFlexLayerTermIncl_continuous`, `unFlexLayerTermIncl_mapsTo_cycles`) and the
`Zⁱ/Bⁱ` descent identity `unFlexLayer_homologyEquiv_descent`. -/
-- blueprint.tex cf:flexibility (abstract UN→flex residual Tate-layer inclusion continuous, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem unLayer_continuous_residualInclusionLayerMap :
    @Continuous _ _ (unLayerLayerTopology hlc U i) (flexLayerTopology hlc F U i)
      ⇑((tateCohomologyFunctor i).map (unInclusion F U)).hom := by
  let tTV : TopologicalSpace ((unLayerSc (A := A) U i).X₂) :=
    layerUniversalNormsTermTopology hlc U i
  let tTU : TopologicalSpace ((flexLayerSc F U i).X₂) := flexTermTopology hlc F U i
  let tCV : TopologicalSpace ↥(unLayerCycles (A := A) U i) := unLayerCyclesTopology hlc U i
  let tCU : TopologicalSpace ↥(flexLayerCycles F U i) := flexCyclesTopology hlc F U i
  let tQV : TopologicalSpace (unLayerQuot (A := A) U i) := unLayerQuotTopology hlc U i
  let tQU : TopologicalSpace (flexLayerQuot F U i) := flexQuotTopology hlc F U i
  let tLV : TopologicalSpace ((tateCohomologyFunctor i).obj (layerUniversalNormsRep A U)) :=
    unLayerLayerTopology hlc U i
  let tLU : TopologicalSpace ((tateCohomologyFunctor i).obj (F.residualRep U)) :=
    flexLayerTopology hlc F U i
  set φ := unFlexLayerTermIncl F U i with hφ
  set ψ_Z : ↥(unLayerCycles (A := A) U i) → ↥(flexLayerCycles F U i) :=
    fun z => ⟨φ z.val, unFlexLayerTermIncl_mapsTo_cycles F U i z.val z.property⟩ with hψZ
  have hvalV : @Continuous _ _ tCV tTV (Subtype.val : ↥(unLayerCycles (A := A) U i) → _) :=
    @continuous_induced_dom _ _ (Subtype.val : ↥(unLayerCycles (A := A) U i) → _) tTV
  have hcont : @Continuous _ _ tTV tTU ⇑φ := unFlexLayerTermIncl_continuous hlc F U i
  have hφval : @Continuous _ _ tCV tTU (fun z : ↥(unLayerCycles (A := A) U i) => φ z.val) :=
    @Continuous.comp _ _ _ tCV tTV tTU _ _ hcont hvalV
  have hψc : @Continuous _ _ tCV tCU ψ_Z :=
    hφval.subtype_mk (fun z => unFlexLayerTermIncl_mapsTo_cycles F U i z.val z.property)
  have hmkU : @Continuous _ _ tCU tQU ⇑(flexLayerBoundaries F U i).mkQ :=
    (flexLayerBoundaries F U i).continuous_mkQ
  have key : @Continuous _ _ tCV tQU (fun z => Submodule.Quotient.mk (ψ_Z z)) :=
    hmkU.comp hψc
  have hφq : @Continuous _ _ tQV tQU
      (fun q => flexLayerHomologyEquiv F U i
        (((tateCohomologyFunctor i).map (unInclusion F U)).hom
          ((unLayerHomologyEquiv A U i).symm q))) := by
    refine ((unLayerBoundaries (A := A) U i).isQuotientMap_mkQ).continuous_iff.mpr
      (key.congr (fun z => ?_))
    simp only [Function.comp_apply, Submodule.mkQ_apply]
    exact (unFlexLayer_homologyEquiv_descent F U i z).symm
  have heV : @Continuous _ _ tLV tQV ⇑(unLayerHomologyEquiv A U i) :=
    (Equiv.toHomeomorphOfIsInducing (unLayerHomologyEquiv A U i).toEquiv ⟨rfl⟩).continuous
  have heU : @Continuous _ _ tQU tLU ⇑(flexLayerHomologyEquiv F U i).symm :=
    (Equiv.toHomeomorphOfIsInducing
      (flexLayerHomologyEquiv F U i).toEquiv ⟨rfl⟩).symm.continuous
  have hcomp : @Continuous _ _ tLV tLU
      (fun x => (flexLayerHomologyEquiv F U i).symm
        ((fun q => flexLayerHomologyEquiv F U i
          (((tateCohomologyFunctor i).map (unInclusion F U)).hom
            ((unLayerHomologyEquiv A U i).symm q)))
          (unLayerHomologyEquiv A U i x))) :=
    (heU.comp hφq).comp heV
  refine hcomp.congr (fun x => ?_)
  simp only [AddEquiv.symm_apply_apply]

end ResidualInclusionContinuity

section ResidualInclusionHomologyContinuity

variable {A : Rep k G} (hlc : IsLevelCompact A) (F : FlexibleFamily A)
  (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]

/-- **Continuity of the residual homology-carrier inclusion map.** For
`[IsLevelCompact A]`, `n ≥ 1`, `U : OpenNormalSubgroup G`, the homology
functoriality of the residual coefficient embedding
`unInclusion F U : UN_U(A) ↪ A(U) = F.residualRep U`,
`groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup)) (unInclusion F U) n
: Hₙ(G/U, UN_U(A)) ⟶ Hₙ(G/U, A(U))`, is continuous from the compact-Hausdorff
UN homology carrier `unHomologyCarrierTopology hlc U n` into the residual
homology carrier `residualHomologyCarrierTopology hlc F U n`.

Residual analogue of `unLayer_continuous_inclusionHomologyMap` (target = residual
layer `A(U)` instead of the whole layer `A^U`).  Obtained by transporting the
abstract residual Tate-layer inclusion continuity
`unLayer_continuous_residualInclusionLayerMap` (at `i = -(n+1)`) across the two
presentation homeomorphisms `unHomologyCarrierEquiv` / `residualHomologyCarrierEquiv`
(inducing by `rfl`), using the coefficient-naturality of the presentation iso
`tateNegIsoHomology_hom_naturality` at `unInclusion F U` to identify the
conjugate of the carrier map with the abstract Tate-layer map. -/
-- blueprint.tex cf:flexibility (residual homology-carrier inclusion continuous, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem unInclusion_continuous_residualHomologyMap (n : ℕ) [NeZero n] :
    @Continuous _ _ (unHomologyCarrierTopology hlc U n)
      (residualHomologyCarrierTopology hlc F U n)
      ⇑(groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
          (unInclusion F U) n).hom := by
  let tLV : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (layerUniversalNormsRep A U)) :=
    unLayerLayerTopology hlc U (-((n : ℤ) + 1))
  let tLU : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (F.residualRep U)) :=
    flexLayerTopology hlc F U (-((n : ℤ) + 1))
  let tCV : TopologicalSpace (groupHomology (layerUniversalNormsRep A U) n) :=
    unHomologyCarrierTopology hlc U n
  let tCU : TopologicalSpace (groupHomology (F.residualRep U) n) :=
    residualHomologyCarrierTopology hlc F U n
  -- The two presentation homeomorphisms (inducing by `rfl`).
  have heV : @Continuous _ _ tCV tLV ⇑(unHomologyCarrierEquiv (A := A) U n).symm :=
    (Equiv.toHomeomorphOfIsInducing
      (unHomologyCarrierEquiv (A := A) U n).symm.toEquiv ⟨rfl⟩).continuous
  have heU : @Continuous _ _ tLU tCU ⇑(residualHomologyCarrierEquiv F U n) :=
    (Equiv.toHomeomorphOfIsInducing
      (residualHomologyCarrierEquiv F U n).symm.toEquiv ⟨rfl⟩).symm.continuous
  -- The abstract residual Tate-layer inclusion map is continuous.
  have hmid : @Continuous _ _ tLV tLU
      ⇑((tateCohomologyFunctor (-((n : ℤ) + 1))).map (unInclusion F U)).hom :=
    unLayer_continuous_residualInclusionLayerMap hlc F U (-((n : ℤ) + 1))
  have hcomp : @Continuous _ _ tCV tCU
      (fun x => (residualHomologyCarrierEquiv F U n)
        (((tateCohomologyFunctor (-((n : ℤ) + 1))).map (unInclusion F U)).hom
          ((unHomologyCarrierEquiv (A := A) U n).symm x))) :=
    (heU.comp hmid).comp heV
  -- Coefficient-naturality square of the presentation iso `tateNegIsoHomology`.
  have hnat := tateNegIsoHomology_hom_naturality (unInclusion F U)
    (-((n : ℤ) + 1)) n rfl
  -- The presentation `AddEquiv` coercions are the presentation iso's `hom`/`inv` (by `rfl`).
  have coeU : ∀ z, (residualHomologyCarrierEquiv F U n) z
      = (tateNegIsoHomology (F.residualRep U) (-((n : ℤ) + 1)) n rfl).hom.hom z :=
    fun _ => rfl
  have coeVsymm : ∀ x, (unHomologyCarrierEquiv (A := A) U n).symm x
      = (tateNegIsoHomology (layerUniversalNormsRep A U) (-((n : ℤ) + 1)) n rfl).inv.hom x :=
    fun _ => rfl
  refine hcomp.congr (fun x => ?_)
  rw [coeU, coeVsymm]
  have happ := congrArg
    (fun m : (tateCohomologyFunctor (-((n : ℤ) + 1))).obj (layerUniversalNormsRep A U) ⟶
        groupHomology (F.residualRep U) n =>
      m.hom ((tateNegIsoHomology (layerUniversalNormsRep A U) (-((n : ℤ) + 1)) n rfl).inv.hom x))
    hnat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  rw [happ]
  congr 1
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]

end ResidualInclusionHomologyContinuity

end CFT.ClassFormations
