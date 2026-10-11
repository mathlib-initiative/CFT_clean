/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnLayerIso

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNResidualLayerCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNResidualFaithfulLayerCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateCoeffMapContinuity


/-!
# Part 9: continuity of the faithful `\UN`-based residual layer identification iso

This module discharges `class-formations-6-5-5-5-3-4-3-1-3-1`
(blueprint `cf:tate-les-lc`(i), blueprint.tex ~7250–7356): the `.hom` (and, for
the cone-leg assembly, the `.inv`) of the target layer iso

  `unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U n`
  (`CFT/ClassFormations/UNSurjectivityColumnLayerIso.lean`)

is `Continuous` for the two residual Tate layer topologies it connects:
* source: `unResidualLayerTopology hA j U n` on
  `tateCohomology ((unSurjColumn A A'' j U).X₁) n` (`X₁ = unResidualRep A A'' j U`,
  the residual layer topology of `UNResidualLayerCompact.lean`), and
* target: `unResidualFaithfulLayerTopology hA' hij U n` on
  `tateCohomology (unResidualRepFaithful A' A A'' i j U) n`
  (the faithful residual-flexibility layer topology of
  `UNResidualFaithfulLayerCompact.lean`).

## Route

The Tate iso is `(tateCohomologyFunctor n).mapIso (RepIso).symm` for the
underlying `G/U`-representation iso `RepIso := unSurjColumnResidualLayerRepIso …`.
Its `.hom` is therefore `(tateCohomologyFunctor n).map RepIso.symm.hom`, i.e.
(by `tateCohomologyFunctor = tateComplexFunctor ⋙ homologyFunctor n`)
`HomologicalComplex.homologyMap (tateComplex.map RepIso.symm.hom) n =
ShortComplex.homologyMap ((shortComplexFunctor _ _ n).map (tateComplex.map …))`.
Both residual layer topologies are `scLayerTopology`-shaped (by construction),
so the reusable engine `scLayer_continuous_homologyMap` (`WholeLayerCompact.lean`)
reduces continuity to *term-level* continuity of the degree-`n` chain-map
component, which is the coefficient term-map engine `tateTermTopo_continuous_map`
(`TransportTermContinuity.lean`) fed the *coefficient*-level continuity of the
layer-iso map.  This is the SAME engine pipeline as `TateCoeffMapContinuity.lean`
and `TransportLayerContinuity.lean`.

## The coefficient-level continuity datum

The forward representation map `RepIso.hom` is the (co)restriction of the
equivariant layer map `fixedRepMap A' A i U` (`unSurjColumnResidualLayerRepIso_hom_coe`),
so it is continuous from the compact faithful residual coefficient topology to
the residual coefficient topology.  Since the faithful residual coefficient
space is *compact* and the residual coefficient space is *Hausdorff*, this
continuous bijection is a homeomorphism
(`Continuous.continuous_symm_of_equiv_compact_to_t2`), which supplies continuity
of the inverse map `RepIso.symm.hom = RepIso.inv` — the coefficient datum for the
`.hom` direction.  The `.hom` direction of `RepIso` itself is the datum for the
`.inv` direction of the Tate iso.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

variable {A' A A'' : Rep k G} (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
  (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
  (hmono : Function.Injective i.hom.toLinearMap)
  (U : OpenNormalSubgroup G)

/-- **Coefficient-level continuity of the forward faithful layer iso.**  The
underlying map of `RepIso.hom` (`RepIso := unSurjColumnResidualLayerRepIso …`)
sends `v ↦ i(v) = (fixedRepMap A' A i U).hom v` (`…RepIso_hom_coe`), so its
continuity from the faithful residual coefficient topology
`unResidualFaithfulCoeffTopology hA' hij U` to the residual coefficient topology
`unResidualCoeffTopology hA j U` follows from the "with continuous maps" datum
`continuous_fixedRepMap hi U`, pushed through the two `Subtype.val`-induced
layers of the target coefficient topology. -/
-- blueprint.tex cf:tate-les-lc(i) (forward layer-iso coefficient continuity)
theorem unSurjColumnResidualLayer_continuous_coeff_hom
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A)
    (hi : IsContinuousFixedMap hA' hA i) :
    @Continuous _ _ (unResidualFaithfulCoeffTopology hA' hij U)
      (unResidualCoeffTopology hA j U)
      ⇑(unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono U).hom.hom := by
  let tFA' : TopologicalSpace ↥(Rep.quotientToInvariants A' U.toSubgroup) :=
    hA'.topology U.toOpenSubgroup
  let tFA : TopologicalSpace ↥(Rep.quotientToInvariants A U.toSubgroup) :=
    hA.topology U.toOpenSubgroup
  have hval : @Continuous _ _ (unResidualFaithfulCoeffTopology hA' hij U) tFA'
      (Subtype.val :
        ↥(unResidualRepFaithful A' A A'' i j U) → ↥(Rep.quotientToInvariants A' U.toSubgroup)) :=
    continuous_induced_dom
  have hfrm : @Continuous _ _ tFA' tFA ⇑(fixedRepMap A' A i U.toSubgroup).hom :=
    continuous_fixedRepMap hi U
  have hcomp : @Continuous _ _ (unResidualFaithfulCoeffTopology hA' hij U) tFA
      (fun v => (fixedRepMap A' A i U.toSubgroup).hom (Subtype.val v)) :=
    hfrm.comp hval
  refine continuous_induced_rng.mpr (continuous_induced_rng.mpr (hcomp.congr (fun v => ?_)))
  exact (unSurjColumnResidualLayerRepIso_hom_coe A' A A'' i j hij hexact hmono U v).symm

/-- **Coefficient-level continuity of the inverse faithful layer iso.**  The
underlying map of `RepIso.symm.hom = RepIso.inv`, from the residual coefficient
topology `unResidualCoeffTopology hA j U` to the faithful residual coefficient
topology `unResidualFaithfulCoeffTopology hA' hij U`.  It is the inverse of the
forward map, which is a *continuous bijection from a compact space to a Hausdorff
space*, hence a homeomorphism
(`Continuous.continuous_symm_of_equiv_compact_to_t2`). -/
-- blueprint.tex cf:tate-les-lc(i) (inverse layer-iso coefficient continuity)
theorem unSurjColumnResidualLayer_continuous_coeff_inv
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j) :
    @Continuous _ _ (unResidualCoeffTopology hA j U)
      (unResidualFaithfulCoeffTopology hA' hij U)
      ⇑(unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono U).symm.hom.hom := by
  let tF : TopologicalSpace ↥(unResidualRepFaithful A' A A'' i j U) :=
    unResidualFaithfulCoeffTopology hA' hij U
  let tR : TopologicalSpace ↥(unResidualRep A A'' j U) :=
    unResidualCoeffTopology hA j U
  have : @CompactSpace _ tF :=
    unResidualFaithfulCoeffTopology_compactSpace hA' hA hA'' hij hi hj U
  have : @T2Space _ tR := unResidualCoeffTopology_t2Space hA j U
  set RI := unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono U with hRI
  -- The forward/inverse underlying maps as an `Equiv` between the coefficient spaces.
  let e : ↥(unResidualRepFaithful A' A A'' i j U) ≃ ↥(unResidualRep A A'' j U) :=
    { toFun := fun v => RI.hom.hom v
      invFun := fun z => RI.inv.hom z
      left_inv := fun v => by
        have h2 : RI.inv.hom.toLinearMap.comp RI.hom.hom.toLinearMap = LinearMap.id := by
          rw [← Rep.hom_comp_toLinearMap, RI.hom_inv_id]; rfl
        exact LinearMap.congr_fun h2 v
      right_inv := fun z => by
        have h2 : RI.hom.hom.toLinearMap.comp RI.inv.hom.toLinearMap = LinearMap.id := by
          rw [← Rep.hom_comp_toLinearMap, RI.inv_hom_id]; rfl
        exact LinearMap.congr_fun h2 z }
  have hfwd : @Continuous _ _ tF tR e :=
    unSurjColumnResidualLayer_continuous_coeff_hom i j hij hexact hmono U hA' hA hi
  exact hfwd.continuous_symm_of_equiv_compact_to_t2

/-- **Continuity of the `.hom` of the faithful residual Tate layer iso**
(`cf:tate-les-lc`(i)).  The forward Tate map
`(unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U n).hom` is
continuous from the residual Tate layer topology `unResidualLayerTopology hA j U n`
on `tateCohomology ((unSurjColumn A A'' j U).X₁) n` to the faithful
residual-flexibility Tate layer topology `unResidualFaithfulLayerTopology hA' hij U n`.

The map is `ShortComplex.homologyMap` of the degree-`n` short-complex morphism of
`tateComplex.map RepIso.symm.hom`, and both layer topologies are `scLayerTopology`
of the relevant degree-`n` short complex; apply the reusable engine
`scLayer_continuous_homologyMap` with term-map continuity from
`tateTermTopo_continuous_map` fed the coefficient datum
`unSurjColumnResidualLayer_continuous_coeff_inv`. -/
-- blueprint.tex cf:tate-les-lc(i) (target layer iso `.hom` continuity)
theorem unSurjColumnResidualLayerIso_continuous_hom
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (n : ℤ) :
    @Continuous _ _
      (show TopologicalSpace (tateCohomology (unSurjColumn A A'' j U).X₁ n) from
        unResidualLayerTopology hA j U n)
      (unResidualFaithfulLayerTopology hA' hij U n)
      ⇑(unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U n).hom.hom := by
  exact scLayer_continuous_homologyMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℤ) n).map
      (tateComplex.map (unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono U).symm.hom))
    (tateTermTopo_continuous_map U
      (unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono U).symm.hom
      (unResidualCoeffTopology hA j U) (unResidualFaithfulCoeffTopology hA' hij U)
      (unResidualCoeffTopology_isTopologicalAddGroup hA j U)
      (unResidualFaithfulCoeffTopology_isTopologicalAddGroup hA' hij U)
      (unSurjColumnResidualLayer_continuous_coeff_inv i j hij hexact hmono U hA' hA hA'' hi hj) n)

/-- **Continuity of the `.inv` of the faithful residual Tate layer iso**
(`cf:tate-les-lc`(i)).  The inverse Tate map
`(unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U n).inv` is
continuous from the faithful residual-flexibility Tate layer topology
`unResidualFaithfulLayerTopology hA' hij U n` back to the residual Tate layer
topology `unResidualLayerTopology hA j U n`.  Same engine, with the coefficient
datum `unSurjColumnResidualLayer_continuous_coeff_hom`. -/
-- blueprint.tex cf:tate-les-lc(i) (target layer iso `.inv` continuity)
theorem unSurjColumnResidualLayerIso_continuous_inv
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A)
    (hi : IsContinuousFixedMap hA' hA i) (n : ℤ) :
    @Continuous _ _ (unResidualFaithfulLayerTopology hA' hij U n)
      (show TopologicalSpace (tateCohomology (unSurjColumn A A'' j U).X₁ n) from
        unResidualLayerTopology hA j U n)
      ⇑(unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U n).inv.hom := by
  exact scLayer_continuous_homologyMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℤ) n).map
      (tateComplex.map (unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono U).hom))
    (tateTermTopo_continuous_map U
      (unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono U).hom
      (unResidualFaithfulCoeffTopology hA' hij U) (unResidualCoeffTopology hA j U)
      (unResidualFaithfulCoeffTopology_isTopologicalAddGroup hA' hij U)
      (unResidualCoeffTopology_isTopologicalAddGroup hA j U)
      (unSurjColumnResidualLayer_continuous_coeff_hom i j hij hexact hmono U hA' hA hi) n)

end ClassFieldTheory
