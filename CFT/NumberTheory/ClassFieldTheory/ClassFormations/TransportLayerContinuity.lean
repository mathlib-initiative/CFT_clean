/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TransportReindexContinuity


/-!
# Part 9: the third-isomorphism transport homeomorphism between Tate layers

This module assembles the third-isomorphism transport homeomorphism
(`class-formations-6-5-5-5-2-3`, blueprint.tex 7268–7302,
`\label{cf:universal-norms-lc}`), the final assembly of task
`class-formations-6-5-5-5-2-3-3`.

## Setup

For `A : Rep k G`, `V U : OpenNormalSubgroup G` with `V ≤ U`, set (as in
`TransportTermContinuity`)
* `e := (infTransEquiv V U hVU).symm`, `φ := infTransCoeffIso A V U hVU`,
* `f := tateComplexIsoOfCompatiblePair e φ = transportTateIso A V U hVU`
  (`tateComplex B ≅ tateComplex (fixedRep A U)`, `B` the intermediate coefficient),
* `T := tateCohomologyIsoOfCompatiblePair e φ i` (`TateGroupIso.lean`), whose
  `hom` is `HomologicalComplex.homologyMap f.hom i`.

## Main statements

* `transportLayer_continuous_hom` — `T.hom.hom` is continuous from the
  intermediate layer topology `interLayerTopology A V U hlc i`
  (`class-formations-6-5-5-5-2-3-1`) to the target U-layer topology
  `wholeLayerTopology hlc U i` (`class-formations-6-5-5-5-1`).
* `transportLayer_continuous_inv` — `T.symm.hom.hom` is continuous the other way.

## Route (machine-checked bridge to the reusable engine)

`T.hom = HomologicalComplex.homologyMap f.hom i`, which by definition is
`ShortComplex.homologyMap ((shortComplexFunctor _ _ i).map f.hom)`, a
`ShortComplex.homologyMap` of the degree-`i` short-complex morphism
`γ` whose `γ.τ₂` is the degree-`i` chain component `f.hom.f i`.

Both `wholeLayerTopology hlc U i` and `interLayerTopology A V U hlc i` are, by
`@[reducible]` unfolding, exactly `scLayerTopology S tX₂` for the relevant
degree-`i` short complex `S = (tateComplex _).sc i = wholeLayerSc _ _ i` and term
topology `tX₂` (`wholeTermTopology` / `interTermTopology`): every layer is the
homology-model add-equivalence–induced topology on the quotient of the
`Subtype.val`-induced cocycles topology by the same coboundaries submodule. So the
bridge holds definitionally.

Applying `scLayer_continuous_homologyMap γ hγ`
(`WholeLayerCompact.lean`, section `GenericHomologyMapContinuity`) with `hγ` the
term-map continuity `tateTransportTerm_continuous_hom`
(`class-formations-6-5-5-5-2-3-2`) yields the forward direction; applying the
same engine to the inverse chain iso `f.symm.hom`'s degree-`i` short-complex
morphism with `tateTransportTerm_continuous_inv` yields the inverse direction.
Both directions reuse the SAME engine.
-/

@[expose] public section

open CategoryTheory Representation TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

variable (A : Rep k G) (V U : OpenNormalSubgroup G)
  (hVU : (V : Subgroup G) ≤ (U : Subgroup G))

/-- The third-isomorphism transport cohomology iso
`T = tateCohomologyIsoOfCompatiblePair e φ i :
  tateCohomology B i ≅ tateCohomology (fixedRep A U) i`
(`CFT/Foundations/TateGroupIso.lean`). -/
noncomputable abbrev transportTateCohomIso (i : ℤ) :
    _root_.tateCohomology ((A.quotientToInvariants V.toSubgroup).quotientToInvariants
        (quotOfQuot V.toSubgroup U.toSubgroup)) i ≅
      _root_.tateCohomology (A.quotientToInvariants U.toSubgroup) i :=
  tateCohomologyIsoOfCompatiblePair (transportEquiv V U hVU) (transportCoeffIso A V U hVU) i

/-- **Transport layer continuity, forward direction.** The transport cohomology
map `T.hom.hom` is continuous from the intermediate layer topology
`interLayerTopology A V U hlc i` to the target U-layer topology
`wholeLayerTopology hlc U i`.

`T.hom = HomologicalComplex.homologyMap f.hom i = ShortComplex.homologyMap γ`
(with `γ := (shortComplexFunctor _ _ i).map f.hom`, `γ.τ₂ = f.hom.f i`), and both
layer topologies are `scLayerTopology` of the corresponding degree-`i` short
complex; apply the reusable engine `scLayer_continuous_homologyMap` with the
term-map continuity `tateTransportTerm_continuous_hom`. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
theorem transportLayer_continuous_hom (hlc : IsLevelCompact A) (i : ℤ) :
    @Continuous _ _ (interLayerTopology A V U hlc i) (wholeLayerTopology hlc U i)
      (transportTateCohomIso A V U hVU i).hom.hom :=
  scLayer_continuous_homologyMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℤ) i).map
      (transportTateIso A V U hVU).hom)
    (tateTransportTerm_continuous_hom A V U hVU hlc i)

/-- **Transport layer continuity, inverse direction.** The inverse transport
cohomology map `T.symm.hom.hom` is continuous from the target U-layer topology
`wholeLayerTopology hlc U i` to the intermediate layer topology
`interLayerTopology A V U hlc i`.

`T.symm.hom = HomologicalComplex.homologyMap f.inv i = ShortComplex.homologyMap γ'`
(with `γ' := (shortComplexFunctor _ _ i).map f.symm.hom`, `γ'.τ₂ = f.symm.hom.f i`);
apply the SAME engine with the inverse term-map continuity
`tateTransportTerm_continuous_inv`. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
theorem transportLayer_continuous_inv (hlc : IsLevelCompact A) (i : ℤ) :
    @Continuous _ _ (wholeLayerTopology hlc U i) (interLayerTopology A V U hlc i)
      (transportTateCohomIso A V U hVU i).symm.hom.hom :=
  scLayer_continuous_homologyMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℤ) i).map
      (transportTateIso A V U hVU).symm.hom)
    (tateTransportTerm_continuous_inv A V U hVU hlc i)

/-- **The third-isomorphism transport homeomorphism** between the intermediate
Tate layer (`interLayerTopology`) and the target U-layer (`wholeLayerTopology`),
packaging both continuity directions of the cohomology iso `T`. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
noncomputable def transportLayerHomeomorph (hlc : IsLevelCompact A) (i : ℤ) :
    @Homeomorph _ _ (interLayerTopology A V U hlc i) (wholeLayerTopology hlc U i) :=
  letI := interLayerTopology A V U hlc i
  letI := wholeLayerTopology hlc U i
  { toFun := (transportTateCohomIso A V U hVU i).hom.hom
    invFun := (transportTateCohomIso A V U hVU i).symm.hom.hom
    left_inv := fun x => by
      rw [Iso.symm_hom, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        (transportTateCohomIso A V U hVU i).hom_inv_id]; rfl
    right_inv := fun x => by
      rw [Iso.symm_hom, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        (transportTateCohomIso A V U hVU i).inv_hom_id]; rfl
    continuous_toFun := transportLayer_continuous_hom A V U hVU hlc i
    continuous_invFun := transportLayer_continuous_inv A V U hVU hlc i }

end ClassFieldTheory
