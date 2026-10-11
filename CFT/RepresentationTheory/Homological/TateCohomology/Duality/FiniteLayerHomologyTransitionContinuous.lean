/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.ConcreteLayerTransitionContinuous

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FiniteLayerCompatSquare


/-!
# Duality — continuity of `tateProfiniteTransition` on the abstract finite layers

This module discharges task `dual-3-2-2-2-3` (and thereby the top-level
deliverable of `dual-3-2-2-2`): the abstract deflation transition
`tateProfiniteTransition (homRep A C) hVU i hi` is continuous as a map between the
abstract finite-layer carriers, with respect to the layer topology
`finiteLayerHomologyTopology` of `CFT/Duality/FiniteLayerCompact.lean`.

The proof transports the concrete `quotTopology`-level continuity
(`concreteLayerTransition_continuous`, `dual-3-2-2-2-2-4`) across the additive
equivalence `finiteLayerHomologyEquiv`, using the compatibility square
`finiteLayerCompatSquare` (`dual-3-2-2-2-1`):

* `finiteLayerHomologyTopology` is `TopologicalSpace.induced` along
  `finiteLayerHomologyEquiv` from `quotTopology`;
* the codomain is induced, so `continuous_induced_rng.mpr` reduces the goal to
  continuity of `finiteLayerHomologyEquiv U ∘ (tateProfiniteTransition …).hom`;
* by the compatibility square that composite is
  `concreteLayerTransition ∘ finiteLayerHomologyEquiv V`;
* `finiteLayerHomologyEquiv V` is continuous into `quotTopology V`
  (`continuous_induced_dom`, the domain is induced along it), and
  `concreteLayerTransition` is continuous `quotTopology V → quotTopology U`.

No topology is redefined and no new `sorry`/`axiom` is introduced.  Faithful to
blueprint `dual:topological-pairing`(a) / `profinite-cohom:deflation`.  This is
the reusable statement consumed by `dual-3-2-3` to build the cofiltered
`ProfiniteGrp` diagram.
-/

@[expose] public section

open CategoryTheory Rep ContinuousCohomology ClassFieldTheory

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A C : Rep ℤ G) [Module.Finite ℤ A]
  (hlc : IsLevelCompact (homRep A C))
  {V U : OpenNormalSubgroup G}
  (hVU : (V : Subgroup G) ≤ (U : Subgroup G))

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Continuity of the abstract deflation transition on the finite layers**
(`dual-3-2-2-2-3`, blueprint.tex `dual:topological-pairing`(a) /
`profinite-cohom:deflation`).  The abstract Tate-layer transition
`tateProfiniteTransition (homRep A C) hVU i hi` is continuous between the layer
topologies `finiteLayerHomologyTopology`, obtained by transporting the concrete
`quotTopology`-level continuity (`concreteLayerTransition_continuous`) across
`finiteLayerHomologyEquiv` via the compatibility square `finiteLayerCompatSquare`. -/
-- blueprint.tex dual:topological-pairing (a) (continuity of tateProfiniteTransition, i ≤ 0)
theorem tateProfiniteTransition_continuous (i : ℤ) (hi : i ≤ 0) :
    @Continuous _ _ (finiteLayerHomologyTopology A C hlc V i)
      (finiteLayerHomologyTopology A C hlc U i)
      ⇑(tateProfiniteTransition (homRep A C) hVU i hi).hom := by
  let qV : TopologicalSpace (finiteLayerQuot A C V i) := quotTopology A C hlc V i
  let qU : TopologicalSpace (finiteLayerQuot A C U i) := quotTopology A C hlc U i
  let tV := finiteLayerHomologyTopology A C hlc V i
  -- Codomain topology is induced along `finiteLayerHomologyEquiv U`.
  rw [finiteLayerHomologyTopology, continuous_induced_rng]
  -- The composite `finiteLayerHomologyEquiv U ∘ transition` equals, by the
  -- compatibility square, `concreteLayerTransition ∘ finiteLayerHomologyEquiv V`.
  have hcomp : ⇑(finiteLayerHomologyEquiv A C U i)
        ∘ ⇑(tateProfiniteTransition (homRep A C) hVU i hi).hom
      = (concreteLayerTransition A C hVU i hi)
        ∘ ⇑(finiteLayerHomologyEquiv A C V i) := by
    funext x
    exact congrFun (finiteLayerCompatSquare A C hVU i hi) x
  rw [hcomp]
  -- Chain: `finiteLayerHomologyEquiv V` continuous into `quotTopology V`
  -- (domain is induced along it), then `concreteLayerTransition` continuous.
  exact (concreteLayerTransition_continuous A C hlc hVU i hi).comp continuous_induced_dom

end TateCohomology
