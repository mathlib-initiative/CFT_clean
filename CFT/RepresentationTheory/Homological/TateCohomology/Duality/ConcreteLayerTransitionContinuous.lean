/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.ConcreteLayerTransitionNegContinuous

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.ConcreteLayerTransitionZeroContinuous


/-!
# Duality — continuity of `concreteLayerTransition` for all `i ≤ 0`

This module discharges task `dual-3-2-2-2-2-4`: the all-degrees assembly of the
continuity theorem for the concrete deflation transition
`concreteLayerTransition A C hVU i hi` on the finite-layer subquotient model
`finiteLayerQuot = Zⁱ/Bⁱ`, for the `quotTopology` structures of
`CFT/Duality/FiniteLayerCompact.lean`.

The proof case-splits on `i` exactly as `concreteLayerTransition` is defined
(`CFT/Duality/ConcreteLayerTransition.lean`):

* `Int.ofNat 0` (`i = 0`): `concreteLayerTransition_continuous_zero`
  (`dual-3-2-2-2-2-3`).
* `Int.ofNat (n+1)` (`i ≥ 1`): impossible under `hi`, discharged by `omega`,
  matching the definition's own arm.
* `Int.negSucc n` (`i ≤ -1`): `concreteLayerTransition_continuous_neg`
  (`dual-3-2-2-2-2-2`).

This is the `quotTopology`-level deliverable consumed by the assembly task
`dual-3-2-2-2-3`.  No topology is redefined.  Faithful to blueprint
`profinite-cohom:deflation`.
-/

@[expose] public section

open CategoryTheory Rep ContinuousCohomology ClassFieldTheory TateCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A C : Rep ℤ G) [Module.Finite ℤ A]
  (hlc : IsLevelCompact (homRep A C))
  {V U : OpenNormalSubgroup G}
  (hVU : (V : Subgroup G) ≤ (U : Subgroup G))

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Continuity of `concreteLayerTransition` for all `i ≤ 0`** (`dual-3-2-2-2-2-4`,
blueprint.tex `profinite-cohom:deflation`).  Assembles the negative-degree branch
(`concreteLayerTransition_continuous_neg`, `dual-3-2-2-2-2-2`) and the degree-0
branch (`concreteLayerTransition_continuous_zero`, `dual-3-2-2-2-2-3`) into the
all-degrees deliverable of `dual-3-2-2-2-2`.  This is the `quotTopology`-level
statement consumed by `dual-3-2-2-2-3`. -/
-- blueprint.tex profinite-cohom:deflation (continuity of concreteLayerTransition, i ≤ 0)
theorem concreteLayerTransition_continuous (i : ℤ) (hi : i ≤ 0) :
    @Continuous _ _ (quotTopology A C hlc V i) (quotTopology A C hlc U i)
      (concreteLayerTransition A C hVU i hi) := by
  match i, hi with
  | Int.ofNat 0, hi => exact concreteLayerTransition_continuous_zero A C hlc hVU hi
  | Int.ofNat (n + 1), hi => simp only [Int.ofNat_eq_natCast] at hi; omega
  | Int.negSucc n, hi => exact concreteLayerTransition_continuous_neg A C hlc hVU n hi

end TateCohomology
