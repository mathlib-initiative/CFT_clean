/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ColimitBridge


/-!
# Part 7: continuous ≅ ordinary cohomology for a finite (discrete) quotient `G ⧸ U`

For an open normal subgroup `U ≤ G`, the quotient `G ⧸ U` is a finite discrete
group, so its *continuous* cohomology (Mathlib's `continuousCohomology`, valued
in `TopModuleCat k`) coincides with *ordinary* group cohomology
(`groupCohomology`, valued in `ModuleCat k`). This is exactly the Mathlib TODO
"show `continuousCohomology` coincides with `groupCohomology` for discrete
groups", specialised to the finite discrete group `G ⧸ U`.

The agreement isomorphism is assembled here, exposed in `ModuleCat k` after the
forgetful bridge `forgetTopModuleCat k`, so the downstream additive/`nsmul`
transport (`profinite-cohom-1-4-1-2-2`) has an `AddEquiv` available on the
underlying additive groups.

## Main definitions

* `layerContAgreementIso A U n` — the finite-layer agreement isomorphism
  `(forgetTopModuleCat k).obj (continuousCohomology n ((relInvariantsFunctor k U).obj
    (discreteModel A))) ≅ groupCohomology (Rep.quotientToInvariants A U) n` in `ModuleCat k`.

The construction routes entirely through the existing colimit-bridge infra of
`ColimitBridge.lean`: the homology-level bridge `bridgeU` already identifies the
forgetful image of Mathlib's continuous cohomology of the finite layer with the
homology of the ordinary inhomogeneous cochain complex `inhomogeneousCochains
(Rep.quotientToInvariants A U)`. Since `groupCohomology B n` is *defined* as
`(inhomogeneousCochains B).homology n`, `bridgeU` already lands (definitionally)
in `groupCohomology (Rep.quotientToInvariants A U) n`.

-- blueprint.tex profinite-cohom:colim / profinite-cohom:torsion (finite-layer
   continuous = ordinary cohomology)
-/

@[expose] public section

open CategoryTheory Rep Representation ContinuousCohomology groupCohomology TopRep

namespace ContinuousCohomology

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- **Finite-layer continuous ↔ ordinary cohomology agreement isomorphism.**

For an open normal `U ≤ G`, the quotient `G ⧸ U` is finite discrete, so its
continuous cohomology of the finite layer `(relInvariantsFunctor k U).obj (discreteModel A)`
agrees with the ordinary group cohomology of the finite-layer representation
`Rep.quotientToInvariants A U`.

The isomorphism is exposed in `ModuleCat k`, after applying the forgetful bridge
`forgetTopModuleCat k` to the `TopModuleCat`-valued continuous cohomology. It is
literally the homology-level bridge `bridgeU A U n`: its target
`(inhomogeneousCochains (Rep.quotientToInvariants A U)).homology n` is, by definition of
`groupCohomology`, the object `groupCohomology (Rep.quotientToInvariants A U) n`.

`@[implicit_reducible]`: an iso relabel — literally `bridgeU A U n`. -/
-- blueprint.tex profinite-cohom:colim / profinite-cohom:torsion
--   (continuous cohomology of the finite quotient `G ⧸ U` = ordinary group cohomology)
@[implicit_reducible]
noncomputable def layerContAgreementIso (A : Rep k G) (U : OpenNormalSubgroup G) (n : ℕ) :
    (forgetTopModuleCat k).obj
        (continuousCohomology n ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A))) ≅
      groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) n :=
  bridgeU A U n

end ContinuousCohomology
