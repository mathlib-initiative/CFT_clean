/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation

public import CFT.RepresentationTheory.Homological.ContCohomology.TateRestrictionLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestriction

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyIndIsoCoinf

public import CFT.RepresentationTheory.Homological.ContCohomology.CorLayerCoeffTransport

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyMackeyGeneralEquality

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyMackeyCoinvariantsBridge


/-!
# Homology-level deflation / restriction square across the `K/U` layer (`i ≤ -2`)

This module states the **group-homology** (`Hₙ`, `n ≥ 1`) analogue of the
degrees `i ≤ -2` deflation / `tateRes` commuting square
`ContinuousCohomology.deflation_comp_tateRes_layer_neg`
(`TateDeflationRestrictionFinite.lean`).

Under the homology–duality identification `Θ^{-(n+1)} ≅ Hₙ`
(`tateNegIsoHomology`), the Tate-degree square descends, factor by factor, to the
`groupHomology`-level square below:

* the deflation `deflation A U i` becomes the deflation on homology
  `deflationHomology A U n` (`Deflation.lean`);
* the Tate restriction `tateRes` to `corLayerSubgroup K U` becomes the homology
  restriction map `homologyRes` (`HomologyRestriction.lean`);
* the group-relabel transport `tateCohomologyIsoOfCompatiblePair (corLayerEquiv K U)
  (tateLayerRelabelIso A K)` becomes the homology analogue
  `groupHomologyIsoOfCompatiblePair (corLayerEquiv K U) (tateLayerRelabelIso A K)`
  (its `.inv`, since `groupHomology.map` is covariant along `corLayerEquiv K U`);
* the coefficient inclusion `A^U ↪ A^{K∩U}` (`fixedInclRes`) is applied through the
  group-homology functor.

This is the homology-level content the Tate-degree square (`≤ -2`) descends to.

-- blueprint.tex profinite-cohom:functor-limit (b) — homology deflation/res square, i ≤ -2
-/

@[expose] public section

open CategoryTheory Rep TateCohomology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
  (A : Rep k G) (U : Subgroup G) [U.Normal] [Finite U]
  (K : Subgroup G) [Finite K]

/-- **Homology-level deflation / restriction square across the `K/U` layer**
(`profinite-cohom-18-2-4-1-1-1-3-2`, degrees `i ≤ -2`).

For a finite group `G`, `A : Rep k G`, a normal subgroup `U ⊴ G` and a subgroup
`K ≤ G`, the deflation on homology `deflationHomology A U n`, followed by the
homology restriction `homologyRes` to `corLayerSubgroup K U`, the group-relabel
transport `groupHomologyIsoOfCompatiblePair (corLayerEquiv K U) (tateLayerRelabelIso A K)`
(its `.inv`), and the coefficient inclusion `fixedInclRes` (`A^U ↪ A^{K∩U}`)
applied through the group-homology functor, equals the homology restriction
`homologyRes A K n` to `K` followed by the deflation on homology
`deflationHomology (Rep.res K.subtype A) (U.subgroupOf K) n`.

This is the homology-level content that the degrees `i ≤ -2` Tate square
`deflation_comp_tateRes_layer_neg` descends to under `tateNegIsoHomology`.

-- blueprint.tex profinite-cohom:functor-limit (b) — homology deflation/res square, i ≤ -2 -/
theorem deflationHomology_comp_homologyRes_layer (n : ℕ) [NeZero n] :
    haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
    deflationHomology A U n
        ≫ homologyRes (Rep.quotientToInvariants A U) (corLayerSubgroup K U) n
        ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
            (tateLayerRelabelIso A K) n).inv
        ≫ (groupHomology.functor k (K ⧸ U.subgroupOf K) n).map
            (fixedInclRes (A := A) (H := K) (U := U))
      = homologyRes A K n
        ≫ deflationHomology (Rep.res K.subtype A) (U.subgroupOf K) n := by
  -- Mackey route (bypasses the intractable `CorLayerCoeffTransport.lean:364`
  -- tail sorry): the LHS composite is the invariants Mackey side
  -- `homologyMackeyInvariantsSide A U K n` (unfolded by its equation lemma), so the
  -- general-`n` Mackey equality rewrites it to the coinvariants side
  -- `homologyMackeyCoinvariantsSide A U K n`; the coinvariants-side bridge then
  -- identifies that with `homologyRes ≫ deflationHomology`.
  have h := homologyMackeyInvariantsSide_eq_coinvariantsSide A U K n
  rw [homologyMackeyInvariantsSide] at h
  exact h.trans (homologyMackeyCoinvariantsSide_eq_homologyRes_deflation A U K n)

end ContinuousCohomology
