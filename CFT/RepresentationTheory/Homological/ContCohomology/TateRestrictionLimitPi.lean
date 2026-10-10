/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateRestriction


/-!
# Part 7: `π`-restriction naturality for `tateProfiniteRes` (deflation-limit regime)

This module provides the **finite-layer naturality lemma** relating the level-`U`
profinite Tate limit projection `tateProfiniteπ` (`Tate.lean`) with the
nonpositive-degree (deflation-limit) profinite restriction `tateProfiniteRes` /
`tateProfiniteResNonpos` (`TateRestriction.lean` /
`TateRestrictionLimitAssembly.lean`).

For a discrete `G`-module `A`, an open subgroup `H ≤ G` (`[CompactSpace H]`), a
degree `i ≤ 0`, and every `U : OpenNormalSubgroup G`,

  `tateProfiniteRes A H i ≫ tateProfiniteπ (res A) i hi (restrictionONS H U)`
    `= tateProfiniteπ A i hi U ≫ (tateProfiniteResNatTrans A H i hi).app U`,

i.e. the `H`-side layer projection of the profinite restriction is the per-layer
Tate restriction `tateLayerRes A H U i hi` (packaged, up to the subsingleton
`eqToHom` object cast identifying `(U : Subgroup G).subgroupOf H` with
`restrictionONS H U`, as the natural-transformation component
`(tateProfiniteResNatTrans A H i hi).app U`) precomposed with the `G`-side
projection `tateProfiniteπ A i hi U`.

## Proof route

`tateProfiniteResNonpos` is `eqToHom ≫ limMap (tateProfiniteResNatTrans A H i hi)
≫ (tateProfiniteReindexLimIso A H i hi).hom ≫ eqToHom`, and `tateProfiniteπ A i hi U`
is (up to `eqToHom`) `limit.π (tateProfiniteDiagram A i hi) U`. The two `eqToHom`
casts at the `H`-side meeting point cancel; `tateProfiniteReindexLimIso`
(`= Functor.Initial.limitIso (restrictionIndexFunctorLim H) _`) commutes with the
projection at `restrictionONS H U = (restrictionIndexFunctorLim H).obj U` via
`limit.pre_π`; and `limMap_π` (Mathlib) then exchanges the reindexed projection for
`limit.π (tateProfiniteDiagram A i hi) U ≫ (tateProfiniteResNatTrans A H i hi).app U`.

## Reuse

`tateProfiniteRes` / `tateProfiniteRes_of_nonpos` (`TateRestriction.lean`);
`tateProfiniteResNonpos` / `tateProfiniteResNatTrans` (`TateRestrictionLimitAssembly.lean`);
`tateProfiniteReindexLimIso` / `restrictionIndexFunctorLim` (`HSideLimit.lean`);
`restrictionONS` (`HSideColimit.lean`); `tateProfiniteπ` / `tateProfinite_of_nonpos`
(`Tate.lean`); `Functor.Initial.limitIso` / `limit.pre_π` / `limMap_π` (Mathlib).
Nothing is redefined here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G) [CompactSpace H]

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- **`π`-restriction naturality, deflation-limit regime** (`i ≤ 0`).  The
level-`U` layer projection of the profinite Tate restriction is the per-layer
Tate restriction (packaged as the natural-transformation component
`(tateProfiniteResNatTrans A H i hi).app U`, i.e. `tateLayerRes A H U i hi`
followed by the subsingleton `eqToHom` object cast) precomposed with the `G`-side
projection `tateProfiniteπ A i hi U`.  This is the finite-layer compatibility
consumed by `profinite-cup-8-2` for the negative Tate factor `A`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) / prop:profinite-cup-compat (iii)
--   (π-restriction naturality of `tateProfiniteRes`, deflation-limit regime i ≤ 0)
theorem tateProfiniteRes_comp_tateProfiniteπ (i : ℤ) (hi : i ≤ 0)
    (U : OpenNormalSubgroup G) :
    tateProfiniteRes A H i
        ≫ tateProfiniteπ (Rep.res H.subtype A) i hi (restrictionONS H U)
      = tateProfiniteπ A i hi U ≫ (tateProfiniteResNatTrans A H i hi).app U := by
  -- Projection compatibility of the `H`-side reindexing iso at `restrictionONS H U`
  -- (`= (restrictionIndexFunctorLim H).obj U`); this is `limit.pre_π`.
  have hinv : (tateProfiniteReindexLimIso A H i hi).inv
        ≫ limit.π (restrictionIndexFunctorLim H
            ⋙ tateProfiniteDiagram (Rep.res H.subtype A) i hi) U
      = limit.π (tateProfiniteDiagram (Rep.res H.subtype A) i hi) (restrictionONS H U) := by
    rw [tateProfiniteReindexLimIso, Functor.Initial.limitIso_inv]
    exact limit.pre_π (tateProfiniteDiagram (Rep.res H.subtype A) i hi)
      (restrictionIndexFunctorLim H) U
  have hπ : (tateProfiniteReindexLimIso A H i hi).hom
        ≫ limit.π (tateProfiniteDiagram (Rep.res H.subtype A) i hi) (restrictionONS H U)
      = limit.π (restrictionIndexFunctorLim H
          ⋙ tateProfiniteDiagram (Rep.res H.subtype A) i hi) U := by
    have key := (tateProfiniteReindexLimIso A H i hi).hom_inv_id_assoc
      (limit.π (restrictionIndexFunctorLim H
        ⋙ tateProfiniteDiagram (Rep.res H.subtype A) i hi) U)
    rw [hinv] at key
    exact key
  rw [tateProfiniteRes_of_nonpos A H i hi]
  simp only [tateProfiniteResNonpos, tateProfiniteπ, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  rw [hπ, limMap_π]

end ContinuousCohomology
