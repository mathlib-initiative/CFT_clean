/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateRestrictionColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.TateRestrictionLimitAssembly


/-!
# Part 7: the total profinite restriction morphism `tateProfiniteRes` (all `i`)

This module combines the two regime-specific profinite restriction morphisms into
a single, degree-uniform declaration, faithful to clause (b) of
`blueprint.tex \label{profinite-cohom:functor-limit}` and the res clause of
`prop:profinite-cup-compat` (iii).

* `i > 0` (colimit regime): `tateProfiniteResPos A H i hi`
  (`TateRestrictionColimit.lean`, `profinite-cohom-18-1`);
* `i ≤ 0` (deflation-limit regime): `tateProfiniteResNonpos A H i hi`
  (`TateRestrictionLimitAssembly.lean`, `profinite-cohom-18-2-3`).

The assembly uses the same `if hi : i ≤ 0 then … else …` case split as
`tateProfiniteMap` (`TateFunctor.lean`), together with the two branch
characterisation lemmas `tateProfiniteRes_of_nonpos` / `tateProfiniteRes_of_pos`
mirroring `tateProfiniteMap_of_nonpos` / `tateProfiniteMap_of_pos`.

## Main definitions

* `ContinuousCohomology.tateProfiniteRes A H i` — the profinite restriction
  `tateProfinite A i ⟶ tateProfinite (Rep.res H.subtype A) i` for all `i : ℤ`.

## Reuse

`tateProfiniteResPos` (`TateRestrictionColimit.lean`),
`tateProfiniteResNonpos` (`TateRestrictionLimitAssembly.lean`). No layer-level,
reindexing, deflation or transition pieces are redefined here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G) [CompactSpace H]

/-- **The profinite restriction morphism** `res^G_H : Ĥⁱ(G, A) ⟶ Ĥⁱ(H, res A)`
on the profinite Tate object, uniform in the degree `i : ℤ`, for an open (hence
closed, hence compact `[CompactSpace H]`) subgroup `H ≤ G` of a profinite group
`G`.

Assembled by the same `i ≤ 0` case split as `tateProfiniteMap`
(`TateFunctor.lean`):

* `i ≤ 0`: the deflation-limit-regime restriction `tateProfiniteResNonpos`;
* `i > 0`: the colimit-regime restriction `tateProfiniteResPos`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) / prop:profinite-cup-compat (iii)
--   (total profinite restriction on `tateProfinite`, all `i`)
noncomputable def tateProfiniteRes (i : ℤ) :
    tateProfinite A i ⟶ tateProfinite (Rep.res H.subtype A) i :=
  if hi : i ≤ 0 then
    tateProfiniteResNonpos A H i hi
  else
    tateProfiniteResPos A H i hi

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- Branch characterisation of `tateProfiniteRes` in the deflation-limit regime
(`i ≤ 0`): it agrees with `tateProfiniteResNonpos`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (i ≤ 0 branch)
theorem tateProfiniteRes_of_nonpos (i : ℤ) (hi : i ≤ 0) :
    tateProfiniteRes A H i = tateProfiniteResNonpos A H i hi := by
  rw [tateProfiniteRes]
  simp only [hi, ↓reduceDIte]

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- Branch characterisation of `tateProfiniteRes` in the colimit regime
(`i > 0`): it agrees with `tateProfiniteResPos`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (i > 0 branch)
theorem tateProfiniteRes_of_pos (i : ℤ) (hi : ¬ i ≤ 0) :
    tateProfiniteRes A H i = tateProfiniteResPos A H i hi := by
  rw [tateProfiniteRes]
  simp only [hi, ↓reduceDIte]

end ContinuousCohomology
