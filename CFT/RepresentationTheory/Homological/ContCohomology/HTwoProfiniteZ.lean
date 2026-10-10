/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Tate


/-!
# The continuous profinite cohomology group `H²(G, ℤ)` and its discrete topology

This small base module isolates the two definitions
`ContinuousCohomology.hTwoProfiniteZ` and `hTwoProfiniteZTopology` used by the
profinite clause of `foundations:H-2-ab`. They live here (rather than in
`HMinusTwoAbelianization.lean`) so that the downstream Pontryagin
colimit→limit machinery (`PontryaginColimitLimit.lean`,
`LayerPontryaginDualNatural.lean`), which needs only these *statements*, can be
imported *back* into `HMinusTwoAbelianization.lean` to assemble the final
isomorphism without an import cycle.
-/

@[expose] public section

open Rep

namespace ContinuousCohomology

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The continuous profinite cohomology group `H²(G, ℤ)` (i.e. `Ĥ²`, the positive
degree Tate group), packaged as a standalone definition so downstream instance
search does not unfold the underlying inflation colimit of `tateProfinite`. It is a transparent
alias, hence `@[implicit_reducible]`: proofs may see through it at `.implicit` transparency while
instance search (at `.instances`) still does not. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), profinite `H²(G, ℤ)`
@[implicit_reducible]
noncomputable def hTwoProfiniteZ : ModuleCat.{0} ℤ :=
  tateProfinite (Rep.trivial ℤ G ℤ) 2

/-- The discrete topology on the positive-degree profinite Tate group `H²(G, ℤ)`
(`profinite-cohom:topology`(i)), consumed from `tateProfinitePosTopology`. -/
@[instance_reducible]
noncomputable def hTwoProfiniteZTopology : TopologicalSpace ↥(hTwoProfiniteZ G) :=
  tateProfinitePosTopology (A := Rep.trivial ℤ G ℤ) (i := 2) (by norm_num)

end ContinuousCohomology
