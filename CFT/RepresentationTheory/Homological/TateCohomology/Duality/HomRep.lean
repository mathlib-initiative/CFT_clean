/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic

/-!
# Duality — the derived coefficient module `Hom_ℤ(A,C)`

This tiny base module isolates the definition of the internal-hom coefficient
module `homRep A C = Homₖ(A,C)` of blueprint `dual:topological-pairing` so that it
can be consumed both by the *finite-layer* topological infrastructure
(`CFT/Duality/FiniteLayerCompact.lean` and the deflation-continuity chain) **and**
by the capstone topological-pairing proposition
(`CFT/Duality/TopologicalPairing.lean`) without an import cycle: the profinite
assembly `CFT/Duality/ProfiniteAssembly.lean` (`dual-3-2-3`) sits *above* the
finite-layer chain yet *below* `TopologicalPairing`, so `homRep` — needed by both
ends — must live at the bottom.
-/

@[expose] public section

open CategoryTheory

namespace TateCohomology

variable {G : Type} [Group G]

/-- The derived coefficient module `Hom_ℤ(A,C)` (blueprint `dual:topological-pairing`),
the internal Hom `Homₖ(A,C)` of `A` and `C` in `Rep ℤ G`: the discrete `G`-module
with underlying group `A →ₗ[ℤ] C` and action `g · f = C.ρ g ∘ f ∘ A.ρ g⁻¹`. This
is Mathlib's `Rep.ihom` applied to `A` and `C`; reused, not redefined. -/
-- blueprint.tex dual:topological-pairing (the coefficient module `Hom(A,C)`)
@[reducible] noncomputable def homRep (A C : Rep ℤ G) : Rep ℤ G := (Rep.ihom A).obj C

end TateCohomology
