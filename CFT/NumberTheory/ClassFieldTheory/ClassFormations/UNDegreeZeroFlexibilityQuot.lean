/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNDegreeZeroFlexibilityCompare

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteZeroIsoQuot


/-!
# The UN degree-`0` flexibility target identification (DELETED as FALSE)

Task `class-formations-2-flexfamily-hyp-3-3-4-1-3-1-3`.  This module formerly
assembled the degree-`0` universal-norm identification of the `\UN`-flexible-family
limit (`flexTateZeroLimitLinearComparison`, `flexibilityLimitZeroIsoQuot`) and the
degree-`0` flexibility target identification (`flexibilityZero`).

**These were DELETED as FALSE** (task
`class-formations-2-1-3-1-5-1-1-4-1-2-1-1-2-3-2-4-3-2`): the chain rested on
`UNFlexibleFamily.flexTateZeroResidualQuotEquiv`
(`UNDegreeZeroFlexibilityCompare.lean`), which was proven FALSE by a rigorous
`ℤ_p` counterexample (`residualInvariantsLimit` is forced to `0` while
`A^G/N_G A ≠ 0`).  The degree-`0` target identification of `tateProfinite A' 0`
used by `TateLESBoundaryZero.tateδZero` was re-derived instead via the sorry-free
snake δ⁻¹ (`tateδZeroSnake`, `TateLESBoundaryZeroSnake.lean`), whose target side
uses `tateProfiniteZeroIsoQuot` directly with no deg-`0` flexibility-limit step.

The module is retained (empty) only to preserve import stability; its declarations
are gone.

-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:tate-les-lc
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology
open Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

namespace UNFlexibleFamily

variable {A : Rep k G} (F : UNFlexibleFamily A)

end UNFlexibleFamily

end ClassFieldTheory
