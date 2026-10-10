/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESStatement

public import CFT.RepresentationTheory.Homological.ContCohomology.TatePositiveExact


/-!
# Positive-range middle-node exactness of the level-compact Tate LES (`n ≥ 1`)

This module proves the **δ-independent** deliverable (b1⁺) of the unbounded
two-sided level-compact Tate LES, blueprint `\label{cf:tate-les-lc}`(ii): for a
short exact sequence `0 → A' →ⁱ A →ʲ A''` of level-compact `G`-modules and every
degree `n ≥ 1`, the middle node

```
Θⁿ(G,A') → Θⁿ(G,A) → Θⁿ(G,A'')
```

is exact.  It does **not** need the unbounded connecting family `δ` (that is the
δ-dependent b2/b3 work) — the middle-node three-term complex `tateLESComplexA`
is entirely built from the coefficient maps `tateLESMapι = tateProfiniteMap i`,
`tateLESMapj = tateProfiniteMap j` (`TateLESDefs.lean`).

## Route (glue over the finiteness-free continuous-cochain LES)

For `n ≥ 1` the profinite Tate object is the *continuous* cohomology of the
discrete module, and its long exact sequence at the middle node is exact directly
from the short exactness of continuous-cochain complexes — with **no finiteness**
on the modules.  This is exactly
`ContinuousCohomology.tateProfiniteLES_exact₂_pos_general`
(`profinite-cohom:tate-les`, task `…-2-1-1`), whose only inputs are a short exact
sequence `S : ShortComplex (Rep k G)` and `IsDiscrete` on the three terms.

The discreteness data is supplied for free by the blueprint definition of a
level-compact module: a level-compact `G`-module is *discrete*
(`cf:level-compact`), encoded as the `IsLevelCompact.discrete` field with accessor
`IsLevelCompact.isDiscrete` (task `…-2-1-2` /  `class-formations-lc-isdiscrete`).
So `hA'.isDiscrete`, `hA.isDiscrete`, `hA''.isDiscrete` are the discreteness
inputs; no separate `IsDiscrete` hypothesis is needed.

The `ShortComplex` produced by `tateProfiniteLES_exact₂_pos_general` is *defeq* to
`tateLESComplexA i j hij n` (its maps are `tateProfiniteMap` of `S.f = i`,
`S.g = j`, and the composite-zero certificate is a proof-irrelevant `Prop`
field), so the exactness transports directly.

### Coefficient-ring topology

The continuous-cochain bridge treats the coefficient module as a topological
`k`-module and therefore requires `[TopologicalSpace k] [DiscreteTopology k]`
(as do the existing cf modules `InvMap.lean`, `InflationIsoTrivialLayer.lean`).
This is a technical instance, not a mathematical restriction — the blueprint's
coefficient ring is discrete (over `ℤ`), and the exactness *conclusion* does not
mention the topology of `k`.  A downstream assembly of the full unbounded LES
(`tateLES_twoSided_unbounded`, `…-4-1-1`) will need to make the same instances
available in its positive range.

-- blueprint.tex cf:tate-les-lc (Prop. (ii), b1⁺: exactness at Θⁿ(G,A), n ≥ 1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

variable {A' A A'' : Rep k G} (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
  (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')

include hA' hA hA'' in
/-- **Level-compact Tate LES, exactness at `Θⁿ(G,A)` for `n ≥ 1`** (blueprint
`\label{cf:tate-les-lc}`(ii), the δ-independent middle-node deliverable b1⁺).

For a short exact sequence `0 → A' →ⁱ A →ʲ A''` of level-compact (hence discrete,
`cf:level-compact`) `G`-modules and every `n ≥ 1`, the three-term sequence
`Θⁿ(G,A') → Θⁿ(G,A) → Θⁿ(G,A'')` is exact.

Proved by transporting the finiteness-free continuous-cochain middle exactness
`tateProfiniteLES_exact₂_pos_general` (which needs only `ShortExact` +
`IsDiscrete` on the terms) across the defeq identification of its short complex
with `tateLESComplexA`; discreteness is `hA'.isDiscrete`, `hA.isDiscrete`,
`hA''.isDiscrete`. -/
-- blueprint.tex cf:tate-les-lc (Prop. (ii), b1⁺): exactness at Θⁿ(A), n ≥ 1
theorem tateLES_exact_at_A_pos
    (hSE : (ShortComplex.mk i j hij).ShortExact) (n : ℤ) (hn : 1 ≤ n) :
    (tateLESComplexA i j hij n).Exact :=
  tateProfiniteLES_exact₂_pos_general (ShortComplex.mk i j hij) hSE
    hA'.isDiscrete hA.isDiscrete hA''.isDiscrete n hn

end ClassFieldTheory
