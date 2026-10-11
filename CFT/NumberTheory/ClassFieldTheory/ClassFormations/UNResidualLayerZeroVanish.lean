/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNResidualLayerZeroNormSurj


/-!
# Part 9: RETIRED — the refuted per-`V` residual `Θ⁰` vanishing

## Statement-discrepancy retirement (task `dual-abstract-htate-flexibility-reroute-1-1-2-1-3-1`)

This module previously carried two **per-`V` degree-`0` Tate vanishing** theorems

* `isZero_tateCohomology_unResidualRepFaithful_kernel_zero` :
  `IsZero (tateCohomology (unResidualRepFaithful (kernel j) A A'' (kernel.ι j) j V) 0)`
* `isZero_tateCohomology_unResidualRep_zero` :
  `IsZero (tateCohomology (unResidualRep A A'' j V) 0)`

both asserting `Θ⁰(G/V, A'(V)) = 0` under `(hlcA, hj, hsurj : UNSurjHyp,
hdiv : LayerUniversalNormsDivisible)`.  **These `IsZero` claims are FALSE** and have
been retired.

**Refutation.**  For finite `G = ℤ/2`, `A = ℝ/ℤ` (the circle) with `ρ(s) = neg`,
`A'' = 0`, `j = 0`, `V = ⊥`, all hypotheses hold yet
`Θ⁰(ℤ/2, ℝ/ℤ_{-1}) = ℤ/2 ≠ 0`.  See the full field-by-field verification in the
header of `UNResidualLayerZeroNormSurj.lean` and the task notes.  An `IsZero`
statement cannot be salvaged by adding a hypothesis (it is unconditional), and no
source-faithful hypothesis makes an arbitrary per-`V` `Θ⁰(G/V, A'(V))` vanish —
the blueprint never proves a per-`V` vanishing.  The genuine blueprint content
(`cf:universal-norms-lc`) is the **whole-group König norm-surjectivity**, captured
faithfully and sorry-free by
`normSurjOnInvariants_unResidualSub_kernel_of_universalNorms`
(`UNResidualLayerZeroNormSurj.lean`), `exists_layerUniversalNorms_preimage`
(`LayerUniversalNormsSurj.lean`), and `universalNorms_map_surjective_unSurjHyp`
(`UNMapSurjective.lean`).

The downstream norm-cycle-lift supply that previously consumed these `IsZero`
theorems (`normSurjOnInvariants_unResidual_of_unSurjHyp`,
`RestrictedNormCycleLiftSurj.lean`) is likewise retired; the re-architecture of the
`factor''`/`normcyclelift` chain onto the whole-group `Θ⁰` endpoint is filed as a
follow-up task.

This file is intentionally left with no declarations (retired), retaining only
the import of the faithful core so downstream references resolve.
-/

@[expose] public section

namespace ClassFieldTheory

-- (retired: see the module docstring)

end ClassFieldTheory
