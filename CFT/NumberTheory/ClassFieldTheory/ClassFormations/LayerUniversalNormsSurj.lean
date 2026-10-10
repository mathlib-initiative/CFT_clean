/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNMapSurjective


/-!
# Part 9: cofinal König below `V` — every universal norm has a `V`-layer-universal preimage

This module carries **STEP B of the residual `Θ⁰` assembly**
(`dual-abstract-htate-flexibility-reroute-1-1-2-1-2`): for a level-compact
`A' : Rep k G` and any open normal `V ⊴ G`, every whole-group universal norm
`y ∈ N_G A' = universalNorms A'` is realised as the ambient `N_{G/V}`-value of a
*`V`-layer universal norm* `w ∈ N_V A' = layerUniversalNorms A' V`.

## Why `layerUniversalNorms`, not merely `range (layerNorm)`

The consumer (`layerUniversalNorms_le_unResidualSub`,
`UNFlexibleFamilyResidual.lean`) needs `w` to be a *`V`-universal* norm — an
`N_{V/W}`-norm from `C^W` for **every** open normal `W ≤ V` — so that the
preimage lands in the residual layer.  It is **not** enough to observe
`universalNorms A' ⊆ normImage A' V` (which would only give a plain
`w ∈ range (layerNorm A' V)`).

## The genuine König substance is already in the library

The cofiltered-nonempty-limit gluing that produces the coherent thread below `V`
is `exists_layerUniversalNorms_layerNorm_eq` (`UNMapSurjective.lean`), itself
resting on `universalNorms_limit_surjective` (`UNSurjective.lean`, the compact
cofiltered-limit lemma `nonempty_sections_of_compact_t2_cofiltered_system`).
That lemma is stated for an arbitrary level-compact module and depends only on
`[CompactSpace G]` (no `[TotallyDisconnectedSpace G]`), so it applies verbatim in
the assembly's hypothesis environment (the whole-group kernel `A' = kernel j`,
which carries `IsLevelCompact` via `kerLevelCompact`).

We therefore record STEP B as the named, `TotallyDisconnectedSpace`-free handle
`exists_layerUniversalNorms_preimage` that the assembly task
(`dual-abstract-htate-flexibility-reroute-1-1-2-1`) consumes, obtained by reuse
of `exists_layerUniversalNorms_layerNorm_eq`.

## Reuse

`exists_layerUniversalNorms_layerNorm_eq` (`UNMapSurjective.lean`),
`layerUniversalNorms`, `layerNorm`, `universalNorms`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- **STEP B: cofinal König below `V`.**  For a level-compact `A' : Rep k G` and
any open normal `V ⊴ G`, every whole-group universal norm `y ∈ universalNorms A'`
is the ambient `N_{G/V}`-value of a `V`-layer *universal* norm
`w ∈ layerUniversalNorms A' V`.

This is the residual-assembly-facing shape (`A' = kernel j`, `V` the layer) of the
already-proven `exists_layerUniversalNorms_layerNorm_eq`; the genuine König
gluing (`universalNorms_limit_surjective`, the compact cofiltered-limit lemma)
lives there.  Requires only `[CompactSpace G]` (no total disconnectedness), so it
is directly consumable in the assembly's hypothesis environment. -/
-- blueprint.tex cf:universal-norms / cf:universal-norms-lean
--   (every `N_G A'` is layerwise a `V`-universal norm; STEP B of the residual Θ⁰ assembly)
theorem exists_layerUniversalNorms_preimage {A' : Rep.{u} k G}
    (hlc : IsLevelCompact A') (V : OpenNormalSubgroup G)
    {y : A'} (hy : y ∈ universalNorms A') :
    ∃ w : Rep.quotientToInvariants A' V.toSubgroup, w ∈ layerUniversalNorms A' V ∧
      ((layerNorm A' V w : Rep.quotientToInvariants A' V.toSubgroup) : A') = y :=
  exists_layerUniversalNorms_layerNorm_eq hlc hy V

end ClassFieldTheory
