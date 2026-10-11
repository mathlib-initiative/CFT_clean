/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Compactness.Compact

/-!
# Discreteness of `C(X, Y)` for compact `X` and discrete `Y`

If `X` is a compact topological space and `Y` carries the discrete topology,
then the compact-open topology on the space `C(X, Y)` of continuous maps is
itself discrete.

This is a reusable helper for the colimit description of profinite-group
cohomology: continuous cochains valued in a discrete module factor through the
finite quotients precisely because the relevant mapping spaces are discrete.

## Strategy

A continuous map `f : X → Y` into a discrete `Y` has compact range (as the
continuous image of the compact space `X`), hence *finite* range. Each fibre
`f ⁻¹' {y}` is compact (it is closed in the compact space `X`, being the
preimage of the clopen singleton `{y}`), and `{y}` is open in `Y`. Therefore
each subbasis set `{g : C(X, Y) | MapsTo g (f ⁻¹' {y}) {y}}` is open in the
compact-open topology, and the finite intersection over `y ∈ range f` is again
open. That intersection is exactly the singleton `{f}`: a continuous map `g`
agrees with `f` at every point iff it maps each fibre `f ⁻¹' {y}` into `{y}`.
Since every singleton in `C(X, Y)` is open, the space is discrete.

Cites `blueprint.tex \label{profinite-cohom:colim}`.
-/

@[expose] public section

open Set

namespace ContinuousMap

-- blueprint.tex profinite-cohom:colim (Proposition, colimit description) —
-- reusable helper: `C(X, Y)` is discrete for compact `X` and discrete `Y`.
instance discreteTopology_continuousMap
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [DiscreteTopology Y] :
    DiscreteTopology C(X, Y) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro f
  -- The range of `f` is a finite subset of `Y`.
  have hrange : (range f).Finite :=
    (isCompact_iff_finite).1 (isCompact_range f.continuous)
  -- Express `{f}` as a finite intersection of compact-open subbasis sets.
  have hset : ({f} : Set C(X, Y)) =
      ⋂ y ∈ range f, {g : C(X, Y) | MapsTo g (f ⁻¹' {y}) {y}} := by
    ext g
    simp only [mem_singleton_iff, mem_iInter, mem_ofPred_eq, mem_range,
      forall_exists_index]
    constructor
    · rintro rfl _ x rfl z hz
      simpa using hz
    · intro h
      ext x
      have := h (f x) x rfl (mem_preimage.2 rfl)
      simpa using this
  rw [hset]
  refine hrange.isOpen_biInter fun y _ => ?_
  -- Each fibre is compact: it is closed in the compact space `X`.
  have hfibre : IsCompact (f ⁻¹' {y}) :=
    (isClosed_singleton.preimage f.continuous).isCompact
  exact isOpen_setOfPred_mapsTo hfibre (isOpen_discrete _)

end ContinuousMap
