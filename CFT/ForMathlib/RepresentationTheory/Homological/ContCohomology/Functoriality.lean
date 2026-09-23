/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality

/-!
# For Mathlib: congruence for `ContinuousCohomology.map`

Staged for a Mathlib PR (not yet opened; see `TechDebt.md` Part III §C12).  Target:
`Mathlib/RepresentationTheory/Homological/ContCohomology/Functoriality.lean`, after `map`.

The continuous twin of `groupCohomology.map_congr`.  The two coefficient morphisms have the
different types `res φ X ⟶ Y` and `res ψ X ⟶ Y`, but `res` changes only the action, not the
carrier, so their underlying continuous linear maps can be compared directly, without `HEq`.

**Delete this file when the bump containing the PR lands.**
-/

universe u v

namespace ContinuousCohomology

open TopRep

variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep k G} {Y : TopRep k H}

lemma map_congr {φ ψ : H →ₜ* G} {f : res φ X ⟶ Y} {g : res ψ X ⟶ Y} (hφψ : φ = ψ)
    (hfg : f.hom.toContinuousLinearMap = g.hom.toContinuousLinearMap) (n : ℕ) :
    map φ f n = map ψ g n := by
  subst hφψ; congr; ext; simp [hfg]

end ContinuousCohomology
