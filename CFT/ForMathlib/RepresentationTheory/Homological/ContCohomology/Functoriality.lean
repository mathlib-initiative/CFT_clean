/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality

/-!
# For Mathlib: congruence for `ContinuousCohomology.cochainsMap` / `map`, and the functor

Staged for a Mathlib PR (not yet opened; see `TechDebt.md` Part III §C12).  Target:
`Mathlib/RepresentationTheory/Homological/ContCohomology/Functoriality.lean`, after
`cochainsMap` resp. `map`.

The continuous twins of `groupCohomology.cochainsMap_congr` and `groupCohomology.map_congr`
(`Mathlib/RepresentationTheory/Homological/GroupCohomology/Functoriality.lean:116,146`), which
the continuous file does not have.  The two coefficient morphisms have the different types
`res φ X ⟶ Y` and `res ψ X ⟶ Y`, but `res` changes only the action, not the carrier, so their
underlying continuous linear maps can be compared directly, without `HEq`.

`ContinuousCohomology.functor k G n : TopRep k G ⥤ TopModuleCat k`, the continuous twin of
`groupCohomology.functor` (Mathlib has only the object-level `continuousCohomology n X` and the
map `ContinuousCohomology.map`).

**Delete this file when the bump containing the PR lands.**
-/

universe u v

namespace ContinuousCohomology

open TopRep

variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep k G} {Y : TopRep k H}

/-- Congruence for the cochain map: two group homomorphisms that are equal, with coefficient
morphisms that have the same underlying continuous linear map, induce the same map on
homogeneous cochains.  The continuous twin of `groupCohomology.cochainsMap_congr`. -/
lemma cochainsMap_congr {φ ψ : H →ₜ* G} {f : res φ X ⟶ Y} {g : res ψ X ⟶ Y} (hφψ : φ = ψ)
    (hfg : f.hom.toContinuousLinearMap = g.hom.toContinuousLinearMap) :
    cochainsMap φ f = cochainsMap ψ g := by
  subst hφψ; congr; ext; simp [hfg]

/-- Congruence for the induced map on continuous cohomology.  The continuous twin of
`groupCohomology.map_congr`. -/
lemma map_congr {φ ψ : H →ₜ* G} {f : res φ X ⟶ Y} {g : res ψ X ⟶ Y} (hφψ : φ = ψ)
    (hfg : f.hom.toContinuousLinearMap = g.hom.toContinuousLinearMap) (n : ℕ) :
    map φ f n = map ψ g n := by
  subst hφψ; congr; ext; simp [hfg]

section Functor

open CategoryTheory

variable (k G) in
/-- Degree-`n` continuous cohomology as a functor `TopRep k G ⥤ TopModuleCat k`: on objects
`continuousCohomology n X`, on a coefficient morphism `f : X ⟶ Y` the map
`map (ContinuousMonoidHom.id G) f n`.  The continuous twin of `groupCohomology.functor`; it is
the object-level replacement of the functor-level `continuousCohomology k G n` that Mathlib #41144
dropped (`tasks/sources/CONTCOHOM_TOPREP.md` §2). -/
@[simps]
noncomputable def functor (n : ℕ) : TopRep.{v} k G ⥤ TopModuleCat.{v} k where
  obj X := continuousCohomology n X
  map f := map (ContinuousMonoidHom.id G) f n
  map_id X := map_id X n
  map_comp {X Y Z} f g := by
    dsimp only [map]
    rw [← HomologicalComplex.homologyMap_comp,
      ← cochainsMap_comp (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G) f g]
    rfl

end Functor

end ContinuousCohomology
