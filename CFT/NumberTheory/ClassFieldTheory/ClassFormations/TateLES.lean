/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESDefs

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNorms

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedDeflationTransition

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityNormImage

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityNegOneCompatSquare

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityEpiFibreSystem

public import CFT.RepresentationTheory.Homological.ContCohomology.Tate


/-!
# Part 9: the flexibility lemma (`\label{cf:flexibility}`)

This module states the **flexibility lemma** of the class-formations chapter
(blueprint `\label{cf:flexibility}`, blueprint.tex ~7353): for a level-compact
`G`-module `A` equipped with a system of closed `G`-submodules
`A(U) ⊆ A^U` satisfying `N_U A ⊆ A(U)` and `Norm_{U/V}(A(V)) ⊆ A(U)` for
`V ⊆ U` (the data bundled in `FlexibleFamily A`), and for `i ≤ -1`, the profinite
Tate cohomology `Θⁱ(G, A)` is isomorphic to the flexibility limit
`varprojlim_U Θⁱ(G/U, A(U))`.

The submodule-system hypotheses (`invt`, `normImage_le`, `transition_le`) of the
blueprint are carried exactly by the `FlexibleFamily A` structure; the
level-compactness hypothesis on `A` is carried by `IsLevelCompact A`.

The proof splits `i ≤ -1` into `i = -1` and `i ≤ -2` and inverts the comparison map
`FlexibleFamily.flexibilityComparison`, an isomorphism in each case.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  {A : Rep k G}

/-- **The flexibility lemma** (blueprint `\label{cf:flexibility}`, Lemma
"Flexibility", blueprint.tex ~7353): for a level-compact `G`-module `A`, a
`FlexibleFamily A` (a system of closed `G`-submodules `A(U) ⊆ A^U` with
`N_U A ⊆ A(U)` and `Norm_{U/V}(A(V)) ⊆ A(U)` for `V ⊆ U`), and for `i ≤ -1`, the
profinite Tate cohomology `Θⁱ(G, A)` is isomorphic to the flexibility limit
`varprojlim_U Θⁱ(G/U, A(U))`. -/
-- blueprint.tex cf:flexibility (Lemma, Flexibility)
noncomputable def flexibility (hlc : IsLevelCompact A) (F : FlexibleFamily A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {i : ℤ} (hi : i ≤ -1) :
    tateProfinite A i ≅ F.flexibilityLimit i hi :=
  -- `hi : i ≤ -1` splits into `i = -1` and `i < -1` (i.e. `i ≤ -2`); the
  -- comparison map `A(U) ⊆ A^U` on Tate limits is an iso in each case, so its
  -- inverse gives `Θⁱ(G,A) ≅ varprojlim_U Θⁱ(G/U, A(U))`.
  haveI : IsIso (F.flexibilityComparison i hi) := by
    rcases eq_or_lt_of_le hi with h | h
    · subst h; exact F.flexibilityComparison_isIso_negOne hlc hcl hi
    · exact F.flexibilityComparison_isIso_le_negTwo hlc hcl hi (by omega)
  (asIso (F.flexibilityComparison i hi)).symm

/-- The inverse of the flexibility isomorphism is the flexibility comparison
morphism `A(U) ⊆ A^U` on the Tate limits.  (`flexibility` is defined as
`(asIso (F.flexibilityComparison i hi)).symm`, whose `.inv` is the comparison.) -/
-- blueprint.tex cf:flexibility (flexibility iso inverse = comparison map)
theorem flexibility_inv {A : Rep k G} (hlc : IsLevelCompact A) (F : FlexibleFamily A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {i : ℤ} (hi : i ≤ -1) :
    (flexibility hlc F hcl hi).inv = F.flexibilityComparison i hi :=
  rfl

end ClassFieldTheory
