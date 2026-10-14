/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityResidualTransitionFunctoriality


/-!
# Meet-based degree-`n` residual-rep homology-carrier fibre set

Set-level (no topology) infrastructure for the degree-`n` (`NeZero n`) König
thread on the residual-rep group-homology carrier `Hₙ(G⧸U, A(U))`, the residual
analogue of `HomologyFibreSet.lean`.  Everything here is `HomologyFibreSet.lean`
transposed from `layerNormTransitionHomology` (over `fixedRep A U.toSubgroup`) to
`flexibilityResidualTransitionHomology F` (over `F.residualRep U`), reusing the
residual functoriality identities
`flexibilityResidualTransitionHomology_self` /
`flexibilityResidualTransitionHomology_comp_apply`
(`FlexibilityResidualTransitionFunctoriality.lean`).

Fix a `FlexibleFamily A` `F`, `U : OpenNormalSubgroup G`, `n ≥ 1`, and a homology
class `x ∈ Hₙ(G⧸U, A(U))` lying in the categorical intersection of the ranges of
the residual transitions `flexibilityResidualTransitionHomology F hVU n`.  For
each `V : OpenNormalSubgroup G` we define the **fibre set**
`residualHomologyFibreSet F x V` as the image, under `N_{V/(V⊓U)}`, of the
preimage `{ w | N_{U/(V⊓U)}(w) = x }`.  The meet `V ⊓ U` is `≤ V` and `≤ U`, so
this pins `x` *without* needing a global underlying value.

We prove:

* `residualHomologyFibreSet_nonempty` — nonempty (from `x` in the range of
  `N_{U/(V⊓U)}`);
* `residualHomologyFibreMap_mem` — for `W ≤ V`, `N_{V/W}` maps
  `residualHomologyFibreSet F x W` into `residualHomologyFibreSet F x V`;
* `residualHomologyFibreSet_eq_preimage` — when `V ≤ U`, `V ⊓ U = V`, so the
  fibre set is the plain pin `{ z | N_{U/V}(z) = x }`.

## Reuse

`flexibilityResidualTransitionHomology`, its functoriality
`flexibilityResidualTransitionHomology_self` /
`flexibilityResidualTransitionHomology_comp_apply`
(`FlexibilityResidualTransitionFunctoriality.lean`), the `SemilatticeInf` on
`OpenNormalSubgroup G`, `LinearMap.range` / `Set.image` / preimage.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {A : Rep k G}

/-- **Meet-based degree-`n` residual-rep homology-carrier fibre set** pinning `x`
(`\label{cf:flexibility}`, degree-`n` König fibre system, `i ≤ -2`).  For
`V : OpenNormalSubgroup G`, the image under the residual transition
`N_{V/(V⊓U)}` of the set of `w ∈ Hₙ(G⧸(V⊓U), A(V⊓U))` whose `N_{U/(V⊓U)}`-image
is `x`.  Pins `x` via the meet `V ⊓ U`, needing no global underlying value.  The
residual analogue of `homologyFibreSet` (`HomologyFibreSet.lean`). -/
-- blueprint.tex cf:flexibility (i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
noncomputable def residualHomologyFibreSet (F : FlexibleFamily A) {U : OpenNormalSubgroup G}
    {n : ℕ} [NeZero n] (x : groupHomology (F.residualRep U) n)
    (V : OpenNormalSubgroup G) :
    Set (groupHomology (F.residualRep V) n) :=
  (flexibilityResidualTransitionHomology F
      (inf_le_left : (V ⊓ U : OpenNormalSubgroup G) ≤ V) n).hom ''
    { w | (flexibilityResidualTransitionHomology F
        (inf_le_right : (V ⊓ U : OpenNormalSubgroup G) ≤ U) n).hom w = x }

omit [TotallyDisconnectedSpace G] in
/-- Membership in `residualHomologyFibreSet`: `z` is the `N_{V/(V⊓U)}`-image of some
`w` whose `N_{U/(V⊓U)}`-image is `x`.  The intended unfolding point of the definition. -/
theorem mem_residualHomologyFibreSet (F : FlexibleFamily A) {U : OpenNormalSubgroup G}
    {n : ℕ} [NeZero n] {x : groupHomology (F.residualRep U) n}
    {V : OpenNormalSubgroup G} {z : groupHomology (F.residualRep V) n} :
    z ∈ residualHomologyFibreSet F x V ↔
      ∃ w, (flexibilityResidualTransitionHomology F
          (inf_le_right : (V ⊓ U : OpenNormalSubgroup G) ≤ U) n).hom w = x ∧
        (flexibilityResidualTransitionHomology F
          (inf_le_left : (V ⊓ U : OpenNormalSubgroup G) ≤ V) n).hom w = z :=
  Iff.rfl

omit [TotallyDisconnectedSpace G] in
/-- The meet-based residual fibre set is **nonempty**: since `x` lies in the
range of `N_{U/(V⊓U)}` (instantiating `hx` at `V ⊓ U ≤ U`), a preimage `w`
exists, and its `N_{V/(V⊓U)}`-image lies in `residualHomologyFibreSet F x V`. -/
-- blueprint.tex cf:flexibility (i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualHomologyFibreSet_nonempty (F : FlexibleFamily A)
    {U : OpenNormalSubgroup G} {n : ℕ} [NeZero n]
    (x : groupHomology (F.residualRep U) n)
    (hx : x ∈ ⨅ (V : OpenNormalSubgroup G) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)),
        LinearMap.range (flexibilityResidualTransitionHomology F hVU n).hom)
    (V : OpenNormalSubgroup G) :
    (residualHomologyFibreSet F x V).Nonempty := by
  have hmem : ∃ w, (flexibilityResidualTransitionHomology F
      (inf_le_right : (V ⊓ U : OpenNormalSubgroup G) ≤ U) n).hom w = x := by
    rw [Submodule.mem_iInf] at hx
    have h1 := hx (V ⊓ U)
    rw [Submodule.mem_iInf] at h1
    exact LinearMap.mem_range.1 (h1 inf_le_right)
  obtain ⟨w, hw⟩ := hmem
  exact Set.nonempty_of_mem ((mem_residualHomologyFibreSet F).2 ⟨w, hw, rfl⟩)

omit [TotallyDisconnectedSpace G] in
/-- **Well-definedness of the transitions on the residual fibre system**
(`\label{cf:flexibility}`).  For `W ≤ V`, the residual transition `N_{V/W}` maps
`residualHomologyFibreSet F x W` into `residualHomologyFibreSet F x V`.  Witness:
for `z = N_{W/(W⊓U)}(w)` with `N_{U/(W⊓U)}(w) = x`, take
`w' = N_{(V⊓U)/(W⊓U)}(w)`; functoriality
(`flexibilityResidualTransitionHomology_comp_apply`) gives
`N_{V/W}(z) = N_{V/(V⊓U)}(w')` and `N_{U/(V⊓U)}(w') = x`. -/
-- blueprint.tex cf:flexibility (i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualHomologyFibreMap_mem (F : FlexibleFamily A)
    {U : OpenNormalSubgroup G} {n : ℕ} [NeZero n]
    {x : groupHomology (F.residualRep U) n}
    {W V : OpenNormalSubgroup G} (hWV : (W : Subgroup G) ≤ (V : Subgroup G))
    {z : groupHomology (F.residualRep W) n}
    (hz : z ∈ residualHomologyFibreSet F x W) :
    (flexibilityResidualTransitionHomology F hWV n).hom z
      ∈ residualHomologyFibreSet F x V := by
  obtain ⟨w, hw, rfl⟩ := (mem_residualHomologyFibreSet F).1 hz
  have hWUVU : (W ⊓ U : OpenNormalSubgroup G) ≤ (V ⊓ U : OpenNormalSubgroup G) :=
    le_inf (le_trans inf_le_left hWV) inf_le_right
  refine (mem_residualHomologyFibreSet F).2
    ⟨(flexibilityResidualTransitionHomology F hWUVU n).hom w, ?_, ?_⟩
  · rw [flexibilityResidualTransitionHomology_comp_apply F hWUVU
      (inf_le_right : (V ⊓ U : OpenNormalSubgroup G) ≤ U)]
    exact hw
  · rw [flexibilityResidualTransitionHomology_comp_apply F hWUVU
        (inf_le_left : (V ⊓ U : OpenNormalSubgroup G) ≤ V),
      flexibilityResidualTransitionHomology_comp_apply F
        (inf_le_left : (W ⊓ U : OpenNormalSubgroup G) ≤ W) hWV]

omit [TotallyDisconnectedSpace G] in
/-- **Reduction to the plain pin for `V ≤ U`** (`\label{cf:flexibility}`).  When
`V ≤ U` we have `V ⊓ U = V`, so `residualHomologyFibreSet F x V` is the ordinary
preimage `{ z | N_{U/V}(z) = x }`.  Used to read off `y_U = x` at the top of the
thread. -/
-- blueprint.tex cf:flexibility (i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualHomologyFibreSet_eq_preimage (F : FlexibleFamily A)
    {U : OpenNormalSubgroup G} {n : ℕ} [NeZero n]
    (x : groupHomology (F.residualRep U) n)
    {V : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    residualHomologyFibreSet F x V
      = { z | (flexibilityResidualTransitionHomology F hVU n).hom z = x } := by
  have key : ∀ (W : OpenNormalSubgroup G)
      (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) (hWU : (W : Subgroup G) ≤ (U : Subgroup G)),
      W = V →
      (flexibilityResidualTransitionHomology F hWV n).hom ''
          { w | (flexibilityResidualTransitionHomology F hWU n).hom w = x }
        = { z | (flexibilityResidualTransitionHomology F hVU n).hom z = x } := by
    intro W hWV hWU hWeq
    subst hWeq
    have hid : flexibilityResidualTransitionHomology F hWV n
        = 𝟙 (groupHomology (F.residualRep W) n) :=
      flexibilityResidualTransitionHomology_self F W n
    rw [hid]
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
    · intro hz
      exact ⟨z, hz, by simp⟩
  exact key (V ⊓ U) inf_le_left inf_le_right (inf_of_le_left hVU)

end ClassFieldTheory
