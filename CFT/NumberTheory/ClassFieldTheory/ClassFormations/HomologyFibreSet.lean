/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerNormTransitionHomologyFunctoriality


/-!
# Meet-based degree-`n` homology-carrier fibre set

Set-level (no topology) infrastructure for the degree-`n` (`NeZero n`) König
thread on the group-homology carrier `Hₙ(G/U, A^U)`
(`exists_layerNormTransitionHomology_thread`, `GeneralDegreeHomologyThread.lean`).

Fix `U : OpenNormalSubgroup G`, `n ≥ 1`, and a homology class
`x ∈ Hₙ(G/U, A^U)` lying in the categorical intersection of the ranges of the
norm-transitions `layerNormTransitionHomology hVU n`.  For each
`V : OpenNormalSubgroup G` we define the **fibre set** `homologyFibreSet x V` as
the image, under `N_{V/(V⊓U)}`, of the preimage
`{ w | N_{U/(V⊓U)}(w) = x }`.  The meet `V ⊓ U` (`OpenNormalSubgroup G` is a
`SemilatticeInf`) is `≤ V` and `≤ U`, so this pins `x` *without* needing a global
underlying value — the deviation from the degree-`(-1)` `unFibreSet`
(`UNFibreSystem.lean`), which uses the underlying norm value `a`.  That is why
the fibre set is factored out into this module.

We prove:

* `homologyFibreSet_nonempty` — the fibre set is nonempty (from `x` being in the
  range of `N_{U/(V⊓U)}`);
* `homologyFibreMap_mem` — for `W ≤ V`, the transition `N_{V/W}` maps
  `homologyFibreSet x W` into `homologyFibreSet x V` (well-definedness of the
  transitions on the fibre system);
* `homologyFibreSet_eq_preimage` — when `V ≤ U`, `V ⊓ U = V`, so the fibre set is
  the plain pin `{ z | N_{U/V}(z) = x }` (used to read off `y_U = x`).

## Reuse

`layerNormTransitionHomology`, its functoriality `layerNormTransitionHomology_self`
/ `layerNormTransitionHomology_comp` (`LayerNormTransitionHomologyFunctoriality.lean`),
the `SemilatticeInf` on `OpenNormalSubgroup G`, `LinearMap.range` / `Set.image` /
preimage.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {A : Rep k G}

omit [TotallyDisconnectedSpace G] in
/-- Application form of `layerNormTransitionHomology_comp`: for a nested chain
`W ≤ V ≤ U` of open normal subgroups, the two homology-carrier norm transitions
compose on elements, `N_{U/V}(N_{V/W}(w)) = N_{U/W}(w)`. -/
-- blueprint.tex cf:flexibility (layerNormTransitionHomology comp, applied form)
theorem layerNormTransitionHomology_comp_apply {W V U : OpenNormalSubgroup G}
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (n : ℕ) [NeZero n]
    (w : groupHomology (Rep.quotientToInvariants A W.toSubgroup) n) :
    (layerNormTransitionHomology (A := A) hVU n).hom
        ((layerNormTransitionHomology (A := A) hWV n).hom w)
      = (layerNormTransitionHomology (A := A) (hWV.trans hVU) n).hom w := by
  have h := layerNormTransitionHomology_comp (A := A) hWV hVU n
  have := congrArg (fun m => (ModuleCat.Hom.hom m) w) h
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using this

/-- **Meet-based degree-`n` homology-carrier fibre set** pinning `x`
(`\label{cf:flexibility}`, degree-`n` König fibre system, `i ≤ -2`).  For
`V : OpenNormalSubgroup G`, the image under the norm transition `N_{V/(V⊓U)}` of
the set of `w ∈ Hₙ(G/(V⊓U), A^{V⊓U})` whose `N_{U/(V⊓U)}`-image is `x`.  Pins `x`
via the meet `V ⊓ U`, needing no global underlying value (the deviation from
`unFibreSet` in `UNFibreSystem.lean`). -/
-- blueprint.tex cf:flexibility (meet-based homology fibre set, degree-n)
noncomputable def homologyFibreSet {U : OpenNormalSubgroup G} {n : ℕ} [NeZero n]
    (x : groupHomology (Rep.quotientToInvariants A U.toSubgroup) n)
    (V : OpenNormalSubgroup G) :
    Set (groupHomology (Rep.quotientToInvariants A V.toSubgroup) n) :=
  (layerNormTransitionHomology (A := A) (inf_le_left : (V ⊓ U : OpenNormalSubgroup G) ≤ V) n).hom ''
    { w | (layerNormTransitionHomology (A := A)
        (inf_le_right : (V ⊓ U : OpenNormalSubgroup G) ≤ U) n).hom w = x }

omit [TotallyDisconnectedSpace G] in
/-- Membership in the meet-based fibre set (the unfolding point of `homologyFibreSet`). -/
theorem mem_homologyFibreSet {U : OpenNormalSubgroup G} {n : ℕ} [NeZero n]
    {x : groupHomology (Rep.quotientToInvariants A U.toSubgroup) n}
    {V : OpenNormalSubgroup G} {z : groupHomology (Rep.quotientToInvariants A V.toSubgroup) n} :
    z ∈ homologyFibreSet (A := A) x V ↔
      ∃ w, (layerNormTransitionHomology (A := A)
          (inf_le_right : (V ⊓ U : OpenNormalSubgroup G) ≤ U) n).hom w = x ∧
        (layerNormTransitionHomology (A := A)
          (inf_le_left : (V ⊓ U : OpenNormalSubgroup G) ≤ V) n).hom w = z :=
  Iff.rfl

omit [TotallyDisconnectedSpace G] in
/-- The meet-based fibre set is **nonempty**: since `x` lies in the range of
`N_{U/(V⊓U)}` (instantiating `hx` at `V ⊓ U ≤ U`), a preimage `w` exists, and its
`N_{V/(V⊓U)}`-image lies in `homologyFibreSet x V`. -/
-- blueprint.tex cf:flexibility (meet-based homology fibre set nonempty)
theorem homologyFibreSet_nonempty {U : OpenNormalSubgroup G} {n : ℕ} [NeZero n]
    (x : groupHomology (Rep.quotientToInvariants A U.toSubgroup) n)
    (hx : x ∈ ⨅ (V : OpenNormalSubgroup G) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)),
        LinearMap.range (layerNormTransitionHomology (A := A) hVU n).hom)
    (V : OpenNormalSubgroup G) :
    (homologyFibreSet (A := A) x V).Nonempty := by
  have hmem : x ∈ LinearMap.range (layerNormTransitionHomology (A := A)
      (inf_le_right : (V ⊓ U : OpenNormalSubgroup G) ≤ U) n).hom := by
    rw [Submodule.mem_iInf] at hx
    have h1 := hx (V ⊓ U)
    rw [Submodule.mem_iInf] at h1
    exact h1 inf_le_right
  obtain ⟨w, hw⟩ := hmem
  exact ⟨_, mem_homologyFibreSet.mpr ⟨w, hw, rfl⟩⟩

omit [TotallyDisconnectedSpace G] in
/-- **Well-definedness of the transitions on the fibre system**
(`\label{cf:flexibility}`).  For `W ≤ V`, the norm transition `N_{V/W}` maps
`homologyFibreSet x W` into `homologyFibreSet x V`.  Witness: for
`z = N_{W/(W⊓U)}(w)` with `N_{U/(W⊓U)}(w) = x`, take
`w' = N_{(V⊓U)/(W⊓U)}(w)` (using `W⊓U ≤ V⊓U`); functoriality
(`layerNormTransitionHomology_comp`) gives `N_{V/W}(z) = N_{V/(V⊓U)}(w')` and
`N_{U/(V⊓U)}(w') = x`. -/
-- blueprint.tex cf:flexibility (meet-based homology fibre transition well defined)
theorem homologyFibreMap_mem {U : OpenNormalSubgroup G} {n : ℕ} [NeZero n]
    {x : groupHomology (Rep.quotientToInvariants A U.toSubgroup) n}
    {W V : OpenNormalSubgroup G} (hWV : (W : Subgroup G) ≤ (V : Subgroup G))
    {z : groupHomology (Rep.quotientToInvariants A W.toSubgroup) n}
    (hz : z ∈ homologyFibreSet (A := A) x W) :
    (layerNormTransitionHomology (A := A) hWV n).hom z ∈ homologyFibreSet (A := A) x V := by
  obtain ⟨w, hw, rfl⟩ := mem_homologyFibreSet.mp hz
  -- `w : Hₙ(G/(W⊓U), A^{W⊓U})`, `hw : N_{U/(W⊓U)}(w) = x`,
  -- and the transported point is `N_{W/(W⊓U)}(w)`.
  have hWUVU : (W ⊓ U : OpenNormalSubgroup G) ≤ (V ⊓ U : OpenNormalSubgroup G) :=
    le_inf (le_trans inf_le_left hWV) inf_le_right
  refine mem_homologyFibreSet.mpr ⟨(layerNormTransitionHomology (A := A) hWUVU n).hom w, ?_, ?_⟩
  · -- `N_{U/(V⊓U)}(w') = N_{U/(W⊓U)}(w) = x`
    rw [layerNormTransitionHomology_comp_apply hWUVU
      (inf_le_right : (V ⊓ U : OpenNormalSubgroup G) ≤ U)]
    exact hw
  · -- `N_{V/(V⊓U)}(w') = N_{W⊓U → V}(w) = N_{V/W}(N_{W/(W⊓U)}(w))`
    rw [layerNormTransitionHomology_comp_apply hWUVU
        (inf_le_left : (V ⊓ U : OpenNormalSubgroup G) ≤ V),
      layerNormTransitionHomology_comp_apply
        (inf_le_left : (W ⊓ U : OpenNormalSubgroup G) ≤ W) hWV]

omit [TotallyDisconnectedSpace G] in
/-- **Reduction to the plain pin for `V ≤ U`** (`\label{cf:flexibility}`).  When
`V ≤ U` we have `V ⊓ U = V`, so `homologyFibreSet x V` is the ordinary preimage
`{ z | N_{U/V}(z) = x }`.  Used to read off `y_U = x` at the top of the thread. -/
-- blueprint.tex cf:flexibility (meet-based homology fibre = plain pin for V ≤ U)
theorem homologyFibreSet_eq_preimage {U : OpenNormalSubgroup G} {n : ℕ} [NeZero n]
    (x : groupHomology (Rep.quotientToInvariants A U.toSubgroup) n)
    {V : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    homologyFibreSet (A := A) x V
      = { z | (layerNormTransitionHomology (A := A) hVU n).hom z = x } := by
  -- Generalise the meet `V ⊓ U` to an abstract `W` with `W = V`, then `subst`.
  have key : ∀ (W : OpenNormalSubgroup G)
      (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) (hWU : (W : Subgroup G) ≤ (U : Subgroup G)),
      W = V →
      (layerNormTransitionHomology (A := A) hWV n).hom ''
          { w | (layerNormTransitionHomology (A := A) hWU n).hom w = x }
        = { z | (layerNormTransitionHomology (A := A) hVU n).hom z = x } := by
    intro W hWV hWU hWeq
    subst hWeq
    have hid : layerNormTransitionHomology (A := A) hWV n
        = 𝟙 (groupHomology (Rep.quotientToInvariants A W.toSubgroup) n) :=
      layerNormTransitionHomology_self n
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
