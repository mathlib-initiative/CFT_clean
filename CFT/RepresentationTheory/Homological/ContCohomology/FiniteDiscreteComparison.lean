/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousCochain

public import CFT.RepresentationTheory.Homological.ContCohomology.ColimitBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.DiscreteContinuousComparison


/-!
# Part 7: finite-group comparison — continuous vs. abstract cohomology

For an **infinite** profinite group the continuous cohomology `Hⁿ_cont(G, A)`
(homology of the *continuous* cochain complex `contCochainComplex A`, and the
apex of Mathlib's `continuousCohomology n` on `discreteModel A`) genuinely
differs from the abstract discrete-group `groupCohomology A n`
(`groupCohomology`); the documented counterexample lives in
`CFT/ProfiniteCohomology/Colimit.lean` (`G = Ẑ`, `A = ℚ/ℤ`, `H¹`).

But for a **finite group with the discrete topology** the two coincide: over a
discrete finite group *every* inhomogeneous cochain is continuous (it is locally
constant with finite image with witness `U = ⊥`), so the continuous cochain
complex is the full inhomogeneous cochain complex and the two homologies agree.

This is precisely the bridge remark of `blueprint.tex \label{triviality:def}`
and the note on `\label{prop:colim-finite}`: *"at the finite layer continuous
cohomology coincides with the abstract discrete-group cohomology; the two only
diverge in the profinite limit."* Mathlib's own
`Mathlib/Algebra/Category/ContinuousCohomology/Basic.lean` lists this
identification as future work, so it is established here.

## Main results

* `ContinuousCohomology.contCochainSubmodule_eq_top` — over a finite discrete
  group every `n`-cochain is continuous, i.e. `contCochainSubmodule A n = ⊤`.
* `ContinuousCohomology.isIso_contCochainInclusion` — hence the chain-level
  inclusion `contCochainComplex A ↪ inhomogeneousCochains A` is an isomorphism.
* `ContinuousCohomology.contCohomologyIsoGroupCohomology` — the induced
  isomorphism `contCohomology A n ≅ groupCohomology A n`.
* `ContinuousCohomology.isZero_contCohomology_iff` — the `Prop`-level bridge
  actually consumed downstream: `IsZero (contCohomology A n) ↔
  IsZero (groupCohomology A n)`.
* `ContinuousCohomology.isZero_continuousCohomology_discreteModel_iff` — the
  same bridge phrased against Mathlib's `continuousCohomology n` on
  `discreteModel A` (delegating to the general, `sorry`-free
  `isZero_continuousCohomology_discreteModel_iff_groupCohomology`).
-/

@[expose] public section

open CategoryTheory groupCohomology CategoryTheory.Limits

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]

section FiniteDiscrete

variable [DiscreteTopology G] [Finite G]

-- The fact that every cochain over a discrete group is continuous
-- (`contCochainSubmodule _ n = ⊤`) is proved once in `ContinuousCochain.lean`
-- as `contCochainSubmodule_eq_top [DiscreteTopology G]`; reuse it here.

/-- Over a finite discrete group the degree-`n` component of the inclusion
`contCochainComplex A ↪ inhomogeneousCochains A` is an isomorphism: it is the
submodule inclusion of `contCochainSubmodule A n = ⊤`, hence bijective. -/
-- blueprint.tex triviality:def (finite layer: the continuous subcomplex is everything)
instance isIso_contCochainInclusion_f (A : Rep.{u} k G) (n : ℕ) :
    IsIso ((contCochainInclusion A).f n) := by
  rw [contCochainInclusion_f, ConcreteCategory.isIso_iff_bijective]
  refine ⟨Subtype.val_injective, fun f => ?_⟩
  have hmem : f ∈ contCochainSubmodule A n := by
    rw [contCochainSubmodule_eq_top]; exact Submodule.mem_top
  exact ⟨⟨f, hmem⟩, rfl⟩

/-- Over a finite discrete group the chain-level inclusion
`contCochainInclusion A : contCochainComplex A ⟶ inhomogeneousCochains A` is an
isomorphism of cochain complexes (each component is, by
`isIso_contCochainInclusion_f`). -/
-- blueprint.tex triviality:def (finite layer: continuous complex = abstract cochain complex)
instance isIso_contCochainInclusion (A : Rep.{u} k G) :
    IsIso (contCochainInclusion A) :=
  HomologicalComplex.Hom.isIso_of_components _

/-- **The finite-group cohomology comparison isomorphism.** For a finite group
`G` with the discrete topology and any `A : Rep k G`, the continuous cohomology
`Hⁿ_cont(G, A) = contCohomology A n` (homology of the continuous cochain complex)
is isomorphic to the abstract discrete-group cohomology
`groupCohomology A n = groupCohomology A n` — induced by the
now-isomorphic chain-level inclusion `contCochainInclusion A`. -/
-- blueprint.tex triviality:def / prop:colim-finite (finite: Hⁿ_cont ≅ Hⁿ_abstract)
noncomputable def contCohomologyIsoGroupCohomology (A : Rep.{u} k G) (n : ℕ) :
    contCohomology A n ≅ groupCohomology A n :=
  (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapIso
    (asIso (contCochainInclusion A))

omit [Finite G] in
/-- **The `Prop`-level bridge** consumed downstream (`triviality:def`): for a
finite discrete group, the continuous cohomology `contCohomology A n` vanishes
iff the abstract `groupCohomology A n` does. -/
-- blueprint.tex triviality:def (finite layer: continuous vanishing ⇔ abstract vanishing)
theorem isZero_contCohomology_iff (A : Rep.{u} k G) (n : ℕ) :
    IsZero (contCohomology A n) ↔ IsZero (groupCohomology A n) :=
  (contCohomologyIsoGroupCohomology A n).isZero_iff

end FiniteDiscrete

section MathlibBridge

variable [DiscreteTopology G] [TopologicalSpace k] [DiscreteTopology k]

/-- **The finite-group bridge phrased against Mathlib's `continuousCohomology`.**
For a finite discrete group `G` and `A : Rep k G`, the Mathlib continuous
cohomology object `continuousCohomology n (discreteModel A)` (valued in
`TopModuleCat k`) is a zero object iff the abstract cohomology
`groupCohomology A n` (in `ModuleCat k`) is.

This is the exact statement `triviality-2-3-2-1-2` consumes to redefine
`CohomologicallyTrivial` via Mathlib's continuous cohomology without breaking the
finite-`G` proofs in `CFT/Triviality/Criterion.lean` (which are stated against
`groupCohomology`).

The proof simply delegates to the more general, `sorry`-free bridge
`isZero_continuousCohomology_discreteModel_iff_groupCohomology`
(`CFT/ProfiniteCohomology/DiscreteContinuousComparison.lean`), which establishes
the same equivalence for any discrete group directly against `groupCohomology`
(`port-source` stated both sides via the since-retired alias `TateCohomology.cohomology`
and the functor-level `(continuousCohomology k G n).obj`). The finiteness hypothesis (ambient
`[Finite G]`) is kept to match the finite-layer statement `triviality:def` calls
for, even though the underlying identification does not need finiteness.
(p15-finite-refactor-6-2: the former `[Fintype G]` binder is derivable from the
ambient `[Finite G]` and has been dropped.) -/
-- blueprint.tex triviality:def / prop:colim-finite (Mathlib continuous = abstract, finite `G`)
theorem isZero_continuousCohomology_discreteModel_iff (A : Rep.{u} k G) (n : ℕ) :
    IsZero (continuousCohomology n (discreteModel A)) ↔
      IsZero (groupCohomology A n) :=
  isZero_continuousCohomology_discreteModel_iff_groupCohomology k G A n

end MathlibBridge

end ContinuousCohomology
