/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateFunctor


/-!
# Left-exactness of the invariants-on-a-quotient functor

For a group `G` and a normal subgroup `S ⊴ G`, Mathlib provides the
invariants-on-a-quotient functor
`Rep.quotientToInvariantsFunctor S : Rep k G ⥤ Rep k (G ⧸ S)`, sending a
`G`-representation `A` to the `G ⧸ S`-representation `A^S`. The object/morphism
parts of this functor are `ContinuousCohomology.fixedRep · S` /
`fixedRepMap · S` (see `TateFunctor.lean`, `FiniteLayers.lean`).

This module records that `quotientToInvariantsFunctor S` is **left exact**:

* `Rep.quotientToInvariantsFunctor` preserves finite limits
  (`PreservesFiniteLimits`), because forgetting the `G ⧸ S`-action reduces it to
  `resFunctor S.subtype ⋙ invariantsFunctor k S` — a composite of two right
  adjoints (`Rep.indResAdjunction`, `Rep.invariantsAdjunction`) — and the
  forgetful functor `Action.forget` reflects finite limits;
* consequently it **preserves monomorphisms** (deliverable (a),
  `quotientToInvariantsFunctor_map_mono` / `fixedRepMap_mono`);
* and it sends a `ShortComplex.ShortExact` to a complex that is `Exact` at the
  middle term with mono left map (deliverable (b),
  `quotientToInvariantsFunctor_map_exact` and
  `quotientToInvariantsFunctor_map_mono_f`).

These are the two reusable building blocks needed by the relative Tate long
exact sequence machinery (blueprint `foundations:tate-les`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep

namespace ContinuousCohomology

universe u

variable {k : Type u} [CommRing k] {G : Type u} [Group G]

/-- Forgetting the `G ⧸ S`-action from `Rep.quotientToInvariantsFunctor S`
yields the composite `resFunctor S.subtype ⋙ invariantsFunctor k S`, both of
whose factors are right adjoints and hence preserve finite limits. This natural
isomorphism transports finite-limit preservation. -/
noncomputable def quotientToInvariantsForgetIso (S : Subgroup G) [S.Normal] :
    Rep.quotientToInvariantsFunctor (k := k) S ⋙ forget₂ (Rep k (G ⧸ S)) (ModuleCat k) ≅
      Rep.resFunctor S.subtype ⋙ Rep.invariantsFunctor k S :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro X Y f; rfl)

/-- **Left-exactness of the invariants-on-a-quotient functor.**
`Rep.quotientToInvariantsFunctor S : Rep k G ⥤ Rep k (G ⧸ S)` preserves finite
limits. Forgetting the quotient action reduces it to
`resFunctor S.subtype ⋙ invariantsFunctor k S`, a composite of finite-limit
preserving functors, and `Action.forget` (hence `forget₂ (Rep k (G ⧸ S))
(ModuleCat k)`) reflects finite limits. -/
-- blueprint.tex foundations:tate-les (left-exactness of `A ↦ A^S`)
noncomputable instance quotientToInvariantsFunctor_preservesFiniteLimits
    (S : Subgroup G) [S.Normal] :
    PreservesFiniteLimits (Rep.quotientToInvariantsFunctor (k := k) S) := by
  have hcompRHS : PreservesFiniteLimits
      (Rep.resFunctor (k := k) S.subtype ⋙ Rep.invariantsFunctor k S) :=
    comp_preservesFiniteLimits _ _
  have hcomp : PreservesFiniteLimits
      (Rep.quotientToInvariantsFunctor (k := k) S ⋙
        forget₂ (Rep k (G ⧸ S)) (ModuleCat k)) :=
    preservesFiniteLimits_of_natIso (quotientToInvariantsForgetIso S).symm
  exact preservesFiniteLimits_of_reflects_of_preserves
    (Rep.quotientToInvariantsFunctor (k := k) S)
    (forget₂ (Rep k (G ⧸ S)) (ModuleCat k))

/-- **(a) Mono preservation.** `Rep.quotientToInvariantsFunctor S` preserves
monomorphisms, as a finite-limit-preserving functor. -/
-- blueprint.tex foundations:tate-les (invariants preserve monos)
noncomputable instance quotientToInvariantsFunctor_preservesMonos
    (S : Subgroup G) [S.Normal] :
    (Rep.quotientToInvariantsFunctor (k := k) S).PreservesMonomorphisms :=
  inferInstance

/-- **(a) Mono preservation**, restated for a concrete mono `f`. -/
-- blueprint.tex foundations:tate-les (invariants preserve monos)
theorem quotientToInvariantsFunctor_map_mono {A B : Rep k G} (f : A ⟶ B)
    [Mono f] (S : Subgroup G) [S.Normal] :
    Mono ((Rep.quotientToInvariantsFunctor (k := k) S).map f) :=
  (Rep.quotientToInvariantsFunctor (k := k) S).map_mono f

/-- **(a) Mono preservation** for the fixed-point map `fixedRepMap`. -/
-- blueprint.tex foundations:tate-les (invariants preserve monos)
theorem fixedRepMap_mono {A B : Rep k G} (f : A ⟶ B) [Mono f]
    (S : Subgroup G) [S.Normal] :
    Mono (fixedRepMap A B f S) :=
  quotientToInvariantsFunctor_map_mono f S

/-- **(b) Middle exactness.** The left map `X₁^S ⟶ X₂^S` of the complex obtained
by applying `Rep.quotientToInvariantsFunctor S` to a short exact sequence is a
monomorphism. -/
-- blueprint.tex foundations:tate-les (left-exactness of `A ↦ A^S`)
theorem quotientToInvariantsFunctor_map_mono_f {S : ShortComplex (Rep k G)}
    (hS : S.ShortExact) (N : Subgroup G) [N.Normal] :
    Mono ((S.map (Rep.quotientToInvariantsFunctor (k := k) N)).f) := by
  have := hS.mono_f
  exact quotientToInvariantsFunctor_map_mono S.f N

/-- **(b) Middle exactness.** Applying `Rep.quotientToInvariantsFunctor N` to a
short exact sequence `S` yields a complex `S.map …` that is `Exact` at its
middle term `X₂^N`. Together with `quotientToInvariantsFunctor_map_mono_f` this
says the induced sequence `0 → X₁^N → X₂^N → X₃^N` is left exact. -/
-- blueprint.tex foundations:tate-les (left-exactness of `A ↦ A^S`)
theorem quotientToInvariantsFunctor_map_exact {S : ShortComplex (Rep k G)}
    (hS : S.ShortExact) (N : Subgroup G) [N.Normal] :
    (S.map (Rep.quotientToInvariantsFunctor (k := k) N)).Exact := by
  have := hS.mono_f
  refine hS.exact.map_of_mono_of_preservesKernel _ inferInstance ?_
  exact ((quotientToInvariantsFunctor_preservesFiniteLimits (k := k) N).preservesFiniteLimits
      (WalkingParallelPair)).preservesLimit

end ContinuousCohomology
