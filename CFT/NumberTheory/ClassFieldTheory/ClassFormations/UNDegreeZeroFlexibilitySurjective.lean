/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNResidualFibreSystem

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNDegreeZeroFlexibilityCompareAlg

public import CFT.RepresentationTheory.Homological.ContCohomology.CompactTateLimitExact


/-!
# Part 9: surjectivity of the `\UN` degree-`0` residual-sub comparison `flexTateZeroDiag`

This module discharges the König compact-fibre step
(`\label{cf:universal-norms-lc}`, degree-`0` column) for the `\UN` family: for a
level-compact discrete `G`-module `A` with a `UNFlexibleFamily` `F` and the
closedness premise `hcl`, the componentwise-`mk` comparison map
`flexTateZeroDiag : residualInvariantsLimit →+ flexTateZeroLimit` is
**surjective**.

The proof is the `\UN` residual-sub degree-`0` analogue of
`FlexibleFamily.flexTateZeroDiag_surjective`
(`DegreeZeroFlexibilitySurjective.lean`) and of `tateNegOneDiag_surjective`
(`NegOneSurjective.lean`), applied verbatim on the residual-invariants layers.
It applies the compact cofiltered-limit lemma
`ContinuousCohomology.nonempty_sections_of_compact_t2_cofiltered_system` to
the fibre inverse system `flexTateZeroFibreFunctor hlc z`
(`UNResidualFibreSystem.lean`), via the forgetful functor to `Type u`, feeding
the per-object nonempty/compact/Hausdorff facts and transition continuity.  A
section is a coherent norm family `(y_U)` with `N_{U/V}(y_V) = y_U`,
`y_U ∈ (A(U))^{G/U}` and `mk y_U = z_U`; reindexing to the dual index gives a
member `x ∈ residualInvariantsLimit` with `flexTateZeroDiag x = z`.

## Reuse

`nonempty_sections_of_compact_t2_cofiltered_system` (from
`CompactTateLimitExact.lean`), the fibre system `flexTateZeroFibreFunctor` and its
König facts `flexTateZeroFibreFunctor_obj_{nonempty,compactSpace,t2Space}`
(`UNResidualFibreSystem.lean`), `residualInvariantsLimit`, `flexTateZeroDiag`,
`flexTateZeroDiag_val_apply`, `AddInvLim`/`mem_AddInvLim`,
`flexTateZeroFibreSet`, `flexTateZeroTargetComp`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

namespace UNFlexibleFamily

variable {A : Rep k G} (F : UNFlexibleFamily A)

/-- **`cf:universal-norms-lc` (degree-`0` column), surjectivity half, `\UN`
family.** For a level-compact discrete `G`-module `A` (with the closedness
premise `hcl`), the componentwise-`mk` comparison map
`flexTateZeroDiag : residualInvariantsLimit →+ flexTateZeroLimit` is surjective.
This is the König compact-fibre argument: the fibre inverse system
`flexTateZeroFibreFunctor hlc z` (nonempty compact Hausdorff, continuous norm
transitions) has a nonempty set of sections, and any section reindexes to a
preimage of the target family `z`. -/
-- blueprint.tex cf:universal-norms-lc (degree-0 residual-sub comparison onto, UN)
-- Length (~45 lines): necessary — the König step itself is one application of
-- `nonempty_sections_of_compact_t2_cofiltered_system`; the rest reindexes a section of the
-- `TopCat`-valued fibre system to the dual-indexed inverse limit (coherence + agreement with
-- `z`). It is the `\UN` twin of `FlexibleFamily.flexTateZeroDiag_surjective`; a common
-- "sections of a fibre system give a preimage in the `AddInvLim`" lemma would need a shared
-- fibre-system abstraction across the two families, which does not exist. The strategy is
-- direct (not circular).
theorem flexTateZeroDiag_surjective (hlc : IsLevelCompact A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))) :
    Function.Surjective F.flexTateZeroDiag := by
  intro z
  -- the fibre system as a `Type u`-valued cofiltered inverse system
  set S := F.flexTateZeroFibreFunctor hlc z ⋙ forget TopCat with hS
  -- apply the compact cofiltered-limit lemma to obtain a nonempty set of sections
  have hsec : S.sections.Nonempty :=
    nonempty_sections_of_compact_t2_cofiltered_system S
      (fun V => (F.flexTateZeroFibreFunctor hlc z).obj V |>.str)
      (fun V => F.flexTateZeroFibreFunctor_obj_compactSpace hlc hcl z V)
      (fun V => F.flexTateZeroFibreFunctor_obj_t2Space hlc z V)
      (fun V => F.flexTateZeroFibreFunctor_obj_nonempty hlc z V)
      (fun {V W} f => ((F.flexTateZeroFibreFunctor hlc z).map f).hom.continuous)
  obtain ⟨s, hs⟩ := hsec
  -- reindex the section to a family over the dual index; each component is the
  -- underlying residual-invariants value of the fibre element `s (ofDual i)`
  set x : ∀ i : (OpenNormalSubgroup G)ᵒᵈ,
      (F.residualRep (OrderDual.ofDual i)).ρ.invariants :=
    fun i => ((s (OrderDual.ofDual i)).val : (F.residualRep (OrderDual.ofDual i)).ρ.invariants)
      with hx
  -- coherence: `x` lies in the residual-invariants inverse limit
  have hlim : x ∈ F.residualInvariantsLimit := by
    rw [residualInvariantsLimit, mem_AddInvLim]
    intro i j h
    have hVU : (OrderDual.ofDual j : OpenNormalSubgroup G) ≤ OrderDual.ofDual i :=
      OrderDual.ofDual_le_ofDual.mpr h
    have hcoh := hs (homOfLE hVU)
    -- `(S.map (homOfLE hVU) (s (ofDual j))).1 = (s (ofDual i)).1`
    have key : (F.residualInvariantsTransition hVU (s (OrderDual.ofDual j)).val
        : (F.residualRep (OrderDual.ofDual i)).ρ.invariants)
        = (s (OrderDual.ofDual i)).val :=
      congrArg (fun w => (w.val : (F.residualRep (OrderDual.ofDual i)).ρ.invariants)) hcoh
    change (F.residualInvariantsTransition hVU).toAddMonoidHom (x j) = x i
    rw [LinearMap.toAddMonoidHom_coe]
    exact key
  refine ⟨⟨x, hlim⟩, ?_⟩
  -- the image family agrees with `z` component-wise: `mk (s (ofDual U)).1 = z_U`
  apply Subtype.ext
  funext U
  rw [flexTateZeroDiag_val_apply]
  have hmem := F.mem_flexTateZeroFibreSet.mp (s (OrderDual.ofDual U)).property
  -- `x.val U = (s (ofDual U)).1` (defeq); `flexTateZeroTargetComp z (ofDual U) = z.val U`
  change Submodule.Quotient.mk ((s (OrderDual.ofDual U)).val) = z.val U
  rw [hmem]
  rfl

end UNFlexibleFamily

end ClassFieldTheory
