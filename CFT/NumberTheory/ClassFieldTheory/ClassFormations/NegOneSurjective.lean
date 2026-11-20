/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NegOneFibreSystem

public import CFT.RepresentationTheory.Homological.ContCohomology.CompactTateLimitExact


/-!
# Part 9: surjectivity of the degree-`(-1)` Tate diagonal `𝔫_G C → Θ⁻¹(G,C)`

This module discharges the König compact-fibre step
(`\label{cf:universal-norms-lc}` (ii)): for a level-compact discrete `G`-module
`A`, the natural map `tateNegOneDiag A : 𝔫_G C → Θ⁻¹(G,C)` is **surjective**, and
hence the induced quotient iso `tateNegOne_iso_quot : Θ⁻¹(G,C) ≅ 𝔫_G C / I_G C`.

The proof applies the compact cofiltered-limit lemma
`ContinuousCohomology.nonempty_sections_of_compact_t2_cofiltered_system` to
the fibre inverse system `negOneFibreFunctor hlc z` built in
`NegOneFibreSystem.lean` (via the forgetful functor to `Type u`, feeding the
per-object nonempty/compact/Hausdorff facts and transition continuity). A section
of that system is a coherent norm family `(y_U)` with `N_{U/V}(y_V) = y_U`,
`y_U ∈ {}_{N_{G/U}}C^U`, and `mk y_U = z_U`; reindexing it to the dual index gives
a member `x ∈ 𝔫_G C` of `negOneLimit A` with `tateNegOneDiag A x = z`.

Both declarations live downstream of `UniversalNormLimits.lean` (which is imported
by `NegOneFibreSystem.lean`) to avoid an import cycle — exactly as the degree-`0`
universal-norm surjectivity `universalNorms_limit_surjective` lives in
`UNSurjective.lean`.

## Reuse

`nonempty_sections_of_compact_t2_cofiltered_system` (from
`CompactTateLimitExact.lean`), the fibre system `negOneFibreFunctor` and its König
facts `negOneFibreFunctor_obj_{nonempty,compactSpace,t2Space}`
(`NegOneFibreSystem.lean`), `negOneLimit`, `layerNormLimit`,
`AddInvLim`/`mem_AddInvLim`, `tateNegOneDiag`, `tateNegOneDiag_val_apply`,
`tateNegOneDiag_ker`, `negOneFibreSet`, `negOneTargetComp`, `normKerTransition_coe`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep.{u} k G}

/-- **Coherence of a fibre-system section.** A section `s` of the fibre system
`negOneFibreFunctor hlc z` reindexes, through the underlying `C^U`-values of the norm-kernel
elements `(s U).1`, to a family of the norm inverse limit `layerNormLimit A`: the transitions of
the fibre system are the norm transitions `normKerTransition`. -/
-- blueprint.tex cf:universal-norms-lc (a section of the fibre system is norm-coherent)
theorem negOneFibreSection_mem_layerNormLimit (hlc : IsLevelCompact A) {z : tateNegOneLimit A}
    {s : ∀ V, (negOneFibreFunctor hlc z ⋙ forget TopCat).obj V}
    (hs : s ∈ (negOneFibreFunctor hlc z ⋙ forget TopCat).sections) :
    (fun i : (OpenNormalSubgroup G)ᵒᵈ =>
      (((s (OrderDual.ofDual i)).val : normKer A (OrderDual.ofDual i)) :
        Rep.quotientToInvariants A (OrderDual.ofDual i).toSubgroup)) ∈ layerNormLimit A := by
  rw [layerNormLimit, mem_AddInvLim]
  intro i j h
  have hVU : (OrderDual.ofDual j : OpenNormalSubgroup G) ≤ OrderDual.ofDual i :=
    OrderDual.ofDual_le_ofDual.mpr h
  have hcoh := hs (homOfLE hVU)
  -- `(s (ofDual i)).1 = normKerTransition hVU (s (ofDual j)).1` (defeq through `F.map`)
  have key : (normKerTransition (A := A) hVU (s (OrderDual.ofDual j)).val
      : normKer A (OrderDual.ofDual i))
      = (s (OrderDual.ofDual i)).val :=
    congrArg (fun w => (w.val : normKer A (OrderDual.ofDual i))) hcoh
  -- take underlying `C^U`-values; rewrite the transition through `normKerTransition_coe`
  change layerNormTransition (A := A) hVU
      ((s (OrderDual.ofDual j)).val : Rep.quotientToInvariants A (OrderDual.ofDual j).toSubgroup)
    = ((s (OrderDual.ofDual i)).val : Rep.quotientToInvariants A (OrderDual.ofDual i).toSubgroup)
  rw [← normKerTransition_coe (A := A) hVU]
  exact congrArg (fun w : normKer A (OrderDual.ofDual i) =>
    (w : Rep.quotientToInvariants A (OrderDual.ofDual i).toSubgroup)) key

/-- **`cf:universal-norms-lc` (ii), surjectivity half.** For level-compact `C`,
the degree-`(-1)` Tate diagonal `tateNegOneDiag A : 𝔫_G C → Θ⁻¹(G,C)` is
surjective. This is the König compact-fibre argument: the fibre inverse system
`negOneFibreFunctor hlc z` (nonempty compact Hausdorff, continuous norm
transitions) has a nonempty set of sections, and any section reindexes to a
preimage of the target family `z`. -/
-- blueprint.tex cf:universal-norms-lc (`𝔫_G C → Θ⁻¹(G,C)` onto)
theorem tateNegOneDiag_surjective (hlc : IsLevelCompact A) :
    Function.Surjective (tateNegOneDiag A) := by
  intro z
  -- the fibre system as a `Type u`-valued cofiltered inverse system
  set F := negOneFibreFunctor hlc z ⋙ forget TopCat with hF
  -- apply the compact cofiltered-limit lemma to obtain a nonempty set of sections
  have hsec : F.sections.Nonempty :=
    nonempty_sections_of_compact_t2_cofiltered_system F
      (fun V => (negOneFibreFunctor hlc z).obj V |>.str)
      (fun V => negOneFibreFunctor_obj_compactSpace hlc z V)
      (fun V => negOneFibreFunctor_obj_t2Space hlc z V)
      (fun V => negOneFibreFunctor_obj_nonempty hlc z V)
      (fun {V W} f => ((negOneFibreFunctor hlc z).map f).hom.continuous)
  obtain ⟨s, hs⟩ := hsec
  -- reindex the section to a family over the dual index; each component is the
  -- underlying `C^U`-value of the norm-kernel element `(s U).1`
  set x : ∀ i : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual i).toSubgroup :=
    fun i => ((s (OrderDual.ofDual i)).val : normKer A (OrderDual.ofDual i)) with hx
  -- coherence: `x` lies in the norm inverse limit `layerNormLimit A`
  have hlim : x ∈ layerNormLimit A := negOneFibreSection_mem_layerNormLimit hlc hs
  -- each component lies in the norm kernel `{}_{N_{G/U}}C^U`
  have hker : ∀ U : (OpenNormalSubgroup G)ᵒᵈ, x U ∈ normKer A (OrderDual.ofDual U) :=
    fun U => (s (OrderDual.ofDual U)).val.property
  refine ⟨⟨x, hlim, hker⟩, ?_⟩
  -- the image family agrees with `z` component-wise: `mk (s U).1 = z_U`
  apply Subtype.ext
  funext U
  rw [tateNegOneDiag_val_apply]
  have hmem := (s (OrderDual.ofDual U)).property
  rw [mem_negOneFibreSet] at hmem
  -- `⟨x U, hker U⟩ = (s (ofDual U)).1` as elements of `normKer A (ofDual U)`
  have hcoe : (⟨x U, hker U⟩ : normKer A (OrderDual.ofDual U))
      = (s (OrderDual.ofDual U)).val := by
    apply Subtype.ext; rfl
  rw [hcoe, hmem]
  rfl

/-- **`cf:universal-norms-lc` (ii).** For level-compact `C`, the degree-`(-1)`
profinite Tate group is `𝔫_G C / I_G C`: `Θ⁻¹(G,C) ≅ 𝔫_G C / I_G C`, via the
diagonal `tateNegOneDiag` (kernel `I_G C`, surjective). -/
-- blueprint.tex cf:universal-norms-lc (`Θ⁻¹(G,C) ≅ 𝔫_G C / I_G C`)
noncomputable def tateNegOne_iso_quot (hlc : IsLevelCompact A) :
    tateNegOneLimit A ≃+
      (negOneLimit A ⧸ (augLimit A).addSubgroupOf (negOneLimit A)) :=
  ((QuotientAddGroup.quotientAddEquivOfEq (tateNegOneDiag_ker A)).symm.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective (tateNegOneDiag A)
        (tateNegOneDiag_surjective hlc))).symm

end ClassFieldTheory
