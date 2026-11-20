/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNFibreSystem

public import CFT.RepresentationTheory.Homological.ContCohomology.CompactTateLimitExact


/-!
# Part 9: surjectivity of `varprojlim_{U,N} C^U → N_G C`

This module discharges the König compact-fibre step
(`\label{cf:universal-norms-lc}` (iii), blueprint.tex ~7268–7310): for a
level-compact discrete `G`-module `A`, the natural map
`layerNormLimitToUniversal A : varprojlim_{U,N} C^U → N_G C` onto the universal
norms is **surjective**.

The proof applies the compact cofiltered-limit lemma
`ContinuousCohomology.nonempty_sections_of_compact_t2_cofiltered_system` to
the fibre inverse system `unFibreFunctor hlc a` built in `UNFibreSystem.lean`
(via the forgetful functor to `Type u`, feeding the per-object
nonempty/compact/Hausdorff facts and transition continuity). A section of that
system is a coherent norm-family `(y_U)` with `N_{U/V}(y_V) = y_U` and
`(N_{G/U}(y_U) : A) = (a : A)`; reindexing it to the dual index gives a member of
`layerNormLimit A` whose image under `layerNormLimitToUniversal A` is `a`.

## Reuse

`nonempty_sections_of_compact_t2_cofiltered_system` (from
`CompactTateLimitExact.lean`), the fibre system `unFibreFunctor` and its König
facts `unFibreFunctor_obj_{nonempty,compactSpace,t2Space}` (`UNFibreSystem.lean`),
`layerNormLimit`, `AddInvLim`/`mem_AddInvLim`, `layerNormLimitToUniversal`,
`topOpenNormal`, `layerNorm_coe_sum`, `mem_universalNorms`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep.{u} k G}

/-- **`N_{G/⊤}` is the identity on underlying values.** For `z ∈ C^⊤ = C^G`, the
finite-layer norm at the top layer has underlying value `z` itself: the deck
group `G ⧸ ⊤` is trivial (one coset) and `z`, being `G`-invariant, is fixed by
the unique representative. -/
-- blueprint.tex cf:universal-norms-lc (`N_{G/⊤} = id`, one-coset sum)
theorem layerNorm_top_coe (A : Rep k G)
    (z : Rep.quotientToInvariants A (topOpenNormal : OpenNormalSubgroup G).toSubgroup) :
    ((layerNorm A (topOpenNormal : OpenNormalSubgroup G) z :
        Rep.quotientToInvariants A (topOpenNormal : OpenNormalSubgroup G).toSubgroup) : A) =
      (z : A) := by
  have : Subsingleton (G ⧸ (topOpenNormal : OpenNormalSubgroup G).toSubgroup) :=
    ⟨fun a b => by
      induction a using QuotientGroup.induction_on with
      | H a =>
        induction b using QuotientGroup.induction_on with
        | H b => exact QuotientGroup.eq.mpr (Subgroup.mem_top _)⟩
  rw [layerNorm_coe_sum]
  have hfix : ∀ t : G ⧸ (topOpenNormal : OpenNormalSubgroup G).toSubgroup,
      A.ρ (Quotient.out t) (z : A) = (z : A) := by
    intro t
    have := (Representation.mem_invariants
      (A.ρ.comp (topOpenNormal : OpenNormalSubgroup G).toSubgroup.subtype) (z : A)).mp z.property
      ⟨Quotient.out t, Subgroup.mem_top _⟩
    simpa using this
  rw [Finset.sum_congr rfl (fun t _ => hfix t), Finset.sum_const]
  have hcard : (Finset.univ : Finset (G ⧸ (topOpenNormal : OpenNormalSubgroup G).toSubgroup)).card
      = 1 := by
    rw [Finset.card_univ]
    exact Fintype.card_eq_one_iff.mpr
      ⟨QuotientGroup.mk 1, fun y => Subsingleton.elim _ _⟩
  rw [hcard, one_smul]

/-- **`cf:universal-norms-lc` (iii).** For level-compact `C`, the natural map
`varprojlim_{U,N} C^U → N_G C` onto the universal norms is surjective. This is the
König compact-fibre argument: the fibre inverse system `unFibreFunctor hlc a`
(nonempty compact Hausdorff, continuous norm transitions) has a nonempty set of
sections, and any section reindexes to a preimage of `a`. -/
-- blueprint.tex cf:universal-norms-lc (`varprojlim_{U,N} C^U → N_G C` onto)
theorem universalNorms_limit_surjective (hlc : IsLevelCompact A) :
    Function.Surjective (layerNormLimitToUniversal A) := by
  intro a
  -- the fibre system as a `Type u`-valued cofiltered inverse system
  set F := unFibreFunctor hlc a ⋙ forget TopCat with hF
  -- apply the compact cofiltered-limit lemma to obtain a nonempty set of sections
  have hsec : F.sections.Nonempty :=
    nonempty_sections_of_compact_t2_cofiltered_system F
      (fun V => (unFibreFunctor hlc a).obj V |>.str)
      (fun V => unFibreFunctor_obj_compactSpace hlc a V)
      (fun V => unFibreFunctor_obj_t2Space hlc a V)
      (fun V => unFibreFunctor_obj_nonempty hlc a V)
      (fun {V W} f => ((unFibreFunctor hlc a).map f).hom.continuous)
  obtain ⟨s, hs⟩ := hsec
  -- reindex the section to a family over the dual index
  set x : ∀ i : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual i).toSubgroup :=
    fun i => (s (OrderDual.ofDual i)).val with hx
  -- coherence: `x` lies in the norm inverse limit `layerNormLimit A`
  have hmem : x ∈ layerNormLimit A := by
    rw [layerNormLimit, mem_AddInvLim]
    intro i j h
    have hVU : (OrderDual.ofDual j : OpenNormalSubgroup G) ≤ OrderDual.ofDual i :=
      OrderDual.ofDual_le_ofDual.mpr h
    have hcoh := hs (homOfLE hVU)
    exact congrArg (Subtype.val (p := fun y => y ∈ unFibreSet a (OrderDual.ofDual i))) hcoh
  refine ⟨⟨x, hmem⟩, ?_⟩
  -- the image is the `⊤`-component, which equals `a` on underlying values
  apply Subtype.ext
  have htop := (s (topOpenNormal : OpenNormalSubgroup G)).property
  rw [mem_unFibreSet] at htop
  rw [layerNormLimitToUniversal_coe]
  simp only [hx, OrderDual.ofDual_toDual]
  rw [← layerNorm_top_coe A (s (topOpenNormal : OpenNormalSubgroup G)).val]
  exact htop

end ClassFieldTheory
