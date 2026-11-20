/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CoeffFiltrationHomologyCompact


/-!
# Part 9: universal norms are norms of universal norms (level-compact coherence)

This module establishes the relative (`V ≤ U`) form of the surjectivity in the
blueprint proposition `\label{cf:universal-norms-lc}`
(`N_{G/U} : \UN_U(C) → \UN_G(C)` surjective): for a **level-compact** module `C`,

  `layerUniversalNorms A U ≤ (layerUniversalNorms A V).map (layerNormTransition hVU)`

i.e. **every universal norm at level `U` is `N_{U/V}` of a universal norm at
level `V`**.

## The König compact-fibre argument

Fix `a ∈ N_U C` and `V ≤ U`.  For each open normal `W ≤ V` set
`X_W := { b ∈ C^V : N_{U/V} b = a } ∩ N_{V/W} C^W ⊆ C^V`.  Then:

* each `X_W` is **nonempty**: since `a ∈ N_U C` and `W ≤ V ≤ U`, write
  `a = N_{U/W} c`; then `b := N_{V/W} c ∈ N_{V/W} C^W` satisfies
  `N_{U/V} b = N_{U/W} c = a` by norm transitivity (`layerNormTransition_comp`);
* the family is **cofiltered / directed downward**: `X_{W₁ ⊓ W₂} ⊆ X_{W₁} ∩ X_{W₂}`
  because `N_{V/(W₁⊓W₂)} C ⊆ N_{V/W₁} C` (again `layerNormTransition_comp`);
* each `X_W` is **compact and closed** in the level-compact topology on `C^V`:
  it is the intersection of the closed norm image `N_{V/W} C^W`
  (`layerNormImage_isClosed`) with the closed fibre
  `(N_{U/V})⁻¹ {a}` (preimage of a point in the Hausdorff layer `C^U` under the
  continuous `layerNormTransition`).

By Cantor's intersection theorem for a directed family of nonempty compact closed
sets (`IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed`, the
Mathlib form of remark `\label{cf:universal-norms-lean}`) the intersection
`⋂_{W ≤ V} X_W` is nonempty; any `b` in it lies in `N_V C = layerUniversalNorms A V`
and has `N_{U/V} b = a`.

## Reuse

`layerUniversalNorms`, `mem_layerUniversalNorms` (`LayerUniversalNorms.lean`);
`layerNormTransition`, `layerNormTransition_comp` (`UniversalNormLimits.lean`);
`IsLevelCompact.topology`/`.compactSpace`/`.t2Space`,
`continuous_layerNormTransition`, `layerNormImage_isClosed`
(`FlexibilityProduct.lean` / `CoeffFiltrationHomologyCompact.lean`).  No norm
machinery is redefined.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-- **Universal norms are norms of universal norms** (relative surjectivity,
`\label{cf:universal-norms-lc}`).  For a level-compact module `A` and `V ≤ U`,
every element of `N_U C = layerUniversalNorms A U` is `N_{U/V}` of an element of
`N_V C = layerUniversalNorms A V`. -/
-- blueprint.tex cf:universal-norms-lc (`N_{U/V} : \UN_V(C) → \UN_U(C)` surjective)
-- Proof length (~60 lines): necessary — Cantor's intersection theorem needs the fibre family
-- and its four hypotheses (nonempty, directed, compact, closed), each a short argument on
-- `layerNormTransition`; the directedness is factored through the antitonicity `hanti`.  A
-- general lemma would be `exists_limit_lift_of_compact_fibres`-style König on sets, but the
-- sets here are intersections with closed ranges, not fibres of a diagram, so it does not
-- apply directly.  No construction problem; strategy is the standard one, not circular.
theorem layerUniversalNorms_le_map_layerNormTransition (hlc : IsLevelCompact A)
    {V U : OpenNormalSubgroup G} (hVU : V ≤ U) :
    layerUniversalNorms A U ≤
      (layerUniversalNorms A V).map (layerNormTransition (A := A) hVU) := by
  intro a ha
  -- level-compact topology on the layer `C^V` where the fibre system lives
  let tV : TopologicalSpace
      (Rep.quotientToInvariants A V.toSubgroup) := hlc.topology V.toOpenSubgroup
  let tU : TopologicalSpace
      (Rep.quotientToInvariants A U.toSubgroup) := hlc.topology U.toOpenSubgroup
  have : @CompactSpace _ tV := hlc.compactSpace V.toOpenSubgroup
  have : @T2Space _ tU := hlc.t2Space U.toOpenSubgroup
  have hcont : @Continuous _ _ tV tU (layerNormTransition (A := A) hVU) :=
    continuous_layerNormTransition hlc hVU
  -- the fibre system `X_W`, indexed by the open normal `W ≤ V`
  set ι := {W : OpenNormalSubgroup G // W ≤ V} with hι
  have hιne : Nonempty ι := ⟨⟨V, le_refl _⟩⟩
  set t : ι → Set (Rep.quotientToInvariants A V.toSubgroup) := fun W =>
    {b | layerNormTransition (A := A) hVU b = a} ∩
      (LinearMap.range (layerNormTransition (A := A) W.property) : Set _) with ht
  -- membership facts about `t`
  have hmemt : ∀ (W : ι) (b), b ∈ t W ↔
      layerNormTransition (A := A) hVU b = a ∧
        ∃ c, layerNormTransition (A := A) W.property c = b := by
    intro W b
    simp only [ht, Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_range]
  -- each fibre is nonempty
  have htn : ∀ W : ι, (t W).Nonempty := by
    rintro ⟨W, hWV⟩
    have hWU : W ≤ U := hWV.trans hVU
    obtain ⟨c, hc⟩ := (mem_layerUniversalNorms.mp ha) ⟨W, hWU⟩
    refine ⟨layerNormTransition (A := A) hWV c, ?_⟩
    rw [hmemt]
    refine ⟨?_, c, rfl⟩
    rw [layerNormTransition_comp hWV hVU c, hc]
  -- the family is antitone in `W`, hence directed downward (cofiltered)
  have hanti : ∀ {W₁ W₂ : ι}, W₁.val ≤ W₂.val → t W₁ ⊆ t W₂ := by
    rintro ⟨W₁, hW₁⟩ ⟨W₂, hW₂⟩ (h : W₁ ≤ W₂) b hb
    rw [hmemt] at hb ⊢
    obtain ⟨hfib, c, hc⟩ := hb
    exact ⟨hfib, layerNormTransition (A := A) h c, by rw [layerNormTransition_comp h hW₂, hc]⟩
  have htd : Directed (· ⊇ ·) t := fun W₁ W₂ =>
    ⟨⟨W₁.val ⊓ W₂.val, le_trans inf_le_left W₁.property⟩, hanti inf_le_left, hanti inf_le_right⟩
  -- each fibre is closed, hence compact in the compact layer `C^V`
  have htcl : ∀ W : ι, @IsClosed _ tV (t W) := by
    intro W
    have hfib : @IsClosed _ tV {b | layerNormTransition (A := A) hVU b = a} := by
      have : {b : Rep.quotientToInvariants A V.toSubgroup | layerNormTransition (A := A) hVU b = a}
          = layerNormTransition (A := A) hVU ⁻¹' {a} := by
        ext b; simp [Set.mem_preimage]
      rw [this]
      exact (isClosed_singleton (x := a)).preimage hcont
    have hrange : @IsClosed _ tV
        (LinearMap.range (layerNormTransition (A := A) W.property) : Set _) :=
      layerNormImage_isClosed hlc W.property
    exact hfib.inter hrange
  have htc : ∀ W : ι, @IsCompact _ tV (t W) := fun W => (htcl W).isCompact
  -- Cantor's intersection theorem: the cofiltered limit is nonempty
  obtain ⟨b, hb⟩ :=
    @IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ tV ι hιne
      t htd htn htc htcl
  rw [Set.mem_iInter] at hb
  -- `b ∈ N_V C` and `N_{U/V} b = a`
  refine ⟨b, ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_layerUniversalNorms]
    intro W
    exact ((hmemt W b).mp (hb W)).2
  · exact ((hmemt ⟨V, le_refl _⟩ b).mp (hb ⟨V, le_refl _⟩)).1

/-- **Existential form of `layerUniversalNorms_le_map_layerNormTransition`**
(`\label{cf:universal-norms-lc}`).  Same content, but phrased as an explicit
existential rather than membership in `Submodule.map`.  Downstream residual
consumers need this form: unifying `Submodule.map (layerNormTransition hVU) _`
at their (residual) use-site forces the `layerNormTransition` `Representation.norm`
sum to `whnf` and diverges, whereas the plain existential elaborates cheaply. -/
-- blueprint.tex cf:universal-norms-lc (`N_{U/V} : \UN_V(C) → \UN_U(C)` surjective,
-- existential form)
theorem layerUniversalNorms_exists_layerNormTransition (hlc : IsLevelCompact A)
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    {a : Rep.quotientToInvariants A U.toSubgroup}
    (ha : a ∈ layerUniversalNorms A U) :
    ∃ c ∈ layerUniversalNorms A V, layerNormTransition (A := A) hVU c = a :=
  Submodule.mem_map.mp (layerUniversalNorms_le_map_layerNormTransition hlc hVU ha)

end ClassFieldTheory
