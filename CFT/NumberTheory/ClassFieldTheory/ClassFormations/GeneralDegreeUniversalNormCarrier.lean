/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.GeneralDegreeInclusionSquare

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.GeneralDegreeHomologyDescent


/-!
# General-degree (`n ≥ 1`) homology-carrier norm-image surjectivity

This module provides the **general-degree (`n ≥ 1`, `NeZero n`) analogue on the
group-homology carrier `Hₙ(G/U, ·)`** of the degree-`(-1)` universal-norm limit
surjectivity machinery
(`ClassFieldTheory.universalNorms_limit_surjective`,
`layerNormLimitToUniversal`, `UNSurjective.lean` / `UNFibreSystem.lean`).

The honest homology-carrier connection lemma
(`iInf_layerNormTransitionHomology_range_le_universalNorms`) states: the
categorical intersection over all open normal `V ⊆ U` of the ranges of the
homology-transition maps `layerNormTransitionHomology hVU n` (whole-layer
deflation on `Hₙ`, effect `N_{U/V}` on carriers, followed by the third-iso
transport `(G/V)/(U/V) ≅ G/U`, see `GeneralDegreePresentation.lean`) lands in the
range of the group-homology functoriality
`groupHomology.map (𝟙 (G ⧸ U)) j n` induced by the subrepresentation inclusion

  `j : UN_U(A) = layerUniversalNorms A U ↪ A^U = fixedRep A U.toSubgroup`.

Mathematical content (`\label{cf:flexibility}`, `\label{cf:universal-norms-lc}`):
the effect of `layerNormTransitionHomology hVU n` intersected over all `V ⊆ U`
lands in the homology image of the universal-norm submodule
`⋂_{V ⊆ U} N_{U/V} A^V = N_U A`. This is the König compact-fibre / inverse-limit
descent argument
(`nonempty_sections_of_compact_t2_cofiltered_system`, as in
`universalNorms_limit_surjective`) transported from the module level to the
degree-`n` group-homology carrier.

## Reuse

`layerNormTransition`, `layerNormTransitionHomology`, `layerUniversalNorms`,
`layerUniversalNorms_invt`, `mem_layerUniversalNorms`, `Rep.subtype`,
`Rep.subrepresentation`, `groupHomology.map`, and the degree-`(-1)` limit
surjectivity machinery `universalNorms_limit_surjective` /
`layerNormLimitToUniversal`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-- **General-degree homology-carrier norm-image surjectivity**
(`\label{cf:flexibility}`, homology-carrier norm-image core, `i ≤ -2`;
`\label{cf:universal-norms-lc}`).

For `n ≥ 1` the categorical intersection over all open normal `V ⊆ U` of the
ranges of the homology-transition maps `layerNormTransitionHomology hVU n` lies in
the range of the group-homology functoriality
`groupHomology.map (𝟙 (G ⧸ U)) (layerUniversalNormsSubtype A U) n` induced by the
subrepresentation inclusion `UN_U(A) = layerUniversalNorms A U ↪ A^U`.

This is the `n ≥ 1` analogue of `universalNorms_limit_surjective`: the König
compact-fibre / inverse-limit descent transported from the module level to the
degree-`n` group-homology carrier. It supplies the mathematical core hypothesis
`H` of `iInf_tateProfiniteTransition_range_le_inclusion`
(`GeneralDegreeInclusionSquare.lean`) for the universal-norm flexible family.

Proof deferred to `class-formations-5-2-1-1-1-2-2-1-1`. -/
-- blueprint.tex cf:flexibility (homology-carrier norm-image core, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem iInf_layerNormTransitionHomology_range_le_universalNorms
    [TotallyDisconnectedSpace G] (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] :
    (⨅ (V : OpenNormalSubgroup G) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)),
        LinearMap.range (layerNormTransitionHomology (A := A) hVU n).hom)
      ≤ LinearMap.range
          ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
              (layerUniversalNormsSubtype A U) n :
              groupHomology (layerUniversalNormsRep A U) n ⟶
              groupHomology (Rep.quotientToInvariants A U.toSubgroup) n)).hom := by
  -- Glue: a class in the transition intersection yields a coherent König thread
  -- of homology norm-preimages (`exists_layerNormTransitionHomology_thread`),
  -- which descends to a single `layerUniversalNormsRep`-carrier class
  -- (`layerNormTransitionHomology_thread_descends`).
  intro x hx
  obtain ⟨y, hyU, hcoh⟩ := exists_layerNormTransitionHomology_thread (A := A) hlc U n x hx
  exact layerNormTransitionHomology_thread_descends (A := A) hlc U n x y hyU hcoh

end ClassFieldTheory
