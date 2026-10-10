/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.CorestrictionLimit

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeOfGroup


/-!
# Part 7: the second/third isomorphism layer bridge group iso `β`

For a subgroup `H ⊆ G` and open normal subgroups `V ≤ U ⊴ G`, the doubly-layered
finite-quotient constructions (built by instantiating the finite deflation lemma
`deflation_comp_tateRes_layer` at the finite quotient `G ⧸ V`) live over the
group

  `↥(corLayerSubgroup H V) ⧸ ((quotOfQuot V U).subgroupOf (corLayerSubgroup H V))`,

whereas the single-layer profinite constructions live over

  `↥H ⧸ ((U : Subgroup G).subgroupOf H)`.

These two groups are canonically isomorphic by the combination of the
second-isomorphism layer iso (`corLayerEquiv H V : ↥H ⧸ (V ∩ H) ≃* corLayerSubgroup H V`)
and Noether's third isomorphism theorem
(`QuotientGroup.quotientQuotientEquivQuotient` for `V ∩ H ≤ U ∩ H`).  This module
builds that group iso, `layerBridgeEquiv`.

## Design note (β is NOT a Tate-cohomology isomorphism)

The two Tate-cohomology objects that the transport lemmas
`profinite-cohom-18-2-4-1-2-1` / `-2` need to connect are

  * doubly-layered coefficient
      `(fixedRep A V ↓ corLayerSubgroup H V)^{(quotOfQuot V U).subgroupOf …}`,
    whose underlying module is `A^V ∩ A^{H ∩ U}`, and
  * single-layer coefficient
      `(A ↓ H)^{U.subgroupOf H}`, whose underlying module is `A^{H ∩ U}`.

Even though the *groups* are isomorphic (via `layerBridgeEquiv`), these
coefficient modules are **not** isomorphic: `A^V ∩ A^{H ∩ U} ⊊ A^{H ∩ U}` in
general (this is the strict inclusion already recorded for `coeffComparison` in
`LayerCoefficients.lean`, `A^U ⊊ (res A)^{H ∩ U}`; specialise `V = U`).  Hence
there is **no** `tateCohomologyIsoOfCompatiblePair` bridge iso identifying the
two, contrary to the deliverable text of `profinite-cohom-18-2-4-1-2-4`.  The
object the transports actually need is a bridge *morphism* built from the group
relabel `layerBridgeEquiv` and the coefficient-submodule *inclusion*
`A^V ∩ A^{H ∩ U} ↪ A^{H ∩ U}` (a monomorphism, not an iso); see the task notes
for the corrected plan.  This module therefore provides the genuine, reusable
**group iso** only; the coefficient/Tate layer is deferred to the corrected
follow-up.

## Main definitions

* `ContinuousCohomology.layerBridgeEquiv H V U hVU` — the group iso
  `↥(corLayerSubgroup H V) ⧸ ((quotOfQuot V U).subgroupOf …) ≃* ↥H ⧸ (U.subgroupOf H)`.
-/

@[expose] public section

open CategoryTheory Rep TateCohomology

namespace ContinuousCohomology

universe u

section LayerBridge

variable {G : Type u} [Group G] (H : Subgroup G) (V U : Subgroup G)
  [V.Normal] [U.Normal]

omit [U.Normal] in
/-- `quotOfQuot V U = U.map (mk' V)` and `corLayerSubgroup H V = H.map (mk' V)`
have intersection equal to the image of `U ⊓ H` in `G ⧸ V`. Uses `V ≤ U` so that
a common `G ⧸ V`-representative can be corrected into `U ⊓ H`. -/
-- blueprint.tex profinite-cohom:functor-limit (b)/(c) — layer subgroup intersection
theorem quotOfQuot_inf_corLayerSubgroup (hVU : V ≤ U) :
    (quotOfQuot V U) ⊓ (corLayerSubgroup H V)
      = (U ⊓ H).map (QuotientGroup.mk' V) := by
  apply le_antisymm
  · rintro x ⟨hxU, hxH⟩
    -- `hxU : x ∈ U.map (mk' V)`, `hxH : x ∈ H.map (mk' V)`.
    obtain ⟨u, hu, rfl⟩ := hxU
    obtain ⟨h, hh, hhu⟩ := hxH
    -- `hhu : mk' V h = mk' V u`, so `h⁻¹ * u ∈ V ≤ U`.
    have hmem : h⁻¹ * u ∈ V := by
      have hcopy := hhu
      rwa [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hcopy
    -- Then `u = h * (h⁻¹ * u)` with `h ∈ H` and `h⁻¹ * u ∈ V ≤ U`, so `h ∈ U`.
    have hhU : h ∈ U := by
      have : h = u * (h⁻¹ * u)⁻¹ := by group
      rw [this]
      exact U.mul_mem hu (U.inv_mem (hVU hmem))
    refine ⟨h, ⟨hhU, hh⟩, ?_⟩
    simpa [QuotientGroup.mk'_apply, QuotientGroup.eq] using hhu
  · refine le_inf ?_ ?_
    · exact Subgroup.map_mono inf_le_left
    · exact Subgroup.map_mono inf_le_right

omit [U.Normal] in
/-- The subgroup `((U.subgroupOf H).map (mk' (V.subgroupOf H)))` of
`↥H ⧸ (V.subgroupOf H)`, pushed forward by `corLayerEquiv H V`, is exactly
`(quotOfQuot V U).subgroupOf (corLayerSubgroup H V)`.  This is the compatibility
`he` feeding `QuotientGroup.congr`. -/
-- blueprint.tex profinite-cohom:functor-limit (b)/(c) — layer subgroup transport
theorem corLayerEquiv_map_layer (hVU : V ≤ U) :
    ((U.subgroupOf H).map (QuotientGroup.mk' (V.subgroupOf H))).map
        (corLayerEquiv H V).toMonoidHom
      = (quotOfQuot V U).subgroupOf (corLayerSubgroup H V) := by
  -- Both sides are subgroups of `corLayerSubgroup H V`; compare after `subtype`.
  apply Subgroup.map_subtype_inj.mp
  rw [Subgroup.subgroupOf_map_subtype, Subgroup.map_map, subtype_comp_corLayerEquiv,
    Subgroup.map_map, restrictionQuotientMap_comp_mk', ← Subgroup.map_map,
    Subgroup.subgroupOf_map_subtype]
  -- Now goal: `(U ⊓ H).map (mk' V) = quotOfQuot V U ⊓ corLayerSubgroup H V`.
  rw [quotOfQuot_inf_corLayerSubgroup H V U hVU]


/-- **The layer bridge group iso** identifying the doubly-layered finite-quotient
group with the single-layer profinite group, `for V ≤ U`:

  `↥(corLayerSubgroup H V) ⧸ ((quotOfQuot V U).subgroupOf (corLayerSubgroup H V))`
    `≃* ↥H ⧸ (U.subgroupOf H)`.

Built from the second-isomorphism layer iso `corLayerEquiv H V` (via
`QuotientGroup.congr`) and Noether's third isomorphism theorem
`QuotientGroup.quotientQuotientEquivQuotient` for `V.subgroupOf H ≤ U.subgroupOf H`. -/
-- blueprint.tex profinite-cohom:functor-limit (b)/(c) — layer bridge group iso
noncomputable def layerBridgeEquiv (hVU : V ≤ U) :
    haveI : (quotOfQuot V U).Normal :=
      (inferInstance : U.Normal).map (QuotientGroup.mk' V) (QuotientGroup.mk'_surjective V)
    (↥(corLayerSubgroup H V) ⧸ ((quotOfQuot V U).subgroupOf (corLayerSubgroup H V)))
      ≃* (↥H ⧸ (U.subgroupOf H)) :=
  haveI : (quotOfQuot V U).Normal :=
    (inferInstance : U.Normal).map (QuotientGroup.mk' V) (QuotientGroup.mk'_surjective V)
  ((QuotientGroup.congr _ _ (corLayerEquiv H V)
      (corLayerEquiv_map_layer H V U hVU)).symm).trans
    (QuotientGroup.quotientQuotientEquivQuotient (V.subgroupOf H) (U.subgroupOf H)
      (Subgroup.subgroupOf_mono H hVU))

end LayerBridge

end ContinuousCohomology
