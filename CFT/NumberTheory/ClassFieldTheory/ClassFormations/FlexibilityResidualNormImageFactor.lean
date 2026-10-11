/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityUNCarrierBridge

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DegreeZeroFlexibility

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNormsCoherence


/-!
# Residual-rep factorisation of the UN inclusion through the residual norm-image

This module is the **residual-rep analogue** of the UN-side per-`V` factorisation
through `layerNormImageRep`.  The residual-rep norm-image defs+helpers
(`residualNormImageRep`, `residualNormImageSubtype`, `unInclusion`,
`range_flexibilityResidualTransitionHomology_le_residualNormImage`, …) now live in
`FlexibilityUNCarrierBridge.lean` (relocated there to break an import cycle); this
module adds the factorisation of the residual embedding `unInclusion F U` through
the residual norm-image inclusion `residualNormImageSubtype F hVU`, which needs the
extra coherence `layerUniversalNorms_le_map_layerNormTransition` from
`LayerUniversalNormsCoherence.lean` (hence the separate module).

Mathematical content (`\label{cf:flexibility}` homology-carrier norm-image core,
`i ≤ -2`, `\label{cf:universal-norms-lc}`).
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {A : Rep.{u} k G}

-- blueprint.tex cf:flexibility (UN_U ↪ N_{U/V} A(V) ↪ A(U), i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
omit [TotallyDisconnectedSpace G] in
/-- **Every universal norm at level `U` lies in the residual norm image `N_{U/V} A(V)`**
(`\label{cf:universal-norms-lc}`).  For a level-compact `A` and `V ≤ U`, the image
of a universal norm `a ∈ UN_U(A)` under the UN inclusion `unInclusion F U : UN_U ↪ A(U)`
lies in `LinearMap.range (F.residualNormTransitionMap hVU)`.

This is the residual refinement of `F.layerUniversalNorms_le U`: the naive witness
from `mem_layerUniversalNorms` only lands in `A^V`, so to force the norm
witness into `A(V) = F.sub V` we route through the coherence
`layerUniversalNorms_le_map_layerNormTransition` (universal norms are norms of
universal norms) — genuinely requiring `IsLevelCompact A` — followed by
`F.layerUniversalNorms_le V : layerUniversalNorms A V ≤ F.sub V`. -/
theorem layerUniversalNorms_le_range_residualNormTransitionMap (F : FlexibleFamily A)
    (hlc : IsLevelCompact A) {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (a : layerUniversalNorms A U) :
    Submodule.inclusion (F.layerUniversalNorms_le U) a
      ∈ LinearMap.range (F.residualNormTransitionMap hVU) := by
  have hVUon : V ≤ U := fun ⦃x⦄ hx => hVU hx
  have hstep := layerUniversalNorms_le_map_layerNormTransition (A := A) hlc hVUon
  obtain ⟨c, hc, hca⟩ := Submodule.mem_map.mp (hstep a.2)
  refine ⟨⟨c, F.layerUniversalNorms_le V hc⟩, ?_⟩
  apply Subtype.ext
  -- BUMP (bump-final-green-16): `rw` no longer unifies the anonymous-constructor witness
  -- `⟨c, _⟩ : ↥(F.sub V)` with the lemma's `(F.residualRep V).V` (BUMP.md A.1, translation 1):
  -- instantiate the lemma and close by `Eq.trans` at `default`.
  exact (F.residualNormTransitionMap_coe hVU ⟨c, F.layerUniversalNorms_le V hc⟩).trans hca

/-- **Residual analogue of `unInclusion`**: the UN inclusion `UN_U ↪ A(U)` factors
through the residual norm-image subrepresentation `N_{U/V} A(V) ↪ A(U)`, giving a
`G ⧸ U`-morphism `UN_U ⟶ N_{U/V} A(V)` obtained by corestricting `unInclusion F U`
via `layerUniversalNorms_le_range_residualNormTransitionMap`.

Mirror of `unInclusion_comp_inclusion` on the residual side.  Unlike the UN-side
inclusion, this carries the genuinely required extra hypothesis `IsLevelCompact A`
(the containment `UN_U ⊆ N_{U/V} A(V)` is the relative `cf:universal-norms-lc`
surjectivity, false for general non-compact `A`) — this is a required hypothesis,
not a strengthening. -/
-- blueprint.tex cf:flexibility (UN_U ↪ N_{U/V} A(V), i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
@[implicit_reducible]
noncomputable def unNormImageInclusion (F : FlexibleFamily A) (hlc : IsLevelCompact A)
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    layerUniversalNormsRep A U ⟶ residualNormImageRep F hVU :=
  Rep.ofHom ⟨LinearMap.codRestrict
      (LinearMap.range (F.residualNormTransitionMap hVU))
      (Submodule.inclusion (F.layerUniversalNorms_le U))
      (layerUniversalNorms_le_range_residualNormTransitionMap F hlc hVU),
    fun _ => rfl⟩

omit [TotallyDisconnectedSpace G] in
/-- **Factorisation of the UN inclusion through the residual norm-image inclusion**
(`\label{cf:flexibility}`, `\label{cf:universal-norms-lc}`, `i ≤ -2`): the residual
embedding `unInclusion F U : UN_U ↪ A(U)` factors as
`UN_U ↪ N_{U/V} A(V) ↪ A(U)`.  Residual analogue of `unInclusion_comp_inclusion`. -/
-- blueprint.tex cf:flexibility (UN_U ↪ N_{U/V} A(V) ↪ A(U), i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem unInclusion_eq_unNormImageInclusion_comp (F : FlexibleFamily A)
    (hlc : IsLevelCompact A) {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    unInclusion F U
      = unNormImageInclusion F hlc hVU ≫ residualNormImageSubtype F hVU := by
  apply Rep.hom_ext
  ext a
  rfl

end ClassFieldTheory
