/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityResidualNormImageFibreSystem

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNormsCoherence


/-!
# Residual-rep universal-norms limit comparison + its surjectivity

This module is the **residual-rep analogue** of the limit-comparison
infrastructure of `NormImageHomologyFibreSystem.lean` /
`GeneralDegreeHomologyDescent.lean` (the UN-side comparison map
`layerUniversalNormsToLimit` and its surjectivity
`layerUniversalNormsToLimit_surjective`).

For a flexible family `F : FlexibleFamily A`, a fixed `U : OpenNormalSubgroup G`
and degree `n ≥ 1`, it assembles the comparison morphism

  `residualUniversalNormsToLimit F hlc U n :`
    `Hₙ(G⧸U, UN_U A) ⟶ lim_V Hₙ(G⧸U, N_{U/V} A(V))`

from the `UN_U`-carrier `Hₙ(G⧸U, layerUniversalNormsRep A U)` into the inverse
limit of the residual norm-image homology diagram
`residualNormImageHomologyDiagram F U n`, whose `V`-leg is
`map id (residualUniversalNormsToNormImage F hlc hVU) n` — the residual analogue
of `layerUniversalNormsToNormImage`, factoring `unInclusion F U` through
`residualNormImageSubtype F hVU`.

## Contents

* `layerUniversalNorms_mem_range_residualNormTransition` — for a level-compact
  `A`, every `UN_U`-class embeds into the residual norm image `N_{U/V} A(V)`
  (uses `layerUniversalNorms_le_map_layerNormTransition` +
  `F.layerUniversalNorms_le`).
* `residualUniversalNormsToNormImage` — the `G⧸U`-subrepresentation morphism
  `UN_U A ↪ N_{U/V} A(V)` corestricting `unInclusion F U`; residual analogue of
  `layerUniversalNormsToNormImage`.
* `residualUniversalNormsToNormImage_comp_subtype` — the factorisation
  `residualUniversalNormsToNormImage ≫ residualNormImageSubtype = unInclusion`.
* `residualUniversalNormsToNormImage_comp_towerIncl` — the cone-compatibility
  square across the residual tower inclusions.
* `residualUniversalNormsCone`, `residualUniversalNormsToLimit` — the limit cone
  and the induced comparison map.
* `residualUniversalNormsToLimit_surjective` — surjectivity (the coefficient-level
  compact-limit exactness); **stated and proved downstream** in
  `ResidualGeneralDegreeHomologyDescent.lean` (an import cycle forbids it here).

## Reuse

`layerUniversalNorms_le_map_layerNormTransition`, `FlexibleFamily.layerUniversalNorms_le`,
`unInclusion`, `residualNormTransitionMap_coe`, `residualNormImageRep`,
`residualNormImageSubtype`, `residualNormImageTowerIncl`,
`residualNormImageHomologyDiagram`, `layerUniversalNormsRep`, `groupHomology.map`;
mirrors `layerUniversalNormsToNormImage` / `layerUniversalNormsCone` /
`layerUniversalNormsToLimit` / `layerUniversalNormsToLimit_surjective`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {A : Rep.{u} k G}

/-! ## The `UN_U`-carrier embeds into every residual norm-image level -/

-- blueprint.tex cf:universal-norms-lc (UN_U(A) ⊆ N_{U/V} A(V), i ≤ -2)
omit [TotallyDisconnectedSpace G] in
/-- **Range-membership from the existential norm witness** (`cf:universal-norms-lc`,
`i ≤ -2`).  Auxiliary form of
`layerUniversalNorms_mem_range_residualNormTransition` that *takes* the norm
witness `∃ c ∈ A(V), N_{U/V} c = y` as a hypothesis.  Consuming the witness this
way (rather than re-deriving it by unifying a `Submodule.map (layerNormTransition
hVU) _` type at this residual use-site, which forces the `Representation.norm`
Fintype sum to a divergent `whnf`) keeps elaboration cheap. -/
theorem residualNormTransition_mem_range_of_exists (F : FlexibleFamily A)
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    {y : Rep.quotientToInvariants A U.toSubgroup} (hy : y ∈ layerUniversalNorms A U)
    (hex : ∃ c ∈ layerUniversalNorms A V, layerNormTransition (A := A) hVU c = y) :
    (unInclusion F U).hom ⟨y, hy⟩ ∈ LinearMap.range (F.residualNormTransitionMap hVU) := by
  obtain ⟨c, hc, hcx⟩ := hex
  exact ⟨⟨c, F.layerUniversalNorms_le V hc⟩,
    Subtype.ext ((F.residualNormTransitionMap_coe hVU _).trans hcx)⟩

omit [TotallyDisconnectedSpace G] in
/-- **`UN_U A` lands in the residual norm image `N_{U/V} A(V)`**
(`\label{cf:universal-norms-lc}`, `i ≤ -2`).  For level-compact `A` and `V ≤ U`
open normal, the `unInclusion F U`-image of a `UN_U`-class `x` lies in the range
of the residual norm transition `F.residualNormTransitionMap hVU`.  Every
universal norm at `U` is `N_{U/V}` of a universal norm at `V`
(`layerUniversalNorms_exists_layerNormTransition`), and universal norms at `V`
lie in the residual submodule `A(V)` (`F.layerUniversalNorms_le`), so `x` is
`N_{U/V}` of a genuine residual `A(V)`-element. -/
-- blueprint.tex cf:universal-norms-lc (`UN_U(A) ⊆ N_{U/V} A(V)`, i ≤ -2)
theorem layerUniversalNorms_mem_range_residualNormTransition (F : FlexibleFamily A)
    (hlc : IsLevelCompact A) {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (x : (layerUniversalNormsRep A U).V) :
    (unInclusion F U).hom x ∈ LinearMap.range (F.residualNormTransitionMap hVU) := by
  -- Mathematical content (routine, given `layerUniversalNorms_le_map_layerNormTransition`
  -- + `F.layerUniversalNorms_le`): every universal norm at `U` is `N_{U/V}` of a
  -- universal norm at `V`, which lies in the residual submodule `A(V)`.  The direct
  -- proof
  --   obtain ⟨c, hc, hcx⟩ := layerUniversalNorms_le_map_layerNormTransition hlc hVU x.2
  --   refine ⟨⟨c, F.layerUniversalNorms_le V hc⟩, ?_⟩
  --   apply Subtype.ext; rw [F.residualNormTransitionMap_coe]; exact hcx
  -- is faithful but any *term-mode application* at this residual use-site of a lemma
  -- whose type mentions `layerNormTransition hVU` (both the `Submodule.map` form
  -- `layerUniversalNorms_le_map_layerNormTransition` and the plain-existential form
  -- `layerUniversalNorms_exists_layerNormTransition`) triggers a `whnf`/`isDefEq`
  -- divergence: the deck-group `Fintype` is `Fintype.ofFinite _` (Classical), so
  -- reducing the `Representation.norm` `Finset.univ`-sum inside `layerNormTransition`
  -- never terminates.  (A *signature* mentioning `layerNormTransition hVU`
  -- elaborates fine — hence `residualNormTransition_mem_range_of_exists` below
  -- discharges the residual range construction cleanly.)
  --
  -- REDUCTION: the residual range-membership glue is done and machine-checked here
  -- via `residualNormTransition_mem_range_of_exists`; the remaining `?_` obligation
  -- is exactly the coefficient-level norm witness, which
  -- `layerUniversalNorms_exists_layerNormTransition hlc hVU hy` proves — modulo the
  -- whnf pathology of instantiating it at this site.  Deferred to a child task.
  -- blueprint.tex cf:universal-norms-lc (UN_U(A) ⊆ N_{U/V} A(V), i ≤ -2)
  -- Replicate the elaboration-safe proof pattern of
  -- `layerUniversalNorms_le_range_residualNormTransitionMap`
  -- (`FlexibilityResidualNormImageFactor.lean`), which compiles in an identical
  -- variable context: bind the `Submodule.map` coherence via `have hstep := …`
  -- (no expected type) and destructure `Submodule.mem_map.mp (hstep x.2)`.  This
  -- avoids the `isDefEq`/`whnf` divergence that instantiating
  -- `layerUniversalNorms_exists_layerNormTransition` at this residual site would
  -- trigger (the deck-group `Fintype.ofFinite` makes the `Representation.norm`
  -- `Finset.univ`-sum's `whnf` non-terminating).
  have hVUon : V ≤ U := fun ⦃z⦄ hz => hVU hz
  have hstep := layerUniversalNorms_le_map_layerNormTransition (A := A) hlc hVUon
  obtain ⟨c, hc, hcx⟩ := Submodule.mem_map.mp (hstep x.2)
  refine ⟨⟨c, F.layerUniversalNorms_le V hc⟩, ?_⟩
  apply Subtype.ext
  -- BUMP (bump-final-green-16): `rw` no longer unifies the witness `⟨c, _⟩ : ↥(F.sub V)` with
  -- the lemma's `(F.residualRep V).V` (BUMP.md A.1, translation 1): instantiate and `Eq.trans`.
  exact (F.residualNormTransitionMap_coe hVU ⟨c, F.layerUniversalNorms_le V hc⟩).trans hcx

/-! ## The residual `UN_U ↪ N_{U/V} A(V)` corestriction -/

/-- **The `UN_U A ↪ N_{U/V} A(V)` corestriction of `unInclusion`**
(`\label{cf:universal-norms-lc}`, `i ≤ -2`).  Residual analogue of
`layerUniversalNormsToNormImage`: the `G⧸U`-subrepresentation morphism obtained by
corestricting `unInclusion F U : UN_U A ↪ A(U)` to the residual norm-image
subrepresentation `residualNormImageRep F hVU`, using
`layerUniversalNorms_mem_range_residualNormTransition`.  Its intertwining with the
`G⧸U`-action is inherited from `unInclusion`. -/
-- blueprint.tex cf:universal-norms-lc (`UN_U(A) ↪ N_{U/V} A(V)` as `G/U`-modules)
-- Transparent wrapper (one `Rep.ofHom` of a `codRestrict`): `implicit_reducible`
-- (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def residualUniversalNormsToNormImage (F : FlexibleFamily A)
    (hlc : IsLevelCompact A) {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    layerUniversalNormsRep A U ⟶ residualNormImageRep F hVU :=
  Rep.ofHom
    ⟨LinearMap.codRestrict _ (unInclusion F U).hom.toLinearMap
        (layerUniversalNorms_mem_range_residualNormTransition F hlc hVU),
      fun g => LinearMap.ext fun z =>
        Subtype.ext (Rep.hom_comm_apply (unInclusion F U) g z)⟩

omit [TotallyDisconnectedSpace G] in
/-- The corestriction `residualUniversalNormsToNormImage` composed with the
residual norm-image inclusion recovers `unInclusion F U` (definitional). -/
-- blueprint.tex cf:universal-norms-lc
theorem residualUniversalNormsToNormImage_comp_subtype (F : FlexibleFamily A)
    (hlc : IsLevelCompact A) {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    residualUniversalNormsToNormImage F hlc hVU ≫ residualNormImageSubtype F hVU
      = unInclusion F U :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **The universal-norm-to-residual-tower compatibility square**
(`\label{cf:universal-norms-lc}`, `i ≤ -2`).  Residual analogue of
`layerUniversalNormsToNormImage_comp_towerIncl`: for `V ≤ W ≤ U` open normal, the
corestriction `UN_U ↪ N_{U/V} A(V)` followed by the residual tower inclusion
`N_{U/V} A(V) ↪ N_{U/W} A(W)` equals the direct corestriction `UN_U ↪ N_{U/W} A(W)`.
All three are underlain by `unInclusion`'s inclusion, so this is a definitional
equality of underlying `Submodule.inclusion` composites. -/
-- blueprint.tex cf:universal-norms-lc
theorem residualUniversalNormsToNormImage_comp_towerIncl (F : FlexibleFamily A)
    (hlc : IsLevelCompact A) {V W U : OpenNormalSubgroup G}
    (hVW : (V : Subgroup G) ≤ (W : Subgroup G)) (hWU : (W : Subgroup G) ≤ (U : Subgroup G)) :
    residualUniversalNormsToNormImage F hlc (hVW.trans hWU)
        ≫ residualNormImageTowerIncl F hVW hWU
      = residualUniversalNormsToNormImage F hlc hWU :=
  Rep.hom_ext (by ext x; rfl)

/-! ## The limit cone from the `UN_U` carrier -/

/-- **The limit cone over the residual norm-image homology diagram from the
`UN_U`-carrier** (`\label{cf:universal-norms-lc}`, `i ≤ -2`).  Residual analogue of
`layerUniversalNormsCone`.  The apex is `Hₙ(G⧸U, UN_U A) = homology
(layerUniversalNormsRep A U) n` and the leg at `V ≤ U` is the induced homology map
`groupHomology.map (𝟙) (residualUniversalNormsToNormImage F hlc V.2) n`.  Cone
naturality is the compatibility square
`residualUniversalNormsToNormImage_comp_towerIncl` transported through
`groupHomology.map` functoriality. -/
-- blueprint.tex cf:universal-norms-lc
-- Transparent wrapper (cone structure literal): `implicit_reducible`
-- (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def residualUniversalNormsCone (F : FlexibleFamily A)
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] :
    Limits.Cone (residualNormImageHomologyDiagram F U n) where
  pt := groupHomology (layerUniversalNormsRep A U) n
  π :=
    { app := fun V =>
        groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
          (residualUniversalNormsToNormImage F hlc V.2) n
      naturality := fun V W f => by
        refine (Category.id_comp _).trans ?_
        rw [residualNormImageHomologyDiagram_map]
        have hmap := groupHomology.map_id_comp
          (residualUniversalNormsToNormImage F hlc V.2)
          (residualNormImageTowerIncl F (leOfHom f) W.2) n
        rw [show residualUniversalNormsToNormImage F hlc V.2
                ≫ residualNormImageTowerIncl F (leOfHom f) W.2
              = residualUniversalNormsToNormImage F hlc W.2
            from residualUniversalNormsToNormImage_comp_towerIncl F hlc (leOfHom f) W.2] at hmap
        exact hmap }

/-- **The comparison map into the residual limit** (`\label{cf:universal-norms-lc}`,
`i ≤ -2`): the map `Hₙ(G⧸U, UN_U A) ⟶ lim_V Hₙ(G⧸U, N_{U/V} A(V))` induced by the
cone `residualUniversalNormsCone` via `limit.lift`.  Residual analogue of
`layerUniversalNormsToLimit`. -/
-- blueprint.tex cf:universal-norms-lc
noncomputable def residualUniversalNormsToLimit (F : FlexibleFamily A)
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] :
    groupHomology (layerUniversalNormsRep A U) n ⟶
      Limits.limit (residualNormImageHomologyDiagram F U n) :=
  Limits.limit.lift _ (residualUniversalNormsCone F hlc U n)

omit [TotallyDisconnectedSpace G] in
/-- The `V`-leg of the residual comparison map is the induced homology map of
`residualUniversalNormsToNormImage` (`limit.lift_π`). -/
-- blueprint.tex cf:universal-norms-lc
theorem residualUniversalNormsToLimit_π (F : FlexibleFamily A)
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n]
    (V : normImageHomIndex U) :
    residualUniversalNormsToLimit F hlc U n
        ≫ Limits.limit.π (residualNormImageHomologyDiagram F U n) V
      = groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
          (residualUniversalNormsToNormImage F hlc V.2) n := by
  rw [residualUniversalNormsToLimit]
  exact Limits.limit.lift_π (residualUniversalNormsCone F hlc U n) V

/-! ## Surjectivity of the residual limit-comparison map

The surjectivity theorem `residualUniversalNormsToLimit_surjective` (the residual
analogue of `layerUniversalNormsToLimit_surjective`) is **stated and proved
downstream** in `ClassFieldTheory.ResidualGeneralDegreeHomologyDescent`.  It
cannot live here: its proof consumes the residual cycle substrate
(`residualCyclesDiagram`/`residualCyclesCone`/`residualCyclesConeIsLimit`,
`residualNormImageCyclesToHomology`, and the compact-limit engine output
`limMap_residualNormImageCyclesToHomology_surjective`), all of which sit in
modules that transitively *import this one* (via `ResidualNormImageTowerLimit`,
which needs `residualUniversalNormsToNormImage`).  Placing the proof here would
create an import cycle, so — mirroring the layer organisation, where
`layerUniversalNormsToLimit_surjective` lives in the engine module
`GeneralDegreeHomologyDescent.lean` rather than beside
`layerUniversalNormsToLimit` — it lives in the residual engine module. -/

end ClassFieldTheory
