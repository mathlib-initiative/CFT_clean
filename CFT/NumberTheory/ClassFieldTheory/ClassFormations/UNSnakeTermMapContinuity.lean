/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.InvariantsCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompactMap

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CoeffFiltrationHomologyCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeLayer

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormLimits

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormColumns


/-!
# Part 9: the two missing term-map continuity inputs for the terminal deg-0 snake

The section-free snake-descent continuity engine `moduleCat_snakeInput_δ_continuous`
(`SnakeInputDeltaContinuity.lean`) consumes, among its term data, continuity of the
bottom-row mono `D.L₂.f = (Rep.invariantsFunctor k G).map i` and of the middle
vertical `D.v₁₂.τ₂ = ofHom (unLayerNorm A U)`.  A library search found no named
continuity lemma for either the invariants-functor map or `unLayerNorm` from the
coefficient topology into `invariantsTopology`; these are the genuinely missing
analytic inputs supplied here.

## Main results

* `ClassFieldTheory.invariantsFunctor_map_continuous` — the invariants-functor
  map `(Rep.invariantsFunctor k G).map i : C'^G → C^G` is continuous for
  `invariantsTopology`, from the "with continuous maps" datum
  `hi : IsContinuousFixedMap hA' hA i`.
  -- blueprint.tex cf:tate-les-lc(i) (bottom-row mono `D.L₂.f` continuity)

* `ClassFieldTheory.unLayerNorm_continuous` — the level-`U` norm
  `unLayerNorm A U : \UN_U(A) → A^G` is continuous from
  `layerUniversalNormsCoeffTopology` into `invariantsTopology`.
  -- blueprint.tex cf:tate-les-lc(i) (middle vertical `D.v₁₂.τ₂` continuity)

Both use `invariantsTopology` as transported from the top level-compact layer
`C^⊤` along `invariantsHomeomorph` (`InvariantsCompact.lean`): the invariants map
restricts the top-layer coefficient map `fixedRepMap i ⊤` (continuous by
`continuous_fixedRepMap hi`), and `unLayerNorm` is the composite of the inclusion
`\UN_U(A) ↪ A^U` with the norm `layerNormToTop` into the top layer.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **Continuity of the invariants-functor map** `(Rep.invariantsFunctor k G).map i`,
i.e. `C'^G → C^G`, `x ↦ i.hom x`, for the compact Hausdorff topology
`invariantsTopology` transported from the top level-compact layer `C^⊤`.

Through the homeomorphism `invariantsHomeomorph` (`InvariantsCompact.lean`), which
identifies `C^G = invariants A.ρ` with the top layer `C^⊤ = invSub A ⊤` without
changing underlying vectors, the invariants map is precisely the top-layer
coefficient map `fixedRepMap A' A i ⊤` (`fixedRepMap_val`), which is continuous by
the "with continuous maps" datum `hi : IsContinuousFixedMap hA' hA i`
(`continuous_fixedRepMap`).  So the invariants map is continuous, being the
conjugate of a continuous map by two homeomorphisms. -/
-- blueprint.tex cf:tate-les-lc(i) (bottom-row mono `D.L₂.f` continuity, ~7455–7470)
theorem invariantsFunctor_map_continuous {A' A : Rep k G} (hA' : IsLevelCompact A')
    (hA : IsLevelCompact A) {i : A' ⟶ A} (hi : IsContinuousFixedMap hA' hA i) :
    @Continuous _ _ (invariantsTopology hA') (invariantsTopology hA)
      ⇑((Rep.invariantsFunctor k G).map i).hom := by
  let tG' := invariantsTopology hA'
  let tG := invariantsTopology hA
  let tT' := hA'.topology (⊤ : OpenSubgroup G)
  let tT := hA.topology (⊤ : OpenSubgroup G)
  -- the top-layer coefficient map `fixedRepMap i ⊤`, continuous by `hi`
  have hfix : @Continuous _ _ tT' tT
      ⇑(fixedRepMap A' A i topOpenNormal.toSubgroup).hom.toLinearMap :=
    continuous_fixedRepMap hi topOpenNormal
  -- the conjugate `(invariantsHomeomorph hA).symm ∘ fixedRepMap ∘ invariantsHomeomorph hA'`
  have hconj : @Continuous _ _ tG' tG
      (⇑(invariantsHomeomorph hA).symm ∘
        (⇑(fixedRepMap A' A i topOpenNormal.toSubgroup).hom.toLinearMap ∘
          ⇑(invariantsHomeomorph hA'))) :=
    (invariantsHomeomorph hA).symm.continuous.comp
      (hfix.comp (invariantsHomeomorph hA').continuous)
  -- both sides have underlying `A`-value `i.hom (x : A')`; the identifications are
  -- all `rfl` on underlying vectors (`ofEq`, `codRestrict`, `fixedRepMap_val`).
  refine hconj.congr (fun x => ?_)
  apply Subtype.ext
  rfl

/-- **Continuity of the level-`U` norm** `unLayerNorm A U : \UN_U(A) → A^G`,
`x ↦ N_{G/U} x`, from the coefficient topology `layerUniversalNormsCoeffTopology`
on `\UN_U(A)` into `invariantsTopology` on `A^G = invariants A.ρ`.

`unLayerNorm A U` sends `x ∈ \UN_U(A) ⊆ A^U` to `N_{G/U} x = layerNorm A U x`
(`unLayerNorm_coe`).  Through `invariantsHomeomorph` this is the composite of the
inclusion `\UN_U(A) ↪ A^U` (`continuous_induced_dom`, since
`layerUniversalNormsCoeffTopology` is induced by `Subtype.val`) with the norm into
the top layer `layerNormToTop` (continuous by `layerNormToTop_continuous`). -/
-- blueprint.tex cf:tate-les-lc(i) (middle vertical `D.v₁₂.τ₂` continuity, ~7455–7470)
theorem unLayerNorm_continuous {A : Rep k G} (hA : IsLevelCompact A)
    (U : OpenNormalSubgroup G) :
    @Continuous _ _ (layerUniversalNormsCoeffTopology hA U) (invariantsTopology hA)
      ⇑(ModuleCat.ofHom (unLayerNorm A U)).hom := by
  let tUN := layerUniversalNormsCoeffTopology hA U
  let tG := invariantsTopology hA
  let tU := hA.topology U.toOpenSubgroup
  let tT := hA.topology (⊤ : OpenSubgroup G)
  rw [ModuleCat.hom_ofHom]
  -- the inclusion `\UN_U(A) ↪ A^U`, continuous since the coefficient topology is
  -- induced by it
  have hincl : @Continuous _ _ tUN tU
      (fun x : ↥(layerUniversalNorms A U) => (x : Rep.quotientToInvariants A U.toSubgroup)) :=
    continuous_induced_dom
  -- `invariantsHomeomorph hA ∘ unLayerNorm A U = layerNormToTop U ∘ inclusion`, all
  -- identifications `rfl` on underlying vectors (`ofEq`, `codRestrict`, norm coe).
  have hconj := (invariantsHomeomorph hA).symm.continuous.comp
    ((layerNormToTop_continuous hA U).comp hincl)
  refine hconj.congr (fun x => ?_)
  apply Subtype.ext
  rw [unLayerNorm_coe]
  rfl

end ClassFieldTheory
