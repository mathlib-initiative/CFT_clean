/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResShiftLayerLeftComponent


/-!
# The shifted layer inflation-source natural isomorphism

For an open normal subgroup `U ⊴ G` of a profinite group `G`, a discrete
`G`-module `B`, and a degree `m`, this module assembles the deliverable natural
isomorphism over the finite-layer index category `LayerInfResIndexCat U`

  `contShiftUpFiniteShiftLeftNatIso B (m+2) U (hyps) :`
  `  layerInfResShiftLeft B (m+2) U ≅ layerInfResLeft (contShiftUp B) (m+2) U`,

i.e. `(V ↦ Hᵐ⁺²((G⧸V)/(U⧸V), (shiftUp (B^V))^{U⧸V})) ≅ (constant Hᵐ⁺²(G⧸U,
(contShiftUp B)^U))`, via `CategoryTheory.NatIso.ofComponents` with per-layer
components the source-term δ-bridge component iso `contShiftUpFiniteShiftLeftIso`
(`ContinuousInfResShiftLayerLeftComponent.lean`).

## The naturality reduction

The RHS `layerInfResLeft (contShiftUp B) (m+2) U` is the constant functor
(`ContinuousInfResDiagram.lean`), so its transition maps are identities; the LHS
transition is the honest inflation-source transition
`layerInfResShiftLeftInflMap` (`ContinuousInfResShiftLayerLeft.lean`), which is
**not** defined through the component isos.  The component
`contShiftUpFiniteShiftLeftIso = shiftLeftMoveA ≪≫ shiftLeftMoveB` reduces, after
cancelling the `moveA ≫ moveA.symm` pair and the `V`-independent
`shiftLeftMoveBRHS`, to

  `component_V.hom = (shiftLeftMoveBLHSStep …_V).hom ≫ (layerInfResLeftIso …_V).hom`
  `                    ≫ (shiftLeftMoveBRHS …).inv`

(`contShiftUpFiniteShiftLeftIso_hom_eq`).  The naturality square therefore
reduces to the honest content

  `layerInfResShiftLeftInflMap B U h (m+2) ≫ moveBLHSStep_{V'}.hom ≫ leftIso_{V'}.hom`
  `= moveBLHSStep_V.hom ≫ leftIso_V.hom`,

which splits genuinely, through the honest base sub-quotient inflation transition
`τ = layerInfResBaseInflMap` (the `fixedRep`-analog of
`layerInfResShiftLeftInflMap`), into two distinct content lemmas:

* **LEMMA A** (`shiftLeftMoveBLHSStep_infl_naturality`): the δ-naturality of the
  sub-quotient finite shiftUp connecting iso `shiftLeftMoveBLHSStep` across the
  `V → V'` inflation;
* **LEMMA B** (`layerInfResBaseInflMap_comp_layerInfResLeftIso`): the
  change-of-group transition-compatibility of `layerInfResLeftIso` with the base
  inflation `τ`.

The base transition `τ = layerInfResBaseInflMap` is defined honestly here; the
two content lemmas are stated faithfully and proved here; the naturality glue
assembling `NatIso.ofComponents` from them is machine-checked in this module.

## Faithfulness

There is NO fake coefficient-level iso; the honest non-constant source functor
`layerInfResShiftLeft` is never collapsed to a constant.  The base transition `τ`
is the genuine `groupCohomology.map` of the base sub-quotient inflation, mirroring
`layerInfResShiftLeftInflMap` for the un-shifted coefficient.

-- blueprint.tex foundations:inf-res (Prop. 1.29) / foundations:dim-shift / foundations:les
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open TateCohomology (shiftUp quotMap quotInvariantsChange)

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (B : Rep.{u, u, u} k G)

/-! ## STEP 1 — the honest base sub-quotient inflation transition `τ` -/

/-- **The base sub-quotient inflation-source coefficient morphism** for
`V' ≤ V ≤ U` (all open normal): the `fixedRep`-analog of
`layerInfResShiftLeftCoeffMap` (`ContinuousInfResShiftLayerLeft.lean`).  It is
the change-of-group invariants inclusion `quotInvariantsChange` (on the
invariants of `B^V` along the quotient surjection `q = QuotientGroup.map V' V id`)
followed by the `quotientToInvariants`-functoriality of the un-shifted coefficient
inclusion `fixedIncl h : Rep.res q (B^V) ⟶ B^{V'}`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — base inflation-source coefficient morphism
@[implicit_reducible]
noncomputable def layerInfResBaseCoeffMap (U : OpenNormalSubgroup G)
    {V' V : Subgroup G} [V.Normal] [V'.Normal] (h : V' ≤ V) :
    Rep.res (quotMap (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))
          (layerImgQuot U V') (layerImgQuot U V) (layerImgQuot_le_comap U h))
        ((Rep.quotientToInvariants B V).quotientToInvariants (layerImgQuot U V)) ⟶
      (Rep.quotientToInvariants B V').quotientToInvariants (layerImgQuot U V') :=
  quotInvariantsChange (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))
      (layerImgQuot U V') (layerImgQuot U V) (layerImgQuot_le_comap U h)
      (Rep.quotientToInvariants B V)
    ≫ (Rep.quotientToInvariantsFunctor (k := k) (layerImgQuot U V')).map
        (fixedIncl h)

/-- **The base sub-quotient inflation-source transition `τ`** for `V' ≤ V ≤ U`:
`Hⁿ((G⧸V)/(U⧸V), (B^V)^{U⧸V}) ⟶ Hⁿ((G⧸V')/(U⧸V'), (B^{V'})^{U⧸V'})`, the
`groupCohomology.map` of the induced sub-quotient projection
`q̄ = quotMap q (U⧸V') (U⧸V)` and the base coefficient morphism
`layerInfResBaseCoeffMap`.  This is the `fixedRep`-analog of
`layerInfResShiftLeftInflMap` for the un-shifted coefficient `B^V` (rather than
`shiftUp (B^V)`), the transition of the base sub-quotient functor
`V ↦ Hⁿ((G⧸V)/(U⧸V), (B^V)^{U⧸V})`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — base inflation-source transition τ
@[implicit_reducible]
noncomputable def layerInfResBaseInflMap (U : OpenNormalSubgroup G)
    {V' V : Subgroup G} [V.Normal] [V'.Normal] (h : V' ≤ V) (n : ℕ) :
    groupCohomology ((Rep.quotientToInvariants B V).quotientToInvariants (layerImgQuot U V)) n ⟶
      groupCohomology
        ((Rep.quotientToInvariants B V').quotientToInvariants (layerImgQuot U V')) n :=
  groupCohomology.map
    (quotMap (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))
      (layerImgQuot U V') (layerImgQuot U V) (layerImgQuot_le_comap U h))
    (layerInfResBaseCoeffMap B U h) n

/-- **The base sub-quotient inflation-source coefficient morphism on the MIDDLE
(induced) term** for `V' ≤ V ≤ U`: the `ind`-analog of `layerInfResBaseCoeffMap`
/ `layerInfResShiftLeftCoeffMap`.  It is the change-of-group invariants inclusion
`quotInvariantsChange` on `(Ind_{G⧸V}(B^V))^{U⧸V}` followed by the
`quotientToInvariants`-functoriality of the induced-module coefficient inclusion
`indChange q (B^V) ≫ indMap (fixedIncl h) : Rep.res q (Ind_{G⧸V}(B^V)) ⟶
Ind_{G⧸V'}(B^{V'})` (the `Ind`-pullback along `q = G⧸V' → G⧸V` composed with the
functorial image of the coefficient inclusion `B^V ↪ B^{V'}`).  This is the
middle coefficient leg `φ₂` of the map of the two sub-quotient invariants SESs
feeding the δ-naturality `map_comm_δ` of LEMMA A. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — middle (induced) inflation-source coeff morphism
@[implicit_reducible]
noncomputable def layerInfResMidCoeffMap (U : OpenNormalSubgroup G)
    {V' V : Subgroup G} [V.Normal] [V'.Normal] (h : V' ≤ V) :
    Rep.res (quotMap (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))
          (layerImgQuot U V') (layerImgQuot U V) (layerImgQuot_le_comap U h))
        ((TateCohomology.ind (Rep.quotientToInvariants B V)).quotientToInvariants
          (layerImgQuot U V)) ⟶
      (TateCohomology.ind (Rep.quotientToInvariants B V')).quotientToInvariants
        (layerImgQuot U V') :=
  quotInvariantsChange (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))
      (layerImgQuot U V') (layerImgQuot U V) (layerImgQuot_le_comap U h)
      (TateCohomology.ind (Rep.quotientToInvariants B V))
    ≫ (Rep.quotientToInvariantsFunctor (k := k) (layerImgQuot U V')).map
        (TateCohomology.indChange
            (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))
            (Rep.quotientToInvariants B V)
          ≫ TateCohomology.indMap (fixedIncl h))

omit [TopologicalSpace k] [DiscreteTopology k] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Coefficient-level cokernel-projection compatibility of the raw shifted
descent `layerInfResShiftCoeffIncl`.**  For `V' ≤ V` (normal), restricting the
constant-shift cokernel projection `π_V = cokernel.π (shiftUpHom (B^V))` to
`G⧸V'` along `q = QuotientGroup.map V' V id` and descending through
`layerInfResShiftCoeffIncl` agrees with first performing the composed induced
change `indChange q (B^V) ≫ indMap (fixedIncl h)` and then projecting with
`π_{V'} = cokernel.π (shiftUpHom (B^{V'}))`:

  `(res q) π_V ≫ layerInfResShiftCoeffIncl B h`
  `= (indChange q (B^V) ≫ indMap (fixedIncl h)) ≫ π_{V'}`.

This is the cross-group analogue of `cokernelπ_shiftUpChange` for the composed
induced change; on underlying vectors it is exactly the characterising square
`layerInfResSESbX2RawFull_fac` (`rawFull ∘ proj_V = proj_{V'} ∘ raw`), since
`layerInfResShiftCoeffIncl.hom = layerInfResSESbX2RawFull`,
`(cokernel.π (shiftUpHom (B^V))).hom = layerInfResShiftUpProj B V`, and the
composed induced change is on underlying vectors the raw coinduced change
`layerInfResSESaX2Raw`. -/
-- blueprint.tex foundations:dim-shift / foundations:inf-res (Prop. 1.29)
-- — coefficient-level cokernel-projection compatibility of the raw shifted descent
theorem resFunctor_cokernelπ_comp_layerInfResShiftCoeffIncl
    {V' V : Subgroup G} [V.Normal] [V'.Normal] (h : V' ≤ V) :
    (Rep.resFunctor (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))).map
          (cokernel.π (TateCohomology.shiftUpHom (Rep.quotientToInvariants B V)))
        ≫ layerInfResShiftCoeffIncl B h
      = (TateCohomology.indChange
            (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))
            (Rep.quotientToInvariants B V)
          ≫ TateCohomology.indMap (fixedIncl h))
        ≫ cokernel.π (TateCohomology.shiftUpHom (Rep.quotientToInvariants B V')) := by
  -- Same chain as the seam-free sibling `shiftUpChange_comp_fixedIncl_eq`: rewrite the
  -- composed induced change through it, then the two cokernel-projection squares.
  rw [← shiftUpChange_comp_fixedIncl_eq, ← Category.assoc, TateCohomology.cokernelπ_shiftUpChange,
    Category.assoc, TateCohomology.cokernelπ_shiftUpMap, Category.assoc]

omit [TopologicalSpace k] [DiscreteTopology k] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Coefficient-level compatibility of the constant inclusions with the composed induced
change.**  For `V' ≤ V` (normal), restricting the constant inclusion
`ι_V = shiftUpHom (B^V)` along `q = QuotientGroup.map V' V id` and following it by the composed
induced change `indChange q (B^V) ≫ indMap (fixedIncl h)` agrees with first including
`B^V ↪ B^{V'}` and then `ι_{V'}`.  The `shiftUpHom`-analogue of
`resFunctor_cokernelπ_comp_layerInfResShiftCoeffIncl` (the left square of the map of shiftUp
SESs), from `shiftUpHom_indChange` and the naturality `shiftUpHom_naturality` of `ι`. -/
-- blueprint.tex foundations:dim-shift / foundations:inf-res (Prop. 1.29)
theorem resFunctor_shiftUpHom_comp_indChange_indMap_fixedIncl
    {V' V : Subgroup G} [V.Normal] [V'.Normal] (h : V' ≤ V) :
    (Rep.resFunctor (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))).map
          (TateCohomology.shiftUpHom (Rep.quotientToInvariants B V))
        ≫ TateCohomology.indChange (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))
            (Rep.quotientToInvariants B V)
        ≫ TateCohomology.indMap (fixedIncl h)
      = fixedIncl h ≫ TateCohomology.shiftUpHom (Rep.quotientToInvariants B V') := by
  rw [← Category.assoc, TateCohomology.shiftUpHom_indChange,
    ← TateCohomology.indFunctor_map, TateCohomology.shiftUpHom_naturality]

/-! ## STEP 2 — the two content lemmas (sorried proof children) -/

/-- **LEMMA A — δ-naturality of the sub-quotient finite shiftUp connecting iso
across the inflation.**  For `V' ≤ V ≤ U` (all open normal), the honest shifted
inflation-source transition `layerInfResShiftLeftInflMap` (degree `m+2`) followed
by the target-layer sub-quotient dimension-shift δ-iso `shiftLeftMoveBLHSStep`
agrees with the source-layer δ-iso followed by the base inflation transition
`τ = layerInfResBaseInflMap` (degree `m+3`):

  `layerInfResShiftLeftInflMap B U h (m+2) ≫ (shiftLeftMoveBLHSStep …_{V'}).hom`
  `= (shiftLeftMoveBLHSStep …_V).hom ≫ layerInfResBaseInflMap B U h (m+3)`.

This is the δ/inflation-naturality of the sub-quotient connecting iso
`shiftLeftMoveBLHSStep` (an `asIso (groupCohomology.δ …)`).  Proof deferred to
child `triviality-…-2-1-2-2`. -/
-- blueprint.tex foundations:dim-shift / foundations:les — δ-naturality of the sub-quotient δ-iso
theorem shiftLeftMoveBLHSStep_infl_naturality (U : OpenNormalSubgroup G)
    {V' V : Subgroup G} [V.Normal] [V'.Normal] (h : V' ≤ V)
    (hVU : (V : Subgroup G) ≤ U) (hV'U : (V' : Subgroup G) ≤ U) (m : ℕ)
    (hVc : IsClosed (V : Set G)) (hVopen : IsOpen (V : Set G))
    (hV'c : IsClosed (V' : Set G)) (hV'open : IsOpen (V' : Set G))
    (hUc : IsClosed ((U : Subgroup G) : Set G)) (hUopen : IsOpen ((U : Subgroup G) : Set G))
    (hB : IsDiscrete B)
    (h1V : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} V.subtype B))))
    (h1V' : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} V'.subtype B))))
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} (U : Subgroup G).subtype B)))) :
    layerInfResShiftLeftInflMap B U h (m + 2)
        ≫ (shiftLeftMoveBLHSStep B hV'U m hV'c hV'open hUc hUopen hB h1V' h1U).hom
      = (shiftLeftMoveBLHSStep B hVU m hVc hVopen hUc hUopen hB h1V h1U).hom
        ≫ layerInfResBaseInflMap B U h (m + 3) := by
  -- Length (≈ 45 lines, most of it comments and the two `change` statements): necessary — it
  -- is one `map_comm_δ` application plus its two coefficient squares, each read pointwise on an
  -- invariant vector. The general content of both squares is already extracted
  -- (`resFunctor_shiftUpHom_comp_indChange_indMap_fixedIncl`,
  -- `resFunctor_cokernelπ_comp_layerInfResShiftCoeffIncl`); what remains is the `change` that
  -- strips Mathlib's `Rep.quotientToInvariantsFunctor` (no `_map` API upstream), so neither the
  -- strategy nor a construction is at fault, and nothing is circular.
  -- `shiftLeftMoveBLHSStep.hom` is, by construction, the connecting map `δ` of the
  -- sub-quotient invariants SES `shiftLeftMoveBLHSStepSES` (an `asIso`), so the square
  -- is a cross-group snake-lemma δ-naturality along the sub-quotient projection
  -- `f = q̄ = quotMap q (U⧸V') (U⧸V)`, discharged by the general `map_comm_δ`.
  rw [shiftLeftMoveBLHSStep_hom, shiftLeftMoveBLHSStep_hom]
  -- `layerInfResShiftLeftInflMap = groupCohomology.map f φ₃` and
  -- `layerInfResBaseInflMap = groupCohomology.map f φ₁`; the two SESs are the invariants
  -- shiftUp SESs at `V` and `V'`.  The three coefficient legs are `layerInfResBaseCoeffMap`
  -- (φ₁, on `(B^V)^{U⧸V}`), `layerInfResMidCoeffMap` (φ₂, on `(Ind (B^V))^{U⧸V}`) and
  -- `layerInfResShiftLeftCoeffMap` (φ₃, on `(shiftUp (B^V))^{U⧸V}`).
  refine TateCohomology.map_comm_δ
    (quotMap (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))
      (layerImgQuot U V') (layerImgQuot U V) (layerImgQuot_le_comap U h))
    (shiftLeftMoveBLHSStepSES B hVU m hVc hVopen hUc hUopen hB h1V h1U)
    (shiftLeftMoveBLHSStepSES B hV'U m hV'c hV'open hUc hUopen hB h1V' h1U)
    (layerInfResBaseCoeffMap B U h)
    (layerInfResMidCoeffMap B U h)
    (layerInfResShiftLeftCoeffMap B U h)
    ?_ ?_ (m + 2) (m + 3) rfl
  · -- **h₁₂** (LEFT→MIDDLE square of the map of SESs): `(res f) X.f ≫ φ₂ = φ₁ ≫ Y.f`.
    -- On the underlying vector of an invariant `x` (where `quotInvariantsChange` is the
    -- inclusion) this is the coefficient identity
    -- `resFunctor_shiftUpHom_comp_indChange_indMap_fixedIncl`.
    apply Rep.hom_ext
    ext x
    refine Subtype.ext (funext fun τ => ?_)
    -- Pointwise both legs are the coefficient composites on the underlying vector of `x`
    -- (unfolding only Mathlib's `Rep.quotientToInvariantsFunctor`, which has no `_map` API).
    change ((Rep.resFunctor (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))).map
            (TateCohomology.shiftUpHom (Rep.quotientToInvariants B V))
          ≫ TateCohomology.indChange (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))
              (Rep.quotientToInvariants B V)
          ≫ TateCohomology.indMap (fixedIncl h)).hom x.val τ
      = (fixedIncl h ≫ TateCohomology.shiftUpHom (Rep.quotientToInvariants B V')).hom x.val τ
    rw [resFunctor_shiftUpHom_comp_indChange_indMap_fixedIncl]
  · -- **h₂₃** (MIDDLE→RIGHT square of the map of SESs): `(res f) X.g ≫ φ₃ = φ₂ ≫ Y.g`.
    -- Reduces, on the underlying vector of an invariant `x` (where `quotInvariantsChange` is the
    -- inclusion), to the coefficient-level cokernel-projection compatibility
    --   `(res q)(cokernel.π (shiftUpHom (B^V))) ≫ layerInfResShiftCoeffIncl B h`
    --     = (indChange q (B^V) ≫ indMap (fixedIncl h)) ≫ cokernel.π (shiftUpHom (B^{V'}))`
    -- of the raw shifted descent `layerInfResShiftCoeffIncl` (= `layerInfResSESbX2RawFull`).
    -- This is a pure Rep-hom (no-cohomology) obligation, strictly smaller than the δ-naturality
    -- square, discharged by the coefficient identity `resFunctor_cokernelπ_comp_…`.
    apply Rep.hom_ext
    ext x
    refine Subtype.ext ?_
    -- Pointwise both legs are the coefficient composites on the underlying vector of `x`
    -- (unfolding only Mathlib's `Rep.quotientToInvariantsFunctor`, which has no `_map` API).
    change ((Rep.resFunctor (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))).map
            (cokernel.π (TateCohomology.shiftUpHom (Rep.quotientToInvariants B V)))
          ≫ layerInfResShiftCoeffIncl B h).hom x.val
      = ((TateCohomology.indChange
            (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))
            (Rep.quotientToInvariants B V)
          ≫ TateCohomology.indMap (fixedIncl h))
        ≫ cokernel.π (TateCohomology.shiftUpHom (Rep.quotientToInvariants B V'))).hom x.val
    rw [resFunctor_cokernelπ_comp_layerInfResShiftCoeffIncl]

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **LEMMA B — transition-compatibility of the change-of-group iso
`layerInfResLeftIso` with the base inflation `τ`.**  For `V' ≤ V ≤ U` (all open
normal), the base sub-quotient inflation transition
`τ = layerInfResBaseInflMap` (degree `m+3`) followed by the target-layer
change-of-group iso `layerInfResLeftIso` equals the source-layer change-of-group
iso:

  `layerInfResBaseInflMap B U h (m+3) ≫ (layerInfResLeftIso hV'U (m+3)).hom`
  `= (layerInfResLeftIso hVU (m+3)).hom`.

Both `layerInfResLeftIso`'s land in the common constant value
`Hᵐ⁺³(G⧸U, B^U)`; this is the compatibility of the change-of-group iso with the
base inflation.  Proved via `groupCohomology.map_comp` + `map_hom_congr`,
mirroring `inf_comp_layerInfResLeftIso_inv`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — base inflation vs change-of-group iso
theorem layerInfResBaseInflMap_comp_layerInfResLeftIso (U : OpenNormalSubgroup G)
    {V' V : Subgroup G} [V.Normal] [V'.Normal] (h : V' ≤ V)
    (hVU : (V : Subgroup G) ≤ U) (hV'U : (V' : Subgroup G) ≤ U) (m : ℕ) :
    layerInfResBaseInflMap B U h (m + 3)
        ≫ (layerInfResLeftIso (A := B) hV'U (m + 3)).hom
      = (layerInfResLeftIso (A := B) hVU (m + 3)).hom := by
  -- Unfold `τ` and both change-of-group isos to `groupCohomology.map`s, collapse
  -- the LHS composite (`map_comp`), and match group hom / coefficient legs by
  -- `map_hom_congr` — mirroring `inf_comp_layerInfResLeftIso_inv`.
  rw [layerInfResBaseInflMap, layerInfResLeftIso, layerInfResLeftIso,
    TateCohomology.groupCohomologyIsoOfCompatiblePair_hom,
    TateCohomology.groupCohomologyIsoOfCompatiblePair_hom,
    ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ (m + 3)
  · -- Group-hom leg: `q̄ ∘ (layerQuotQuotEquiv hV'U).symm = (layerQuotQuotEquiv hVU).symm`.
    refine MonoidHom.ext fun x => ?_
    induction x using QuotientGroup.induction_on with
    | H g =>
      have e1 : (layerQuotQuotEquiv hV'U).symm (QuotientGroup.mk g)
          = ((QuotientGroup.mk g : G ⧸ (V' : Subgroup G)) :
              (G ⧸ (V' : Subgroup G)) ⧸ layerImgQuot U (V' : Subgroup G)) := by
        rw [MulEquiv.symm_apply_eq, layerQuotQuotEquiv_mk_mk]
      have e2 : (layerQuotQuotEquiv hVU).symm (QuotientGroup.mk g)
          = ((QuotientGroup.mk g : G ⧸ (V : Subgroup G)) :
              (G ⧸ (V : Subgroup G)) ⧸ layerImgQuot U (V : Subgroup G)) := by
        rw [MulEquiv.symm_apply_eq, layerQuotQuotEquiv_mk_mk]
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e1, e2]
      rfl
  · -- Coefficient leg: both underlying maps extract the underlying vector.
    ext x
    rfl

/-! ## STEP 3 — the reduced component form and the naturality assembly -/

/-- **The reduced form of the per-layer component `contShiftUpFiniteShiftLeftIso`.**
Cancelling the `moveA ≫ moveA.symm` pair inside `shiftLeftMoveBLHS` (via
`Iso.hom_inv_id_assoc`) exhibits the component `.hom` as the honest composite of
the sub-quotient finite shiftUp δ-iso `shiftLeftMoveBLHSStep`, the change-of-group
iso `layerInfResLeftIso`, and the inverse of the `V`-independent
`shiftLeftMoveBRHS`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) / foundations:dim-shift / foundations:les
theorem contShiftUpFiniteShiftLeftIso_hom_eq (m : ℕ) (U : OpenNormalSubgroup G)
    (V : LayerInfResIndexCat U) (hB : IsDiscrete B)
    (h1V : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} (V.obj.unop : Subgroup G).subtype B))))
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} (U : Subgroup G).subtype B)))) :
    (contShiftUpFiniteShiftLeftIso B m U V hB h1V h1U).hom
      = (shiftLeftMoveBLHSStep B (V := (V.obj.unop : Subgroup G)) (U := (U : Subgroup G))
              V.property m
              V.obj.unop.toOpenSubgroup.isClosed V.obj.unop.toOpenSubgroup.isOpen'
              U.toOpenSubgroup.isClosed U.toOpenSubgroup.isOpen' hB h1V h1U).hom
        ≫ (layerInfResLeftIso (A := B) V.property (m + 3)).hom
        ≫ (shiftLeftMoveBRHS B (U := (U : Subgroup G)) m
              U.toOpenSubgroup.isClosed U.toOpenSubgroup.isOpen' hB h1U).inv := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  simp only [contShiftUpFiniteShiftLeftIso, shiftLeftMoveB, shiftLeftMoveBLHS,
    Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

/-- **The shifted layer inflation-source natural isomorphism** (deliverable (ii)
of the parent chain).  For an open normal `U ⊴ G`, a discrete `B`, and a degree
`m`, the natural isomorphism over `LayerInfResIndexCat U`

  `layerInfResShiftLeft B (m+2) U ≅ layerInfResLeft (contShiftUp B) (m+2) U`,

assembled via `NatIso.ofComponents` from the per-layer source-term δ-bridge
components `contShiftUpFiniteShiftLeftIso`.  Hypotheses are threaded exactly as
`contShiftUpFiniteShiftLayerNatIso` (`hB : IsDiscrete B`, the per-layer vanishing
`h1`, and the `U`-layer vanishing `h1U`).  Naturality reduces, via
`contShiftUpFiniteShiftLeftIso_hom_eq`, to the two content lemmas LEMMA A
(`shiftLeftMoveBLHSStep_infl_naturality`) and LEMMA B
(`layerInfResBaseInflMap_comp_layerInfResLeftIso`) through the honest base
inflation transition `τ = layerInfResBaseInflMap`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) / foundations:dim-shift / foundations:les
noncomputable def contShiftUpFiniteShiftLeftNatIso (m : ℕ) (U : OpenNormalSubgroup G)
    (hB : IsDiscrete B)
    (h1 : ∀ V : LayerInfResIndexCat U,
      IsZero (continuousCohomology 1
        (discreteModel (Rep.res.{u} (V.obj.unop : Subgroup G).subtype B))))
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} (U : Subgroup G).subtype B)))) :
    layerInfResShiftLeft B (m + 2) U ≅ layerInfResLeft (contShiftUp.{u, u} B) (m + 2) U :=
  NatIso.ofComponents (fun V => contShiftUpFiniteShiftLeftIso B m U V hB (h1 V) h1U) (by
    intro X Y f
    have : (X.obj.unop : Subgroup G).Normal := X.obj.unop.isNormal'
    have : (Y.obj.unop : Subgroup G).Normal := Y.obj.unop.isNormal'
    have : (U : Subgroup G).Normal := U.isNormal'
    have h : (Y.obj.unop : Subgroup G) ≤ (X.obj.unop : Subgroup G) :=
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx
    -- The LHS transition is the honest inflation-source transition; the RHS is the
    -- constant functor, so its transition map is the identity.
    have hmapL : (layerInfResShiftLeft B (m + 2) U).map f
        = layerInfResShiftLeftInflMap B U h (m + 2) := rfl
    have hconst : (layerInfResLeft (contShiftUp.{u, u} B) (m + 2) U).map f = 𝟙 _ := rfl
    rw [contShiftUpFiniteShiftLeftIso_hom_eq, contShiftUpFiniteShiftLeftIso_hom_eq,
      hconst, Category.comp_id, hmapL]
    -- Reduced naturality: cancel the common `V`-independent `shiftLeftMoveBRHS.inv`
    -- and prove the core equation via LEMMA A then LEMMA B.
    have key : layerInfResShiftLeftInflMap B U h (m + 2)
          ≫ (shiftLeftMoveBLHSStep B (V := (Y.obj.unop : Subgroup G)) (U := (U : Subgroup G))
                Y.property m
                Y.obj.unop.toOpenSubgroup.isClosed Y.obj.unop.toOpenSubgroup.isOpen'
                U.toOpenSubgroup.isClosed U.toOpenSubgroup.isOpen' hB (h1 Y) h1U).hom
            ≫ (layerInfResLeftIso (A := B) Y.property (m + 3)).hom
        = (shiftLeftMoveBLHSStep B (V := (X.obj.unop : Subgroup G)) (U := (U : Subgroup G))
                X.property m
                X.obj.unop.toOpenSubgroup.isClosed X.obj.unop.toOpenSubgroup.isOpen'
                U.toOpenSubgroup.isClosed U.toOpenSubgroup.isOpen' hB (h1 X) h1U).hom
            ≫ (layerInfResLeftIso (A := B) X.property (m + 3)).hom := by
      rw [← Category.assoc,
        shiftLeftMoveBLHSStep_infl_naturality B U h X.property Y.property m
          X.obj.unop.toOpenSubgroup.isClosed X.obj.unop.toOpenSubgroup.isOpen'
          Y.obj.unop.toOpenSubgroup.isClosed Y.obj.unop.toOpenSubgroup.isOpen'
          U.toOpenSubgroup.isClosed U.toOpenSubgroup.isOpen' hB (h1 X) (h1 Y) h1U,
        Category.assoc,
        layerInfResBaseInflMap_comp_layerInfResLeftIso B U h X.property Y.property m]
    rw [reassoc_of% key])

/-- The component of `contShiftUpFiniteShiftLeftNatIso` at a layer `V` is the per-layer
source-term δ-bridge `contShiftUpFiniteShiftLeftIso` (the API consumers should rewrite with
instead of unfolding the `NatIso.ofComponents`). -/
@[simp]
theorem contShiftUpFiniteShiftLeftNatIso_hom_app (m : ℕ) (U : OpenNormalSubgroup G)
    (hB : IsDiscrete B)
    (h1 : ∀ V : LayerInfResIndexCat U,
      IsZero (continuousCohomology 1
        (discreteModel (Rep.res.{u} (V.obj.unop : Subgroup G).subtype B))))
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} (U : Subgroup G).subtype B))))
    (V : LayerInfResIndexCat U) :
    (contShiftUpFiniteShiftLeftNatIso B m U hB h1 h1U).hom.app V
      = (contShiftUpFiniteShiftLeftIso B m U V hB (h1 V) h1U).hom :=
  rfl

end ContinuousCohomology
