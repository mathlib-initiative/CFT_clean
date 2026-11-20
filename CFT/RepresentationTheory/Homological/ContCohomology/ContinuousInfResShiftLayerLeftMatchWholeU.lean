/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResShiftLayerLeftMatch


/-!
# The shifted layer inflation-source natural isomorphism, from the whole-`↥U` `h1`

For an open normal subgroup `U ⊴ G`, a discrete `G`-module `B`, and a degree `m`,
this module rebuilds the deliverable natural isomorphism over the finite-layer
index category `LayerInfResIndexCat U`

  `contShiftUpFiniteShiftLeftNatIso B (m+2) U ≅ layerInfResLeft (contShiftUp B) (m+2) U`

**from the whole-`↥U` degree-`1` vanishing `h1U` alone**, WITHOUT the per-layer
degree-`1` vanishing family.

## Why the per-layer `h1` is not needed (refutation of the parent's premise)

The parent chain (`ContinuousInfResShiftLayerLeftComponent.lean` /
`ContinuousInfResShiftLayerLeftMatch.lean`) threads a per-layer vanishing `h1V`
through the per-layer source-term δ-bridge components.  Inspection of the bodies
shows that `h1V` is **never used**: the only cohomological input to the
sub-quotient invariants short exact sequence `shiftLeftMoveBLHSStepSES` is the
finite vanishing `h1UV : H¹(U⧸V, res B) = 0`, and that is derived **entirely from
the whole-`↥U` `h1U`** via `mono_continuousInf` (inflation from the finite quotient
layer `↥U ⧸ (V ∩ U)` into `H¹_cont(↥U, res B)` is injective).  The `h1V` argument
of `shiftLeftMoveBLHSStepSES`, `shiftLeftMoveBLHSStep`, `shiftLeftMoveBLHS`,
`shiftLeftMoveB`, `contShiftUpFiniteShiftLeftIso`, and the naturality lemma
`shiftLeftMoveBLHSStep_infl_naturality` is therefore vestigial.

This module provides `h1V`-free copies of exactly those declarations (identical
bodies with the unused `h1V` binders and their pass-through arguments removed) in
the sub-namespace `ContinuousCohomology.WholeU`.  The unconditional legs
`shiftLeftMoveA`, `shiftLeftMoveBRHS`, and the transition-compatibility LEMMA B
`layerInfResBaseInflMap_comp_layerInfResLeftIso` already take no per-layer `h1V`,
so they are reused verbatim from the parent modules.

The resulting natural isomorphism `WholeU.contShiftUpFiniteShiftLeftNatIso` takes
only `(hB) (h1U)`; its colimit `colim.mapIso` gives the colimit-level source
δ-bridge `layerInfResShiftLeftColimIso` (`ContinuousInfResRecColim.lean`) from the
whole-`↥U` `h1` alone.

-- blueprint.tex foundations:inf-res (Prop. 1.29) / foundations:dim-shift / foundations:les
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open Rep
open TateCohomology (shiftUp groupCohomologyIsoOfCompatiblePair quotMap quotInvariantsChange)

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (B : Rep.{u, u, u} k G)

namespace WholeU
theorem shiftLeftMoveBLHSStepSES {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) (m : ℕ)
    (hVc : IsClosed (V : Set G)) (hVopen : IsOpen (V : Set G))
    (hUc : IsClosed (U : Set G)) (hUopen : IsOpen (U : Set G))
    (hB : IsDiscrete B)
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} U.subtype B)))) :
    ((TateCohomology.shiftUpShortComplex (Rep.quotientToInvariants B V)).map
      (Rep.quotientToInvariantsFunctor (k := k) (U.map (QuotientGroup.mk' V)))).ShortExact :=
  -- `m`, `hVc`, `hUopen` are part of the `port-source` statement (its consumers pass the whole
  -- layer-hypothesis bundle) but unused by this proof; binder names are statement text, so they
  -- are kept and referenced here instead of being renamed `_m` (TechDebt.md §21).
  have _ := m
  have _ := hVc
  have _ := hUopen
  -- The finite shiftUp defining SES of the layer coefficient `A' = Rep.quotientToInvariants B V`
  -- (a `G⧸V`-module):  `0 → A' → Ind_{G⧸V}(A') → shiftUp A' → 0`.
  have hS : (TateCohomology.shiftUpShortComplex (Rep.quotientToInvariants B V)).ShortExact :=
    TateCohomology.shiftUpShortComplex_shortExact (Rep.quotientToInvariants B V)
  -- Right-exactness of the `U⧸V`-invariants of this SES is the vanishing of the
  -- finite `H¹(U⧸V, res A')` (`quotientToInvariantsFunctor` is only LEFT exact).
  -- This finite vanishing follows from `h1U` (continuous `H¹_cont(U, res B) = 0`)
  -- because `U⧸V = U/V` is a finite quotient layer of `U` and inflation from a
  -- finite quotient into continuous cohomology is injective; it is the isolated
  -- cohomological input `isZero_groupCohomology_one_layerRes_of_isZero`.
  have h1UV : IsZero (groupCohomology
      (Rep.res (U.map (QuotientGroup.mk' V)).subtype (Rep.quotientToInvariants B V)) 1) :=
    isZero_groupCohomology_one_layerRes_of_isZero B h hVopen hUc hB h1U
  -- The `U⧸V`-invariants short exact sequence over the sub-quotient
  -- `(G⧸V)/(U⧸V)`:  `0 → (A')^{U⧸V} → (Ind_{G⧸V}(A'))^{U⧸V} → (shiftUp A')^{U⧸V} → 0`.
  -- `mono_f` / `exact` are the automatic left-exactness of `· ↦ ·^{U⧸V}`
  -- (`quotientToInvariantsFunctor_map_mono_f` / `_map_exact`); `epi_g` is the
  -- cohomological right-exactness input `epi_invariantsMidMap_of_h1_isZero`
  -- (from `h1UV`), the `groupCohomology`-flavoured analogue of
  -- `contShiftUpInvariants_epi_g`.
  { exact := quotientToInvariantsFunctor_map_exact hS (U.map (QuotientGroup.mk' V))
    mono_f := quotientToInvariantsFunctor_map_mono_f hS (U.map (QuotientGroup.mk' V))
    epi_g := ClassFieldTheory.epi_invariantsMidMap_of_h1_isZero
      (U.map (QuotientGroup.mk' V)) hS h1UV }
noncomputable def shiftLeftMoveBLHSStep {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) (m : ℕ)
    (hVc : IsClosed (V : Set G)) (hVopen : IsOpen (V : Set G))
    (hUc : IsClosed (U : Set G)) (hUopen : IsOpen (U : Set G))
    (hB : IsDiscrete B)
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} U.subtype B)))) :
    groupCohomology
        ((shiftUp (Rep.quotientToInvariants B V)).quotientToInvariants
          (U.map (QuotientGroup.mk' V))) (m + 2)
      ≅ groupCohomology
        ((Rep.quotientToInvariants B V).quotientToInvariants
          (U.map (QuotientGroup.mk' V))) (m + 3) :=
  -- The middle term `(Ind_{G⧸V}(A'))^{U⧸V}` is INDUCED over `(G⧸V)/(U⧸V)`
  -- (`isInduced_quotientToInvariants_ind`), hence acyclic in every positive
  -- degree (`isZero_groupCohomology_of_isInduced`) — the Shapiro/coinduced
  -- acyclicity mirroring `isZero_groupCohomology_res_fixedRep_contInd`.
  have hInd : TateCohomology.IsInduced
      (((TateCohomology.shiftUpShortComplex (Rep.quotientToInvariants B V)).map
        (Rep.quotientToInvariantsFunctor (k := k) (U.map (QuotientGroup.mk' V)))).X₂) :=
    TateCohomology.isInduced_quotientToInvariants_ind (Rep.quotientToInvariants B V)
      (U.map (QuotientGroup.mk' V))
  -- The connecting map `δ : Hᵐ⁺²((G⧸V)/(U⧸V), (shiftUp A')^{U⧸V}) →
  -- Hᵐ⁺³((G⧸V)/(U⧸V), (A')^{U⧸V})` is an iso because its middle term is acyclic
  -- in degrees `m+2, m+3` (`groupCohomology.isIso_δ_of_isZero`).
  @asIso _ _ _ _
    (groupCohomology.δ
      (shiftLeftMoveBLHSStepSES B h m hVc hVopen hUc hUopen hB h1U) (m + 2) (m + 3) rfl)
    (groupCohomology.isIso_δ_of_isZero
      (shiftLeftMoveBLHSStepSES B h m hVc hVopen hUc hUopen hB h1U) (m + 2)
      (TateCohomology.isZero_groupCohomology_of_isInduced hInd (m + 1))
      (TateCohomology.isZero_groupCohomology_of_isInduced hInd (m + 2)))
theorem shiftLeftMoveBLHSStep_hom {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) (m : ℕ)
    (hVc : IsClosed (V : Set G)) (hVopen : IsOpen (V : Set G))
    (hUc : IsClosed (U : Set G)) (hUopen : IsOpen (U : Set G))
    (hB : IsDiscrete B)
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} U.subtype B)))) :
    (shiftLeftMoveBLHSStep B h m hVc hVopen hUc hUopen hB h1U).hom
      = groupCohomology.δ
          (shiftLeftMoveBLHSStepSES B h m hVc hVopen hUc hUopen hB h1U) (m + 2) (m + 3) rfl :=
  rfl
@[implicit_reducible]
noncomputable def shiftLeftMoveBLHS {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) (m : ℕ)
    (hVc : IsClosed (V : Set G)) (hVopen : IsOpen (V : Set G))
    (hUc : IsClosed (U : Set G)) (hUopen : IsOpen (U : Set G))
    (hB : IsDiscrete B)
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} U.subtype B)))) :
    groupCohomology
        (Rep.res (layerQuotQuotEquiv h).symm.toMonoidHom
          ((shiftUp (Rep.quotientToInvariants B V)).quotientToInvariants
            (U.map (QuotientGroup.mk' V))))
        (m + 2)
      ≅ groupCohomology (Rep.quotientToInvariants B U) (m + 3) :=
  -- Machine-checked reduction along the description's 3-step route through the
  -- sub-quotient `(G⧸V)/(U⧸V)`:
  --  (1) undo the change of group `shiftLeftMoveA` (source-coefficient leg), moving
  --      `Hᵐ⁺²(G⧸U, W_V)` back to `Hᵐ⁺²((G⧸V)/(U⧸V), (shiftUp (B^V))^{U⧸V})`;
  --  (2) apply the finite shiftUp dimension-shift δ-iso over the sub-quotient
  --      `shiftLeftMoveBLHSStep`, landing on `Hᵐ⁺³((G⧸V)/(U⧸V), (B^V)^{U⧸V})`;
  --  (3) identify `(B^V)^{U⧸V} ≅ B^U` and change group to `G⧸U` via the already
  --      built `layerInfResLeftIso`, landing on `Hᵐ⁺³(G⧸U, B^U)`.
  (shiftLeftMoveA B h m).symm
    ≪≫ shiftLeftMoveBLHSStep B h m hVc hVopen hUc hUopen hB h1U
    ≪≫ layerInfResLeftIso (A := B) h (m + 3)
@[implicit_reducible]
noncomputable def shiftLeftMoveB {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) (m : ℕ)
    (hVc : IsClosed (V : Set G)) (hVopen : IsOpen (V : Set G))
    (hUc : IsClosed (U : Set G)) (hUopen : IsOpen (U : Set G))
    (hB : IsDiscrete B)
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} U.subtype B)))) :
    groupCohomology
        (Rep.res (layerQuotQuotEquiv h).symm.toMonoidHom
          ((shiftUp (Rep.quotientToInvariants B V)).quotientToInvariants
            (U.map (QuotientGroup.mk' V))))
        (m + 2)
      ≅ groupCohomology (Rep.quotientToInvariants (contShiftUp B) U) (m + 2) :=
  -- Machine-checked reduction: compose the two dimension-shift δ-bridges through
  -- the COMMON target `Hᵐ⁺³(G⧸U, B^U)`.  Leg (I) `shiftLeftMoveBRHS` (contShiftUp
  -- side) and leg (II) `shiftLeftMoveBLHS` (source side) are both fully built.
  shiftLeftMoveBLHS B h m hVc hVopen hUc hUopen hB h1U
    ≪≫ (shiftLeftMoveBRHS B m hUc hUopen hB h1U).symm
@[implicit_reducible]
noncomputable def contShiftUpFiniteShiftLeftIso (m : ℕ) (U : OpenNormalSubgroup G)
    (V : LayerInfResIndexCat U) (hB : IsDiscrete B)
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} (U : Subgroup G).subtype B)))) :
    layerInfResShiftLeftObj B (m + 2) U V
      ≅ groupCohomology (Rep.quotientToInvariants (contShiftUp B) (U : Subgroup G)) (m + 2) :=
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  shiftLeftMoveA B (V := (V.obj.unop : Subgroup G)) (U := (U : Subgroup G)) V.property m
    ≪≫ shiftLeftMoveB B (V := (V.obj.unop : Subgroup G)) (U := (U : Subgroup G)) V.property m
        V.obj.unop.toOpenSubgroup.isClosed V.obj.unop.toOpenSubgroup.isOpen'
        U.toOpenSubgroup.isClosed U.toOpenSubgroup.isOpen'
        hB h1U
theorem shiftLeftMoveBLHSStep_infl_naturality (U : OpenNormalSubgroup G)
    {V' V : Subgroup G} [V.Normal] [V'.Normal] (h : V' ≤ V)
    (hVU : (V : Subgroup G) ≤ U) (hV'U : (V' : Subgroup G) ≤ U) (m : ℕ)
    (hVc : IsClosed (V : Set G)) (hVopen : IsOpen (V : Set G))
    (hV'c : IsClosed (V' : Set G)) (hV'open : IsOpen (V' : Set G))
    (hUc : IsClosed ((U : Subgroup G) : Set G)) (hUopen : IsOpen ((U : Subgroup G) : Set G))
    (hB : IsDiscrete B)
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} (U : Subgroup G).subtype B)))) :
    layerInfResShiftLeftInflMap B U h (m + 2)
        ≫ (shiftLeftMoveBLHSStep B hV'U m hV'c hV'open hUc hUopen hB h1U).hom
      = (shiftLeftMoveBLHSStep B hVU m hVc hVopen hUc hUopen hB h1U).hom
        ≫ layerInfResBaseInflMap B U h (m + 3) := by
  -- Length (≈ 60 lines, two thirds comments and the two `change` statements): necessary — it
  -- is one `map_comm_δ` application plus its two coefficient squares, each read pointwise on an
  -- invariant vector; it is the parent's `shiftLeftMoveBLHSStep_infl_naturality` proof verbatim
  -- (only the vestigial `h1V` is gone). The general content of both squares is already extracted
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
    (shiftLeftMoveBLHSStepSES B hVU m hVc hVopen hUc hUopen hB h1U)
    (shiftLeftMoveBLHSStepSES B hV'U m hV'c hV'open hUc hUopen hB h1U)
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
/-- **The reduced form of the per-layer component `contShiftUpFiniteShiftLeftIso`.**
Cancelling the `moveA ≫ moveA.symm` pair inside `shiftLeftMoveBLHS` (via
`Iso.hom_inv_id_assoc`) exhibits the component `.hom` as the honest composite of
the sub-quotient finite shiftUp δ-iso `shiftLeftMoveBLHSStep`, the change-of-group
iso `layerInfResLeftIso`, and the inverse of the `V`-independent
`shiftLeftMoveBRHS`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) / foundations:dim-shift / foundations:les
theorem contShiftUpFiniteShiftLeftIso_hom_eq (m : ℕ) (U : OpenNormalSubgroup G)
    (V : LayerInfResIndexCat U) (hB : IsDiscrete B)
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} (U : Subgroup G).subtype B)))) :
    (contShiftUpFiniteShiftLeftIso B m U V hB h1U).hom
      = (shiftLeftMoveBLHSStep B (V := (V.obj.unop : Subgroup G)) (U := (U : Subgroup G))
              V.property m
              V.obj.unop.toOpenSubgroup.isClosed V.obj.unop.toOpenSubgroup.isOpen'
              U.toOpenSubgroup.isClosed U.toOpenSubgroup.isOpen' hB h1U).hom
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
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} (U : Subgroup G).subtype B)))) :
    layerInfResShiftLeft B (m + 2) U ≅ layerInfResLeft (contShiftUp.{u, u} B) (m + 2) U :=
  NatIso.ofComponents (fun V => contShiftUpFiniteShiftLeftIso B m U V hB h1U) (by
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
                U.toOpenSubgroup.isClosed U.toOpenSubgroup.isOpen' hB h1U).hom
            ≫ (layerInfResLeftIso (A := B) Y.property (m + 3)).hom
        = (shiftLeftMoveBLHSStep B (V := (X.obj.unop : Subgroup G)) (U := (U : Subgroup G))
                X.property m
                X.obj.unop.toOpenSubgroup.isClosed X.obj.unop.toOpenSubgroup.isOpen'
                U.toOpenSubgroup.isClosed U.toOpenSubgroup.isOpen' hB h1U).hom
            ≫ (layerInfResLeftIso (A := B) X.property (m + 3)).hom := by
      rw [← Category.assoc,
        shiftLeftMoveBLHSStep_infl_naturality B U h X.property Y.property m
          X.obj.unop.toOpenSubgroup.isClosed X.obj.unop.toOpenSubgroup.isOpen'
          Y.obj.unop.toOpenSubgroup.isClosed Y.obj.unop.toOpenSubgroup.isOpen'
          U.toOpenSubgroup.isClosed U.toOpenSubgroup.isOpen' hB h1U,
        Category.assoc,
        layerInfResBaseInflMap_comp_layerInfResLeftIso B U h X.property Y.property m]
    rw [reassoc_of% key])

/-- The component of `contShiftUpFiniteShiftLeftNatIso` at a layer `V` is the per-layer
source-term δ-bridge `contShiftUpFiniteShiftLeftIso` (the API consumers should rewrite with
instead of unfolding the `NatIso.ofComponents`). -/
@[simp]
theorem contShiftUpFiniteShiftLeftNatIso_hom_app (m : ℕ) (U : OpenNormalSubgroup G)
    (hB : IsDiscrete B)
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} (U : Subgroup G).subtype B))))
    (V : LayerInfResIndexCat U) :
    (contShiftUpFiniteShiftLeftNatIso B m U hB h1U).hom.app V
      = (contShiftUpFiniteShiftLeftIso B m U V hB h1U).hom :=
  rfl

end WholeU

end ContinuousCohomology
