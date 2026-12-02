/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnake

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNCarrierHomologyCompact


/-!
# The honest-source topology on `X(A'',U)` and the quotient-map property of `q_U`

Task `class-formations-6-5-5-5-3-4-3-2-3-2-1-1` (prerequisite, route (a) step 1, of
the per-`U` factored-connecting-map continuity `unSnakeδFactored_U_continuous`,
`class-formations-6-5-5-5-3-4-3-2-3-2-1`), blueprint `\label{cf:tate-les-lc}`(i),
terminal segment at `Θ⁰`, blueprint.tex ~7455–7470.

## What this module provides

1. **`unSnakeSourceTopology hA'' U`** — the honest-source topology on the terminal
   snake source `X(A'',U) = unSnakeSource A'' U = ker(N_{G/U} : \UN_U(A'') → (A'')^G)`.
   It is the *subspace topology* on `X(A'',U)` induced from the compact-Hausdorff
   coefficient topology on `\UN_U(A'')` via the honest kernel inclusion
   `X(A'',U) ≅ ker(unLayerNorm A'' U) ↪ \UN_U(A'') ↪ (A'')^U` (`unSnakeSourceIsoKer`).
   Because the coefficient topology on `\UN_U(A'')` is itself the subspace topology
   induced from the level-compact ambient layer `(A'')^U` (`layerUniversalNorms` is a
   closed subspace, `coeffFiltCoeffTopology`), by transitivity of `induced` this is
   equivalently induced *directly* from `hA''.topology U.toOpenSubgroup`; we take that
   as the definition (`unSnakeSourceTopology`).  With this topology `X(A'',U)` is
   `CompactSpace`, `T2Space` and `IsTopologicalAddGroup`
   (`unSnakeSourceTopology_compactSpace`, `_t2Space`, `_isTopologicalAddGroup`): it is
   a *closed* subspace of the compact ambient layer — the honest inclusion's range is
   `\UN_U(A'') ∩ layerNorm ⁻¹ {0}`, an intersection of two closed sets
   (`layerUniversalNorms_isClosed`, `layerNorm_continuous`).

2. **The quotient-map / coinduce identity**
   `unLayerLayerTopology hA'' U (-1)`
   `  = coinduced ⇑(unSnakeQ A'' U).hom (unSnakeSourceTopology hA'' U)`
   (`unLayerLayerTopology_eq_coinduced_unSnakeQ`): the honest source quotient epi
   `q_U = unSnakeQ A'' U : X(A'',U) ↠ Θ⁻¹(G/U, \UN_U(A''))` is a topological quotient
   map.  This is the compact→T2 quotient-map principle: `X(A'',U)` is compact
   (item 1), the abstract UN Tate layer `unLayerLayerTopology hA'' U (-1)` is Hausdorff
   (`unLayerLayerTopology_t2Space`), and `q_U` is a continuous (`unSnakeQ_continuous`,
   deferred to the follow-up child) surjection (`unSnakeQ` is an `Epi`), so
   `IsQuotientMap.of_surjective_continuous` yields the quotient map and
   `.eq_coinduced` yields the topology identity.

## Reuse

`unSnakeSource`, `unSnakeSourceIsoKer`, `unLayerNorm`, `unLayerNorm_coe`, `unSnakeQ`,
`unSnakeQ_epi` (`TateLESBoundaryZeroSnakeLayer.lean`, `…Presentation.lean`,
`TateLESBoundaryZeroSnake.lean`); `layerUniversalNorms_isClosed`, `layerNorm_continuous`
(`LayerUniversalNorms.lean`, `UniversalNorms.lean`); `unLayerLayerTopology`,
`unLayerLayerTopology_t2Space` (`UNCarrierHomologyCompact.lean`).
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A'' : Rep k G)

/-! ## The honest-source inclusion `X(A'',U) → (A'')^U` -/

/-- **The honest kernel inclusion** `X(A'',U) → (A'')^U`, as a `k`-linear map:
the presentation iso `unSnakeSourceIsoKer : X(A'',U) ≅ ker(unLayerNorm A'' U)`,
followed by the submodule inclusions `ker(unLayerNorm A'' U) ↪ \UN_U(A'') ↪ (A'')^U`. -/
-- blueprint.tex cf:tate-les-lc(i) (honest source inclusion `X(A'',U) ↪ (A'')^U`)
noncomputable def unSnakeSourceToFixed (U : OpenNormalSubgroup G) :
    ↥(unSnakeSource A'' U) →ₗ[k] Rep.quotientToInvariants A'' U.toSubgroup :=
  (layerUniversalNorms A'' U).subtype ∘ₗ (LinearMap.ker (unLayerNorm A'' U)).subtype ∘ₗ
    (unSnakeSourceIsoKer A'' U).hom.hom

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem unSnakeSourceToFixed_apply (U : OpenNormalSubgroup G)
    (z : ↥(unSnakeSource A'' U)) :
    unSnakeSourceToFixed A'' U z
      = (((unSnakeSourceIsoKer A'' U).hom.hom z : ↥(layerUniversalNorms A'' U))
          : Rep.quotientToInvariants A'' U.toSubgroup) :=
  rfl

omit [TotallyDisconnectedSpace G] in
theorem unSnakeSourceToFixed_injective (U : OpenNormalSubgroup G) :
    Function.Injective (unSnakeSourceToFixed A'' U) := by
  refine Subtype.val_injective.comp (Subtype.val_injective.comp ?_)
  intro x y hxy
  exact (unSnakeSourceIsoKer A'' U).toLinearEquiv.injective hxy

omit [TotallyDisconnectedSpace G] in
/-- **Range of the honest inclusion.** The image of `X(A'',U)` in `(A'')^U` is exactly
`\UN_U(A'') ∩ layerNorm ⁻¹ {0}`: an element is in the range iff it is a universal norm
whose finite-group norm `N_{G/U}` vanishes. -/
-- blueprint.tex cf:tate-les-lc(i) (range of `X(A'',U) ↪ (A'')^U` is `\UN ∩ ker N`)
theorem unSnakeSourceToFixed_range (U : OpenNormalSubgroup G) :
    Set.range (unSnakeSourceToFixed A'' U)
      = (SetLike.coe (layerUniversalNorms A'' U))
          ∩ {a : Rep.quotientToInvariants A'' U.toSubgroup | layerNorm A'' U a = 0} := by
  ext a
  simp only [Set.mem_range, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, rfl⟩
    rw [unSnakeSourceToFixed_apply]
    refine ⟨((unSnakeSourceIsoKer A'' U).hom.hom z : ↥(layerUniversalNorms A'' U)).property, ?_⟩
    -- `isoKer.hom z ∈ ker(unLayerNorm)`, so `layerNorm A'' U (its value) = 0`.
    have hker : unLayerNorm A'' U
        ((unSnakeSourceIsoKer A'' U).hom.hom z : ↥(layerUniversalNorms A'' U)) = 0 :=
      ((unSnakeSourceIsoKer A'' U).hom.hom z).property
    have hval : ((layerNorm A'' U
          (((unSnakeSourceIsoKer A'' U).hom.hom z : ↥(layerUniversalNorms A'' U))
            : Rep.quotientToInvariants A'' U.toSubgroup)
          : Rep.quotientToInvariants A'' U.toSubgroup) : A'') = 0 := by
      rw [← unLayerNorm_coe, hker]; rfl
    exact Subtype.ext (hval.trans (ZeroMemClass.coe_zero _).symm)
  · rintro ⟨ha, hnorm⟩
    -- `⟨a, ha⟩ ∈ ker(unLayerNorm)` since `layerNorm A'' U a = 0`.
    have hmem : (⟨a, ha⟩ : ↥(layerUniversalNorms A'' U))
        ∈ LinearMap.ker (unLayerNorm A'' U) := by
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      change ((unLayerNorm A'' U ⟨a, ha⟩ : invariants A''.ρ) : A'') = 0
      rw [unLayerNorm_coe, hnorm]; rfl
    refine ⟨(unSnakeSourceIsoKer A'' U).inv.hom ⟨⟨a, ha⟩, hmem⟩, ?_⟩
    have hhom : (unSnakeSourceIsoKer A'' U).hom.hom
        ((unSnakeSourceIsoKer A'' U).inv.hom ⟨⟨a, ha⟩, hmem⟩) = ⟨⟨a, ha⟩, hmem⟩ :=
      ModuleCat.hom_inv_apply (unSnakeSourceIsoKer A'' U) ⟨⟨a, ha⟩, hmem⟩
    rw [unSnakeSourceToFixed_apply, hhom]

/-! ## The honest-source topology -/

/-- **The honest-source topology on `X(A'',U) = unSnakeSource A'' U`.** The subspace
topology induced from the level-compact ambient layer `(A'')^U`
(`hA''.topology U.toOpenSubgroup`) via the honest kernel inclusion
`unSnakeSourceToFixed` (`X(A'',U) ≅ ker(unLayerNorm A'' U) ↪ \UN_U(A'') ↪ (A'')^U`).
Equivalently (transitivity of `induced`) the subspace topology from the
compact-Hausdorff coefficient topology on `\UN_U(A'')`. -/
-- blueprint.tex cf:tate-les-lc(i) (honest-source topology on `X(A'',U)`)
@[reducible] noncomputable def unSnakeSourceTopology (hA'' : IsLevelCompact A'')
    (U : OpenNormalSubgroup G) : TopologicalSpace ↥(unSnakeSource A'' U) :=
  TopologicalSpace.induced ⇑(unSnakeSourceToFixed A'' U)
    (hA''.topology U.toOpenSubgroup)

omit [TotallyDisconnectedSpace G] in
/-- The honest inclusion `unSnakeSourceToFixed` is a closed embedding of `X(A'',U)`
into the compact ambient layer `(A'')^U`, for the honest-source topology: its range
`\UN_U(A'') ∩ layerNorm ⁻¹ {0}` is an intersection of the closed universal-norm
submodule (`layerUniversalNorms_isClosed`) and the closed norm-kernel
(`layerNorm_continuous`). -/
theorem unSnakeSourceToFixed_isClosedEmbedding (hA'' : IsLevelCompact A'')
    (U : OpenNormalSubgroup G) :
    @Topology.IsClosedEmbedding _ _ (unSnakeSourceTopology A'' hA'' U)
      (hA''.topology U.toOpenSubgroup) (unSnakeSourceToFixed A'' U) := by
  let := unSnakeSourceTopology A'' hA'' U
  let tU : TopologicalSpace ↥(Rep.quotientToInvariants A'' U.toSubgroup) :=
    hA''.topology U.toOpenSubgroup
  have : @T2Space _ tU := hA''.t2Space U.toOpenSubgroup
  refine { toIsEmbedding := { toIsInducing := ⟨rfl⟩
                              injective := unSnakeSourceToFixed_injective A'' U }
           isClosed_range := ?_ }
  rw [unSnakeSourceToFixed_range A'' U]
  exact (layerUniversalNorms_isClosed hA'' U).inter
    (isClosed_eq (layerNorm_continuous hA'' U) continuous_const)

omit [TotallyDisconnectedSpace G] in
/-- **`X(A'',U)` is compact** for the honest-source topology: a closed subspace
(`unSnakeSourceToFixed_isClosedEmbedding`) of the compact ambient layer `(A'')^U`
(`hA''.compactSpace`). -/
-- blueprint.tex cf:tate-les-lc(i) (honest source `X(A'',U)` compact)
theorem unSnakeSourceTopology_compactSpace (hA'' : IsLevelCompact A'')
    (U : OpenNormalSubgroup G) :
    @CompactSpace _ (unSnakeSourceTopology A'' hA'' U) := by
  let := unSnakeSourceTopology A'' hA'' U
  let tU : TopologicalSpace ↥(Rep.quotientToInvariants A'' U.toSubgroup) :=
    hA''.topology U.toOpenSubgroup
  have : @CompactSpace _ tU := hA''.compactSpace U.toOpenSubgroup
  exact (unSnakeSourceToFixed_isClosedEmbedding A'' hA'' U).compactSpace

omit [TotallyDisconnectedSpace G] in
/-- **`X(A'',U)` is Hausdorff** for the honest-source topology: a subspace of the
Hausdorff ambient layer `(A'')^U` (`hA''.t2Space`). -/
-- blueprint.tex cf:tate-les-lc(i) (honest source `X(A'',U)` Hausdorff)
theorem unSnakeSourceTopology_t2Space (hA'' : IsLevelCompact A'')
    (U : OpenNormalSubgroup G) :
    @T2Space _ (unSnakeSourceTopology A'' hA'' U) := by
  let := unSnakeSourceTopology A'' hA'' U
  let tU : TopologicalSpace ↥(Rep.quotientToInvariants A'' U.toSubgroup) :=
    hA''.topology U.toOpenSubgroup
  have : @T2Space _ tU := hA''.t2Space U.toOpenSubgroup
  exact (unSnakeSourceToFixed_isClosedEmbedding A'' hA'' U).isEmbedding.t2Space

omit [TotallyDisconnectedSpace G] in
/-- **`X(A'',U)` is a topological additive group** for the honest-source topology:
the honest inclusion `unSnakeSourceToFixed` is an additive-group embedding into the
topological additive-group ambient layer `(A'')^U` (`hA''.topologicalAddGroup`). -/
-- blueprint.tex cf:tate-les-lc(i) (honest source `X(A'',U)` topological add group)
theorem unSnakeSourceTopology_isTopologicalAddGroup (hA'' : IsLevelCompact A'')
    (U : OpenNormalSubgroup G) :
    @IsTopologicalAddGroup _ (unSnakeSourceTopology A'' hA'' U) _ := by
  let := unSnakeSourceTopology A'' hA'' U
  let tU : TopologicalSpace ↥(Rep.quotientToInvariants A'' U.toSubgroup) :=
    hA''.topology U.toOpenSubgroup
  have : @IsTopologicalAddGroup _ tU _ := hA''.topologicalAddGroup U.toOpenSubgroup
  exact Topology.IsInducing.isTopologicalAddGroup (unSnakeSourceToFixed A'' U) ⟨rfl⟩

/-! ## The cycle-lift bridge `φ : X(A'',U) → Z⁻¹` -/

/-- **Norm-kernel element underlying an honest-source element.** For
`z : X(A'',U) = unSnakeSource A'' U`, the honest kernel iso `unSnakeSourceIsoKer`
places `z` at an element `x ∈ ker(unLayerNorm A'' U) ⊆ \UN_U(A'')`; its underlying
value `x.1 : M = layerUniversalNormsRep A'' U` lies in the norm kernel
`{}_{N_{G/U}}M = ker(Representation.norm M.ρ)` (`normKer M`), because the honest
norm `N_{G/U}` (`unLayerNorm`) vanishes on `x` (`unLayerNorm_coe`) and the residual
norm agrees with the finite-layer norm `layerNorm` on underlying values
(`FlexibleFamily.residualRep_norm_coe`). -/
-- blueprint.tex cf:tate-les-lc(i) (honest source element as a norm-kernel element)
noncomputable def unSnakeNormKer (U : OpenNormalSubgroup G) (z : ↥(unSnakeSource A'' U)) :
    ↥(ContinuousCohomology.normKer (layerUniversalNormsRep A'' U)) :=
  ⟨((unSnakeSourceIsoKer A'' U).hom.hom z).val, by
    set x := (unSnakeSourceIsoKer A'' U).hom.hom z with hx
    rw [ContinuousCohomology.normKer, LinearMap.mem_ker]
    have hker : unLayerNorm A'' U x.val = 0 := x.property
    have hln0 : ((layerNorm A'' U (x.val.val : Rep.quotientToInvariants A'' U.toSubgroup)
          : Rep.quotientToInvariants A'' U.toSubgroup) : A'') = 0 := by
      rw [← unLayerNorm_coe A'' U x.val, hker]; rfl
    have hln : layerNorm A'' U (x.val.val : Rep.quotientToInvariants A'' U.toSubgroup) = 0 := by
      apply Subtype.ext
      exact hln0.trans (ZeroMemClass.coe_zero _).symm
    apply Subtype.ext
    change (Representation.norm ((univNormFamily A'').residualRep U).ρ x.val).val = _
    rw [(univNormFamily A'').residualRep_norm_coe U x.val, hln]
    rfl⟩

omit [TotallyDisconnectedSpace G] in
/-- The honest inclusion `X(A'',U) ↪ (A'')^U` is the underlying value of the norm-kernel
element `unSnakeNormKer` (API for `unSnakeSourceToFixed`/`unSnakeNormKer`). -/
theorem unSnakeSourceToFixed_eq_comp_normKer (U : OpenNormalSubgroup G) :
    ⇑(unSnakeSourceToFixed A'' U)
      = Subtype.val ∘ fun z => ((unSnakeNormKer A'' U z).val : ↥(layerUniversalNorms A'' U)) :=
  rfl

/-- **The presentation short-complex morphism**
`γ : normShortComplex M ⟶ (tateComplex M).sc (-1)`
at `M = layerUniversalNormsRep A'' U`.  This is the morphism used in
`flexPresentationBridgeAux`: the inverse of the degree-`(-1)` presentation
`tateComplexScNegOneIso` followed by the index-bridge iso `isoSc'`.  Its `τ₂`
places a norm-kernel value at the degree-`(-1)` Tate term (`chainsIso₀`-transpose). -/
-- blueprint.tex cf:tate-les-lc(i) (presentation short-complex morphism to sc(-1))
noncomputable def unSnakeScNegOneMor (U : OpenNormalSubgroup G) :
    normShortComplex (layerUniversalNormsRep A'' U) ⟶
      (tateComplex (layerUniversalNormsRep A'' U)).sc (-1) :=
  (tateComplexScNegOneIso (layerUniversalNormsRep A'' U)).inv ≫
    ((tateComplex (layerUniversalNormsRep A'' U)).isoSc' (-2) (-1) 0 (by simp) (by simp)).inv

/-- **The cycle-lift bridge `φ : X(A'',U) → Z⁻¹`.**  Places the honest-source
element's norm-kernel value (`unSnakeNormKer`) at the degree-`(-1)` cycles
`Z⁻¹ = unLayerCycles A'' U (-1)` via the presentation short-complex morphism
`unSnakeScNegOneMor`.  Cocycle membership follows because the short-complex
morphism `γ` commutes with the differentials (`γ.comm₂₃`) and the value lies in
`ker(normShortComplex.g) = normKer`. -/
-- blueprint.tex cf:tate-les-lc(i) (honest source → degree `-1` cycles bridge `φ`)
noncomputable def unSnakeCycleLift (U : OpenNormalSubgroup G) (z : ↥(unSnakeSource A'' U)) :
    ↥(unLayerCycles A'' U (-1)) :=
  ⟨(unSnakeScNegOneMor A'' U).τ₂.hom (unSnakeNormKer A'' U z).val, by
    have hv0 : (normShortComplex (layerUniversalNormsRep A'' U)).g.hom
        (unSnakeNormKer A'' U z).val = 0 := by
      have hmem : (unSnakeNormKer A'' U z).val ∈
          LinearMap.ker (Representation.norm (layerUniversalNormsRep A'' U).ρ) :=
        (unSnakeNormKer A'' U z).property
      exact LinearMap.mem_ker.mp hmem
    rw [LinearMap.mem_ker]
    change ((tateComplex (layerUniversalNormsRep A'' U)).sc (-1)).g.hom
        ((unSnakeScNegOneMor A'' U).τ₂.hom (unSnakeNormKer A'' U z).val) = 0
    have hc := congrArg
      (fun f : (normShortComplex (layerUniversalNormsRep A'' U)).X₂ ⟶
          ((tateComplex (layerUniversalNormsRep A'' U)).sc (-1)).X₃ =>
        f.hom (unSnakeNormKer A'' U z).val)
      (unSnakeScNegOneMor A'' U).comm₂₃
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
    rw [hc, hv0, map_zero]⟩

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **Element identity for the cycle-lift bridge** (child
`class-formations-6-5-5-5-3-4-3-2-3-2-1-1-1-1`).  The honest source quotient epi
`q_U = unSnakeQ A'' U`, pushed to the concrete `Z⁻¹/B⁻¹` model via
`unLayerHomologyEquiv`, is the class of the cycle-lift `φ z = unSnakeCycleLift`.
This is the pure algebra bridging the honest kernel presentation
(`unSnakeQ_eq` / `kerUnLayerNormToTate`, through `tateCohomologyNegOneIsoKerNorm`)
with the abstract subquotient model (`unLayerHomologyEquiv` /
`flexPresentationBridgeNegOne`, through `modifiedHomologyZeroIsoTateNegOne`); the
one remaining algebraic gap is the coincidence of the two degree-`(-1)`
presentation isos across `ker(normCoinvariantsToInvariants M) ≅ modifiedHomologyZero M`. -/
-- blueprint.tex cf:tate-les-lc(i) (`q_U` class = class of the cycle-lift `φ`)
theorem unLayerHomologyEquiv_unSnakeQ (U : OpenNormalSubgroup G)
    (z : ↥(unSnakeSource A'' U)) :
    unLayerHomologyEquiv A'' U (-1) ((unSnakeQ A'' U).hom z)
      = Submodule.Quotient.mk (unSnakeCycleLift A'' U z) := by
  -- Length (~70 lines): necessary — it reconciles two independent degree-`(-1)` presentations
  -- (the honest kernel one through `tateCohomologyNegOneIsoKerNorm`, the subquotient one through
  -- `modifiedHomologyZeroIsoTateNegOne`) by sending both to the explicit `tateNegOneClass`; each
  -- `have` is one bridge with its own Mathlib/CFT lemma.  The only reusable piece, the
  -- `chainsIso₀`-transpose `hcz`, is a fact about the presentation morphism
  -- `unSnakeScNegOneMor` used once; the construction is not wrong (the seam is the Mathlib
  -- `isoSc'`/`ConnectData` defeq, see the annotation).  Not circular: no step uses the theorem.
  -- The underlying norm-kernel value of `z` and its coinvariant class.
  set a : ((univNormFamily A'').residualRep U) :=
    (((unSnakeSourceIsoKer A'' U).hom.hom z).val : ((univNormFamily A'').residualRep U))
    with hadef
  -- `a` lies in the norm kernel (from `unSnakeNormKer`).
  have ha_norm : Representation.norm ((univNormFamily A'').residualRep U).ρ a = 0 :=
    LinearMap.mem_ker.1 (unSnakeNormKer A'' U z).property
  -- Package it as `N_G [a] = 0` in the invariants (the hypothesis shape used by the
  -- two degree-`(-1)` presentation reconciliation lemmas).
  have hv : (normCoinvariantsToInvariants ((univNormFamily A'').residualRep U)).hom
        (((Rep.coinvariantsMk k _).app ((univNormFamily A'').residualRep U)).hom a) = 0 := by
    apply Subtype.ext
    change Representation.norm ((univNormFamily A'').residualRep U).ρ a = 0
    exact ha_norm
  -- (1) Collapse `q_U` through the presentation-iso (`cokernelπ_comp_unSnakePresIso_inv`).
  have hq : (unSnakeQ A'' U).hom z
      = (tateCohomologyNegOneIsoKerNorm ((univNormFamily A'').residualRep U)).inv.hom
          (kerUnLayerNormToTate A'' U ((unSnakeSourceIsoKer A'' U).hom.hom z)) := by
    simp only [unSnakeQ, cokernelπ_comp_unSnakePresIso_inv, ModuleCat.hom_comp,
      LinearMap.comp_apply, ModuleCat.hom_ofHom]
  -- The honest-kernel value equals the coinvariant class of `a`.
  have hker : kerUnLayerNormToTate A'' U ((unSnakeSourceIsoKer A'' U).hom.hom z)
      = ⟨((Rep.coinvariantsMk k _).app ((univNormFamily A'').residualRep U)).hom a,
          LinearMap.mem_ker.2 hv⟩ := by
    apply Subtype.ext
    rfl
  -- (3a) The honest kernel presentation, inverted, lands on the explicit `tateNegOneClass`.
  have hLHS : (tateCohomologyNegOneIsoKerNorm ((univNormFamily A'').residualRep U)).inv.hom
        (kerUnLayerNormToTate A'' U ((unSnakeSourceIsoKer A'' U).hom.hom z))
      = groupCohomology.tateNegOneClass ((univNormFamily A'').residualRep U) a hv := by
    rw [hker]
    exact groupCohomology.tateCohomologyNegOneIsoKerNorm_inv_coinvariantsMk _ a hv
  -- (3b) The modified-homology presentation sends the class `[a]` to the same
  -- explicit `tateNegOneClass`.
  have hRHS : (modifiedHomologyZeroIsoTateNegOne ((univNormFamily A'').residualRep U)).hom.hom
        (Submodule.Quotient.mk (unSnakeNormKer A'' U z))
      = groupCohomology.tateNegOneClass ((univNormFamily A'').residualRep U) a hv := by
    have hmod := ContinuousCohomology.modifiedHomologyZeroIsoTateNegOne_inv_tateNegOneClass
      ((univNormFamily A'').residualRep U) a hv
    have h2 := congrArg
      (fun w => (modifiedHomologyZeroIsoTateNegOne ((univNormFamily A'').residualRep U)).hom.hom w)
      hmod.symm
    simp only [ModuleCat.hom_inv_apply] at h2
    exact h2
  -- Assemble: `q_U z` is the modified-homology class of the norm-kernel value.
  have hkey : (unSnakeQ A'' U).hom z
      = (modifiedHomologyZeroIsoTateNegOne ((univNormFamily A'').residualRep U)).hom.hom
          (Submodule.Quotient.mk (unSnakeNormKer A'' U z)) := by
    rw [hq, hLHS, hRHS]
  rw [hkey]
  -- (2) The `chainsIso₀`-transpose hypothesis for the single-complex bridge.
  have hiso : (tateComplexScNegOneIso (layerUniversalNormsRep A'' U)).inv.τ₂
        ≫ (tateComplexScNegOneIso (layerUniversalNormsRep A'' U)).hom.τ₂ = 𝟙 _ := by
    rw [← ShortComplex.comp_τ₂,
      (tateComplexScNegOneIso (layerUniversalNormsRep A'' U)).inv_hom_id,
      ShortComplex.id_τ₂]
  have hcz : (tateComplexScNegOneIso ((univNormFamily A'').residualRep U)).hom.τ₂.hom
        (unSnakeCycleLift A'' U z).val
      = (unSnakeNormKer A'' U z).val := by
    change (tateComplexScNegOneIso (layerUniversalNormsRep A'' U)).hom.τ₂.hom
        ((unSnakeScNegOneMor A'' U).τ₂.hom (unSnakeNormKer A'' U z).val)
      = (unSnakeNormKer A'' U z).val
    have hstep : (unSnakeScNegOneMor A'' U).τ₂.hom (unSnakeNormKer A'' U z).val
        = (tateComplexScNegOneIso (layerUniversalNormsRep A'' U)).inv.τ₂.hom
            (unSnakeNormKer A'' U z).val := by
      simp only [unSnakeScNegOneMor, ShortComplex.comp_τ₂, ModuleCat.comp_apply]
      rfl
    rw [hstep, ← ModuleCat.comp_apply, hiso, ModuleCat.id_apply]
  -- Apply the single-complex presentation bridge at `i = -1`.
  exact flexPresentationBridgeNegOne (univNormFamily A'') U
    (unSnakeNormKer A'' U z) (unSnakeCycleLift A'' U z) hcz

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **Continuity of the cycle-lift bridge** (child
`class-formations-6-5-5-5-3-4-3-2-3-2-1-1-1-2`).  The bridge `φ = unSnakeCycleLift`
is continuous from the honest-source topology into the compact cycle topology
`unLayerCyclesTopology hA'' U (-1)`.  On underlying values `φ` is the
coefficient→degree-`(-1)`-term inclusion (`chainsIso₀`, `tateComplexScNegOneIso`);
continuity of `z ↦ (unSnakeNormKer z).1 : M` from `unSnakeSourceTopology`
(`= induced unSnakeSourceToFixed`, factoring through `unSnakeSourceIsoKer` and the
kernel/`\UN` subtype inclusions, `continuous_induced_dom`) composed with the
term-topology engine (`layerUniversalNormsTermTopology` at `.negSucc 0`,
`Finsupp.addEquivFunOnFinite`; compare `unWholeLayerTermIncl_continuous`) and
`Continuous.subtype_mk`. -/
-- blueprint.tex cf:tate-les-lc(i) (cycle-lift bridge `φ` continuous)
theorem unSnakeCycleLift_continuous (hA'' : IsLevelCompact A'')
    (U : OpenNormalSubgroup G) :
    @Continuous _ _ (unSnakeSourceTopology A'' hA'' U)
      (unLayerCyclesTopology hA'' U (-1)) (unSnakeCycleLift A'' U) := by
  let tS : TopologicalSpace ↥(unSnakeSource A'' U) := unSnakeSourceTopology A'' hA'' U
  let tCoeff : TopologicalSpace ↥(layerUniversalNorms A'' U) :=
    layerUniversalNormsCoeffTopology hA'' U
  -- Continuity of the coefficient value `z ↦ (unSnakeNormKer z).1 : \UN_U(A'')` into the
  -- compact coefficient topology.  Since `layerUniversalNormsCoeffTopology = induced
  -- Subtype.val (hA''.topology U)` and `Subtype.val ((unSnakeNormKer z).1) =
  -- unSnakeSourceToFixed z`, this is exactly the inducing map of the honest-source
  -- topology (`continuous_induced_dom`).
  have hcoeff : @Continuous _ _ tS tCoeff (fun z => (unSnakeNormKer A'' U z).val) := by
    refine continuous_induced_rng.mpr ?_
    rw [← unSnakeSourceToFixed_eq_comp_normKer]
    exact continuous_induced_dom
  -- Reduce continuity into `unLayerCyclesTopology = induced Subtype.val (term topology)`,
  -- then into the negative-degree `Finsupp.addEquivFunOnFinite`-transported product
  -- topology, then coordinatewise (`continuous_pi`).
  refine continuous_induced_rng.mpr ?_
  refine continuous_induced_rng.mpr ?_
  refine continuous_pi (fun c => ?_)
  refine hcoeff.congr (fun z => ?_)
  -- On the `c`-coordinate, the term-inclusion `τ₂` is `chainsIso₀ M .inv` (the `isoSc'`
  -- middle component is the identity), whose value at every coordinate is the coefficient.
  change ((unSnakeNormKer A'' U z).val : (layerUniversalNormsRep A'' U).V)
      = Finsupp.addEquivFunOnFinite
          ((unSnakeScNegOneMor A'' U).τ₂.hom (unSnakeNormKer A'' U z).val) c
  have hτ : (unSnakeScNegOneMor A'' U).τ₂.hom (unSnakeNormKer A'' U z).val
      = (groupHomology.chainsIso₀ (layerUniversalNormsRep A'' U)).inv.hom
          (unSnakeNormKer A'' U z).val := by
    simp only [unSnakeScNegOneMor, ShortComplex.comp_τ₂, ModuleCat.hom_comp,
      LinearMap.comp_apply, ContinuousCohomology.tateComplexScNegOneIso]
    rfl
  rw [hτ]
  change ((unSnakeNormKer A'' U z).val : (layerUniversalNormsRep A'' U).V)
      = (groupHomology.chainsIso₀ (layerUniversalNormsRep A'' U)).inv.hom
          (unSnakeNormKer A'' U z).val c
  simp only [groupHomology.chainsIso₀, LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom,
    LinearEquiv.coe_toLinearMap, Finsupp.uniqueLinearEquiv_symm_apply_apply]

/-! ## The quotient-map / coinduce identity -/

omit [TotallyDisconnectedSpace G] in
/-- **Continuity of the honest source quotient epi `q_U = unSnakeQ A'' U`** from the
honest-source topology into the abstract UN Tate layer topology
`unLayerLayerTopology hA'' U (-1)`.

This is the genuine bridge between the honest kernel presentation `X(A'',U) = ker N`
and the abstract subquotient model `Z⁻¹/B⁻¹` of `Θ⁻¹(G/U, \UN_U(A''))`; the proof is
deferred to the follow-up child `class-formations-6-5-5-5-3-4-3-2-3-2-1-1-1`.  Route:
via `unSnakeQ_eq` (collapse of `q_U` to
`unSnakeSourceIsoKer.hom ≫ ofHom kerUnLayerNormToTate ≫ tateCohomologyNegOneIsoKerNorm.inv`)
and `unLayerHomologyEquiv`, factor `unLayerHomologyEquiv ∘ q_U` through the boundary
quotient map of the compact cycles, which is continuous. -/
-- blueprint.tex cf:tate-les-lc(i) (honest source quotient epi `q_U` continuous)
theorem unSnakeQ_continuous (hA'' : IsLevelCompact A'') (U : OpenNormalSubgroup G) :
    @Continuous _ _ (unSnakeSourceTopology A'' hA'' U)
      (unLayerLayerTopology hA'' U (-1)) ⇑(unSnakeQ A'' U).hom := by
  let tS : TopologicalSpace ↥(unSnakeSource A'' U) := unSnakeSourceTopology A'' hA'' U
  let tCyc : TopologicalSpace ↥(unLayerCycles A'' U (-1)) := unLayerCyclesTopology hA'' U (-1)
  let tQ : TopologicalSpace (unLayerQuot A'' U (-1)) := unLayerQuotTopology hA'' U (-1)
  -- Reduce to continuity into the coinduced/quotient target `Z⁻¹/B⁻¹` via the induced
  -- transport `unLayerHomologyEquiv` (`unLayerLayerTopology = induced … quotTopology`).
  refine continuous_induced_rng.mpr ?_
  -- Factor `unLayerHomologyEquiv ∘ q_U = mkQ ∘ φ`, where `φ = unSnakeCycleLift`
  -- lands in the compact cycles `Z⁻¹` and `mkQ` is the (continuous) boundary quotient.
  have hmk : @Continuous _ _ tCyc tQ ⇑(unLayerBoundaries A'' U (-1)).mkQ :=
    (unLayerBoundaries A'' U (-1)).continuous_mkQ
  have hφ : @Continuous _ _ tS tCyc (unSnakeCycleLift A'' U) :=
    unSnakeCycleLift_continuous A'' hA'' U
  have key : @Continuous _ _ tS tQ
      (fun z => (unLayerBoundaries A'' U (-1)).mkQ (unSnakeCycleLift A'' U z)) :=
    hmk.comp hφ
  refine key.congr (fun z => ?_)
  rw [Submodule.mkQ_apply, Function.comp_apply]
  exact (unLayerHomologyEquiv_unSnakeQ A'' U z).symm

omit [TotallyDisconnectedSpace G] in
/-- **The quotient-map / coinduce identity.**  The abstract UN Tate layer topology
at `i = -1` equals the quotient (coinduced) topology of the honest source
`X(A'',U)` (`unSnakeSourceTopology`) by the honest quotient epi
`q_U = unSnakeQ A'' U : X(A'',U) ↠ Θ⁻¹(G/U, \UN_U(A''))`:

  `unLayerLayerTopology hA'' U (-1)`
    `= coinduced ⇑(unSnakeQ A'' U).hom (unSnakeSourceTopology hA'' U)`.

`q_U` is a continuous (`unSnakeQ_continuous`) surjection (`unSnakeQ` is an `Epi`,
`unSnakeQ_epi`, `ModuleCat.epi_iff_surjective`) from the compact source
(`unSnakeSourceTopology_compactSpace`) onto the Hausdorff Tate layer
(`unLayerLayerTopology_t2Space`), hence a topological quotient map
(`IsQuotientMap.of_surjective_continuous`); `.eq_coinduced` is the identity. -/
-- blueprint.tex cf:tate-les-lc(i) (q_U is a topological quotient map: coinduce identity)
theorem unLayerLayerTopology_eq_coinduced_unSnakeQ (hA'' : IsLevelCompact A'')
    (U : OpenNormalSubgroup G) :
    unLayerLayerTopology hA'' U (-1)
      = TopologicalSpace.coinduced ⇑(unSnakeQ A'' U).hom
          (unSnakeSourceTopology A'' hA'' U) := by
  let := unSnakeSourceTopology A'' hA'' U
  let := unLayerLayerTopology hA'' U (-1)
  have hcompact : @CompactSpace _ (unSnakeSourceTopology A'' hA'' U) :=
    unSnakeSourceTopology_compactSpace A'' hA'' U
  have hT2 : @T2Space _ (unLayerLayerTopology hA'' U (-1)) :=
    unLayerLayerTopology_t2Space hA'' U (-1)
  have hsurj : Function.Surjective ⇑(unSnakeQ A'' U).hom :=
    (ModuleCat.epi_iff_surjective _).1 (unSnakeQ_epi A'' U)
  have hcont : @Continuous _ _ (unSnakeSourceTopology A'' hA'' U)
      (unLayerLayerTopology hA'' U (-1)) ⇑(unSnakeQ A'' U).hom :=
    unSnakeQ_continuous A'' hA'' U
  exact
    (@Topology.IsQuotientMap.of_surjective_continuous _ _ (unSnakeSourceTopology A'' hA'' U)
      (unLayerLayerTopology hA'' U (-1)) hcompact hT2 _ hsurj hcont).eq_coinduced

end ClassFieldTheory
