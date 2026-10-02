/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.CoeffFiltrationHomologyCompact
import CFT.ClassFormations.GeneralDegreePresentation
import CFT.ClassFormations.FlexibilityLayerCompact
import CFT.ClassFormations.WholeLayerHomologyCompact
import CFT.ClassFormations.TransportTermContinuity
import CFT.ClassFormations.FlexibilityUNCarrierBridge
import CFT.ClassFormations.UniversalNormFlexibleFamily

/-!
# Compact-Hausdorff homology model on the UN carrier `Hₙ(G/U, UN_U(A))`

This module builds the compact-Hausdorff topological-additive-group structure on
the group-homology carrier `Hₙ(G/U, UN_U(A))` of the per-layer universal-norms
subrepresentation `UN_U(A) = layerUniversalNormsRep A U` of a level-compact
representation `A : Rep k G` with `[IsLevelCompact A]`.

It is the UN-carrier analogue of the `HomologyModel` and `HomologyCarrier`
sections of `CFT/ClassFormations/WholeLayerHomologyCompact.lean`
(`wholeLayerCyclesTopology*`, `wholeLayerQuotTopology*`, `wholeLayerLayerTopology*`,
`homologyCarrierEquiv`, `homologyCarrierTopology*`), with the whole compact layer
`A^U = Rep.quotientToInvariants A U.toSubgroup` replaced by the closed subrepresentation
`UN_U(A) = layerUniversalNormsRep A U`.

The whole cycles/quotient/Tate-layer package is built directly on the aggregate
differential/action-continuity lemmas
`layerUniversalNormsTermTopology_continuous_d` and
`layerUniversalNormsCoeffTopology_continuous_rho` established in
`CoeffFiltrationHomologyCompact.lean` (section `UniversalNormsTermInstantiation`),
together with the compact/Hausdorff/topological-group facts for the Tate terms of
`UN_U(A)`; no closedness premise on `UN_U(A)` is needed beyond
`layerUniversalNorms_isClosed` already baked into those lemmas.

## Main definitions

* `unLayerCyclesTopology hlc U i` / `unLayerQuotTopology hlc U i` /
  `unLayerLayerTopology hlc U i` — the subspace/quotient/transported topologies on
  the Tate model `Zⁱ`, `Zⁱ/Bⁱ`, `Θⁱ(G/U, UN_U(A))` at degree `i`.
* `unHomologyCarrierTopology hlc U n` — the transported compact-Hausdorff
  topological-group topology on `Hₙ(G/U, UN_U(A))`.

with the accompanying `CompactSpace` / `T2Space` / `IsTopologicalAddGroup` facts.
-/

open CategoryTheory CFT.ProfiniteCohomology Representation

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

section HomologyModel

variable {A : Rep k G} (hlc : IsLevelCompact A)
  (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (i : ℤ)

/-- **Short complex of the UN-carrier Tate complex at degree `i`.** The degree-`i`
short complex `(tateComplex (layerUniversalNormsRep A U)).sc i`, whose homology is
(defeq) the UN Tate group `(tateCohomologyFunctor i).obj (layerUniversalNormsRep A U)`.
Mirrors `wholeLayerSc`. -/
-- blueprint.tex cf:universal-norms-lc (Tate short complex of `UN_U(A)` at degree `i`)
noncomputable abbrev unLayerSc (A : Rep k G) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (i : ℤ) : ShortComplex (ModuleCat k) :=
  (tateComplex (layerUniversalNormsRep A U)).sc i

/-- **Cocycles `Zⁱ = ker(sc.g)`** of the UN Tate group. Mirrors `wholeLayerCycles`. -/
-- blueprint.tex cf:universal-norms-lc (cocycles `Zⁱ` of `UN_U(A)`)
noncomputable abbrev unLayerCycles (A : Rep k G) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (i : ℤ) :
    Submodule k ((unLayerSc A U i).X₂) :=
  LinearMap.ker (unLayerSc A U i).g.hom

/-- **Concrete subquotient model `Zⁱ/Bⁱ`** of the UN Tate group: the Mathlib
explicit homology model `ker sc.g ⧸ range sc.moduleCatToCycles`
(`ShortComplex.moduleCatHomologyIso`). Mirrors `wholeLayerQuot`. -/
-- blueprint.tex cf:universal-norms-lc (concrete subquotient model `Zⁱ/Bⁱ` of `UN_U(A)`)
noncomputable abbrev unLayerQuot (A : Rep k G) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (i : ℤ) : Type u :=
  ↑(unLayerSc A U i).moduleCatLeftHomologyData.H

/-- **`AddEquiv` from the abstract UN Tate layer to the concrete model.** The UN
Tate group `(tateCohomologyFunctor i).obj (layerUniversalNormsRep A U)` is (defeq)
the homology `sc.homology`, and `ShortComplex.moduleCatHomologyIso` identifies it
linearly with the concrete quotient `Zⁱ/Bⁱ`. Mirrors `wholeLayerHomologyEquiv`. -/
-- blueprint.tex cf:universal-norms-lc (abstract-to-concrete UN layer `AddEquiv`)
-- Transparent wrapper (an iso relabel of `ShortComplex.moduleCatHomologyIso`):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def unLayerHomologyEquiv (A : Rep k G) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (i : ℤ) :
    (tateCohomologyFunctor i).obj (layerUniversalNormsRep A U) ≃+ unLayerQuot A U i :=
  (ShortComplex.moduleCatHomologyIso (unLayerSc A U i)).toLinearEquiv.toAddEquiv

/-- **Coboundaries `Bⁱ = range moduleCatToCycles`** as a submodule of the cocycles
`Zⁱ = unLayerCycles`. Mirrors `wholeLayerBoundaries`. -/
noncomputable abbrev unLayerBoundaries (A : Rep k G) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (i : ℤ) :=
  @LinearMap.range k k _ _ _ _ _ _ _
    (LinearMap.ker (unLayerSc A U i).g.hom).module (RingHom.id k) _
    (unLayerSc A U i).moduleCatToCycles

/-- **The cocycles `Zⁱ` form a closed subset** of the degree-`i` term. For
`layerUniversalNormsTermTopology`, `Zⁱ = ker (sc.g)` is the preimage of `{0}`
under the continuous additive map `sc.g = (tateComplex M).d i (i+1)`
(`layerUniversalNormsTermTopology_continuous_d`) into the Hausdorff term `X₃`
(`layerUniversalNormsTermTopology_t2Space`), hence closed. Mirrors
`wholeLayerTermTopology_isClosed_cycles`. -/
-- blueprint.tex cf:universal-norms-lc (cocycles `Zⁱ` closed)
theorem unLayerTermTopology_isClosed_cycles :
    @IsClosed _ (layerUniversalNormsTermTopology hlc U i)
      (unLayerCycles (A := A) U i : Set ((unLayerSc (A := A) U i).X₂)) := by
  let tX₂ : TopologicalSpace ((unLayerSc (A := A) U i).X₂) :=
    layerUniversalNormsTermTopology hlc U i
  let tX₃ : TopologicalSpace ((unLayerSc (A := A) U i).X₃) :=
    layerUniversalNormsTermTopology hlc U ((ComplexShape.up ℤ).next i)
  have hT2 : @T2Space _ tX₃ := layerUniversalNormsTermTopology_t2Space hlc U _
  have hcont : @Continuous _ _ tX₂ tX₃ ⇑(unLayerSc (A := A) U i).g.hom :=
    layerUniversalNormsTermTopology_continuous_d hlc U i ((ComplexShape.up ℤ).next i)
  have hset : (unLayerCycles (A := A) U i : Set ((unLayerSc (A := A) U i).X₂)) =
      ⇑(unLayerSc (A := A) U i).g.hom ⁻¹' {0} := by
    ext x
    simp only [unLayerCycles, SetLike.mem_coe, LinearMap.mem_ker, Set.mem_preimage,
      Set.mem_singleton_iff]
  rw [hset]
  exact @IsClosed.preimage _ _ tX₂ tX₃ _ hcont _
    (@isClosed_singleton _ tX₃ (@T2Space.t1Space _ tX₃ hT2)
      (0 : (unLayerSc (A := A) U i).X₃))

/-- The subspace topology on the cocycles `Zⁱ = unLayerCycles`, induced from
`layerUniversalNormsTermTopology` on the degree-`i` term. Mirrors
`wholeLayerCyclesTopology`. -/
-- blueprint.tex cf:universal-norms-lc (subspace topology on `Zⁱ`)
@[reducible] noncomputable def unLayerCyclesTopology :
    TopologicalSpace ↥(unLayerCycles (A := A) U i) :=
  TopologicalSpace.induced Subtype.val (layerUniversalNormsTermTopology hlc U i)

/-- **`Zⁱ` is compact** for `unLayerCyclesTopology`: a closed subset
(`unLayerTermTopology_isClosed_cycles`) of the compact term `X₂`
(`layerUniversalNormsTermTopology_compactSpace`). Mirrors
`wholeLayerCyclesTopology_compactSpace`. -/
-- blueprint.tex cf:universal-norms-lc (cocycles `Zⁱ` compact)
theorem unLayerCyclesTopology_compactSpace :
    @CompactSpace _ (unLayerCyclesTopology hlc U i) := by
  let tX₂ : TopologicalSpace ((unLayerSc (A := A) U i).X₂) :=
    layerUniversalNormsTermTopology hlc U i
  have : @CompactSpace _ tX₂ := layerUniversalNormsTermTopology_compactSpace hlc U i
  have hcl' : @IsClosed _ tX₂ (unLayerCycles (A := A) U i : Set _) :=
    unLayerTermTopology_isClosed_cycles hlc U i
  exact isCompact_iff_compactSpace.mp hcl'.isCompact

/-- **`Zⁱ` is Hausdorff** for `unLayerCyclesTopology`: a subspace of the Hausdorff
term `X₂` (`layerUniversalNormsTermTopology_t2Space`). Mirrors
`wholeLayerCyclesTopology_t2Space`. -/
-- blueprint.tex cf:universal-norms-lc (cocycles `Zⁱ` Hausdorff)
theorem unLayerCyclesTopology_t2Space :
    @T2Space _ (unLayerCyclesTopology hlc U i) := by
  let tX₂ : TopologicalSpace ((unLayerSc (A := A) U i).X₂) :=
    layerUniversalNormsTermTopology hlc U i
  have : @T2Space _ tX₂ := layerUniversalNormsTermTopology_t2Space hlc U i
  exact inferInstance

/-- **`Zⁱ` is a topological additive group** for `unLayerCyclesTopology`: a
submodule of the topological additive group term `X₂`
(`layerUniversalNormsTermTopology_isTopologicalAddGroup`,
`Submodule.isTopologicalAddGroup`). Mirrors
`wholeLayerCyclesTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:universal-norms-lc (cocycles `Zⁱ` topological add group)
theorem unLayerCyclesTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup _ (unLayerCyclesTopology hlc U i) _ := by
  let tX₂ : TopologicalSpace ((unLayerSc (A := A) U i).X₂) :=
    layerUniversalNormsTermTopology hlc U i
  have : @IsTopologicalAddGroup _ tX₂ _ :=
    layerUniversalNormsTermTopology_isTopologicalAddGroup hlc U i
  exact Submodule.isTopologicalAddGroup (unLayerCycles (A := A) U i)

/-- **Continuity of the boundary corestriction `moduleCatToCycles`**. The
`Bⁱ`-generator `sc.moduleCatToCycles` from the degree-`(i-1)` term `X₁` into the
cocycles `Zⁱ` is continuous; the composite with `Subtype.val` is (defeq)
`sc.f.hom = d (prev i) i`, continuous by
`layerUniversalNormsTermTopology_continuous_d`. Mirrors
`wholeLayerTermTopology_continuous_moduleCatToCycles`. -/
-- blueprint.tex cf:universal-norms-lc (moduleCatToCycles continuous)
theorem unLayerTermTopology_continuous_moduleCatToCycles :
    @Continuous _ _ (layerUniversalNormsTermTopology hlc U ((ComplexShape.up ℤ).prev i))
      (unLayerCyclesTopology hlc U i)
      ⇑(unLayerSc (A := A) U i).moduleCatToCycles := by
  let tX₁ : TopologicalSpace ((unLayerSc (A := A) U i).X₁) :=
    layerUniversalNormsTermTopology hlc U ((ComplexShape.up ℤ).prev i)
  let tX₂ : TopologicalSpace ((unLayerSc (A := A) U i).X₂) :=
    layerUniversalNormsTermTopology hlc U i
  refine continuous_induced_rng.mpr ?_
  exact layerUniversalNormsTermTopology_continuous_d hlc U ((ComplexShape.up ℤ).prev i) i

/-- **The coboundaries `Bⁱ` are compact, hence closed in the cocycles `Zⁱ`**.
`Bⁱ = range sc.moduleCatToCycles ⊆ Zⁱ` is the continuous image
(`unLayerTermTopology_continuous_moduleCatToCycles`) of the compact
degree-`(i-1)` term `X₁` (`layerUniversalNormsTermTopology_compactSpace`), hence
compact (`isCompact_range`); a compact subset of the Hausdorff cocycles
(`unLayerCyclesTopology_t2Space`) is closed. Mirrors
`wholeLayerTermTopology_isClosed_boundaries`. -/
-- blueprint.tex cf:universal-norms-lc (coboundaries `Bⁱ` closed in `Zⁱ`)
theorem unLayerTermTopology_isClosed_boundaries :
    @IsClosed _ (unLayerCyclesTopology hlc U i)
      (SetLike.coe (unLayerBoundaries (A := A) U i)) := by
  let tCyc : TopologicalSpace ↥(unLayerCycles (A := A) U i) := unLayerCyclesTopology hlc U i
  let tX₁ : TopologicalSpace ((unLayerSc (A := A) U i).X₁) :=
    layerUniversalNormsTermTopology hlc U ((ComplexShape.up ℤ).prev i)
  have hcompact : @CompactSpace _ tX₁ :=
    layerUniversalNormsTermTopology_compactSpace hlc U ((ComplexShape.up ℤ).prev i)
  have hT2 : @T2Space _ tCyc := unLayerCyclesTopology_t2Space hlc U i
  have hcont := unLayerTermTopology_continuous_moduleCatToCycles hlc U i
  have hset : SetLike.coe (unLayerBoundaries (A := A) U i)
      = Set.range ⇑(unLayerSc (A := A) U i).moduleCatToCycles :=
    @LinearMap.coe_range k k _ _ _ _ _ _ _
      (LinearMap.ker (unLayerSc (A := A) U i).g.hom).module (RingHom.id k) _
      (unLayerSc (A := A) U i).moduleCatToCycles
  rw [hset]
  exact (@isCompact_range _ _ tX₁ tCyc hcompact _ hcont).isClosed

-- blueprint.tex cf:universal-norms-lc (quotient topology on `Zⁱ/Bⁱ`)
/-- **Quotient topology on the concrete UN `Zⁱ/Bⁱ`**. `unLayerQuot` is defeq to
the `Submodule` quotient `↥(unLayerCycles (A := A) U i) ⧸ Bⁱ`; we give it the
quotient topology of `unLayerCyclesTopology`. Mirrors `wholeLayerQuotTopology`. -/
@[reducible] noncomputable def unLayerQuotTopology :
    TopologicalSpace (unLayerQuot (A := A) U i) :=
  @QuotientModule.Quotient.topologicalSpace k ↥(unLayerCycles (A := A) U i) _ _
    (LinearMap.ker (unLayerSc (A := A) U i).g.hom).module
    (unLayerCyclesTopology hlc U i) (unLayerBoundaries (A := A) U i)

/-- **The UN `Zⁱ/Bⁱ` is compact** for `unLayerQuotTopology`: the quotient of the
compact cocycles `Zⁱ` (`unLayerCyclesTopology_compactSpace`) by `Bⁱ`. Mirrors
`wholeLayerQuotTopology_compactSpace`. -/
-- blueprint.tex cf:universal-norms-lc (layer `Zⁱ/Bⁱ` compact)
theorem unLayerQuotTopology_compactSpace :
    @CompactSpace _ (unLayerQuotTopology hlc U i) := by
  let tCyc : TopologicalSpace ↥(unLayerCycles (A := A) U i) := unLayerCyclesTopology hlc U i
  have : @CompactSpace _ tCyc := unLayerCyclesTopology_compactSpace hlc U i
  exact @Quotient.compactSpace _ tCyc _ _

/-- **The UN `Zⁱ/Bⁱ` is a topological additive group** for `unLayerQuotTopology`:
the quotient of the topological additive group `Zⁱ`
(`unLayerCyclesTopology_isTopologicalAddGroup`) by the submodule `Bⁱ`. Mirrors
`wholeLayerQuotTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:universal-norms-lc (layer `Zⁱ/Bⁱ` topological add group)
theorem unLayerQuotTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup (unLayerQuot (A := A) U i) (unLayerQuotTopology hlc U i) _ := by
  let tCyc : TopologicalSpace ↥(unLayerCycles (A := A) U i) := unLayerCyclesTopology hlc U i
  have : @IsTopologicalAddGroup _ tCyc _ :=
    unLayerCyclesTopology_isTopologicalAddGroup hlc U i
  exact @Submodule.isTopologicalAddGroup_quotient k ↥(unLayerCycles (A := A) U i) _ _
      (LinearMap.ker (unLayerSc (A := A) U i).g.hom).module tCyc
      (unLayerBoundaries (A := A) U i) _

/-- **The UN `Zⁱ/Bⁱ` is Hausdorff** for `unLayerQuotTopology`: the quotient of the
Hausdorff topological additive group `Zⁱ` by the **closed** submodule `Bⁱ`
(`unLayerTermTopology_isClosed_boundaries`) is `T3Space` by
`Submodule.t3_quotient_of_isClosed`, hence `T2Space`. Mirrors
`wholeLayerQuotTopology_t2Space`. -/
-- blueprint.tex cf:universal-norms-lc (layer `Zⁱ/Bⁱ` Hausdorff)
theorem unLayerQuotTopology_t2Space :
    @T2Space (unLayerQuot (A := A) U i) (unLayerQuotTopology hlc U i) := by
  let tCyc : TopologicalSpace ↥(unLayerCycles (A := A) U i) := unLayerCyclesTopology hlc U i
  have : @IsTopologicalAddGroup _ tCyc _ :=
    unLayerCyclesTopology_isTopologicalAddGroup hlc U i
  have hcl' : IsClosed (SetLike.coe (unLayerBoundaries (A := A) U i)) :=
    unLayerTermTopology_isClosed_boundaries hlc U i
  have h3 := @Submodule.t3_quotient_of_isClosed k ↥(unLayerCycles (A := A) U i) _ _
      (LinearMap.ker (unLayerSc (A := A) U i).g.hom).module tCyc
      (unLayerBoundaries (A := A) U i) _ hcl'
  exact @T25Space.t2Space (unLayerQuot (A := A) U i) (unLayerQuotTopology hlc U i)
    (@T3Space.t25Space (unLayerQuot (A := A) U i) (unLayerQuotTopology hlc U i) h3)

/-- **Topology on the abstract UN Tate layer**
`(tateCohomologyFunctor i).obj (layerUniversalNormsRep A U)`. Transported from the
concrete compact-Hausdorff topological-group model `Zⁱ/Bⁱ`
(`unLayerQuotTopology`) across the additive equivalence `unLayerHomologyEquiv`, as
the induced topology. Mirrors `wholeLayerLayerTopology`. -/
-- blueprint.tex cf:universal-norms-lc (abstract UN Tate layer topology)
@[reducible] noncomputable def unLayerLayerTopology :
    TopologicalSpace ((tateCohomologyFunctor i).obj (layerUniversalNormsRep A U)) :=
  TopologicalSpace.induced ⇑(unLayerHomologyEquiv (A := A) U i) (unLayerQuotTopology hlc U i)

/-- **The abstract UN Tate layer is compact** for `unLayerLayerTopology`.
Transported across the homeomorphism `unLayerHomologyEquiv` (inducing by `rfl`)
from the compact concrete model. Mirrors `wholeLayerLayerTopology_compactSpace`. -/
-- blueprint.tex cf:universal-norms-lc (abstract UN Tate layer compact)
theorem unLayerLayerTopology_compactSpace :
    @CompactSpace _ (unLayerLayerTopology hlc U i) := by
  let tQ : TopologicalSpace (unLayerQuot (A := A) U i) := unLayerQuotTopology hlc U i
  have : @CompactSpace _ tQ := unLayerQuotTopology_compactSpace hlc U i
  let : TopologicalSpace ((tateCohomologyFunctor i).obj (layerUniversalNormsRep A U)) :=
    unLayerLayerTopology hlc U i
  exact (Equiv.toHomeomorphOfIsInducing
    (unLayerHomologyEquiv (A := A) U i).toEquiv ⟨rfl⟩).symm.compactSpace

/-- **The abstract UN Tate layer is Hausdorff** for `unLayerLayerTopology`.
Transported across `unLayerHomologyEquiv` (inducing by `rfl`) from the Hausdorff
concrete model. Mirrors `wholeLayerLayerTopology_t2Space`. -/
-- blueprint.tex cf:universal-norms-lc (abstract UN Tate layer Hausdorff)
theorem unLayerLayerTopology_t2Space :
    @T2Space _ (unLayerLayerTopology hlc U i) := by
  let tQ : TopologicalSpace (unLayerQuot (A := A) U i) := unLayerQuotTopology hlc U i
  have : @T2Space _ tQ := unLayerQuotTopology_t2Space hlc U i
  let : TopologicalSpace ((tateCohomologyFunctor i).obj (layerUniversalNormsRep A U)) :=
    unLayerLayerTopology hlc U i
  exact (Equiv.toHomeomorphOfIsInducing
    (unLayerHomologyEquiv (A := A) U i).toEquiv ⟨rfl⟩).symm.t2Space

/-- **The abstract UN Tate layer is a topological additive group** for
`unLayerLayerTopology`. Transported across `unLayerHomologyEquiv` (inducing by
`rfl`) from the topological additive group concrete model. Mirrors
`wholeLayerLayerTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:universal-norms-lc (abstract UN Tate layer topological add group)
theorem unLayerLayerTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup _ (unLayerLayerTopology hlc U i) _ := by
  let tQ : TopologicalSpace (unLayerQuot (A := A) U i) := unLayerQuotTopology hlc U i
  have : @IsTopologicalAddGroup _ tQ _ := unLayerQuotTopology_isTopologicalAddGroup hlc U i
  let : TopologicalSpace ((tateCohomologyFunctor i).obj (layerUniversalNormsRep A U)) :=
    unLayerLayerTopology hlc U i
  exact Topology.IsInducing.isTopologicalAddGroup (unLayerHomologyEquiv (A := A) U i) ⟨rfl⟩

end HomologyModel

section HomologyCarrier

variable {A : Rep k G} (hlc : IsLevelCompact A)
  (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (n : ℕ) [NeZero n]

/-- **The presentation `AddEquiv`** from the UN Tate layer at `i = -(n+1)` to the
group-homology carrier `Hₙ(G/U, UN_U(A))`, extracted from the presentation iso
`tateNegIsoHomology (layerUniversalNormsRep A U)`. Mirrors `homologyCarrierEquiv`. -/
-- blueprint.tex cf:universal-norms-lc (UN general-degree presentation identification)
-- Transparent wrapper (an iso relabel):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def unHomologyCarrierEquiv :
    (tateCohomologyFunctor (-((n : ℤ) + 1))).obj (layerUniversalNormsRep A U) ≃+
      groupHomology (layerUniversalNormsRep A U) n :=
  (tateNegIsoHomology (layerUniversalNormsRep A U) (-((n : ℤ) + 1)) n rfl).toLinearEquiv.toAddEquiv

/-- **Compact-Hausdorff topological-group topology on the UN homology carrier**
`Hₙ(G/U, UN_U(A))`. Transport of the abstract UN Tate-layer topology
`unLayerLayerTopology` at `i = -(n+1)` along the presentation `AddEquiv`
`unHomologyCarrierEquiv` (induced along its inverse). With this topology
`unHomologyCarrierEquiv.symm` is inducing by `rfl`. Mirrors
`homologyCarrierTopology`. -/
-- blueprint.tex cf:universal-norms-lc (UN homology carrier topology via presentation transport)
@[reducible] noncomputable def unHomologyCarrierTopology :
    TopologicalSpace (groupHomology (layerUniversalNormsRep A U) n) :=
  TopologicalSpace.induced ⇑(unHomologyCarrierEquiv (A := A) U n).symm
    (unLayerLayerTopology hlc U (-((n : ℤ) + 1)))

/-- **The UN homology carrier is compact** for `unHomologyCarrierTopology`.
Transported across the homeomorphism `unHomologyCarrierEquiv.symm` (inducing by
`rfl`) from the compact UN Tate layer (`unLayerLayerTopology_compactSpace`).
Mirrors `homologyCarrierTopology_compactSpace`. -/
-- blueprint.tex cf:universal-norms-lc (UN homology carrier compact)
theorem unHomologyCarrierTopology_compactSpace :
    @CompactSpace _ (unHomologyCarrierTopology hlc U n) := by
  let tL : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (layerUniversalNormsRep A U)) :=
    unLayerLayerTopology hlc U (-((n : ℤ) + 1))
  have : @CompactSpace _ tL := unLayerLayerTopology_compactSpace hlc U (-((n : ℤ) + 1))
  let : TopologicalSpace (groupHomology (layerUniversalNormsRep A U) n) :=
    unHomologyCarrierTopology hlc U n
  exact (Equiv.toHomeomorphOfIsInducing
    (unHomologyCarrierEquiv (A := A) U n).symm.toEquiv ⟨rfl⟩).symm.compactSpace

/-- **The UN homology carrier is Hausdorff** for `unHomologyCarrierTopology`.
Transported across `unHomologyCarrierEquiv.symm` (inducing by `rfl`) from the
Hausdorff UN Tate layer (`unLayerLayerTopology_t2Space`). Mirrors
`homologyCarrierTopology_t2Space`. -/
-- blueprint.tex cf:universal-norms-lc (UN homology carrier Hausdorff)
theorem unHomologyCarrierTopology_t2Space :
    @T2Space _ (unHomologyCarrierTopology hlc U n) := by
  let tL : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (layerUniversalNormsRep A U)) :=
    unLayerLayerTopology hlc U (-((n : ℤ) + 1))
  have : @T2Space _ tL := unLayerLayerTopology_t2Space hlc U (-((n : ℤ) + 1))
  let : TopologicalSpace (groupHomology (layerUniversalNormsRep A U) n) :=
    unHomologyCarrierTopology hlc U n
  exact (Equiv.toHomeomorphOfIsInducing
    (unHomologyCarrierEquiv (A := A) U n).symm.toEquiv ⟨rfl⟩).symm.t2Space

/-- **The UN homology carrier is a topological additive group** for
`unHomologyCarrierTopology`. Transported across `unHomologyCarrierEquiv.symm`
(inducing by `rfl`) from the topological additive group UN Tate layer
(`unLayerLayerTopology_isTopologicalAddGroup`). Mirrors
`homologyCarrierTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:universal-norms-lc (UN homology carrier topological add group)
theorem unHomologyCarrierTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup _ (unHomologyCarrierTopology hlc U n) _ := by
  let tL : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (layerUniversalNormsRep A U)) :=
    unLayerLayerTopology hlc U (-((n : ℤ) + 1))
  have : @IsTopologicalAddGroup _ tL _ :=
    unLayerLayerTopology_isTopologicalAddGroup hlc U (-((n : ℤ) + 1))
  let : TopologicalSpace (groupHomology (layerUniversalNormsRep A U) n) :=
    unHomologyCarrierTopology hlc U n
  exact Topology.IsInducing.isTopologicalAddGroup
    (unHomologyCarrierEquiv (A := A) U n).symm ⟨rfl⟩

end HomologyCarrier

section TransitionContinuity

variable {A : Rep k G} (hlc : IsLevelCompact A)
  {V U : OpenNormalSubgroup G} (hVU : V ≤ U)

/-- **Continuity of the UN Tate-layer transition map** for `i ≤ -2`
(`cf:universal-norms-lc`, blueprint.tex; analytic content of
`cf:flexibility`). For `V ≤ U` open normal, the restricted (modified) deflation
transition
`restrictedDeflationTransition hVU (UN_V(A)) (UN_U(A)) … i hi :
  Θⁱ(G/V, UN_V(A)) ⟶ Θⁱ(G/U, UN_U(A))` (`RestrictedDeflationTransition.lean:86`,
degree `i ≤ -2` clause via `restrictedDeflationTransition_neg`) is continuous for
the compact-Hausdorff `unLayerLayerTopology` on source and target.

This reuses the already-proved flexible-family analytic result
`flexLayer_continuous_transition` (`FlexibilityLayerCompact.lean`) at the
universal-norm family `F := univNormFamily A`. The topology bridge is
definitional: `flexCoeffTopology hlc (univNormFamily A) ·` and
`layerUniversalNormsCoeffTopology hlc ·` are the same induced subspace topology
on `↥(layerUniversalNorms A ·) ⊆ A^·` (`(univNormFamily A).sub · =
layerUniversalNorms A ·` by `rfl`, proof-irrelevant `le_comap`), so the entire
term/cycles/quotient/layer tower coincides defeq — `flexLayerTopology hlc
(univNormFamily A) · i = unLayerLayerTopology hlc · i` — and
`(univNormFamily A).transition hVU i hi` is the same morphism as
`restrictedDeflationTransition …` (`FlexibleFamily.transition` def,
`RestrictedDeflationTransition.lean:575`). -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
theorem unLayerLayer_continuous_transition (i : ℤ) (hi : i ≤ -1) (hi2 : i ≤ -2) :
    @Continuous _ _ (unLayerLayerTopology hlc V i) (unLayerLayerTopology hlc U i)
      ⇑(restrictedDeflationTransition hVU (layerUniversalNorms A V)
          (layerUniversalNorms A U) (layerUniversalNorms_le_comap A V)
          (layerUniversalNorms_le_comap A U) (layerUniversalNorms_transition_le hVU)
          i hi).hom :=
  flexLayer_continuous_transition hlc (univNormFamily A) hVU i hi hi2

/-- **Continuity of the UN Tate-layer transition map at the norm boundary
`i = -1`** (`cf:universal-norms-lc`, blueprint.tex; analytic content of
`cf:flexibility`).  The complement of `unLayerLayer_continuous_transition`
(`i ≤ -2`): the restricted (modified) deflation transition at degree `-1` is
continuous for the compact-Hausdorff `unLayerLayerTopology`.  Reuses the
norm-boundary flexible-family result `flexLayer_continuous_transition_negOne`
(`FlexibilityLayerCompact.lean`) at the universal-norm family
`F := univNormFamily A`, through the same definitional topology/morphism bridge
as the `i ≤ -2` case. -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i = -1)
theorem unLayerLayer_continuous_transition_negOne (i : ℤ) (hi : i ≤ -1) (hne : i = -1) :
    @Continuous _ _ (unLayerLayerTopology hlc V i) (unLayerLayerTopology hlc U i)
      ⇑(restrictedDeflationTransition hVU (layerUniversalNorms A V)
          (layerUniversalNorms A U) (layerUniversalNorms_le_comap A V)
          (layerUniversalNorms_le_comap A U) (layerUniversalNorms_transition_le hVU)
          i hi).hom :=
  flexLayer_continuous_transition_negOne hlc (univNormFamily A) hVU i hi hne

end TransitionContinuity

section TermLevelInclusionLift

variable {A : Rep k G} (hlc : IsLevelCompact A)
  (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (i : ℤ)

/-- **Short-complex map of the coefficient inclusion `UN_U(A) ↪ A^U` on the
degree-`i` Tate short complexes.** The image of the Tate chain map
`tateComplex.map (layerUniversalNormsSubtype A U)` under the degree-`i`
short-complex functor; a morphism `unLayerSc A U i ⟶ wholeLayerSc A U i`. This is
the map that (up to the concrete homology model) realizes
`(tateCohomologyFunctor i).map (layerUniversalNormsSubtype A U)`. -/
-- blueprint.tex cf:universal-norms-lc (Tate short-complex map of `UN_U(A) ↪ A^U`)
noncomputable def unWholeScMap (A : Rep k G) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (i : ℤ) :
    unLayerSc A U i ⟶ wholeLayerSc A U i :=
  (HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℤ) i).map
    (tateComplex.map (layerUniversalNormsSubtype A U))

/-- **Term-level linear inclusion `φ : UN_U(A)ⁱ ↪ (A^U)ⁱ`** on the degree-`i`
Tate terms, induced by the coefficient inclusion `layerUniversalNormsSubtype A U`
(`UN_U(A) ↪ A^U`). This is `τ₂` of `unWholeScMap`, i.e. the degree-`i` component
of the Tate chain map; coordinatewise it is postcomposition (nonnegative degree)
or `Finsupp.mapRange` (negative degree) with the coefficient inclusion. Mirrors
the `φ` argument of `wholeLayerLayer_continuous_transition_of_lift`. -/
-- blueprint.tex cf:universal-norms-lc (term-level `UN_U(A) ↪ A^U` on Tate terms)
-- Transparent wrapper (the `τ₂` component of `unWholeScMap`):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def unWholeLayerTermIncl (A : Rep k G) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (i : ℤ) :
    (unLayerSc A U i).X₂ →ₗ[k] (wholeLayerSc A U i).X₂ :=
  (unWholeScMap A U i).τ₂.hom

/-- **Continuity of the term-level inclusion `φ`.** The coefficient inclusion
`UN_U(A) ↪ A^U` (`layerUniversalNormsSubtype A U`) is continuous for the induced
subspace topology `layerUniversalNormsCoeffTopology` into `wholeLayerCoeffTopology`
(`continuous_induced_dom`); the term-map continuity engine
`tateTermTopo_continuous_map` lifts this through the Pi/`Finsupp` tower to the
degree-`i` term map. -/
-- blueprint.tex cf:universal-norms-lc (term-level `UN_U(A) ↪ A^U` continuous)
theorem unWholeLayerTermIncl_continuous :
    @Continuous _ _ (layerUniversalNormsTermTopology hlc U i)
      (wholeLayerTermTopology hlc U i) ⇑(unWholeLayerTermIncl A U i) := by
  have hcoeff : @Continuous _ _ (layerUniversalNormsCoeffTopology hlc U)
      (wholeLayerCoeffTopology hlc U) ⇑(layerUniversalNormsSubtype A U).hom :=
    continuous_induced_dom
  exact tateTermTopo_continuous_map (U := U) (layerUniversalNormsSubtype A U)
    (layerUniversalNormsCoeffTopology hlc U) (wholeLayerCoeffTopology hlc U)
    (layerUniversalNormsCoeffTopology_isTopologicalAddGroup hlc U)
    (wholeLayerCoeffTopology_isTopologicalAddGroup hlc U)
    hcoeff i

/-- **Cocycle preservation of `φ`.** The coefficient inclusion is a chain map, so
its degree-`i` term component `φ = unWholeLayerTermIncl` commutes with the Tate
differential (`unWholeScMap.comm₂₃`); hence it carries the cocycles
`Zⁱ = ker g` of `UN_U(A)` into the cocycles `Zⁱ = ker g'` of `A^U`. Mirrors the
`hZ` argument of `wholeLayerLayer_continuous_transition_of_lift`. -/
-- blueprint.tex cf:universal-norms-lc (term-level `UN_U(A) ↪ A^U` chain map: cocycle preservation)
theorem unWholeLayerTermIncl_mapsTo_cycles :
    ∀ x ∈ unLayerCycles A U i,
      unWholeLayerTermIncl A U i x ∈ wholeLayerCycles A U i := by
  intro x hx
  have hx0 : (unLayerSc A U i).g.hom x = 0 := hx
  change (wholeLayerSc A U i).g.hom ((unWholeScMap A U i).τ₂.hom x) = 0
  have hc := congrArg
    (fun f : (unLayerSc A U i).X₂ ⟶ (wholeLayerSc A U i).X₃ => f.hom x)
    (unWholeScMap A U i).comm₂₃
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
  rw [hc, hx0, map_zero]

-- BUMP (bump-final-green-16): A.1 `.types` seams (`moduleCatCyclesIso`/`homologyπ` naturality
-- `rw`s, `eqToHom` frames), mirroring the knob on the same declarations in `WholeLayerCompact`.
/-- **Concrete `Zⁱ/Bⁱ` description of `homologyMap (unWholeScMap)`.** Element-level
`Submodule.mapQ` factorization of the transported homology map on the concrete
quotient model. Local name of the shared
`ShortComplex.moduleCatHomologyIso_hom_homologyMap_mkQ`
(`CFT/ForMathlib/Algebra/Homology/ShortComplex/ModuleCat.lean`), which replaced this
module's own copy of the proof; kept so that the module's declarations are unchanged. -/
private lemma un_moduleCatHomologyIso_hom_homologyMap_mkQ
    {S S' : ShortComplex (ModuleCat k)} [S.HasHomology] [S'.HasHomology]
    (γ : S ⟶ S') (z : LinearMap.ker S.g.hom)
    (hz : γ.τ₂.hom z.val ∈ LinearMap.ker S'.g.hom) :
    S'.moduleCatHomologyIso.hom.hom
        ((ShortComplex.homologyMap γ).hom
          (S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk
          (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom) :=
  ShortComplex.moduleCatHomologyIso_hom_homologyMap_mkQ γ z hz

/-- **Descent identity for the UN→whole coefficient inclusion.** Transporting a
cocycle class `mk z ∈ Zⁱ/Bⁱ` of `UN_U(A)` back to the abstract UN Tate layer via
`unLayerHomologyEquiv.symm`, applying the functorial Tate-layer map
`(tateCohomologyFunctor i).map (layerUniversalNormsSubtype A U)`, and
re-identifying with the concrete whole-layer model `Zⁱ/Bⁱ` via
`wholeLayerHomologyEquiv` yields the class of `φ = unWholeLayerTermIncl` on the
cocycle. This is the descent identity in the `hdesc` shape of
`wholeLayerLayer_continuous_transition_of_lift`. -/
-- blueprint.tex cf:universal-norms-lc (Zⁱ/Bⁱ descent identity for `UN_U(A) ↪ A^U`)
theorem unWholeLayer_homologyEquiv_descent (z : ↥(unLayerCycles A U i)) :
    wholeLayerHomologyEquiv A U i
        (((tateCohomologyFunctor i).map (layerUniversalNormsSubtype A U)).hom
          ((unLayerHomologyEquiv A U i).symm (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk
          (⟨unWholeLayerTermIncl A U i z.val,
            unWholeLayerTermIncl_mapsTo_cycles U i z.val z.property⟩
            : ↥(wholeLayerCycles A U i)) :=
  un_moduleCatHomologyIso_hom_homologyMap_mkQ (unWholeScMap A U i) z
    (unWholeLayerTermIncl_mapsTo_cycles U i z.val z.property)

end TermLevelInclusionLift

section TransitionPresentation

variable {A : Rep k G} [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Presentation naturality of the UN homology-carrier transition**
(`\label{cf:flexibility}`, `\label{cf:universal-norms-lc}`, `i ≤ -2`).  For
`V ≤ U` open normal and `n ≥ 1` with `i = -(n+1)`, the presentation iso
`tateNegIsoHomology` (which underlies `unHomologyCarrierEquiv`) conjugates the UN
Tate-layer transition `restrictedDeflationTransition (layerUniversalNorms A ·) …`
into the UN homology-carrier transition `layerUniversalNormsTransitionHomology`:

  `restrictedDeflationTransition … i hi`
  `    ≫ (tateNegIsoHomology (layerUniversalNormsRep A U) …).hom`
  `  = (tateNegIsoHomology (layerUniversalNormsRep A V) …).hom`
  `      ≫ layerUniversalNormsTransitionHomology hVU n`.

This is the UN-instantiation, at `F := univNormFamily A`, of
`flexibilityResidualTransitionHomology_presentation_conj`
(`FlexibilityUNCarrierBridge.lean`) — equivalently the residual-submodule
analogue of `tateNegLayerPresentation_transition_conj`
(`GeneralDegreePresentation.lean`).  All three of
`(univNormFamily A).residualRep · = layerUniversalNormsRep A ·`
(`univNormFamily_residualRep`), `(univNormFamily A).transition hVU i hi =
restrictedDeflationTransition …` (`FlexibleFamily.transition`), and
`flexibilityResidualTransitionHomology (univNormFamily A) hVU n =
layerUniversalNormsTransitionHomology hVU n` hold definitionally
(proof-irrelevant `le_comap` / `transition_le` arguments), so the statement is
the symmetric form of that lemma at `F := univNormFamily A`. -/
-- blueprint.tex cf:flexibility (general-degree transition naturality square, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem unTateLayerPresentation_transition_conj {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (i : ℤ) (hi : i ≤ -1) (n : ℕ)
    (hmn : i = -((n : ℤ) + 1)) [NeZero n] :
    CFT.ClassFormations.restrictedDeflationTransition hVU
          (layerUniversalNorms A V) (layerUniversalNorms A U)
          (layerUniversalNorms_le_comap A V) (layerUniversalNorms_le_comap A U)
          (layerUniversalNorms_transition_le hVU) i hi
        ≫ (tateNegIsoHomology (layerUniversalNormsRep A U) i n hmn).hom
      = (tateNegIsoHomology (layerUniversalNormsRep A V) i n hmn).hom
        ≫ layerUniversalNormsTransitionHomology (A := A) hVU n :=
  -- `F := univNormFamily A`: `residualRep`, `transition` and
  -- `flexibilityResidualTransitionHomology` reduce definitionally to the UN
  -- objects above, so this is the symmetric form of the residual lemma.
  (flexibilityResidualTransitionHomology_presentation_conj (univNormFamily A)
    hi n hmn hVU).symm

end TransitionPresentation

section AssemblyInclusionContinuity

-- `Fintype (G ⧸ U.toSubgroup)` is derived from the global instance `instFintypeQuotV`
-- (`RestrictedDeflationNeg.lean`, via `OpenSubgroup`'s `Finite (G ⧸ ·)` under
-- `CompactSpace G`); do not add a separate explicit `[Finite …]` variable here, or
-- the presentation-equiv applications resolve to a mismatched Fintype instance.
variable {A : Rep k G} (hlc : IsLevelCompact A)
  (U : OpenNormalSubgroup G)

/-- **Continuity of the abstract UN→whole Tate-layer inclusion map** (Tate-layer
level, degree `i`).  The map
`(tateCohomologyFunctor i).map (layerUniversalNormsSubtype A U)`
(the functorial image of the coefficient inclusion `UN_U(A) ↪ A^U`) is continuous
from the abstract UN Tate layer `unLayerLayerTopology` into the whole-layer Tate
layer `wholeLayerLayerTopology`.  Cross-object analogue (UN source, whole-layer
target, same `U`) of the descent-plumbing lemma
`wholeLayerLayer_continuous_transition_of_lift`
(`WholeLayerHomologyCompact.lean`), assembled from the term-level lift chunk
`...-4-1`: the continuous cocycle-preserving inclusion `φ =
unWholeLayerTermIncl A U i` (`unWholeLayerTermIncl_continuous`,
`unWholeLayerTermIncl_mapsTo_cycles`) and the `Zⁱ/Bⁱ` descent identity
`unWholeLayer_homologyEquiv_descent`.  The genuine quotient/subspace descent
content (subspace continuity of the restricted cocycle map via
`Continuous.subtype_mk`, the quotient universal property
`isQuotientMap_mkQ.continuous_iff`, and `mkQ` continuity) is discharged here. -/
-- blueprint.tex cf:universal-norms-lc (abstract UN→whole Tate-layer inclusion continuous)
theorem unLayer_continuous_inclusionLayerMap (i : ℤ) :
    @Continuous _ _ (unLayerLayerTopology hlc U i) (wholeLayerLayerTopology hlc U i)
      ⇑((tateCohomologyFunctor i).map (layerUniversalNormsSubtype A U)).hom := by
  let tTV : TopologicalSpace ((unLayerSc (A := A) U i).X₂) :=
    layerUniversalNormsTermTopology hlc U i
  let tTU : TopologicalSpace ((wholeLayerSc (A := A) U i).X₂) := wholeLayerTermTopology hlc U i
  let tCV : TopologicalSpace ↥(unLayerCycles (A := A) U i) := unLayerCyclesTopology hlc U i
  let tCU : TopologicalSpace ↥(wholeLayerCycles (A := A) U i) := wholeLayerCyclesTopology hlc U i
  let tQV : TopologicalSpace (unLayerQuot (A := A) U i) := unLayerQuotTopology hlc U i
  let tQU : TopologicalSpace (wholeLayerQuot (A := A) U i) := wholeLayerQuotTopology hlc U i
  let tLV : TopologicalSpace ((tateCohomologyFunctor i).obj (layerUniversalNormsRep A U)) :=
    unLayerLayerTopology hlc U i
  -- The restricted cocycle map `ψ_Z : Zⁱ_UN → Zⁱ_{A^U}` is continuous (subspace topologies).
  have hψc : @Continuous _ _ tCV tCU (fun z : ↥(unLayerCycles (A := A) U i) =>
      (⟨unWholeLayerTermIncl A U i z.val, unWholeLayerTermIncl_mapsTo_cycles U i z.val z.property⟩
        : ↥(wholeLayerCycles (A := A) U i))) :=
    (@Continuous.comp _ _ _ tCV tTV tTU _ _ (unWholeLayerTermIncl_continuous hlc U i)
      (@continuous_induced_dom _ _ (Subtype.val : ↥(unLayerCycles (A := A) U i) → _) tTV)
      ).subtype_mk (fun z => unWholeLayerTermIncl_mapsTo_cycles U i z.val z.property)
  -- It descends to the concrete models `Zⁱ/Bⁱ` (quotient universal property + descent identity).
  have hφq : @Continuous _ _ tQV tQU
      (fun q => wholeLayerHomologyEquiv A U i
        (((tateCohomologyFunctor i).map (layerUniversalNormsSubtype A U)).hom
          ((unLayerHomologyEquiv A U i).symm q))) := by
    refine ((unLayerBoundaries (A := A) U i).isQuotientMap_mkQ).continuous_iff.mpr
      (((wholeLayerBoundaries (A := A) U i).continuous_mkQ.comp hψc).congr (fun z => ?_))
    simp only [Function.comp_apply, Submodule.mkQ_apply]
    exact (unWholeLayer_homologyEquiv_descent U i z).symm
  -- Both layer topologies are induced along the model equivalences.
  refine continuous_induced_rng.2 ((hφq.comp continuous_induced_dom).congr fun x => ?_)
  simp only [Function.comp_apply, AddEquiv.symm_apply_apply]

/-- **Continuity of the UN→whole homology-carrier inclusion map** (deliverable 3
of the parent).  For `[IsLevelCompact A]`, `n ≥ 1`, `U : OpenNormalSubgroup G`,
the homology functoriality of the coefficient inclusion `UN_U(A) ↪ A^U`,
`groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup)) (layerUniversalNormsSubtype A U) n
: Hₙ(G/U, UN_U(A)) ⟶ Hₙ(G/U, A^U)` (`= groupHomology.map 𝟙 (unInclusion F U ≫
F.inclusion U) n` by `unInclusion_comp_inclusion`, independent of `F`), is
continuous from the UN homology carrier `unHomologyCarrierTopology hlc U n` into
the whole-layer homology carrier `homologyCarrierTopology hlc U n`.

Obtained by transporting the abstract Tate-layer inclusion continuity
`unLayer_continuous_inclusionLayerMap` (at `i = -(n+1)`) across the two
presentation homeomorphisms `unHomologyCarrierEquiv` / `homologyCarrierEquiv`
(inducing by `rfl`), using the coefficient-naturality of the presentation iso
`tateNegIsoHomology_hom_naturality` at `layerUniversalNormsSubtype A U` to
identify the conjugate of the carrier map with the abstract Tate-layer map.  This
is the ingredient that makes the König fibre closed (preimage of a singleton in
the Hausdorff `A^U` carrier). -/
-- blueprint.tex cf:universal-norms-lc (UN→whole homology-carrier inclusion continuous)
theorem unLayer_continuous_inclusionHomologyMap (n : ℕ) [NeZero n] :
    @Continuous _ _ (unHomologyCarrierTopology hlc U n) (homologyCarrierTopology hlc U n)
      ⇑(groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
          (layerUniversalNormsSubtype A U) n).hom := by
  -- The coefficient-naturality square of the presentation iso, read across the presentation
  -- `inv`s (which are `⇑(unHomologyCarrierEquiv U n).symm`, `⇑(homologyCarrierEquiv U n).symm`).
  have hsq : (tateNegIsoHomology (layerUniversalNormsRep A U) (-((n : ℤ) + 1)) n rfl).inv
        ≫ (tateCohomologyFunctor (-((n : ℤ) + 1))).map (layerUniversalNormsSubtype A U)
      = groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup)) (layerUniversalNormsSubtype A U) n
        ≫ (tateNegIsoHomology (Rep.quotientToInvariants A U.toSubgroup) (-((n : ℤ) + 1)) n
          rfl).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact tateNegIsoHomology_hom_naturality (layerUniversalNormsSubtype A U) (-((n : ℤ) + 1)) n rfl
  -- Both carrier topologies are induced along the presentation `inv`s: the conjugate of the
  -- carrier map is the continuous abstract Tate-layer inclusion map.
  let tLV : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (layerUniversalNormsRep A U)) :=
    unLayerLayerTopology hlc U (-((n : ℤ) + 1))
  let tLU : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (Rep.quotientToInvariants A U.toSubgroup)) :=
    wholeLayerLayerTopology hlc U (-((n : ℤ) + 1))
  let tCV : TopologicalSpace (groupHomology (layerUniversalNormsRep A U) n) :=
    unHomologyCarrierTopology hlc U n
  refine continuous_induced_rng.2
    (((unLayer_continuous_inclusionLayerMap hlc U (-((n : ℤ) + 1))).comp
      continuous_induced_dom).congr fun x => ?_)
  exact congrArg (fun m => m.hom x) hsq

end AssemblyInclusionContinuity

section UNTransitionContinuity

variable {A : Rep k G} (hlc : IsLevelCompact A) [TotallyDisconnectedSpace G]
  {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
  (n : ℕ) [NeZero n]

omit [TotallyDisconnectedSpace G] in
/-- **Continuity of the UN homology-carrier norm-transition** (deliverable 2 of
the grandparent).  For `[IsLevelCompact A]`, `G` compact totally disconnected,
`V ≤ U` open normal and `n ≥ 1`, the UN homology-carrier transition
`layerUniversalNormsTransitionHomology hVU n : Hₙ(G/V, UN_V(A)) ⟶ Hₙ(G/U, UN_U(A))`
(`GeneralDegreeNormKernelDescent.lean`) is continuous for the compact-Hausdorff
`unHomologyCarrierTopology` on source and target.

UN analogue of `layerNormTransitionHomology_continuous`
(`WholeLayerHomologyCompact.lean`): transport the UN Tate-layer transition
continuity `unLayerLayer_continuous_transition` (at `i = -(n+1) ≤ -2`, child
`...-3-1`) across the two presentation homeomorphisms `unHomologyCarrierEquiv`
(inducing by `rfl`), and use the presentation conjugation naturality square
`unTateLayerPresentation_transition_conj` (child `...-3-2`) to identify the
conjugate of the carrier map with the Tate-layer transition. -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
theorem layerUniversalNormsTransitionHomology_continuous :
    @Continuous _ _ (unHomologyCarrierTopology hlc V n) (unHomologyCarrierTopology hlc U n)
      ⇑(layerUniversalNormsTransitionHomology (A := A) hVU n).hom := by
  have hn1 : (1 : ℤ) ≤ (n : ℤ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hi : (-((n : ℤ) + 1)) ≤ -1 := by omega
  have hi2 : (-((n : ℤ) + 1)) ≤ -2 := by omega
  -- The naturality square `unTateLayerPresentation_transition_conj`, read across the
  -- presentation `inv`s (which are `⇑(unHomologyCarrierEquiv _ n).symm`).
  have hsq : (tateNegIsoHomology (layerUniversalNormsRep A V) (-((n : ℤ) + 1)) n rfl).inv
        ≫ restrictedDeflationTransition hVU (layerUniversalNorms A V) (layerUniversalNorms A U)
          (layerUniversalNorms_le_comap A V) (layerUniversalNorms_le_comap A U)
          (layerUniversalNorms_transition_le hVU) (-((n : ℤ) + 1)) hi
      = layerUniversalNormsTransitionHomology (A := A) hVU n
        ≫ (tateNegIsoHomology (layerUniversalNormsRep A U) (-((n : ℤ) + 1)) n rfl).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact unTateLayerPresentation_transition_conj (A := A) hVU (-((n : ℤ) + 1)) hi n rfl
  -- Both carrier topologies are induced along `⇑(unHomologyCarrierEquiv _ n).symm`: the
  -- conjugate of the carrier map is the continuous UN Tate-layer transition.
  let tLV : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (layerUniversalNormsRep A V)) :=
    unLayerLayerTopology hlc V (-((n : ℤ) + 1))
  let tLU : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (layerUniversalNormsRep A U)) :=
    unLayerLayerTopology hlc U (-((n : ℤ) + 1))
  let tCV : TopologicalSpace (groupHomology (layerUniversalNormsRep A V) n) :=
    unHomologyCarrierTopology hlc V n
  refine continuous_induced_rng.2
    (((unLayerLayer_continuous_transition hlc hVU (-((n : ℤ) + 1)) hi hi2).comp
      continuous_induced_dom).congr fun x => ?_)
  exact congrArg (fun m => m.hom x) hsq

end UNTransitionContinuity

end CFT.ClassFormations
