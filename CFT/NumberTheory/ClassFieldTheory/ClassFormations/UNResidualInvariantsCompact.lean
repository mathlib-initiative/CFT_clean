/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DegreeZeroFlexibilityResidualCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNDegreeZeroFlexibility


/-!
# Part 9: compact-Hausdorff topology on the `\UN` residual invariants `(A(U))^{G/U}`

This module builds the residual-sub compact-Hausdorff **layer** API that the
`\UN` degree-`0` residual-sub fibre inverse system needs (blueprint
`\label{cf:universal-norms-lc}`, degree-`0` column).  It is the `\UN`-analogue of
`DegreeZeroFlexibilityResidualCompact.lean` (`flexResidualInvariantsTopology`,
`flexResidualInvariants_compactSpace`, `continuous_residualInvariantsTransition`,
`residualNormSubmodule_isClosed`), transported onto the `UNFlexibleFamily`
residual sub-layers `A(U) = F.sub U = F.residualRep U` and their
`G/U`-invariants `(A(U))^{G/U} = (F.residualRep U).ρ.invariants`.

## Reuse

`structure UNFlexibleFamily` (`UNFlexibleFamily.lean`) carries exactly the four
fields of `structure FlexibleFamily` (`TateLESDefs.lean`) — `sub`, `invt`,
`univNorm_le`/`layerUniversalNorms_le`, `transition_le` — so it maps
field-for-field onto a `FlexibleFamily` (`UNFlexibleFamily.toFlexibleFamily`).
Under this conversion `residualRep`, `residualNormTransitionMap`,
`residualInvariantsTransition` and `tateNormToInvariants` are all definitionally
the `FlexibleFamily` ones, so we reuse the entire compact-Hausdorff layer API of
`DegreeZeroFlexibilityResidualCompact.lean` (and the coefficient-topology API of
`FlexibilityLayerCompact.lean`) rather than re-proving it.

## Faithfulness note (closedness)

Exactly as in `FlexibilityLayerCompact.lean` / `DegreeZeroFlexibilityResidualCompact.lean`,
compactness of `A(U)` (hence of its invariants) genuinely needs topological
closedness of `A(U) ⊆ A^U`, which `UNFlexibleFamily` encodes only as
`G/U`-invariance (`invt`), not topological closedness.  So the
`CompactSpace`/`IsClosed` statements thread the explicit premise

  `hcl : ∀ V, @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))`.

This is a faithful blueprint premise, not a strengthening of any conclusion; the
assembly task supplies it.

## Main definitions and results

* `UNFlexibleFamily.toFlexibleFamily F` — the field-for-field `FlexibleFamily`.
* `unFlexResidualInvariantsTopology hlc F U` — the subspace topology on
  `(F.residualRep U).ρ.invariants`.
* `unFlexResidualInvariants_compactSpace`, `_t2Space`, `_isTopologicalAddGroup`.
* `continuous_unResidualInvariantsTransition hlc F h` — continuity of `N_{U/V}`.
* `unResidualNormSubmodule_isClosed hlc F U` — `normSubmodule (F.residualRep U)`
  is closed in `(F.residualRep U).ρ.invariants`.
-/

@[expose] public section

open CategoryTheory ContinuousCohomology Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

namespace UNFlexibleFamily

variable {A : Rep k G} (F : UNFlexibleFamily A)

/-- **The faithful flexible family as a `FlexibleFamily`.**  `UNFlexibleFamily`
carries exactly the four fields of `FlexibleFamily` (`sub`, `invt`,
`layerUniversalNorms_le`, `transition_le`), so it maps field-for-field.  Under
this conversion `residualRep`, `residualNormTransitionMap`,
`residualInvariantsTransition` and `tateNormToInvariants` are all definitionally
the `FlexibleFamily` ones, which lets us reuse the entire compact-Hausdorff layer
API of `DegreeZeroFlexibilityResidualCompact.lean`. -/
-- blueprint.tex cf:flexibility (`UNFlexibleFamily` is a `FlexibleFamily`)
def toFlexibleFamily : FlexibleFamily A where
  sub := F.sub
  invt := F.invt
  layerUniversalNorms_le := F.univNorm_le
  transition_le := F.transition_le

-- Transparent wrapper (`PORT_STANDARD.md` §3): a field-for-field structure literal repackaging
-- `F`'s four fields as a `FlexibleFamily`. Tagging it lets `F.toFlexibleFamily.sub V` unfold to
-- `F.sub V` at `.implicit`, removing the seam in the two `hcl`-threading theorems below; see
-- `dashboard/definitions/ClassFieldTheory.UNFlexibleFamily.toFlexibleFamily.json`.
attribute [implicit_reducible] toFlexibleFamily

@[simp]
theorem toFlexibleFamily_sub (U : OpenNormalSubgroup G) :
    F.toFlexibleFamily.sub U = F.sub U := rfl

/-- `residualRep` is preserved by `toFlexibleFamily` (definitionally). -/
theorem toFlexibleFamily_residualRep (U : OpenNormalSubgroup G) :
    F.toFlexibleFamily.residualRep U = F.residualRep U := rfl

variable (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G)

/-- **Subspace topology on the `\UN` residual invariants** `(A(U))^{G/U}`
(`cf:universal-norms-lc`, degree-`0` column): the topology induced through
`Subtype.val` from `flexCoeffTopology` on `A(U) = F.residualRep U`.  `\UN`-analogue
of `flexResidualInvariantsTopology`. -/
-- blueprint.tex cf:universal-norms-lc (UN residual invariants topology, degree-0)
@[reducible] noncomputable def unFlexResidualInvariantsTopology :
    TopologicalSpace ↥(F.residualRep U).ρ.invariants :=
  FlexibleFamily.flexResidualInvariantsTopology hlc F.toFlexibleFamily U

/-- **The `\UN` residual invariants are Hausdorff.**  `\UN`-analogue of
`flexResidualInvariants_t2Space`. -/
-- blueprint.tex cf:universal-norms-lc (UN residual invariants Hausdorff, degree-0)
theorem unFlexResidualInvariants_t2Space :
    @T2Space _ (unFlexResidualInvariantsTopology F hlc U) :=
  FlexibleFamily.flexResidualInvariants_t2Space hlc F.toFlexibleFamily U

/-- **The `\UN` residual invariants form a topological additive group.**
`\UN`-analogue of `flexResidualInvariants_isTopologicalAddGroup`. -/
-- blueprint.tex cf:universal-norms-lc (UN residual invariants topological add group, degree-0)
theorem unFlexResidualInvariants_isTopologicalAddGroup :
    @IsTopologicalAddGroup _ (unFlexResidualInvariantsTopology F hlc U) _ :=
  FlexibleFamily.flexResidualInvariants_isTopologicalAddGroup hlc F.toFlexibleFamily U

/-- **The `\UN` residual invariants `(A(U))^{G/U}` are compact** (threading `hcl`):
a closed subset of the compact `A(U)`.  `\UN`-analogue of
`flexResidualInvariants_compactSpace`. -/
-- blueprint.tex cf:universal-norms-lc (UN residual invariants compact, degree-0)
theorem unFlexResidualInvariants_compactSpace
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))) :
    @CompactSpace _ (unFlexResidualInvariantsTopology F hlc U) :=
  FlexibleFamily.flexResidualInvariants_compactSpace hlc F.toFlexibleFamily U hcl

/-- **Continuity of the `\UN` residual invariants norm transition** `N_{U/V}`
(`residualInvariantsTransition`, `UNDegreeZeroFlexibility.lean`) for the layer
topologies (`cf:universal-norms-lc`, degree-`0` column).  Reuses the
`FlexibleFamily` continuity through `toFlexibleFamily` (the transition is
definitionally the `FlexibleFamily` one).  `\UN`-analogue of
`continuous_residualInvariantsTransition`. -/
-- blueprint.tex cf:universal-norms-lc (UN residual invariants norm transition continuous, degree-0)
theorem continuous_unResidualInvariantsTransition {V U : OpenNormalSubgroup G}
    (h : V ≤ U) :
    @Continuous _ _ (unFlexResidualInvariantsTopology F hlc V)
      (unFlexResidualInvariantsTopology F hlc U)
      ⇑(F.residualInvariantsTransition h) :=
  FlexibleFamily.continuous_residualInvariantsTransition hlc F.toFlexibleFamily h

/-- **`normSubmodule (F.residualRep U)` is closed** in `(A(U))^{G/U}`
(`cf:universal-norms-lc`, degree-`0` column): the continuous image of the compact
`A(U)` under `tateNormToInvariants`, hence compact, hence closed in the Hausdorff
residual invariants.  `\UN`-analogue of `residualNormSubmodule_isClosed`. -/
-- blueprint.tex cf:universal-norms-lc (UN normSubmodule closed in residual invariants, degree-0)
theorem unResidualNormSubmodule_isClosed
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))) :
    @IsClosed _ (unFlexResidualInvariantsTopology F hlc U)
      (SetLike.coe (ContinuousCohomology.normSubmodule (F.residualRep U))) :=
  FlexibleFamily.residualNormSubmodule_isClosed hlc F.toFlexibleFamily U hcl

end UNFlexibleFamily

end ClassFieldTheory
