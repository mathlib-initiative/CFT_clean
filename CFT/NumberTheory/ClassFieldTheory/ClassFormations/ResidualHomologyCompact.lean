/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityLayerCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityResidualTransition


/-!
# Part 9: compact topology on the residual homology carrier `Hₙ(G/V, A(V))`

This module builds the compact-Hausdorff topological-additive-group topology on
the *residual* general-degree homology carrier
`groupHomology (F.residualRep V) n`, the residual analogue of

* `homologyCarrierTopology*` (`WholeLayerHomologyCompact.lean`), on the whole
  fixed layer `A^V = fixedRep A V`, and
* `unHomologyCarrierTopology*` (`UNCarrierHomologyCompact.lean`), on the
  universal-norm layer `UN_V(A)`.

The construction reuses the abstract flexibility Tate-layer model of
`FlexibilityLayerCompact.lean`: the compact-Hausdorff topological-group topology
`flexLayerTopology hlc F V i` on `(tateCohomologyFunctor i).obj (F.residualRep V)`
(built from the concrete `Zⁱ/Bⁱ` cycles/quotient model via
`flexLayerHomologyEquiv`), specialised at `i = -(n+1)` (with `[NeZero n]`), and
transported to the group-homology carrier along the presentation iso
`tateNegIsoHomology`.  This is exactly how `homologyCarrierTopology` is obtained
from `wholeLayerLayerTopology` in the whole-layer case.

## Faithfulness note (closedness)

As documented at length in `FlexibilityLayerCompact.lean`, the blueprint
(`cf:flexibility`) requires each `A(V) ⊆ A^V` to be a **closed** `G`-submodule,
but the bundled `FlexibleFamily` structure encodes only `G/V`-invariance, which
is not topological closedness, and carries no topology (`hlc`).  Compactness and
Hausdorffness of the carrier genuinely need topological closedness, so — exactly
as `flexLayerTopology_compactSpace` / `_t2Space` do — the `_compactSpace` and
`_t2Space` deliverables here take the explicit closedness premise

  `hcl : ∀ V, @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))`.

This is a faithful blueprint premise (the "closed submodule" hypothesis of
`cf:flexibility`), not a strengthening of any conclusion; the topology and the
`IsTopologicalAddGroup` deliverable need only `hlc`.
-/

@[expose] public section

open CategoryTheory ContinuousCohomology Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

section ResidualHomologyCarrier

variable {A : Rep k G} (hlc : IsLevelCompact A) (F : FlexibleFamily A)
  (V : OpenNormalSubgroup G) [Finite (G ⧸ V.toSubgroup)] (n : ℕ) [NeZero n]

/-- **The presentation `AddEquiv`** from the abstract flexibility Tate layer at
`i = -(n+1)` to the residual group-homology carrier `Hₙ(G/V, A(V))`, extracted
from the presentation iso `tateNegIsoHomology (F.residualRep V)`.  Residual
analogue of `homologyCarrierEquiv` / `unHomologyCarrierEquiv`. -/
-- blueprint.tex cf:flexibility (i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
noncomputable def residualHomologyCarrierEquiv :
    (tateCohomologyFunctor (-((n : ℤ) + 1))).obj (F.residualRep V) ≃+
      groupHomology (F.residualRep V) n :=
  (tateNegIsoHomology (F.residualRep V) (-((n : ℤ) + 1)) n rfl).toLinearEquiv.toAddEquiv

omit [Finite (G ⧸ V.toSubgroup)] in
/-- `residualHomologyCarrierEquiv` is the presentation iso's `hom` (the unfolding point,
so consumers rewrite with this lemma rather than unfolding the definition). -/
theorem residualHomologyCarrierEquiv_apply
    (z : (tateCohomologyFunctor (-((n : ℤ) + 1))).obj (F.residualRep V)) :
    residualHomologyCarrierEquiv F V n z
      = (tateNegIsoHomology (F.residualRep V) (-((n : ℤ) + 1)) n rfl).hom.hom z :=
  rfl

omit [Finite (G ⧸ V.toSubgroup)] in
/-- `(residualHomologyCarrierEquiv F V n).symm` is the presentation iso's `inv`. -/
theorem residualHomologyCarrierEquiv_symm_apply (x : groupHomology (F.residualRep V) n) :
    (residualHomologyCarrierEquiv F V n).symm x
      = (tateNegIsoHomology (F.residualRep V) (-((n : ℤ) + 1)) n rfl).inv.hom x :=
  rfl

/-- **Compact-Hausdorff topological-group topology on the residual homology
carrier** `Hₙ(G/V, A(V))`.  Transport of the abstract flexibility Tate-layer
topology `flexLayerTopology` at `i = -(n+1)` along the presentation `AddEquiv`
`residualHomologyCarrierEquiv` (induced along its inverse).  With this topology
`residualHomologyCarrierEquiv.symm` is inducing by `rfl`.  Residual analogue of
`homologyCarrierTopology` / `unHomologyCarrierTopology`. -/
-- blueprint.tex cf:flexibility (i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
@[reducible] noncomputable def residualHomologyCarrierTopology :
    TopologicalSpace (groupHomology (F.residualRep V) n) :=
  TopologicalSpace.induced ⇑(residualHomologyCarrierEquiv F V n).symm
    (flexLayerTopology hlc F V (-((n : ℤ) + 1)))

/-- **The residual homology carrier is compact** for
`residualHomologyCarrierTopology`.  Transported across the homeomorphism
`residualHomologyCarrierEquiv.symm` (inducing by `rfl`) from the compact abstract
flexibility Tate layer (`flexLayerTopology_compactSpace`, using `hcl`).  Residual
analogue of `homologyCarrierTopology_compactSpace` /
`unHomologyCarrierTopology_compactSpace`. -/
-- blueprint.tex cf:flexibility (i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualHomologyCarrierTopology_compactSpace
    (hcl : ∀ W : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology W.toOpenSubgroup) (SetLike.coe (F.sub W))) :
    @CompactSpace _ (residualHomologyCarrierTopology hlc F V n) := by
  let tL : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (F.residualRep V)) :=
    flexLayerTopology hlc F V (-((n : ℤ) + 1))
  have : @CompactSpace _ tL :=
    flexLayerTopology_compactSpace hlc F V (-((n : ℤ) + 1)) hcl
  let : TopologicalSpace (groupHomology (F.residualRep V) n) :=
    residualHomologyCarrierTopology hlc F V n
  exact (Equiv.toHomeomorphOfIsInducing
    (residualHomologyCarrierEquiv F V n).symm.toEquiv ⟨rfl⟩).symm.compactSpace

/-- **The residual homology carrier is Hausdorff** for
`residualHomologyCarrierTopology`.  Transported across
`residualHomologyCarrierEquiv.symm` (inducing by `rfl`) from the Hausdorff
abstract flexibility Tate layer (`flexLayerTopology_t2Space`, using `hcl`).
Residual analogue of `homologyCarrierTopology_t2Space` /
`unHomologyCarrierTopology_t2Space`. -/
-- blueprint.tex cf:flexibility (i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualHomologyCarrierTopology_t2Space
    (hcl : ∀ W : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology W.toOpenSubgroup) (SetLike.coe (F.sub W))) :
    @T2Space _ (residualHomologyCarrierTopology hlc F V n) := by
  let tL : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (F.residualRep V)) :=
    flexLayerTopology hlc F V (-((n : ℤ) + 1))
  have : @T2Space _ tL :=
    flexLayerTopology_t2Space hlc F V (-((n : ℤ) + 1)) hcl
  let : TopologicalSpace (groupHomology (F.residualRep V) n) :=
    residualHomologyCarrierTopology hlc F V n
  exact (Equiv.toHomeomorphOfIsInducing
    (residualHomologyCarrierEquiv F V n).symm.toEquiv ⟨rfl⟩).symm.t2Space

/-- **The residual homology carrier is a topological additive group** for
`residualHomologyCarrierTopology`.  Transported across
`residualHomologyCarrierEquiv.symm` (inducing by `rfl`) from the topological
additive group abstract flexibility Tate layer
(`flexLayerTopology_isTopologicalAddGroup`).  Residual analogue of
`homologyCarrierTopology_isTopologicalAddGroup` /
`unHomologyCarrierTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:flexibility (i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualHomologyCarrierTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup _ (residualHomologyCarrierTopology hlc F V n) _ := by
  let tL : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (F.residualRep V)) :=
    flexLayerTopology hlc F V (-((n : ℤ) + 1))
  have : @IsTopologicalAddGroup _ tL _ :=
    flexLayerTopology_isTopologicalAddGroup hlc F V (-((n : ℤ) + 1))
  let : TopologicalSpace (groupHomology (F.residualRep V) n) :=
    residualHomologyCarrierTopology hlc F V n
  exact Topology.IsInducing.isTopologicalAddGroup
    (residualHomologyCarrierEquiv F V n).symm ⟨rfl⟩

end ResidualHomologyCarrier

section ResidualTransitionContinuity

-- The section keeps `port-source`'s ambient `[TotallyDisconnectedSpace G]` (with
-- `CompactSpace G`, i.e. `G` profinite); here the bridge lemma
-- `flexibilityResidualTransitionHomology_presentation_conj` no longer needs it, so the
-- theorem below omits it.
variable [TotallyDisconnectedSpace G]
  {A : Rep k G} (hlc : IsLevelCompact A) (F : FlexibleFamily A)
  {W V : OpenNormalSubgroup G} (hWV : (W : Subgroup G) ≤ (V : Subgroup G))
  (n : ℕ) [NeZero n]

omit [TotallyDisconnectedSpace G] in
/-- **Continuity of the residual-rep homology-carrier transition**
(`cf:flexibility`, general-degree, residual layer).  For `W ≤ V` open normal and
`[IsLevelCompact A]`, the residual homology-carrier transition
`flexibilityResidualTransitionHomology F hWV n : Hₙ(G/W, A(W)) ⟶ Hₙ(G/V, A(V))`
is continuous for `residualHomologyCarrierTopology` on source and target.  This
is the residual analogue of `layerNormTransitionHomology_continuous`
(`WholeLayerHomologyCompact.lean`), obtained by transporting the Tate-level
transition continuity `flexLayer_continuous_transition` (at `i = -(n+1)`, `i ≤ -2`)
across the two presentation homeomorphisms `residualHomologyCarrierEquiv`
(inducing by `rfl`), using the presentation naturality square
`flexibilityResidualTransitionHomology_presentation_conj` to identify the
conjugate of the carrier map with the Tate-layer transition. -/
-- blueprint.tex cf:flexibility (i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem flexibilityResidualTransitionHomology_continuous :
    @Continuous _ _ (residualHomologyCarrierTopology hlc F W n)
      (residualHomologyCarrierTopology hlc F V n)
      ⇑(flexibilityResidualTransitionHomology F hWV n).hom := by
  -- Length (~43 lines): necessary as written. Half of it is the four explicit topologies
  -- (`let tLW … tCV`) that `@Continuous` needs on carriers with no global instance; the
  -- rest is the three-step composite and the pointwise conjugation. No general lemma to
  -- extract beyond the `_apply` API lemmas above (already extracted); the strategy is the
  -- direct transport and is not circular.
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hi : (-((n : ℤ) + 1)) ≤ -1 := by omega
  have hi2 : (-((n : ℤ) + 1)) ≤ -2 := by omega
  let tLW : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (F.residualRep W)) :=
    flexLayerTopology hlc F W (-((n : ℤ) + 1))
  let tLV : TopologicalSpace
      ((tateCohomologyFunctor (-((n : ℤ) + 1))).obj (F.residualRep V)) :=
    flexLayerTopology hlc F V (-((n : ℤ) + 1))
  let tCW : TopologicalSpace (groupHomology (F.residualRep W) n) :=
    residualHomologyCarrierTopology hlc F W n
  let tCV : TopologicalSpace (groupHomology (F.residualRep V) n) :=
    residualHomologyCarrierTopology hlc F V n
  -- The two presentation homeomorphisms (inducing by `rfl`).
  have heW : @Continuous _ _ tCW tLW ⇑(residualHomologyCarrierEquiv F W n).symm :=
    continuous_induced_dom
  have heV : @Continuous _ _ tLV tCV ⇑(residualHomologyCarrierEquiv F V n) :=
    continuous_induced_rng.2 (by
      rw [AddEquiv.symm_comp_self]
      exact continuous_id)
  -- The Tate-layer transition is continuous (the analytic content, sibling task).
  have hmid : @Continuous _ _ tLW tLV
      ⇑(F.transition (show W ≤ V from hWV) (-((n : ℤ) + 1)) hi).hom :=
    flexLayer_continuous_transition hlc F (show W ≤ V from hWV) (-((n : ℤ) + 1)) hi hi2
  have hcomp : @Continuous _ _ tCW tCV
      (fun x => (residualHomologyCarrierEquiv F V n)
        ((F.transition (show W ≤ V from hWV) (-((n : ℤ) + 1)) hi).hom
          ((residualHomologyCarrierEquiv F W n).symm x))) :=
    (heV.comp hmid).comp heW
  -- Function-level conjugation from the presentation naturality square.
  have hconj := flexibilityResidualTransitionHomology_presentation_conj F hi n rfl hWV
  -- The presentation `AddEquiv` coercions are the presentation iso's `hom`/`inv`.
  refine hcomp.congr (fun x => ?_)
  rw [residualHomologyCarrierEquiv_apply, residualHomologyCarrierEquiv_symm_apply]
  have happ := congrArg
    (fun m : (tateCohomologyFunctor (-((n : ℤ) + 1))).obj (F.residualRep W) ⟶
        groupHomology (F.residualRep V) n =>
      m.hom ((tateNegIsoHomology (F.residualRep W) (-((n : ℤ) + 1)) n rfl).inv.hom x))
    hconj
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  -- `happ : flexTrans.hom (presW.hom.hom (presW.inv.hom x))`
  --        `= presV.hom.hom (F.transition.hom (presW.inv.hom x))`
  rw [← happ]
  congr 1
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]

end ResidualTransitionContinuity

end ClassFieldTheory
