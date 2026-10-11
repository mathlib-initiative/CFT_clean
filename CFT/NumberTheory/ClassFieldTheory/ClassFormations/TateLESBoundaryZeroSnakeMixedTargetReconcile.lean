/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeMixedCore

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeTargetTopology

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerTateZeroIso

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnFiniteLayerBridge


/-!
# Part 9(d): target/coefficient reconciliation for the zero-branch bridge
(`profinite-cup-8-6-1-1-2-4-2`)

This module supplies the **target/coefficient reconciliation** piece of the
zero-branch (`n = -1`) finite-layer `tateδ` bridge
`profinite-cup-8-6-1-1-2-4` (theorem `unSnakeδFactored_zero_bridge_eq_tateδ`,
`UNSurjectivityColumnFiniteLayerBridgeZero.lean`).

After the norm-seam rewrite (`tateδNegOne_seam`) the bridge RHS is the
homogeneous snake-vs-snake identity, and the `-4-1` core lemma
`unSnakeδFactored_U_eq_normSESδ` rewrites the LHS connecting map to
`kernelBridgeNegOne ≫ normSESδ ≫ unSnakeTargetPres`.  What remains, on the
common `kernelBridgeNegOne ≫ normSESδ` prefix, is the identity of the two
**target** legs:

    unSnakeTargetPres A' A A'' i j hij hexact hmono V hV
        ≫ unSnakeTargetLayerToTateZero A' A A'' i j hij hexact hmono V
        ≫ (profiniteLayerTateZeroIso A' V).inv
      = (tateZeroCokernelIso (unSurjColumn A A'' j V).X₁).hom
        ≫ (TateCohomology.tateCohomologyFunctor ((-1 : ℤ) + 1)).map
            ((unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono V).inv
              ≫ (flexibleFamilyResidual A' A A'' i j hij hexact hmono).inclusion V)

Both sides are maps `cokernel N_{X₁} ⟶ Θ⁰(G⧸V, (A')^V)`.

## Route

The cokernel projection `cokernel.π N_{X₁}` is epi, so it suffices to prove the
identity after precomposing with it.  On the numerators the two cokernel
presentations of the SES source `X₁ = A'(V)` collapse:

* `cokernelπ_unSnakeTargetPres`:  `π ≫ unSnakeTargetPres = incl ≫ π(unResidualNorm)`;
* `cokernel.π_desc` for `unSnakeTargetLayerToTateZero`:
  `π(unResidualNorm) ≫ q_U = mkQ` (comap-norm quotient);
* `cokernelπ_comp_tateZeroCokernelIso_hom`:  `π ≫ tateZeroCokernelIso.hom = tateZeroπ`;
* `tateZeroπ_comp_tateCohomologyFunctor_map`:  degree-`0` coefficient naturality of
  `tateZeroπ`.

After these the identity is the pure quotient-of-invariants reconciliation
`targetNumeratorReconcile`, comparing the ModuleCat/full-`G` presentation
(`incl`, `mkQ`, `profiniteLayerTateZeroIso`) with the `Rep (G⧸V)` presentation
(`coeffInvariantsMap`, `tateZeroπ`).  Both send a residual class `c ∈ (A'(V))^{G⧸V}` to
the same underlying `A'`-vector — the `i`-preimage `unResidualPreimage` of its ambient
value — because both `incl` and the layer inclusion `coeff` are realized by that preimage.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

open TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
  (hij : i ≫ j = 0)
  (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
  (hmono : Function.Injective i.hom.toLinearMap) (V : OpenNormalSubgroup G)

omit [TotallyDisconnectedSpace G] in
/-- **The numerator/coefficient reconciliation** (child `-4-2-1`).  On the numerators of
the two cokernel presentations of `X₁ = A'(V)`, the left-column inclusion `incl` followed
by the comap-norm quotient `mkQ` and the layer degree-`0` identification
`profiniteLayerTateZeroIso.inv` coincides with the invariants map of the layer inclusion
`coeff : A'(V) ↪ (A')^V` followed by the canonical surjection `tateZeroπ` onto
`Θ⁰(G⧸V, (A')^V)`.  This is the pure quotient-of-invariants reconciliation of the
ModuleCat/full-`G` world (`incl`, `mkQ`, `layerTateZeroQuotEquiv`) with the `Rep (G⧸V)`
world (`coeffInvariantsMap`, `normSubmodule`): universal-norm layers are `G`-invariant, so
both send a residual class `c` to the `i`-preimage `unResidualPreimage` of its ambient
value.  Isolated as the last purely-coefficient obligation of the target reconciliation
(the `-2-1`-style coefficient bridge). -/
-- blueprint.tex cf:tate-les-lc(i) (coefficient numerator identity)
-- Long proof (≈61 lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Necessary?  Three element-level identities (`hkey` on the underlying `A'`-vector,
--   `hcoef` in the invariants, `hq` in the quotient) and the final `change` to the common
--   `tateCohomologyZeroIso.inv` form; `hkey` carries the `i`-injectivity argument.
-- * Lemma to extract?  `hw` is `Iso.inv_hom_id` at an element (`ConcreteCategory.congr_hom`);
--   the rest is specific to the residual iso `unSurjColumnResidualLayerRepIso`.
-- * Suboptimal or circular?  No.
theorem targetNumeratorReconcile (hV : UNNormImageSurjAt A A'' j V) :
    ModuleCat.ofHom (unResidualInvariantsIncl A' A A'' i j hexact hmono V)
        ≫ ModuleCat.ofHom ((normImage A' V).comap (invariants A'.ρ).subtype).mkQ
        ≫ (profiniteLayerTateZeroIso A' V).inv
      = ModuleCat.ofHom (coeffInvariantsMap
          ((unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono V).inv
            ≫ (flexibleFamilyResidual A' A A'' i j hij hexact hmono).inclusion V))
        ≫ tateZeroπ (Rep.quotientToInvariants A' V.toSubgroup) := by
  have _ := hV
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun c => ?_
  -- Name the residual coefficient morphism `φ : A'(V) ⟶ (A')^V`, ascribing its domain as
  -- `unResidualRep` (defeq to `(unSurjColumn …).X₁`, `unSurjColumn_X₁` is `rfl`) so that
  -- `coeffInvariantsMap φ c` — with `c : (unResidualRep …).ρ.invariants` — is type-correct
  -- under the `instances` transparency `rw` uses to build motives.
  set φ : unResidualRep A A'' j V ⟶ Rep.quotientToInvariants A' V.toSubgroup :=
    (unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono V).inv
      ≫ (flexibleFamilyResidual A' A A'' i j hij hexact hmono).inclusion V with hφ
  -- KEY (blueprint cf:tate-les-lc(i)): the underlying `A'`-vector of the coefficient
  -- map on `c` coincides with that of the left-column inclusion `incl` (both are the
  -- `i`-preimage of `c`'s ambient value).
  have hkey : ((coeffInvariantsMap φ c : (Rep.quotientToInvariants A' V.toSubgroup).V) : A')
      = unResidualPreimage A' A A'' i j hexact hmono V (c : (unResidualRep A A'' j V).V) := by
    rw [coeffInvariantsMap_coe]
    apply hmono
    -- Reduce the residual coefficient value along `i` to the ambient `A`-value of `c`.
    have hw : (unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono V).hom.hom
          ((unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono V).inv.hom
            (c : (unResidualRep A A'' j V).V))
        = (c : (unResidualRep A A'' j V).V) := by
      have h := ConcreteCategory.congr_hom
        (unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono V).inv_hom_id
        (c : (unResidualRep A A'' j V).V)
      simp only [Rep.hom_comp, Rep.hom_id, Representation.IntertwiningMap.comp_apply,
        Representation.IntertwiningMap.id_apply] at h
      exact h
    have hcoe := unSurjColumnResidualLayerRepIso_hom_coe A' A A'' i j hij hexact hmono V
      ((unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono V).inv.hom
        (c : (unResidualRep A A'' j V).V))
    rw [hw] at hcoe
    have hA := congrArg (fun z : Rep.quotientToInvariants A V.toSubgroup => (z : A)) hcoe
    -- `hA : (c's ambient A-value) = i.hom (φ's A'-value)`.  The goal applies
    -- `i.hom.toLinearMap`; `toLinearMap_apply` exposes the intertwining-map application
    -- that `unResidualPreimage_spec` is stated with.
    rw [Representation.IntertwiningMap.toLinearMap_apply,
      Representation.IntertwiningMap.toLinearMap_apply, unResidualPreimage_spec,
      unResidualToA_apply]
    exact hA.symm
  -- The quotient identity in `(A')^V^{G/V}/N = (fixedRep A' V).invariants / normSubmodule`.
  have hcoef : unResidualInvariantsIncl A' A A'' i j hexact hmono V c
      = invariantsOfInvariantsEquiv A' V.toSubgroup (coeffInvariantsMap φ c) := by
    apply Subtype.ext
    rw [unResidualInvariantsIncl_coe, invariantsOfInvariantsEquiv_apply_coe]
    exact hkey.symm
  have hq : (layerTateZeroQuotEquiv A' V).symm
        (Submodule.Quotient.mk (unResidualInvariantsIncl A' A A'' i j hexact hmono V c))
      = Submodule.Quotient.mk (coeffInvariantsMap φ c) := by
    refine (LinearEquiv.symm_apply_eq _).2 ?_
    rw [layerTateZeroQuotEquiv_mk]
    exact congrArg Submodule.Quotient.mk hcoef
  -- Both composites collapse (definitionally) to `tateCohomologyZeroIso.inv` of a class;
  -- close via the quotient identity `hq`.
  change (tateCohomologyZeroIso (Rep.quotientToInvariants A' V.toSubgroup)).inv.hom
        ((layerTateZeroQuotEquiv A' V).symm
          (Submodule.Quotient.mk (unResidualInvariantsIncl A' A A'' i j hexact hmono V c)))
      = (tateCohomologyZeroIso (Rep.quotientToInvariants A' V.toSubgroup)).inv.hom
          (Submodule.Quotient.mk (coeffInvariantsMap φ c))
  rw [hq]

omit [TotallyDisconnectedSpace G] in
/-- **Target/coefficient reconciliation** (`-4-2`).  The concrete target bracket
`unSnakeTargetPres` (from `-4-1`) composed with the comparison quotient
`unSnakeTargetLayerToTateZero` and the layer-iso inverse reproduces the degree-`0`
cokernel-presentation `tateZeroCokernelIso` composed with the coefficient bridge, on the
common `cokernel N_{X₁}` domain.  Together with the `-4-1` core
`unSnakeδFactored_U_eq_normSESδ` and the seam this closes the parent bridge.

The cokernel projection `π N_{X₁}` is epi, so it suffices to prove the identity after
precomposing with it; the two cokernel presentations then collapse
(`cokernelπ_unSnakeTargetPres`, `cokernel.π_desc` for `unSnakeTargetLayerToTateZero`,
`cokernelπ_comp_tateZeroCokernelIso_hom`, degree-`0` `tateZeroπ` coefficient naturality),
leaving exactly the pure numerator reconciliation `targetNumeratorReconcile`. -/
-- blueprint.tex cf:tate-les-lc(i) (zero-branch target/coefficient reconciliation)
theorem unSnakeTargetPres_reconcile (hV : UNNormImageSurjAt A A'' j V) :
    unSnakeTargetPres A' A A'' i j hij hexact hmono V hV
        ≫ unSnakeTargetLayerToTateZero A' A A'' i j hij hexact hmono V
        ≫ (profiniteLayerTateZeroIso A' V).inv
      = (tateZeroCokernelIso (unSurjColumn A A'' j V).X₁).hom
        ≫ (tateCohomologyFunctor ((-1 : ℤ) + 1)).map
            ((unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono V).inv
              ≫ (flexibleFamilyResidual A' A A'' i j hij hexact hmono).inclusion V) := by
  -- Protect the (defeq-fragile) coefficient morphism from `rw`-motive re-elaboration.
  set φ := (unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono V).inv
    ≫ (flexibleFamilyResidual A' A A'' i j hij hexact hmono).inclusion V with hφ
  -- Respell `X₁` as `unResidualRep` (defeq, `unSurjColumn_X₁` is `rfl`) via a whole-goal
  -- `change`, which — unlike `simp only [unSurjColumn_X₁]` — yields a *well-formed* target
  -- (no mixed `X₁`/`unResidualRep` instance arguments in `tateZeroCokernelIso`).
  -- `(-1 : ℤ) + 1` is `0` (defeq), so we may also normalise the degree index here.
  change unSnakeTargetPres A' A A'' i j hij hexact hmono V hV
        ≫ unSnakeTargetLayerToTateZero A' A A'' i j hij hexact hmono V
        ≫ (profiniteLayerTateZeroIso A' V).inv
      = (tateZeroCokernelIso (unResidualRep A A'' j V)).hom
        ≫ (tateCohomologyFunctor (0 : ℤ)).map φ
  refine (cancel_epi (cokernel.π
    (normCoinvariantsToInvariants.{u, u} (unResidualRep A A'' j V)))).1 ?_
  -- LHS: unfold *only* `unSnakeTargetPres` and collapse the `N_{X₁}` cokernel via
  -- `cokernel.π_desc` (leaving `unSnakeTargetLayerToTateZero` folded, so its opaque-carrier
  -- `HasCokernel` instance is untouched).  RHS: `π ≫ tateZeroCokernelIso.hom = tateZeroπ` and
  -- degree-`0` coefficient naturality.  The residual identity is `targetNumeratorReconcile`
  -- (closed by `exact`, whose full-transparency defeq bridges the `cokernel.π` instance seam).
  rw [reassoc_of% (cokernelπ_unSnakeTargetPres A' A A'' i j hij hexact hmono V hV)]
  simp only [reassoc_of% cokernelπ_comp_tateZeroCokernelIso_hom,
    tateZeroπ_comp_tateCohomologyFunctor_map]
  -- Collapse `cokernel.π unResidualNorm ≫ q_U = mkQ`.  The categorical `rw` is blocked by the
  -- `HasCokernel` instance seam of the opaque `unSnakeTarget` carrier, so we descend to the
  -- underlying maps: `cokernel.π_desc` at element level, via
  -- `unSnakeTargetLayerToTateZero_cokernelπ`.
  have hq : ModuleCat.ofHom (unResidualInvariantsIncl A' A A'' i j hexact hmono V)
        ≫ cokernel.π (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono V))
        ≫ unSnakeTargetLayerToTateZero A' A A'' i j hij hexact hmono V
      = ModuleCat.ofHom (unResidualInvariantsIncl A' A A'' i j hexact hmono V)
        ≫ ModuleCat.ofHom ((normImage A' V).comap (invariants A'.ρ).subtype).mkQ := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun c => ?_
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    exact unSnakeTargetLayerToTateZero_cokernelπ A' A A'' i j hij hexact hmono V _
  rw [reassoc_of% hq]
  rw [hφ]
  exact targetNumeratorReconcile A' A A'' i j hij hexact hmono V hV

end ClassFieldTheory
