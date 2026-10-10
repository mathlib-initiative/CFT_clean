/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteZeroLayerProjection

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESUNNormQuotIntersection

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerTateZeroIso


/-!
# Degree-`0` deflation-vs-isoQuot layer projection bridge

Task `profinite-cup-10-5-1-1`.  Reusable degree-`0` glue identifying the
**deflation** layer projection `tateProfiniteπ A 0 U` (the leg of the profinite
Tate limit, landing in the layer Tate group `Ĥ⁰(G/U, A^U)`) with the
**universal-norm / isoQuot** layer projection `projA_U A hA U`
(`TateProfiniteZeroLayerProjection.lean`), up to the layer-norm further quotient.

## Mathematical content

The two projections read *different* quotients of `A^G`, related by an honest
further-quotient surjection, **not** an equality:

* `profiniteLayerTateZeroIso A U` presents the deflation target as
  `layerTateZero A U = A^G / N_{G/U}(A^U)` — the norm of the **full** invariants
  `A^U`;
* `projA_U A hA U` lands in `cokernel(unLayerNorm A U) ≅ A^G / N_{G/U}A(U)` — the
  norm of the **submodule** `A(U) = layerUniversalNorms A U ⊆ A^U`.

Since `A(U) ⊆ A^U` we have `range(unLayerNorm A U) ≤ (normImage A U).comap …`, so
there is a canonical further-quotient map `deflationLayerFurtherQuot`.  The bridge
`tateProfiniteπ_zero_eq_projA_U` says the deflation projection *is* `projA_U`
post-composed with this further quotient (and the cokernel identification).

## Layer form of the isoQuot presentation

Both sides read the general-`k` concrete inverse-limit model
`tateProfiniteZeroInvLimIso A : tateProfinite A 0 ≅ tateZeroLimitSub A`
(`TateProfiniteZeroIsoQuot.lean`), whose `U`-component is the class in
`layerTateZero A U`.  The key readoff lemma
`profiniteLayerTateZeroIso_hom_tateProfiniteπ` (the general-`k` analogue of the
`ℤ`-only `tateProfiniteπ_layerZeroIso_hom_apply`) identifies the deflation leg
`tateProfiniteπ A 0 U ≫ profiniteLayerTateZeroIso.hom` with evaluation-at-`U` of
that inverse-limit image.

Working over the general-`k` `profiniteLayerTateZeroIso` / `layerTateZero`
(rather than the `ℤ`-only `tateProfiniteLayerZeroIso` / `normFiltration`) is the
"equivalent inv form" the task permits, and is what the downstream consumer
`profinite-cup-10-5-1` needs, since `projA_U` is itself a general-`k` construction
and `layerTateZero A U = A^G / N_{G/U}A^U` is the honest `Submodule k` quotient
(no `Module ℤ` diamond).

-- blueprint.tex profinite-cohom:topology (ii)
-- blueprint.tex cf:tate-les-lc (i)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Rep.{u} k G)

/-! ## Layer readoff of the general-`k` inverse-limit presentation -/

set_option backward.isDefEq.respectTransparency false in
omit [TotallyDisconnectedSpace G] in
/-- **Layer readoff of the deflation projection** (general `k`).  Composing the
degree-`0` deflation leg `tateProfiniteπ A 0 U` with the per-layer Tate
identification `profiniteLayerTateZeroIso A U` yields exactly evaluation at `U` of
the concrete inverse-limit image `tateProfiniteZeroInvLimIso A x`.

This is the general-`k` analogue of the `ℤ`-only
`tateProfiniteπ_layerZeroIso_hom_apply` (`TateProfiniteZeroInvLim.lean`), proved
by the same limit-cone-compatibility argument (`limit.isoLimitCone_hom_π` for the
concrete cone `tateZeroLimitCone`, whose leg at `U` is
`tateZeroLimitSubEval U ≫ profiniteLayerTateZeroIso.inv`).
-- blueprint.tex profinite-cohom:topology (ii) -/
theorem profiniteLayerTateZeroIso_hom_tateProfiniteπ (U : OpenNormalSubgroup G)
    (x : ↥(tateProfinite A 0)) :
    (profiniteLayerTateZeroIso A U).hom ((tateProfiniteπ A 0 (le_refl 0) U) x)
      = tateZeroLimitSubEval A (OrderDual.toDual U) ((tateProfiniteZeroInvLimIso A).hom x) := by
  have hpi := CategoryTheory.Limits.limit.isoLimitCone_hom_π
    ⟨tateZeroLimitCone A, tateZeroLimitConeIsLimit A⟩ U
  have hx : (tateProfiniteπ A 0 (le_refl 0) U) x
      = (tateZeroLimitCone A).π.app U
          ((CategoryTheory.Limits.limit.isoLimitCone
              ⟨tateZeroLimitCone A, tateZeroLimitConeIsLimit A⟩).hom
            ((eqToHom (tateProfinite_of_nonpos A 0 (le_refl 0))) x)) := by
    have hpix : (tateProfiniteπ A 0 (le_refl 0) U) x
        = (CategoryTheory.Limits.limit.π (tateProfiniteDiagram A 0 (le_refl 0)) U)
            ((eqToHom (tateProfinite_of_nonpos A 0 (le_refl 0))) x) := by
      rw [tateProfiniteπ, CategoryTheory.comp_apply]; rfl
    rw [hpix, ← hpi, CategoryTheory.comp_apply]
    rfl
  rw [hx]
  -- The cone leg at `U` is `eval U ≫ profiniteLayerTateZeroIso.inv`; cancel the iso.
  change (profiniteLayerTateZeroIso A U).hom
      ((profiniteLayerTateZeroIso A U).inv
        (tateZeroLimitSubEval A (OrderDual.toDual U)
          ((CategoryTheory.Limits.limit.isoLimitCone
              ⟨tateZeroLimitCone A, tateZeroLimitConeIsLimit A⟩).hom
            ((eqToHom (tateProfinite_of_nonpos A 0 (le_refl 0))) x)))) = _
  rw [(profiniteLayerTateZeroIso A U).inv_hom_id_apply]
  rfl

/-! ## The further-quotient map and the bridge -/

-- The containment `range(unLayerNorm A U) ≤ N_{G/U}A^U` is the existing lemma
-- `unLayerNorm_range_le_normImage_comap` (`TateLESUNNormQuotIntersection.lean`,
-- the `⊆` direction of `cf:universal-norms-lc`); reused here for the further
-- quotient.  Since `A(U) = layerUniversalNorms A U ⊆ A^U`, the norm-of-universal-
-- norms image `N_{G/U}A(U) = range (unLayerNorm A U)` sits inside the full layer
-- norm image `N_{G/U}A^U = (normImage A U).comap (invariants A.ρ).subtype`.

/-- The canonical **layer-norm further quotient**
`q_U : A^G / N_{G/U}A(U) →ₗ[k] A^G / N_{G/U}A^U = layerTateZero A U`
induced by the identity on `A^G`, well-defined by
`unLayerNorm_range_le_normImage_comap`.  This is the honest further-quotient
surjection relating the isoQuot deg-0 target to the deflation deg-0 target.
-- blueprint.tex cf:tate-les-lc (i) (`A^G/N_{G/U}A(U) ↠ A^G/N_{G/U}A^U`) -/
noncomputable def deflationLayerFurtherQuot (U : OpenNormalSubgroup G) :
    ((invariants A.ρ) ⧸ LinearMap.range (unLayerNorm A U))
      →ₗ[k] layerTateZero A U :=
  Submodule.mapQ _ _ LinearMap.id (by
    rw [Submodule.comap_id]; exact unLayerNorm_range_le_normImage_comap A U)

omit [TotallyDisconnectedSpace G] in
/-- `deflationLayerFurtherQuot` on a class is the class of the same representative (the
API consumers rewrite with instead of unfolding `deflationLayerFurtherQuot`). -/
theorem deflationLayerFurtherQuot_mk (U : OpenNormalSubgroup G) (x : invariants A.ρ) :
    deflationLayerFurtherQuot A U (Submodule.Quotient.mk x) = Submodule.Quotient.mk x :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- The `tateZeroLinearQuotEquiv` sends the constant coherent family
`tateZeroDiagLinear A c` of an invariant `c` to its class `[c]` in `A^G / N_G A`.
This is the inverse of the surjective diagonal, evaluated on `mk c`. -/
theorem tateZeroLinearQuotEquiv_tateZeroDiagLinear (hA : IsLevelCompact A)
    (c : invariants A.ρ) :
    tateZeroLinearQuotEquiv A hA (tateZeroDiagLinear A c)
      = Submodule.Quotient.mk c := by
  rw [tateZeroLinearQuotEquiv, LinearEquiv.trans_apply,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.quotEquivOfEq_mk]

omit [TotallyDisconnectedSpace G] in
/-- **Degree-`0` deflation-vs-isoQuot layer projection bridge**
(`profinite-cup-10-5-1-1`).

For a level-compact `A` and `U : OpenNormalSubgroup G`, the deflation layer
projection `tateProfiniteπ A 0 U` (read through the per-layer Tate identification
`profiniteLayerTateZeroIso A U`) equals the universal-norm / isoQuot layer
projection `projA_U A hA U` post-composed with the cokernel identification and the
layer-norm further quotient `deflationLayerFurtherQuot A U`:

```
  tateProfiniteπ A 0 U ≫ (profiniteLayerTateZeroIso A U).hom
    = projA_U A hA U ≫ (cokernelIsoRangeQuotient …).hom
        ≫ deflationLayerFurtherQuot A U .
```

Both sides read the concrete inverse-limit model `tateProfiniteZeroInvLimIso`:
the LHS is evaluation-at-`U` (`profiniteLayerTateZeroIso_hom_tateProfiniteπ`); the
RHS reduces `projA_U` to the class of a representative `c ∈ A^G` of
`(tateProfiniteZeroIsoQuot A hA).hom x`, and both quotient factor maps are
`Submodule.mapQ … LinearMap.id`, so the RHS is `[c]` in `layerTateZero A U`.  The
representative `c` presents the inverse-limit image as the constant family, whose
`U`-component is again `[c]`.
-- blueprint.tex profinite-cohom:topology (ii)
-- blueprint.tex cf:tate-les-lc (i) -/
-- Long proof (≈39 tactic lines incl. comments); three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  Yes: it evaluates both sides on an element, the RHS through the
--   cokernel iso and two `mapQ … id` factors (`hRHS`), the LHS through the layer readoff
--   `profiniteLayerTateZeroIso_hom_tateProfiniteπ`, and matches them via injectivity of
--   `tateZeroLinearQuotEquiv` (`hxeq`).  One `have` per side, no repetition.
-- * General lemma to extract, or a construction to fix?  The layer readoff is already extracted
--   (the theorem above); the iso composite `tateProfiniteZeroIsoQuot` now has its evaluation
--   lemma `tateProfiniteZeroIsoQuot_hom_apply`, which removed the unfolding of our definitions.
-- * Strategy suboptimal or circular?  Neither; the remaining `rfl`s close `OrderDual` index
--   bookkeeping and `ModuleCat` composite evaluation (Mathlib conventions).
theorem tateProfiniteπ_zero_eq_projA_U (hA : IsLevelCompact A)
    (U : OpenNormalSubgroup G) :
    tateProfiniteπ A 0 (le_refl 0) U ≫ (profiniteLayerTateZeroIso A U).hom
      = projA_U A hA U
        ≫ (ModuleCat.cokernelIsoRangeQuotient (ModuleCat.ofHom (unLayerNorm A U))).hom
        ≫ ModuleCat.ofHom (deflationLayerFurtherQuot A U) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  -- Representative `c ∈ A^G` of the isoQuot class of `x`.
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _
    ((tateProfiniteZeroIsoQuot A hA).hom x)
  -- RHS: cancel the cokernel iso, then both `mapQ … id` factors preserve `[c]`.
  have hRHS : (deflationLayerFurtherQuot A U)
        ((ModuleCat.cokernelIsoRangeQuotient (ModuleCat.ofHom (unLayerNorm A U))).hom
          (projA_U A hA U x))
      = Submodule.Quotient.mk c := by
    have hproj : (ModuleCat.cokernelIsoRangeQuotient (ModuleCat.ofHom (unLayerNorm A U))).hom
          (projA_U A hA U x)
        = projA_U_quot A hA U ((tateProfiniteZeroIsoQuot A hA).hom x) := by
      rw [projA_U]
      simp only [CategoryTheory.comp_apply, ModuleCat.hom_ofHom,
        (ModuleCat.cokernelIsoRangeQuotient
          (ModuleCat.ofHom (unLayerNorm A U))).inv_hom_id_apply]
    rw [hproj, ← hc, projA_U_quot, Submodule.mapQ_apply, LinearMap.id_apply,
      deflationLayerFurtherQuot, Submodule.mapQ_apply, LinearMap.id_apply]
  -- LHS: layer readoff → evaluation of the inverse-limit image at `U`.
  rw [show (projA_U A hA U ≫
        (ModuleCat.cokernelIsoRangeQuotient (ModuleCat.ofHom (unLayerNorm A U))).hom
          ≫ ModuleCat.ofHom (deflationLayerFurtherQuot A U)).hom x
      = (deflationLayerFurtherQuot A U)
          ((ModuleCat.cokernelIsoRangeQuotient (ModuleCat.ofHom (unLayerNorm A U))).hom
            (projA_U A hA U x)) from rfl, hRHS]
  rw [show (tateProfiniteπ A 0 (le_refl 0) U ≫ (profiniteLayerTateZeroIso A U).hom).hom x
      = (profiniteLayerTateZeroIso A U).hom ((tateProfiniteπ A 0 (le_refl 0) U) x) from rfl,
    profiniteLayerTateZeroIso_hom_tateProfiniteπ]
  -- Identify `(invLimIso x).1 U` with `[c]` via injectivity of `tateZeroLinearQuotEquiv`.
  have hxeq : (tateProfiniteZeroInvLimIso A).hom x = tateZeroDiagLinear A c := by
    apply (tateZeroLinearQuotEquiv A hA).injective
    rw [tateZeroLinearQuotEquiv_tateZeroDiagLinear, hc, tateProfiniteZeroIsoQuot_hom_apply]
  -- the remaining gap is `OrderDual.ofDual (OrderDual.toDual U) = U` in the layer index
  rw [hxeq, tateZeroLimitSubEval_apply, tateZeroDiagLinear_val_apply]
  rfl

end ClassFieldTheory
