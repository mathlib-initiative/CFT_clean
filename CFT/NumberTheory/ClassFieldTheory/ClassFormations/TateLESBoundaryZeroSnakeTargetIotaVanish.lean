/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeCoeffCompZero


/-!
# Bridge part (a): `hiUN ⟹ unSnakeTargetιLimit` vanishes on the class `[c₀]`

Task `dual-abstract-htate-flexibility-reroute-1-1-2-1-1-2-3-2-2-1-2-2-1-1-3-1`
(part (a) of the target-presentation reconcile bridge `…-2-2-1-1-3`).

Consumed by the `i`-descent core `relNegOneFibre_normImage_universalNorms`
(`UNRelNegOneFibreCofinal.lean`, task `…-2-2-1-1`): from `i(c₀) ∈ N_G A` we need
`unSnakeTargetιLimit ([c₀]) = 0` so that the exactness lemma
`unSnakeZeroLimitExact` can place `[c₀]` in the image of the snake connecting map.

## Statement of `[c₀]`

The class `[c₀]` of an invariant `c₀ ∈ (A')^G` in the snake target
`unSnakeTargetLimit A' …` is presented, per the parent recon, through the
reconcile iso `unSnakeTargetReconcileIso` as

    [c₀] = (unSnakeTargetReconcileIso …).inv (Submodule.Quotient.mk c₀),

where the RHS lives in `unSnakeTargetLimit A' … ≅ (A')^G / (N_G A' ∩ (A')^G)`.

## Route (both steps are proven, sorry-free)

* `unSnakeTargetιLimit =
  unSnakeTargetLimitLayerIso.hom ≫ limMap (layerTateZeroCoeffNatTrans A' A i)` and
  `unSnakeTargetLimitLayerIso =
  unSnakeTargetReconcileIso ≪≫ (layerTateZeroLimitQuotIso A').symm`
  (`TateLESBoundaryZeroSnakeCoeff.lean`).  Applying `ι` to `[c₀]` cancels the
  `unSnakeTargetReconcileIso` prefix (`ModuleCat.hom_inv_apply`), leaving
  `limMap (layerTateZeroCoeffNatTrans A' A i)` applied to
  `(layerTateZeroLimitQuotIso A' hA').inv (mk c₀)`.
* The full-poset coefficient naturality
  `layerTateZeroLimitQuotIso_naturality`
  (`TateLESBoundaryZeroSnakeCoeffCompZero.lean`) identifies that with
  `(layerTateZeroLimitQuotIso A hA).inv (mk (coeffInvariantsMapG A' A i c₀))`,
  the A-side degree-`0` class of `i(c₀)` in `limit (layerTateZeroDiagram A)`.
* `i(c₀) ∈ universalNorms A` (`hiUN`) forces the A-side class `mk (…)` to vanish
  (`Submodule.Quotient.mk_eq_zero`), hence `ι ([c₀]) = 0`.

-- blueprint.tex cf:tate-les-lc(i) (terminal deg-0 `ι` vanishes on universal-norm classes)
-- blueprint.tex cf:tate-les-lc-surj (`i(c₀) ∈ N_G A ⟹ ι([c₀]) = 0`, ~7430-7470)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
  (hij : i ≫ j = 0)
  (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
  (hmono : Function.Injective i.hom.toLinearMap)

omit [TotallyDisconnectedSpace G] in
/-- **The `ι`-image of the reconcile class of `c₀` is the A-side degree-`0` class
of `i(c₀)`.**  Applying `unSnakeTargetιLimit` to the class
`[c₀] = (unSnakeTargetReconcileIso …).inv (mk c₀)` yields the class of the
whole-group invariants image `coeffInvariantsMapG A' A i c₀` (`= i(c₀)`) in
`limit (layerTateZeroDiagram A)`, read through `layerTateZeroLimitQuotIso A hA`.
Pure reconcile glue over `layerTateZeroLimitQuotIso_naturality`. -/
-- blueprint.tex cf:tate-les-lc(i) (`ι([c₀]) = [i(c₀)]` on the A-side deg-0 limit)
theorem unSnakeTargetιLimit_reconcileInv_mk
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (c₀ : invariants A'.ρ) :
    (unSnakeTargetιLimit A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).hom
        ((unSnakeTargetReconcileIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).inv.hom
          (Submodule.Quotient.mk c₀))
      = (layerTateZeroLimitQuotIso A hA).inv.hom
          (Submodule.Quotient.mk (coeffInvariantsMapG A' A i c₀)) := by
  -- Step 1: `ι` on the reconcile class cancels the `unSnakeTargetReconcileIso` prefix.
  have hred : (unSnakeTargetιLimit A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).hom
        ((unSnakeTargetReconcileIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).inv.hom
          (Submodule.Quotient.mk c₀))
      = (limMap (layerTateZeroCoeffNatTrans A' A i)).hom
          ((layerTateZeroLimitQuotIso A' hA').inv.hom (Submodule.Quotient.mk c₀)) := by
    rw [unSnakeTargetιLimit, unSnakeTargetLimitLayerIso]
    simp only [Iso.trans_hom, Iso.symm_hom, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [ModuleCat.hom_inv_apply]
  rw [hred]
  -- Step 2: full-poset coefficient naturality, applied elementwise to `mk c₀`.
  have hnat := layerTateZeroLimitQuotIso_naturality A' A i hA' hA
  have hval := congrArg (fun m => ModuleCat.Hom.hom m (Submodule.Quotient.mk c₀)) hnat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    Submodule.mapQ_apply] at hval
  -- `hval : Q.hom (L (Q'.inv (mk c₀))) = mk (coeffInvariantsMapG A' A i c₀)`.
  calc (limMap (layerTateZeroCoeffNatTrans A' A i)).hom
          ((layerTateZeroLimitQuotIso A' hA').inv.hom (Submodule.Quotient.mk c₀))
      = (layerTateZeroLimitQuotIso A hA).inv.hom
          ((layerTateZeroLimitQuotIso A hA).hom.hom
            ((limMap (layerTateZeroCoeffNatTrans A' A i)).hom
              ((layerTateZeroLimitQuotIso A' hA').inv.hom (Submodule.Quotient.mk c₀)))) :=
        (ModuleCat.inv_hom_apply (layerTateZeroLimitQuotIso A hA) _).symm
    _ = (layerTateZeroLimitQuotIso A hA).inv.hom
          (Submodule.Quotient.mk (coeffInvariantsMapG A' A i c₀)) := by rw [hval]

omit [TotallyDisconnectedSpace G] in
/-- **`hiUN ⟹ ι([c₀]) = 0`.**  If `i(c₀) ∈ N_G A` (universal norms of `A`), then
the `ι`-image of the reconcile class `[c₀]` vanishes: the A-side degree-`0` class
of `i(c₀)` is `0` in `limit (layerTateZeroDiagram A)`.  This is the ι-vanishing
bridge consumed by `relNegOneFibre_normImage_universalNorms`. -/
-- blueprint.tex cf:tate-les-lc-surj (`i(c₀) ∈ N_G A ⟹ unSnakeTargetιLimit([c₀]) = 0`)
theorem unSnakeTargetιLimit_reconcileInv_mk_eq_zero
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (c₀ : invariants A'.ρ)
    (hiUN : (i.hom ((c₀ : invariants A'.ρ) : A') : A) ∈ universalNorms A) :
    (unSnakeTargetιLimit A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).hom
        ((unSnakeTargetReconcileIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).inv.hom
          (Submodule.Quotient.mk c₀)) = 0 := by
  rw [unSnakeTargetιLimit_reconcileInv_mk A' A A'' i j hij hexact hmono hA' hA hA'' hi hj c₀]
  have hmem : coeffInvariantsMapG A' A i c₀
      ∈ (universalNorms A).comap (invariants A.ρ).subtype := by
    rw [Submodule.mem_comap, Submodule.subtype_apply, coeffInvariantsMapG_coe]
    exact hiUN
  rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]

end ClassFieldTheory
