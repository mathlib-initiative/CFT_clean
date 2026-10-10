/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeCoeff

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESCompositeZero

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteZeroIsoQuotNaturality

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESQuotZeroLimitIso


/-!
# Part 9: composite-zero `δ ≫ ι = 0` for the terminal degree-`0` snake δ-segment

Task `class-formations-6-2-4-3-2-3-2` (composite-zero input for the terminal
`n = -1` / target-degree-`0` replacement exactness `class-formations-6-2-4-3-2-3`).

This module proves that the terminal snake connecting map `δ = unSnakeδFactoredLimit`
composed with the new degree-`0` coefficient map `ι = unSnakeTargetιLimit`
(`class-formations-6-2-4-3-2-3-1`, `TateLESBoundaryZeroSnakeCoeff.lean`) is zero:

    unSnakeδFactoredLimit … ≫ unSnakeTargetιLimit … = 0
    unSnakeδFactoredLimit … ≫ unSnakeTargetιTate  … = 0.

## Route (transport of the proven `tateδZero ≫ Θ⁰(i) = 0`)

The task offered two routes; we take the **transport of `unTateZero_comp_zero`**
(here: the assembled profinite terminal composite-zero) through the reconcile
isos.  The key observation is that the *new* coefficient map `ι` on the
snake-target model equals the *old* profinite coefficient map read through the
target reconcile iso:

    unSnakeTargetιTate … = (tateδZeroSnakeTargetIso …).hom ≫ tateProfiniteMap A' A i 0
      (`unSnakeTargetιTate_eq`).

Both are `Θ⁰(i)` on `Θ⁰(G,A') = unSnakeTargetLimit A'`; the equality reduces,
after cancelling the common `unSnakeTargetReconcileIso` prefix, to the
degree-`0` coefficient-map compatibility

    (layerTateZeroLimitQuotIso A' hA').inv ≫ limMap (layerTateZeroCoeffNatTrans A' A i)
        ≫ (layerTateZeroLimitTateIso A).hom
      = (tateProfiniteZeroIsoQuot A' hA').inv ≫ tateProfiniteMap A' A i 0
      (`coeffLimitQuot_eq_profiniteMap`),

which is purely a `layerTateZero`/`tateProfinite`-world statement (NO snake
cokernels).  It follows from the full-poset coefficient naturality of the
`layerTateZero` limit (`layerTateZeroLimitQuotIso_naturality`, the full-poset
analogue of `tateLESQuotZeroTermIso_naturality`) and the existing degree-`0`
coefficient naturality of `tateProfiniteZeroIsoQuot`
(`tateProfiniteZeroIsoQuot_naturality_zero`), since both identify the map with the
same concrete quotient map `Submodule.mapQ (coeffInvariantsMapG A' A i)`.

Given the equality, the composite-zero follows from the assembled profinite
terminal fact `tateδZero ≫ tateProfiniteMap A' A i 0 = 0` (the `n = -1` case of
`tateδLES_comp_tateLESMapι`, `TateLESCompositeZero.lean`), because
`tateδZero = tateδZeroSnakeSourceIso.hom ≫ unSnakeδFactoredLimit ≫
tateδZeroSnakeTargetIso.hom` and `tateδZeroSnakeSourceIso.hom` is an iso (epi).

-- blueprint.tex cf:tate-les-lc(i) (terminal `A'`-node δ ≫ ι = 0 at Θ⁰, ~7455–7470)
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

/-! ## Full-poset degree-`0` coefficient naturality of the `layerTateZero` limit -/

omit [TotallyDisconnectedSpace G] in
/-- **Full-poset degree-`0` coefficient naturality.**  Under the `k`-linear
universal-norm presentations `layerTateZeroLimitQuotIso` (limit of
`layerTateZeroDiagram · = varprojlim_U (·^G/N_{G/U}·^U) ≅ ·^G/N_G ·`), the limit
coefficient map `limMap (layerTateZeroCoeffNatTrans A' A i)` becomes the concrete
universal-norm quotient map `Submodule.mapQ (coeffInvariantsMapG A' A i)`.

This is the full-poset analogue of the `J`-restricted
`tateLESQuotZeroTermIso_naturality` (`TateLESQuotZeroLimitIso.lean`), proved by the
same element/diagonal-class computation. -/
-- blueprint.tex cf:universal-norms-lc (degree-`0` coefficient naturality, full-poset limit)
-- Proof length (~42 lines): necessary — an element chase through two presentation
-- isos and one `limMap`; each `have` is one presentation step.  No construction is
-- wrong (the diagonal map is read through `tateZeroDiagLinear_val_apply`, never by
-- unfolding); the strategy mirrors `tateLESQuotZeroTermIso_naturality`.
theorem layerTateZeroLimitQuotIso_naturality (hA' : IsLevelCompact A') (hA : IsLevelCompact A) :
    (layerTateZeroLimitQuotIso A' hA').inv
        ≫ limMap (layerTateZeroCoeffNatTrans A' A i)
        ≫ (layerTateZeroLimitQuotIso A hA).hom
      = ModuleCat.ofHom (Submodule.mapQ
          ((universalNorms A').comap (invariants A'.ρ).subtype)
          ((universalNorms A).comap (invariants A.ρ).subtype)
          (coeffInvariantsMapG A' A i)
          (coeffInvariantsMapG_universalNorms_comap_le A' A i)) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  -- `q_{A'}` sends the class `[c]` back to the diagonal family of `c`.
  have hsymm : (tateZeroLinearQuotEquiv A' hA').symm (Submodule.Quotient.mk c)
      = tateZeroDiagLinear A' c := by
    rw [LinearEquiv.symm_apply_eq, tateZeroLinearQuotEquiv_diag]
  -- Element form of the inverse presentation on `[c]`.
  have hinv : (layerTateZeroLimitQuotIso A' hA').inv.hom (Submodule.Quotient.mk c)
      = (layerTateZeroFullLimitIso A').inv.hom (tateZeroDiagLinear A' c) := by
    rw [layerTateZeroLimitQuotIso]
    simp only [Iso.trans_inv, ModuleCat.hom_comp, LinearMap.comp_apply,
      LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom, LinearEquiv.coe_coe, hsymm]
  set u1 := (layerTateZeroFullLimitIso A').inv.hom (tateZeroDiagLinear A' c) with hu1
  set u2 := (limMap (layerTateZeroCoeffNatTrans A' A i)).hom u1 with hu2
  -- Per-layer value of `u2`: the coefficient map sends `[c]` to `[f^G c]`.
  have hu2π : ∀ U : OpenNormalSubgroup G,
      (limit.π (layerTateZeroDiagram A) U).hom u2
        = Submodule.Quotient.mk (coeffInvariantsMapG A' A i c) := by
    intro U
    have hlim := congrArg (fun m => ModuleCat.Hom.hom m u1)
      (limMap_π (layerTateZeroCoeffNatTrans A' A i) U)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hlim
    rw [hu2, hlim, hu1, layerTateZeroFullLimitIso_inv_π A' U (tateZeroDiagLinear A' c),
      tateZeroDiagLinear_val_apply]
    -- `change` (not `simp only [layerTateZeroCoeffNatTrans, ModuleCat.hom_ofHom]`) also
    -- retypes `Submodule.Quotient.mk c` from the `ModuleCat` carrier to the quotient, without
    -- which `rw [Submodule.mapQ_apply]` reports "did not find an occurrence" (tried).
    change layerTateZeroCoeffMap A' A i U (Submodule.Quotient.mk c)
      = Submodule.Quotient.mk (coeffInvariantsMapG A' A i c)
    rw [layerTateZeroCoeffMap, Submodule.mapQ_apply]
  -- Compute the hom side on `[c]`.
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    Submodule.mapQ_apply]
  rw [hinv, ← hu2, layerTateZeroLimitQuotIso]
  simp only [Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, LinearEquiv.coe_coe]
  -- `layerTateZeroFullLimitIso A .hom u2` is the diagonal family of `f^G c`.
  have hw : (layerTateZeroFullLimitIso A).hom.hom u2
      = tateZeroDiagLinear A (coeffInvariantsMapG A' A i c) := by
    apply Subtype.ext
    funext W
    obtain ⟨U, rfl⟩ := (OrderDual.toDual (α := OpenNormalSubgroup G)).surjective W
    rw [layerTateZeroFullLimitIso_hom_π A U u2, hu2π U, tateZeroDiagLinear_val_apply]
    rfl
  rw [hw, tateZeroLinearQuotEquiv_diag]

/-! ## The degree-`0` coefficient-map compatibility (`layerTateZero` vs `tateProfinite`) -/

omit [TotallyDisconnectedSpace G] in
/-- **Degree-`0` coefficient-map compatibility.**  The `layerTateZero`-limit
coefficient map `limMap (layerTateZeroCoeffNatTrans A' A i)`, read out of
`layerTateZeroLimitQuotIso A' hA'` and into `layerTateZeroLimitTateIso A`
(`≅ tateProfinite A 0`), coincides with the profinite coefficient map
`tateProfiniteMap A' A i 0` read out of `tateProfiniteZeroIsoQuot A' hA'`.  Both
identify with the concrete quotient map `Submodule.mapQ (coeffInvariantsMapG A' A i)`
(`layerTateZeroLimitQuotIso_naturality` and `tateProfiniteZeroIsoQuot_naturality_zero`). -/
-- blueprint.tex cf:universal-norms-lc (degree-`0` coefficient-map compatibility)
theorem coeffLimitQuot_eq_profiniteMap (hA' : IsLevelCompact A') (hA : IsLevelCompact A) :
    (layerTateZeroLimitQuotIso A' hA').inv
        ≫ limMap (layerTateZeroCoeffNatTrans A' A i)
        ≫ (layerTateZeroLimitTateIso A).hom
      = (tateProfiniteZeroIsoQuot A' hA').inv ≫ tateProfiniteMap A' A i 0 := by
  -- `(quotIso A).inv ≫ tateIso A .hom = (tateProfiniteZeroIsoQuot A).inv`
  have hrel : (layerTateZeroLimitQuotIso A hA).inv ≫ (layerTateZeroLimitTateIso A).hom
      = (tateProfiniteZeroIsoQuot A hA).inv := by
    rw [layerTateZeroLimitQuotIso, layerTateZeroLimitTateIso, tateProfiniteZeroIsoQuot]
    simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id_assoc]
  -- Isolate `quotIso A'.inv ≫ limMap` from the full-poset naturality.
  have hL : (layerTateZeroLimitQuotIso A' hA').inv
        ≫ limMap (layerTateZeroCoeffNatTrans A' A i)
      = ModuleCat.ofHom (Submodule.mapQ
          ((universalNorms A').comap (invariants A'.ρ).subtype)
          ((universalNorms A).comap (invariants A.ρ).subtype)
          (coeffInvariantsMapG A' A i)
          (coeffInvariantsMapG_universalNorms_comap_le A' A i))
        ≫ (layerTateZeroLimitQuotIso A hA).inv := by
    rw [← layerTateZeroLimitQuotIso_naturality A' A i hA' hA]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- Isolate `tateProfiniteZeroIsoQuot A'.inv ≫ tateProfiniteMap` similarly.
  have hR : (tateProfiniteZeroIsoQuot A' hA').inv ≫ tateProfiniteMap A' A i 0
      = ModuleCat.ofHom (Submodule.mapQ
          ((universalNorms A').comap (invariants A'.ρ).subtype)
          ((universalNorms A).comap (invariants A.ρ).subtype)
          (coeffInvariantsMapG A' A i)
          (coeffInvariantsMapG_universalNorms_comap_le A' A i))
        ≫ (tateProfiniteZeroIsoQuot A hA).inv := by
    rw [← tateProfiniteZeroIsoQuot_naturality_zero A' A i hA' hA]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, hL, Category.assoc, hrel, hR]

/-! ## The new coefficient map `ι` equals the profinite coefficient map through the iso -/

omit [TotallyDisconnectedSpace G] in
/-- **The new degree-`0` coefficient map `ι` is the profinite coefficient map read
through the target reconcile iso.**  `unSnakeTargetιTate = tateδZeroSnakeTargetIso.hom
≫ tateProfiniteMap A' A i 0`; both are `Θ⁰(i)` on `Θ⁰(G,A') = unSnakeTargetLimit A'`. -/
-- blueprint.tex cf:tate-les-lc(i) (new `ι` = profinite `Θ⁰(i)` through the reconcile iso)
theorem unSnakeTargetιTate_eq (hA' : IsLevelCompact A') (hA : IsLevelCompact A)
    (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j) :
    unSnakeTargetιTate A' A A'' i j hij hexact hmono hA' hA hA'' hi hj
      = (tateδZeroSnakeTargetIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).hom
        ≫ tateProfiniteMap A' A i 0 := by
  rw [unSnakeTargetιTate, unSnakeTargetιLimit, unSnakeTargetLimitLayerIso,
    tateδZeroSnakeTargetIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [coeffLimitQuot_eq_profiniteMap A' A i hA' hA]

/-! ## The composite-zero -/

omit [TotallyDisconnectedSpace G] in
/-- **The terminal profinite composite-zero** `tateδZero ≫ Θ⁰(i) = 0` (`n = -1`
case of `tateδLES_comp_tateLESMapι`, `TateLESCompositeZero.lean`), stated on the
target degree `0`. -/
-- blueprint.tex cf:tate-les-lc(i) (terminal `A'`-node δ ≫ Θ⁰(i) = 0)
theorem tateProfiniteMap_eqToHom_deg {a b : ℤ} (hab : a = b) :
    eqToHom (show tateProfinite A' a = tateProfinite A' b by rw [hab])
        ≫ tateProfiniteMap A' A i b
      = tateProfiniteMap A' A i a
        ≫ eqToHom (show tateProfinite A a = tateProfinite A b by rw [hab]) := by
  subst hab; simp

theorem tateδZero_comp_tateProfiniteMap_zero (hA' : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) :
    tateδZero A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h
        ≫ tateProfiniteMap A' A i 0 = 0 := by
  have H :=
    tateδLES_comp_tateLESMapι i j hij hexact hmono hA' hA hA'' hi hj h (-1) (le_refl (-1))
  rw [tateδLES_neg_one, tateLESMapι] at H
  simp only [eqToHom_refl, Category.id_comp] at H
  -- BUMP (A.1): `eqToHom_refl` now also collapses the
  -- `tateProfinite A' 0 = tateProfinite A' (-1+1)` cast (`whnf`-equal degrees), leaving
  -- `𝟙 (tateProfinite A' 0) ≫ tateProfiniteMap … (-1+1)` that `Category.id_comp` cannot
  -- strip at `implicit` transparency.  Re-read `H` at degree `0` (`default`-defeq) and
  -- strip the identity there.
  -- H : tateδZero ≫ 𝟙 (tateProfinite A' 0) ≫ tateProfiniteMap A' A i (-1+1) = 0
  have H2 : tateδZero A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h
      ≫ (𝟙 (tateProfinite A' 0) ≫ tateProfiniteMap A' A i 0) = 0 := H
  rwa [Category.id_comp] at H2

/-- **Composite-zero `δ ≫ ι = 0` (Tate form).**  The terminal snake connecting map
`δ = unSnakeδFactoredLimit` composed with the new degree-`0` coefficient map
`ι = unSnakeTargetιTate` (landing in `tateProfinite A 0`) is zero. -/
-- blueprint.tex cf:tate-les-lc(i) (terminal snake δ ≫ ι = 0 at Θ⁰, Tate form)
theorem unSnakeδFactoredLimit_comp_unSnakeTargetιTate_zero (hA' : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) :
    unSnakeδFactoredLimit A' A A'' i j hij hexact hmono h
        ≫ unSnakeTargetιTate A' A A'' i j hij hexact hmono hA' hA hA'' hi hj = 0 := by
  rw [unSnakeTargetιTate_eq A' A A'' i j hij hexact hmono hA' hA hA'' hi hj]
  -- `tateδZero ≫ Θ⁰(i) = 0`, expanded through `tateδZeroSnake`.
  have core' : (tateδZeroSnakeSourceIso A'' hA'').hom
        ≫ unSnakeδFactoredLimit A' A A'' i j hij hexact hmono h
        ≫ (tateδZeroSnakeTargetIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).hom
        ≫ tateProfiniteMap A' A i 0 = 0 := by
    have core := tateδZero_comp_tateProfiniteMap_zero A' A A'' i j hij hexact hmono
      hA' hA hA'' hi hj h
    simpa only [tateδZero, tateδZeroSnake, Category.assoc] using core
  exact (cancel_epi (tateδZeroSnakeSourceIso A'' hA'').hom).1 (by rw [comp_zero]; exact core')

/-- **Composite-zero `δ ≫ ι = 0` (categorical limit form).**  The terminal snake
connecting map `δ = unSnakeδFactoredLimit` composed with the new degree-`0`
coefficient map `ι = unSnakeTargetιLimit` (landing in `limit (layerTateZeroDiagram A)`)
is zero.  This is the `hαβ` shape consumed by the exactness assembly
`class-formations-6-2-4-3-2-3-3`. -/
-- blueprint.tex cf:tate-les-lc(i) (terminal snake δ ≫ ι = 0 at Θ⁰, limit form)
theorem unSnakeδFactoredLimit_comp_unSnakeTargetιLimit_zero (hA' : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) :
    unSnakeδFactoredLimit A' A A'' i j hij hexact hmono h
        ≫ unSnakeTargetιLimit A' A A'' i j hij hexact hmono hA' hA hA'' hi hj = 0 := by
  have h0 := unSnakeδFactoredLimit_comp_unSnakeTargetιTate_zero A' A A'' i j hij hexact hmono
    hA' hA hA'' hi hj h
  rw [unSnakeTargetιTate, ← Category.assoc] at h0
  exact (cancel_mono (layerTateZeroLimitTateIso A).hom).1 (by rw [zero_comp]; exact h0)

end ClassFieldTheory
