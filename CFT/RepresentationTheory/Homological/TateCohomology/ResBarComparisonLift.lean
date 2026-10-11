/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.ResBarComparisonTranspose


/-!
# Foundations: the transposed comparison `res(bar_G) ⟶ bar_K` lifts the identity

blueprint.tex `foundations:restr-complete` (Lemma 1.19), `foundations:shapiro` (Prop. 1.13).

The chain map `resBarToBar K : res(barComplex k G) ⟶ barComplex k K`
(`ResBarComparisonTranspose.lean`, the degreewise transpose of the negative half of the
complete-standard comparison `g = barCmpLift K`) is compatible with the augmentations of the
two projective resolutions of the trivial `K`-module:

  `resBarToBar K ≫ (barResolution k K).π = ((resFunctor K.subtype).mapProjectiveResolution
      (barResolution k G)).π`                                      (`resBarToBar_comp_π`).

This is the dual of the **coaugmentation square** `μ_K ≫ g₋₁ = res μ_G` of `g`
(`barCmpNegOne_coaug_square`): the coaugmentations are the `k`-linear transposes
`μ = curry' ε` of the augmentations (`completeCoseam_eq_curry'`), the transpose `f ↦ curry' f`
is injective (`MonoidalClosed.curry'_injective`) and natural in the source
(`curry'_comp_pre_app`), and `res` commutes with it on the nose.  Together with the chain-map
property this makes `resBarToBar K` an honest comparison of projective resolutions lifting
`𝟙 (trivial k K k)`, hence chain-homotopic to `ProjectiveResolution.lift` and inducing the same
map on homology after any additive functor (`homologyMap_map_resolutionToBar_eq`).

This is step (2) of the `p15-degree-one-anchor-1-4-1-4-1` route (see that task's notes).
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed

universe u

namespace TateCohomology

section MonoidalClosed

variable {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]

/-- **Naturality of the unit-transpose in the source:** `curry' f ≫ Hom(u, Y) = curry' (u ≫ f)`.
-/
theorem curry'_comp_pre_app {W X Y : C} (f : X ⟶ Y) (u : W ⟶ X) :
    curry' f ≫ (pre u).app Y = curry' (u ≫ f) := by
  simp only [curry', curry_pre_app]
  congr 1
  rw [← Category.assoc, rightUnitor_naturality, Category.assoc]

end MonoidalClosed

variable {k G : Type u} [CommRing k] [Group G]

/-- **The coaugmentation of the complete standard resolution is the unit-transpose of the
augmentation:** `μ = curry' ε : k ⟶ Hom_k(X₀, k)`, `1 ↦ ε`. -/
theorem completeCoseam_eq_curry' :
    completeCoseam k G = curry' (completeAugmentation k G) := by
  unfold completeCoseam curry' completeSeamTensor
  congr 1
  change completeAugmentation k G ▷ 𝟙_ (Rep k G) ≫ (λ_ (𝟙_ (Rep k G))).hom = _
  rw [unitors_equal, rightUnitor_naturality]

/-- **Restriction commutes with the unit-transpose on the nose:**
`res (curry' f) = curry' (res f)` for `f : X ⟶ trivial k G k`. -/
theorem res_curry' (K : Subgroup G) {X : Rep k G} (f : X ⟶ Rep.trivial k G k) :
    (Rep.resFunctor K.subtype).map (curry' f) = curry' ((Rep.resFunctor K.subtype).map f) := rfl

/-- `(pre u).app (trivial) = u^∨` — the `k`-linear dual functor on morphisms, unfolded. -/
theorem kLinearDualFunctor_map_eq_pre_app {X Y : Rep k G} (u : X ⟶ Y) :
    (Rep.kLinearDualFunctor k G).map u.op = (pre u).app (Rep.trivial k G k) := rfl

variable [Finite G] [DecidableEq G] (K : Subgroup G) [DecidableEq ↥K]

omit [DecidableEq G] [DecidableEq ↥K] in
/-- **The coaugmentation square of `g` in dual-functor form:**
`curry' ε_K ≫ g₋₁ = curry' (res ε_G)` where `g₋₁ = barCmpLiftNeg K 0` and
`ε_H = Rep.standardComplex.ε k H` (`= completeAugmentation k H`).  This is
`barCmpNegOne_coaug_square` with the coaugmentations unfolded via `completeCoseam_eq_curry'`. -/
theorem curry'_ε_comp_barCmpLiftNeg_zero :
    curry' (Rep.standardComplex.ε k ↥K) ≫ barCmpLiftNeg K 0
      = curry' ((Rep.resFunctor K.subtype).map (Rep.standardComplex.ε k G)) := by
  have h := barCmpNegOne_coaug_square (k := k) K
  rw [Category.id_comp] at h
  -- PORT: the source retyped `h` to `… ≫ (barCmpLift K).f (-1)` and immediately rewrote it back
  -- with `barCmpLift_f_negOne`; that round trip made the kernel unfold `barCmpLift` through its
  -- private recursive family (`barCmpFamily`/`barCmpDown`) for nothing.  Dropped.
  change completeCoseam k ↥K ≫ barCmpNegOne K
    = (Rep.resFunctor K.subtype).map (completeCoseam k G) at h
  rw [completeCoseam_eq_curry', completeCoseam_eq_curry', res_curry'] at h
  -- PORT: the source closed with `exact h`, which made the kernel identify `barCmpLiftNeg K 0`
  -- with `barCmpNegOne K` by unfolding `barCmpLift` through its private recursive family
  -- (`barCmpFamily`/`barCmpDown`) — a genuine `ours` seam on three definitions.  Going through
  -- the `rfl`-API lemma `barCmpLift_f_negOne` instead removes it: the `change` only has to see
  -- through the `@[implicit_reducible]` retyping `barCmpLiftNeg` and the `ℤ`-numeral
  -- `-1 = Int.negSucc 0`.
  change curry' (Rep.standardComplex.ε k ↥K) ≫ (barCmpLift (k := k) K).f (-1)
      = curry' ((Rep.resFunctor K.subtype).map (Rep.standardComplex.ε k G))
  rw [barCmpLift_f_negOne]
  exact h

-- `ℓ₀ ≫ (isoStandardComplex k K).hom.f 0 ≫ ε_K = res ((isoStandardComplex k G).hom.f 0 ≫ ε_G)`.
-- Proved by injectivity of the unit-transpose `curry'`: dualizing turns the identity into the
-- coaugmentation square `curry'_ε_comp_barCmpLiftNeg_zero` after the
-- `isoStandardComplex`/`resFreeIso` conjugation isos cancel.
--
-- The scoped `backward.isDefEq.respectTransparency false` is load-bearing: without it
-- `rw [kLinearDualFunctor_map_resBarToBarComponent]` fails ("Did not find an occurrence of the
-- pattern"), because `resBarToBarComponent K 0` is typed through
-- `(mapProjectiveResolution (barResolution k G)).complex.X 0`, only defeq to the
-- `Rep.free k ↥K` spelling the lemma is stated at.  Annotated as
-- `TateCohomology.ResBarComparisonLift::
--   backward.isDefEq.respectTransparency=false::resBarToBarComponent_zero_comp_ε`.
-- (The prose above was moved out of the docstring so that the marker sits inside the three-line
-- window `dashboard/tools/seamcheck.py` scans above a declaration.)
set_option backward.isDefEq.respectTransparency false in
open scoped Classical in
/-- **Degree-`0` augmentation compatibility of the transposed comparison.** -/
theorem resBarToBarComponent_zero_comp_ε :
    resBarToBarComponent K 0
        ≫ (Rep.barComplex.isoStandardComplex k ↥K).hom.f 0 ≫ Rep.standardComplex.ε k ↥K
      = (Rep.resFunctor K.subtype).map
          ((Rep.barComplex.isoStandardComplex k G).hom.f 0 ≫ Rep.standardComplex.ε k G) := by
  apply curry'_injective
  rw [← curry'_comp_pre_app, ← curry'_comp_pre_app, ← kLinearDualFunctor_map_eq_pre_app,
    ← kLinearDualFunctor_map_eq_pre_app, kLinearDualFunctor_map_resBarToBarComponent,
    resBarDualComparison, Functor.map_comp, ← curry'_comp_pre_app,
    ← kLinearDualFunctor_map_eq_pre_app]
  simp only [Category.assoc, kLinearDualFunctor_map_op_comp, Iso.hom_inv_id_assoc]
  have hAB : ∀ {Z : Rep k ↥K} (h : (Rep.kLinearDualFunctor k ↥K).obj
      (Opposite.op ((Rep.standardComplex k ↥K).X 0)) ⟶ Z),
      (Rep.kLinearDualFunctor k ↥K).map ((Rep.barComplex.isoStandardComplex k ↥K).hom.f 0).op
        ≫ (Rep.kLinearDualFunctor k ↥K).map
          ((Rep.barComplex.isoStandardComplex k ↥K).inv.f 0).op ≫ h = h := by
    intro Z h
    rw [← Category.assoc, kLinearDualFunctor_map_op_comp, ← HomologicalComplex.comp_f,
      Iso.inv_hom_id, HomologicalComplex.id_f, op_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  rw [hAB, ← Category.assoc, curry'_ε_comp_barCmpLiftNeg_zero]

open scoped Classical in
/-- **The transposed comparison lifts the identity of the trivial module:**
`resBarToBar K ≫ (barResolution k K).π = P.π`, `P := res (barResolution k G)`.  Checked in
degree `0` (`ChainComplex.toSingle₀Equiv`), where it is `resBarToBarComponent_zero_comp_ε`. -/
theorem resBarToBar_comp_π :
    resBarToBar K ≫ (Rep.barResolution k ↥K).π
      = ((Rep.resFunctor K.subtype).mapProjectiveResolution (Rep.barResolution k G)).π := by
  refine HomologicalComplex.to_single_hom_ext (j := 0) ?_
  simp only [HomologicalComplex.comp_f, Functor.mapProjectiveResolution_π,
    Functor.mapHomologicalComplex_map_f,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self, ChainComplex.single₀ObjXSelf,
    Iso.refl_hom, Iso.refl_inv]
  change (resBarToBar K).f 0 ≫ (Rep.barResolution k ↥K).π.f 0
    = (Rep.resFunctor K.subtype).map ((Rep.barResolution k G).π.f 0)
      ≫ (Rep.resFunctor K.subtype).map (𝟙 _) ≫ 𝟙 _
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  change (resBarToBar K).f 0
      ≫ ((Rep.barComplex.isoStandardComplex k ↥K).hom ≫ Rep.standardComplex.εToSingle₀ k ↥K).f 0
    = (Rep.resFunctor K.subtype).map
      (((Rep.barComplex.isoStandardComplex k G).hom ≫ Rep.standardComplex.εToSingle₀ k G).f 0)
  have hε : ∀ (H : Type u) [Group H],
      (Rep.standardComplex.εToSingle₀ k H).f 0 = Rep.standardComplex.ε k H := fun H _ =>
    congrArg Subtype.val
      (((Rep.standardComplex k H).toSingle₀Equiv (Rep.trivial k H k)).apply_symm_apply
        ⟨Rep.standardComplex.ε k H, Rep.standardComplex.d_comp_ε k H⟩)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, hε, hε, resBarToBar_f]
  exact resBarToBarComponent_zero_comp_ε K

end TateCohomology
