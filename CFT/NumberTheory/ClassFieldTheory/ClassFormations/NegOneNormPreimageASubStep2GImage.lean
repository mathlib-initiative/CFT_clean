/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESThreadSourceClass

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumn

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateExplicit

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.TateNegOnePresentation


/-!
# Part 9: the `g`-image sub-lemma of the finite Tate-LES core — FRESH, importable
below `NegOneNormPreimageASubStep2`

This module supplies the **homological reduction** of the `g`-image half of the
analytic Step-2 core `negOneNormImageDescent_step2core`
(`NegOneNormPreimageASubStep2.lean`), reproduced **fresh** and **strictly below**
that module so it can be consumed there directly.

## Why this module exists (Session 4 → direct route)

The Session-2 g-image child module `NegOneNormImageGImageThread.lean` was RETIRED
and DELETED (operator steering §2): it imported `NegOneNormKernelMLCore`
(→ `NegOneUniversalNormDescentML` → `NegOneNormImageProductDescent` →
`NegOneNormPreimageASubStep2`), so it could never be imported by
`NegOneNormPreimageASubStep2` on the direct route without a cycle.  This module
reproduces the *homological* g-image content afresh, importing only substrate
strictly below the `NegOneUniversalNormDescentML` barrier
(`TateLESThreadSourceClass`, `UNSurjectivityColumn`, `groupCohomology.TateExplicit`,
`ContinuousCohomology.TateNegOnePresentation`) — none of which imports
`NegOneNormPreimageASubStep2`, `NegOneNormImageProductDescent`, or
`NegOneUniversalNormDescentML`.  Hence `step2core` can import this module with no
cycle.

## What is proved here (the whole homological weight)

* `tateNegOneClass_congr_u`, `tateNegOneClass_functorMap` — the naturality of the
  explicit degree-`(-1)` Tate class under `(tateCohomologyFunctor (-1)).map φ`.
* `negOneNormImageDescent_gImageThread_ofLift` — **given a norm-killed
  `\UN_U(A)`-preimage `v` of the thread component under `g`** (the analytic input),
  the target class lies in the image of `g` on `Ĥ⁻¹`.  This is the full homological
  reduction; it is `sorry`-free.

## What is deferred (the analytic heart)

The *existence* of the norm-killed `\UN_U(A)`-preimage `v` — the compactness /
Mittag-Leffler thread-lift forced by the cofinal `\UN`-surjectivity and the
cross-level thread coherence — is a pure inverse-limit statement carrying no
`Ĥ⁻¹` machinery.  Because the finding of Session 3 (`Finding A`: g-image can
never be proved from `δ ∘ g = 0`; the C₂/𝔽₂ refutation `…-negonedescent-falsity`:
norm-kernel ⇏ augmentation) shows this existence is genuinely load-bearing and
cannot be shortcut, it is the strictly-smaller residual obligation, deferred to
the child proof task and consumed here as the hypotheses `(v, hv, hgv)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

-- `Fintype` out of `[Finite]`: `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids;
-- Mathlib's root `tateCohomologyFunctor` (replacing the retired `TateCohomology` abbrev) takes
-- `[Fintype _]`.  A named `local instance` supplies the same `Fintype.ofFinite` datum (idiom of
-- `CFT/Cup/TateExplicit.lean`).
noncomputable local instance instFintypeOfFiniteGImage (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

/-! ## Functoriality of the explicit degree-`(-1)` Tate class -/

/-- **The explicit degree-`(-1)` class depends only on the underlying norm-kernel
vector** (universe-polymorphic restatement of `tateNegOneClass_congr` for
`Rep.{u}`). -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — proof-irrelevant class congruence
theorem tateNegOneClass_congr_u {k H : Type u} [CommRing k] [Group H] [Finite H]
    (X : Rep.{u} k H) {x x' : X}
    (hx : (TateCohomology.normCoinvariantsToInvariants X).hom
            (((Rep.coinvariantsMk k H).app X).hom x) = 0)
    (hx' : (TateCohomology.normCoinvariantsToInvariants X).hom
            (((Rep.coinvariantsMk k H).app X).hom x') = 0)
    (h : x = x') :
    groupCohomology.tateNegOneClass X x hx = groupCohomology.tateNegOneClass X x' hx' := by
  subst h; rfl

/-- **Naturality of the explicit degree-`(-1)` Tate class under
`(tateCohomologyFunctor (-1)).map φ`.**  For `φ : X ⟶ Y` in `Rep k H` (finite `H`)
and a norm-kernel element `x ∈ ₙX`, the map `(tateCohomologyFunctor (-1)).map φ`
sends the explicit class `tateNegOneClass X x hx` to the explicit class of the
transported vector `tateNegOneClass Y (φ.hom x) hy`.

Proof: apply the monomorphism `tateNegOneToH0 Y` (mono by `tateTyingExactLeft`);
chase both sides through the tying map by `tateNegOneToH0_naturality`, evaluate
each on the explicit class by `tateNegOneToH0_tateNegOneClass` (value `H0Iso.inv [·]`),
and finish with `groupHomology.map_id_comp_H0Iso_hom` and `Rep.coinvariantsMk`
naturality (`[φ x] = (coinvariantsFunctor.map φ) [x]`).  This is the
`tateNegOneClass` analogue of the existing
`tateCohomologyNegOneIsoKerNorm_hom_functorMap`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — Ĥ⁻¹ functoriality on explicit classes
theorem tateNegOneClass_functorMap {k H : Type u} [CommRing k] [Group H] [Finite H]
    {X Y : Rep.{u} k H} (φ : X ⟶ Y) (x : X)
    (hx : (TateCohomology.normCoinvariantsToInvariants X).hom
            (((Rep.coinvariantsMk k H).app X).hom x) = 0)
    (hy : (TateCohomology.normCoinvariantsToInvariants Y).hom
            (((Rep.coinvariantsMk k H).app Y).hom (φ.hom x)) = 0) :
    ((tateCohomologyFunctor (-1)).map φ).hom
        (groupCohomology.tateNegOneClass X x hx)
      = groupCohomology.tateNegOneClass Y (φ.hom x) hy := by
  apply (ModuleCat.mono_iff_injective (TateCohomology.tateNegOneToH0 Y)).1
    (TateCohomology.tateTyingExactLeft Y).2
  -- Chase the LHS through the tying map by naturality.
  have hnat := congrArg (fun m => m.hom (groupCohomology.tateNegOneClass X x hx))
    (TateCohomology.tateNegOneToH0_naturality φ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
  rw [hnat, ContinuousCohomology.tateNegOneToH0_tateNegOneClass X x hx,
    ContinuousCohomology.tateNegOneToH0_tateNegOneClass Y (φ.hom x) hy]
  -- Remaining goal: `(map id φ 0) (H0Iso X⁻¹ [x]) = H0Iso Y⁻¹ [φ x]`.
  -- Inverse-form naturality of `H0Iso` (derived from `map_id_comp_H0Iso_hom`).
  have hinvnat : (groupHomology.H0Iso X).inv ≫ groupHomology.map (MonoidHom.id H) φ 0
      = (Rep.coinvariantsFunctor k H).map φ ≫ (groupHomology.H0Iso Y).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact groupHomology.map_id_comp_H0Iso_hom φ
  have happ := congrArg (fun m => m.hom (((Rep.coinvariantsMk k H).app X).hom x)) hinvnat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  rw [happ]
  -- Remaining goal: `H0Iso Y⁻¹ ((coinvariantsFunctor.map φ) [x]) = H0Iso Y⁻¹ [φ x]`, closed by
  -- `Rep.coinvariantsMk` naturality (`(coinvariantsFunctor.map φ) [x] = [φ x]`).
  have hn := congrArg (fun m => m.hom x) ((Rep.coinvariantsMk k H).naturality φ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
  rw [← hn]
  simp

/-! ## The `g`-image sub-lemma (homological reduction) -/

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- **`g`-image sub-lemma (reframed around the thread component; homological
reduction).**  Fix `j : A ⟶ A''` and a finite level `U`.  The coherent norm-kernel
`A''`-thread `c : negOneLimitSubmod A''` has `U`-component
`negOneLimitSourceComp A'' U c ∈ \UN_U(A'')`, which is norm-killed (packaged via
`hx` as a Tate norm-kernel certificate) and hence defines the class
`tateNegOneClass (unLayerRep A'' U) (negOneLimitSourceComp A'' U c) hx ∈ Ĥ⁻¹(unLayerRep A'' U)`.

Given a **norm-killed `\UN_U(A)`-preimage** `v` of the thread component under the
middle→right map `g = (unSurjColumn A A'' j U).g` — i.e. `v : unLayerRep A U` with a
Tate norm-kernel certificate `hv` and `hgv : g.hom v = c(U)` — that class lies in
the image of `g` on `Ĥ⁻¹`.  The witness is the class of `v`, and the equality of
`g`-images is the functoriality of `Ĥ⁻¹` (`tateNegOneClass_functorMap`) followed by
the class congruence (`tateNegOneClass_congr_u`) along `hgv`.

The *existence* of such a norm-killed preimage `v` (the analytic heart: the cofinal
`\UN`-surjectivity `hsurj` plus the cross-level thread coherence force it, via a
compactness / Mittag-Leffler thread-lift) is the strictly-smaller sibling proof
obligation; see the module docstring.  This lemma is exactly the homological step
that turns that module-level preimage into a `Ĥ⁻¹`-class preimage, never via
`δ ∘ g = 0` (which would be circular; see Finding A). -/
-- blueprint.tex cf:tate-les-lc-surj (finite Tate LES core, `g`-image half, ~7404–7470)
theorem negOneNormImageDescent_gImageThread_ofLift
    (A A'' : Rep.{u} k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (c : negOneLimitSubmod A'')
    (hx : (TateCohomology.normCoinvariantsToInvariants (unLayerRep A'' U)).hom
            (((Rep.coinvariantsMk k (G ⧸ U.toSubgroup)).app (unLayerRep A'' U)).hom
              ((negOneLimitSourceComp A'' U c :
                  layerUniversalNorms A'' U) : (unLayerRep A'' U))) = 0)
    (v : (unSurjColumn A A'' j U).X₂)
    (hv : (TateCohomology.normCoinvariantsToInvariants ((unSurjColumn A A'' j U).X₂)).hom
            (((Rep.coinvariantsMk k (G ⧸ U.toSubgroup)).app
                ((unSurjColumn A A'' j U).X₂)).hom v) = 0)
    (hgv : (unSurjColumn A A'' j U).g.hom v
        = ((negOneLimitSourceComp A'' U c : layerUniversalNorms A'' U) :
            (unLayerRep A'' U))) :
    groupCohomology.tateNegOneClass (unLayerRep A'' U)
        ((negOneLimitSourceComp A'' U c : layerUniversalNorms A'' U) :
          (unLayerRep A'' U)) hx
      ∈ Set.range ((tateCohomologyFunctor (-1)).map
          (unSurjColumn A A'' j U).g).hom := by
  -- Certificate for the transported vector `g.hom.hom v` (via `hgv`, from `hx`).
  have hy : (TateCohomology.normCoinvariantsToInvariants
        ((unSurjColumn A A'' j U).X₃)).hom
        (((Rep.coinvariantsMk k (G ⧸ U.toSubgroup)).app ((unSurjColumn A A'' j U).X₃)).hom
          ((unSurjColumn A A'' j U).g.hom v)) = 0 := by
    rw [hgv]; exact hx
  -- The class of `v` is a `g`-preimage of the target class.
  refine ⟨groupCohomology.tateNegOneClass ((unSurjColumn A A'' j U).X₂) v hv, ?_⟩
  rw [tateNegOneClass_functorMap (unSurjColumn A A'' j U).g v hv hy]
  exact tateNegOneClass_congr_u ((unSurjColumn A A'' j U).X₃) hy hx hgv

end ClassFieldTheory
