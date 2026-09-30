/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.ShapiroIndIsoFold
import CFT.Foundations.GroupHomologyIsoChangeOfResolution
import CFT.Foundations.ResBarComparisonLift
import CFT.Foundations.ShapiroNaturalityCoreComplete
import CFT.Foundations.CompleteStandardHomCrossConnectData
import CFT.Foundations.CoindHomDualityLeafAssembly
import CFT.Foundations.CompleteStandardHomologyIsoGroupHomologyNaturality
import CFT.Foundations.HomologyIsoOpRestrictedStandardDuality
import CFT.Foundations.RestrictedOpHomDualityDegNegTwoPresentation
import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
import Mathlib.RepresentationTheory.FiniteIndex

/-!
# Foundations: seam/instance helpers for the ℤ Hom ↔ tensor-coinvariants bridge

blueprint.tex `foundations:shapiro` (Prop. 1.13), `foundations:restr-complete`
(Lemma 1.19), `foundations:tate-def` (Def. 1.11).

Setting: a finite group `G`, a finite subgroup `K ≤ G`, `A : Rep k G`, and the
restricted coefficient `C := Rep.res K.subtype A`, with
`csC := completeStandardHomComplexIsoGroupHomology`.

This module exposes reusable API lemmas for the `ℤ`/homology coefficient
bridge at homology degree `1` / `ℤ` degree `-2`:

* `resComp_comp_homologyIsoOp_eq_crossResolutionBridge` — folds the
  `resCompletionRcyInvG`/`homologyIsoOp` restriction seam into the single
  `crossResolutionBridge` transport (the ℤ analog of the ℕ seam bookkeeping in
  `homologyMap_ThetaStd_transport_naturality_residual`);
* `groupHomologyIso_inv_decEq_irrel` — `DecidableEq`-instance irrelevance for
  `(groupHomologyIso …).inv` (used by the ProfiniteCohomology consumer);
* `completeStandardHomComplexIsoGroupHomology_intertwines_resCoindYoneda` — the
  **morphism-level Hom ↔ tensor-coinvariants duality intertwiner** (see below).

## The item-(ii) intertwiner (revived, with a machine-checked reduction)

`completeStandardHomComplexIsoGroupHomology_intertwines_resCoindYoneda` is the
morphism-level form of the ProfiniteCohomology consumer
`indCoind_coeff_alignment_pos_deg_one_inner_module` (`homologyCoindIso` expanded
into its Mathlib definition `groupHomology.map (id) (indCoindIso).inv 1 ≫
(groupHomology.indIso …).hom`), stated using only Foundations + Mathlib objects.
It is the operator-route (`p15-degree-one-anchor-1-4-1`) **morphism-level
naturality theorem**: revived here from commit `680f05374^` (it had been removed
as "unused" while the consumer carried the element-level proof — the consumer
residual is now discharged by applying this intertwiner, so it is on the critical path).

Its proof is a **machine-checked lossy reduction**: the `csC` coefficient
naturality lever `completeStandardHomComplexIsoGroupHomology_naturality` at
`f := (indCoindIso C).inv` discharges factor `a` (the `Coind ≅ Ind` transport);
the residual `..._residual` then dissolves the `resCoindYoneda`/`homologyIsoOp`
seam (`resComp_comp_homologyIsoOp_eq_crossResolutionBridge`,
`homologyIsoOp_restricted_std_hom_seam_eq_posResolution`) and cancels the shared
`groupHomologyIso` change-of-resolution factor, leaving a single strictly-smaller
obligation: the pure Hom ↔ tensor-coinvariants **generator duality** over the
positive-part restricted resolution.  That obligation is now discharged (session 27 of
`p15-degree-one-anchor-1-4-1-4-1`): the resolution lift is quotiented out by
homology-well-definedness (`homologyMap_map_resolutionToBar_eq`) against the explicit
transposed comparison `resBarToBar K`, and the degreewise closed-form leaf is
`coindHomDualityLeaf` (`CoindHomDualityLeafAssembly.lean`).  The whole intertwiner is
sorry-free and axiom-clean.
Built Tate-free on the `C`-side: no `tateCohomologyCoindIso_hom_factors`.
-/

open CategoryTheory Opposite Rep

namespace CFT.Foundations

universe u

-- Route P (p15-finite-refactor-1): hypothesis-binder [Fintype G]->[Finite G];
-- any enumeration required by a Mathlib API is supplied locally via
-- Fintype.ofFinite (proof-irrelevance defeq).  The port standard forbids the file-level
-- `attribute [local instance] Fintype.ofFinite` this file used to carry (rule 1), and a generic
-- `[Finite α] : Fintype α` local instance would only respell it, so the two carriers that need an
-- enumeration in the statements below (`G` and the subgroup `↥K`) pin the canonical instance term
-- individually, as named local instances (they are `instance`s, hence reducible: no transparency
-- seam).  Verified: with only these two, a full `lake build` of this module is green with 0
-- warnings; no further carrier fails to synthesise.
variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
variable (A : Rep.{u} k G) (K : Subgroup G) [Finite ↥K] [DecidableEq ↥K]

noncomputable local instance instFintypeGIntertwiner : Fintype G := Fintype.ofFinite G
noncomputable local instance instFintypeKIntertwiner : Fintype ↥K := Fintype.ofFinite ↥K

-- `groupHomology.indIso` (in the statements below) synthesises
-- `DecidableRel (QuotientGroup.rightRel K)` / `DecidableEq` instances; use the
-- `Classical.propDecidable`-derived ones so they match the classical instances
-- baked into `homologyCoindIso_hom` and the ProfiniteCohomology consumer's
-- classical peels (making the intertwiner directly consumable there).


/-- Read-off: the inverse of the negative bridge chain iso `inhomogeneousChainsDualHomIso B`
is, degreewise, the Tate duality iso `(dualHomChainsXIso B n).hom` (the `.inv` of the
`(dualHomChainsXIso B n).symm` component threaded through `isoOfComponents`).  Pure
`isoOfComponents` component read-off — no giant coinvariants object, cheap `rfl`.  Consumed by
the degree-`1` generator-duality leaf below to concretize the two
`inhomogeneousChainsDualHomIso.inv.f 1` transport components (`p15-degree-one-anchor-1-4-1-4-1`).
-- blueprint.tex foundations:tate-def (Def. 1.11) — negative bridge chain iso component read-off -/
lemma inhomogeneousChainsDualHomIso_inv_f {H : Type u} [Group H] [Fintype H] [DecidableEq H]
    (B : Rep k H) (n : ℕ) :
    (inhomogeneousChainsDualHomIso B).inv.f n = (dualHomChainsXIso B n).hom :=
  rfl

omit [Finite G] [DecidableEq G] [Finite ↥K] [DecidableEq ↥K] in
/-- Degree-`1` component read-off of the `⊗`-coinvariants Shapiro comparison iso's
inverse over the bar resolution: it is exactly Mathlib's coinvariants Shapiro map
`Rep.coinvariantsTensorIndHom` at the resolution's degree-`1` object.  (Proved locally
here rather than imported — the analogous read-off `HomologyIndIsoBaseCoinvariants`
lives downstream in `ProfiniteCohomology`, and a `Foundations→ProfiniteCohomology`
import would cycle.)  This concretizes the deep LHS ind/tensor-coinvariants Shapiro
transport of the degree-`1` generator match (`p15-degree-one-anchor-1-4-1-4-1`) into the
named Mathlib generator map, the substrate `coinvariantsTensorIndHom_mk_tmul_indVMk`
acts on. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — coinvariants Shapiro comparison component
lemma coinvariantsTensorResProjectiveResolutionIso_inv_f_one (B : Rep k K) :
    (groupHomology.coinvariantsTensorResProjectiveResolutionIso K B
        (barResolution k G)).inv.f 1
      = Rep.coinvariantsTensorIndHom K.subtype B ((barResolution k G).complex.X 1) := by
  simp [groupHomology.coinvariantsTensorResProjectiveResolutionIso]
  rfl

omit [Finite G] [DecidableEq G] [Finite ↥K] [DecidableEq ↥K] in
/-- Degree-`n` generalization of `coinvariantsTensorResProjectiveResolutionIso_inv_f_one`
(same proof): the `.inv.f n` component of the `⊗`-coinvariants Shapiro comparison iso over the
bar resolution is Mathlib's `Rep.coinvariantsTensorIndHom` at the degree-`n` object. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — coinvariants Shapiro comparison component
lemma coinvariantsTensorResProjectiveResolutionIso_inv_f (B : Rep k K) (n : ℕ) :
    (groupHomology.coinvariantsTensorResProjectiveResolutionIso K B
        (barResolution k G)).inv.f n
      = Rep.coinvariantsTensorIndHom K.subtype B ((barResolution k G).complex.X n) := by
  simp [groupHomology.coinvariantsTensorResProjectiveResolutionIso]
  rfl

/-- Degreewise component read-off of the inhomogeneous-chains ↔ bar-resolution
tensor-coinvariants comparison iso `groupHomology.inhomogeneousChainsIso`.  Mathlib builds it
as `HomologicalComplex.Hom.isoOfComponents` from `(coinvariantsTensorFreeLEquiv B (Fin n → H)).
toModuleIso.symm` (`GroupHomology/Basic.lean:188`), so its `.inv.f n` is exactly the
`coinvariantsTensorFreeLEquiv` free-basis identification `((A ⊗ P n)_G ≅ (Fin n → H) →₀ A)`.
Pure `isoOfComponents` component read-off — no giant coinvariants object, cheap `rfl`.  This
concretizes the two `inhomogeneousChainsIso` reindexing components of the degree-`1`
generator-duality leaf (`p15-degree-one-anchor-1-4-1-4-1`) into the named free-basis equiv, the
substrate the generator transcription runs `Coinvariants.induction_on`/free-generator `ext` on. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — inhomogeneous-chains free-basis component
lemma inhomogeneousChainsIso_inv_f {H : Type u} [Group H] [DecidableEq H]
    (B : Rep k H) (n : ℕ) :
    (groupHomology.inhomogeneousChainsIso B).inv.f n
      = (Rep.coinvariantsTensorFreeLEquiv B (Fin n → H)).toModuleIso.hom :=
  rfl

/-- `hom`-direction companion of `inhomogeneousChainsIso_inv_f`: the `.hom.f n` component is the
inverse free-basis identification `((Fin n → H) →₀ A ≅ (A ⊗ P n)_G)`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — inhomogeneous-chains free-basis component
lemma inhomogeneousChainsIso_hom_f {H : Type u} [Group H] [DecidableEq H]
    (B : Rep k H) (n : ℕ) :
    (groupHomology.inhomogeneousChainsIso B).hom.f n
      = (Rep.coinvariantsTensorFreeLEquiv B (Fin n → H)).toModuleIso.inv :=
  rfl

omit [DecidableEq G] [DecidableEq ↥K] in
/-- **Seam-dissolution helper for the residual's `resCoindYonedaIso` transport.**

The RHS of the residual opens with `homologyMap (resCompletionRcyInvG C) (-2) ≫
(homologyIsoOp …).hom`, whose type-correctness relies on the *definitional*
restriction seam `Res (completeStandardResolution k G) =
completeStandardResolutionRestricted K` (so the codomain of `resCompletionRcyInvG C`
is the `H`-Hom complex over the restricted resolution).  This seam does **not**
reduce under `instances` transparency, so `rw`/`conv` cannot manipulate that
composite directly (the documented ℤ elaboration wall).  This lemma merges the two
factors into a single `homologyMap (crossResolutionBridge C) (-2)` — where
`crossResolutionBridge C = resCompletionRcyInvG C ≫ (coeff-image
completeStdComparisonOpMapRev)` packages both across the seam — using the landed
naturality-core handles `homologyMap_crossResolutionBridge` and
`homologyMap_completeStdComparisonOpMapRev_eq_homologyIsoOp_hom`.  The `congr 1`
discharges the residual seam in term mode (default transparency).

This is the ℤ analog of the seam bookkeeping the ℕ residual
`homologyMap_ThetaStd_transport_naturality_residual` performs, and is the first
step of the residual assembly. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:shapiro (Prop. 1.13)
theorem resComp_comp_homologyIsoOp_eq_crossResolutionBridge :
    HomologicalComplex.homologyMap (resCompletionRcyInvG (H := K) (Rep.res K.subtype A)) (-2)
        ≫ (CompleteResolution.homologyIsoOp
              ((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A))
              (completeStandardResolutionRestricted (k := k) K)
              (completeStandardResolution k ↥K) (-2)).hom
      = HomologicalComplex.homologyMap (crossResolutionBridge (Rep.res K.subtype A)) (-2) := by
  rw [homologyMap_crossResolutionBridge]
  congr 1
  exact (homologyMap_completeStdComparisonOpMapRev_eq_homologyIsoOp_hom
    (Rep.res K.subtype A) (-2)).symm

/-- **`DecidableEq`-instance irrelevance for `(groupHomologyIso …).inv`.**
`DecidableEq Γ` is a `Subsingleton`, so the inverse of `groupHomologyIso` does not depend
on the chosen instance.  Needed because `groupHomology.indIso` bakes in a
`Subtype`-derived `DecidableEq ↥K` (from the ambient `[DecidableEq G]`), whereas the
restricted-duality bloc lands the ambient section `[DecidableEq ↥K]`; this bridges the two
so the shared `(groupHomologyIso C 1 pos).inv` factor cancels on both sides.
(Foundations-local copy of the ProfiniteCohomology helper of the same name.) -/
theorem groupHomologyIso_inv_decEq_irrel {Γ : Type u} [Group Γ] (i₁ i₂ : DecidableEq Γ)
    (M : Rep.{u} k Γ) (n : ℕ) (P : ProjectiveResolution (Rep.trivial k Γ k)) :
    (@groupHomologyIso k Γ _ _ i₁ M n P).inv = (@groupHomologyIso k Γ _ _ i₂ M n P).inv := by
  rw [Subsingleton.elim i₁ i₂]

/-
NOTE (item-(ii) intertwiner revived; `p15-degree-one-anchor-1-4-1`).  The degree-1
Hom ↔ tensor-coinvariants duality *intertwiner*
`completeStandardHomComplexIsoGroupHomology_intertwines_resCoindYoneda` and its
residual `..._residual` below are restored from commit `680f05374^` (where they had
been dropped as "unused").  They are back on the critical path: the
ProfiniteCohomology consumer `indCoind_coeff_alignment_pos_deg_one_inner_module`
is discharged by applying this intertwiner, the operator-route
morphism-level naturality theorem.  The revived proof is a
genuine machine-checked lossy reduction (factor `a` eliminated via the `csC`
naturality lever; seam + `groupHomologyIso` cancelled in `..._residual`), bottoming
out in the single strictly-smaller Hom ↔ tensor-coinvariants generator duality,
which is discharged degreewise by `coindHomDualityLeaf`
(`CoindHomDualityLeafAssembly.lean`; `p15-degree-one-anchor-1-4-1-4-1`, session 27).
-/

-- Transparency lever (task `p15-degree-one-anchor-1-4-1-4`, session 5): the residual is
-- assembled from the Mathlib generator identities `Rep.coinvariantsTensorIndHom_mk_tmul_indVMk`
-- (`RepresentationTheory/Induced.lean`) and `Rep.resIndAdjunction_homEquiv_apply`
-- (`RepresentationTheory/FiniteIndex.lean`), BOTH proved under these backward-compatibility
-- options.  Elaborating the residual under the SAME transparency lets the coefficient-seam
-- `isDefEq` fire on the giant coinvariants-tensor object without a `whnf` storm — machine-checked
-- here: `erw [hseam2]` now discharges the `hmor` goal directly (the previously-needed trailing
-- `rfl` became `No goals to be solved`).  See ELABORATION.md; this is the precondition the
-- remaining generator-duality reduction is intended to be built under.
-- Naming `(tateComplexConnectData (Ind C)).homologyIsoNeg` forces `whnf` on `Ind C`.
set_option backward.isDefEq.respectTransparency false in
omit [Finite ↥K] [DecidableEq ↥K] in
/-- **Ind-side `csC` normalization (session 7 seam lemma, ELABORATION.md technique 1).**

The `hom` component of `completeStandardHomComplexIsoGroupHomology (Ind C)` expressed
as its `homologyMap (tateComplexStandardHomIso …).inv` leg followed by the Tate
negative-degree identification `homologyIsoNeg 1 (-2)` (i.e. `Ĥ⁻²(Γ, Ind C) → H₁(Γ, Ind C)`),
the Ind-side analogue of the `RestrictedOpHomDualityDegNegTwoPresentation` C-side form.

This lemma exists to *own* the `whnf` cost of naming
`(tateComplexConnectData (Ind C)).homologyIsoNeg 1 (-2)` on the giant induced object
`Ind C = ind K.subtype (res K.subtype A)`: elaborating that homology iso storms past the
default 200000-hb `whnf` budget (measured, session 7), but the identity itself is a pure
cancellation of `tateComplexStandardHomIso_homologyMap_eq_homologyIsoNeg`.  Extracting it here
lets the residual theorem consume it by a single syntactic `rw` without carrying the override
(ELABORATION.md technique 1 + 11).
-- blueprint.tex foundations:tate-def (Def. 1.11) -/
theorem completeStandardHomComplexIsoGroupHomology_ind_hom_eq_homologyIsoNeg :
    (completeStandardHomComplexIsoGroupHomology
        (Rep.ind K.subtype (Rep.res K.subtype A))).hom
      = HomologicalComplex.homologyMap
          (tateComplexStandardHomIso (Rep.ind K.subtype (Rep.res K.subtype A))).inv (-2)
        ≫ ((tateComplexConnectData (Rep.ind K.subtype (Rep.res K.subtype A))).homologyIsoNeg
            1 (-2) (by norm_num)).hom := by
  have h1 := tateComplexStandardHomIso_homologyMap_eq_homologyIsoNeg
    (Rep.ind K.subtype (Rep.res K.subtype A))
  rw [h1, ← Category.assoc,
    ← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id,
    HomologicalComplex.homologyMap_id, Category.id_comp]

-- Naming `(tateComplexConnectData (Coind C)).homologyIsoNeg` forces `whnf` on `Coind C`.
set_option backward.isDefEq.respectTransparency false in
omit [Finite ↥K] [DecidableEq ↥K] in
/-- **Coind-side `csC` normalization (session 10 seam lemma, ELABORATION.md technique 1).**

The Coind-side analogue of `completeStandardHomComplexIsoGroupHomology_ind_hom_eq_homologyIsoNeg`:
the `hom` component of `completeStandardHomComplexIsoGroupHomology (Coind C)` expressed as its
`homologyMap (tateComplexStandardHomIso …).inv` leg (degree `-2`) followed by the Tate
negative-degree identification `homologyIsoNeg 1 (-2)` (i.e. `Ĥ⁻²(Γ, Coind C) → H₁(Γ, Coind C)`).

After the session-9 `csC` coefficient-naturality lever, the residual LHS head is `csC(Coind C).hom`
(the FENCE permits unfolding the Coind side; only the `C`-side Tate iso stays folded).  This lemma
re-presents that head in the SAME `homologyMap ≫ homologyIsoNeg` shape the RHS already carries via
`restrictedOpHomDualityDegNegTwo_hom_eq_homologyMap_reindex`, making BOTH sides of the residual
symmetric `homologyMap(-2) ≫ homologyIsoNeg ≫ (degree-1 chains)` composites — the shape the
ConnectData `homologyMap_map_of_eq_neg_succ` peel (session 8/9 plan step (2)) consumes.

Like the Ind-side lemma it *owns* the `whnf` cost of naming
`(tateComplexConnectData (Coind C)).homologyIsoNeg 1 (-2)` on the giant coinduced object
`Coind C = coind K.subtype (res K.subtype A)`; the identity itself is a pure cancellation of
`tateComplexStandardHomIso_homologyMap_eq_homologyIsoNeg`.
-- blueprint.tex foundations:tate-def (Def. 1.11) -/
theorem completeStandardHomComplexIsoGroupHomology_coind_hom_eq_homologyIsoNeg :
    (completeStandardHomComplexIsoGroupHomology
        (Rep.coind K.subtype (Rep.res K.subtype A))).hom
      = HomologicalComplex.homologyMap
          (tateComplexStandardHomIso (Rep.coind K.subtype (Rep.res K.subtype A))).inv (-2)
        ≫ ((tateComplexConnectData (Rep.coind K.subtype (Rep.res K.subtype A))).homologyIsoNeg
            1 (-2) (by norm_num)).hom := by
  have h1 := tateComplexStandardHomIso_homologyMap_eq_homologyIsoNeg
    (Rep.coind K.subtype (Rep.res K.subtype A))
  rw [h1, ← Category.assoc,
    ← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id,
    HomologicalComplex.homologyMap_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- **Generic degree-1 chains peel of `completeStandardHomComplexIsoGroupHomology`.**

The negative-degree reduction iso `csC(M) : Ĥ⁻²(Γ, M) ≅ H₁(Γ, M)` re-presented as the
transported Hom-complex reindex `csHomComplexHomologyIsoNeg` followed by the degree-`1`
group-homology chains map `homologyMap (inhomogeneousChainsDualHomIso M).inv 1`
(recall `(inhomogeneousChains M).homology 1 = groupHomology M 1`).

This is the ConnectData `homologyMap_map_of_eq_neg_succ` **peel** (task
`p15-degree-one-anchor-1-4-1-4` step (2)): it turns the Tate-level reduction iso into a
composite that lives entirely at Hom-complex homology + degree-`1` group-homology *chains*,
exactly the level at which the generator match (`coinvariantsTensorIndHom_mk_tmul_indVMk` ↔
`resCompletionRcyInvG_f`) must be performed.  Proved **generically** in `M` (no giant
induced/coinduced object), so it carries no `whnf` cost; it is consumed at `M = Coind C`
in the residual below by a single syntactic `rw`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — degree-1 chains peel -/
theorem completeStandardHomComplexIsoGroupHomology_hom_eq_chains
    {Γ : Type u} [Group Γ] [Finite Γ] [DecidableEq Γ] (M : Rep k Γ) :
    (completeStandardHomComplexIsoGroupHomology M).hom
      = (csHomComplexHomologyIsoNeg M 1 (-2) (by norm_num)).hom
        ≫ HomologicalComplex.homologyMap (inhomogeneousChainsDualHomIso M).inv 1 := by
  have hm : (-2 : ℤ) = -(1 + 1 : ℕ) := by norm_num
  have reind := tateComplexStandardHomIso_hom_homologyMap_reindex_neg M 1 (-2) hm
  have ehn := tateComplexStandardHomIso_homologyMap_eq_homologyIsoNeg M
  -- `P := homologyMap (tateComplexStandardHomIso M).hom (-2)` is an iso (hence epi).
  have hP : IsIso (HomologicalComplex.homologyMap (tateComplexStandardHomIso M).hom (-2)) := by
    rw [← HomologicalComplex.homologyMapIso_hom]; infer_instance
  have := hP
  -- Cancel the leading iso `P` in the identity obtained by substituting `ehn` into `reind`.
  have key : (𝟙 ((completeStandardHomComplex M).homology (-2)))
      = (completeStandardHomComplexIsoGroupHomology M).hom
        ≫ HomologicalComplex.homologyMap (inhomogeneousChainsDualHomIso M).hom 1
        ≫ (csHomComplexHomologyIsoNeg M 1 (-2) hm).inv := by
    rw [← cancel_epi (HomologicalComplex.homologyMap (tateComplexStandardHomIso M).hom (-2)),
      Category.comp_id]
    conv_lhs => rw [reind]
    rw [ehn, Category.assoc]
  -- `csC.hom ≫ (deg-1 chains) = csHomComplexHomologyIsoNeg.hom`.
  have hstep : (completeStandardHomComplexIsoGroupHomology M).hom
        ≫ HomologicalComplex.homologyMap (inhomogeneousChainsDualHomIso M).hom 1
      = (csHomComplexHomologyIsoNeg M 1 (-2) hm).hom := by
    rw [← Category.assoc, Iso.eq_comp_inv, Category.id_comp] at key
    exact key.symm
  -- Turn the `.hom` chains map into its `.inv`, cancelling `chainsDual.hom ≫ chainsDual.inv = 𝟙`.
  rw [show (csHomComplexHomologyIsoNeg M 1 (-2) (by norm_num))
        = (csHomComplexHomologyIsoNeg M 1 (-2) hm) from rfl, ← hstep, Category.assoc,
    ← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id,
    HomologicalComplex.homologyMap_id]
  refine Eq.symm ?_
  exact Category.comp_id
    ((completeStandardHomComplexIsoGroupHomology M).hom :
      (completeStandardHomComplex M).homology (-2) ⟶
        HomologicalComplex.homology (groupHomology.inhomogeneousChains M) 1)

/-- **Generic degree-1 chains peel of the `tateStdHom⁻¹ ≫ homologyIsoNeg` leg**
(session 12 RHS mirror of `completeStandardHomComplexIsoGroupHomology_hom_eq_chains`).

The negative-degree Tate reduction leg `homologyMap (tateComplexStandardHomIso M).inv (-2)`
followed by the Tate `homologyIsoNeg 1 (-2)` identification equals the transported Hom-complex
reindex `csHomComplexHomologyIsoNeg` followed by the degree-`1` group-homology chains map
`homologyMap (inhomogeneousChainsDualHomIso M).inv 1`.

This is the exact RHS analogue that the residual's step (2) needs: after
`restrictedOpHomDualityDegNegTwo_hom_eq_homologyMap_reindex` presents the RHS through the
`(tateComplexStandardHomIso C).inv` leg (C-side-Tate-*free*, NOT via `csC C`), this lemma peels
that leg to the same degree-`1` group-homology chains level the LHS already reached via
`completeStandardHomComplexIsoGroupHomology_hom_eq_chains`, so BOTH sides of the residual become
degree-`1` group-homology chains composites.

Proved **generically** and **directly** from the ConnectData reindex
`tateComplexStandardHomIso_hom_homologyMap_reindex_neg` (no reference to `csC`, hence FENCE-clean:
the `C`-side Tate iso is never unfolded via a Shapiro/`homologyCoindIso` route).  Carries no
giant object, so it costs no `whnf` and is consumed by a single syntactic `rw`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — negative-degree chains peel (RHS leg) -/
theorem tateStdHomInv_homologyIsoNeg_eq_chains
    {Γ : Type u} [Group Γ] [Finite Γ] [DecidableEq Γ] (M : Rep k Γ) :
    HomologicalComplex.homologyMap (tateComplexStandardHomIso M).inv (-2)
        ≫ ((tateComplexConnectData M).homologyIsoNeg 1 (-2) (by norm_num)).hom
      = (csHomComplexHomologyIsoNeg M 1 (-2) (by norm_num)).hom
        ≫ HomologicalComplex.homologyMap (inhomogeneousChainsDualHomIso M).inv 1 := by
  have hm : (-2 : ℤ) = -(1 + 1 : ℕ) := by norm_num
  have reind := tateComplexStandardHomIso_hom_homologyMap_reindex_neg M 1 (-2) hm
  rw [show (HomologicalComplex.homologyMap (tateComplexStandardHomIso M).inv (-2))
        = (HomologicalComplex.homologyMapIso (tateComplexStandardHomIso M) (-2)).inv from rfl,
    show (csHomComplexHomologyIsoNeg M 1 (-2) (by norm_num))
        = (csHomComplexHomologyIsoNeg M 1 (-2) hm) from rfl,
    show ((tateComplexConnectData M).homologyIsoNeg 1 (-2) (by norm_num))
        = ((tateComplexConnectData M).homologyIsoNeg 1 (-2) hm) from rfl,
    Iso.inv_comp_eq, HomologicalComplex.homologyMapIso_hom, reind]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_assoc, ← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id,
    HomologicalComplex.homologyMap_id, Category.comp_id]

/- **ConnectData collapse + reindex-cancellation bridge (intertwiner Step-5 reduction core).**

The degree-`(-2)` cross-resolution coind Hom-duality bridge `crossResolutionBridge C`,
post-composed with the target degree-flip reindex `csHomComplexHomologyIsoNeg C 1 (-2)`, equals
the source degree-flip reindex `csHomComplexHomologyIsoNeg (Coind C) 1 (-2)` pre-composed with
the degree-`1` negative leg `crossConnectFK A K` of the landed cross-group `ConnectData.map`
(`CompleteStandardHomCrossConnectData.lean`).

Proof: Mathlib's `CochainComplex.ConnectData.homologyMap_map_of_eq_neg_succ` collapses the
assembled `crossConnectMap` (= `crossConnectCochainMap` by `crossConnectMap_eq_cochainMap`) to
`(homologyIsoNeg).hom ≫ homologyMap crossConnectFK 1 ≫ (homologyIsoNeg).inv`; splitting the
transported cochain map by the reshape isos `csHomComplexIso` and cancelling the reshape/degree-flip
isos yields the stated bridge.  This is the entire Tate/`ConnectData`/degree-flip scaffolding of
the intertwiner Step-5 residual, discharged machine-checked; the residual then reduces to the pure
degree-`1` group-homology chains generator duality (`p15-degree-one-anchor-1-4-1-4-1`).

FENCE-clean: `csC(C)` is never unfolded (this bridge is built purely from the `ConnectData`
packaging + reshape isos, no Shapiro/`homologyCoindIso` route). -/
/- Declared seam (PORT_STANDARD.md §3 rule 2; `dashboard/annotations.json`, `cause:
construction`; per-definition verdicts under `dashboard/definitions/`).  The flag must sit above
the docstring (TechDebt Part I §9 trap 1) and the seam scanner only looks three lines up, so the
long prose of the docstring is kept verbatim in the block comment above it. -/
-- Naming `crossConnectFK` forces `whnf` on the giant coinduced object `Coind C`.
-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:restr-complete (Lemma 1.19)
omit [DecidableEq G] [DecidableEq ↥K] in
set_option backward.isDefEq.respectTransparency false in
/-- **ConnectData collapse + reindex-cancellation bridge** (intertwiner Step-5 reduction core);
statement and proof sketch in the block comment above. -/
theorem crossResolutionBridge_homologyIsoNeg_bridge (hm : (-2 : ℤ) = -(1 + 1 : ℕ)) :
    HomologicalComplex.homologyMap (crossResolutionBridge (Rep.res K.subtype A)) (-2)
        ≫ (csHomComplexHomologyIsoNeg (Rep.res K.subtype A) 1 (-2) hm).hom
      = (csHomComplexHomologyIsoNeg
            (Rep.coind K.subtype (Rep.res K.subtype A)) 1 (-2) hm).hom
          ≫ HomologicalComplex.homologyMap (crossConnectFK A K) 1 := by
  -- Mathlib ConnectData collapse of the assembled cross-group map (n = 1, m = -2).
  have hcollapse := CochainComplex.ConnectData.homologyMap_map_of_eq_neg_succ
    (h := csHomConnectData (Rep.coind K.subtype (Rep.res K.subtype A)))
    (h' := csHomConnectData (Rep.res K.subtype A))
    (fK := crossConnectFK A K) (fL := crossConnectFL A K)
    (f_comm := crossConnectSeam A K) 1 (-2) hm
  -- fold the assembled `.map` into `crossConnectMap` and re-present it as `crossConnectCochainMap`.
  have hcM : HomologicalComplex.homologyMap (crossConnectCochainMap A K) (-2)
      = ((csHomConnectData (Rep.coind K.subtype (Rep.res K.subtype A))).homologyIsoNeg
            1 (-2) hm).hom
          ≫ HomologicalComplex.homologyMap (crossConnectFK A K) 1
          ≫ ((csHomConnectData (Rep.res K.subtype A)).homologyIsoNeg 1 (-2) hm).inv := by
    rw [← crossConnectMap_eq_cochainMap]; exact hcollapse
  -- conjugation split of the transported cochain map by the reshape isos `csHomComplexIso`.
  have hcC : HomologicalComplex.homologyMap (crossConnectCochainMap A K) (-2)
      = HomologicalComplex.homologyMap
            (csHomComplexIso (Rep.coind K.subtype (Rep.res K.subtype A))).hom (-2)
          ≫ HomologicalComplex.homologyMap (crossConnectChainMap A K) (-2)
          ≫ HomologicalComplex.homologyMap
              (csHomComplexIso (Rep.res K.subtype A)).inv (-2) := by
    rw [crossConnectCochainMap, HomologicalComplex.homologyMap_comp,
      HomologicalComplex.homologyMap_comp]
  -- crossResolutionBridge ↔ crossConnectChainMap (reshape, `rfl`).
  have hchain : HomologicalComplex.homologyMap
        (crossResolutionBridge (Rep.res K.subtype A)) (-2)
      = HomologicalComplex.homologyMap (crossConnectChainMap A K) (-2) := by
    rw [crossConnectChainMap, HomologicalComplex.homologyMap_reshapeMap_downSymm_up]
  -- solve for `X ≫ Q⁻`.
  have hXQ : HomologicalComplex.homologyMap (crossConnectChainMap A K) (-2)
        ≫ HomologicalComplex.homologyMap (csHomComplexIso (Rep.res K.subtype A)).inv (-2)
      = HomologicalComplex.homologyMap
            (csHomComplexIso (Rep.coind K.subtype (Rep.res K.subtype A))).inv (-2)
          ≫ (((csHomConnectData (Rep.coind K.subtype (Rep.res K.subtype A))).homologyIsoNeg
                1 (-2) hm).hom
            ≫ HomologicalComplex.homologyMap (crossConnectFK A K) 1
            ≫ ((csHomConnectData (Rep.res K.subtype A)).homologyIsoNeg 1 (-2) hm).inv) := by
    rw [← hcM, hcC, ← Category.assoc, ← HomologicalComplex.homologyMap_comp,
      ← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id, HomologicalComplex.homologyMap_id,
      Category.id_comp]
  -- expand `csHomComplexHomologyIsoNeg` on both sides and close.
  rw [hchain, csHomComplexHomologyIsoNeg, csHomComplexHomologyIsoNeg]
  simp only [Iso.trans_hom, HomologicalComplex.homologyMapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc (HomologicalComplex.homologyMap (crossConnectChainMap A K) (-2)), hXQ]
  simp

-- Length (PORT_STANDARD.md §3 rule 7, > 200 lines — flagged for review): this proof is inherited
-- from CFT_clean (it was ~490 lines carrying a licensed `sorry`); this port discharges that
-- `sorry` and adds ~75 lines.  Is the length necessary?  The extraction demanded by rule 7 is
-- exactly what this task performed: the closed-form comparison (`ResBarComparisonTranspose`),
-- its identity-covering property (`ResBarComparisonLift`), the homology well-definedness lever
-- (`GroupHomologyIsoChangeOfResolution`) and the degreewise leaf (`CoindHomDualityLeafAssembly`,
-- `DualHomChainsFreeDuality`, `FreeTensorHomDualityNaturality`, `FreeDualTranspose`,
-- `CoindHomTensorIndDuality`) are seven new modules, and what is left here is the chain-level
-- reduction that names them.  Is a construction wrong?  The residual length is dominated by the
-- `Fintype`/`DecidableEq` and reshape bookkeeping of `completeStandardHomComplex`; that is the
-- construction problem tracked as task `port-foundations-p15-seamtags` (the wrapper definitions
-- it forces us to unfold).  Circular?  No: every lemma invoked lives in a module imported by
-- this one.
-- The Step-5 `rw`/`refine` unification runs `isDefEq` against the giant `Coind C` object.
set_option maxHeartbeats 800000 in
-- `maxHeartbeats 800000`: measured on the final text — the `obtain` that names the explicit
-- comparison `ℓ` elaborates the giant `Coind C = coind K.subtype (res K.subtype A)` carrier
-- inside `crossConnectFK`; a genuine `whnf` cost, not a loop.  Compiles at 800000, fails at
-- 500000 (`whnf` timeout at the `obtain`).
set_option backward.isDefEq.respectTransparency false in
open scoped Classical in
/-- **Hom ↔ tensor duality core (residual after eliminating factor `a`).**

With factor `a` (the `Coind ≅ Ind` transport `groupHomology.map (id)
(indCoindIso).inv`) already discharged by the `csC` coefficient naturality lever,
this is the strictly smaller residual: the `groupHomology.indIso`
(tensor-coinvariants, factors `b ≫ c`) transport of `csC (Ind C)` — precomposed
with the `Coind ⟶ Ind` complete-standard Hom-complex map — agrees with the
`resCoindYonedaIso` Hom-duality transport (`resCompletionRcyInvG` reconciled
through the restricted-resolution `homologyIsoOp` comparison) landed by `csC C`.

This is the genuine Hom ↔ tensor-coinvariants duality content bridged by
`Rep.resIndAdjunction_homEquiv_apply`; deferred to task
`profinite-cohom-…-3-1-3-2-2`.
Stated under `open Classical` so the `DecidableRel (QuotientGroup.rightRel K)` /
`DecidableEq` instances synthesised in `groupHomology.indIso` are the
`Classical.propDecidable`-derived ones, matching the classical instances baked
into `homologyCoindIso_hom` and the ProfiniteCohomology consumer's classical
peels (so the intertwiner is directly consumable there).
-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:restr-complete (Lemma 1.19) -/
theorem completeStandardHomComplexIsoGroupHomology_intertwines_resCoindYoneda_residual :
    HomologicalComplex.homologyMap
          (completeStandardHomComplexMap (Rep.indCoindIso (Rep.res K.subtype A)).inv) (-2 : ℤ)
        ≫ (completeStandardHomComplexIsoGroupHomology
              (Rep.ind K.subtype (Rep.res K.subtype A))).hom
          ≫ (groupHomology.indIso K (Rep.res K.subtype A) 1).hom
      = HomologicalComplex.homologyMap (resCompletionRcyInvG (H := K) (Rep.res K.subtype A)) (-2)
        ≫ (CompleteResolution.homologyIsoOp
              ((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A))
              (completeStandardResolutionRestricted (k := k) K)
              (completeStandardResolution k ↥K) (-2)).hom
          ≫ (completeStandardHomComplexIsoGroupHomology (Rep.res K.subtype A)).hom := by
  -- Step 1 (verified, session 7): unfold the LHS Shapiro `groupHomology.indIso` into
  -- its three homology factors — `inhomogeneousChainsIso`, the ⊗-coinvariants
  -- `coinvariantsTensorResProjectiveResolutionIso.inv` (factor b, the
  -- `coinvariantsTensorIndNatIso` content), and the change-of-resolution
  -- `groupHomologyIso (resFunctor.mapProjectiveResolution barResolution).inv` (factor c).
  rw [groupHomology.indIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    HomologicalComplex.homologyFunctor_map, HomologicalComplex.homologyMap_comp]
  -- Step 2 (verified, session 7): dissolve the RHS `resCompletionRcyInvG`/`homologyIsoOp`
  -- restriction seam into the single `crossResolutionBridge` transport.
  rw [← Category.assoc (HomologicalComplex.homologyMap
        (resCompletionRcyInvG (H := K) (Rep.res K.subtype A)) (-2)),
    resComp_comp_homologyIsoOp_eq_crossResolutionBridge]
  -- Step 3 (machine-checked, session 13): eliminate `csC(C)` from the RHS.  Now that the
  -- restricted-standard duality bloc lives in `Foundations`
  -- (`HomologyIsoOpRestrictedStandardDuality`, relocated by
  -- `profinite-cohom-relocate-restricted-std-duality-to-foundations`), the exact term-mode
  -- RHS-elimination the ProfiniteCohomology consumer
  -- (`indCoind_coeff_alignment_pos_deg_one_inner_module`) performs is available in-layer.
  -- The composite `homologyMap (crossResolutionBridge C) (-2) ≫ csC(C).hom` folds — via
  -- `homologyMap_crossResolutionBridge`, `homologyMap_completeStdComparisonOpMapRev
  -- _eq_homologyIsoOp_hom`, and the sorry-free, non-circular (C-side-Tate-free) seam lemma
  -- `homologyIsoOp_restricted_std_hom_seam_eq_posResolution` — into the pure
  -- groupHomology-side transport `homologyMap (resCompletionRcyInvG C) (-2) ≫
  -- restrictedOpHomDualityDegNegTwo.hom ≫ (groupHomologyIso C 1 posResolution).inv`,
  -- with the (hard-forbidden-to-unfold) Tate iso `csC(C)` removed.
  have hcsC : (completeStandardHomComplexIsoGroupHomology (Rep.res K.subtype A)).hom
      = HomologicalComplex.homologyMap
          (tateComplexStandardHomIso (Rep.res K.subtype A)).inv (-2)
        ≫ (tateCohomologyIsoGroupHomology (Rep.res K.subtype A) (-2) 1 (by norm_num)).hom :=
    rfl
  have hseam2 : (CompleteResolution.homologyIsoOp
          ((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A))
          (completeStandardResolutionRestricted (k := k) K)
          (completeStandardResolution k ↥K) (-2)).hom
        ≫ (completeStandardHomComplexIsoGroupHomology (Rep.res K.subtype A)).hom
      = (CFT.ProfiniteCohomology.restrictedOpHomDualityDegNegTwo A K).hom
        ≫ (groupHomologyIso (Rep.res K.subtype A) 1
            (CFT.ProfiniteCohomology.completeStandardRestrictedPosResolution
              (k := k) (G := G) K)).inv := by
    rw [hcsC, ProfiniteCohomology.homologyIsoOp_restricted_std_hom_seam_eq_posResolution]
  have hmor : HomologicalComplex.homologyMap
        (crossResolutionBridge (H := K) (Rep.res K.subtype A)) (-2)
      ≫ (completeStandardHomComplexIsoGroupHomology (Rep.res K.subtype A)).hom
      = HomologicalComplex.homologyMap
          (resCompletionRcyInvG (H := K) (Rep.res K.subtype A)) (-2)
        ≫ ((CFT.ProfiniteCohomology.restrictedOpHomDualityDegNegTwo A K).hom
          ≫ (groupHomologyIso (Rep.res K.subtype A) 1
              (CFT.ProfiniteCohomology.completeStandardRestrictedPosResolution
                (k := k) (G := G) K)).inv) := by
    rw [homologyMap_crossResolutionBridge, Category.assoc,
      homologyMap_completeStdComparisonOpMapRev_eq_homologyIsoOp_hom, hseam2]
  rw [hmor]
  -- Step 4 (factor c, change of resolution): reconcile the LHS trailing
  -- `(groupHomologyIso C 1 barRes').inv` (over the restricted-bar resolution) with the RHS
  -- trailing `(groupHomologyIso C 1 pos).inv` (over the positive-part restricted
  -- complete-standard resolution) via `groupHomologyIso_comparison_eq_homologyMap`, then
  -- cancel the now-shared `(groupHomologyIso C 1 pos).inv` factor on both sides.
  have hcomm : (ProjectiveResolution.lift (𝟙 (Rep.trivial k ↥K k))
        ((resFunctor K.subtype).mapProjectiveResolution (barResolution k G))
        (CFT.ProfiniteCohomology.completeStandardRestrictedPosResolution (k := k) (G := G) K)).f 0
        ≫ (CFT.ProfiniteCohomology.completeStandardRestrictedPosResolution
            (k := k) (G := G) K).π.f 0
      = ((resFunctor K.subtype).mapProjectiveResolution (barResolution k G)).π.f 0 :=
    (ProjectiveResolution.lift_commutes_zero _ _ _).trans (by simp)
  -- Build the change-of-resolution comparison `hbarInv` over the CANONICAL `Classical.decEq ↥K`
  -- instance (both `groupHomology.indIso`'s `Subtype`-derived instance and the ambient section
  -- one are normalised to it below via `groupHomologyIso_inv_decEq_irrel`), so the leaf rewrite
  -- and the trailing-`pos.inv` cancellation match syntactically without a `Subsingleton` wall.
  have hcompare := @groupHomologyIso_comparison_eq_homologyMap k ↥K _ _ (Classical.decEq ↥K)
    (Rep.res K.subtype A)
    ((resFunctor K.subtype).mapProjectiveResolution (barResolution k G))
    (CFT.ProfiniteCohomology.completeStandardRestrictedPosResolution (k := k) (G := G) K)
    (ProjectiveResolution.lift (𝟙 (Rep.trivial k ↥K k))
      ((resFunctor K.subtype).mapProjectiveResolution (barResolution k G))
      (CFT.ProfiniteCohomology.completeStandardRestrictedPosResolution (k := k) (G := G) K))
    hcomm 1
  have hbarInv : (@groupHomologyIso k ↥K _ _ (Classical.decEq ↥K) (Rep.res K.subtype A) 1
        ((resFunctor K.subtype).mapProjectiveResolution (barResolution k G))).inv
      = HomologicalComplex.homologyMap
            ((((Rep.coinvariantsTensor k ↥K).obj (Rep.res K.subtype A)).mapHomologicalComplex
                (ComplexShape.down ℕ)).map
              (ProjectiveResolution.lift (𝟙 (Rep.trivial k ↥K k))
                ((resFunctor K.subtype).mapProjectiveResolution (barResolution k G))
                (CFT.ProfiniteCohomology.completeStandardRestrictedPosResolution
                  (k := k) (G := G) K))) 1
          ≫ (@groupHomologyIso k ↥K _ _ (Classical.decEq ↥K) (Rep.res K.subtype A) 1
              (CFT.ProfiniteCohomology.completeStandardRestrictedPosResolution
                (k := k) (G := G) K)).inv := by
    rw [← hcompare, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- Normalise both `(groupHomologyIso …).inv` `DecidableEq ↥K` instances (the `Subtype`-derived
  -- one from `groupHomology.indIso` on the LHS, the ambient one from the restricted-duality
  -- bloc on the RHS) to the canonical `Classical.decEq ↥K`.
  rw [groupHomologyIso_inv_decEq_irrel (M := Rep.res K.subtype A) (n := 1)
      (P := (resFunctor K.subtype).mapProjectiveResolution (barResolution k G))
      (i₂ := Classical.decEq ↥K)]
  rw [groupHomologyIso_inv_decEq_irrel (M := Rep.res K.subtype A) (n := 1)
      (P := CFT.ProfiniteCohomology.completeStandardRestrictedPosResolution (k := k) (G := G) K)
      (i₂ := Classical.decEq ↥K)]
  -- Leaf-rewrite `barRes'.inv` into `homologyMap (coinvariantsTensor.map φ) ≫ pos.inv` on the
  -- (still right-associated) goal, then reassociate and cancel the shared trailing `pos.inv`.
  rw [hbarInv]
  simp only [← Category.assoc]
  conv_rhs => rw [Category.assoc]
  -- Cancel the shared trailing `pos.inv` via `refine … .mpr` (not `rw`): unification tolerates
  -- the `barComplex k G` / `(barResolution k G).complex` defeq seam that a `rw` motive would
  -- reject under `instances` transparency (the documented ℤ elaboration wall).
  refine (Iso.cancel_iso_inv_right_assoc _ _ _ _
    (@groupHomologyIso k ↥K _ _ (Classical.decEq ↥K) (Rep.res K.subtype A) 1
      (CFT.ProfiniteCohomology.completeStandardRestrictedPosResolution (k := k) (G := G) K))).mpr ?_
  clear hbarInv hmor hseam2 hcsC hcompare
  -- Step 5 residual (machine-checked lossy reduction, session 14): factor `c` (change of
  -- resolution) has now been discharged and the shared trailing `(groupHomologyIso C 1 pos).inv`
  -- CANCELLED on both sides.  What remains is the pure Hom ↔ tensor-coinvariants generator
  -- duality, over the common positive-part restricted resolution `pos`:
  --   ((homologyMap (csHom (indCoindIso).inv) ≫ csC(Ind C)) ≫
  --      homologyMap (inhomogeneousChainsIso (ind C)).hom 1 ≫
  --        homologyMap (coinvariantsTensorResProjectiveResolutionIso K C barRes).inv 1) ≫
  --     homologyMap ((coinvariantsTensor k ↥K).obj C |>.mapHC _ |>.map
  --       (ProjectiveResolution.lift (𝟙 (trivial k ↥K k)) barRes' pos)) 1
  --   = homologyMap (resCompletionRcyInvG C) (-2) ≫ restrictedOpHomDualityDegNegTwo.hom
  -- i.e. the LHS ind/tensor-coinvariants Shapiro transport (now reshaped onto `pos` via the
  -- change-of-resolution comparison map `coinvariantsTensor.map φ`) equals the RHS restricted
  -- `resCoindYonedaIso` Hom-duality transport.  This is the genuine tensor ↔ Hom duality heart
  -- (child `…-3-1-3-2-2-1` session 5: no strictly-smaller separable lemma; it stays in this
  -- parent), reconciled by `completeStandardTermHomTensorDualityEquiv`
  -- (+ `..._mk_tmul_single`), `coinvariantsTensorIndHom_mk_tmul_indVMk`, and
  -- `resIndAdjunction_homEquiv_apply` (via `resFreeIso` for the `res(free G β) ≅ free K(β×K\G)`
  -- reindex); see task notes, session 14.
  --
  -- Session 6 normalization checkpoint (operator CHECKPOINT-MODE, census-neutral): expose the
  -- RHS chain structure.  `restrictedOpHomDualityDegNegTwo.hom` is an opaque composite of
  -- HOMOLOGY-level isos (`homologyIsoOp`, `csC(C)`, `groupHomologyIso`,
  -- `completeStandardRestrictedComparisonDegOneIso`) that no `homologyπ`/chain descent can see
  -- through.  `restrictedOpHomDualityDegNegTwo_hom_eq_homologyMap_reindex`
  -- (`RestrictedOpHomDualityDegNegTwoPresentation.lean`, C-side-Tate-free) re-presents it as two
  -- explicit `homologyMap`s (degree `-2`) — `completeStdComparisonOpMapRev` and
  -- `(tateComplexStandardHomIso C).inv` — followed by the single genuinely-unavoidable
  -- degree-flip reindex `(tateComplexConnectData C).homologyIsoNeg 1 (-2)` and the trailing
  -- `(groupHomologyIso C 1 pos).hom`.  After this rewrite BOTH sides of the residual are pure
  -- `homologyMap` composites into `H₁((coinvariantsTensor).obj C |>.coinvT pos)` modulo the one
  -- `homologyIsoNeg` degree flip: the goal is now the chain-level Hom ↔ tensor generator
  -- identity in exactly the shape a `homologyπ`/`resFreeIso`-degreewise descent consumes
  -- (see task notes, session 6).
  rw [ProfiniteCohomology.restrictedOpHomDualityDegNegTwo_hom_eq_homologyMap_reindex]
  -- Session 9 normalization checkpoint (operator CHECKPOINT-MODE, census-neutral): instead of
  -- S7's Ind-side `csC(Ind C)` unfold, apply the `csC` COEFFICIENT NATURALITY lever
  -- `completeStandardHomComplexIsoGroupHomology_naturality` at `f := (indCoindIso C).inv`.  This
  -- rewrites the LHS lead `homologyMap (csHom (indCoindIso C).inv) (-2) ⪰ csC(Ind C).hom` into
  -- `csC(Coind C).hom ⪰ groupHomology.map (id) (indCoindIso C).inv 1`, i.e. it moves the
  -- coefficient change from the Hom-complex level DOWN to the group-homology CHAINS level at the
  -- SAME degree (1) where the generator match must happen, exposing the explicit degree-1 chains
  -- handle `groupHomology.map (id) (indCoindIso C).inv 1` that the description's named generator
  -- lemmas (`resIndAdjunction_homEquiv_apply`, `coinvariantsTensorIndHom_mk_tmul_indVMk`) live at.
  -- This is the S1 lever COMBINED with the S6 RHS normalization (untried across S1-S8: S1 applied
  -- the lever pre-S6 and reverted it; here the RHS is already in explicit
  -- homologyMap+homologyIsoNeg form, so the two sides now meet at the chains level).  It is
  -- FENCE-CLEAN: it invokes only the plain functorial naturality of `csC`, NOT the forbidden
  -- `homologyCoindIso_eq_*` Shapiro decomposition, and it fires at DEFAULT heartbeats (no whnf
  -- storm).  `csC(Coind C)` is on the Coind side, which the FENCE allows to unfold in the
  -- remaining step (see task notes, session 9).
  rw [← Category.assoc, ← Category.assoc,
      completeStandardHomComplexIsoGroupHomology_naturality
        (Rep.indCoindIso (Rep.res K.subtype A)).inv]
  -- Session 11 checkpoint (operator CHECKPOINT-MODE, census-neutral): execute the S8/S9 plan
  -- step (2) LHS peel in ONE syntactic rewrite.  The LHS head is now `csC(Coind C).hom`; the
  -- generic, sorry-free `completeStandardHomComplexIsoGroupHomology_hom_eq_chains` (proved above,
  -- via the new negative-degree ConnectData reindex handle
  -- `tateComplexStandardHomIso_hom_homologyMap_reindex_neg` +
  -- `CochainComplex.ConnectData.homologyMap_map_of_eq_neg_succ`) re-presents that head DIRECTLY as
  --   `csHomComplexHomologyIsoNeg (Coind C) 1 (-2) ≫
  --      homologyMap (inhomogeneousChainsDualHomIso (Coind C)).inv 1`,
  -- i.e. it PEELS the giant `homologyIsoNeg (tate Coind C)` /
  -- `homologyMap (tateStdHom Coind C).inv`
  -- Tate factors and lands the LHS head entirely at Hom-complex homology plus a genuine degree-`1`
  -- group-homology CHAINS map (recall `(inhomogeneousChains (Coind C)).homology 1 =
  -- groupHomology (Coind C) 1`, matching the domain of the following `groupHomology.map (id)
  -- (indCoindIso C).inv 1`).  So the whole LHS now lives at the degree-`1` group-homology chains
  -- level the generator match requires — strictly better than the session-10 homologyIsoNeg
  -- reshape.
  -- FENCE-CLEAN: `csC(Coind C)` is Coind-side (unfold-allowed); the `C`-side Tate iso stays folded.
  -- The peel lemma is generic (no giant object), so it carries no whnf cost and fires at DEFAULT
  -- heartbeats by a single syntactic `rw` (ELABORATION.md technique 1 — cost quarantined
  -- generically).
  --
  -- NEXT WORKER: mirror this peel on the RHS.  The RHS deg-`(-2)` prefix
  -- `homologyMap (resCompletionRcyInvG C) (-2) ≫ homologyMap (…completeStdComparisonOpMapRev) (-2)
  --  ≫ homologyMap (tateStdHom C).inv (-2) ≫ homologyIsoNeg C 1 (-2)` must be brought to the same
  -- degree-`1` group-homology chains form (fold the first two Hom-complex factors into a single
  -- ConnectData `fL`, or route `csC C`-freely through `resCompletionRcyInvG_f`), after which BOTH
  -- sides are degree-`1` group-homology chains equalities discharged by the generator match
  -- (`coinvariantsTensorIndHom_mk_tmul_indVMk` ↔ `resCompletionRcyInvG_f`/`resCoindHomEquiv`
  -- intertwined by `resIndAdjunction_homEquiv_apply`, with `resFreeIso` the reindex).  The C-side
  -- Tate iso stays folded (FENCE).
  rw [completeStandardHomComplexIsoGroupHomology_hom_eq_chains]
  -- Session 12 checkpoint (operator CHECKPOINT-MODE, census-neutral): execute the S11 next-worker
  -- step (1) RHS peel in ONE syntactic rewrite, mirroring the LHS peel just performed.  The RHS
  -- now carries the C-side-Tate-*free* leg `homologyMap (tateComplexStandardHomIso C).inv (-2) ≫
  -- (tateComplexConnectData C).homologyIsoNeg 1 (-2)` (introduced by
  -- `restrictedOpHomDualityDegNegTwo_hom_eq_homologyMap_reindex`, NOT `csC C`); the generic,
  -- sorry-free `tateStdHomInv_homologyIsoNeg_eq_chains` (proved above directly from the negative
  -- ConnectData reindex, so FENCE-clean) re-presents that leg as
  --   `csHomComplexHomologyIsoNeg C 1 (-2) ≫ homologyMap (inhomogChainsDualHomIso C).inv 1`,
  -- the SAME degree-`1` group-homology chains shape the LHS reached.  After this rewrite BOTH
  -- sides of the residual are `csHomComplexHomologyIsoNeg _ ≫ (degree-1 group-homology chains)`
  -- composites: LHS over `Coind C`, RHS over `C`.  The genuine remaining heart is now the
  -- degree-`1` group-homology CHAINS generator match (`coinvariantsTensorIndHom_mk_tmul_indVMk`
  -- ↔ `resCompletionRcyInvG_f`/`resCoindHomEquiv` intertwined by `resIndAdjunction_homEquiv_apply`
  -- (with `resFreeIso` the res(free G β) ≅ free K(β×K\G) reindex).  FENCE-clean: the `C`-side Tate
  -- iso is never unfolded via a Shapiro/`homologyCoindIso` route (the peel is a pure ConnectData
  -- reindex).
  rw [tateStdHomInv_homologyIsoNeg_eq_chains]
  -- Session 15 checkpoint (operator CHECKPOINT-MODE, census-neutral): re-cancel the
  -- change-of-resolution factor `c` (`pos ← barRes'`).  The S6 unfold of
  -- `restrictedOpHomDualityDegNegTwo.hom` re-introduced a trailing
  -- `(groupHomologyIso C 1 pos).hom` on the RHS (regressing the Step-4 cancellation), while the
  -- LHS still ends in the comparison map
  -- `homologyMap (coinvariantsTensor.map (lift barRes' pos)) 1`.
  -- The sorry-free, resolution-independence lemma `groupHomologyIso_comparison_eq_homologyMap`
  -- (GroupHomologyIsoComparison.lean, = `torIso`/`isoLeftDerivedObj` naturality for `𝟙`) states
  --   `(groupHomologyIso C 1 barRes').inv ≫ (groupHomologyIso C 1 pos).hom
  --      = homologyMap (coinvariantsTensor.map (lift barRes' pos)) 1`,
  -- so `rw [← …]` re-presents the LHS trailing comparison map as
  -- `(groupHomologyIso C 1 barRes').inv ≫ (groupHomologyIso C 1 pos).hom`; the shared trailing
  -- iso `(groupHomologyIso C 1 pos).hom` then cancels on both sides (`Iso.cancel_iso_hom_right`,
  -- an iso is mono).  This DISCHARGES factor `c` (the `pos` change of resolution) and lands the
  -- whole residual over the BAR resolution `barRes'` at `groupHomology C 1` — the resolution the
  -- Mathlib generator lemmas (`coinvariantsTensorIndHom_mk_tmul_indVMk`, `Induced.lean`;
  -- `resIndAdjunction_homEquiv_apply`, `FiniteIndex.lean`) live over.  So `pos` and the
  -- `coinvariantsTensor.map (lift … pos)` reindex are gone from the remaining obligation, matching
  -- the description's claimed residual shape ("the shared `groupHomologyIso` change-of-resolution
  -- factor already cancelled").  FENCE-clean: `groupHomologyIso_comparison_eq_homologyMap` never
  -- touches `csC(C)`.
  rw [← groupHomologyIso_comparison_eq_homologyMap (Rep.res K.subtype A)
      ((resFunctor K.subtype).mapProjectiveResolution (barResolution k G))
      (CFT.ProfiniteCohomology.completeStandardRestrictedPosResolution (k := k) (G := G) K)
      (ProjectiveResolution.lift (𝟙 (Rep.trivial k ↥K k))
        ((resFunctor K.subtype).mapProjectiveResolution (barResolution k G))
        (CFT.ProfiniteCohomology.completeStandardRestrictedPosResolution (k := k) (G := G) K))
      hcomm 1]
  simp only [← Category.assoc]
  refine (Iso.cancel_iso_hom_right _ _
    (@groupHomologyIso k ↥K _ _ _ (Rep.res K.subtype A) 1
      (CFT.ProfiniteCohomology.completeStandardRestrictedPosResolution (k := k) (G := G) K))).mpr ?_
  -- Remaining obligation (over `barRes'`, at `groupHomology C 1`; NEXT WORKER, the genuine heart):
  --   csHomIsoNeg(Coind C).hom ≫ chainsDual(Coind C).inv 1
  --     ≫ groupHomology.map (id) indCoindIso.inv 1
  --     ≫ homologyMap (inhomogeneousChainsIso (Ind C)).hom 1
  --     ≫ homologyMap (coinvariantsTensorResProjectiveResolutionIso K C barRes).inv 1
  --     ≫ (groupHomologyIso C 1 barRes').inv
  --   = homologyMap (resCompletionRcyInvG C) (-2)
  --     ≫ homologyMap (completeStdComparisonOpMapRev) (-2)
  --     ≫ csHomIsoNeg(C).hom ≫ homologyMap (inhomogeneousChainsDualHomIso C).inv 1
  -- i.e. the pure degree-1 group-homology CHAINS Shapiro (LHS, `indIso`/tensor over `barRes'`) ↔
  -- coind Hom-duality (RHS, `resCoindYoneda`/`crossResolutionBridge`) generator match, matched by
  -- `coinvariantsTensorIndHom_mk_tmul_indVMk` ↔ `resCompletionRcyInvG_f`/`resCoindHomEquiv`
  -- intertwined by `resIndAdjunction_homEquiv_apply`, with `resFreeIso` the res(free G β) ≅
  -- free K(β×K\G) reindex.  FENCE: `csC(C)` stays folded.
  -- Session 16 (machine-checked LOSSY reduction, operator CHECKPOINT-MODE): collapse the RHS
  -- degree-`(-2)` Tate square onto the degree-`1` negative leg `crossConnectFK` of the landed
  -- cross-group `ConnectData.map` (`CompleteStandardHomCrossConnectData.lean`) via Mathlib's
  -- `CochainComplex.ConnectData.homologyMap_map_of_eq_neg_succ`, then cancel the now-shared
  -- leading `csHomComplexHomologyIsoNeg (Coind C)` iso.  This discharges the ENTIRE
  -- Tate/`ConnectData`/degree-flip scaffolding (the crossResolutionBridge fold, the
  -- `homologyMap_map_of_eq_neg_succ` collapse, and the reindex-iso cancellations) machine-checked,
  -- leaving ONLY the pure degree-`1` group-homology CHAINS generator duality (child
  -- `p15-degree-one-anchor-1-4-1-4-1`).  FENCE-clean: `csC(C)` never unfolded.
  have hm : (-2 : ℤ) = -(1 + 1 : ℕ) := by norm_num
  -- (i) fold the RHS lead `resCompletionRcyInvG ≫ (… completeStdComparisonOpMapRev)` into the
  -- single cross-resolution bridge transport.
  rw [← homologyMap_crossResolutionBridge (Rep.res K.subtype A) (-2)]
  -- (ii) the ConnectData collapse + reindex-cancellation bridge identity (extracted, budget-
  -- quarantined above): the deg-`(-2)` cross-resolution bridge post-composed with the target
  -- degree-flip reindex equals the source degree-flip reindex pre-composed with the degree-`1`
  -- negative leg `crossConnectFK`.
  -- (iii) rewrite the RHS with the bridge identity, reassociate, and cancel the shared leading iso.
  rw [crossResolutionBridge_homologyIsoNeg_bridge A K hm]
  simp only [Category.assoc]
  refine (Iso.cancel_iso_hom_left
    (csHomComplexHomologyIsoNeg (Rep.coind K.subtype (Rep.res K.subtype A)) 1 (-2) hm) _ _).mpr ?_
  -- Residual (child `p15-degree-one-anchor-1-4-1-4-1`): the pure degree-`1` group-homology CHAINS
  -- generator duality over the bar/positive-part restricted resolution.  Both sides now map
  -- `H₁(dualStandardComplexHomComplex (Coind C)) → groupHomology C 1`; the Tate degree-flip,
  -- `ConnectData` collapse and reindex isos are all discharged above.  The remaining content is
  -- the generator match `coinvariantsTensorIndHom_mk_tmul_indVMk` ↔
  -- `resCompletionRcyInvG_f`/`resCoindHomEquiv` intertwined by `resIndAdjunction_homEquiv_apply`,
  -- reindexed by `resFreeIso`.  FENCE: `csC(C)` stays folded.
  --
  -- Session 2 (route (A) executed + a precise negative on wiring it in-file).  The three LHS
  -- trailing Shapiro `indIso` homology factors (`inhomogeneousChainsIso` ≫
  -- `coinvariantsTensorResProjectiveResolutionIso.inv` ≫ `groupHomologyIso …).inv`) DO fold to the
  -- single `(groupHomology.indIso K C 1).hom`: proved GENERICALLY and sorry-free as
  -- `CFT.Foundations.indIso_hom_eq_homologyMap_chainsTensor_factors`
  -- (`CFT/Foundations/ShapiroIndIsoFold.lean`), whose closing `exact (Category.assoc _ _ _).symm`
  -- reconciles the `barComplex`/`barResolution.complex` presentation seam by `isDefEq` in a clean
  -- context (≤800000 hb, ~3s).  BLOCKER (this session): applying that lemma HERE via `rw`/`conv rw`
  -- (motive focused on the block) `whnf`-times-out at 800000 hb.  Diagnosis: the file's
  -- local `Fintype.ofFinite` instances (`instFintypeGIntertwiner`/`instFintypeKIntertwiner`)
  -- drive a divergent
  -- reduction on the giant coinvariants object when `rw` reconciles the block's boundary defeq
  -- (`homology (inhomogeneousChains (ind C))` ↔ `groupHomology (ind C)` domain, and the internal
  -- `barComplex`/`barResolution.complex` seam) — ELABORATION.md anti-pattern C.  So the fold is
  -- correct and reusable but cannot be wired in under the ambient `Fintype.ofFinite` instance.
  -- NEXT WORKER: either (i) scope the local `Fintype.ofFinite` off the residual's tail (e.g. move
  -- the tail into a `Fintype.ofFinite`-free helper that takes the block as an opaque arrow and
  -- consumes `indIso_hom_eq_homologyMap_chainsTensor_factors`), then descend to the degree-1
  -- CHAINS generator match; or (ii) do the whole generator match at chains/cycles level
  -- (ELABORATION.md technique 7) without ever folding to `indIso` (`homologyCoindIso` is downstream
  -- — anti-pattern D — so `indIso` is not further reducible here anyway).  The generator match uses
  -- `coinvariantsTensorIndHom_mk_tmul_indVMk` ↔ `resCompletionRcyInvG_f`/`resCoindHomEquiv`
  -- intertwined by `resIndAdjunction_homEquiv_apply`, reindexed by `resFreeIso`.  FENCE: `csC(C)`
  -- stays folded.
  -- Session 4 (route (B), operator CHECKPOINT-MODE): the homology-level fold route (A/A') is a
  -- proven dead end (S1-S3 ledger: the Shapiro `indIso` fold is math-valid but un-appliable under
  -- the ambient `Fintype.ofFinite` -- giant-`coinvariantsTensorObj` `whnf` wall).  Route (B) is the
  -- degree-`1` group-homology CHAINS generator match (ELABORATION.md technique 7: descend from
  -- homology to cycles, where the giant-object instance mismatches dissolve).  KEY NEW FACT this
  -- session: at degree `1` the descent is elaboration-PAYABLE (the wall that killed the fold at the
  -- Tate H(-2) level does NOT recur here).  Machine-checked normalization (green, <=800000 hb):
  --   (1) `cancel_epi (homologyπ (dualStandardComplexHomComplex (Coind C)) 1)` -- `homologyπ` is
  --       epi, so it suffices to prove the equality precomposed with it; this pins the shared
  --       source cycles object `cycles (dualStandardComplexHomComplex (Coind C)) 1` and elaborates
  --       WITHOUT exploding the giant coind Hom object (the S1-S3 wall does NOT recur at deg 1).
  --   (2) `homologyπ_naturality`(`_assoc`) pushes `homologyπ` rightward through every `homologyMap`
  --       / `groupHomology.map` (= `homologyMap (groupHomology.chainsMap ..)`) on both sides,
  --       turning them into `cyclesMap`s.  This exposes the CYCLE-LEVEL content.
  -- REMAINING LEAF (the genuine ~8h generator transcription the parent ledger bottoms on; both
  -- sides are now maps `cycles (dualStandardComplexHomComplex (Coind C)) 1 ⟶ groupHomology C 1`):
  --   cyclesMap (chainsDualHomIso (Coind C)).inv 1
  --     ≫ cyclesMap (groupHomology.chainsMap (id) indCoindIso.inv) 1
  --     ≫ cyclesMap (inhomogeneousChainsIso (Ind C)).hom 1
  --     ≫ cyclesMap (coinvariantsTensorResProjectiveResolutionIso K C barRes).inv 1
  --     ≫ homologyπ (coinvariantsTensorObj C (resFunctor barRes).complex) 1
  --     ≫ (groupHomologyIso C 1 (resFunctor barRes)).inv
  --   = cyclesMap (crossConnectFK A K) 1
  --     ≫ cyclesMap (chainsDualHomIso C).inv 1
  --     ≫ homologyπ (inhomogeneousChains C) 1
  -- The RHS lands directly at `homologyπ (inhomogeneousChains C) 1`
  -- (= `groupHomology C 1`); the LHS
  -- routes through the tensor-coinvariants Shapiro complex + `groupHomologyIso.inv` change-of-
  -- resolution.  NEXT: (i) reconcile the LHS `homologyπ (coinvariantsTensorObj ..) ≫
  -- groupHomologyIso.inv` with `homologyπ (inhomogeneousChains C)` (a
  -- `groupHomologyIso`/`homologyπ`
  -- naturality), then (ii) match the two `cyclesMap` composites on GENERATORS via
  -- `coinvariantsTensorIndHom_mk_tmul_indVMk` ↔ `resCompletionRcyInvG_f`/`resCoindHomEquiv`
  -- intertwined by `resIndAdjunction_homEquiv_apply`, reindexed by `resFreeIso`.  FENCE: `csC(C)`
  -- stays folded; descend only to `cyclesMap`/element level, never re-fold to `indIso`.
  refine (cancel_epi (HomologicalComplex.homologyπ
    (dualStandardComplexHomComplex (Rep.coind K.subtype (Rep.res K.subtype A))) 1)).1 ?_
  -- Session 5 (route (B), step (i), operator CHECKPOINT-MODE): descend the derived change-of-
  -- resolution iso `(groupHomologyIso C 1 P).inv` to the chains level.  By the generic sorry-free
  -- `groupHomologyIso_inv_eq`
  -- (`CFT/Foundations/GroupHomologyIsoChangeOfResolution.lean`), it equals
  -- `homologyMap (φ_c) 1 ≫ homologyMap (inhomogeneousChainsIso C).inv 1`, where `φ_c` is the
  -- coinvariants-tensor image of the projective-resolution comparison chain map
  -- `resolutionToBar P : P.complex ⟶ (barResolution k K).complex` (the two `torIso =
  -- isoLeftDerivedObj` derived factors collapsed via `isoLeftDerivedObj_inv_naturality` at `𝟙`).
  -- Both are honest `homologyMap`s, so the ambient `homologyπ_naturality` sweep then pushes the
  -- source `homologyπ` all the way through to the shared `homologyπ (inhomogeneousChains C) 1`,
  -- leaving the residual a PURE `cyclesMap` composite generator match (step (ii)).
  -- Session 7 (route (B), step (ii), operator CHECKPOINT-MODE): descend the residual from the
  -- homology level all the way to the degree-`1` chain-MODULE level, machine-checked and green,
  -- WITHOUT hitting the giant-coinvariants-object `whnf` wall (it does NOT recur at degree 1 over
  -- the bar resolution — decisive new fact, confirmed by a full green elaboration of every step
  -- below).  This is the route the ledger names ("descend `cyclesMap`/`iCycles` ext to elements"),
  -- executed as far as it goes without the generator formulas:
  --   (a) both sides end at the SHARED `homologyπ (inhomogeneousChains C) 1`, so left-associating
  --       (`← Category.assoc`) and `congrArg (· ≫ homologyπ ..)` PEELS the shared `homologyπ`,
  --       reducing the homology-level goal to a PURE `cyclesMap` composite equality
  --       `cycles (csHom (Coind C)) 1 ⟶ cycles (inhomogeneousChains C) 1`;
  --   (b) `← cyclesMap_comp` FUSES each side into a single `cyclesMap φ_L 1 = cyclesMap φ_R 1`
  --       (φ_L the ind/tensor-coinvariants Shapiro-transport chain map, φ_R the `crossConnectFK`
  --       duality-transport chain map, both `csHom (Coind C) ⟶ inhomogeneousChains C`);
  --   (c) `iCycles` is a MONO, so `cancel_mono (iCycles ..)` + `cyclesMap_i` turns
  --       `cyclesMap φ 1 ≫ iCycles` into `iCycles ≫ φ.f 1`, descending to the degree-`1`
  --       COMPONENT maps precomposed with the cycle inclusion;
  --   (d) `comp_f` expands each fused `φ.f 1` into its per-factor `.f 1` components.
  -- REMAINING LEAF (the genuine ~8h generator transcription — now on the cleanest possible
  -- substrate, a bare degree-`1` `LinearMap` composite, all categorical/derived scaffolding gone):
  --   iCycles (csHom (Coind C)) 1
  --     ≫ (chainsDualHomIso (Coind C)).inv.f 1 ≫ (chainsMap (id) indCoindIso.inv).f 1
  --        ≫ (inhomogeneousChainsIso (Ind C)).hom.f 1
  --        ≫ (coinvariantsTensorResProjectiveResolutionIso K C barRes).inv.f 1
  --        ≫ ((coinvariantsTensor k K).obj C).mapHomologicalComplex _
  --             |>.map (resolutionToBar P) |>.f 1
  --        ≫ (inhomogeneousChainsIso C).inv.f 1
  --   = iCycles (csHom (Coind C)) 1 ≫ (crossConnectFK A K).f 1 ≫ (chainsDualHomIso C).inv.f 1
  -- NEXT: `ModuleCat.hom_ext`/`LinearMap.ext` to an element `x : cycles (csHom (Coind C)) 1`, then
  -- match on generators via `coinvariantsTensorIndHom_mk_tmul_indVMk` ↔
  -- `resCompletionRcyInvG_f`/`resCoindHomEquiv` intertwined by `resIndAdjunction_homEquiv_apply`,
  -- reindexed by `resFreeIso`.  FENCE (inherited): stay at chain-module level; do NOT re-fold to
  -- `indIso`; pay any coinvariants `whnf` ONCE at ≤800000 hb under the active `backward.*` options.
  rw [groupHomologyIso_inv_eq (Rep.res K.subtype A) 1
    ((resFunctor K.subtype).mapProjectiveResolution (barResolution k G))]
  simp only [HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.homologyπ_naturality]
  simp only [← Category.assoc]
  -- Session 15 (route CORRECTION per notes S14; operator CHECKPOINT-MODE): back OUT the
  -- over-strengthened S7 target-peel and the S8–S13 element descent that stood on it.
  -- DEFECT (S14, decisive structural negative): `homologyπ` is EPI, not MONO, so the S7
  -- `refine congrArg (· ≫ homologyπ …) ?_` RIGHT-composition peel `a ≫ π = b ≫ π ⤳ a = b`
  -- STRENGTHENED the true homology-class identity into a generally-FALSE cycles-map equality.
  -- The subsequent `cancel_mono (iCycles ..)` + `cyclesMap_i` + `comp_f` (S7 tail) and the
  -- S8–S13 read-offs then descended to the chain-MODULE leaf
  --   `iCycles (csHom (Coind C)) 1 ≫ φ_L.f 1 = iCycles (csHom (Coind C)) 1 ≫ φ_R.f 1`,
  -- which pins the choice-based resolution-lift `(resolutionToBar P).f 1` on cycles.  That is
  -- unprovable from `ProjectiveResolution.lift`'s spec: homotopic lifts agree on a cycle only
  -- MODULO a boundary (`f z - g z = d (h z)` for `dz = 0`), so `iCycles ≫ φ.f 1` is NOT
  -- choice-independent — one side varies across admissible `factorThru` choices while the
  -- explicit `crossConnectFK` transport `φ_R` is fixed (the `Classical.choose`/non-canonical-
  -- lift refutation probe).  The equality holds only as CLASSES, never as CYCLES.
  --
  -- CORRECTED SUBSTRATE: fuse the `cyclesMap` chain (functoriality, VALID) and STOP at the
  -- HOMOLOGY-level residual, keeping the trailing shared `homologyπ` in place (do NOT peel it):
  --   `cyclesMap φ_L 1 ≫ homologyπ (inhomogeneousChains C) 1
  --      = cyclesMap φ_R 1 ≫ homologyπ (inhomogeneousChains C) 1`
  -- (equivalently, via `homologyπ_naturality` in reverse + `cancel_epi (homologyπ (csHom
  -- (Coind C)) 1)`, the honest homology-map equality `homologyMap φ_L 1 = homologyMap φ_R 1`).
  -- Here φ_L is the ind/tensor-coinvariants Shapiro-transport chain map (the resolution-lift
  -- lives INSIDE `homologyMap`/`groupHomologyIso`, where homology-well-definedness — homotopic
  -- lifts induce equal homology maps, `ProjectiveResolution.liftHomotopy` — quotients out the
  -- `factorThru` ambiguity), and φ_R the `crossConnectFK` coind-Hom-duality transport.
  -- NEXT WORKER: discharge this at HOMOLOGY level (never a chain-level `.f 1` read-off of the
  -- lift) via `Rep.resIndAdjunction_homEquiv_apply` (`homEquiv f = resCoindHomEquiv f ≫
  -- indCoindIso.inv`, unit/counit both `rfl`; FiniteIndex.lean:219-220), matching
  -- `Rep.coinvariantsTensorIndHom_mk_tmul_indVMk` (Induced.lean:205) ↔ `resCompletionRcyInvG_f`/
  -- `Rep.resCoindHomEquiv` (CompleteResolutionTateBridgeCoind.lean:68), reindexed by
  -- `CFT.Foundations.resFreeIso` (RestrictedFree.lean:181, readoff :191-192).  Only the CLOSED-
  -- FORM (non-lift) legs — `crossConnectCochainMap`/`crossResolutionBridge`, `dualHomChainsXIso`,
  -- `coinvariantsTensorIndHom` — get generator-level treatment; the lift factor never does.
  -- The reusable read-off lemmas landed S5,S9–S13 (`groupHomologyIso_inv_eq`,
  -- `crossConnectFK_f_one`, `inhomogeneousChainsDualHomIso_inv_f`,
  -- `coinvariantsTensorResProjectiveResolutionIso_inv_f_one`, `inhomogeneousChainsIso_{inv,hom}_f`)
  -- remain available for the closed-form legs.  FENCE (inherited): `csC(C)` stays folded; do NOT
  -- re-fold to `indIso` (routes A/A' dead, S3); do NOT re-peel the trailing `homologyπ`.
  simp only [← HomologicalComplex.cyclesMap_comp]
  -- Session 16 (route CONTINUE per S15; operator CHECKPOINT-MODE): move the residual off the
  -- `cyclesMap ⪰ homologyπ` form onto the honest HOMOLOGY-MAP substrate S15 named, where the
  -- resolution-lift `resolutionToBar` inside `φ_L` becomes CHOICE-INDEPENDENT (homotopic lifts
  -- induce equal homology maps).  `← homologyπ_naturality` on each side rewrites
  -- `cyclesMap φ 1 ⪰ homologyπ (inhomog. C) 1` to `homologyπ X 1 ⪰ homologyMap φ 1`
  -- (`X = dualStandardComplexHomComplex (Coind C)`, the shared source); `homologyπ X 1` is EPI
  -- (this LEFT-cancellation is a genuine iff, unlike the S7 defect which peeled the shared
  -- TARGET `homologyπ` off the RIGHT — that direction needs MONO, which `homologyπ` is not).
  rw [← HomologicalComplex.homologyπ_naturality,
      ← HomologicalComplex.homologyπ_naturality]
  refine (cancel_epi (HomologicalComplex.homologyπ
    (dualStandardComplexHomComplex (Rep.coind K.subtype (Rep.res K.subtype A))) 1)).2 ?_
  -- Residual now on the S15 substrate: `homologyMap φ_L 1 = homologyMap φ_R 1`, where
  --   φ_L = (inhomogeneousChainsDualHomIso (Coind C)).inv ⪰ chainsMap (id) indCoindIso.inv
  --          ⪰ (inhomogeneousChainsIso (Ind C)).hom
  --          ⪰ (coinvariantsTensorResProjectiveResolutionIso K C barRes).inv
  --          ⪰ ((coinvariantsTensor k K).obj C).mapHomologicalComplex _ |>.map (resToBar P)
  --          ⪰ (inhomogeneousChainsIso C).inv        (ind/tensor-coinvariants Shapiro transport)
  --   φ_R = crossConnectFK A K ⪰ (inhomogeneousChainsDualHomIso C).inv   (coind Hom-duality)
  -- both `dualStandardComplexHomComplex (Coind C) ⟶ inhomogeneousChains C`.  The lift factor
  -- `resolutionToBar P` sits INSIDE `homologyMap`, so it is handled by homology-well-definedness
  -- (never a chain-level `.f 1` read-off — the S14 refutation forbids that).  NEXT WORKER:
  -- discharge via `Rep.resIndAdjunction_homEquiv_apply` (`homEquiv f = resCoindHomEquiv f ⪰
  -- indCoindIso.inv`, unit/counit both `rfl`; FiniteIndex.lean:219-220), matching
  -- `Rep.coinvariantsTensorIndHom_mk_tmul_indVMk` (Induced.lean:205) ↔ `resCompletionRcyInvG_f`/
  -- `Rep.resCoindHomEquiv` (CompleteResolutionTateBridgeCoind.lean:68), reindexed by
  -- `CFT.Foundations.resFreeIso` (RestrictedFree.lean:181, readoff :191-192).
  -- Session 21 (post-bump; operator CHECKPOINT-MODE): quotient the non-canonical resolution
  -- lift OUT of the residual by homology-well-definedness.  Any chain map
  -- `ℓ : P.complex ⟶ (barResolution k K).complex` lifting the identity is chain-homotopic to
  -- `resolutionToBar P` (`ProjectiveResolution.liftHomotopy`), so `F.map ℓ` and
  -- `F.map (resolutionToBar P)` induce the SAME homology map (`homologyMap_map_resolutionToBar_eq`,
  -- `GroupHomologyIsoChangeOfResolution.lean`; `Functor.mapHomotopy` + `Homotopy.homologyMap_eq`).
  -- NB this is NOT the S18 dead end: S18 sought a homotopy `φ_L ≃ φ_R` over the shared source
  -- `dualStandardComplexHomComplex (Coind C)` (not a projective resolution; over-strengthening).
  -- Here the homotopy lives between two comparisons `P.complex ⟶ bar_K` of projective resolutions
  -- of the trivial `K`-module, where `liftHomotopy` applies and equality-on-homology is EXACTLY
  -- what it yields.  The residual therefore reduces to the CLOSED-FORM (lift-free) obligation:
  -- exhibit an explicit comparison `ℓ` lifting the identity whose coefficient image `F.map ℓ`,
  -- conjugated by the closed-form transports `α` (ind/tensor Shapiro side, 4 iso factors) and
  -- `β = (inhomogeneousChainsIso C).inv`, equals `φ_R = crossConnectFK ≫ (chainsDualHomIso C).inv`
  -- as CHAIN MAPS.  Mathematically `ℓ` is the `k`-dual of the negative half of the explicit
  -- complete-standard comparison `g : cs_K → res cs_G` reindexed through the standard/bar
  -- diagonal isos; existence is forced by naturality of `α⁻¹ ≫ φ_R ≫ β⁻¹` in `C : Rep k K`
  -- (Yoneda on `(free_K S ⊗ -)_K ≅ Hom_K(free_K S ^∨, -)`), and the degree-`0` normalization
  -- (`ℓ ≫ π = π`) is the degree-`0` Shapiro compatibility `(Coind C)_G ≅ C_K ≅ (Ind C)_G`.
  -- The generator transcription (`coinvariantsTensorIndHom_mk_tmul_indVMk` ↔
  -- `resCompletionRcyInvG_f`/`resCoindHomEquiv` via `resIndAdjunction_homEquiv_apply`, reindexed
  -- by `resFreeIso`) now targets a degreewise identity between closed-form maps, checkable by
  -- `hom_ext` + generator `ext` in every degree, never touching `ProjectiveResolution.lift`.
  obtain ⟨ℓ, hℓ, hφ⟩ : ∃ ℓ : ((resFunctor K.subtype).mapProjectiveResolution
        (barResolution k G)).complex ⟶ (barResolution k ↥K).complex,
      ℓ ≫ (barResolution k ↥K).π
          = ((resFunctor K.subtype).mapProjectiveResolution (barResolution k G)).π ∧
      crossConnectFK A K ≫ (inhomogeneousChainsDualHomIso (Rep.res K.subtype A)).inv
        = (((((inhomogeneousChainsDualHomIso (coind K.subtype (Rep.res K.subtype A))).inv ≫
                groupHomology.chainsMap (MonoidHom.id G) (Rep.res K.subtype A).indCoindIso.inv) ≫
              (groupHomology.inhomogeneousChainsIso
                  (Rep.ind K.subtype (Rep.res K.subtype A))).hom) ≫
            (groupHomology.coinvariantsTensorResProjectiveResolutionIso K (Rep.res K.subtype A)
                (barResolution k G)).inv) ≫
          (((coinvariantsTensor k ↥K).obj (Rep.res K.subtype A)).mapHomologicalComplex
            (ComplexShape.down ℕ)).map ℓ) ≫
        (groupHomology.inhomogeneousChainsIso (Rep.res K.subtype A)).inv := by
    -- Session 24 (operator CHECKPOINT-MODE): the comparison `ℓ` is now EXPLICIT.  It is the
    -- degreewise `k`-linear transpose of the negative half of the complete-standard comparison
    -- `g = barCmpLift K` (`resBarToBar K`, `ResBarComparisonTranspose.lean`, route step (1)),
    -- and it lifts the identity (`resBarToBar_comp_π`, `ResBarComparisonLift.lean`, route
    -- step (2): the dual of the coaugmentation square `barCmpNegOne_coaug_square`).  Only the
    -- closed-form chain-map identity (route step (3b) + assembly via
    -- `freeTensorHomDuality_naturality` and `kLinearDualFunctor_map_resBarToBarComponent`) remains.
    refine ⟨resBarToBar K, resBarToBar_comp_π K, ?_⟩
    -- Chain-map equality is degreewise (`HomologicalComplex.hom_ext` is an iff — this is NOT the
    -- S14 defect, which peeled an epi off the right at the homology level).  Descend to degree
    -- `n` and read off every closed-form component (`crossConnectFK_f`,
    -- `inhomogeneousChainsDualHomIso_inv_f`, `inhomogeneousChainsIso_{inv,hom}_f`,
    -- `coinvariantsTensorResProjectiveResolutionIso_inv_f`).  REMAINING LEAF (degree `n`,
    -- byte-verified via `trace_state`, S24):
    --   (crossConnectCochainMap A K).f (Int.negSucc n) ≫ (dualHomChainsXIso C n).hom
    --     = (dualHomChainsXIso (coind C) n).hom
    --       ≫ (chainsMap (MonoidHom.id G) C.indCoindIso.inv).f n
    --       ≫ ((ind C).coinvariantsTensorFreeLEquiv (Fin n → G)).toModuleIso.inv
    --       ≫ coinvariantsTensorIndHom K.subtype C ((barResolution k G).complex.X n)
    --       ≫ ((coinvariantsTensor k K).obj C).map (resBarToBarComponent K n)
    --       ≫ (C.coinvariantsTensorFreeLEquiv (Fin n → K)).toModuleIso.hom
    -- (all closed-form; `g` enters only through `resBarToBarComponent`, whose dual is
    -- `resBarDualComparison` by `kLinearDualFunctor_map_resBarToBarComponent`).
    -- Session 27: that leaf is `coindHomDualityLeaf` (`CoindHomDualityLeafAssembly.lean`):
    -- both Tate dualities opened through the finite free tensor–Hom duality, the transposed
    -- comparison pushed through it (`freeTensorHomDuality_naturality`), the ind/tensor chain on
    -- `free_G (Fin n → G)` recognised as the coind Hom-duality component
    -- (`coindHomDuality_eq_tensorIndTransport`), and naturality of `resCoindYonedaIso` in the
    -- `G`-module closing both sides onto `rcy ≫ Hom(g_{-(n+1)}, C) ≫ Hom((isoStd⁻¹)^∨, C)`.
    refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, resBarToBar_f,
      crossConnectFK_f, inhomogeneousChainsDualHomIso_inv_f, inhomogeneousChainsIso_inv_f,
      inhomogeneousChainsIso_hom_f, coinvariantsTensorResProjectiveResolutionIso_inv_f]
    exact coindHomDualityLeaf A K n
  rw [hφ]
  simp only [HomologicalComplex.homologyMap_comp]
  rw [homologyMap_map_resolutionToBar_eq _ _ ℓ hℓ]

/- **The ℤ Hom ↔ tensor-coinvariants duality intertwiner (item ii).**

The negative-degree reduction `csC = completeStandardHomComplexIsoGroupHomology`
carries the `Hom`-complex homology to group homology in a way that **intertwines**
the tensor/ind Shapiro transport (`groupHomology.map (id) (indCoindIso).inv 1 ≫
groupHomology.indIso`) with the `resCoindYonedaIso` Hom-duality transport
(`resCompletionRcyInvG` reconciled through the restricted `homologyIsoOp`
comparison).

This is the morphism-level form of the ProfiniteCohomology consumer's
`indCoind_coeff_alignment_pos_deg_one_inner_module` (with `homologyCoindIso`
expanded into its Mathlib definition), so applying it to an element `v` discharges
that consumer's residual.

Proof (machine-checked lossy reduction): the `csC` coefficient naturality lever
`completeStandardHomComplexIsoGroupHomology_naturality` at
`f := (indCoindIso C).inv : Coind C ⟶ Ind C` eliminates factor `a`, leaving the
strictly smaller Hom ↔ tensor duality core `..._residual`.
-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:restr-complete (Lemma 1.19) -/
/- Declared seam (PORT_STANDARD.md §3 rule 2; `dashboard/annotations.json`, `cause:
construction`; per-definition verdicts under `dashboard/definitions/`).  The flag must sit above
the docstring (TechDebt Part I §9 trap 1) and the seam scanner only looks three lines up, so the
long prose of the docstring is kept verbatim in the block comment above it. -/
open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **The ℤ Hom ↔ tensor-coinvariants duality intertwiner (item ii)**; statement, consumers and
proof sketch in the block comment above. -/
theorem completeStandardHomComplexIsoGroupHomology_intertwines_resCoindYoneda :
    (completeStandardHomComplexIsoGroupHomology
          (Rep.coind K.subtype (Rep.res K.subtype A))).hom
        ≫ groupHomology.map (MonoidHom.id G)
            (Rep.indCoindIso (Rep.res K.subtype A)).inv 1
          ≫ (groupHomology.indIso K (Rep.res K.subtype A) 1).hom
      = HomologicalComplex.homologyMap (resCompletionRcyInvG (H := K) (Rep.res K.subtype A)) (-2)
        ≫ (CompleteResolution.homologyIsoOp
              ((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A))
              (completeStandardResolutionRestricted (k := k) K)
              (completeStandardResolution k ↥K) (-2)).hom
          ≫ (completeStandardHomComplexIsoGroupHomology (Rep.res K.subtype A)).hom := by
  rw [← Category.assoc,
      ← completeStandardHomComplexIsoGroupHomology_naturality
        (Rep.indCoindIso (Rep.res K.subtype A)).inv,
      Category.assoc]
  exact completeStandardHomComplexIsoGroupHomology_intertwines_resCoindYoneda_residual A K

end CFT.Foundations
