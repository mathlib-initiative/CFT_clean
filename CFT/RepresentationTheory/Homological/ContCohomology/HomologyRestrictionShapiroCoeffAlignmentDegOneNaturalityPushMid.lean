/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroCoeffAlignmentDegOneNaturalityPush

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroIndIsoBarPresentationDegOne


/-!
# Combined MIDDLE∘OUTER carrier peel for the degree-1 residual (`p15-degree-one-anchor-1-3-2`)

The OUTER carrier peel `barGroupHomologyIso_inv_peel_carrier`
(`HomologyRestrictionShapiroCoeffAlignmentDegOneNaturalityPush.lean`) eliminated the OUTER φ
seam at the parent residual goal `indCoind_coeff_alignment_pos_deg_one_inner_module`, leaving the
MIDDLE bar map `inhomogeneousChainsIso (ind C) ≫ coinvariantsTensorResProjectiveResolutionIso.inv`
as the sole residual wall (see `p15-degree-one-anchor-1-3-2` `notes:` session 1).  A standalone
MIDDLE carrier companion
`indIso.hom = homologyMap (midMap A K) 1 ≫ (groupHomologyIso C 1 barRes').inv`
CANNOT be proved by the OUTER technique — its trailing `barRes'` factor carries the res-of-trivial
seam, and any route reduces to a giant-object `isDefEq` reconciling `homologyMap (midMap A K) 1`
(carrier) against the `indIso` literal, which whnf-storms at 800000 (machine-checked, S1).

This module delivers route **M1**: a COMBINED peel whose STATEMENT is instances-clean.  Its LHS is
the `rfl`-normal form of `(groupHomology.indIso K (Res A) 1).hom` — the MIDDLE literal
`homologyMap (inhomogeneousChainsIso (ind C) ≫ coinvariantsTensorResProjectiveResolutionIso.inv) 1`
followed by `(groupHomologyIso C 1 barRes').inv` — exactly what the parent already exposes with
`erw [indIso_hom_eq_chainMap_comp_groupHomologyIso_inv_classical]` (parent line ~347).  Its RHS is
the pure carrier form: `homologyMap (midMap A K) 1 ≫ homologyMap (outerMap A K) 1` followed by the
SEAM-FREE positive-part `(groupHomologyIso C 1 pos).inv`.

(The `(indIso ..).hom`-headed statement itself is NOT usable as a stated goal: `indIso.hom` has
domain `groupHomology (ind C) 1` while the carrier composite has domain
`(inhomogeneousChains (ind C)).homology 1`; these are defeq only at DEFAULT transparency, so an
`indIso.hom = ⟨carriers⟩` equation is "not type-correct under instances" — machine-checked S2.
Hence the LHS is stated in the mid-literal normal form, which the consumer reaches from `indIso.hom`
by the cheap `rfl` lemma `indIso_hom_eq_chainMap_comp_groupHomologyIso_inv_classical`, then bridges
the `barRes'` factor's classical `DecidableEq ↥K` to `instK` via
`groupHomologyIso_inv_decEq_irrel`.)

The proof crosses from the mid-literal LHS to the two carriers WITHOUT ever forcing the
giant-object reconcile:

1. `rw [barGroupHomologyIso_inv_peel_carrier A K instK comm]` removes the seam-carrying `barRes'`
   factor — its pattern is the OPAQUE-headed `(groupHomologyIso C 1 barRes').inv` (cheap
   `kabstract`, no φ seam), replacing it with
   `homologyMap (outerMap A K) 1 ≫ (groupHomologyIso C 1 pos).inv`.
2. `conv_rhs => rw [midMap_fold]` folds the RHS OPAQUE carrier `homologyMap (midMap A K) 1` into
   the SAME MIDDLE literal now on the LHS (cheap `kabstract` on the opaque `midMap A K` head — the
   carrier→literal direction, machine-checked cheap in `midMap_fold`).  Both sides are then
   SYNTACTICALLY identical (associativity of `≫` matches), so `rw` closes by `rfl` — no giant-object
   `whnf` is ever forced (W-b avoided).

Because step 1 removes the `barRes'` seam BEFORE the MIDDLE literal is touched, and step 2 only ever
rewrites the opaque carrier head, the folded-vs-unfolded `{X,Y}` reconcile that stormed the
standalone MIDDLE companion never materialises here.

-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:restr-complete (Lemma 1.19)
-/

@[expose] public section

open CategoryTheory TateCohomology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [DecidableEq G]
    (A : Rep.{u} k G) (K : Subgroup G)

omit [DecidableEq G] in
open scoped Classical in
/-- **Combined seam-killed, explicit-`DecidableEq` MIDDLE∘OUTER bar-side carrier peel**
(`p15-degree-one-anchor-1-3-2`, route M1).

Presents the `rfl`-normal form of Mathlib's degree-1 bar-resolution Shapiro iso
`groupHomology.indIso K (Res A) 1` (the LHS factor of `homologyCoindIso_hom` in the parent residual)
— i.e. the MIDDLE literal `homologyMap (inhomogeneousChainsIso (ind C) ≫
coinvariantsTensorResProjectiveResolutionIso.inv) 1 ≫ (groupHomologyIso C 1 barRes').inv` — as the
two OPAQUE carriers `midMap A K` (MIDDLE) and `outerMap A K` (OUTER: the change-of-resolution
comparison `coinvariantsTensor.map φ`), followed by the SEAM-FREE positive-part
`groupHomologyIso (Res A) 1 pos` inverse.  The `DecidableEq ↥K` instance on both trailing factors is
the EXPLICIT argument `instK`, so at the parent call site it is instantiated with the SAME instance
term the parent's Peel #1/#2 already carry (structural rewrite, no cross-provenance `isDefEq`).

The comparison lift `φ = ProjectiveResolution.lift (𝟙 (trivial k ↥K k)) barRes' pos` and its
augmentation-compatibility hypothesis `comm` are exactly those of the OUTER peel
`barGroupHomologyIso_inv_peel_carrier`, which this lemma consumes to remove the seam-carrying
`barRes'` factor.

The explicit universe `Rep.ind.{_, _, _, u}` in the statement (the same annotation Mathlib's
`groupHomology.indIso` and `indIso_hom_eq_chainMap_comp_groupHomologyIso_inv_classical` use) does
not change the elaborated statement; it fixes the induced representation's universe before the
`≫` junction `(barComplex k G).coinvariantsTensorObj _ =`
`(barResolution k G).complex.coinvariantsTensorObj _` is unified.  Without it, elaborating that
junction whnf-storms past 200000 heartbeats (port-source carried `maxHeartbeats 800000` for it);
with it the declaration elaborates under 40000.

-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:restr-complete (Lemma 1.19) -/
theorem indIso_hom_eq_midMap_outerMap_carrier (instK : DecidableEq ↥K)
    (comm : (ProjectiveResolution.lift (𝟙 (Rep.trivial k ↥K k))
          ((Rep.resFunctor K.subtype).mapProjectiveResolution (Rep.barResolution k G))
          (completeStandardRestrictedPosResolution (k := k) (G := G) K)).f 0
        ≫ (completeStandardRestrictedPosResolution (k := k) (G := G) K).π.f 0
      = ((Rep.resFunctor K.subtype).mapProjectiveResolution (Rep.barResolution k G)).π.f 0) :
    HomologicalComplex.homologyMap
          ((groupHomology.inhomogeneousChainsIso
              (Rep.ind.{_, _, _, u} K.subtype (Rep.res K.subtype A))).hom ≫
            (groupHomology.coinvariantsTensorResProjectiveResolutionIso K (Rep.res K.subtype A)
                (Rep.barResolution k G)).inv) 1
        ≫ (@groupHomologyIso k ↥K _ _ (Rep.res K.subtype A) 1
            ((Rep.resFunctor K.subtype).mapProjectiveResolution (Rep.barResolution k G))).inv
      = HomologicalComplex.homologyMap (midMap A K) 1
        ≫ HomologicalComplex.homologyMap (outerMap A K) 1
        ≫ (@groupHomologyIso k ↥K _ _ (Rep.res K.subtype A) 1
            (completeStandardRestrictedPosResolution (k := k) (G := G) K)).inv := by
  rw [barGroupHomologyIso_inv_peel_carrier A K instK comm]
  conv_rhs => rw [midMap_fold]

end ContinuousCohomology

/-! ### MID-literal-free `indIso.hom` carrier handle (`p15-degree-one-anchor-1-3-3`)

Stated in a section WITHOUT the ambient `[DecidableEq ↥K]` section instance, so that both the
`indIso.hom` head on the LHS and the `groupHomologyIso` factors draw their `DecidableEq ↥K`
instance purely from `open Classical` — the SAME provenance baked by
`indIso_hom_eq_chainMap_comp_groupHomologyIso_inv_classical` and
`barGroupHomologyIso_inv_peel_classical(_folded)` (and by `homologyCoindIso_hom` at the parent
residual).  With the ambient `[DecidableEq ↥K]` in scope it would SHADOW the classical instance on
`indIso.hom`, and the `conv_lhs`/`erw` match against the `_classical` rewrite would then have to
reconcile two different `DecidableEq ↥K` provenances by a divergent giant-object `isDefEq`
(machine-checked to storm, `p15-degree-one-anchor-1-3-3` session 13). -/

namespace ContinuousCohomology

-- NO `[DecidableEq G]` / `[DecidableEq ↥K]` section instances: every `DecidableEq` below resolves
-- through a per-declaration `open Classical in` (`Classical.propDecidable`), the SAME provenance
-- that
-- `homologyCoindIso_hom` / `indIso_hom_eq_chainMap_comp_groupHomologyIso_inv_classical` bake into
-- the parent residual's `indIso.hom`.  A real `[DecidableEq G]` here would derive the `↥K` instance
-- via `Subtype.instDecidableEq`, mismatching the parent and forcing a divergent giant-object
-- `isDefEq` when matching `indIso.hom` (machine-checked to storm, session 13).
variable {k G : Type u} [CommRing k] [Group G]
    (A : Rep.{u} k G) (K : Subgroup G)

open Classical in
/-- **MID-literal-free `indIso.hom` carrier handle** (`p15-degree-one-anchor-1-3-3`, route A).

Expresses Mathlib's degree-1 bar-resolution Shapiro iso `(groupHomology.indIso K (Res A) 1).hom`
(the second factor of `homologyCoindIso_hom` at the parent residual
`indCoind_coeff_alignment_pos_deg_one_inner_module`) DIRECTLY as the two OPAQUE carriers
`midMap A K` (MIDDLE change-of-group) and `outerMap A K` (OUTER change-of-resolution) followed by
the SEAM-FREE positive-part `groupHomologyIso (Res A) 1 pos` inverse — with `indIso.hom` as the
opaque LHS head, so the instances-ill-typed MIDDLE literal
`homologyMap (inhomogeneousChainsIso (ind C) ≫ coinvariantsTensorResProjectiveResolutionIso.inv) 1`
is NEVER exposed in a consumer's goal.

The parent's current `erw [indIso_hom_eq_chainMap_comp_groupHomologyIso_inv_classical]` (line ~347)
MATERIALISES that MIDDLE literal (and Peel #1 then peels the trailing `barRes'` factor); every
session 4–12 of `p15-degree-one-anchor-1-3` showed the resulting literal cannot be folded onto the
carriers at the sorry site, because the literal is instances-ill-typed at its `≫` junction
(`barComplex` vs `barResolution.complex`, defeq only at DEFAULT — see that task's S12 notes).  This
lemma replaces BOTH steps with a single `erw` on the OPAQUE `indIso.hom` head: matching
`indIso.hom` never touches the giant literal, and the RHS carriers descend to cycles level cheaply
via `midPush`/`outerPush`.

Proof: `indIso_hom_eq_chainMap_comp_groupHomologyIso_inv_classical` is the `rfl`-normal form
`indIso.hom = mid-literal ≫ (groupHomologyIso C 1 barRes').inv`; composing (`Eq.trans`) with the
combined seam-killed peel `indIso_hom_eq_midMap_outerMap_carrier` (which crosses to the carriers
without ever `kabstract`-matching or `whnf`-reconciling the giant literal — see its docstring)
yields the carrier form.  Both are elaborated under `open Classical`, so the `DecidableEq ↥K`
instance on the `barRes'` factor coincides (no cross-provenance `isDefEq`).

-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:restr-complete (Lemma 1.19) -/
theorem indIso_hom_eq_carriers_classical
    (comm : (ProjectiveResolution.lift (𝟙 (Rep.trivial k ↥K k))
          ((Rep.resFunctor K.subtype).mapProjectiveResolution (Rep.barResolution k G))
          (completeStandardRestrictedPosResolution (k := k) (G := G) K)).f 0
        ≫ (completeStandardRestrictedPosResolution (k := k) (G := G) K).π.f 0
      = ((Rep.resFunctor K.subtype).mapProjectiveResolution (Rep.barResolution k G)).π.f 0) :
    (groupHomology.indIso K (Rep.res K.subtype A) 1).hom
      = HomologicalComplex.homologyMap (midMap A K) 1
        ≫ HomologicalComplex.homologyMap (outerMap A K) 1
        ≫ (groupHomologyIso (Rep.res K.subtype A) 1
            (completeStandardRestrictedPosResolution (k := k) (G := G) K)).inv := by
  -- `indIso.hom` is (definitionally) the MIDDLE literal composed with the restricted-bar
  -- `groupHomologyIso` inverse (`indIso_hom_eq_chainMap_comp_groupHomologyIso_inv_classical`, a
  -- `rfl`-lemma whose explicit `Rep.ind.{_,_,_,u}`/`Rep.resFunctor.{u}` universe annotations keep
  -- the definitional check cheap).  Rewrite it INSIDE `conv_lhs` (whose motive is only the focused
  -- `indIso.hom` subterm, so the `groupHomology`↔`(inhomogeneousChains _).homology` domain seam
  -- never poisons a surrounding motive), then discharge the resulting mid-literal composite with
  -- the combined seam-killed carrier peel's OWN tactic steps (keyed `rw` assigns the `DecidableEq`
  -- instance by cheap `kabstract` on the OPAQUE `groupHomologyIso`/carrier heads, rather than a
  -- whole-goal `exact`/`.trans` isDefEq that storms reconciling the giant object).
  conv_lhs =>
    rw [indIso_hom_eq_chainMap_comp_groupHomologyIso_inv_classical K (Rep.res K.subtype A)]
  -- `barGroupHomologyIso_inv_peel_carrier`'s `instK` param survives the bump (still fed to
  -- `groupHomologyIso_comparison_eq_homologyMap`, which keeps its own `[DecidableEq G]`), but the
  -- rewritten LHS no longer carries a `DecidableEq ↥K` term for a `_` to unify against (upstream
  -- dropped it from `groupHomologyIso`/`indIso`), so supply the classical instance explicitly.
  rw [barGroupHomologyIso_inv_peel_carrier A K (Classical.decEq ↥K) comm]
  conv_rhs => rw [midMap_fold]

open Classical in
/-- **MIDDLE `homologyπ` push, classical-provenance + `groupHomology`-API spelling**
(`p15-degree-one-anchor-1-3`).  The classical-provenance companion of `midPush`, additionally
spelling the cycle projection with the `groupHomology.π` / `groupHomology.cycles` abbreviations
rather than the raw `(inhomogeneousChains _).homologyπ` / `.cycles` forms.

The parent residual goal `indCoind_coeff_alignment_pos_deg_one_inner_module`, after the
MID-literal-free carrier descent (`indIso_hom_eq_carriers_classical` above) + the two innermost
pushes, presents its bar-side LHS as
`homologyMap (outerMap A K) 1 (homologyMap (midMap A K) 1 (groupHomology.π (ind C) 1 …))`, where
(i) the cycle projection head is `groupHomology.π` (from `groupHomology.π_map_apply`), NOT the
`(inhomogeneousChains _).homologyπ` head `midPush` keys on — so a `rw` with `midPush` never matches
(different head symbol); and (ii) the carriers `midMap`/`outerMap` carry `Classical.propDecidable`
`DecidableEq ↥K` provenance (produced under `open Classical` here), whereas the
ambient-`[DecidableEq]`
`midPush`/`outerPush` bake the section instance — so `erw`/`Eq.trans` reconciliation would force a
divergent giant-object `isDefEq` (machine-checked to storm at 800000, `p15-degree-one-anchor-1-3`
session 13).  Stating the push here, in the SAME `open Classical`/`groupHomology.π` spelling the
goal
carries, lets `rw [midPush']` match the goal SYNTACTICALLY (cheap `kabstract` on the opaque
`groupHomology.π`/`midMap` heads, no giant `whnf`).

-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:restr-complete (Lemma 1.19) -/
theorem midPush'
    (w : groupHomology.cycles (Rep.ind K.subtype (Rep.res K.subtype A)) 1) :
    (HomologicalComplex.homologyMap (midMap A K) 1).hom
        (groupHomology.π (Rep.ind K.subtype (Rep.res K.subtype A)) 1 w)
      = (((Rep.resFunctor K.subtype).mapProjectiveResolution
            (Rep.barResolution k G)).complex.coinvariantsTensorObj
              (Rep.res K.subtype A)).homologyπ 1
          ((HomologicalComplex.cyclesMap (midMap A K) 1).hom w) :=
  homologyπ_push_generic (midMap A K) 1 w

open Classical in
/-- **OUTER `homologyπ` push, classical-provenance companion of `outerPush`**
(`p15-degree-one-anchor-1-3`).  Same statement as `outerPush`, but elaborated under `open Classical`
(no ambient `[DecidableEq ↥K]`), so `outerMap A K` carries the `Classical.propDecidable` provenance
the parent goal's carrier has after `midPush'`.  `rw [outerPush']` then matches the goal's
`homologyMap (outerMap A K) 1 (… .homologyπ 1 …)` syntactically (cheap `kabstract` on the opaque
`outerMap` head), landing the LHS at the positive-part restricted `coinvariantsTensor` cycles level.

-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:restr-complete (Lemma 1.19) -/
theorem outerPush'
    (w : (((Rep.resFunctor K.subtype).mapProjectiveResolution
        (Rep.barResolution k G)).complex.coinvariantsTensorObj (Rep.res K.subtype A)).cycles 1) :
    (HomologicalComplex.homologyMap (outerMap A K) 1).hom
        ((((Rep.resFunctor K.subtype).mapProjectiveResolution
            (Rep.barResolution k G)).complex.coinvariantsTensorObj
              (Rep.res K.subtype A)).homologyπ 1 w)
      = ((completeStandardRestrictedPosResolution (k := k) (G := G) K).complex.coinvariantsTensorObj
            (Rep.res K.subtype A)).homologyπ 1
          ((HomologicalComplex.cyclesMap (outerMap A K) 1).hom w) :=
  homologyπ_push_generic (outerMap A K) 1 w

end ContinuousCohomology
