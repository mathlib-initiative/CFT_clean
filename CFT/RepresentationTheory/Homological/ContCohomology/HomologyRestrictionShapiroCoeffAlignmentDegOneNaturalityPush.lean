/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- NOTE (p15-degree-one-anchor-1): this module previously imported the parent
-- `HomologyRestrictionShapiroCoeffAlignmentDegOne` (solely for `moduleCat_comp_hom_apply`),
-- which made the parent unable to import these push helpers back (import cycle).  We now
-- import the parent's own upstream modules (which supply every `Rep`/`groupHomology`/
-- resolution definition used here) and provide a local `rfl` copy of `moduleCat_comp_hom_apply`,
-- so the parent can consume `midPush`/`outerPush`.
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroRestrictedResolutionComparisonDegOne

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestriction

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionComparisonExplicit

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroNaturalityCoreComplete

public import CFT.RepresentationTheory.Homological.ContCohomology.CompleteStandardHomIsoGroupHomologyChainRepr


/-!
# Cycles-level `homologyπ`-naturality push for the two bar-side homology maps

This module supplies the element-level `homologyπ`-naturality push lemmas that let the
degree-1 coefficient-core residual proof
`indCoind_coeff_alignment_pos_deg_one_inner_module`
(`CFT/ProfiniteCohomology/HomologyRestrictionShapiroCoeffAlignmentDegOne.lean`) descend the
two **non-change-of-group** bar-side homology maps to the cycles level (recipe steps 1-2 of
parent task `p15-degree-one-anchor-1`):

* **MIDDLE**: `inhomogeneousChainsIso (ind C).hom ≫ coinvariantsTensorResProjectiveResolutionIso
  K C (barResolution k G).inv`, and
* **OUTER**: `coinvariantsTensor.map φ` for the change-of-resolution comparison lift
  `φ = ProjectiveResolution.lift (𝟙 (trivial k ↥K k)) barRes' pos`.

## Why the opaque-carrier form (ELABORATION.md techniques 4/6)

The generic categorical push `HomologicalComplex.homologyπ_naturality` does hold and the
element-level version `homologyπ_push_generic` below is cheap and sorry-free.  But *applying* it
directly to either giant composite — either as `erw [homologyπ_push_generic f 1]` with `f` the
explicit composite, or by re-stating the push with the literal composite in the goal shape —
hits a `(deterministic) timeout at whnf` even at the `800000` policy cap: the elaborator must
reduce the giant induced / coinvariants-tensor `HomologicalComplex` objects
(`barResolution.complex` vs `barComplex`, and the `coinvariantsTensorObj` of `ind C`) at the
composite junction, and the statement mentions the composite three times (`homologyMap`,
`cyclesMap`, and the endpoint `homologyπ`).  ELABORATION.md TECHNIQUE 8 (`K/L` pinning) does not
apply — these are *not* change-of-group maps, so there is no implicit `res id` to pin.

The fix is TECHNIQUE 4/6: bind each composite once at an **opaque `noncomputable def` carrier**
(`midMap` / `outerMap`) with an explicit source/target object signature, prove the element-level
push over the carrier (cheap — nothing to `whnf`, the endpoints are read syntactically off the
signature), and expose the definitional unfolding (`midMap_eq` / `outerMap_eq`) so the consuming
proof can fold its literal-composite goal onto the carrier once (`rw [← midMap_eq]`) and then
`rw`/`exact` the push lemma.  The TRANSPORT-API does not cover these non-change-of-group maps.

Heartbeats (re-measured on this text, task
`port-debt-profinitecohomology-homologyrestrictionshapirocoeffalignmentdegonenaturalitypush-1`):
the carriers, the OUTER unfolding and both pushes compile under `maxHeartbeats 150000`.  The
`midMap` body is spelled as the iso composite `(e ≪≫ f.symm).hom` (definitionally the literal
`e.hom ≫ f.inv`; elaborated against the carrier signature it costs about 1000 heartbeats, against
about 233000 for the literal `≫`).  The `800000` budgets remain only on the three declarations
whose *statement* spells the literal MIDDLE composite `inhomogeneousChainsIso (ind C).hom ≫
coinvariantsTensorResProjectiveResolutionIso.inv` (`midMap_eq`, `midMap_fold`,
`barSideOuterMidFold`): elaborating that composite in a statement costs about 214000 heartbeats
on its own (the `barComplex` vs `(barResolution k G).complex` junction of Mathlib's objects).

-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:restr-complete (Lemma 1.19)
-/

@[expose] public section

open CategoryTheory TateCohomology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [DecidableEq G]
    (A : Rep.{u} k G) (K : Subgroup G)

-- Local `rfl` copy of the parent's `moduleCat_comp_hom_apply` (relocated here to break the
-- import cycle described in the header note).
theorem moduleCat_comp_hom_apply' {X Y Z : ModuleCat.{u} k} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).hom x = g.hom (f.hom x) := rfl

/-- **Element-level `homologyπ`-naturality push (generic).**  For any morphism `f : X ⟶ Y`
of homological complexes of `k`-modules, `homologyMap f` intertwines the two `homologyπ`
projections through `cyclesMap f`, read at the element level via `ModuleCat.Hom.hom`.  This
is `HomologicalComplex.homologyπ_naturality` transported to `ModuleCat` elements; it is cheap
and generic, but see the module docstring for why it cannot be *applied* directly to the two
giant bar-side composites. -/
theorem homologyπ_push_generic {ι : Type} {c : ComplexShape ι}
    {X Y : HomologicalComplex (ModuleCat.{u} k) c} (f : X ⟶ Y) (i : ι) (w : (X.cycles i)) :
    (HomologicalComplex.homologyMap f i).hom ((X.homologyπ i).hom w)
      = (Y.homologyπ i).hom ((HomologicalComplex.cyclesMap f i).hom w) := by
  have h := congrArg (fun m => (ModuleCat.Hom.hom m) w)
    (HomologicalComplex.homologyπ_naturality f i)
  simpa only [moduleCat_comp_hom_apply'] using h

/-- **MIDDLE carrier (opaque, ELABORATION.md technique 4/6).**  The bar-side coefficient
transport `inhomogeneousChainsIso (ind C).hom ≫ coinvariantsTensorResProjectiveResolutionIso
K C (barResolution k G).inv`, bound once at an explicit source/target signature so downstream
`homologyMap`/`cyclesMap`/`homologyπ` never re-`whnf` the giant induced object.  The body is the
iso composite
`(inhomogeneousChainsIso _ ≪≫ (coinvariantsTensorResProjectiveResolutionIso …).symm).hom`, which
is definitionally the literal `≫` of `midMap_eq` and elaborates without the junction `whnf`. -/
noncomputable def midMap :
    (groupHomology.inhomogeneousChains (Rep.ind K.subtype (Rep.res K.subtype A))) ⟶
      (((Rep.resFunctor K.subtype).mapProjectiveResolution
        (Rep.barResolution k G)).complex.coinvariantsTensorObj (Rep.res K.subtype A)) :=
  (groupHomology.inhomogeneousChainsIso _ ≪≫
    (groupHomology.coinvariantsTensorResProjectiveResolutionIso K _
      (Rep.barResolution k G)).symm).hom

set_option maxHeartbeats 800000 in -- statement's literal MIDDLE `≫`: ~214000 (module doc)
omit [DecidableEq G] in
/-- Definitional unfolding of `midMap` onto the literal composite (for the consumer to fold its
goal with `rw [← midMap_eq]`). -/
theorem midMap_eq :
    midMap A K =
      (groupHomology.inhomogeneousChainsIso (Rep.ind K.subtype (Rep.res K.subtype A))).hom ≫
        (groupHomology.coinvariantsTensorResProjectiveResolutionIso K (Rep.res K.subtype A)
          (Rep.barResolution k G)).inv :=
  rfl

omit [DecidableEq G] in
/-- **MIDDLE `homologyπ` push (element level, over the opaque carrier `midMap`).**
`homologyMap midMap 1` intertwines `homologyπ` of `inhomogeneousChains (ind C)` with `homologyπ`
of the restricted-bar `coinvariantsTensor` complex through `cyclesMap midMap 1`. -/
theorem midPush
    (w : (groupHomology.inhomogeneousChains (Rep.ind K.subtype (Rep.res K.subtype A))).cycles 1) :
    (HomologicalComplex.homologyMap (midMap A K) 1).hom
        ((groupHomology.inhomogeneousChains
            (Rep.ind K.subtype (Rep.res K.subtype A))).homologyπ 1 w)
      = (((Rep.resFunctor K.subtype).mapProjectiveResolution
            (Rep.barResolution k G)).complex.coinvariantsTensorObj
              (Rep.res K.subtype A)).homologyπ 1
          ((HomologicalComplex.cyclesMap (midMap A K) 1).hom w) :=
  homologyπ_push_generic (midMap A K) 1 w

omit [DecidableEq G] in
/-- **OUTER carrier (opaque, ELABORATION.md technique 4/6).**  The change-of-resolution
comparison `coinvariantsTensor.map φ` with `φ` the canonical `ProjectiveResolution.lift`
comparison from the restricted bar resolution to the positive-part restricted complete-standard
resolution, bound once at an explicit source/target signature. -/
noncomputable def outerMap :
    (((Rep.resFunctor K.subtype).mapProjectiveResolution
          (Rep.barResolution k G)).complex.coinvariantsTensorObj (Rep.res K.subtype A)) ⟶
      ((completeStandardRestrictedPosResolution (k := k) (G := G) K).complex.coinvariantsTensorObj
        (Rep.res K.subtype A)) :=
  (((Rep.coinvariantsTensor k ↥K).obj (Rep.res K.subtype A)).mapHomologicalComplex
      (ComplexShape.down ℕ)).map
    (ProjectiveResolution.lift (𝟙 (Rep.trivial k ↥K k))
      ((Rep.resFunctor K.subtype).mapProjectiveResolution (Rep.barResolution k G))
      (completeStandardRestrictedPosResolution (k := k) (G := G) K))

omit [DecidableEq G] in
/-- Definitional unfolding of `outerMap` onto the literal `coinvariantsTensor.map φ` composite
(for the consumer to fold its goal with `rw [← outerMap_eq]`). -/
theorem outerMap_eq :
    outerMap A K =
      (((Rep.coinvariantsTensor k ↥K).obj (Rep.res K.subtype A)).mapHomologicalComplex
          (ComplexShape.down ℕ)).map
        (ProjectiveResolution.lift (𝟙 (Rep.trivial k ↥K k))
          ((Rep.resFunctor K.subtype).mapProjectiveResolution (Rep.barResolution k G))
          (completeStandardRestrictedPosResolution (k := k) (G := G) K)) :=
  rfl

omit [DecidableEq G] in
/-- **OUTER `homologyπ` push (element level, over the opaque carrier `outerMap`).**
`homologyMap outerMap 1` intertwines `homologyπ` of the restricted-bar `coinvariantsTensor`
complex with `homologyπ` of the positive-part restricted `coinvariantsTensor` complex through
`cyclesMap outerMap 1`. -/
theorem outerPush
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

omit [DecidableEq G] in
/-- **OUTER `homologyMap` fold, carrier-into-literal (session 5 of `p15-degree-one-anchor-1`).**
`homologyMap (outerMap A K) 1 = homologyMap ⟨literal `coinvariantsTensor.map φ`⟩ 1`, proved
*cheaply* by `congrArg` on the `rfl` unfolding `outerMap_eq`.  The point is directional: the
equation's type is fixed by the LEFT (carrier) side's folded signature, so the literal
`coinvariantsTensor.map φ` on the right is *checked* against that folded `homologyMap` type
rather than having its source/target complexes freshly *inferred* — the latter is the whnf
storm (measured 800000) that makes a fresh literal-form `homologyMap` statement impossible.

USE (Route B, `p15-degree-one-anchor-1-3`): rewrite a FRESH carrier-form goal
(`homologyMap (outerMap A K) 1`) into literal form with `rw [outerMap_fold]` so it can be
discharged by the literal-form upstream peel lemma
`barGroupHomologyIso_inv_peel_classical_folded`; `kabstract` on the OPAQUE `outerMap A K` never
touches the `φ` seam, unlike `rw [← outerMap_eq]` on the parent's literal goal.  Do NOT try to
`rw [← outerMap_fold]` on the parent's literal goal — that hits the same `instances`-transparency
`φ`-seam `kabstract` wall as `rw [← outerMap_eq]` (measured, session 5). -/
theorem outerMap_fold :
    HomologicalComplex.homologyMap (outerMap A K) 1
      = HomologicalComplex.homologyMap
          ((((Rep.coinvariantsTensor k ↥K).obj (Rep.res K.subtype A)).mapHomologicalComplex
              (ComplexShape.down ℕ)).map
            (ProjectiveResolution.lift (𝟙 (Rep.trivial k ↥K k))
              ((Rep.resFunctor K.subtype).mapProjectiveResolution (Rep.barResolution k G))
              (completeStandardRestrictedPosResolution (k := k) (G := G) K)))
          1 :=
  congrArg (fun m => HomologicalComplex.homologyMap m 1) (outerMap_eq A K)

set_option maxHeartbeats 800000 in -- statement's literal MIDDLE `≫`: ~214000 (module doc)
omit [DecidableEq G] in
open scoped Classical in
/-- **MIDDLE `homologyMap` fold, carrier-into-literal (session 5 of `p15-degree-one-anchor-1`).**
`homologyMap (midMap A K) 1 = homologyMap ⟨literal `inhomChainsIso ≫ ctrpri.inv`⟩ 1`, proved
cheaply by `congrArg` on the `rfl` unfolding `midMap_eq` (see `outerMap_fold` for the directional
rationale and the Route-B use site). -/
theorem midMap_fold :
    HomologicalComplex.homologyMap (midMap A K) 1
      = HomologicalComplex.homologyMap
          ((groupHomology.inhomogeneousChainsIso (Rep.ind K.subtype (Rep.res K.subtype A))).hom ≫
            (groupHomology.coinvariantsTensorResProjectiveResolutionIso K (Rep.res K.subtype A)
                (Rep.barResolution k G)).inv)
          1 :=
  congrArg (fun m => HomologicalComplex.homologyMap m 1) (midMap_eq A K)

set_option maxHeartbeats 800000 in -- statement's literal MIDDLE `≫`: ~214000 (module doc)
omit [DecidableEq G] in
open scoped Classical in
/-- **Seam-killed bar-side OUTER∘MIDDLE fold (`p15-degree-one-anchor-1-3-1`, Route β).**
Folds the two bar-side homology maps as they appear FULLY-UNFOLDED in the parent residual goal
(`indCoind_coeff_alignment_pos_deg_one_inner_module`, the `sorry -- proof: p15-degree-one-anchor-1`)
onto the opaque carriers `outerMap A K` / `midMap A K`.  The **left-hand side is spelled with the
EXACT literal maps** the parent goal carries — the OUTER change-of-resolution comparison
`coinvariantsTensor.map (ProjectiveResolution.lift (𝟙 (trivial k ↥K k)) barRes' pos)` (the φ seam)
and the MIDDLE `inhomogeneousChainsIso (ind C) ≫ coinvariantsTensorResProjectiveResolutionIso.inv`
— so the consumer matches it **syntactically** with `refine Eq.trans (barSideOuterMidFold A K _) ?_`
(or `calc`), NOT with `rw`.

## Why this kills the φ seam (the session-1–7 wall, machine-checked)
The φ-seam wall of `p15-degree-one-anchor-1-3` is a `kabstract`-at-`instances`-transparency motive
typecheck failure: `rw [← outerMap_eq]` / `rw [← outerMap_fold]` on the parent's *produced* literal
re-typechecks a motive containing the raw φ (whose `barRes'` domain
`(resFunctor).obj (trivial k G k)` is defeq to `trivial k ↥K k` only at DEFAULT, not `instances`,
transparency), and every non-`kabstract` bridge (`exact`/`refine Eq.trans`) whose LHS is the OPAQUE
carrier instead isDefEq-storms unfolding the carrier back to the giant literal.  This lemma
sidesteps BOTH: its LHS is the literal (so a consuming `refine Eq.trans` unifies syntactically —
no `kabstract`,
no motive re-typecheck), and its **internal** proof `rw [outerMap_fold, midMap_fold]` rewrites the
RHS OPAQUE carriers into literals (the carrier→literal direction on the opaque head, machine-checked
cheap in `p15-degree-one-anchor-1-3` S7 — `kabstract` on the opaque `outerMap A K` / `midMap A K`
never touches the φ seam).  After this fold the parent's argument (a `homologyπ` class) is exposed
under the two carriers, so `midPush` / `outerPush` apply.

-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:restr-complete (Lemma 1.19) -/
theorem barSideOuterMidFold
    (x : (groupHomology.inhomogeneousChains (Rep.ind K.subtype (Rep.res K.subtype A))).homology 1) :
    (HomologicalComplex.homologyMap
        ((((Rep.coinvariantsTensor k ↥K).obj (Rep.res K.subtype A)).mapHomologicalComplex
              (ComplexShape.down ℕ)).map
            (ProjectiveResolution.lift (𝟙 (Rep.trivial k ↥K k))
              ((Rep.resFunctor K.subtype).mapProjectiveResolution (Rep.barResolution k G))
              (completeStandardRestrictedPosResolution (k := k) (G := G) K))) 1).hom
        ((HomologicalComplex.homologyMap
            ((groupHomology.inhomogeneousChainsIso (Rep.ind K.subtype (Rep.res K.subtype A))).hom ≫
              (groupHomology.coinvariantsTensorResProjectiveResolutionIso K (Rep.res K.subtype A)
                  (Rep.barResolution k G)).inv) 1).hom x)
      = (HomologicalComplex.homologyMap (outerMap A K) 1).hom
          ((HomologicalComplex.homologyMap (midMap A K) 1).hom x) := by
  rw [outerMap_fold A K, midMap_fold A K]

-- NOTE (`p15-degree-one-anchor-1-3-1`, session 9 — elaboration-budget trim):
-- an earlier `barSideOuterMidPush` (a cycles-level composite of `barSideOuterMidFold` with
-- `midPush`/`outerPush`, proved by `rw [← outerMap_fold, ← midMap_fold, midPush, outerPush]`) was
-- REMOVED here.  It was the module's single heaviest declaration (~24s giant-object whnf) and is
-- strictly redundant: `barSideOuterMidFold` IS the Route-β deliverable (it lands the exact literal
-- OUTER∘MIDDLE maps on the carrier form
-- `homologyMap (outerMap A K) 1 (homologyMap (midMap A K) 1 x)`), and the consumer
-- (`p15-degree-one-anchor-1` / `-1-3`) obtains the cycles-level form by matching
-- `barSideOuterMidFold` syntactically with `refine Eq.trans (barSideOuterMidFold A K _) ?_` and
-- then `rw [midPush A K Y, outerPush A K]` in situ (the carrier heads are opaque, so those pushes
-- fire cheaply once the fold is applied).  Dropping the composite keeps the module comfortably
-- under the 2-CPU-minute module budget without losing any coverage.

omit [DecidableEq G] in
/-- **Seam-killed, explicit-`DecidableEq` bar-side change-of-resolution carrier peel**
(`p15-degree-one-anchor-1-3-2`).

This is the surviving faithful mechanical path isolated after ten sessions of
`p15-degree-one-anchor-1-3` (see that task's `notes:` S4–S11).  It packages the bar-side
change-of-resolution comparison factor of `H₁(↥K, C)` so that it is CONSUMABLE at the parent
residual goal `indCoind_coeff_alignment_pos_deg_one_inner_module`, by doing the TWO orthogonal
fixes that no single earlier lemma combined:

1. **φ-seam killed at source (W-a).**  The `homologyMap` change-of-resolution factor is presented
   as the **opaque carrier `outerMap A K`**, NOT as the raw literal
   `coinvariantsTensor.map (ProjectiveResolution.lift (𝟙 (trivial k ↥K k)) barRes' pos)`.
   The `ProjectiveResolution.lift`'s domain `barRes' :=
   (resFunctor K.subtype).mapProjectiveResolution (barResolution k G)` — whose type index
   `(resFunctor K.subtype).obj (trivial k G k)` is defeq to `trivial k ↥K k` only at DEFAULT
   transparency — is sealed inside the carrier's *body*; the carrier's declared *type* mentions
   no `ProjectiveResolution.lift` and no res-of-trivial index, so any downstream `kabstract`
   (every `rw`'s motive typecheck, run at `instances`) sees only the well-typed head
   `outerMap A K` and never re-typechecks the seam (the S10 motive-poison wall, gone).

2. **`DecidableEq ↥K` threaded explicitly (W-c).**  The `DecidableEq ↥K` instance on the two
   `groupHomologyIso` factors is taken as an EXPLICIT argument `instK`, so at the parent call
   site it is instantiated with the SAME instance term the parent's Peel #1/#2 already carry
   (the parent bridges classical↔ambient via `groupHomologyIso_inv_decEq_irrel`).  The eventual
   `rw`/`exact` at the parent is then STRUCTURAL — never a cross-provenance `isDefEq` reconciling
   `Classical.propDecidable` against `Subtype.instDecidableEq` (the S6/S7 storm, gone).

The proof is a `groupHomologyIso_comparison_eq_homologyMap` invocation (`@`-instantiated at the
explicit `instK`) after folding the carrier onto its literal with the cheap `rfl`-unfolding
`outerMap_eq` — the SAME argument that discharges `barGroupHomologyIso_inv_peel_classical`, so it
compiles without any giant-object `whnf` (W-b avoided): the `outerMap_eq` fold `kabstract`s the
OPAQUE `outerMap A K` head (cheap), and `groupHomologyIso_comparison_eq_homologyMap`'s own literal
matches the unfolded RHS syntactically.  Because `instK` is explicit here, there is exactly one
`DecidableEq ↥K` instance in play throughout the proof — no cross-provenance reconciliation.

-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:restr-complete (Lemma 1.19) -/
theorem barGroupHomologyIso_inv_peel_carrier (instK : DecidableEq ↥K)
    (comm : (ProjectiveResolution.lift (𝟙 (Rep.trivial k ↥K k))
          ((Rep.resFunctor K.subtype).mapProjectiveResolution (Rep.barResolution k G))
          (completeStandardRestrictedPosResolution (k := k) (G := G) K)).f 0
        ≫ (completeStandardRestrictedPosResolution (k := k) (G := G) K).π.f 0
      = ((Rep.resFunctor K.subtype).mapProjectiveResolution (Rep.barResolution k G)).π.f 0) :
    (@groupHomologyIso k ↥K _ _ (Rep.res K.subtype A) 1
        ((Rep.resFunctor K.subtype).mapProjectiveResolution (Rep.barResolution k G))).inv
      = HomologicalComplex.homologyMap (outerMap A K) 1
        ≫ (@groupHomologyIso k ↥K _ _ (Rep.res K.subtype A) 1
            (completeStandardRestrictedPosResolution (k := k) (G := G) K)).inv := by
  rw [outerMap_eq A K]
  have hcmp := @TateCohomology.groupHomologyIso_comparison_eq_homologyMap k ↥K _ _ instK
    (Rep.res K.subtype A)
    ((Rep.resFunctor K.subtype).mapProjectiveResolution (Rep.barResolution k G))
    (completeStandardRestrictedPosResolution (k := k) (G := G) K)
    (ProjectiveResolution.lift (𝟙 (Rep.trivial k ↥K k))
      ((Rep.resFunctor K.subtype).mapProjectiveResolution (Rep.barResolution k G))
      (completeStandardRestrictedPosResolution (k := k) (G := G) K))
    comm 1
  rw [← hcmp, Category.assoc, Iso.hom_inv_id, Category.comp_id]

-- NOTE (`p15-degree-one-anchor-1-3-2`, MIDDLE analogue — machine-checked NEGATIVE, this session).
-- The OUTER carrier peel above eliminates the OUTER φ seam at the parent residual sorry site
-- (machine-checked drop-in for `barGroupHomologyIso_inv_peel_classical_folded`).  With it in place,
-- the parent's REMAINING obstruction is the MIDDLE bar map `inhomogeneousChainsIso (ind C) ≫
-- coinvariantsTensorResProjectiveResolutionIso.inv`, which carries its OWN `instances`-transparency
-- seam (`coinvariantsTensorObj (ind C) (barComplex k G)` vs `... (barResolution k G).complex`) and
-- poisons any `homologyπ_push_generic`/fold at the sorry (build_test1 this session:
-- `rw [homologyπ_push_generic]` past OUTER now shows the goal's OUTER map as the OPAQUE
-- `outerMap A K`
-- — OUTER seam gone — and fails ONLY on the MIDDLE `barComplex`/`barResolution` application-type
-- mismatch).
--
-- A MIDDLE carrier companion `indIso_hom_eq_midMap_comp_groupHomologyIso_inv_classical_carrier`
-- (`indIso.hom = homologyMap (midMap A K) 1 ≫ (groupHomologyIso C 1 barRes').inv`) was attempted
-- but
-- CANNOT be proved by the OUTER peel's technique.  Every route reduces to a final giant-object
-- `isDefEq` reconciling the carrier `homologyMap (midMap A K) 1` against the `indIso` literal
-- normal
-- form `homologyMap (inhomogeneousChainsIso (ind C) ≫ ctrpri.inv) 1`, which whnf-storms at 800000
-- (`:= rfl`, `rw [midMap_eq]; exact _classical`, and `rw [midMap_fold]; exact _classical` all
-- machine-checked to storm this session).  Unlike the OUTER factor, there is no
-- `groupHomologyIso_comparison_eq_homologyMap`-style handle for the Shapiro chain iso that would
-- produce the carrier form directly; and the `(indIso).hom` head is itself poisoned by the trailing
-- `barRes'` seam, so it cannot be `rw`-matched before the OUTER peel removes that factor.  This is
-- the S8/S9 folded-vs-unfolded reconcile wall, now isolated as the SOLE residual after the OUTER
-- seam is
-- killed.  See task `p15-degree-one-anchor-1-3-2` `notes:` for the route options handed to
-- `p15-degree-one-anchor-1-3`.

end ContinuousCohomology
