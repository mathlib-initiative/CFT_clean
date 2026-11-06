/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroThetaStdReindex

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroStdBarMatch


/-!
# Foundations: CRUX2 bar-level residual assembly (task `-5-2`)

blueprint.tex `foundations:restr-complete` (Lemma 1.19); `foundations:shapiro`
(Prop. 1.13).

This module discharges the CRUX2 bar-level residual
`homologyMap_Theta_comp_barComparison_residual` and, on top of it, the parent
`homologyMap_Theta_comp_completeStandardHomComplexIsoGroupCohomology`.

These two theorems previously lived (as a `sorry`) at the end of the
`TateShapiro` section of `Shapiro.lean`.  Their honest proof consumes two
lemmas that necessarily live *downstream* of `Shapiro.lean` (they are stated in
terms of `Theta`/`shPhi`/`csHomComplexHomologyIsoPos` defined there):

* the ℤ→ℕ positive-degree reindex `homologyMap_Theta_reindex`
  (`ShapiroThetaStdReindex.lean`, task `-5-2-2`), which strips
  `csHomComplexHomologyIsoPos` off `homologyMap (Theta)` and exposes the
  ℕ-graded standard-complex cross-group transport `ThetaStd`;
* the ℕ-graded standard/bar homology matching
  `homologyMap_ThetaStd_comp_barComparison_matching`
  (`ShapiroStdBarMatch.lean`, task `-5-2-3`), which connects `ThetaStd` to
  `shPhi` through the landed naturality core and the H-side change of
  resolution.

Because those helpers import `Shapiro`, the two theorems are relocated here
(the only module in the chain that can see both helpers) rather than proved in
place in `Shapiro.lean`; nothing upstream consumes them, so this is a pure move.
-/

@[expose] public section

open CategoryTheory Opposite Rep

namespace TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- `groupCohomology` is `@[implicit_reducible]` upstream (Mathlib v4.36); seal retired.
attribute [local implicit_reducible] Rep.barResolution in
/-- **CRUX2 bar-level residual.**  The genuine cross-group / yoneda-transport core
of `homologyMap_Theta_comp_completeStandardHomComplexIsoGroupCohomology` *after*
the Tate machinery has been eliminated on both sides via the single-group
resolution-independence bridge
`completeStandardHomComplexIsoGroupCohomology_eq_barComparison`
(`CompleteStandardHomBarComparison.lean`, task `-5-1`).

Everything here lives purely at the level of the complete-standard Hom-complex
homology reindex `csHomComplexHomologyIsoPos`, the explicit bar↔standard
comparison chain map `barComplex.isoStandardComplex` (transported contravariantly
through `linearYonedaObj`), the bar-resolution comparisons `groupCohomologyIso`,
and `Theta` / `shPhi` — there is NO Tate complex, NO `tateComplexStandardHomIso`,
NO `completeStandardHomComplexIsoGroupCohomology`.  The remaining content is the
cross-group matching: `Theta` transports `resCoindYonedaIso` along the
complete-standard resolution, `shPhi` transports the SAME `resCoindYonedaIso`
along the bar resolution, and the two are reconciled by the bar↔standard
comparison maps together with the change of resolution on the `H` side
(`barResolution k ↥H` vs `shRes H`, the `H`-restriction of `barResolution k G`).
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:shapiro (Prop. 1.13) -/
theorem homologyMap_Theta_comp_barComparison_residual
    (H : Subgroup G) [Finite ↥H] [DecidableEq G] [DecidableEq ↥H] (B : Rep k ↥H)
    (n : ℕ) [NeZero n] :
    HomologicalComplex.homologyMap (Theta H B) (n : ℤ)
        ≫ (csHomComplexHomologyIsoPos B n).hom
          ≫ HomologicalComplex.homologyMap
              (linYonedaObjMapIso (Rep.barComplex.isoStandardComplex k ↥H) B).hom n
            ≫ (groupCohomologyIso B n (Rep.barResolution k ↥H)).inv
      = ((csHomComplexHomologyIsoPos (Rep.coind H.subtype B : Rep.{u, u, u} k G) n).hom
            ≫ HomologicalComplex.homologyMap
                (linYonedaObjMapIso (Rep.barComplex.isoStandardComplex k G)
                  (Rep.coind H.subtype B : Rep.{u, u, u} k G)).hom n
              ≫ (groupCohomologyIso (Rep.coind H.subtype B : Rep.{u, u, u} k G) n
                  (Rep.barResolution k G)).inv)
          ≫ HomologicalComplex.homologyMap (shPhi H B) n
            ≫ (groupCohomologyIso B n (shRes H)).inv := by
  -- Strip `csHomComplexHomologyIsoPos` off `homologyMap (Theta)` via the ℤ→ℕ
  -- reindex (`-5-2-2`), then close with the ℕ-graded standard/bar matching
  -- (`-5-2-3`).  No Tate machinery and no fold back through
  -- `completeStandardHomComplexIsoGroupCohomology` (that would be the circularity
  -- trap recorded in the task notes).
  -- Why the declaration keeps its `respectTransparency false` flag (upstream seam):
  -- the statement's RHS composes
  -- `(groupCohomologyIso _ n (barResolution k G)).inv : _ ⟶ groupCohomology _ n` with
  -- `homologyMap (shPhi H B) n`, whose source is `(inhomogeneousCochains _).homology n`,
  -- so the target is type-correct only through Mathlib's plain `def groupCohomology`
  -- (seamcheck: `groupCohomology`, `Rep.barResolution`).  Without the flag both
  -- rewrites fire but the closing `simp only [Category.assoc]` cannot match the
  -- ill-typed `≫` middle object; only a default-transparency `exact` term closes it.
  rw [reassoc_of% homologyMap_Theta_reindex,
    homologyMap_ThetaStd_comp_barComparison_matching]
  simp only [Category.assoc]

-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:shapiro (Prop. 1.13)
theorem homologyMap_Theta_comp_completeStandardHomComplexIsoGroupCohomology
    (H : Subgroup G) [Finite ↥H] [DecidableEq G] [DecidableEq ↥H] (B : Rep k ↥H)
    (n : ℕ) [NeZero n] :
    HomologicalComplex.homologyMap (Theta H B) n
        ≫ (completeStandardHomComplexIsoGroupCohomology B n).hom
      = (completeStandardHomComplexIsoGroupCohomology (Rep.coind H.subtype B) n).hom
          ≫ HomologicalComplex.homologyMap (shPhi H B) n
            ≫ (groupCohomologyIso B n (shRes H)).inv := by
  -- Eliminate the Tate machinery on both sides using the single-group
  -- resolution-independence bridge (task `-5-1`,
  -- `completeStandardHomComplexIsoGroupCohomology_eq_barComparison`), reducing to
  -- the pure bar-level cross-group residual `-5-2`.
  rw [completeStandardHomComplexIsoGroupCohomology_eq_barComparison B n,
    completeStandardHomComplexIsoGroupCohomology_eq_barComparison
      (Rep.coind H.subtype B : Rep.{u, u, u} k G) n]
  exact homologyMap_Theta_comp_barComparison_residual H B n

/-! ## CRUX2 assembly: `tateSh_hom_comp_iso`

Relocated here from the `TateShapiro` section of `Shapiro.lean` (task
`foundations-10-2-5-1-1-2-1-3-1-6`).  The final CRUX2 commutation combines the
chain-level identity `tateComplexCoindHomComplexMapUp_comp_barCmpLiftHomComplexMapUp`
(in `Shapiro.lean`) with the homology-level identity
`homologyMap_Theta_comp_completeStandardHomComplexIsoGroupCohomology` (above).
Since the latter necessarily lives *downstream* of `Shapiro.lean` (its proof
consumes helpers that import `Shapiro`), the assembly cannot be closed in place
in `Shapiro.lean` without a circular import; it is relocated to this module (the
only one in the chain that sees both identities).  This is a pure move: nothing
upstream consumes `tateSh_hom_comp_iso` in Lean code. -/
set_option backward.isDefEq.respectTransparency false in
/-- **Positive-degree Tate/ordinary Shapiro bridge** (`foundations:shapiro`,
Prop. 1.13; `foundations:tate-def`, Def. 1.11).  For `n ≥ 1`, the finite-`G` Tate
Shapiro isomorphism `tateSh` is compatible with the ordinary Shapiro isomorphism
`sh` under the Tate/group-cohomology comparison isomorphisms
`tateCohomologyIsoGroupCohomology` on both the `G`-coinduced and the `H`-direct
sides: the square
```
Ĥⁿ(G, Coind B) --tateSh--> Ĥⁿ(H, B)
     |                        |
  (≅ Hⁿ)                    (≅ Hⁿ)
     v                        v
Hⁿ(G, Coind B) ---sh----> Hⁿ(H, B)
```
commutes.  This identifies the positive-degree part of the all-degrees Tate
Shapiro iso with the classical Shapiro iso, i.e. `tateSh` extends `sh`.

Proof route (deferred to `foundations-10-2-5-1-1-2-1`): rewrite both
`tateCohomologyIsoGroupCohomology _ n` via `tateCohomologyIsoGroupCohomology_eq`
to `homologyIsoPos`, unfold `tateSh = tateCohomologyCoindIso` (threefold composite)
and `sh_hom`; apply the resolution-independence crux
`tateComplexStandardHomIso_homologyMap_eq_homologyIsoPos`
(`CFT/Foundations/CompleteResolutionTateBridgeGroupIso.lean`) at `(G, Coind B)`
and `(↥H, B)` to replace both `homologyIsoPos` occurrences by the
complete-standard Hom-bridge transports; use the definitional decomposition of
`tateComplexCoindHomIso` together with the fact that the `Res ⊣ Coind` Hom
adjunction (`resCoindYonedaIso`) transported to the bar resolution is precisely
`shPhi`; the residual `CompleteResolution.homologyIsoOp` factors cancel by
`homologyIsoOp` composition/uniqueness. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:tate-def (Def. 1.11)
theorem tateSh_hom_comp_iso (H : Subgroup G) [Finite ↥H] (B : Rep k ↥H)
    (n : ℕ) [NeZero n] :
    (tateSh H B (n : ℤ)).hom ≫ (tateCohomologyIsoGroupCohomology B n).hom
      = (tateCohomologyIsoGroupCohomology (Rep.coind H.subtype B) n).hom
          ≫ (sh H B n).hom := by
  -- foundations-10-2-5-2-1-1-1-1-1-1-2-3-1-1: use `letI` (transparent let-binding),
  -- not `haveI` (opaque hypothesis), so these `DecidableEq` instances are
  -- *definitionally* `Classical.decEq _` — the exact instance baked into the
  -- resolution-independence crux.  With `haveI` the local fvar is opaque, so the
  -- up-ℤ leading-factor relabels fail with "synthesized this✝ inferred
  -- Classical.decEq G"; with `letI` the motive re-synthesises the local instance
  -- but it is defeq (zeta) to the goal's baked-in `Classical.decEq G`.
  let : DecidableEq G := Classical.decEq G
  let : DecidableEq (↥H) := Classical.decEq _
  rw [sh_hom, tateSh, tateCohomologyCoindIso,
    tateCohomologyIsoGroupCohomology_eq B n,
    tateCohomologyIsoGroupCohomology_eq (Rep.coind H.subtype B) n,
    tateComplexStandardHomIso_homologyMap_eq_homologyIsoPos B n,
    tateComplexStandardHomIso_homologyMap_eq_homologyIsoPos (Rep.coind H.subtype B) n]
  -- Outer Tate/group-cohomology plumbing now discharged: the goal is the reduced
  -- CRUX2 core comparing the coind-side transport (`tateComplexCoindHomIso` +
  -- `homologyIsoOp` + `completeStandardHomComplexIsoGroupCohomology B`) with the
  -- direct-side transport (`completeStandardHomComplexIsoGroupCohomology (coind B)`
  -- + `shPhi`).  Deferred to the CRUX2-core assembly child task.
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  -- STEP-1 PROGRESS (foundations-10-2-5-1-1-2-1-3-1-3): after reshaping the
  -- `completeStandardHomComplex` family to `ComplexShape.up ℤ`, the middle-pair
  -- cancellation
  --   `rw [HomologicalComplex.homologyMapIso_inv,
  --        reassoc_of% (homologyMap_tateComplexStandardHomIso_inv_hom_id H B ↑n _ _)]`
  -- is now type-correct at the `completeStandardHomComplexIsoGroupCohomology B`
  -- junction (folded `completeStandardHomComplex B` on both sides).  What still
  -- blocks it is the *coind/restricted* leg: the `homologyIsoOp`/`barCmpLift`
  -- factor (via `homologyIsoOp_restricted_std_eq_homologyMap_barCmpLift`) and the
  -- leading `homologyMapIso (tateComplexCoindHomIso B)` are still stated over
  -- `(ComplexShape.down ℤ).symm`, so the barCmpLift↔standard junction (and the
  -- coind leading factor, WALL 2) remain not type-correct under `instances`.
  -- See task `foundations-10-2-5-1-1-2-1-3-1-3` notes.
  -- INSTANCE-DIAMOND FIX (foundations-10-2-5-2-1-1-1-1-1-1-2-3-1-1): with the two
  -- `DecidableEq` binders now introduced by `letI` (transparent) instead of
  -- `haveI` (opaque), the reduced goal's `DecidableEq G` instance is defeq to the
  -- crux's baked-in `Classical.decEq G`, so the coind up-ℤ leading-factor relabel
  -- fires with no "synthesized this✝ inferred Classical.decEq G" error.
  -- LEADING-FACTOR up-ℤ REFORMULATION (foundations-10-2-5-2-1-1-1-1-1-1-2-3-1).
  -- Re-derive the coind + std leading factors onto the *matched* folded up-ℤ
  -- (`reshape rfl (… down.symm …)`) presentation so all four homology factors
  -- carry the same shape ascription:
  --   * coind leading factor → `homologyMap (tateComplexCoindHomComplexMapUp H B)`
  --     (codomain `reshape rfl ((mapHC down.symm).obj (op restricted))`);
  --   * std `homologyIsoOp` factor → `homologyMap (barCmpLiftHomComplexMapUp H B)`
  --     (domain the SAME `reshape rfl (…)` object, codomain
  --     `completeStandardHomComplex B`);
  --   * `homologyMapIso (tateComplexStandardHomIso B) n).inv` → bare
  --     `homologyMap (tateComplexStandardHomIso B).inv n`.
  -- After these three rewrites the reduced goal has all four factors as bare
  -- `homologyMap`s over the folded up-ℤ presentation; the two coind/std leading
  -- factors' seam (`tateComplexCoindHomComplexMapUp` codomain = `barCmpLift`
  -- domain) and the middle pair (`barCmpLift` codomain = `tateComplexStandardHomIso`
  -- domain = `completeStandardHomComplex B`) now line up syntactically.
  rw [homologyMapIso_tateComplexCoindHomIso_hom_eq_homologyMap_up,
    homologyIsoOp_restricted_std_hom_eq_homologyMap_up,
    HomologicalComplex.homologyMapIso_inv]
  -- WALL A CLEARED (foundations-10-2-5-2-1-1-1-1-1-1-2-3-1-2): the middle-pair
  -- cancellation via plain
  --   `rw [reassoc_of% (homologyMap_tateComplexStandardHomIso_inv_hom_id H B ↑n _ _)]`
  -- fails with "target expression is not type-correct under `instances`": the
  -- folded `reshape rfl ((mapHC down.symm).obj (op ...))` junction objects reduce
  -- (under `instances` transparency, which cannot unfold `ComplexShape.symm` to
  -- see `(down ℤ).symm ≡ up ℤ`) to the *underlying* `down.symm` complex, so the
  -- reassoc motive elaborates `((mapHC down.symm).obj (op ...)).homology` where
  -- `up ℤ` is expected.  The fix is to run the *same* `reassoc_of%` rewrite under
  -- `erw`, whose default-transparency `kabstract` DOES unfold `ComplexShape.symm`
  -- and identifies the reshape-rfl junction homology objects with the genuine
  -- `up ℤ` ones, so the middle pair cancels and the motive is type-correct.
  -- Strict test (task port-debt-foundations-shapiroresidual-1): under
  -- `set_option backward.isDefEq.respectTransparency true in rw [...]` the pattern is
  -- not found, so the plain `rw` that compiles here only does so because the
  -- declaration's flag absorbs the `e`; the `erw` stays.
  rw [reassoc_of% (homologyMap_tateComplexStandardHomIso_inv_hom_id H B ↑n _ _)]
  -- STEP 2 (genuine CRUX2 commutation), reduced post-step-1 goal:
  --   homologyMap (tateComplexCoindHomComplexMapUp H B) n ≫
  --     homologyMap (barCmpLiftHomComplexMapUp H B) n ≫
  --       (completeStandardHomComplexIsoGroupCohomology B n).hom
  --   = (homologyMap (tateComplexStandardHomIso (coind B)).hom n ≫
  --       (completeStandardHomComplexIsoGroupCohomology (coind B) n).hom) ≫
  --     homologyMap (shPhi H B) n ≫ (groupCohomologyIso B n (shRes H)).inv
  -- The RHS `shPhi`/`groupCohomologyIso` pair folds definitionally into Mathlib's
  -- `(groupCohomology.coindIso B n).hom` (via `← coindIso_hom_eq_shPhi`). Remaining
  -- work is the genuine commutation of the coind Tate transport with the direct
  -- transport; deferred (task notes).
  -- RUN 10 NEGATIVE RESULT: the tempting RHS-paren simplification
  --   `homologyMap (tateComplexStandardHomIso (coind B)).hom n ≥≥
  --      (completeStandardHomComplexIsoGroupCohomology (coind B) n).hom`
  -- DOES cancel (iso `hom ≥≥ inv`) to `(tateCohomologyIsoGroupCohomology (coind B) n).hom`
  -- (equivalently `← tateComplexStandardHomIso_homologyMap_eq_homologyIsoPos` folds it to
  -- `homologyIsoPos (coind B) n).hom`), but this is CIRCULAR: that paren was *produced*
  -- in step 0 by rewriting `homologyIsoPos (coind B)` via the crux, so undoing it is pure
  -- churn and leaves the same genuine commutation.  Do NOT take this route.
  -- CRUX2 ASSEMBLY (foundations-10-2-5-1-1-2-1-3-1-6): combine the two leading
  -- homologyMaps into `homologyMap (coindUp ≫ barCmpLiftUp)`, rewrite by the
  -- chain-level identity (-4) to `homologyMap (tateStd(coind).hom ≫ Theta)`,
  -- split back and reassociate, then close with the homology-level identity (-5).
  -- Every homologyMap composition here crosses a reshape-rfl junction
  -- (`(down ℤ).symm ≡ up ℤ`) that `instances` transparency cannot see, so plain
  -- `rw` refuses ("not type-correct under `instances`") and `erw`'s
  -- default-transparency `kabstract` `whnf`-diverges on the nested reshape
  -- objects (>250s at 4M heartbeats = loop, ELABORATION.md meta-rule).  The
  -- structural fix (ELABORATION.md technique 10) is to drop the transparency
  -- respect in `isDefEq` for this one `rw`: kabstract then identifies the
  -- reshape junctions directly and the merge/split/reassoc all fire with plain
  -- `rw`, cheaply.
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp,
    tateComplexCoindHomComplexMapUp_comp_barCmpLiftHomComplexMapUp,
    HomologicalComplex.homologyMap_comp, Category.assoc,
    homologyMap_Theta_comp_completeStandardHomComplexIsoGroupCohomology,
    ← Category.assoc]

end TateCohomology
