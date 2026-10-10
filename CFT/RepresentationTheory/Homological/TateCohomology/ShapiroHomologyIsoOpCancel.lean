/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.SubtypeBarComparison

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionUniqueness


/-!
# Foundations: CRUX2(b) — the residual `homologyIsoOp` factor as an explicit `homologyMap`

blueprint.tex `foundations:restr-complete` (Lemma 1.19), `foundations:tate-def` (Def. 1.11).

This module supplies the **resolution-independence half** (CRUX2(b), task
`foundations-10-2-5-1-1-2-1-2`) of the positive-degree Tate/ordinary Shapiro
bridge `tateSh_hom_comp_iso` (`CFT/Foundations/Shapiro.lean`).

In the algebraic reduction of `tateSh_hom_comp_iso` the residual factor is the
opaque abstract homology transport
`CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
    (completeStandardResolutionRestricted H) (completeStandardResolution k ↥H) n`,
whose construction goes through a *chosen* comparison lift
(`CompleteResolution.homotopyEquiv`, i.e. `CompleteResolution.lift ... .choose`).
Cancelling it against the coind and bar side transports in the assembly
(`foundations-10-2-5-1-1-2-1-3`) requires reading it off against a *concrete*
identity-covering lift.

The load-bearing input is
`CompleteResolution.homologyIsoOp_hom_eq_of_covers`
(`CFT/Foundations/CompleteResolutionUniqueness.lean`): on homology the transport
is independent of the identity-covering lift, so it equals the `homologyMap` of
*any* chain map `g : Q.complex ⟶ P.complex` with `Q.Covers P (𝟙 _) g`.  We
instantiate this at the **explicit** comparison lift `barCmpLift`
(`CFT/Foundations/SubtypeBarComparison.lean`, with `barCmpLift_covers`), between
`Q := completeStandardResolution k ↥H` and `P := completeStandardResolutionRestricted H`,
and at the coefficient functor `G := (linearYoneda k (Rep k ↥H)).obj B`.

This turns the residual bookkeeping factor into an explicit, recognisable
`homologyMap` (with degree `0, 1, -1` components given by
`barCmpLift_f_zero`/`barCmpLift_f_one`/`barCmpLift_f_negOne`), which the CRUX2
assembly can then cancel against the bar-side transport used in
`completeStandardHomComplexIsoGroupCohomology`.
-/

@[expose] public section

-- Route P (gate p15-finite-refactor-1-2-gate): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary
-- (Fintype.ofFinite; proof-irrelevance defeq).
attribute [local instance] Fintype.ofFinite

open CategoryTheory

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
variable (H : Subgroup G) [Finite ↥H]

/-- **CRUX2(b): the residual `homologyIsoOp` factor as an explicit `homologyMap`.**

The abstract homology transport
`CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
    (completeStandardResolutionRestricted H) (completeStandardResolution k ↥H) n`
that appears in the reduction of `tateSh_hom_comp_iso` equals the `homologyMap`
of the **explicit** identity-covering comparison lift `barCmpLift H`
(`CFT/Foundations/SubtypeBarComparison.lean`) — transported through the
contravariant `Hom_↥H(-, B)` functor `(linearYoneda k (Rep k ↥H)).obj B`.

This is the specialisation of `CompleteResolution.homologyIsoOp_hom_eq_of_covers`
to the concrete resolutions
`Q := completeStandardResolution k ↥H`, `P := completeStandardResolutionRestricted H`
and the concrete lift `barCmpLift H` (covering the identity by
`barCmpLift_covers`); it names exactly the data the CRUX2 assembly
(`foundations-10-2-5-1-1-2-1-3`) rewrites with, replacing the opaque `.choose`
lift baked into `homologyIsoOp` by the recognisable `barCmpLift`.

-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11) -/
theorem homologyIsoOp_restricted_std_eq_homologyMap_barCmpLift
    (B : Rep k ↥H) (n : ℤ) :
    (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
        (completeStandardResolutionRestricted (k := k) H)
        (completeStandardResolution k ↥H) n).hom
      = HomologicalComplex.homologyMap
          ((((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex _).map
            ((HomologicalComplex.opFunctor (Rep k ↥H) (ComplexShape.down ℤ)).map
              (barCmpLift H).op)) n :=
  CompleteResolution.homologyIsoOp_hom_eq_of_covers
    ((linearYoneda k (Rep k ↥H)).obj B)
    (completeStandardResolutionRestricted (k := k) H)
    (completeStandardResolution k ↥H) n
    (barCmpLift H) (barCmpLift_covers H)

/-! ### Deliverable-named handles for the reverse comparison map (task
`profinite-cohom-18-2-4-1-1-1-3-1-2-1-3-1-1-4-1-2-1-1-1-1-1`)

The reverse explicit identity-covering comparison chain map dual to the forward
`TateCohomology.f` (`CompleteResolutionComparisonExplicit.lean`) already exists as
the canonical explicit lift `barCmpLift` (`SubtypeBarComparison.lean`).  Per the
reuse policy it is *not* redefined here; the following are the exact
deliverable-named handles the parent CRUX2 assembly consumes (option (B)):

* `g`               — the reverse map `Q.complex ⟶ P.complex` (`= barCmpLift`);
* `covers_id_rev`   — its identity-covering property (`= barCmpLift_covers`);
* `homologyIsoOp_hom_eq_g_general` — the `.hom` handle, dual to the forward
  `homologyIsoOp_inv_eq_f_general`, in the `homologyMap … = (homologyIsoOp …).hom`
  orientation the parent naturality-transport step needs.
-/

/-- **Reverse explicit identity-covering comparison chain map** `g : Q.complex ⟶
P.complex` (`Q := completeStandardResolution k ↥H`,
`P := completeStandardResolutionRestricted H`), dual to the forward
`TateCohomology.f`.  Reuses the canonical explicit lift `barCmpLift`
(`SubtypeBarComparison.lean`); this is a re-export alias, not a new construction.

-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11) -/
noncomputable abbrev g :
    (completeStandardResolution k ↥H).complex ⟶
      (completeStandardResolutionRestricted (k := k) H).complex :=
  barCmpLift H

/-- **`g` covers the identity** (dual to `TateCohomology.covers_id`): the
augmentation and coaugmentation squares commute for `φ = 𝟙` in the reverse
direction.  Reuses `barCmpLift_covers`.

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
theorem covers_id_rev :
    (completeStandardResolution k ↥H).Covers
      (completeStandardResolutionRestricted (k := k) H) (𝟙 _) (g H) :=
  barCmpLift_covers H

/-- **The `.hom` handle for the middle transport factor `homologyIsoOp` at an
arbitrary degree `n`, read off the reverse explicit comparison map `g`.**  Dual to
the forward `homologyIsoOp_inv_eq_f_general`
(`CompleteResolutionComparisonExplicit.lean`): the induced homology map of `g.op`
under `Hom_{↥H}(-, B) = (linearYoneda k (Rep k ↥H)).obj B` at degree `n` equals
`(homologyIsoOp G P Q n).hom`, with `P := completeStandardResolutionRestricted H`,
`Q := completeStandardResolution k ↥H`.  This de-opacifies the `.hom` direction of
the transport (only the `.inv` direction previously had an explicit handle), which
the parent CRUX2 module-level Shapiro/Hom-duality assembly needs to transport
`resCoindYonedaIso_naturality` across the comparison-map square.  Proved via
`homologyIsoOp_hom_eq_of_covers` (through the existing barCmpLift specialisation).

-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11) -/
theorem homologyIsoOp_hom_eq_g_general (B : Rep k ↥H) (n : ℤ) :
    HomologicalComplex.homologyMap
        ((((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex _).map
          ((HomologicalComplex.opFunctor _ _).map (g H).op)) n
      = (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
          (completeStandardResolutionRestricted (k := k) H)
          (completeStandardResolution k ↥H) n).hom :=
  (homologyIsoOp_restricted_std_eq_homologyMap_barCmpLift H B n).symm

end TateCohomology
