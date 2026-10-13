/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroHomologyIsoOpCancel

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionTateBridgeCoind


/-!
# Foundations: WALL-2 handle — the restricted-op-complex `homologyIsoOp` factor
in the folded `completeStandardHomComplex`/`ComplexShape.up ℤ` form

blueprint.tex `foundations:restr-complete` (Lemma 1.19), `foundations:tate-def`
(Def. 1.11).

This module supplies the reusable functor/instance-level `up ℤ` relabel of the
**restricted-op-complex** `homologyIsoOp` factor that was missing at WALL 2 of
the positive-degree Tate/ordinary Shapiro glue `tateSh_hom_comp_iso`
(`CFT/Foundations/Shapiro.lean`) — see task
`foundations-10-2-5-2-1-1-1-1-1-1-2-1`.

## The seam

In the reduced CRUX-core goal the residual `homologyIsoOp` factor is

`CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
    (completeStandardResolutionRestricted H) (completeStandardResolution k ↥H) n`,

whose endpoint homology objects are the homology of
`(G.mapHomologicalComplex (ComplexShape.down ℤ).symm).obj (op ...)` — carried
over `(ComplexShape.down ℤ).symm`.  The adjacent middle pair
(`tateComplexStandardHomIso`) has already been reshaped onto the *folded*
`completeStandardHomComplex B` complex, which lives over `ComplexShape.up ℤ`
(`completeStandardHomComplex B = HomologicalComplex.reshape rfl (...)`).  The two
shapes are definitionally equal, but the synthesised `HasHomology` /
`homologyFunctor` instance paths differ, so the middle-pair
`Iso.inv_hom_id_assoc` cancellation refuses to fire under `instances`
transparency ("target expression is not type-correct under `instances`").

## The handle

`homologyIsoOp_restricted_std_hom_eq_homologyMap_up` ascribes the *same*
degree-`n` transported homology map with its **codomain the folded
`completeStandardHomComplex B`** (genuinely over `up ℤ`).  Concretely it exhibits
`(homologyIsoOp …).hom` as `HomologicalComplex.homologyMap (barCmpLiftHomComplexMapUp H B) n`,
where `barCmpLiftHomComplexMapUp` is the `HomologicalComplex.reshapeMap rfl`
relabel of the explicit `barCmpLift`-induced transport map onto the `up ℤ`
complexes.

Because `barCmpLiftHomComplexMapUp` is literally `reshapeMap rfl` of the
`(down ℤ).symm` transport map, `HomologicalComplex.homologyMap_reshapeMap_downSymm_up`
identifies the two homology maps by `rfl`, and the codomain of the relabel is
*syntactically* `completeStandardHomComplex B` — the very complex the reshaped
middle pair `tateComplexStandardHomIso` synthesises its homology over.  Unlike
`reshape`d *objects* (which are fresh structure literals whose defeq to the
op-complex only fires at `default` transparency), a `reshapeMap`-relabelled *map*
is genuinely a morphism between the `up ℤ` complexes at every transparency level,
so `rw`-ing this handle into the CRUX-core goal retypes the ambient composition
object on the std leg to the `up ℤ` folded form.

This is the functor/instance-level counterpart of the bare-iso `up ℤ` relabel
`CompleteResolution.homologyIsoOpUp`, which moves the *displayed head* onto
`up ℤ` but leaves the ambient homology functor on the unfolded `(down ℤ).symm`
op-complex.

## Scope note (coind leg)

This handle relabels the **std/restricted transport** leading factor.  The
*coind* leading factor `homologyMapIso (tateComplexCoindHomIso B) n` also lands
over `(down ℤ).symm` and must be relabelled in lockstep before the middle-pair
cancellation can fire; that factor is a genuinely harder residual seam (its
underlying chain map crosses the `up ℤ` ↔ `(down ℤ).symm` boundary, so no
`reshapeMap`-style genuinely-`up` relabel exists for it — see the task notes for
the recorded negative result).  It remains the outstanding obstruction of the
parent glue task `foundations-10-2-5-2-1-1-1-1-1-1-2`.
-/

@[expose] public section

-- Route P (gate p15-finite-refactor-1-2-gate): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary
-- (Fintype.ofFinite; proof-irrelevance defeq).

open CategoryTheory

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
variable (H : Subgroup G) [Finite ↥H] [DecidableEq ↥H]

/-- **The restricted-op Hom-complex, as a named `ComplexShape.up ℤ` complex.**

This is the folded `reshape rfl` of the `Hom_H(-, B)` complex over the
*restricted* complete standard resolution, but packaged as a *named* def whose
return type is `CochainComplex (ModuleCat k) ℤ` (i.e. genuinely over
`ComplexShape.up ℤ`).  The point of the wrapper is opacity: an *inline*
`HomologicalComplex.reshape rfl X` literal (with `X` over `(down ℤ).symm`) is a
shape-cast whose well-typedness needs the shape equality `rfl` to unfold —
which only fires at `default` transparency.  When such an inline literal sits at
the coind↔std seam of the CRUX-core composite, any `rw`/`kabstract` motive must
retype-check it under `instances` transparency and reports
"not type-correct under the `instances` transparency level" (the `reshape`'s
`(down ℤ).symm`-typed argument is fed where `up ℤ` is expected).  By routing
*both* seam factors (`barCmpLiftHomComplexMapUp`'s domain and
`tateComplexCoindHomComplexMapUp`'s codomain) through this single named def, the
seam object is an opaque `up ℤ` complex, so the middle-pair cancellation motive
is type-correct at `instances`. -/
--
-- NOTE (single source of truth): the *raw* `(down ℤ).symm`-shaped restricted
-- Hom-complex `Hom_H(Res X•, B)` already lives (unwrapped) as
-- `ContinuousCohomology.completeStandardHomComplexRestricted`.  This is a
-- genuinely *distinct* object — the folded `reshape rfl` variant over an opaque
-- named `up ℤ` complex, used purely for motive type-correctness at the coind↔std
-- seam — so it carries the distinct name `…Up` to avoid shadowing/ambiguity in
-- the downstream `TateCohomologyZeroCoind` module (which `open`s `TateCohomology`
-- and refers to the raw def unqualified).
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11)
@[implicit_reducible]
noncomputable def completeStandardHomComplexRestrictedUp (B : Rep k ↥H) :
    CochainComplex (ModuleCat k) ℤ :=
  HomologicalComplex.reshape (rfl : (ComplexShape.down ℤ).symm = ComplexShape.up ℤ)
    ((((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex (ComplexShape.down ℤ).symm).obj
      ((completeStandardResolutionRestricted (k := k) H).complex.op))

/-- **The `barCmpLift`-induced transported Hom-complex map, relabelled onto the
folded `completeStandardHomComplex`/`ComplexShape.up ℤ` complexes.**

Its codomain is *syntactically* the folded `completeStandardHomComplex B`
(`= HomologicalComplex.reshape rfl (...)`) that the reshaped middle pair
`tateComplexStandardHomIso B` synthesises its homology over; its domain is the
named `completeStandardHomComplexRestrictedUp H B`.  The defining term is
`HomologicalComplex.reshapeMap rfl` applied to the `(down ℤ).symm` transport map
`(G.mapHomologicalComplex _).map ((opFunctor _ _).map (barCmpLift H).op)`, so
degreewise components are unchanged and the shape is merely relabelled from
`(down ℤ).symm` to the definitionally-equal `up ℤ`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11)
@[implicit_reducible]
noncomputable def barCmpLiftHomComplexMapUp (B : Rep k ↥H) :
    completeStandardHomComplexRestrictedUp H B ⟶
      completeStandardHomComplex B :=
  HomologicalComplex.reshapeMap (rfl : (ComplexShape.down ℤ).symm = ComplexShape.up ℤ)
    ((((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex (ComplexShape.down ℤ).symm).map
      ((HomologicalComplex.opFunctor (Rep k ↥H) (ComplexShape.down ℤ)).map (barCmpLift H).op))

omit [DecidableEq G] [DecidableEq ↥H] in
/-- **WALL-2 handle: the restricted-op-complex `homologyIsoOp` factor in folded
`up ℤ` form.**  The abstract homology transport
`CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
    (completeStandardResolutionRestricted H) (completeStandardResolution k ↥H) n`
equals the `homologyMap` of `barCmpLiftHomComplexMapUp H B`, whose codomain is
the folded `completeStandardHomComplex B` over `ComplexShape.up ℤ`.

This is the functor/instance-level relabel that lets the std-leg middle-pair
seam become type-correct: after this rewrite the std leg's homology is
synthesised over the *same* `up ℤ` folded complex as the reshaped
`tateComplexStandardHomIso` middle pair.

Proof: `homologyIsoOp_restricted_std_eq_homologyMap_barCmpLift` gives the RHS as
the `homologyMap` of the `(down ℤ).symm` transport map; `barCmpLiftHomComplexMapUp`
is `HomologicalComplex.reshapeMap rfl` of exactly that map, so
`homologyMap_reshapeMap_downSymm_up` identifies the two homology maps by `rfl`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11)
theorem homologyIsoOp_restricted_std_hom_eq_homologyMap_up (B : Rep k ↥H) (n : ℤ) :
    (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
        (completeStandardResolutionRestricted (k := k) H)
        (completeStandardResolution k ↥H) n).hom
      = HomologicalComplex.homologyMap (barCmpLiftHomComplexMapUp H B) n := by
  rw [homologyIsoOp_restricted_std_eq_homologyMap_barCmpLift]
  exact (HomologicalComplex.homologyMap_reshapeMap_downSymm_up _ n).symm

attribute [local instance] Fintype.ofFinite in
/-- **The coind Tate/restricted-Hom iso, as a genuine `up ℤ` chain map with a
folded `reshape rfl` codomain.**

Unlike the std leg (`barCmpLiftHomComplexMapUp`), the coind chain map
`(tateComplexCoindHomIso B).hom` is *cross-shape*: its domain `tateComplex
(coind B)` is over `ComplexShape.up ℤ`, while its codomain — the `Hom_H(-, B)`
complex over the restricted op-complex — prints over the definitionally-equal
`(ComplexShape.down ℤ).symm`.  So `reshapeMap rfl` (which needs *both* endpoints
over the same shape) does **not** apply to it.

Instead we reshape the **codomain only**: `HomologicalComplex.reshape rfl X` is a
fresh literal *also* over `up ℤ` with the *same* degreewise objects and
differentials as `X`, so the degreewise components of `(tateComplexCoindHomIso
B).hom` are reused verbatim (`reshape` changes neither objects nor components),
and the commutativity squares transport across the `rfl` shape identity.  Both
endpoints of the resulting map are genuinely over `up ℤ`, so it is a bona fide
morphism at every transparency level — the codomain analogue of the std leg's
`reshapeMap rfl` transport. -/
-- blueprint.tex foundations:tate-def (Def. 1.11), foundations:restr-complete (Lemma 1.19)
@[implicit_reducible]
noncomputable def tateComplexCoindHomComplexMapUp (B : Rep k ↥H) :
    tateComplex (Rep.coind H.subtype B : Rep.{u, u, u} k G) ⟶
      completeStandardHomComplexRestrictedUp H B where
  f i := (tateComplexCoindHomIso B).hom.f i
  comm' i j hij := (tateComplexCoindHomIso B).hom.comm' i j hij

omit [Finite ↥H] [DecidableEq ↥H] in
attribute [local instance] Fintype.ofFinite in
/-- **WALL-2 handle: the coind leading factor in folded `up ℤ` form.**

The wrapped coind leading factor `(homologyMapIso (tateComplexCoindHomIso B)
n).hom` equals the `homologyMap` of `tateComplexCoindHomComplexMapUp H B`, whose
codomain is the folded `reshape rfl (...)` op-complex over `ComplexShape.up ℤ` —
syntactically `barCmpLiftHomComplexMapUp H B`'s domain.  Together with the std
leg's `homologyIsoOp_restricted_std_hom_eq_homologyMap_up`, this retypes *both*
leading factors of the reduced CRUX-core goal of `tateSh_hom_comp_iso` onto
genuine `up ℤ` `homologyMap`s, so the middle-pair `Iso.inv_hom_id`-style
cancellation `homologyMap_tateComplexStandardHomIso_inv_hom_id` becomes
type-correct under `instances` transparency.

Proof: `homologyMapIso … n).hom` is by `@[simps]` the `homologyMap` of the
underlying iso `.hom`, and `tateComplexCoindHomComplexMapUp` reuses exactly the
same degreewise components (`reshape` changes neither objects nor components nor
the homology computed from them, and `up ℤ` / `(down ℤ).symm` are defeq), so the
two `homologyMap`s are equal by `rfl`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11), foundations:restr-complete (Lemma 1.19)
theorem homologyMapIso_tateComplexCoindHomIso_hom_eq_homologyMap_up (B : Rep k ↥H) (n : ℤ) :
    (HomologicalComplex.homologyMapIso (tateComplexCoindHomIso B) n).hom
      = HomologicalComplex.homologyMap (tateComplexCoindHomComplexMapUp H B) n :=
  rfl

end TateCohomology
