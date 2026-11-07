/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroResidual

public import CFT.RepresentationTheory.Homological.TateCohomology.TateChangeOfGroup

public import CFT.RepresentationTheory.Homological.TateCohomology.CorestrictionTransferAssembly


/-!
# Foundations: Tate ↔ ordinary restriction/corestriction bridges (Prop. 1.20)

blueprint.tex `foundations:tate-cor-res` (Prop. 1.20); `foundations:restr-complete`
(Lemma 1.19); `foundations:shapiro` (Prop. 1.13).

This module hosts the positive-degree agreement statements between the chapter-local
Tate restriction/corestriction (`tateRes` / `tateCor`) and Mathlib's ordinary
group-cohomology restriction/corestriction (`TateCohomology.res` / `cor`),
together with the Tate–Shapiro compatibility lemma
`tateCohomologyCoindIso_comp_isoGroupCohomology` they all rest on.

These theorems were relocated here from `TateChangeOfGroup.lean` (the res side) and
`CorestrictionTransferAssembly.lean` (the cor side).  The reason is import discipline:
the substantive proof of `tateCohomologyCoindIso_comp_isoGroupCohomology` is the
positive-degree Tate/ordinary Shapiro bridge `tateSh_hom_comp_iso`
(`CFT/Foundations/ShapiroResidual.lean`), whose own proof consumes the Shapiro
resolution-comparison machinery that imports `TateChangeOfGroup`.  The compatibility
lemma therefore cannot be closed in `TateChangeOfGroup` without a circular import; it
(and every downstream res/cor-agreement statement that consumed it) lives here, the
first module in the chain that sees both `tateSh_hom_comp_iso` and the chain-level
`restrictedRes` / `restrictedCor` naturality data.  This is a pure relocation: the
statements are byte-identical to their previous homes and every consumer merely picks
up this module by import.
-/

@[expose] public section

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

open CategoryTheory Rep Representation
/-- **Compatibility of the Tate–Shapiro isomorphism with Mathlib's ordinary
group-cohomology Shapiro isomorphism** (`foundations:tate-cor-res`, Prop. 1.20;
`foundations:restr-complete`, Lemma 1.19).  In positive degree `n ≥ 1`, the
chapter-local Tate–Shapiro isomorphism `tateCohomologyCoindIso`
(`Ĥⁿ(G, Coind^{↥H}_G B) ≅ Ĥⁿ(H, B)`, assembled from
`CompleteResolution.homologyIsoOp` plus the two chain bridges
`tateComplexCoindHomIso` / `tateComplexStandardHomIso`) agrees, after transport
along the comparison isomorphisms `tateCohomologyIsoGroupCohomology` (`Ĥⁿ ≅ Hⁿ`)
at both ends, with Mathlib's ordinary group-cohomology Shapiro isomorphism
`groupCohomology.coindIso B n` (`Hⁿ(G, Coind^{↥H}_G B) ≅ Hⁿ(H, B)`).

This is STEP 2a of the `tateCor_iso_bridge` proof: it lets the corestriction
bridge be reduced to the classical group-cohomology corestriction = transfer
identity via Shapiro.  The two Shapiro isomorphisms are built from *different*
resolutions (the complete standard resolution vs. Mathlib's bar resolution), so
the identification needs a resolution-comparison argument, supplied by the
positive-degree Tate/ordinary Shapiro bridge `tateSh_hom_comp_iso`
(`CFT/Foundations/ShapiroResidual.lean`), which is definitionally this statement
(`tateSh = tateCohomologyCoindIso`, `sh = groupCohomology.coindIso`). -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20); foundations:restr-complete (Lemma 1.19)
theorem tateCohomologyCoindIso_comp_isoGroupCohomology {H : Subgroup G} [Finite ↥H]
    (B : Rep k ↥H) (n : ℕ) [NeZero n] :
    (tateCohomologyCoindIso B (n : ℤ)).hom
        ≫ (tateCohomologyIsoGroupCohomology B n).hom
      = (tateCohomologyIsoGroupCohomology (Rep.coind H.subtype B) n).hom
          ≫ (groupCohomology.coindIso B n).hom :=
  -- `tateSh H B n = tateCohomologyCoindIso B n` and `sh H B n = groupCohomology.coindIso B n`
  -- definitionally, so the reusable Shapiro bridge closes this directly.
  tateSh_hom_comp_iso H B n

/-- **Ordinary (bar-resolution) Shapiro transport as a genuine cochain map**
(`foundations:shapiro`, Prop. 1.13; `foundations:tate-cor-res`, Prop. 1.20).  The
chain map `inhomogeneousCochains (Coind_H^G B) ⟶ inhomogeneousCochains B` that
realises Mathlib's ordinary group-cohomology Shapiro isomorphism
`groupCohomology.coindIso B n` on `homologyMap` (see
`coindIso_zero_eq_homologyMap_coindBarShapiroCochainMap`).

Unlike `groupCohomology.coindIso` itself — which routes through `Ext` and the
abstract resolution-comparison `groupCohomologyIso` — this is a bona fide chain
map between the two inhomogeneous-cochain complexes, so `homologyι_naturality`
applies to it.  It is assembled from `shPhi` (`inhomogeneousCochainsIso` followed
by the `Res ⊣ Coind` hom-adjunction iso), the bar ↔ restricted-bar
resolution-comparison precomposition `linYonedaPrecomp` along the EXPLICIT
identity-covering comparison lift `barChangeOfGroupChainMap H`, and
`(inhomogeneousCochainsIso B).inv`.  (Routing through the explicit lift rather
than the opaque `ProjectiveResolution.lift` keeps the degree-`0` value on the bar
generator computable; the homology map is unchanged by
`groupCohomologyIso_comparison_eq_homologyMap`.) -/
-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:tate-cor-res (Prop. 1.20)
@[implicit_reducible]
noncomputable def coindBarShapiroCochainMap {H : Subgroup G} [Finite ↥H]
    (B : Rep k ↥H) :
    groupCohomology.inhomogeneousCochains (Rep.coind H.subtype B : Rep.{u, u, u} k G) ⟶
      groupCohomology.inhomogeneousCochains B :=
  shPhi H B ≫
    linYonedaPrecomp (Rep.barResolution k ↥H) (shRes H)
        (barChangeOfGroupChainMap H) B ≫
      (groupCohomology.inhomogeneousCochainsIso B).inv

-- `groupCohomology` is `@[implicit_reducible]` upstream (Mathlib v4.36); seal retired.
attribute [local implicit_reducible] Rep.barResolution HomologicalComplex.homologyMapIso in
omit [Finite G] in
/-- **The degree-`0` ordinary Shapiro transport realises `coindIso B 0` on
homology** (`foundations:shapiro`, Prop. 1.13).  Mathlib's `groupCohomology.coindIso
B 0`, which is defined via `Ext`/`groupCohomologyIso`, equals the `homologyMap` of
the genuine cochain map `coindBarShapiroCochainMap B`.  This is what lets the
RHS's `coindIso` be pushed through `homologyι` in
`tateCohomologyCoindIso_zero_opcyclesSeam`.

Proof: unfold `coindIso` via `coindIso_hom_eq_shPhi`
(`= homologyMap (shPhi H B) 0 ≫ (groupCohomologyIso B 0 (shRes H)).inv`); rewrite
the `groupCohomologyIso` inverse as a `homologyMap` composite using the
resolution comparison `groupCohomologyIso_comparison_eq_homologyMap` (with the
EXPLICIT identity-covering comparison lift `barChangeOfGroupChainMap H`, whose
degree-`0` augmentation compatibility is `barChangeOfGroupChainMap_lifts_id`;
the handle applies to any identity-covering lift, so the homology map is
independent of the choice) followed by
`groupCohomologyIso_barResolution_hom` for the bar-resolution leg; then fold the
three `homologyMap` factors into one via `homologyMap_comp`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13)
theorem coindIso_zero_eq_homologyMap_coindBarShapiroCochainMap {H : Subgroup G}
    [Finite ↥H] (B : Rep k ↥H) :
    (groupCohomology.coindIso B 0).hom
      = HomologicalComplex.homologyMap (coindBarShapiroCochainMap B) 0 := by
  rw [coindIso_hom_eq_shPhi]
  -- Use the EXPLICIT identity-covering comparison lift `barChangeOfGroupChainMap H`
  -- (bar → shRes, `barChangeOfGroupChainMap_lifts_id`) rather than the opaque
  -- `ProjectiveResolution.lift`; the resolution-comparison handle
  -- `groupCohomologyIso_comparison_eq_homologyMap` applies to any lift covering the
  -- identity augmentation, so the homology map is unchanged.
  have hcomm : (barChangeOfGroupChainMap H).f 0 ≫ (shRes H).π.f 0
      = (Rep.barResolution k ↥H).π.f 0 :=
    barChangeOfGroupChainMap_lifts_id H
  have hcmp := groupCohomologyIso_comparison_eq_homologyMap B
    (Rep.barResolution k ↥H) (shRes H)
    (barChangeOfGroupChainMap H)
    hcomm 0
  have hinv : (groupCohomologyIso B 0 (shRes H)).inv
      = HomologicalComplex.homologyMap
            (linYonedaPrecomp (Rep.barResolution k ↥H) (shRes H)
              (barChangeOfGroupChainMap H) B) 0
          ≫ (groupCohomologyIso B 0 (Rep.barResolution k ↥H)).inv := by
    rw [← hcmp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hbar : (groupCohomologyIso B 0 (Rep.barResolution k ↥H)).inv
      = HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso B).inv 0 := by
    have h1 : groupCohomologyIso B 0 (Rep.barResolution k ↥H)
        = HomologicalComplex.homologyMapIso (groupCohomology.inhomogeneousCochainsIso B) 0 :=
      Iso.ext (groupCohomologyIso_barResolution_hom B 0)
    rw [h1]
    rfl
  have hsplit : HomologicalComplex.homologyMap (coindBarShapiroCochainMap B) 0
      = HomologicalComplex.homologyMap (shPhi H B) 0 ≫
          HomologicalComplex.homologyMap
              (linYonedaPrecomp (Rep.barResolution k ↥H) (shRes H)
                (barChangeOfGroupChainMap H) B) 0 ≫
            HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso B).inv 0 := by
    simp only [coindBarShapiroCochainMap, HomologicalComplex.homologyMap_comp]
  rw [hinv, hbar, hsplit]

attribute [local instance] Fintype.ofFinite in
set_option backward.isDefEq.respectTransparency false in
/-- **Explicit degree-`0` evaluation of the coinduced Tate transport `κ`**
(`foundations:tate-cor-res`, Prop. 1.20; `foundations:restr-complete`, Lemma 1.19).
The chapter-local coinduced Tate transport
`κ = tateComplexCoindHomComplexMapUp H B ≫ barCmpLiftHomComplexMapUp H B ≫
(tateComplexStandardHomIso B).inv` (`tateComplex (Coind^{↥H}_G B) ⟶ tateComplex B`),
read at degree `0` into the complete-standard Hom picture via
`(inhomogeneousCochainsStandardHomIso B).hom.f 0`, sends a Tate `0`-cochain
`φ : (tateComplex (Coind^{↥H}_G B)).X 0` (a function `(Fin 0 → G) → Coind^{↥H}_G B`)
to the `↥H`-map `X₀(↥H) ⟶ B` whose value on the standard generator
`Finsupp.single g a` (`g : Fin 1 → ↥H`, `a : k`) is
`a • ((φ default : Coind^{↥H}_G B).val) (↑(g 0))`, i.e. `a` times the value of the
coinduced-module function `φ default : G → B` at the coset representative `↑(g 0)`.

This is the Tate side of the degree-`0` Shapiro-transport comparison feeding the
assembly of `tateCoindStd_barShapiro_opcyclesSeam_component` (task
`cup-8-3-1-1-1-1-1-1-1-3`): the analogue read-off on the Tate/complete-standard
resolution of the bar-side `(coindBarShapiroCochainMap B).f 0` evaluation.

Proof: (1) cancel the outer iso `(tateComplexStandardHomIso B).inv` against the
reading `(inhomogeneousCochainsStandardHomIso B).hom = (tateComplexStandardHomIso
B).hom` (`Iso.inv_hom_id` at degree `0`), leaving
`(barCmpLiftHomComplexMapUp H B).f 0 ((tateComplexCoindHomComplexMapUp H B).f 0 φ)`;
(2) read off the two degree-`0` legs (both `rfl`): `barCmpLiftHomComplexMapUp`
is precomposition by `barCmpLift.f 0 = barCmpComponent H 0`
(`barCmpComponent_hom_single` sends `single g a ↦ single (H.subtype ∘ g) a`), and
`tateComplexCoindHomComplexMapUp.f 0` factors as the standard bridge at `coind B`
followed by the `Res ⊣ Coind` adjunction inverse `resCoindHomEquiv.symm`
(evaluation of the coinduced function at `1`, via `resCoindYonedaIso`); (3) the
standard-bridge value is `inhomogeneousCochainsStandardHomIso_hom_f_zero_single`
at group `G`, module `Coind^{↥H}_G B`, and the coind action evaluated at `1`
reduces `((coind ρ)(↑(g 0)) (φ default)) 1` to `(φ default).val (↑(g 0))`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20), foundations:restr-complete (Lemma 1.19)
--   Tate-side degree-0 Shapiro transport read-off (feeds cup-8-3-1-1-1-1-1-1-1-3)
theorem tateCoindStd_transport_hom_f_zero_single [DecidableEq G] {H : Subgroup G}
    [Finite ↥H] [DecidableEq ↥H] (B : Rep k ↥H)
    (φ : (tateComplex (Rep.coind H.subtype B : Rep.{u, u, u} k G)).X 0)
    (g : Fin 1 → ↥H) (a : k) :
    (Rep.Hom.hom ((inhomogeneousCochainsStandardHomIso B).hom.f 0
        ((tateComplexCoindHomComplexMapUp H B ≫ barCmpLiftHomComplexMapUp H B
          ≫ (tateComplexStandardHomIso B).inv).f 0 φ))).toLinearMap (MonoidAlgebra.single g a)
      = a • (((φ (default : Fin 0 → G)).val) ((g 0 : G))) := by
  have hpos : (inhomogeneousCochainsStandardHomIso B).hom.f 0
      = (tateComplexStandardHomIso B).hom.f 0 := rfl
  -- Degree-`0` `Iso.inv_hom_id`: `(tateComplexStandardHomIso B).inv.f 0` cancels
  -- against `(inhomogeneousCochainsStandardHomIso B).hom.f 0`.
  have hid : (tateComplexStandardHomIso B).inv.f 0 ≫ (tateComplexStandardHomIso B).hom.f 0
        = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]
  have hcan : ∀ y, (tateComplexStandardHomIso B).hom.f 0
        ((tateComplexStandardHomIso B).inv.f 0 y) = y := by
    intro y
    have := congrArg (fun m => (ModuleCat.Hom.hom m) y) hid
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.id_apply] using this
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at *
  rw [hpos]
  -- `erw`: `rw [hcan]` finds no occurrence (the goal's argument carries the
  -- `inhomogeneousCochainsStandardHomIso` carrier, not `hcan`'s).
  erw [hcan]
  -- Read off the two remaining degree-`0` legs (both definitional).
  rw [show ModuleCat.Hom.hom ((barCmpLiftHomComplexMapUp H B).f 0)
        (ModuleCat.Hom.hom ((tateComplexCoindHomComplexMapUp H B).f 0) φ)
      = (barCmpLift H).f 0 ≫ (Rep.resCoindHomEquiv.{u, u, u, u} H.subtype
          ((completeStandardResolution k G).complex.X 0) B).symm
          ((tateComplexStandardHomIso (Rep.coind H.subtype B : Rep.{u, u, u} k G)).hom.f 0 φ)
      from rfl]
  -- `erw`: `rw` finds no occurrence of these LHSs (`Rep.Hom`/`IntertwiningMap` coercions).
  rw [Rep.hom_comp_toLinearMap, LinearMap.comp_apply, barCmpLift_f_zero,
    Representation.IntertwiningMap.toLinearMap_apply]
  erw [barCmpComponent_hom_single]
  -- `resCoindHomEquiv.symm` is evaluation of the coinduced function at `1`.
  change (((((tateComplexStandardHomIso (Rep.coind H.subtype B : Rep.{u, u, u} k G)).hom.f 0 φ).hom
          (MonoidAlgebra.single (⇑H.subtype ∘ g) a) :
            (Rep.coind H.subtype B : Rep.{u, u, u} k G).V) : G → B) 1)
      = a • (((φ (default : Fin 0 → G)).val) ((g 0 : G)))
  have hval := inhomogeneousCochainsStandardHomIso_hom_f_zero_single
    (Rep.coind H.subtype B : Rep.{u, u, u} k G) φ (⇑H.subtype ∘ g) a
  simp only [Function.comp_apply] at hval
  -- `erw`: `rw [hval]` finds no occurrence (`hval`'s LHS is the `toLinearMap` spelling).
  erw [hval]
  simp [Representation.coind]

attribute [local instance] Fintype.ofFinite in
/-- **Value-at-`default` of the coinduced Tate transport `κ` at degree `0`**
(`foundations:tate-cor-res`, Prop. 1.20).  Consequence of
`tateCoindStd_transport_hom_f_zero_single` combined with the general degree-`0`
standard-bridge evaluation `inhomogeneousCochainsStandardHomIso_hom_f_zero_single`
(at group `↥H`, module `B`).  A degree-`0` cochain `c : (inhomogeneousCochains
B).X 0` is a function `(Fin 0 → ↥H) → B` and is therefore uniquely determined by
its value `c default ∈ B`; this lemma pins that value down for `c = κ.f 0 φ`:

  `(κ.f 0 φ) default = (φ default).val 1`,

i.e. the value of the coinduced-module function `φ default : G → B` at `1 ∈ G`.

Proof: read the general standard-bridge evaluation and the Tate-side evaluation
`tateCoindStd_transport_hom_f_zero_single` both at the generator
`Finsupp.single (fun _ => (1 : ↥H)) (1 : k)`.  The former gives
`1 • B.ρ 1 ((κ.f 0 φ) default) = (κ.f 0 φ) default`, the latter gives
`1 • (φ default).val ↑(1 : ↥H) = (φ default).val 1`; equating the shared LHS
closes the goal.

This is the *Tate half* of the degree-`0` value-at-`default` comparison feeding
the assembly `tateCoindStd_barShapiro_opcyclesSeam_component`
(`cup-8-3-1-1-1-1-1-1-1-3`); the bar half is the analogous value-at-`default` of
`(coindBarShapiroCochainMap B).f 0 φ`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — Tate-side degree-0 value at default
theorem tateCoindStd_transport_f_zero_default [DecidableEq G] {H : Subgroup G}
    [Finite ↥H] [DecidableEq ↥H] (B : Rep k ↥H)
    (φ : (tateComplex (Rep.coind H.subtype B : Rep.{u, u, u} k G)).X 0) :
    ((tateComplexCoindHomComplexMapUp H B ≫ barCmpLiftHomComplexMapUp H B
          ≫ (tateComplexStandardHomIso B).inv).f 0 φ) (default : Fin 0 → ↥H)
      = ((φ (default : Fin 0 → G)).val) (1 : G) := by
  have h1 := inhomogeneousCochainsStandardHomIso_hom_f_zero_single B
    ((tateComplexCoindHomComplexMapUp H B ≫ barCmpLiftHomComplexMapUp H B
        ≫ (tateComplexStandardHomIso B).inv).f 0 φ) (fun _ => (1 : ↥H)) (1 : k)
  have h2 := tateCoindStd_transport_hom_f_zero_single B φ (fun _ => (1 : ↥H)) (1 : k)
  rw [h2] at h1
  simpa using h1.symm

set_option backward.isDefEq.respectTransparency false in
omit [Finite G] in
/-- **Degree-`0` `H`-hom underlying the bar-resolution Shapiro transport.**
Collapsing the outer `(inhomogeneousCochainsIso B)` leg of
`coindBarShapiroCochainMap B` at degree `0`, the value on a `0`-cochain `φ` of the
coinduced module is the `H`-hom `(barResolution k ↥H).complex.X 0 ⟶ B` obtained by
precomposing the `Res ⊣ Coind` transported free-lift of `φ` along the EXPLICIT
identity-covering comparison lift `barChangeOfGroupChainMap H`:

  `(barChangeOfGroupChainMap H).f 0 ≫ (resCoindHomEquiv …).symm ((freeLiftLEquiv …).symm φ)`.

This is the bar-side analogue of the complete-standard bridge
`inhomogeneousCochainsStandardHomIso_hom_f_zero_single`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — degree-0 bar Shapiro H-hom
theorem inhomogeneousCochainsIso_hom_f_zero_coindBarShapiroCochainMap
    {H : Subgroup G} [Finite ↥H] (B : Rep k ↥H)
    (φ : (groupCohomology.inhomogeneousCochains
        (Rep.coind H.subtype B : Rep.{u, u, u} k G)).X 0) :
    ((groupCohomology.inhomogeneousCochainsIso B).hom.f 0).hom
        (((coindBarShapiroCochainMap B).f 0).hom φ)
      = (barChangeOfGroupChainMap H).f 0
          ≫ (Rep.resCoindHomEquiv H.subtype (Rep.free k G (Fin 0 → G)) B).symm
              ((Rep.freeLiftLEquiv k G (Fin 0 → G) (Rep.coind H.subtype B)).symm φ) := by
  -- Expand `coindBarShapiroCochainMap.f 0` as the composite of its three legs.
  have hf : ((coindBarShapiroCochainMap B).f 0).hom φ
      = ((groupCohomology.inhomogeneousCochainsIso B).inv.f 0).hom
          (((linYonedaPrecomp (Rep.barResolution k ↥H) (shRes H)
              (barChangeOfGroupChainMap H) B).f 0).hom
            (((shPhi H B).f 0).hom φ)) := by
    rw [coindBarShapiroCochainMap]
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    rfl
  rw [hf]
  -- Cancel the outer `hom.f 0 ∘ inv.f 0 = id`.
  have hround : ∀ w : (Rep.barResolution k ↥H).complex.X 0 ⟶ B,
      ((groupCohomology.inhomogeneousCochainsIso B).hom.f 0).hom
          (((groupCohomology.inhomogeneousCochainsIso B).inv.f 0).hom w) = w := by
    intro w
    have hid := HomologicalComplex.congr_hom
      (groupCohomology.inhomogeneousCochainsIso B).inv_hom_id 0
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f] at hid
    have hid' := congrArg ModuleCat.Hom.hom hid
    rw [ModuleCat.hom_comp, ModuleCat.hom_id] at hid'
    exact congrFun (congrArg DFunLike.coe hid') w
  rw [hround, linYonedaPrecomp_f_hom_apply]
  -- Identify `shPhi.f 0 φ` with the `Res ⊣ Coind` transport of the free-lift of `φ`.
  have hshphi : ((shPhi H B).f 0).hom φ
      = (Rep.resCoindHomEquiv H.subtype (Rep.free k G (Fin 0 → G)) B).symm
          (((groupCohomology.inhomogeneousCochainsIso
              (Rep.coind H.subtype B : Rep.{u, u, u} k G)).hom.f 0).hom φ) := by
    simp only [shPhi, Iso.trans_hom, Iso.symm_hom, HomologicalComplex.comp_f,
      groupCohomology.linearYonedaObjResProjectiveResolutionIso,
      HomologicalComplex.Hom.isoOfComponents_inv_f, LinearEquiv.toModuleIso_inv]
    rfl
  rw [hshphi]
  -- The forward `inhomogeneousCochainsIso` component is `freeLiftLEquiv.symm`.
  have hforward : ((groupCohomology.inhomogeneousCochainsIso
        (Rep.coind H.subtype B : Rep.{u, u, u} k G)).hom.f 0).hom φ
      = (Rep.freeLiftLEquiv k G (Fin 0 → G)
          (Rep.coind H.subtype B : Rep.{u, u, u} k G)).symm φ := rfl
  rw [hforward]

omit [Finite G] in
/-- **Degree-`0` bar-resolution Shapiro transport on a standard generator.**  The
degree-`0` `H`-hom of `inhomogeneousCochainsIso_hom_f_zero_coindBarShapiroCochainMap`,
evaluated on the standard generator `Finsupp.single g a` of the degree-`0` bar
module, is the evaluation-at-`1` of the coinduced free-lift of `φ` at
`(barChangeOfGroupChainMap H).f 0 (single g a)`:

  `((freeLiftLEquiv … φ).symm ((barChangeOfGroupChainMap H).f 0 (single g a)) : Coind B) 1`.

Here `barChangeOfGroupChainMap H` is the EXPLICIT identity-covering comparison
chain map (bar of `↥H` → `shRes H`), with computable generator formula
`barChangeOfGroupChainMap_gen` and degree-`0` augmentation compatibility
`barChangeOfGroupChainMap_lifts_id`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — degree-0 bar Shapiro on single g a
theorem coindBarShapiroCochainMap_hom_f_zero_single
    {H : Subgroup G} [Finite ↥H] (B : Rep k ↥H)
    (φ : (groupCohomology.inhomogeneousCochains
        (Rep.coind H.subtype B : Rep.{u, u, u} k G)).X 0)
    (x : Fin 0 → ↥H) (h : ↥H) (a : k) :
    (Rep.Hom.hom (((groupCohomology.inhomogeneousCochainsIso B).hom.f 0).hom
        (((coindBarShapiroCochainMap B).f 0).hom φ))).toLinearMap
        (Finsupp.single x (MonoidAlgebra.single h a))
      = ((((Rep.freeLiftLEquiv k G (Fin 0 → G)
              (Rep.coind H.subtype B : Rep.{u, u, u} k G)).symm φ).hom
            ((Rep.Hom.hom ((barChangeOfGroupChainMap H).f 0)).toLinearMap
              (Finsupp.single x (MonoidAlgebra.single h a))) : Rep.coind H.subtype B) : G → B) 1 :=
                by
  rw [inhomogeneousCochainsIso_hom_f_zero_coindBarShapiroCochainMap]
  -- Evaluate the composite `H`-hom on the generator; `resCoindHomEquiv.symm` is eval-at-`1`.
  rfl

omit [Finite G] in
/-- **Value-at-`default` of the bar-resolution Shapiro transport at degree `0`**
(`foundations:tate-cor-res`, Prop. 1.20; `foundations:shapiro`, Prop. 1.13).  A
degree-`0` cochain of `B` is a function `(Fin 0 → ↥H) → B`, hence determined by its
value at `default`; this pins that value for the ordinary bar-resolution Shapiro
transport `(coindBarShapiroCochainMap B).f 0 φ`.  It is the evaluation-at-`1` of
the coinduced free-lift of `φ` applied to the EXPLICIT comparison lift
`barChangeOfGroupChainMap H` of the bar augmentation generator
`single default (single 1 1)`:

  `((freeLiftLEquiv … φ).symm ((barChangeOfGroupChainMap H).f 0
      (single default (single 1 1))) : Coind B) 1`.

This is the bar analogue, placed UPSTREAM of the assembly, of the Tate-side
`tateCoindStd_transport_f_zero_default` (which gives `(φ default).val 1` exactly).
Crucially the residual atom `(barChangeOfGroupChainMap H).f 0 (single default
(single 1 1))` is now COMPUTABLE (`barChangeOfGroupChainMap_gen`:
`↦ single (H.subtype ∘ default) (single 1 1) = single default (single 1 1)` on
`Fin 0`), so the *difference* from the Tate value is `0 ∈ Set.range B.ρ.norm`
(`coindBarShapiroCochainMap_f_zero_default_sub_mem`).  This replaces the earlier
routing through the opaque `ProjectiveResolution.lift` (`Projective.factorThru`,
whose value is an inaccessible `Classical.choose`); the homology map is unchanged
by `groupCohomologyIso_comparison_eq_homologyMap` since both lifts cover `𝟙`.

Proof: read the forward `inhomogeneousCochainsIso B` at the bar generator
(`freeLiftLEquiv` round-trip: a degree-`0` cochain is recovered from its bar hom by
evaluation at `single default (single 1 1)`), then apply
`coindBarShapiroCochainMap_hom_f_zero_single` at `x = default`, `h = 1`, `a = 1`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — bar-side degree-0 value at default
theorem coindBarShapiroCochainMap_f_zero_default {H : Subgroup G} [Finite ↥H]
    (B : Rep k ↥H)
    (φ : (groupCohomology.inhomogeneousCochains
        (Rep.coind H.subtype B : Rep.{u, u, u} k G)).X 0) :
    (((coindBarShapiroCochainMap B).f 0).hom φ) (default : Fin 0 → ↥H)
      = ((((Rep.freeLiftLEquiv k G (Fin 0 → G)
              (Rep.coind H.subtype B : Rep.{u, u, u} k G)).symm φ).hom
            ((Rep.Hom.hom ((barChangeOfGroupChainMap H).f 0)).toLinearMap
              (Finsupp.single (default : Fin 0 → ↥H) (MonoidAlgebra.single (1 : ↥H) 1)))
                : Rep.coind H.subtype B) : G → B) 1 := by
  -- A degree-`0` cochain is recovered from its bar hom by evaluation at the generator.
  have hgen : (((coindBarShapiroCochainMap B).f 0).hom φ) (default : Fin 0 → ↥H)
      = (Rep.Hom.hom (((groupCohomology.inhomogeneousCochainsIso B).hom.f 0).hom
          (((coindBarShapiroCochainMap B).f 0).hom φ))).toLinearMap
          (Finsupp.single (default : Fin 0 → ↥H) (MonoidAlgebra.single (1 : ↥H) 1)) :=
    (congrFun (LinearEquiv.apply_symm_apply (Rep.freeLiftLEquiv k ↥H (Fin 0 → ↥H) B)
      (((coindBarShapiroCochainMap B).f 0).hom φ)) (default : Fin 0 → ↥H)).symm
  rw [hgen, coindBarShapiroCochainMap_hom_f_zero_single B φ (default : Fin 0 → ↥H) (1 : ↥H) (1 : k)]

/-- **Bar-side degree-`0` value-at-`default` agrees with the Tate value modulo the
norm image** (`foundations:tate-cor-res`, Prop. 1.20; degree-`0` seam residual).
The value at `default` of the ordinary bar-resolution Shapiro transport
`(coindBarShapiroCochainMap B).f 0 φ` differs from the Tate-side value
`(φ default).val 1` (`tateCoindStd_transport_f_zero_default`) by an element of
`Set.range B.ρ.norm` (`B.ρ.norm = ∑_{h ∈ ↥H} B.ρ h`, which through
`cochainsIso₀`/`tateComplex_d_neg_one` is exactly the incoming Tate differential
`Rep.tateNorm B` into degree `0`).  This is the bar half of the degree-`0`
value-at-`default` comparison feeding the assembly
`tateCoindStd_barShapiro_opcyclesSeam_component` (`cup-8-3-1-1-1-1-1-1-1-3`): it is
exactly the membership `(κ.f 0 φ - g.f 0 φ) default ∈ Set.range B.ρ.norm` that makes
the two transports agree after `pOpcycles (tateComplex B) 0`.

After `coindBarShapiroCochainMap_f_zero_default` and
`Rep.freeLiftLEquiv`-round-trip on the Tate value, the goal is the pure crux: the
eval-at-`1` of the coinduced free-lift `L = (freeLiftLEquiv …).symm φ` applied to
the two arguments `(barChangeOfGroupChainMap H).f 0 (single default (single 1 1))`
and `single default (single 1 1)` differs by a norm-image element.  Because the
transport now routes through the EXPLICIT comparison lift
`barChangeOfGroupChainMap H` (rather than the opaque `ProjectiveResolution.lift`),
the first argument is COMPUTABLE via `barChangeOfGroupChainMap_gen`:
`(barChangeOfGroupChainMap H).f 0 (single default (single 1 1)) =
single (H.subtype ∘ default) (single 1 1)`, and on `Fin 0 → G` (a subsingleton)
`H.subtype ∘ default = default`, so the first argument is *exactly* the second.
The residual is therefore identically `0 ∈ range B.ρ.norm`.  This closes the crux
outright (formerly `cup-8-3-1-1-1-1-1-1-1-3-1-1`); the earlier opaque-lift routing
made the residual depend on an inaccessible `Classical.choose` and hence
unprovable from the API. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — bar-side value-at-default mod norm
theorem coindBarShapiroCochainMap_f_zero_default_sub_mem {H : Subgroup G} [Finite ↥H]
    (B : Rep k ↥H)
    (φ : (groupCohomology.inhomogeneousCochains
        (Rep.coind H.subtype B : Rep.{u, u, u} k G)).X 0) :
    (((coindBarShapiroCochainMap B).f 0).hom φ) (default : Fin 0 → ↥H)
        - ((φ (default : Fin 0 → G)).val) (1 : G) ∈ Set.range B.ρ.norm := by
  -- Rewrite the bar value at `default` into the explicit free-lift residual, and the
  -- Tate value `(φ default).val 1` into the free-lift of the *unlifted* generator
  -- (`freeLiftLEquiv` round-trip); the crux is then the norm-image membership of the
  -- difference of the two free-lift evaluations (comparison lift vs. identity).
  have hgenG : ((((Rep.freeLiftLEquiv k G (Fin 0 → G)
          (Rep.coind H.subtype B : Rep.{u, u, u} k G)).symm φ).hom
        (Finsupp.single (default : Fin 0 → G) (MonoidAlgebra.single (1 : G) 1))
          : Rep.coind H.subtype B) : G → B) 1
      = ((φ (default : Fin 0 → G)).val) (1 : G) := by
    have h : (Rep.Hom.hom ((Rep.freeLiftLEquiv k G (Fin 0 → G)
          (Rep.coind H.subtype B : Rep.{u, u, u} k G)).symm φ))
        (Finsupp.single (default : Fin 0 → G) (MonoidAlgebra.single (1 : G) 1))
        = φ (default : Fin 0 → G) :=
      congrFun (LinearEquiv.apply_symm_apply
        (Rep.freeLiftLEquiv k G (Fin 0 → G) (Rep.coind H.subtype B : Rep.{u, u, u} k G)) φ)
        (default : Fin 0 → G)
    rw [h]
  rw [coindBarShapiroCochainMap_f_zero_default B φ, ← hgenG]
  -- With the EXPLICIT comparison lift `barChangeOfGroupChainMap H`, the degree-`0`
  -- value on the bar generator is COMPUTABLE: `barChangeOfGroupChainMap_gen` sends
  -- `single default (single 1 1)` to `single (H.subtype ∘ default) (single 1 1)`, and
  -- `H.subtype ∘ (default : Fin 0 → ↥H) = (default : Fin 0 → G)` since `Fin 0 → G` is a
  -- subsingleton.  Hence the comparison-lift argument is the SAME generator as the
  -- unlifted one, the two free-lift evaluations coincide, and the residual is `0`.
  have hsub : (H.subtype ∘ (default : Fin 0 → ↥H)) = (default : Fin 0 → G) :=
    Subsingleton.elim _ _
  have harg : (Rep.Hom.hom ((barChangeOfGroupChainMap H).f 0)).toLinearMap
        (Finsupp.single (default : Fin 0 → ↥H) (MonoidAlgebra.single (1 : ↥H) (1 : k)))
      = Finsupp.single (default : Fin 0 → G) (MonoidAlgebra.single (1 : G) (1 : k)) := by
    have h := barChangeOfGroupChainMap_gen (k := k) H 0 (default : Fin 0 → ↥H)
    rw [hsub] at h
    exact h
  rw [harg, sub_self]
  exact ⟨0, map_zero B.ρ.norm⟩

attribute [local implicit_reducible] LinearEquiv.funUnique Rep.tateNorm LinearEquiv.toModuleIso groupCohomology.cochainsIso₀ Rep.norm CochainComplex.ConnectData.cochainComplex Equiv.piUnique Equiv.funUnique Set.range CochainComplex.ConnectData.X AddEquiv.funUnique in
/-- **Degree-`0` chain-map component identity of the two Shapiro transports (mod
the Tate norm image)** (`foundations:tate-cor-res`, Prop. 1.20; degree-`0` seam
residual).  This is the pure mathematical content extracted from
`tateCoindStd_barShapiro_opcyclesSeam` by the `cancel_epi`/`pOpcycles`/`p_opcyclesMap`
reduction: the degree-`0` component of the chapter-local coinduced Tate transport
`κ = tateComplexCoindHomComplexMapUp H B ≫ barCmpLiftHomComplexMapUp H B ≫
(tateComplexStandardHomIso B).inv` (complete standard resolution, Tate side) agrees
with the degree-`0` component of the ordinary bar-resolution Shapiro transport
`coindBarShapiroCochainMap B` after projection to the Tate `opcycles` at degree `0`
(i.e. modulo `im (Rep.tateNorm)`).  No opcycles seam `τ` and no `opcyclesMap`
remain — only the raw degree-`0` cochain-component equality mod `tateNorm`.

It is the degree-`0` `opcycles` analogue of the positive-degree homology identity
`homologyMap_Theta_comp_completeStandardHomComplexIsoGroupCohomology`
(`ShapiroResidual.lean`); the intended route relates `κ.f 0` to
`(coindBarShapiroCochainMap B).f 0` through the chain-level factorization
`tateComplexCoindHomComplexMapUp_comp_barCmpLiftHomComplexMapUp` (`Shapiro.lean`)
and the `shPhi`/`Theta` relationship.  The parent proof-discharge task
`cup-8-3-1-1-1-1-1-1-1` decomposed this into two explicit degree-`0` map
evaluations (`…-1` bar side, `…-2` Tate side) and an assembly step; the proof is
now owned by the assembly child `cup-8-3-1-1-1-1-1-1-1-3`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — degree-0 Shapiro transport component
theorem tateCoindStd_barShapiro_opcyclesSeam_component [DecidableEq G]
    {H : Subgroup G} [Finite ↥H] [DecidableEq ↥H] (B : Rep k ↥H) :
    (tateComplexCoindHomComplexMapUp H B ≫ barCmpLiftHomComplexMapUp H B
          ≫ (tateComplexStandardHomIso B).inv).f 0
        ≫ HomologicalComplex.pOpcycles (tateComplex B) 0
      = (coindBarShapiroCochainMap B).f 0
          ≫ HomologicalComplex.pOpcycles (tateComplex B) 0 := by
  -- Abbreviations: `κ` is the coinduced Tate transport, `g` the ordinary bar
  -- Shapiro transport, `p` the degree-`0` Tate opcycles projection.
  set κ := (tateComplexCoindHomComplexMapUp H B ≫ barCmpLiftHomComplexMapUp H B
        ≫ (tateComplexStandardHomIso B).inv) with hκ
  set g := coindBarShapiroCochainMap B with hg
  set p := HomologicalComplex.pOpcycles (tateComplex B) 0 with hp
  -- Prove the two composites agree element-wise.
  apply ModuleCat.hom_ext
  refine LinearMap.ext (fun φ => ?_)
  -- Both transports agree only by defeq at `X 0`; `show` normalizes the goal so both sides
  -- are `p` applied to a degree-`0` cochain of `B`.
  change p.hom ((κ.f 0).hom φ) = p.hom ((g.f 0).hom φ)
  -- Route `pOpcycles` through `cochainsIso₀`, so the two degree-`0` cochains are compared
  -- as their values in `↥B` (a degree-`0` cochain of `B` is determined by its value at
  -- `default`, which is exactly `cochainsIso₀.hom`).
  have hpB : ∀ z : ↑((tateComplex B).X 0),
      p.hom z = ((groupCohomology.cochainsIso₀ B).inv ≫ p).hom
          ((groupCohomology.cochainsIso₀ B).hom.hom z) := by
    intro z
    have hround : (groupCohomology.cochainsIso₀ B).inv.hom
        ((groupCohomology.cochainsIso₀ B).hom.hom z) = z := by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        (groupCohomology.cochainsIso₀ B).hom_inv_id, ModuleCat.hom_id, LinearMap.id_apply]
    rw [ModuleCat.hom_comp, LinearMap.comp_apply]
    exact (congrArg (⇑p.hom) hround).symm
  rw [hpB ((κ.f 0).hom φ), hpB ((g.f 0).hom φ)]
  set q := (groupCohomology.cochainsIso₀ B).inv ≫ p with hq
  -- The two degree-`0` values, now compared inside `↥B`.
  have hu : (groupCohomology.cochainsIso₀ B).hom.hom ((κ.f 0).hom φ)
      = ((φ (default : Fin 0 → G)).val) (1 : G) := by
    simpa only [groupCohomology.cochainsIso₀, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
      LinearEquiv.coe_coe, LinearEquiv.funUnique_apply, Function.eval] using
      tateCoindStd_transport_f_zero_default B φ
  have hvmem : (groupCohomology.cochainsIso₀ B).hom.hom ((g.f 0).hom φ)
        - ((φ (default : Fin 0 → G)).val) (1 : G) ∈ Set.range B.ρ.norm :=
    coindBarShapiroCochainMap_f_zero_default_sub_mem B φ
  rw [hu, ← sub_eq_zero, ← map_sub]
  -- The difference of the two values is a `B.ρ.norm`-image.
  obtain ⟨b, hbnorm⟩ := hvmem
  have hdiff : ((φ (default : Fin 0 → G)).val) (1 : G)
        - (groupCohomology.cochainsIso₀ B).hom.hom ((g.f 0).hom φ) = B.ρ.norm (-b) := by
    rw [map_neg, hbnorm]; abel
  rw [hdiff]
  -- `cochainsIso₀.inv (norm b) = tateNorm B (chainsIso₀.inv b)`; then `pOpcycles` kills the
  -- incoming Tate differential `d (-1) 0 = tateNorm B`.
  set w := (groupHomology.chainsIso₀ B).inv.hom (-b) with hw
  have hci : (groupHomology.chainsIso₀ B).hom.hom w = -b := by
    rw [hw, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      (groupHomology.chainsIso₀ B).inv_hom_id, ModuleCat.hom_id, LinearMap.id_apply]
  have hpre : (Rep.tateNorm B).hom w
      = (groupCohomology.cochainsIso₀ B).inv.hom (B.ρ.norm (-b)) := by
    simp only [Rep.tateNorm, ModuleCat.hom_comp, LinearMap.comp_apply, hci]
    rfl
  rw [hq, ModuleCat.hom_comp, LinearMap.comp_apply, ← hpre,
    show (Rep.tateNorm B) = (tateComplex B).d (-1) 0 from (tateComplex_d_neg_one B).symm]
  have hz : ((tateComplex B).d (-1) 0 ≫
      HomologicalComplex.pOpcycles (tateComplex B) 0).hom w = 0 := by
    rw [HomologicalComplex.d_pOpcycles]; simp
  rw [hp, ← LinearMap.comp_apply, ← ModuleCat.hom_comp]
  exact hz

attribute [local implicit_reducible] CochainComplex.ConnectData.cochainComplex CochainComplex.ConnectData.X tateComplexFunctor groupCohomology.cochainsFunctor in
/-- **Degree-`0` cochain-component identity of the two Shapiro transports (mod the
Tate norm image)** (`foundations:tate-cor-res`, Prop. 1.20; degree-`0` seam
residual).  At degree `0`, the chapter-local coinduced Tate transport `κ`
(`tateComplexCoindHomComplexMapUp ≫ barCmpLiftHomComplexMapUp ≫
(tateComplexStandardHomIso).inv`, built from the complete standard resolution) and
the ordinary bar-resolution Shapiro transport `coindBarShapiroCochainMap` agree
after projecting to the Tate `opcycles` at degree `0` (i.e. modulo the image of
`Rep.tateNorm`).

This is the sole remaining mathematical content of
`tateCohomologyCoindIso_zero_opcyclesSeam`: no homology, no tying surjection and
no `coindIso`/`groupCohomologyIso` remain — only the pure degree-`0` `opcycles`
naturality of the two Shapiro transports `κ` and `coindBarShapiroCochainMap`
through the norm-image seam `tateSnakeSeamOpcycles`.  It is the degree-`0`
`opcycles` analogue of the positive-degree homology identity
`homologyMap_Theta_comp_completeStandardHomComplexIsoGroupCohomology`
(`ShapiroResidual.lean`).  Reduces (by `cancel_epi (pOpcycles 0)`,
`pOpcycles_tateSnakeSeamOpcycles`, `p_opcyclesMap`) to the degree-`0` chain-map
component identity `κ.f 0 ≡ (coindBarShapiroCochainMap B).f 0` modulo
`Rep.tateNorm`.  Proof deferred to `cup-8-3-1-1-1-1-1-1`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — degree-0 Shapiro transport opcycles seam
theorem tateCoindStd_barShapiro_opcyclesSeam [DecidableEq G] {H : Subgroup G}
    [Finite ↥H] [DecidableEq ↥H] (B : Rep k ↥H) :
    tateSnakeSeamOpcycles (Rep.coind H.subtype B) ≫
        HomologicalComplex.opcyclesMap
          (tateComplexCoindHomComplexMapUp H B ≫ barCmpLiftHomComplexMapUp H B
            ≫ (tateComplexStandardHomIso B).inv) 0
      = HomologicalComplex.opcyclesMap (coindBarShapiroCochainMap B) 0
          ≫ tateSnakeSeamOpcycles B := by
  -- Reduce to the degree-`0` chain-map component identity mod `tateNorm` by
  -- cancelling the epimorphism `pOpcycles(cochains (coind B)) 0`, collapsing the
  -- seam `τ` via `pOpcycles_tateSnakeSeamOpcycles`, and turning `pOpcycles ≫
  -- opcyclesMap φ` into `φ.f 0 ≫ pOpcycles` via `p_opcyclesMap`.
  apply (cancel_epi (((groupCohomology.cochainsFunctor k G).obj
    (Rep.coind H.subtype B)).pOpcycles 0)).1
  rw [pOpcycles_tateSnakeSeamOpcycles_assoc, HomologicalComplex.p_opcyclesMap_assoc]
  -- The seam lemma is stated in the `cochainsFunctor.obj`/`tateComplexFunctor.obj`
  -- spellings whereas `coindBarShapiroCochainMap` uses `inhomogeneousCochains`;
  -- these are defeq, but `rw` finds no occurrence (hidden object arguments), hence `erw`.
  erw [pOpcycles_tateSnakeSeamOpcycles]
  rw [HomologicalComplex.p_opcyclesMap]
  -- Remaining pure degree-`0` chain-map component identity mod `tateNorm`:
  --   `κ.f 0 ≫ pOpcycles(tateComplex B) 0
  --      = (coindBarShapiroCochainMap B).f 0 ≫ pOpcycles(tateComplex B) 0`
  -- where `κ = tateComplexCoindHomComplexMapUp H B ≫ barCmpLiftHomComplexMapUp H B
  --            ≫ (tateComplexStandardHomIso B).inv`.
  exact tateCoindStd_barShapiro_opcyclesSeam_component (H := H) B

attribute [local implicit_reducible] groupCohomology.cochainsFunctor tateComplexFunctor in
/-- **Degree-`0` coinduced-bridge opcycles seam** (`foundations:tate-cor-res`,
Prop. 1.20; degree-`0` seam residual).  This is the opcycles-level residual of
`tateH0ToTateZero_comp_tateCohomologyCoindIso_zero` after the mono-cancellation
of `(tateComplex B).homologyι 0`, the three-factor `up ℤ` decomposition of
`tateCohomologyCoindIso` (`tateCohomologyCoindIso_hom_factors` combined through
`homologyMapIso_tateComplexCoindHomIso_hom_eq_homologyMap_up`,
`homologyIsoOp_restricted_std_hom_eq_homologyMap_up` into a single `homologyMap`
of the chain composite
`tateComplexCoindHomComplexMapUp H B ≫ barCmpLiftHomComplexMapUp H B ≫
(tateComplexStandardHomIso B).inv`), and the resolution of both tying surjections
into the degree-`0` opcycles seam `tateSnakeSeamOpcycles` (via
`tateH0ToTateZero_comp_homologyι`).

The remaining content is the pure opcycles/degree-`0`-cochain commutation of the
coinduced Tate transport with Mathlib's ordinary Shapiro iso
`groupCohomology.coindIso B 0`; no tying surjection and no homology-level Tate iso
remain.  Proof deferred to `cup-8-3-1-1-1-1-1`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — degree-0 coind opcycles seam
theorem tateCohomologyCoindIso_zero_opcyclesSeam [DecidableEq G] {H : Subgroup G}
    [Finite ↥H] [DecidableEq ↥H] (B : Rep k ↥H) :
    HomologicalComplex.homologyι (groupCohomology.inhomogeneousCochains
          (Rep.coind H.subtype B : Rep.{u, u, u} k G)) 0 ≫
        tateSnakeSeamOpcycles (Rep.coind H.subtype B) ≫
          HomologicalComplex.opcyclesMap
            (tateComplexCoindHomComplexMapUp H B ≫ barCmpLiftHomComplexMapUp H B
              ≫ (tateComplexStandardHomIso B).inv) 0
      = (groupCohomology.coindIso B 0).hom ≫
          HomologicalComplex.homologyι (groupCohomology.inhomogeneousCochains B) 0
            ≫ tateSnakeSeamOpcycles B := by
  -- Push `coindIso B 0` through `homologyι` on the RHS via the genuine cochain map
  -- `coindBarShapiroCochainMap` (`homologyι_naturality`).
  have hnat :
      (groupCohomology.coindIso B 0).hom ≫
          HomologicalComplex.homologyι (groupCohomology.inhomogeneousCochains B) 0
        = HomologicalComplex.homologyι (groupCohomology.inhomogeneousCochains
              (Rep.coind H.subtype B : Rep.{u, u, u} k G)) 0 ≫
            HomologicalComplex.opcyclesMap (coindBarShapiroCochainMap B) 0 := by
    rw [coindIso_zero_eq_homologyMap_coindBarShapiroCochainMap]
    exact HomologicalComplex.homologyι_naturality (coindBarShapiroCochainMap B) 0
  -- The pure opcycles seam between the two degree-`0` Shapiro transports `κ`
  -- (Tate, complete-standard resolution) and `coindBarShapiroCochainMap` (ordinary,
  -- bar resolution), deferred to `tateCoindStd_barShapiro_opcyclesSeam`.
  have hseam := tateCoindStd_barShapiro_opcyclesSeam (H := H) B
  rw [hseam, reassoc_of% hnat]

attribute [local instance] Fintype.ofFinite in
attribute [local implicit_reducible] HomologicalComplex.homologyFunctor ComplexShape.down ComplexShape.down' ComplexShape.up ComplexShape.up' tateComplexFunctor tateCohomologyFunctor groupCohomology.cochainsFunctor in
/-- **Degree-`0` Tate–Shapiro / coinduced-bridge compatibility of the tying
surjection** (`foundations:tate-cor-res`, Prop. 1.20; `foundations:restr-complete`,
Lemma 1.19; degree-`0` seam).  This is the degree-`0` analogue of
`tateCohomologyCoindIso_comp_isoGroupCohomology` (`n ≥ 1`): at degree `0` the
comparison isomorphism `Ĥⁿ ≅ Hⁿ` is replaced by the tying surjection
`tateH0ToTateZero : H⁰ ↠ Ĥ⁰`, which intertwines the chapter-local Tate–Shapiro
isomorphism `tateCohomologyCoindIso` (`Ĥ⁰(G, Coind^{↥H}_G B) ≅ Ĥ⁰(H, B)`) with
Mathlib's ordinary group-cohomology Shapiro isomorphism `groupCohomology.coindIso
B 0` (`H⁰(G, Coind^{↥H}_G B) ≅ H⁰(H, B)`).

This is the single remaining cup-product-free degree-`0` change-of-group seam that
the base case of `cup:res-cor-inf`(iii) (Tate range) rests on
(`groupCohomology.tateH0ToTateZero_comp_tateRes_zero`).  Unlike the `n ≥ 1` case there is
no comparison iso `Ĥ⁰ ≅ H⁰` to route through, so it is proved directly by the
`homologyι`-mono / `tateSnakeSeamOpcycles` seam-naturality technique (the
degree-`0` analogue of
`tateH0ToTateZero_comp_tateCohomologyIsoOfCompatiblePair_zero`), threaded through
the three factors of `tateCohomologyCoindIso` (`tateCohomologyCoindIso_hom_factors`)
including the `CompleteResolution.homologyIsoOp` transport. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — degree-0 coind bridge
theorem tateH0ToTateZero_comp_tateCohomologyCoindIso_zero {H : Subgroup G} [Finite ↥H]
    (B : Rep k ↥H) :
    tateH0ToTateZero (Rep.coind H.subtype B) ≫ (tateCohomologyCoindIso B 0).hom
      = (groupCohomology.coindIso B 0).hom ≫ tateH0ToTateZero B := by
  let : DecidableEq G := Classical.decEq G
  refine (cancel_mono ((tateComplex B).homologyι 0)).1 ?_
  rw [Category.assoc, Category.assoc, tateH0ToTateZero_comp_homologyι B,
    tateCohomologyCoindIso_hom_factors,
    -- Restate all three factors over `ComplexShape.up ℤ` so the junctions align.
    homologyIsoOp_restricted_std_hom_eq_homologyMap_up,
    show HomologicalComplex.homologyMap (tateComplexCoindHomIso B).hom 0
        = HomologicalComplex.homologyMap (tateComplexCoindHomComplexMapUp H B) 0 from rfl,
    Category.assoc, Category.assoc]
  -- Combine the three `up ℤ` `homologyMap` factors into one.
  have hchain : HomologicalComplex.homologyMap (tateComplexCoindHomComplexMapUp H B) 0
        ≫ HomologicalComplex.homologyMap (barCmpLiftHomComplexMapUp H B) 0
        ≫ HomologicalComplex.homologyMap (tateComplexStandardHomIso B).inv 0
      = HomologicalComplex.homologyMap
          (tateComplexCoindHomComplexMapUp H B ≫ barCmpLiftHomComplexMapUp H B
            ≫ (tateComplexStandardHomIso B).inv) 0 := by
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  rw [reassoc_of% hchain, HomologicalComplex.homologyι_naturality,
    reassoc_of% tateH0ToTateZero_comp_homologyι]
  -- Residual: the pure opcycles/degree-`0` seam commutation.
  exact tateCohomologyCoindIso_zero_opcyclesSeam B

attribute [local instance] Fintype.ofFinite in
attribute [local implicit_reducible] HomologicalComplex.homologyFunctor Inhabited.default HMul.hMul Quiver.Hom CategoryTheory.ShortComplex.leftHomologyMap' CategoryTheory.Adjunction.mk' Subgroup.subtype tateComplexFunctor tateCohomologyFunctor in
/-- **Chain-level restriction bridge / naturality lemma** (`foundations:tate-cor-res`,
Prop. 1.20).  The reusable naturality statement that discharges
`tateRes_comp_iso_hom` (`foundations-10-2-5-1`); res-side mirror of
`tateCor_iso_bridge`.

In positive degree `n ≥ 1`, the homology map of the chain-level restriction
inclusion `restrictedRes A H` (`= tateComplex.map η_A`, `foundations-10-1-1`),
read across the resolution-independence isomorphism
`restrictedTateComplexHomologyIso` (`foundations-10-1-3`) and the comparison
isomorphism `tateCohomologyIsoGroupCohomology` (`Ĥⁿ ≅ Hⁿ`, `n ≥ 1`) at both ends,
coincides with the ordinary restriction `TateCohomology.res` (`foundations:res`).

Assembled from three pieces, exactly mirroring the cor side:
naturality of the comparison iso applied to `η_A`
(`tateCohomologyFunctor_map_comp_isoGroupCohomology`), the Tate/ordinary Shapiro
compatibility `tateCohomologyCoindIso_comp_isoGroupCohomology`, and the res-side
realization `unit_realizes_res`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — chain-level res bridge, n≥1
theorem tateRes_iso_bridge (A : Rep k G) (H : Subgroup G) [Finite ↥H]
    (n : ℕ) [NeZero n] :
    HomologicalComplex.homologyMap (restrictedRes A H) (n : ℤ)
        ≫ (restrictedTateComplexHomologyIso A H n).hom
        ≫ (tateCohomologyIsoGroupCohomology (Rep.res H.subtype A) n).hom
      = (tateCohomologyIsoGroupCohomology A n).hom ≫ TateCohomology.res A H n := by
  -- STEP 1 (naturality): the comparison NatIso `Ĥⁿ ≅ Hⁿ` applied to the unit
  -- `η_A : A ⟶ Coind (Res A)`.
  have hnat := tateCohomologyFunctor_map_comp_isoGroupCohomology
    ((Rep.resCoindAdjunction k H.subtype).unit.app A) n
  -- STEP 2a: compatibility of the two Shapiro isomorphisms across `Ĥⁿ ≅ Hⁿ`.
  have h2a := tateCohomologyCoindIso_comp_isoGroupCohomology (Rep.res H.subtype A) n
  -- STEP 2b: the unit realizes ordinary restriction under Shapiro.
  have h2b := unit_realizes_res A H n
  -- The resolution-independence iso is defeq to `tateCohomologyCoindIso` on `Res A`.
  have hiso : (restrictedTateComplexHomologyIso A H n).hom
      = (tateCohomologyCoindIso (Rep.res H.subtype A) (n : ℤ)).hom := rfl
  -- The chain-level res's homology map is defeq to the Tate-cohomology functor on
  -- the unit (`restrictedRes = tateComplex.map η_A`).
  have hmap : HomologicalComplex.homologyMap (restrictedRes A H) (n : ℤ)
      = (tateCohomologyFunctor (n : ℤ)).map
          ((Rep.resCoindAdjunction k H.subtype).unit.app A) := by
    simp only [restrictedRes, _root_.tateCohomologyFunctor,
      Functor.comp_map, HomologicalComplex.homologyFunctor_map, tateComplexFunctor_map]
  -- Assemble in the coinduced-module vocabulary.  Term-mode associativity steps
  -- sidestep the `groupCohomology X n` vs `(groupCohomology.functor k G n).obj X`
  -- object boundary: STEP 1 (`hnat`) → STEP 2a (`h2a`) → STEP 2b (`h2b`).
  have key :
      (tateCohomologyFunctor (n : ℤ)).map
            ((Rep.resCoindAdjunction k H.subtype).unit.app A)
          ≫ (tateCohomologyCoindIso (Rep.res H.subtype A) (n : ℤ)).hom
          ≫ (tateCohomologyIsoGroupCohomology (Rep.res H.subtype A) n).hom
        = (tateCohomologyIsoGroupCohomology A n).hom ≫ TateCohomology.res A H n := by
    rw [h2a, ← Category.assoc]
    -- Restate the coinduced object in `resFunctor ⋙ coindFunctor` functor form (defeq)
    -- so the naturality square `hnat` matches syntactically.
    change ((tateCohomologyFunctor (n : ℤ)).map
            ((Rep.resCoindAdjunction k H.subtype).unit.app A)
          ≫ (tateCohomologyIsoGroupCohomology
              ((resFunctor H.subtype ⋙ coindFunctor k H.subtype).obj A) n).hom)
          ≫ (groupCohomology.coindIso (Rep.res H.subtype A) n).hom
        = (tateCohomologyIsoGroupCohomology A n).hom ≫ TateCohomology.res A H n
    rw [hnat, Category.assoc, h2b]
    -- `(𝟭 (Rep k G)).obj A = A` definitionally.
    rfl
  rw [hmap, hiso]
  exact key

attribute [local implicit_reducible] HomologicalComplex.homologyFunctor tateCohomologyFunctor tateComplexFunctor in
/-- **Agreement of Tate restriction with ordinary restriction for `n ≥ 1`**
(`foundations:tate-cor-res`, Prop. 1.20).  For `n ≥ 1` the Tate `res^G_H`
(`tateRes`, defined for all `n ∈ ℤ`) agrees with the ordinary restriction
`res^G_H` on group cohomology (`TateCohomology.res`, `foundations:res`),
transported along the comparison isomorphism `tateCohomologyIsoGroupCohomology`
(`Ĥⁿ ≅ Hⁿ` for `n ≥ 1`) at both the source `A` and the target `Res^G_H A`.

Equivalently: the square

  `Ĥⁿ(G,A) --tateRes--> Ĥⁿ(H,A)`
  `   |≅                    |≅`
  `Hⁿ(G,A) --res-------> Hⁿ(H,A)`

commutes, where the vertical maps are the two comparison isos.  The `n ≥ 1`
(`NeZero n`) side condition is exactly the range on which `Ĥⁿ ≅ Hⁿ` holds. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — n≥1 agreement (restriction)
theorem tateRes_comp_iso_hom (A : Rep k G) (H : Subgroup G) [Finite ↥H]
    (n : ℕ) [NeZero n] :
    tateRes A H (n : ℤ) ≫ (tateCohomologyIsoGroupCohomology (Rep.res H.subtype A) n).hom
      = (tateCohomologyIsoGroupCohomology A n).hom ≫ TateCohomology.res A H n := by
  -- `tateRes` unfolds to `homologyMap (restrictedRes …) ≫ (iso).hom`, so the goal
  -- is exactly the chain-level bridge lemma after reassociation.
  rw [tateRes, Category.assoc]
  exact tateRes_iso_bridge A H n

attribute [local instance] Fintype.ofFinite in
-- The comparison isomorphisms `Ĥⁿ ≅ Hⁿ` and `Coind`-Shapiro live over the defeq
-- boundaries `homology (restrictedTateComplex) ↔ tateCohomology (Coind (Res A))` and
-- `groupCohomology X n ↔ (groupCohomology.functor k G n).obj X`, which make the final
-- assembly `rw`/`exact` steps cross Mathlib functor-object spellings
-- (`tateCohomologyFunctor`, `tateComplexFunctor`, `groupCohomology.functor`); the scoped
-- transparency flag below is that upstream seam (annotated `cause: upstream`).
attribute [local implicit_reducible] HomologicalComplex.homologyFunctor tateCohomologyFunctor tateComplexFunctor in
/-- **Chain-level corestriction bridge / naturality lemma** (`foundations:tate-cor-res`,
Prop. 1.20).  This is the reusable naturality statement that discharges
`tateCor_comp_iso_hom` (`foundations-10-2-5-2-1`).

It says that, in positive degree `n ≥ 1`, the homology map of the *chain-level*
coset-sum corestriction `restrictedCor A H` (`= N_{G/H}`, `foundations-10-1-1`),
read across the resolution-independence isomorphism
`restrictedTateComplexHomologyIso` (`foundations-10-1-3`) and the comparison
isomorphism `tateCohomologyIsoGroupCohomology` (`Ĥⁿ ≅ Hⁿ`, `n ≥ 1`) at both ends,
coincides with the ordinary corestriction `TateCohomology.cor`
(`= HomologicalComplex.homologyMap corCochainMap`, `foundations-8-3-2`):

  `(restrictedTateComplexHomologyIso A H n).inv`
  `  ≫ HomologicalComplex.homologyMap (restrictedCor A H) n`
  `  ≫ (tateCohomologyIsoGroupCohomology A n).hom`
  ` = (tateCohomologyIsoGroupCohomology (Rep.res H.subtype A) n).hom`
  `     ≫ TateCohomology.cor A H n`.

Since `tateCor A H n` is by definition
`(restrictedTateComplexHomologyIso A H n).inv ≫ homologyMap (restrictedCor A H) n`
(see `tateCor`), the left-hand side is exactly `tateCor A H n ≫ …`, so this lemma
is the chain-level content that `tateCor_comp_iso_hom` cites directly.

The proof is the substantive comparison of the two coset-transfer descriptions of
corestriction (chain-level coset-sum on the complete resolution vs.
`corCochainMap` on the inhomogeneous cochains) across the resolution and
comparison isomorphisms; it is deferred to `foundations-10-2-5-2-1-1-1`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — chain-level cor bridge, n≥1
theorem tateCor_iso_bridge (A : Rep k G) (H : Subgroup G) [Finite ↥H]
    [Finite (G ⧸ H)] (n : ℕ) [NeZero n] :
    (restrictedTateComplexHomologyIso A H n).inv
        ≫ HomologicalComplex.homologyMap (restrictedCor A H) (n : ℤ)
        ≫ (tateCohomologyIsoGroupCohomology A n).hom
      = (tateCohomologyIsoGroupCohomology (Rep.res H.subtype A) n).hom
          ≫ TateCohomology.cor A H n := by
  -- STEP 1 (naturality): the comparison NatIso `Ĥⁿ ≅ Hⁿ` is natural, applied to the
  -- finite-index trace `coindResTrace A H : Coind (Res A) ⟶ A`.  Ascribing the type
  -- rewrites the naturality square in `tateCohomologyIsoGroupCohomology`/`functor` terms
  -- (defeq: `(isoGroupCohomology n).app X` = `tateCohomologyIsoGroupCohomology X n`).
  have hnat := tateCohomologyFunctor_map_comp_isoGroupCohomology (coindResTrace A H) n
  -- STEP 2a: compatibility of the two Shapiro isomorphisms across `Ĥⁿ ≅ Hⁿ`.
  have h2a := tateCohomologyCoindIso_comp_isoGroupCohomology (Rep.res H.subtype A) n
  -- STEP 2b: the trace realizes ordinary corestriction under Shapiro.
  have h2b := coindResTrace_realizes_cor A H n
  -- Auxiliary: `iso.inv ≫ iC.hom = iB.hom ≫ coindIso.inv`, obtained from STEP 2a.
  have hti :
      (tateCohomologyCoindIso (Rep.res H.subtype A) (n : ℤ)).inv
          ≫ (tateCohomologyIsoGroupCohomology
                (Rep.coind H.subtype (Rep.res H.subtype A)) n).hom
        = (tateCohomologyIsoGroupCohomology (Rep.res H.subtype A) n).hom
            ≫ (groupCohomology.coindIso (Rep.res H.subtype A) n).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, ← h2a, Iso.inv_hom_id_assoc]
  -- The resolution-independence iso is defeq to `tateCohomologyCoindIso` on `Res A`.
  have hiso : (restrictedTateComplexHomologyIso A H n).inv
      = (tateCohomologyCoindIso (Rep.res H.subtype A) (n : ℤ)).inv := rfl
  -- The chain-level cor's homology map is defeq to the Tate-cohomology functor on
  -- the trace (`restrictedCor = tateComplex.map (coindResTrace)`).
  have hmap : HomologicalComplex.homologyMap (restrictedCor A H) (n : ℤ)
      = (tateCohomologyFunctor (n : ℤ)).map (coindResTrace A H) := by
    simp only [restrictedCor, _root_.tateCohomologyFunctor,
      Functor.comp_map, HomologicalComplex.homologyFunctor_map, tateComplexFunctor_map]
  -- Assemble the identity in the coinduced-module vocabulary.  Term-mode associativity
  -- steps sidestep the `groupCohomology X n` vs `(groupCohomology.functor k G n).obj X`
  -- object-boundary that blocks `rw`/`simp` reassociation across the trace map:
  -- STEP 1 (`hnat`) → `hti` → STEP 2b (`h2b`).
  have key :
      (tateCohomologyCoindIso (Rep.res H.subtype A) (n : ℤ)).inv
          ≫ (tateCohomologyFunctor (n : ℤ)).map (coindResTrace A H)
          ≫ (tateCohomologyIsoGroupCohomology A n).hom
        = (tateCohomologyIsoGroupCohomology (Rep.res H.subtype A) n).hom
            ≫ TateCohomology.cor A H n := by
    rw [hnat]
    simp only [reassoc_of% hti, h2b]
  -- Transport back across the two defeq bridges `hmap`, `hiso`.
  rw [hmap, hiso]
  exact key

attribute [local instance] Fintype.ofFinite in
attribute [local implicit_reducible] HomologicalComplex.homologyFunctor tateCohomologyFunctor tateComplexFunctor in
/-- **Agreement of Tate corestriction with ordinary corestriction for `n ≥ 1`**
(`foundations:tate-cor-res`, Prop. 1.20).  For `n ≥ 1` the Tate `cor^H_G`
(`tateCor`, defined for all `n ∈ ℤ`) agrees with the ordinary corestriction
`cor^H_G` on group cohomology (`TateCohomology.cor`, `foundations:cor`),
transported along the comparison isomorphism `tateCohomologyIsoGroupCohomology`
(`Ĥⁿ ≅ Hⁿ` for `n ≥ 1`) at both the source `Res^G_H A` and the target `A`.

Equivalently: the square

  `Ĥⁿ(H,A) --tateCor--> Ĥⁿ(G,A)`
  `   |≅                    |≅`
  `Hⁿ(H,A) --cor-------> Hⁿ(G,A)`

commutes, where the vertical maps are the two comparison isos.  The `n ≥ 1`
(`NeZero n`) side condition is exactly the range on which `Ĥⁿ ≅ Hⁿ` holds.

The ordinary corestriction is `TateCohomology.cor` (foundations-8-3-2),
realised as `HomologicalComplex.homologyMap corCochainMap`; it needs
`[Finite (G ⧸ H)]` (a transversal of the cosets), which is added here alongside
the `[Finite ↥H]` needed for `tateCor`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — n≥1 agreement (corestriction)
theorem tateCor_comp_iso_hom (A : Rep k G) (H : Subgroup G) [Finite ↥H]
    [Finite (G ⧸ H)] (n : ℕ) [NeZero n] :
    tateCor A H (n : ℤ) ≫ (tateCohomologyIsoGroupCohomology A n).hom
      = (tateCohomologyIsoGroupCohomology (Rep.res H.subtype A) n).hom
          ≫ TateCohomology.cor A H n := by
  -- `tateCor` unfolds to `(iso).inv ≫ homologyMap (restrictedCor …)`, so the goal
  -- is exactly the chain-level bridge lemma after reassociation.
  rw [tateCor, Category.assoc]
  exact tateCor_iso_bridge A H n

/-- **`res^G_H ∘ cor^H_G = N_{G/H}` on `Ĥⁿ(H, Res^G_H A)` in the positive Tate
range `n ≥ 1`** for a normal subgroup `H ◁ G` (`foundations:tate-cor-res`,
Prop. 1.20; `foundations:cor-res`, Cor. 1.21).

This is the ordinary-range half of `tateRes_comp_tateCor_normal`.  Composing the
two Tate ↔ ordinary agreement squares with the ordinary Mackey identity
`res ∘ cor = N_{G/H}` gives it directly: transporting `tateCor A H n ≫ tateRes A H n`
along the comparison iso `Ĥⁿ ≅ Hⁿ` (`tateCohomologyIsoGroupCohomology`) turns it
into `cor ≫ res = quotNorm` (`TateCohomology.res_comp_cor`), which is `tateNormGH`
transported the same way (`tateNormGH_comp_isoGroupCohomology`); cancelling the
iso on the right yields the identity.  The `n ≥ 1` (`NeZero n`) side condition is
exactly the range on which `Ĥⁿ ≅ Hⁿ` holds. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20); foundations:cor-res (Cor. 1.21) — n ≥ 1
theorem tateRes_comp_tateCor_normal_pos (A : Rep k G) (H : Subgroup G) [Finite ↥H]
    [Finite (G ⧸ H)] [H.Normal] (n : ℕ) [NeZero n] :
    tateCor A H (n : ℤ) ≫ tateRes A H (n : ℤ) = tateNormGH A H (n : ℤ) := by
  -- Cancel the comparison iso `φ_{Res A} = (Ĥⁿ ≅ Hⁿ at Res A).hom` on the right, then
  -- reduce both sides to `φ_{Res A} ≫ quotNorm` via the four agreement squares.
  rw [← Iso.cancel_iso_hom_right _ _
        (tateCohomologyIsoGroupCohomology (Rep.res H.subtype A) n),
      tateNormGH_comp_isoGroupCohomology, Category.assoc, tateRes_comp_iso_hom,
      ← Category.assoc, tateCor_comp_iso_hom, Category.assoc, res_comp_cor]

/-- Projection of the defining shift SES: `(shiftDownShortComplex A).X₃ = A`
(the codomain of the norm map `ν : Ind_G A → A`).  A `rfl` lemma used to rewrite
the `S.X₃` shape of the generic res/cor δ-commutation into `A` structurally
(via `simp only`), avoiding a deep `whnf` of the kernel/`normHom` machinery. -/
-- blueprint.tex foundations:dim-shift
theorem shiftDownShortComplex_X3 (A : Rep.{u} k G) : (shiftDownShortComplex A).X₃ = A := rfl

/-- Projection of the defining shift SES: `(shiftDownShortComplex A).X₁ = shiftDown A`
(the kernel of the norm map).  Companion of `shiftDownShortComplex_X3`. -/
-- blueprint.tex foundations:dim-shift
theorem shiftDownShortComplex_X1 (A : Rep.{u} k G) :
    (shiftDownShortComplex A).X₁ = shiftDown A := rfl

/-- **Generic composite δ-commutation** for a short exact sequence `S` of
`G`-modules (`foundations:tate-cor-res`, Prop. 1.20; δ-clause of
`foundations:tate-les`).  The composite `cor^H_G ∘ res^G_H` commutes with the Tate
connecting map `δ_H` over `H` of the `H`-restricted sequence: combining the res
δ-commutation (`tateRes_comp_tateδ`) with the cor δ-commutation
(`tateδ_comp_tateCor`), the intermediate connecting map `δ_G` over `G` cancels.
Stated entirely in the `S.X₃`/`S.X₁` vocabulary so the assembly is pure
`Category.assoc` rewriting (no cross-module defeq). -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20); foundations:tate-les
theorem tateResCor_comp_tateδ {S : ShortComplex (Rep.{u} k G)} (hS : S.ShortExact)
    (H : Subgroup G) [Finite ↥H] (n : ℤ) :
    (tateCor S.X₃ H n ≫ tateRes S.X₃ H n)
        ≫ TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hS) n
      = TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hS) n
          ≫ (tateCor S.X₁ H (n + 1) ≫ tateRes S.X₁ H (n + 1)) := by
  have hres := tateRes_comp_tateδ hS H n
  have hcor := tateδ_comp_tateCor hS H n
  rw [Category.assoc, hres, reassoc_of% hcor]

/-- The composite endomorphism `cor^H_G ∘ res^G_H` of `Ĥⁿ(H, Res^G_H A)`, kept as
an opaque definition so it threads through the dimension-shift naturality
inductions as a single morphism (the ambient `Category.assoc` normalisation does
not flatten it into its two factors).  Its value is unfolded to
`tateCor A H n ≫ tateRes A H n` at the leaves. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — value of res∘cor
noncomputable def tateResCorComp (A : Rep.{u} k G) (H : Subgroup G) [Finite ↥H]
    (n : ℤ) :
    tateCohomology (Rep.res H.subtype A) n ⟶ tateCohomology (Rep.res H.subtype A) n :=
  tateCor A H n ≫ tateRes A H n

/-- The defining equation of `tateResCorComp`: its value is `tateCor A H n ≫
tateRes A H n`.  This is the intended unfolding point; consumers rewrite with it
instead of unfolding the (deliberately non-reducible) definition. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — value of res∘cor
theorem tateResCorComp_eq (A : Rep.{u} k G) (H : Subgroup G) [Finite ↥H] (n : ℤ) :
    tateResCorComp A H n = tateCor A H n ≫ tateRes A H n :=
  rfl

/-- **One-step negative dimension-shift naturality of the composite
`cor^H_G ∘ res^G_H`** (`foundations:tate-cor-res`, Prop. 1.20; `foundations:dim-shift`).

For every `n : ℤ` the endomorphism `tateResCorComp A H n` of
`Ĥⁿ(H, Res^G_H A)` commutes with the one-step down-shift isomorphism
`tateShiftDownStepIso` (the connecting iso of the defining SES
`0 → A₋₁ → Ind_G A → A → 0` restricted to `H`, with `A₋₁ = shiftDown A`).

Proof: the step iso's forward map is (definitionally, by proof-irrelevance of
`ShortComplex.ShortExact`) the Tate connecting map `δ_H` over `H` of the restricted
shift SES.  Both `tateRes` (`tateRes_comp_tateδ`) and `tateCor`
(`tateδ_comp_tateCor`) commute with `δ`, threading the connecting map `δ_G` over
`G` of the un-restricted shift SES; in the composite `cor ≫ res` that intermediate
`δ_G` cancels, leaving commutation with `δ_H` alone. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20); foundations:dim-shift — cor∘res step
theorem tateResCorComp_tateShiftDownStep_naturality (A : Rep.{u} k G) (H : Subgroup G)
    [Finite ↥H] (n : ℤ) :
    tateResCorComp A H n ≫ (tateShiftDownStepIso A H n).hom
      = (tateShiftDownStepIso A H n).hom ≫ tateResCorComp (shiftDown A) H (n + 1) := by
  rw [tateResCorComp_eq, tateResCorComp_eq]
  -- The step iso's forward map is the restricted-SES δ over `H`, for any
  -- short-exactness witness (the API lemma `tateShiftDownStepIso_hom_eq`).
  have hbridge : (tateShiftDownStepIso A H n).hom
      = TateCohomology.δ
          ((Rep.shortExact_res H.subtype).2 (shiftDownShortComplex_shortExact A)) n :=
    tateShiftDownStepIso_hom_eq A H n _
  -- Specialise the generic composite δ-commutation to the shift SES, then rewrite
  -- the `S.X₃`/`S.X₁` projections to `A`/`shiftDown A` STRUCTURALLY with the `rfl`
  -- projection lemmas (`simp only`, motive-safe) rather than by a global `isDefEq`.
  have hstep := tateResCor_comp_tateδ (shiftDownShortComplex_shortExact A) H n
  simp only [shiftDownShortComplex_X3, shiftDownShortComplex_X1] at hstep
  rw [hbridge]
  exact hstep

/-- Compatibility of the composite `tateResCorComp` with the transport
`eqToHom` induced by an equality of coefficient modules and of degrees.  Both
sides are the same endomorphism transported along the identification of the two
Tate groups, so the square commutes; proved by substituting the equalities, after
which every `eqToHom` collapses to the identity.  Bookkeeping to thread the
composite through the degree/module corrections `eqToIso` inside the iterated
Tate dimension shifts (cf. `tateConj_eqToHom_naturality`). -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20); foundations:dim-shift
theorem tateResCorComp_eqToHom_naturality (H : Subgroup G) [Finite ↥H]
    {B B' : Rep.{u} k G} (hB : B = B') {m m' : ℤ} (hm : m = m')
    (e : tateCohomology (Rep.res H.subtype B) m
        = tateCohomology (Rep.res H.subtype B') m') :
    tateResCorComp B H m ≫ (eqToIso e).hom
      = (eqToIso e).hom ≫ tateResCorComp B' H m' := by
  subst hB; subst hm; simp

/-- **Iterated negative dimension-shift naturality of the composite
`cor^H_G ∘ res^G_H`** (`foundations:tate-cor-res`, Prop. 1.20; `foundations:dim-shift`).

For every `n : ℤ` and `p : ℕ` the endomorphism `tateResCorComp A H n`
commutes with the iterated two-sided down-shift isomorphism
`tateShiftDownIso A H n p : Ĥⁿ(H, Res A) ≅ Ĥⁿ⁺ᵖ(H, Res A₋ₚ)`.  Obtained by
induction on `p` from the one-step naturality
`tateResCorComp_tateShiftDownStep_naturality` and the transport bookkeeping
`tateResCorComp_eqToHom_naturality` (mirroring `tateConj_tateShiftDownIso_naturality`). -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20); foundations:dim-shift — iterated
theorem tateResCorComp_tateShiftDownIso_naturality (A : Rep.{u} k G) (H : Subgroup G)
    [Finite ↥H] (n : ℤ) : ∀ (p : ℕ),
    tateResCorComp A H n ≫ (tateShiftDownIso A H n p).hom
      = (tateShiftDownIso A H n p).hom ≫ tateResCorComp (shiftDownIter A p) H (n + p)
  | 0 => by
      simp only [tateShiftDownIso]
      exact tateResCorComp_eqToHom_naturality H rfl (by simp) _
  | (p + 1) => by
      simp only [tateShiftDownIso, Iso.trans_hom, Category.assoc]
      slice_lhs 1 2 => rw [tateResCorComp_tateShiftDownIso_naturality A H n p]
      slice_lhs 2 3 =>
        rw [tateResCorComp_tateShiftDownStep_naturality (shiftDownIter A p) H (n + p)]
      slice_lhs 3 4 => rw [tateResCorComp_eqToHom_naturality H
        (by rw [shiftDownIter_succ])
        (show (n + (p : ℤ)) + 1 = n + ((p + 1 : ℕ) : ℤ) by push_cast; ring) _]

/-- **Iterated negative dimension-shift naturality of the `G/H`-norm `tateNormGH`**
(`foundations:tate-cor-res`, Prop. 1.20; `foundations:conj`, Prop. 1.18;
`foundations:dim-shift`).

For a normal `H ◁ G`, every `n : ℤ` and `p : ℕ`, the norm operator
`tateNormGH A H n = ∑_{σH} tateConj σ` commutes with the iterated down-shift
isomorphism `tateShiftDownIso A H n p`.  Since `tateNormGH` is a finite sum of
conjugation endomorphisms, this reduces summand-by-summand to the per-conjugation
naturality `tateConj_tateShiftDownIso_naturality`, using additivity of composition
(`Preadditive.sum_comp` / `Preadditive.comp_sum`). -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20); foundations:dim-shift — N_{G/H}
theorem tateNormGH_tateShiftDownIso_naturality (A : Rep.{u} k G) (H : Subgroup G)
    [Finite ↥H] [H.Normal] [Finite (G ⧸ H)] (n : ℤ) (p : ℕ) :
    tateNormGH A H n ≫ (tateShiftDownIso A H n p).hom
      = (tateShiftDownIso A H n p).hom
          ≫ tateNormGH (shiftDownIter A p) H (n + p) := by
  rw [tateNormGH, tateNormGH, Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun x _ =>
    tateConj_tateShiftDownIso_naturality A H (Quotient.out x) n p

/-- **`res^G_H ∘ cor^H_G = N_{G/H}` on `Ĥⁿ(H, Res^G_H A)`** for a normal
subgroup `H ◁ G`, on the full Tate range `n ∈ ℤ` (`foundations:tate-cor-res`,
Prop. 1.20).

Composing the Tate corestriction `tateCor` (the coset-sum operator `N_{G/H}`
read into homology) with the Tate restriction `tateRes` (the inclusion
`Hom_G(X_•,A) ↪ Hom_H(X_•,A)` read into homology) yields the `G/H`-norm
operator `tateNormGH`: chain-level, the composite coset-sum-then-restrict is the
sum over `σH ∈ G/H` of the conjugation cochain operators, which on homology is
the finite sum `∑_{σH} tateConj σ` defining `tateNormGH`.

The normality hypothesis `H.Normal` is essential: it is what makes each
conjugation `τ ↦ σ⁻¹τσ` an automorphism of `↥H` (so `tateConj` is an
*endo*morphism of `Ĥⁿ(H, Res A)`) and hence what makes the target coincide with
the source.

Relocated here from `TateChangeOfGroup.lean` (see the relocation note there): the
positive-range half `tateRes_comp_tateCor_normal_pos` rests on the Shapiro-based
agreement lemmas that live in this module.  The remaining non-positive range
`n ≤ 0` is discharged by dimension shifting (task `foundations-10-2-4-1-2`),
using the δ-commutation of `tateRes` (`tateRes_comp_tateδ`), `tateCor`
(`tateδ_comp_tateCor`) and `tateNormGH`, plus Tate-acyclicity of the induced
dimension-shift term. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — res∘cor = N_{G/H}, normal H, all n
theorem tateRes_comp_tateCor_normal (A : Rep k G) (H : Subgroup G) [Finite ↥H]
    [Finite (G ⧸ H)] [H.Normal] (n : ℤ) :
    tateCor A H n ≫ tateRes A H n = tateNormGH A H n := by
  by_cases hn : 1 ≤ n
  · -- Positive Tate range `n ≥ 1`: lift `n` to `ℕ` and apply the agreement half.
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ℤ) = n := ⟨n.toNat, by omega⟩
    have : NeZero m := ⟨by omega⟩
    exact tateRes_comp_tateCor_normal_pos A H m
  · -- Non-positive range `n ≤ 0`: dimension shifting.  Pick `p : ℕ` large enough
    -- that `n + p ≥ 1`; on the shifted module `A₋ₚ = shiftDownIter A p` the
    -- positive-range base `tateRes_comp_tateCor_normal_pos` holds in degree
    -- `n + p ≥ 1`.  Both `cor ≫ res` and `tateNormGH` commute with the iterated
    -- down-shift iso `tateShiftDownIso`, so the identity transports back to `n`.
    set p : ℕ := (1 - n).toNat with hpdef
    have hge : 1 ≤ n + (p : ℤ) := by
      have := Int.self_le_toNat (1 - n); omega
    set m : ℕ := (n + (p : ℤ)).toNat with hmdef
    have hmcast : (m : ℤ) = n + (p : ℤ) := Int.toNat_of_nonneg (by omega)
    have : NeZero m := ⟨by omega⟩
    -- Base identity on the shifted module in degree `m = n + p ≥ 1`
    -- (`tateResCorComp` unfolds to `cor ≫ res`, so the positive base has this type).
    -- Pin `shiftDownIter`'s free representation universe `u_3` to `u` (its signature
    -- returns `Rep.{max u_G u_3, ..}`; unconstrained here it leaks a stuck
    -- `max ?a ?b = u` universe metavariable — ELABORATION.md technique 6).
    have base : tateResCorComp (shiftDownIter A p) H (n + p)
        = tateNormGH (shiftDownIter A p) H (n + p) := by
      rw [tateResCorComp_eq, ← hmcast]
      exact tateRes_comp_tateCor_normal_pos (shiftDownIter A p) H m
    -- Iterated shift naturality of both sides.
    have hf := tateResCorComp_tateShiftDownIso_naturality A H n p
    have hg := tateNormGH_tateShiftDownIso_naturality A H n p
    rw [base, ← hg] at hf
    -- Cancel the iso on the right; `tateResCorComp A H n` is defeq to `cor ≫ res`.
    have := (Iso.cancel_iso_hom_right _ _ (tateShiftDownIso A H n p)).1 hf
    rwa [tateResCorComp_eq] at this

/-- **Mackey hinge: the `G/H`-norm fixes the restriction image up to the index**
(`foundations:tate-cor-res`, Prop. 1.20).  Post-composing the Tate restriction
`tateRes` with the coset-sum norm `tateNormGH = tateCor ∘ tateRes` recovers `[G:H]`
times the restriction, by folding in the two proved hinges
`tateRes_comp_tateCor_normal` (`tateCor ≫ tateRes = tateNormGH`) and
`tateCor_comp_tateRes` (`tateRes ≫ tateCor = [G:H] • 𝟙`):
`tateRes ≫ tateNormGH = tateRes ≫ tateCor ≫ tateRes = ([G:H] • 𝟙) ≫ tateRes`.

This is the abstract, group-theoretic core of the profinite-cohomology
"coset transfer fixes the norm image" bridge on the `P ⧸ U` layer (`P := K ⊔ U`,
`U ◁ P`): the coset transfer, after the second-isomorphism relabel, is exactly
`tateNormGH` across `U ⊂ P`, so on a class in the image of the restriction it acts
as `[P:U] • 𝟙`; the surviving index factor is cancelled downstream against the
invertibility of the norm `coeffNorm` at the negative Tate degree (finite-group
Tate acyclicity of the induced coefficient). -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20); profinite-cohom:functor-limit (b)
theorem tateRes_comp_tateNormGH (A : Rep k G) (H : Subgroup G) [Finite ↥H]
    [Finite (G ⧸ H)] [H.Normal] (n : ℤ) :
    tateRes A H n ≫ tateNormGH A H n = H.index • tateRes A H n := by
  rw [← tateRes_comp_tateCor_normal A H n, ← Category.assoc,
    tateCor_comp_tateRes A H n, Preadditive.nsmul_comp, Category.id_comp]

/-- **Mackey hinge (dual): the `G/H`-norm fixes the corestriction image up to the
index** (`foundations:tate-cor-res`, Prop. 1.20).  Pre-composing the coset-sum
norm `tateNormGH = tateCor ∘ tateRes` with the Tate corestriction `tateCor`
recovers `[G:H]` times the corestriction:
`tateNormGH ≫ tateCor = tateCor ≫ tateRes ≫ tateCor = tateCor ≫ ([G:H] • 𝟙)`,
again by `tateRes_comp_tateCor_normal` and `tateCor_comp_tateRes`.  This is the
corestriction-side statement of the same Mackey hinge feeding the
profinite-cohomology transfer bridge on the `P ⧸ U` layer. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20); profinite-cohom:functor-limit (b)
theorem tateNormGH_comp_tateCor (A : Rep k G) (H : Subgroup G) [Finite ↥H]
    [Finite (G ⧸ H)] [H.Normal] (n : ℤ) :
    tateNormGH A H n ≫ tateCor A H n = H.index • tateCor A H n := by
  rw [← tateRes_comp_tateCor_normal A H n, Category.assoc,
    tateCor_comp_tateRes A H n, Preadditive.comp_nsmul, Category.comp_id]

end TateCohomology
