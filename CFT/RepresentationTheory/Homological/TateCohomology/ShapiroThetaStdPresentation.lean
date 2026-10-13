/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroThetaStdReindex

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroHomologyIsoOpCancelUp

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroNaturalityCore

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroRestrictedHomConnectData


/-!
# Foundations: `ThetaStd` ℤ/complete-standard presentation bridge

blueprint.tex `foundations:restr-complete` (Lemma 1.19), `foundations:shapiro`
(Prop. 1.13).

This module bridges the ℤ / complete-standard / `barCmpLift` presentation of
`ThetaStd H B` (`ShapiroThetaStdReindex.lean`) towards the ℕ `standardComplex`
transport endpoint (`resCoindYonedaIso B` applied to `(standardComplex k G).op`)
of the CRUX2 naturality core
(`resCoindYonedaIso_barStdComparison_naturality_homologyMap`,
`ShapiroNaturalityCore.lean`).  It is piece (3) of the residual
`homologyMap_ThetaStd_transport_naturality_residual`
(`foundations-10-2-5-1-1-2-1-3-1-5-2-3-1`).

## The two legs of `ThetaStd`

By construction (`Shapiro.lean`)
`Theta H B = reshapeMap rfl ((mapHC (resCoindYonedaIso B) (down ℤ).symm).app
(completeStandardResolution k G).complex.op).inv ≫ barCmpLiftHomComplexMapUp H B`,
i.e. the coefficient transport of `resCoindYonedaIso B` along the *complete
standard* resolution, followed by the `barCmpLift`-induced `H`-side change of
resolution.  We name the coefficient leg `ThetaCoefTransportUp` and record:

* `Theta_eq_coefTransportUp_comp` — `Theta` is the composite of the two legs
  (degreewise `rfl`);
* `homologyMap_coefTransportUp_eq` — the leg's degree-`n` homology map is the
  homology map of the *plain* `(down ℤ).symm` complete-standard
  `resCoindYonedaIso` transport `.inv` (the `reshapeMap rfl` relabel is invisible
  to homology, `homologyMap_reshapeMap_downSymm_up`);
* `homologyMap_ThetaStd_zPresentation` — the ℤ→ℕ positive reindex
  (`homologyMap_Theta_reindex` + `csHomComplexHomologyIsoPos`) exhibits
  `homologyMap (ThetaStd H B) n` as the reindexed composite of the two legs'
  ℤ homology maps.  This is the exact `csHomComplexHomologyIsoPos` /
  `barCmpLift` presentation the residual assembly consumes on the `ThetaStd`
  side.

The coefficient leg `ThetaCoefTransportUp` is, degreewise in positive degree, the
`resCoindYonedaIso B` transport over `(standardComplex k G).op` (recall
`completeStandardComplex.X_ofNat : (completeStandardComplex k G).X (n:ℤ) =
(standardComplex k G).X n` by `rfl`), i.e. the `.inv` of the naturality core's
std endpoint — so this presentation reconciles `ThetaStd`'s coefficient transport
against `resCoindYonedaIso_barStdComparison_naturality_homologyMap`'s
`RCY.app (standardComplex k G).op` factor once the parent assembly supplies the
restricted-side ℤ→ℕ reindex (see the module scope note below).

## Circularity

Nothing here routes through `completeStandardHomComplexIsoGroupCohomology` or the
`-5-1` bridge; the reindex is purely the `csHomConnectData` positive-degree
`homologyIsoPos` packaged as `csHomComplexHomologyIsoPos`.

## Scope note (what is *not* here)

Fully rewriting the ℤ complete-standard coefficient homology map
`homologyMap (ThetaCoefTransportUp H B) (n:ℤ)` as the *ℕ* `(down ℕ).symm`
`standardComplex` naturality-core std endpoint requires a positive ℤ→ℕ homology
reindex for the **restricted** complete-standard Hom complex (the codomain of
`ThetaCoefTransportUp`, `completeStandardHomComplexRestrictedUp H B`) — the
restricted analogue of `csHomComplexHomologyIsoPos`.  That reindex is shared with
the `barCmpLift` leg's ℕ form (parent piece (2), `…-2`), so it is inserted at the
seam by the residual assembly rather than here.
-/

@[expose] public section

open CategoryTheory Rep Opposite

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

attribute [local instance] Fintype.ofFinite in
/-- **The coefficient-transport leg of `Theta`.**  The `reshapeMap rfl` relabel
(onto `ComplexShape.up ℤ`) of the `(down ℤ).symm` transport of the coefficient
natural iso `resCoindYonedaIso B` along the complete standard resolution — the
first leg of `Theta H B`.  Its codomain is the restricted complete-standard Hom
complex `completeStandardHomComplexRestrictedUp H B`; composing with the `H`-side
`barCmpLiftHomComplexMapUp H B` recovers `Theta H B` (`Theta_eq_coefTransportUp_comp`).
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13) -/
noncomputable def ThetaCoefTransportUp (H : Subgroup G) [Finite ↥H] [DecidableEq G]
    [DecidableEq ↥H] (B : Rep k ↥H) :
    completeStandardHomComplex (Rep.coind H.subtype B : Rep.{u, u, u} k G) ⟶
      completeStandardHomComplexRestrictedUp H B :=
  HomologicalComplex.reshapeMap (rfl : (ComplexShape.down ℤ).symm = ComplexShape.up ℤ)
    ((NatIso.mapHomologicalComplex (resCoindYonedaIso B) (ComplexShape.down ℤ).symm).app
      ((completeStandardResolution k G).complex.op)).inv

/-- **`Theta` factors as its coefficient-transport leg then the `barCmpLift`
leg.**  By definition of `Theta` (`Shapiro.lean`) this holds degreewise by `rfl`.
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13) -/
lemma Theta_eq_coefTransportUp_comp (H : Subgroup G) [Finite ↥H] [DecidableEq G]
    [DecidableEq ↥H] (B : Rep k ↥H) :
    Theta H B = ThetaCoefTransportUp H B ≫ barCmpLiftHomComplexMapUp H B := by
  apply HomologicalComplex.hom_ext
  intro i
  rfl

/-- **The coefficient leg's homology map is the plain complete-standard
`resCoindYonedaIso` transport.**  The `reshapeMap rfl` relabel is invisible to
`homologyMap` (`homologyMap_reshapeMap_downSymm_up`), so the degree-`n` homology
map of `ThetaCoefTransportUp H B` is the homology map of the `(down ℤ).symm`
complete-standard `resCoindYonedaIso B` transport `.inv` — the ℤ complete-standard
form of the naturality core's std endpoint.
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13) -/
theorem homologyMap_coefTransportUp_eq (H : Subgroup G) [Finite ↥H] [DecidableEq G]
    [DecidableEq ↥H] (B : Rep k ↥H) (n : ℤ) :
    HomologicalComplex.homologyMap (ThetaCoefTransportUp H B) n
      = HomologicalComplex.homologyMap
          ((NatIso.mapHomologicalComplex (resCoindYonedaIso B) (ComplexShape.down ℤ).symm).app
            ((completeStandardResolution k G).complex.op)).inv n :=
  HomologicalComplex.homologyMap_reshapeMap_downSymm_up _ n

/-- **`ThetaStd`'s ℤ/complete-standard presentation on homology.**  For `n ≥ 1`,
`homologyMap (ThetaStd H B) n` is the `csHomComplexHomologyIsoPos`-reindexed
composite of the two legs' ℤ homology maps: the coefficient transport
`ThetaCoefTransportUp H B` (the complete-standard `resCoindYonedaIso B` transport)
followed by the `H`-side change of resolution `barCmpLiftHomComplexMapUp H B`.

Route: `homologyMap_Theta_reindex` moves `homologyMap (ThetaStd) n` to the ℤ
`homologyMap (Theta) (n:ℤ)` sandwiched by `csHomComplexHomologyIsoPos`, then
`Theta_eq_coefTransportUp_comp` + `homologyMap_comp` splits the two legs.  This is
the presentation the residual assembly consumes on the `ThetaStd` side; combined
with `homologyMap_coefTransportUp_eq` it exposes the ℤ complete-standard
`resCoindYonedaIso` transport as the coefficient factor, ready to be matched
against the naturality core's `RCY.app (standardComplex k G).op` std endpoint
(once the residual assembly supplies the restricted-side ℤ→ℕ reindex; see the
module scope note).
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13) -/
theorem homologyMap_ThetaStd_zPresentation (H : Subgroup G) [Finite ↥H] [DecidableEq G]
    [DecidableEq ↥H] (B : Rep k ↥H) (n : ℕ) [NeZero n] :
    HomologicalComplex.homologyMap (ThetaStd H B) n
      = (csHomComplexHomologyIsoPos (Rep.coind H.subtype B : Rep.{u, u, u} k G) n).inv
          ≫ HomologicalComplex.homologyMap (ThetaCoefTransportUp H B) (n : ℤ)
            ≫ HomologicalComplex.homologyMap (barCmpLiftHomComplexMapUp H B) (n : ℤ)
              ≫ (csHomComplexHomologyIsoPos B n).hom := by
  rw [Iso.eq_inv_comp, ← homologyMap_Theta_reindex, Theta_eq_coefTransportUp_comp,
    HomologicalComplex.homologyMap_comp, Category.assoc]

/-! ## The coefficient leg as a `ConnectData.map`, and its ℤ→ℕ positive reindex

The coefficient leg `ThetaCoefTransportUp H B` is a chain map of two ℤ-graded
complete-standard Hom complexes.  We give it a `CochainComplex.ConnectData.map`
presentation between `csHomConnectData (coind B)` (domain) and the RESTRICTED
`restrictedHomConnectData H B` (codomain), whose positive part `ThetaStdCoef H B`
is the ℕ-graded `standardComplex` coefficient transport and whose negative part
`ThetaDualStdCoef H B` is its dual-standard restriction.  Applying
`CochainComplex.ConnectData.homologyMap_map_of_eq_succ` (exactly as in
`homologyMap_Theta_reindex`, but with the codomain reindex supplied by the
restricted analogue `completeStandardHomRestrictedHomologyIsoPos`) yields the
ℤ→ℕ positive reindex compatibility for the coefficient leg alone. -/

/-- **The coefficient leg conjugated onto the two `ConnectData` cochain complexes.**
The chain map `(csHomConnectData (coind B)).cochainComplex ⟶
(restrictedHomConnectData H B).cochainComplex` obtained by conjugating
`ThetaCoefTransportUp H B` with the two degreewise-`rfl` reshape isos
`csHomComplexIso` / `restrictedHomComplexIso`.  Working over the `ConnectData`
cochain complexes (rather than the folded `completeStandardHomComplex*`) keeps the
degreewise differentials cheap — `ConnectData.cochainComplex.d` reduces to the
positive/negative half's `d` by `ConnectData.d_ofNat`/`d_negSucc` — which avoids
the `whnf` elaboration wall of comparing `completeStandardHomComplexRestrictedUp`'s
reshaped `resFunctor` differential head-on.
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13) -/
noncomputable def coefConnectMap (H : Subgroup G) [Finite ↥H] [DecidableEq G]
    [DecidableEq ↥H] (B : Rep k ↥H) :
    (csHomConnectData (Rep.coind H.subtype B : Rep.{u, u, u} k G)).cochainComplex ⟶
      (restrictedHomConnectData H B).cochainComplex :=
  (csHomComplexIso (Rep.coind H.subtype B : Rep.{u, u, u} k G)).hom
    ≫ ThetaCoefTransportUp H B ≫ (restrictedHomComplexIso H B).inv

/-- **Positive-degree part of the coefficient transport.**  The ℕ-graded
`standardComplex`-level coefficient transport
`(standardComplex k G).linearYonedaObj k (coind B) ⟶
(restrictedStandardComplex H).linearYonedaObj k B` that `ThetaCoefTransportUp H B`
restricts to in non-negative degrees, read off `coefConnectMap` at `ofNat`
degrees (degreewise the objects agree by `completeStandardComplex.X_ofNat`
transported through `linearYonedaObj`).
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13) -/
noncomputable def ThetaStdCoef (H : Subgroup G) [Finite ↥H] [DecidableEq G]
    [DecidableEq ↥H] (B : Rep k ↥H) :
    (Rep.standardComplex k G).linearYonedaObj k (Rep.coind H.subtype B : Rep.{u, u, u} k G) ⟶
      (restrictedStandardComplex H).linearYonedaObj k B where
  f n := (coefConnectMap H B).f (n : ℤ)
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    subst hij
    exact (coefConnectMap H B).comm (i : ℤ) ((i : ℤ) + 1)

/-- **Negative-degree part of the coefficient transport.**  The restricted
dual-standard Hom chain map `dualStandardComplexHomComplex (coind B) ⟶
restrictedDualStandardComplexHomComplex H B` that `ThetaCoefTransportUp H B`
restricts to in strictly-negative degrees, read off `coefConnectMap` at
`negSucc` degrees.
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13) -/
noncomputable def ThetaDualStdCoef (H : Subgroup G) [Finite ↥H] [DecidableEq G]
    [DecidableEq ↥H] (B : Rep k ↥H) :
    dualStandardComplexHomComplex (Rep.coind H.subtype B : Rep.{u, u, u} k G) ⟶
      restrictedDualStandardComplexHomComplex H B where
  f n := (coefConnectMap H B).f (Int.negSucc n)
  comm' i j hij := by
    rw [ComplexShape.down_Rel] at hij
    subst hij
    exact (coefConnectMap H B).comm (Int.negSucc (j + 1)) (Int.negSucc j)

/-- **`coefConnectMap` is the `ConnectData.map` of its two halves.**  Componentwise
by `rfl`: at `ofNat n` it is `ThetaStdCoef H B` and at `negSucc n` it is
`ThetaDualStdCoef H B`, exactly the `ConnectData.map` case split.
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13) -/
lemma coefConnectMap_eq_connectMap (H : Subgroup G) [Finite ↥H] [DecidableEq G]
    [DecidableEq ↥H] (B : Rep k ↥H) :
    coefConnectMap H B
      = (csHomConnectData (Rep.coind H.subtype B : Rep.{u, u, u} k G)).map
          (restrictedHomConnectData H B) (ThetaDualStdCoef H B) (ThetaStdCoef H B)
          (by exact (coefConnectMap H B).comm (Int.negSucc 0) 0) := by
  refine HomologicalComplex.hom_ext _ _ (fun i => ?_)
  match i with
  | (n : ℕ) => rfl
  | Int.negSucc n => rfl

/-- **The coefficient leg as a `ConnectData.map`.**  Transported across the two
reshape isos `csHomComplexIso` / `restrictedHomComplexIso`, `ThetaCoefTransportUp H B`
is exactly the `ConnectData.map` of its negative part `ThetaDualStdCoef H B` and
positive part `ThetaStdCoef H B` (exact analog of `Theta_eq_connectMap`).  Obtained
by cancelling the two reshape isos in the definition of `coefConnectMap` and
substituting `coefConnectMap_eq_connectMap`.
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13) -/
lemma coefTransport_eq_connectMap (H : Subgroup G) [Finite ↥H] [DecidableEq G]
    [DecidableEq ↥H] (B : Rep k ↥H) :
    ThetaCoefTransportUp H B
      = (csHomComplexIso (Rep.coind H.subtype B : Rep.{u, u, u} k G)).inv
          ≫ (csHomConnectData (Rep.coind H.subtype B : Rep.{u, u, u} k G)).map
              (restrictedHomConnectData H B) (ThetaDualStdCoef H B) (ThetaStdCoef H B)
              (by exact (coefConnectMap H B).comm (Int.negSucc 0) 0)
          ≫ (restrictedHomComplexIso H B).hom := by
  rw [← coefConnectMap_eq_connectMap, coefConnectMap]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **ℤ→ℕ positive-degree reindex of the coefficient leg.**  For `n ≥ 1`, the
degree-`n` (ℤ) homology map of `ThetaCoefTransportUp H B`, post-composed with the
restricted reindex `completeStandardHomRestrictedHomologyIsoPos H B n`, equals the
domain reindex `csHomComplexHomologyIsoPos (coind B) n` pre-composed with the
degree-`n` (ℕ) homology map of the positive part `ThetaStdCoef H B`.

Exact analog of `homologyMap_Theta_reindex`, but with the codomain reindex
supplied by the restricted analogue `completeStandardHomRestrictedHomologyIsoPos`
(the prerequisite `…-3-1`) rather than `csHomComplexHomologyIsoPos B`.
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13) -/
theorem homologyMap_coefTransport_reindex (H : Subgroup G) [Finite ↥H] [DecidableEq G]
    [DecidableEq ↥H] (B : Rep k ↥H) (n : ℕ) [NeZero n] :
    HomologicalComplex.homologyMap (ThetaCoefTransportUp H B) (n : ℤ)
        ≫ (completeStandardHomRestrictedHomologyIsoPos H B n).hom
      = (csHomComplexHomologyIsoPos (Rep.coind H.subtype B : Rep.{u, u, u} k G) n).hom
          ≫ HomologicalComplex.homologyMap (ThetaStdCoef H B) n := by
  have key := CochainComplex.ConnectData.homologyMap_map_of_eq_succ
    (h := csHomConnectData (Rep.coind H.subtype B : Rep.{u, u, u} k G))
    (h' := restrictedHomConnectData H B)
    (fK := ThetaDualStdCoef H B) (fL := ThetaStdCoef H B)
    (f_comm := by exact (coefConnectMap H B).comm (Int.negSucc 0) 0) n (n : ℤ) rfl
  rw [coefTransport_eq_connectMap, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp, key, csHomComplexHomologyIsoPos,
    completeStandardHomRestrictedHomologyIsoPos, Iso.trans_hom, Iso.trans_hom,
    HomologicalComplex.homologyMapIso_hom, HomologicalComplex.homologyMapIso_hom,
    Iso.symm_hom, Iso.symm_hom]
  simp only [Category.assoc, ← HomologicalComplex.homologyMap_comp_assoc,
    Iso.hom_inv_id, HomologicalComplex.homologyMap_id, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]

/-! ## Bridge to the ℕ `standardComplex` naturality-core std endpoint

The positive part `ThetaStdCoef H B` is, degreewise, the `resCoindYonedaIso B`
inverse component over the standard resolution (`completeStandardComplex.X_ofNat`
transported through the two reshape isos).  It therefore coincides, up to the two
degreewise-`rfl` `linearYonedaObj ↔ mapHomologicalComplex (down ℕ).symm` bridges
(`stdLinearYonedaIsoNaturalityEndpointCoind` on the domain/coind side,
`restrictedStdLinearYonedaIsoNaturalityEndpoint` on the codomain/restricted side),
with the *inverse* of the naturality-core std endpoint
`(NatIso.mapHomologicalComplex (resCoindYonedaIso B) (down ℕ).symm).hom.app
(standardComplex k G).op` (`resCoindYonedaIso_barStdComparison_naturality_homologyMap`,
`ShapiroNaturalityCore.lean`) — the coefficient leg is the `.inv` transport
(`G → F`), the naturality-core std endpoint the `.hom` transport (`F → G`). -/

/-- **Coind-side `linearYonedaObj ↔ mapHomologicalComplex (down ℕ).symm` bridge.**
The degreewise-`rfl` iso identifying `(standardComplex k G).linearYonedaObj k (coind B)`
(the domain of `ThetaStdCoef`, and the codomain of the naturality-core std
endpoint) with the `(down ℕ).symm` `standardComplex`-transport of
`(linearYoneda k (Rep k G)).obj (coind B)`.  Mirrors
`restrictedStdLinearYonedaIsoNaturalityEndpoint` on the coind/`G` side.
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13) -/
noncomputable def stdLinearYonedaIsoNaturalityEndpointCoind (H : Subgroup G) [Finite ↥H]
    [DecidableEq G] [DecidableEq ↥H] (B : Rep k ↥H) :
    (Rep.standardComplex k G).linearYonedaObj k (Rep.coind H.subtype B : Rep.{u, u, u} k G) ≅
      ((((linearYoneda k (Rep k G)).obj
            (Rep.coind H.subtype B : Rep.{u, u, u} k G)).mapHomologicalComplex
          (ComplexShape.down ℕ).symm).obj ((Rep.standardComplex k G).op)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun _ => Iso.refl _)
    (fun i j hij => by simp only [Iso.refl_hom]; rfl)

omit [Finite G] in
/-- API for `stdLinearYonedaIsoNaturalityEndpointCoind`: its `hom` is the identity chain map
(the two complexes agree degreewise by `rfl`).  Consumers rewrite with this instead of
unfolding the definition. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13)
lemma stdLinearYonedaIsoNaturalityEndpointCoind_hom (H : Subgroup G) [Finite ↥H]
    [DecidableEq G] [DecidableEq ↥H] (B : Rep k ↥H) :
    (stdLinearYonedaIsoNaturalityEndpointCoind H B).hom = 𝟙 _ :=
  rfl

/-- **`ThetaStdCoef` is the inverse of the naturality-core std endpoint.**  Chain
identity: transported across the two degreewise-`rfl` bridges, the positive
coefficient transport `ThetaStdCoef H B` equals the `.inv` component of the
naturality-core std natural iso at `(standardComplex k G).op`.  Componentwise by
`rfl` (both sides are `(resCoindYonedaIso B).inv.app ((standardComplex k G).X n).op`
after the `completeStandardComplex.X_ofNat` identification).
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13) -/
lemma ThetaStdCoef_eq_naturalityEndpoint_inv (H : Subgroup G) [Finite ↥H] [DecidableEq G]
    [DecidableEq ↥H] (B : Rep k ↥H) :
    ThetaStdCoef H B
      = (stdLinearYonedaIsoNaturalityEndpointCoind H B).hom
          ≫ (NatIso.mapHomologicalComplex (resCoindYonedaIso B)
              (ComplexShape.down ℕ).symm).inv.app ((Rep.standardComplex k G).op)
          ≫ (restrictedStdLinearYonedaIsoNaturalityEndpoint H B).inv := by
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  simp only [stdLinearYonedaIsoNaturalityEndpointCoind,
    restrictedStdLinearYonedaIsoNaturalityEndpoint,
    ]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Homology-level bridge to the naturality-core std endpoint.**  The degree-`n`
homology map of the positive coefficient transport `ThetaStdCoef H B` equals the
homology map of the `.inv` component of the naturality-core std natural iso
(`resCoindYonedaIso_barStdComparison_naturality_homologyMap`,
`ShapiroNaturalityCore.lean`), transported across the two `linearYonedaObj ↔
mapHomologicalComplex (down ℕ).symm` bridges.
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13) -/
theorem homologyMap_ThetaStdCoef_eq_naturalityEndpoint_inv (H : Subgroup G) [Finite ↥H]
    [DecidableEq G] [DecidableEq ↥H] (B : Rep k ↥H) (n : ℕ) :
    HomologicalComplex.homologyMap (ThetaStdCoef H B) n
      = HomologicalComplex.homologyMap (stdLinearYonedaIsoNaturalityEndpointCoind H B).hom n
          ≫ HomologicalComplex.homologyMap
              ((NatIso.mapHomologicalComplex (resCoindYonedaIso B)
                  (ComplexShape.down ℕ).symm).inv.app ((Rep.standardComplex k G).op)) n
          ≫ HomologicalComplex.homologyMap
              (restrictedStdLinearYonedaIsoNaturalityEndpoint H B).inv n := by
  rw [ThetaStdCoef_eq_naturalityEndpoint_inv, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp]

set_option backward.isDefEq.respectTransparency false in
/-- **The residual reconciliation on homology (deliverable of piece (3)).**  For
`n ≥ 1`, the ratio the parent residual assembly must substitute: the ℤ
complete-standard coefficient transport `homologyMap (ThetaCoefTransportUp H B) (n:ℤ)`
(as it appears inside `homologyMap_ThetaStd_zPresentation`), reindexed by
`csHomComplexHomologyIsoPos (coind B)` on the domain and
`completeStandardHomRestrictedHomologyIsoPos H B` on the codomain, equals the
ℕ `standardComplex` naturality-core std endpoint `.inv`
(`resCoindYonedaIso_barStdComparison_naturality_homologyMap`), transported across
the two `linearYonedaObj ↔ mapHomologicalComplex (down ℕ).symm` bridges.

This reconciles the `(down ℤ).symm`/complete-standard/`csHomComplexHomologyIsoPos`
presentation of `ThetaStd`'s coefficient transport against the `(down ℕ).symm`
`standardComplex` `resCoindYonedaIso` transport, so the parent assembly can
substitute one for the other.
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13) -/
theorem homologyMap_coefTransport_reindex_eq_naturalityEndpoint_inv (H : Subgroup G)
    [Finite ↥H] [DecidableEq G] [DecidableEq ↥H] (B : Rep k ↥H) (n : ℕ) [NeZero n] :
    HomologicalComplex.homologyMap (ThetaCoefTransportUp H B) (n : ℤ)
        ≫ (completeStandardHomRestrictedHomologyIsoPos H B n).hom
      = (csHomComplexHomologyIsoPos (Rep.coind H.subtype B : Rep.{u, u, u} k G) n).hom
          ≫ HomologicalComplex.homologyMap (stdLinearYonedaIsoNaturalityEndpointCoind H B).hom n
          ≫ HomologicalComplex.homologyMap
              ((NatIso.mapHomologicalComplex (resCoindYonedaIso B)
                  (ComplexShape.down ℕ).symm).inv.app ((Rep.standardComplex k G).op)) n
          ≫ HomologicalComplex.homologyMap
              (restrictedStdLinearYonedaIsoNaturalityEndpoint H B).inv n := by
  rw [homologyMap_coefTransport_reindex, homologyMap_ThetaStdCoef_eq_naturalityEndpoint_inv]

/-! ## The `barCmpLift` H-side leg as a `ConnectData.map`, and its ℤ→ℕ positive reindex

Mirror of the coefficient-leg construction above, for the *other* leg of
`ThetaStd`: the `barCmpLift`-induced `H`-side change of resolution
`barCmpLiftHomComplexMapUp H B : completeStandardHomComplexRestrictedUp H B ⟶
completeStandardHomComplex B`.  We conjugate it onto the two `ConnectData`
cochain complexes (`restrictedHomConnectData H B` on the domain,
`csHomConnectData B` on the codomain), read off its positive part
`barCmpLiftStd H B` (an ℕ-graded `standardComplex`-level chain map) and negative
part `barCmpLiftDualStd H B`, and apply
`CochainComplex.ConnectData.homologyMap_map_of_eq_succ` to obtain the ℤ→ℕ
positive reindex `homologyMap_barCmpLift_reindex`.

Combined with the coefficient-leg reindex `homologyMap_coefTransport_reindex`
and the ℤ presentation `homologyMap_ThetaStd_zPresentation`, the shared
restricted reindex `completeStandardHomRestrictedHomologyIsoPos H B` cancels in
the middle of the composite, yielding the clean ℕ factorization
`homologyMap_ThetaStd_eq_coef_comp_barCmpLiftStd`.

As in the coefficient leg, the positive part is read off the `ConnectData`
cochain-complex conjugation `barCmpLiftConnectMap` (whose differentials reduce
via `ConnectData.d_ofNat`/`d_negSucc`), NOT off `barCmpLiftHomComplexMapUp.f`
directly — the direct route hits a `whnf` elaboration wall while the
`…ConnectMap.f` route elaborates at default heartbeats. -/

/-- **The `barCmpLift` leg conjugated onto the two `ConnectData` cochain complexes.**
The chain map `(restrictedHomConnectData H B).cochainComplex ⟶
(csHomConnectData B).cochainComplex` obtained by conjugating
`barCmpLiftHomComplexMapUp H B` with the two degreewise-`rfl` reshape isos
`restrictedHomComplexIso` (domain) / `csHomComplexIso` (codomain).  Working over
the `ConnectData` cochain complexes keeps the degreewise differentials cheap
(`ConnectData.cochainComplex.d` reduces to the positive/negative half's `d`),
avoiding the `whnf` wall of the direct `barCmpLiftHomComplexMapUp.f` route.
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11) -/
noncomputable def barCmpLiftConnectMap (H : Subgroup G) [Finite ↥H] [DecidableEq G]
    [DecidableEq ↥H] (B : Rep k ↥H) :
    (restrictedHomConnectData H B).cochainComplex ⟶
      (csHomConnectData B).cochainComplex :=
  (restrictedHomComplexIso H B).hom
    ≫ barCmpLiftHomComplexMapUp H B ≫ (csHomComplexIso B).inv

/-- **Positive-degree part of the `barCmpLift` leg.**  The ℕ-graded
`standardComplex`-level `H`-side change of resolution
`(restrictedStandardComplex H).linearYonedaObj k B ⟶
(standardComplex k ↥H).linearYonedaObj k B` that `barCmpLiftHomComplexMapUp H B`
restricts to in non-negative degrees, read off `barCmpLiftConnectMap` at `ofNat`
degrees.
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11) -/
noncomputable def barCmpLiftStd (H : Subgroup G) [Finite ↥H] [DecidableEq G]
    [DecidableEq ↥H] (B : Rep k ↥H) :
    (restrictedStandardComplex H).linearYonedaObj k B ⟶
      (Rep.standardComplex k ↥H).linearYonedaObj k B where
  f n := (barCmpLiftConnectMap H B).f (n : ℤ)
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    subst hij
    exact (barCmpLiftConnectMap H B).comm (i : ℤ) ((i : ℤ) + 1)

/-- Degreewise action of `barCmpLiftStd`: on a degree-`n` element (a hom
`x : (restrictedStandardComplex H).X n ⟶ B`) it is precomposition with the explicit bar
comparison component `(barCmp H).f n`.  Consumers rewrite with this instead of unfolding
`barCmpLiftStd`/`barCmpLiftConnectMap`/`barCmpLift`. -/
lemma barCmpLiftStd_f_hom_apply (H : Subgroup G) [Finite ↥H] [DecidableEq G]
    [DecidableEq ↥H] (B : Rep k ↥H) (n : ℕ) (x : (restrictedStandardComplex H).X n ⟶ B) :
    ((barCmpLiftStd H B).f n).hom x = (barCmp H).f n ≫ x := rfl

/-- **Negative-degree part of the `barCmpLift` leg.**  The restricted dual-standard
Hom chain map `restrictedDualStandardComplexHomComplex H B ⟶
dualStandardComplexHomComplex B` that `barCmpLiftHomComplexMapUp H B` restricts
to in strictly-negative degrees, read off `barCmpLiftConnectMap` at `negSucc`
degrees.
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11) -/
noncomputable def barCmpLiftDualStd (H : Subgroup G) [Finite ↥H] [DecidableEq G]
    [DecidableEq ↥H] (B : Rep k ↥H) :
    restrictedDualStandardComplexHomComplex H B ⟶
      dualStandardComplexHomComplex B where
  f n := (barCmpLiftConnectMap H B).f (Int.negSucc n)
  comm' i j hij := by
    rw [ComplexShape.down_Rel] at hij
    subst hij
    exact (barCmpLiftConnectMap H B).comm (Int.negSucc (j + 1)) (Int.negSucc j)

/-- **`barCmpLiftConnectMap` is the `ConnectData.map` of its two halves.**
Componentwise by `rfl`: at `ofNat n` it is `barCmpLiftStd H B` and at `negSucc n`
it is `barCmpLiftDualStd H B`, exactly the `ConnectData.map` case split.
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11) -/
lemma barCmpLiftConnectMap_eq_connectMap (H : Subgroup G) [Finite ↥H] [DecidableEq G]
    [DecidableEq ↥H] (B : Rep k ↥H) :
    barCmpLiftConnectMap H B
      = (restrictedHomConnectData H B).map (csHomConnectData B)
          (barCmpLiftDualStd H B) (barCmpLiftStd H B)
          (by exact (barCmpLiftConnectMap H B).comm (Int.negSucc 0) 0) := by
  refine HomologicalComplex.hom_ext _ _ (fun i => ?_)
  match i with
  | (n : ℕ) => rfl
  | Int.negSucc n => rfl

/-- **The `barCmpLift` leg as a `ConnectData.map`.**  Transported across the two
reshape isos `restrictedHomComplexIso` / `csHomComplexIso`,
`barCmpLiftHomComplexMapUp H B` is exactly the `ConnectData.map` of its negative
part `barCmpLiftDualStd H B` and positive part `barCmpLiftStd H B`.  Obtained by
cancelling the two reshape isos in the definition of `barCmpLiftConnectMap` and
substituting `barCmpLiftConnectMap_eq_connectMap`.
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11) -/
lemma barCmpLift_eq_connectMap (H : Subgroup G) [Finite ↥H] [DecidableEq G]
    [DecidableEq ↥H] (B : Rep k ↥H) :
    barCmpLiftHomComplexMapUp H B
      = (restrictedHomComplexIso H B).inv
          ≫ (restrictedHomConnectData H B).map (csHomConnectData B)
              (barCmpLiftDualStd H B) (barCmpLiftStd H B)
              (by exact (barCmpLiftConnectMap H B).comm (Int.negSucc 0) 0)
          ≫ (csHomComplexIso B).hom := by
  rw [← barCmpLiftConnectMap_eq_connectMap, barCmpLiftConnectMap]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **ℤ→ℕ positive-degree reindex of the `barCmpLift` leg.**  For `n ≥ 1`, the
degree-`n` (ℤ) homology map of `barCmpLiftHomComplexMapUp H B`, post-composed
with the codomain reindex `csHomComplexHomologyIsoPos B n`, equals the domain
reindex `completeStandardHomRestrictedHomologyIsoPos H B n` pre-composed with the
degree-`n` (ℕ) homology map of the positive part `barCmpLiftStd H B`.

Exact analog of `homologyMap_coefTransport_reindex`, with the roles of the
domain/codomain reindexes swapped (here the domain is the *restricted* complex
and the codomain is the *unrestricted* complete-standard Hom complex of `B`).
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11) -/
theorem homologyMap_barCmpLift_reindex (H : Subgroup G) [Finite ↥H] [DecidableEq G]
    [DecidableEq ↥H] (B : Rep k ↥H) (n : ℕ) [NeZero n] :
    HomologicalComplex.homologyMap (barCmpLiftHomComplexMapUp H B) (n : ℤ)
        ≫ (csHomComplexHomologyIsoPos B n).hom
      = (completeStandardHomRestrictedHomologyIsoPos H B n).hom
          ≫ HomologicalComplex.homologyMap (barCmpLiftStd H B) n := by
  have key := CochainComplex.ConnectData.homologyMap_map_of_eq_succ
    (h := restrictedHomConnectData H B)
    (h' := csHomConnectData B)
    (fK := barCmpLiftDualStd H B) (fL := barCmpLiftStd H B)
    (f_comm := by exact (barCmpLiftConnectMap H B).comm (Int.negSucc 0) 0) n (n : ℤ) rfl
  rw [barCmpLift_eq_connectMap, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp, key, csHomComplexHomologyIsoPos,
    completeStandardHomRestrictedHomologyIsoPos, Iso.trans_hom, Iso.trans_hom,
    HomologicalComplex.homologyMapIso_hom, HomologicalComplex.homologyMapIso_hom,
    Iso.symm_hom, Iso.symm_hom]
  simp only [Category.assoc, ← HomologicalComplex.homologyMap_comp_assoc,
    Iso.hom_inv_id, HomologicalComplex.homologyMap_id, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]

/-- **Clean ℕ factorization of `homologyMap (ThetaStd H B)` into its two legs.**
For `n ≥ 1`, the degree-`n` homology map of `ThetaStd H B` factors as the
coefficient leg's positive part `ThetaStdCoef H B` followed by the `barCmpLift`
leg's positive part `barCmpLiftStd H B`.

Proof: expand `homologyMap_ThetaStd_zPresentation`, then use
`homologyMap_barCmpLift_reindex` and `homologyMap_coefTransport_reindex` to
cancel the shared restricted reindex `completeStandardHomRestrictedHomologyIsoPos`
and the coind-side reindex `csHomComplexHomologyIsoPos (coind B)` in the middle.
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13) -/
theorem homologyMap_ThetaStd_eq_coef_comp_barCmpLiftStd (H : Subgroup G) [Finite ↥H]
    [DecidableEq G] [DecidableEq ↥H] (B : Rep k ↥H) (n : ℕ) [NeZero n] :
    HomologicalComplex.homologyMap (ThetaStd H B) n
      = HomologicalComplex.homologyMap (ThetaStdCoef H B) n
          ≫ HomologicalComplex.homologyMap (barCmpLiftStd H B) n := by
  rw [homologyMap_ThetaStd_zPresentation, homologyMap_barCmpLift_reindex,
    ← Category.assoc (HomologicalComplex.homologyMap (ThetaCoefTransportUp H B) (n : ℤ)),
    homologyMap_coefTransport_reindex]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end TateCohomology
