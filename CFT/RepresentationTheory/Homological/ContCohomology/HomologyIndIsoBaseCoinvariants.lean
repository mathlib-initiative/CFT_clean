/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyIndIsoBaseNormalForm

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyBarResolutionBridge

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro

/-!
# Base-degree (`n = 0`) H₀/coinvariants handle for `groupHomology.indIso`

This module delivers the degree-`0` value of Shapiro's homology isomorphism
`groupHomology.indIso S C n : Hₙ(G, Ind_S^G C) ≅ Hₙ(S, C)` (Mathlib
`GroupHomology/Shapiro.lean`) on `H₀`/coinvariants, as an `H0π`-push.

At `n = 0` the Shapiro iso is the **coset-sum / trace** identification on
coinvariants `(Ind_S^G C)_G ≅ C_S`.  Concretely we prove

    H0π (Rep.ind S.subtype C) ≫ (indIso S C 0).hom ≫ (H0Iso C).hom
      = (coinvariantsMk k G).app (Rep.ind S.subtype C) ≫ indTraceCoinv S C,

where `indTraceCoinv S C : (Ind_S^G C)_G ⟶ C_S` is the genuine Shapiro trace,
built from Mathlib's coinvariants Shapiro iso `Rep.coinvariantsTensorIndHom`
(the map `⟦IndV.mk h a⟧ ⊗ b ↦ ⟦a ⊗ ρ(h) b⟧`, specialised at `b` in the trivial
degree-`0` resolution term via the right-unitor identification
`coinvTensorTrivialIso`).  Equivalently, since `H0π C ≫ (H0Iso C).hom =
coinvariantsMk C`, this is the `H0π`-push value `H0π (ind) ≫ indIso.hom =
<coeff> ≫ H0π C` requested by the SIDE-B base-degree homology Mackey bridge,
with `<coeff>` the coinvariants-level Shapiro trace pinned on `Coinvariants.mk`
of the induced-module generators.

## Route

The proof is the assembly of already-landed base-degree building blocks; the sole
remaining crux is one degree-`0` augmentation-naturality square across the
Shapiro coinvariants iso (`coinvIso_homologyMap_zero_comp_aug₀`, deferred to a
follow-up).  The chain:

* `indIso_zero_hom_eq_chainMap_comp_groupHomologyIso_inv`
  (`HomologyIndIsoBaseNormalForm`) unfolds `(indIso S C 0).hom` to the chain-level
  Shapiro map into the restricted-bar `groupHomologyIso` presentation.
* `HomologyBarResolutionBridge.H0Iso_hom_eq_aug₀` (the resolution-generic
  degree-`0` bridge, applied both to `M = C` over `S` with the restricted-bar
  resolution and to `M = Ind_S^G C` over `G` with the bar resolution) turns each
  `groupHomologyIso`-inverse into the genuine augmentation `aug₀`.
* `HomologyBarResolutionBridge.groupHomologyIso_barResolution_hom` reads off the
  `G`-side `homologyMap (inhomogeneousChainsIso _).hom 0` as a `groupHomologyIso`.
* the crux naturality square commutes the `homologyMap` of the Shapiro chain iso
  past the two augmentations, producing `indTraceCoinv`.
* `groupHomology.H0π_comp_H0Iso_hom` collapses the `G`-side back to
  `coinvariantsMk`.

-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree coset-sum)
-/

@[expose] public section

open CategoryTheory Rep Representation groupHomology MonoidalCategory

namespace ContinuousCohomology

universe u

variable {k : Type u} [CommRing k] {G : Type u} [Group G] [DecidableEq G]
  (S : Subgroup G) (C : Rep.{u} k S)

/-- **The degree-`0` Shapiro coinvariants trace** `(Ind_S^G C)_G ⟶ C_S`.

This is Mathlib's coinvariants Shapiro map `Rep.coinvariantsTensorIndHom`,
specialised to the trivial degree-`0` resolution term `Rep.trivial k G k` (the
monoidal unit) and identified with the plain coinvariants on either side by the
right-unitor iso `coinvTensorTrivialIso`.  On generators it is
`⟦IndV.mk h a⟧ ↦ ⟦a⟧` (`coinvariantsTensorIndHom_mk_tmul_indVMk` at the unit),
i.e. the genuine Shapiro trace, NOT a `Rep`-level collapse. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree coset-sum)
@[implicit_reducible]
noncomputable def indTraceCoinv :
    (coinvariantsFunctor k G).obj (Rep.ind.{_, _, _, u} S.subtype C) ⟶
      (coinvariantsFunctor k S).obj C :=
  (coinvTensorTrivialIso (Rep.ind.{_, _, _, u} S.subtype C)).inv ≫
    coinvariantsTensorIndHom S.subtype C (Rep.trivial k G k) ≫
    (coinvTensorTrivialIso C).hom

omit [DecidableEq G] in
set_option backward.isDefEq.respectTransparency false in
/-- **Crux: degree-`0` augmentation naturality across the Shapiro coinvariants iso.**

The `homologyMap` at degree `0` of the (inverse) Shapiro chain iso
`coinvariantsTensorResProjectiveResolutionIso`, post-composed with the `S`-side
genuine augmentation `aug₀ C P_res`, equals the `G`-side genuine augmentation
`aug₀ (Ind_S^G C) (barResolution k G)` post-composed with the Shapiro trace
`indTraceCoinv`.  This is the degree-`0` naturality square relating the two
resolution augmentations through Mathlib's `coinvariantsTensorIndNatIso`.

The proof reduces (via `isoHomologyι₀`-naturality, epi-cancellation of the
degree-`0` `pOpcycles`, and `pOpcycles_comp_aug₀'` on both sides) to the
generator identity `Φ.inv.f 0 ≫ F_C.map (P_res.π.f 0) = F_indC.map (P.π.f 0) ≫
coinvariantsTensorIndHom …`, which is exactly the naturality square of
`coinvariantsTensorIndNatIso.hom` at the bar augmentation `P.π.f 0` (using
`mapProjectiveResolution_π` to identify `P_res.π.f 0` with `Res(P.π.f 0)`). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree coset-sum)
-- Long proof (~45 lines; rule 7). Necessary? Yes: the square is stated at the level of
-- `homologyMap` in degree 0, and the proof is the standard three-step reduction — naturality of
-- `isoHomologyι₀`, epi-cancellation of `pOpcycles`, then `pOpcycles_comp_aug₀'` on both sides —
-- after which it is exactly the naturality of `coinvariantsTensorIndNatIso` at the bar
-- augmentation. Lemma to extract? Those three steps are already Mathlib/`Foundations` lemmas;
-- what is left is the bookkeeping of the two `aug₀` unfoldings. Strategy not circular: the
-- consumer is the degree-0 clause of the Shapiro base iso, proved after this.
theorem coinvIso_homologyMap_zero_comp_aug₀ :
    HomologicalComplex.homologyMap
        (groupHomology.coinvariantsTensorResProjectiveResolutionIso S C
          (Rep.barResolution k G)).inv 0
      ≫ aug₀ C ((Rep.resFunctor.{u} S.subtype).mapProjectiveResolution (Rep.barResolution k G))
      = aug₀ (Rep.ind.{_, _, _, u} S.subtype C) (Rep.barResolution k G) ≫ indTraceCoinv S C := by
  rw [aug₀, aug₀, ← Category.assoc, homologyMap_comp_isoHomologyι₀_hom, Category.assoc,
    Category.assoc]
  refine (cancel_epi _).mpr ?_
  rw [← cancel_epi (((Rep.barResolution k G).complex.coinvariantsTensorObj
    (Rep.ind.{_, _, _, u} S.subtype C)).pOpcycles 0)]
  rw [← Category.assoc _ (HomologicalComplex.opcyclesMap _ 0), HomologicalComplex.p_opcyclesMap,
    Category.assoc, pOpcycles_comp_aug₀']
  rw [← Category.assoc _ _ (indTraceCoinv S C), pOpcycles_comp_aug₀']
  -- `hcancel`: the Shapiro trace collapses the induced-side right-unitor iso.
  have hcancel : (coinvTensorTrivialIso (Rep.ind.{_, _, _, u} S.subtype C)).hom
        ≫ indTraceCoinv S C
      = coinvariantsTensorIndHom S.subtype C (Rep.trivial k G k)
        ≫ (coinvTensorTrivialIso C).hom := by
    rw [indTraceCoinv, Iso.hom_inv_id_assoc]
  -- `h`: the reduced degree-`0` generator identity — naturality of
  -- `coinvariantsTensorIndNatIso.hom` at the bar augmentation `P.π.f 0`.
  have h : (groupHomology.coinvariantsTensorResProjectiveResolutionIso S C
        (Rep.barResolution k G)).inv.f 0
      ≫ ((coinvariantsTensor k S).obj C).map
        (((Rep.resFunctor.{u} S.subtype).mapProjectiveResolution (Rep.barResolution k G)).π.f 0)
      = ((coinvariantsTensor k G).obj (Rep.ind.{_, _, _, u} S.subtype C)).map
        ((Rep.barResolution k G).π.f 0)
        ≫ coinvariantsTensorIndHom S.subtype C (Rep.trivial k G k) := by
    have hPhi : (groupHomology.coinvariantsTensorResProjectiveResolutionIso S C
          (Rep.barResolution k G)).inv.f 0
        = coinvariantsTensorIndHom S.subtype C ((Rep.barResolution k G).complex.X 0) := by
      simp [groupHomology.coinvariantsTensorResProjectiveResolutionIso]
    have hPr : (((Rep.resFunctor.{u} S.subtype).mapProjectiveResolution
          (Rep.barResolution k G)).π.f 0)
        = (Rep.resFunctor.{u} S.subtype).map ((Rep.barResolution k G).π.f 0) := by
      simp only [Functor.mapProjectiveResolution_π, HomologicalComplex.comp_f,
        Functor.mapHomologicalComplex_map_f,
        HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
      exact Category.comp_id _
    have hnat := (coinvariantsTensorIndNatIso S.subtype C).hom.naturality
      ((Rep.barResolution k G).π.f 0)
    simp only [coinvariantsTensorIndNatIso_hom_app, Functor.comp_map] at hnat
    rw [hPhi, hPr]
    exact hnat.symm
  rw [Category.assoc _ _ (indTraceCoinv S C), hcancel,
    ← Category.assoc _ _ (coinvTensorTrivialIso C).hom, h,
    Category.assoc _ _ (coinvTensorTrivialIso C).hom]

omit [DecidableEq G] in
open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **Base-degree (`n = 0`) H₀/coinvariants value of `groupHomology.indIso`.**

Pushing an `H₀(G, Ind_S^G C)` class through Shapiro's iso `indIso S C 0` and the
coinvariants presentation `H0Iso C` is the genuine Shapiro coset-sum trace
`indTraceCoinv` applied to the coinvariants class.  This is the base-degree
`H0π`-push that feeds SIDE-B of the base-degree homology Mackey bridge. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree coset-sum)
theorem H0π_comp_indIso_zero_hom_comp_H0Iso_hom :
    H0π (Rep.ind.{_, _, _, u} S.subtype C) ≫ (groupHomology.indIso S C 0).hom
        ≫ (H0Iso C).hom
      = (coinvariantsMk k G).app (Rep.ind.{_, _, _, u} S.subtype C) ≫ indTraceCoinv S C := by
  -- unfold `indIso` to the chain-level normal form
  rw [indIso_zero_hom_eq_chainMap_comp_groupHomologyIso_inv S C]
  -- `(groupHomologyIso C 0 P_res).inv ≫ (H0Iso C).hom = aug₀ C P_res`
  have hCaug : (groupHomologyIso C 0
        ((Rep.resFunctor.{u} S.subtype).mapProjectiveResolution (Rep.barResolution k G))).inv
      ≫ (H0Iso C).hom
      = aug₀ C ((Rep.resFunctor.{u} S.subtype).mapProjectiveResolution
          (Rep.barResolution k G)) := by
    rw [H0Iso_hom_eq_aug₀ C
      ((Rep.resFunctor.{u} S.subtype).mapProjectiveResolution (Rep.barResolution k G)),
      Iso.inv_hom_id_assoc]
  -- split the chain-level Shapiro `homologyMap` into the two chain maps
  rw [HomologicalComplex.homologyMap_comp]
  simp only [Category.assoc]
  rw [hCaug]
  -- the `inhomogeneousChainsIso` factor is the `G`-side bar `groupHomologyIso`
  rw [← groupHomologyIso_barResolution_hom (Rep.ind.{_, _, _, u} S.subtype C) 0]
  -- apply the crux naturality square
  rw [coinvIso_homologyMap_zero_comp_aug₀ S C]
  -- reassemble the `G`-side `groupHomologyIso ≫ aug₀ = H0Iso`, then collapse via `H0π`
  rw [← reassoc_of% H0Iso_hom_eq_aug₀ (Rep.ind.{_, _, _, u} S.subtype C) (Rep.barResolution k G),
    H0π_comp_H0Iso_hom_assoc]

end ContinuousCohomology
