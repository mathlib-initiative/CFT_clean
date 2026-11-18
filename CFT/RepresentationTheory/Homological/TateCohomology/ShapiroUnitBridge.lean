/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import CFT.RepresentationTheory.Homological.TateCohomology.Induced

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeOfGroup

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroGlue


/-!
# Foundations: the Shapiro unit / restriction bridge (upstream of Tate)

This module carries the *pure group-cohomology* chain-level identity behind
Shapiro's `res` correspondence: the ordinary restriction `res^G_H` factors as
the coefficient-functorial map induced by the `Res ⊣ Coind` adjunction unit,
followed by Mathlib's group-cohomology Shapiro isomorphism
`groupCohomology.coindIso`:

  `res^G_H = (groupCohomology.coindIso (Res B) n).hom ∘ i_*`,   `i = η_B`.

Its content has **no Tate ingredients**, so it lives here — upstream of both
`CFT/Foundations/TateChangeOfGroup.lean` (which needs the identity to discharge
`unit_realizes_res`, and cannot import the downstream `Shapiro.lean` without a
cycle) and `CFT/Foundations/Shapiro.lean` (whose `res_eq_sh_comp` reuses it).

Everything here was previously proved inside `Shapiro.lean`; it is relocated
unchanged (`shPhi`, `resCoindHomEquiv_symm_comp_unit`,
`linYonedaMap_unit_comp_iso_inv`, `cochainsMap_unit_comp_shPhi`,
`functor_map_unit_comp_coindIso`) and assembled into
`coindIso_unit_realizes_res`.

-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:res (Def. 1.14)
-/

@[expose] public section

open CategoryTheory Rep

universe u

namespace TateCohomology

variable {k G : Type u} [CommRing k] [Group G]

/-- The complex isomorphism `Cⁿ(G, Coind_H^G A) ≅ Hom(Res(H)(bar), A)` underlying
Shapiro's lemma, i.e. the composite of `inhomogeneousCochainsIso` with the
restriction/coinduction hom-adjunction iso `linearYonedaObjResProjectiveResolutionIso`. -/
noncomputable def shPhi (H : Subgroup G) (A : Rep k H) :
    groupCohomology.inhomogeneousCochains ((coindFunctor k H.subtype).obj A) ⟶
      (shRes H).complex.linearYonedaObj k A :=
  (groupCohomology.inhomogeneousCochainsIso (coind H.subtype A) ≪≫
    (groupCohomology.linearYonedaObjResProjectiveResolutionIso (barResolution k G) A).symm).hom

-- Transparent wrapper: `shPhi` is the `hom` of an `Iso.trans` of two Mathlib isos (an iso
-- relabel); tagging it removes the defeq seams in its consumers in
-- `CFT/Foundations/Shapiro.lean` (`sh_zero`, `shPhi_naturality`) (PORT_STANDARD.md §5).
attribute [implicit_reducible] shPhi

/-- Unfolding of Mathlib's `groupCohomology.coindIso` in terms of `shPhi` and the
inverse of `groupCohomologyIso` for the restricted bar resolution. Definitional. -/
theorem coindIso_hom_eq_shPhi (H : Subgroup G) (A : Rep k H) (n : ℕ) :
    (groupCohomology.coindIso A n).hom =
      HomologicalComplex.homologyMap (shPhi H A) n ≫
        (groupCohomologyIso A n (shRes H)).inv :=
  rfl

/-- **Unit/restriction adjunction identity.** The inverse `Res ⊣ Coind`
hom-equivalence applied to `g ≫ η_B` is `Res g`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — unit/restriction adjunction identity
lemma resCoindHomEquiv_symm_comp_unit {P B : Rep k G} (H : Subgroup G) (g : P ⟶ B) :
    (Rep.resCoindHomEquiv H.subtype P (Rep.res H.subtype B)).symm
        (g ≫ (resCoindAdjunction k H.subtype).unit.app B)
      = (resFunctor H.subtype).map g := by
  change ((resCoindAdjunction k H.subtype).homEquiv P (Rep.res H.subtype B)).symm
      (g ≫ (resCoindAdjunction k H.subtype).unit.app B) = (resFunctor H.subtype).map g
  rw [(resCoindAdjunction k H.subtype).homEquiv_naturality_left_symm]
  simp

/-- **Chain-level assembly of the `res` correspondence.** On the (restricted) bar
resolution the postcomposition-by-unit map followed by the inverse adjunction iso
equals the restriction-of-homs chain map `resHomChainMap H B`. Levelwise this is
`resCoindHomEquiv_symm_comp_unit`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — chain-level res correspondence
theorem linYonedaMap_unit_comp_iso_inv (B : Rep k G) (H : Subgroup G) :
    linYonedaMap (barResolution k G).complex ((resCoindAdjunction k H.subtype).unit.app B) ≫
        (groupCohomology.linearYonedaObjResProjectiveResolutionIso
          (barResolution k G) (Rep.res H.subtype B)).inv
      = resHomChainMap H B := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro g
  simp only [HomologicalComplex.comp_f, linYonedaMap, resHomChainMap,
    groupCohomology.linearYonedaObjResProjectiveResolutionIso,
    ]
  exact resCoindHomEquiv_symm_comp_unit H g

-- blueprint.tex foundations:shapiro (Prop. 1.13) — chain-level res correspondence
attribute [local implicit_reducible] Rep.barResolution in
/-- **Chain-level identity behind the `res` correspondence.** The composite of the
coefficient cochain map for the adjunction unit `i` with Shapiro's cochain map
`shPhi` equals the inhomogeneous-cochain comparison of `B` followed by the
restriction-of-homs chain map. Combines
`cochainsMap_comp_inhomogeneousCochainsIso_hom` (chain-level naturality of
`inhomogeneousCochainsIso`) with `linYonedaMap_unit_comp_iso_inv`. -/
theorem cochainsMap_unit_comp_shPhi (B : Rep k G) (H : Subgroup G) :
    groupCohomology.cochainsMap (MonoidHom.id G) ((resCoindAdjunction k H.subtype).unit.app B) ≫
        shPhi H (Rep.res H.subtype B)
      = (groupCohomology.inhomogeneousCochainsIso B).hom ≫ resHomChainMap H B := by
  -- `shPhi` written with the coefficient object in the `(resFunctor ⋙ coindFunctor).obj B` form
  -- (definitionally the `coind` form) so the `inhomogeneousCochainsIso` naturality square lines up
  -- with the codomain of `cochainsMap _ i`. The flag is for `Rep.barResolution` (Mathlib, plain
  -- `def`): `inhomogeneousCochainsIso` lands in `(barComplex k G).linearYonedaObj`, while
  -- `linearYonedaObjResProjectiveResolutionIso` and `resHomChainMap` start at
  -- `(barResolution k G).complex.linearYonedaObj` — already in the statement's right-hand side.
  have hdef : shPhi H (Rep.res H.subtype B)
      = (groupCohomology.inhomogeneousCochainsIso
          ((resFunctor H.subtype ⋙ coindFunctor k H.subtype).obj B)).hom ≫
        (groupCohomology.linearYonedaObjResProjectiveResolutionIso
          (barResolution k G) (Rep.res H.subtype B)).inv := rfl
  rw [hdef, ← Category.assoc, cochainsMap_comp_inhomogeneousCochainsIso_hom, Category.assoc]
  congr 1
  exact linYonedaMap_unit_comp_iso_inv B H

-- The statement composes `(groupCohomology.functor k G n).map i` (objects spelled
-- `(functor k G n).obj _`) with `(coindIso _ n).hom` (objects `groupCohomology _ n`); the two
-- spellings agree only through Mathlib's plain `def`s `groupCohomology.functor` and
-- `groupCohomology`, and `cochainsMap_unit_comp_shPhi` adds `Rep.barResolution`. With the flag
-- off every `rw` here reports "target not type-correct under implicit" (statement-level seam,
-- annotated `upstream`).
-- blueprint.tex foundations:shapiro (Prop. 1.13)
set_option backward.isDefEq.respectTransparency false in
/-- The unit-induced map on `Hⁿ(G, -)` followed by Mathlib's Shapiro isomorphism
`groupCohomology.coindIso` equals the glued restriction map (`map_subtype_eq_glue`).
This is the assembled identity behind the `res` correspondence. -/
theorem functor_map_unit_comp_coindIso (B : Rep k G) (H : Subgroup G) (n : ℕ) :
    (groupCohomology.functor k G n).map ((resCoindAdjunction k H.subtype).unit.app B) ≫
        (groupCohomology.coindIso (Rep.res H.subtype B) n).hom =
      (groupCohomologyIso B n (barResolution k G)).hom ≫
        HomologicalComplex.homologyMap (resHomChainMap H B) n ≫
        (groupCohomologyIso (Rep.res H.subtype B) n (shRes H)).inv := by
  -- `functor.map i = H(cochainsMap (id) i)`; `coindIso` via `coindIso_hom_eq_shPhi`.
  rw [coindIso_hom_eq_shPhi,
    show (groupCohomology.functor k G n).map ((resCoindAdjunction k H.subtype).unit.app B)
      = HomologicalComplex.homologyMap
          (groupCohomology.cochainsMap (MonoidHom.id G)
            ((resCoindAdjunction k H.subtype).unit.app B)) n from rfl,
    ← Category.assoc, ← HomologicalComplex.homologyMap_comp,
    cochainsMap_unit_comp_shPhi, HomologicalComplex.homologyMap_comp, Category.assoc,
    ← groupCohomologyIso_barResolution_hom]

/-- **The adjunction unit realizes ordinary `res` under Shapiro.** The ordinary
restriction `res^G_H` factors through the `Res ⊣ Coind` adjunction unit and
Mathlib's group-cohomology Shapiro iso `groupCohomology.coindIso`. This is the
pure group-cohomology core of `unit_realizes_res` (and, dually, of
`Shapiro.res_eq_sh_comp`), stated upstream of the Tate development. -/
-- blueprint.tex foundations:res (Def. 1.14); foundations:shapiro (Prop. 1.13)
theorem coindIso_unit_realizes_res (A : Rep k G) (H : Subgroup G) (n : ℕ) :
    (groupCohomology.functor k G n).map ((Rep.resCoindAdjunction k H.subtype).unit.app A)
        ≫ (groupCohomology.coindIso (Rep.res H.subtype A) n).hom
      = TateCohomology.res A H n := by
  rw [functor_map_unit_comp_coindIso A H n,
    show res A H n = groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) n from rfl,
    map_subtype_eq_glue A H n]

end TateCohomology
