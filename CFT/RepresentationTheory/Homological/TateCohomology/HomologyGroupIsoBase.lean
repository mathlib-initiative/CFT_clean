/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.HomologyGroupIso


/-!
# Base-degree (`n = 0`) `H0Iso` characterization of `groupHomologyIsoOfCompatiblePair`

For a group isomorphism `e : H₁ ≃* H₂`, coefficient representations `A : Rep k H₁`,
`B : Rep k H₂` and a *compatible* coefficient isomorphism
`φ : Rep.res e.toMonoidHom B ≅ A`, the change-of-group isomorphism on group
homology `groupHomologyIsoOfCompatiblePair e φ 0` is, at base degree `n = 0`,
purely a *coinvariants relabel map*: transported through
`groupHomology.H0Iso` (the `H₀ ≅ coinvariants` identification) it sends a
coinvariants class `Coinvariants.mk _ x` to `Coinvariants.mk _ (φ x)`, where the
coefficient iso `φ` acts *only through its underlying `k`-linear map* — the group
relabel `e` acts only on the (empty, at `n = 0`) index of inhomogeneous chains
and disappears on coinvariants representatives.

Two directions are recorded:

* `groupHomologyIsoOfCompatiblePair_H0Iso_hom_coinvariantsMk` — the forward
  (`.hom`) map, acting through `φ.inv` (`A.V → B.V`);
* `groupHomologyIsoOfCompatiblePair_H0Iso_inv_coinvariantsMk` — the inverse
  (`.inv`) map, acting through `φ.hom` (`B.V → A.V`).

This is FACTOR-3 of the base-degree homology bridge (SIDE-A), where the
application is `e = corLayerEquiv K U`, `φ = tateLayerRelabelIso A K`; the
inverse form is the one the SIDE-A transport consumes.

**On the deliverable statement.** The task text wrote the inverse target as
`Coinvariants.mk _ (φ.inv.hom v)`; that does not typecheck (with `v : B.V`,
`φ.inv.hom : A.V → B.V`).  The genuine `.inv` coefficient action is `φ.hom`
(the `B.V → A.V` half of the compatible pair — exactly the underlying map of
`compatLinearEquiv e φ |>.symm`); the forward `.hom` action is `φ.inv`.  Both
faithful directions are proven here.

blueprint.tex `profinite-cohom:functor-limit` (b) (group-relabel transport);
built on Mathlib `groupHomology.H0Iso` / `H0π` / Functoriality.
-/

@[expose] public section

open CategoryTheory Rep Representation groupHomology

namespace TateCohomology

universe u

variable {k : Type u} [CommRing k] {H₁ H₂ : Type u} [Group H₁] [Group H₂]

/-- The base-degree composite morphism identity underlying the `H0Iso`
characterization of `groupHomologyIsoOfCompatiblePair`: transported through
`H0Iso`, the forward relabel iso is the coinvariants map induced (at the level of
underlying `k`-modules) by the coefficient morphism `φ.inv`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (group-relabel transport, morphism form)
lemma coinvariantsMk_comp_groupHomologyIsoOfCompatiblePair_H0Iso
    (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) :
    (coinvariantsMk k H₁).app A ≫ (groupHomology.H0Iso A).inv
        ≫ (groupHomologyIsoOfCompatiblePair e φ 0).hom ≫ (groupHomology.H0Iso B).hom
      = φ.inv.toModuleCatHom ≫ (coinvariantsMk k H₂).app B := by
  rw [groupHomologyIsoOfCompatiblePair_hom, coinvariantsMk_comp_H0Iso_inv_assoc,
    H0π_comp_map_assoc, H0π_comp_H0Iso_hom]

set_option backward.isDefEq.respectTransparency false in
/-- **Base-degree (`n = 0`) `H0Iso` characterization of
`groupHomologyIsoOfCompatiblePair` — forward (`.hom`) direction.**  For a group
isomorphism `e : H₁ ≃* H₂` and a compatible coefficient iso
`φ : Rep.res e.toMonoidHom B ≅ A`, transporting `(…).hom` through
`groupHomology.H0Iso` acts on a coinvariants class purely through the coefficient
iso `φ.inv` (`A.V → B.V`); the group relabel `e` disappears on representatives. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (group-relabel transport, forward)
lemma groupHomologyIsoOfCompatiblePair_H0Iso_hom_coinvariantsMk
    (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (x : A.V) :
    (groupHomology.H0Iso B).hom.hom
        ((groupHomologyIsoOfCompatiblePair e φ 0).hom.hom
          ((groupHomology.H0Iso A).inv.hom (Representation.Coinvariants.mk A.ρ x)))
      = Representation.Coinvariants.mk B.ρ (φ.inv.hom x) := by
  -- `coinvariantsMk_comp_H0Iso_inv_apply` is now stated with `Coinvariants.mk A.ρ x` directly
  -- (`elementwise` normalizes `((coinvariantsMk k H₁).app A).hom x` away), so no `show` bridge.
  rw [groupHomologyIsoOfCompatiblePair_hom,
    show Representation.Coinvariants.mk A.ρ x = ((coinvariantsMk k H₁).app A).hom x from rfl]
  simp [coinvariantsMk_comp_H0Iso_inv_apply, H0π_comp_map_apply,
    H0π_comp_H0Iso_hom_apply]

/-- **Base-degree (`n = 0`) `H0Iso` characterization of
`groupHomologyIsoOfCompatiblePair` — inverse (`.inv`) direction.**  Transporting
`(…).inv` through `groupHomology.H0Iso` acts on a coinvariants class purely
through the coefficient iso `φ.hom` (`B.V → A.V`); the group relabel `e`
disappears on representatives.  This is the SIDE-A transport shape (FACTOR-3). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (group-relabel transport, inverse)
lemma groupHomologyIsoOfCompatiblePair_H0Iso_inv_coinvariantsMk
    (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (v : B.V) :
    (groupHomology.H0Iso A).hom.hom
        ((groupHomologyIsoOfCompatiblePair e φ 0).inv.hom
          ((groupHomology.H0Iso B).inv.hom (Representation.Coinvariants.mk B.ρ v)))
      = Representation.Coinvariants.mk A.ρ (φ.hom.hom v) := by
  -- Apply the forward characterization to `x := φ.hom.hom v` and cancel the iso.
  have hfwd := groupHomologyIsoOfCompatiblePair_H0Iso_hom_coinvariantsMk e φ (φ.hom.hom v)
  -- `φ.inv.hom (φ.hom.hom v) = v` since `φ.hom ≫ φ.inv = 𝟙`.
  have hcoeff : φ.inv.hom (φ.hom.hom v) = v := by
    change (φ.hom ≫ φ.inv).hom v = v
    rw [φ.hom_inv_id]
    rfl
  rw [hcoeff] at hfwd
  -- Substitute `mk B.ρ v` by the forward value and cancel the iso round-trips.
  rw [← hfwd]
  simp only [← ModuleCat.comp_apply, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id, ModuleCat.id_apply]

end TateCohomology
