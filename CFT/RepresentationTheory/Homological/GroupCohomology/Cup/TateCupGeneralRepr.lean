/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateUniqueness


/-!
# A general-bidegree class-level cochain representative for the Tate cup product

This file exposes, as reusable named lemmas, the *general-bidegree, class-level*
complete-resolution cochain representative for the unique Tate cup product
`groupCohomology.tateCup` (`cup:tate`, Prop. 2.13).  It is route-A ingredient (i) for the
deflation–cup projection descent (task
`class-formations-8-3-1-1-1-1-1-4-1-2-1-1-2-1-4-3`): the mixed
positive×nonpositive cup cochain formula that the deflation (`q ≤ 0`) and
inflation (`p, p + q ≥ 2`) cochain legs push through.

## What is assembled here

The heavy homological content already exists:

* `tateCupOfDiagonal D` (`CFT/Cup/CochainDescent.lean`) is the general-degree
  Yoneda/`Hom`-complex model of the cup, obtained from a diagonal approximation
  `D` on the complete standard resolution and transported along the comparison
  bridge `tateCohomologyIsoLinearYonedaHomology` on all three factors.
* `linearYonedaCupHomology_homologyπ_tmul` (`CFT/Cup/CochainDescent.lean`) is the
  class-level cochain representative of the *descended* cup: on classes
  `⟦za⟧ ⊗ ⟦zb⟧` of a pair of `Hom`-complex cocycles it is the homology class of
  the chain-level cocycle cup `cyclesCup D φ p q (za ⊗ₜ zb)`, an explicit
  complete-resolution cochain.
* The uniqueness of the Tate cup (`exists_unique_isTateCup`) identifies `tateCup`
  with `tateCupOfDiagonal D` for *any* diagonal approximation `D`.

The two ingredients below tie these together.  They are stated in *all* integer
bidegrees `(p, q)` (in particular they cover the deflation range `p ≥ 2`,
`q ≤ 0`, `p + q ≥ 2`), with no added hypotheses.

* `tateCup_eq_tateCupOfDiagonal` — the reusable uniqueness identity
  `tateCup = tateCupOfDiagonal D` (previously re-derived inline in
  `TateAssocShiftRight` and `TateUniqueness`).
* `tateCup_homologyπ_tmul` — the general-bidegree class-level cochain
  representative for `tateCup` itself: given complete-resolution cocycles
  `za`, `zb` for the two slots (bridged to the Tate classes `u`, `v`), the value
  `(tateCup A B C φ p q).hom (u ⊗ₜ v)` is the bridge-inverse of the homology
  class of `cyclesCup D φ p q (za ⊗ₜ zb)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed TensorProduct

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/TateUniqueness.lean` does.
noncomputable local instance fintypeOfFiniteTateCupGeneralRepr : Fintype G := Fintype.ofFinite G

open TateCohomology

/-- **Uniqueness identity for the Tate cup product** (`cup:tate`, Prop. 2.13).
For every diagonal approximation `D` on the complete standard resolution, the
unique Tate cup family `tateCup` coincides with the descended concrete family
`tateCupOfDiagonal D`.  This is the uniqueness half of `exists_unique_isTateCup`
applied to `tateCup_isTateCup` and the four `tateCupOfDiagonal_*` clauses; it was
previously re-derived inline in `TateAssocShiftRight` / `TateUniqueness`, and is
extracted here for reuse. -/
-- blueprint.tex cup:tate (Prop. 2.13): uniqueness `tateCup = tateCupOfDiagonal D`
theorem tateCup_eq_tateCupOfDiagonal (D : DiagonalApprox k G) :
    tateCup (k := k) (G := G) = tateCupOfDiagonal D :=
  (exists_unique_isTateCup (k := k) (G := G)).unique tateCup_isTateCup
    { functorial := tateCupOfDiagonal_functorial D
      degree_zero := tateCupOfDiagonal_degree_zero D
      delta_left := tateCupOfDiagonal_delta_left D
      delta_right := tateCupOfDiagonal_delta_right D }

/-- **General-bidegree class-level cochain representative of the Tate cup**
(`cup:tate`, Prop. 2.13; route-A ingredient (i) for the deflation–cup descent).

Fix a diagonal approximation `D`.  Let `za`, `zb` be complete-resolution cocycles
(elements of the Mathlib `cycles` objects of the `Hom`-complexes `homCochainComplex A`,
`homCochainComplex B`) representing, via the comparison bridge
`tateCohomologyIsoLinearYonedaHomology`, the Tate classes `u ∈ Ĥᵖ(A)`, `v ∈ Ĥᵍ(B)`
(hypotheses `hu`, `hv`).  Then the Tate cup value `(tateCup φ p q).hom (u ⊗ₜ v)` is
the bridge-inverse of the homology class of the explicit chain-level cocycle cup
`cyclesCup D φ p q (za ⊗ₜ zb)` (whose underlying cochain is `cochainCup D φ p q` of
the two representatives).

This holds in *all* integer bidegrees `(p, q)` with **no** added hypotheses; in
particular it is valid in the mixed positive×nonpositive range `p ≥ 2`, `q ≤ 0`,
`p + q ≥ 2` needed by the deflation (`q ≤ 0`) and inflation (`p, p + q ≥ 2`)
cochain legs.  It is `tateCup_eq_tateCupOfDiagonal` composed with the descended
representative `linearYonedaCupHomology_homologyπ_tmul`, unfolding the bridge
conjugation of `tateCupOfDiagonal`. -/
-- blueprint.tex cup:tate (Prop. 2.13): general-(p,q) class-level cup cochain representative
theorem tateCup_homologyπ_tmul (D : DiagonalApprox k G) {A B C : Rep k G}
    (φ : A ⊗ B ⟶ C) (p q : ℤ)
    (za : (homCochainComplex A).cycles p) (zb : (homCochainComplex B).cycles q)
    (u : tateCohomology A p) (v : tateCohomology B q)
    (hu : (tateCohomologyIsoLinearYonedaHomology A p).hom.hom u
        = ((homCochainComplex A).homologyπ p).hom za)
    (hv : (tateCohomologyIsoLinearYonedaHomology B q).hom.hom v
        = ((homCochainComplex B).homologyπ q).hom zb) :
    (tateCup A B C φ p q).hom (u ⊗ₜ[k] v)
      = (tateCohomologyIsoLinearYonedaHomology C (p + q)).inv.hom
          (((homCochainComplex C).homologyπ (p + q)).hom
            ((cyclesCup D φ p q).hom (za ⊗ₜ[k] zb))) := by
  -- Unfold the bridge conjugation of `tateCupOfDiagonal` (an `implicit_reducible` composite) on
  -- the tensor `u ⊗ₜ v`: the first tensor leg applies the two comparison bridges slotwise.
  rw [tateCup_eq_tateCupOfDiagonal D, tateCupOfDiagonal, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul, hu, hv,
    linearYonedaCupHomology_homologyπ_tmul]

end groupCohomology
