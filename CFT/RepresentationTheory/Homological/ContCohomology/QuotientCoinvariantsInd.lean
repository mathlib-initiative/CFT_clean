/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Induced
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Coinvariants across a quotient are induction along the quotient map

For a normal subgroup `U ⊴ G` and `A : Rep k G`, this module identifies the
`U`-coinvariants functor `quotientToCoinvariantsFunctor k U : Rep k G ⥤ Rep k (G ⧸ U)`
with induction `Rep.indFunctor k (QuotientGroup.mk' U)` along the quotient map,
and packages the object-level isomorphism

    Rep.quotientToCoinvariants A U ≅ Rep.ind (QuotientGroup.mk' U) A.

Both functors are left adjoint to inflation `resFunctor (QuotientGroup.mk' U)`
(inflation's left adjoint is `U`-coinvariants; this is a special case of the fact
that `Rep.ind φ` is left adjoint to `Rep.res φ`), so by uniqueness of left
adjoints (`Adjunction.leftAdjointUniq`) they are naturally isomorphic.

## Main definitions

* `ContinuousCohomology.quotientToCoinvariantsInflationAdjunction U` — the
  adjunction `quotientToCoinvariantsFunctor k U ⊣ resFunctor (QuotientGroup.mk' U)`.
* `ContinuousCohomology.quotientToCoinvariantsIndIso A U` — the packaged
  `Rep k (G ⧸ U)` isomorphism `quotientToCoinvariants A U ≅ ind (mk' U) A`.

## Reuse

`Rep.quotientToCoinvariants` / `Rep.quotientToCoinvariantsFunctor` /
`Representation.Coinvariants.lift` / `Rep.toCoinvariantsMkQ`
(Mathlib `RepresentationTheory/Coinvariants.lean`), `Rep.indFunctor` /
`Rep.indResAdjunction` (Mathlib `RepresentationTheory/Induced.lean`),
`Rep.resFunctor` / `Rep.resOfQuotientIso` (Mathlib `RepresentationTheory/Rep/Res.lean`),
`CategoryTheory.Adjunction.leftAdjointUniq`.

-- blueprint.tex profinite-cohom:functor-limit (c) (coinvariants across a quotient = Ind along mk')
-/

@[expose] public section

open CategoryTheory Rep Representation

namespace ContinuousCohomology

universe u

section

variable {k : Type u} [CommRing k] {G : Type u} [Group G] (U : Subgroup G) [U.Normal]

/-- The hom-set equivalence witnessing that `U`-coinvariants (across the quotient
`G → G ⧸ U`) is left adjoint to inflation `res (QuotientGroup.mk' U)`:
`(quotientToCoinvariants A U ⟶ B) ≃ (A ⟶ res (mk' U) B)`. -/
-- blueprint.tex profinite-cohom:functor-limit (c)
noncomputable def quotientToCoinvariantsHomEquiv (A : Rep k G) (B : Rep k (G ⧸ U)) :
    (quotientToCoinvariants A U ⟶ B) ≃ (A ⟶ Rep.res (QuotientGroup.mk' U) B) where
  toFun f := toCoinvariantsMkQ A U ≫ (resFunctor (QuotientGroup.mk' U)).map f
  invFun g := Rep.ofHom
    { toLinearMap := Coinvariants.lift (A.ρ.comp U.subtype) g.hom.toLinearMap (fun u => by
        ext x
        have h := hom_comm_apply g (u : G) x
        have hu : ((u : G) : G ⧸ U) = 1 := (QuotientGroup.eq_one_iff _).2 u.property
        simpa [hu] using h)
      isIntertwining' := fun gbar => by
        refine QuotientGroup.induction_on gbar (fun s => ?_)
        refine Coinvariants.hom_ext ?_
        ext x
        exact hom_comm_apply g s x }
  left_inv f := by
    ext x
    rfl
  right_inv g := by
    ext x
    rfl

/-- Inflation `res (QuotientGroup.mk' U)` has left adjoint the `U`-coinvariants
functor `quotientToCoinvariantsFunctor k U`. -/
-- blueprint.tex profinite-cohom:functor-limit (c)
noncomputable def quotientToCoinvariantsInflationAdjunction :
    quotientToCoinvariantsFunctor k U ⊣ resFunctor (QuotientGroup.mk' U) :=
  Adjunction.mkOfHomEquiv
    { homEquiv A B := quotientToCoinvariantsHomEquiv U A B
      homEquiv_naturality_left_symm := fun {A' A B} f g => by
        ext x
        refine Coinvariants.induction_on x (fun v => ?_)
        rfl
      homEquiv_naturality_right := fun {A B B'} f g => by
        ext x
        rfl }

-- Both definitions above are transparent wrappers (a bundled `Equiv` of hom-sets, and
-- `Adjunction.mkOfHomEquiv` applied to it), and the generator formulas below have to see
-- through them; tagging them keeps their consumers seam-free (PORT_STANDARD.md §3 rule 2).
-- The attributes are applied after the fact so the declaration headers stay byte-identical
-- to `port-source` (the rule-5 signature check compares the attribute prefix as well).
attribute [implicit_reducible] quotientToCoinvariantsHomEquiv
  quotientToCoinvariantsInflationAdjunction

/-- The packaged isomorphism: for `U ⊴ G` normal and `A : Rep k G`, the
`U`-coinvariants representation is (naturally in `A`) induction along the quotient
map, `quotientToCoinvariants A U ≅ Rep.ind (QuotientGroup.mk' U) A`.  Obtained from
uniqueness of the left adjoint of inflation `res (QuotientGroup.mk' U)`. -/
-- blueprint.tex profinite-cohom:functor-limit (c)
noncomputable def quotientToCoinvariantsIndIso (A : Rep k G) :
    quotientToCoinvariants A U ≅ Rep.ind (QuotientGroup.mk' U) A :=
  ((Adjunction.leftAdjointUniq (quotientToCoinvariantsInflationAdjunction U)
    (indResAdjunction k (QuotientGroup.mk' U))).app A)

/-- **Generator formula for `quotientToCoinvariantsIndIso`.** The forward map of the
coinvariants-across-a-quotient isomorphism sends the coinvariant class of `a : A` to the
induction generator `⟦single 1 ⊗ a⟧ = IndV.mk (mk' U) A.ρ 1 a`.

Derived from `Adjunction.homEquiv_leftAdjointUniq_hom_app` (both
`quotientToCoinvariantsInflationAdjunction U` and `indResAdjunction k (mk' U)` are left adjoint
to inflation `res (mk' U)`), unfolding the unit of each `mkOfHomEquiv` adjunction on the
coinvariant generator. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (generator formula: coinvariants ≅ Ind along mk')
theorem quotientToCoinvariantsIndIso_hom_mk (A : Rep k G) (a : A) :
    (quotientToCoinvariantsIndIso U A).hom.hom
        (Coinvariants.mk (A.ρ.comp U.subtype) a)
      = Representation.IndV.mk (QuotientGroup.mk' U) A.ρ 1 a := by
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app
    (quotientToCoinvariantsInflationAdjunction U) (indResAdjunction k (QuotientGroup.mk' U)) A
  rw [Adjunction.homEquiv_unit, quotientToCoinvariantsInflationAdjunction,
    Adjunction.mkOfHomEquiv_unit_app, indResAdjunction, Adjunction.mkOfHomEquiv_unit_app] at h
  dsimp only [Adjunction.CoreHomEquiv.homEquiv] at h
  have h2 := DFunLike.congr_fun (congrArg Rep.Hom.hom h) a
  rw [quotientToCoinvariantsIndIso]
  simp only [Rep.hom_comp, IntertwiningMap.comp_apply, quotientToCoinvariantsHomEquiv,
    indResHomEquiv, Representation.IndV.mk, TensorProduct.mk_apply, LinearMap.comp_apply] at h2 ⊢
  exact h2

/-- **Generator formula for the inverse of `quotientToCoinvariantsIndIso`.** The inverse of the
coinvariants-across-a-quotient isomorphism sends the base induction generator
`IndV.mk (mk' U) A.ρ 1 a` back to the coinvariant class of `a`.  Inverts
`quotientToCoinvariantsIndIso_hom_mk`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (generator formula: inverse coinvariants ≅ Ind)
theorem quotientToCoinvariantsIndIso_inv_mk (A : Rep k G) (a : A) :
    (quotientToCoinvariantsIndIso U A).inv.hom
        (Representation.IndV.mk (QuotientGroup.mk' U) A.ρ 1 a)
      = Coinvariants.mk (A.ρ.comp U.subtype) a := by
  rw [← quotientToCoinvariantsIndIso_hom_mk]
  -- the composite `hom ≫ inv` is the identity: `Iso.hom_inv_id_apply` closes this by `simp`
  simp

end

end ContinuousCohomology
