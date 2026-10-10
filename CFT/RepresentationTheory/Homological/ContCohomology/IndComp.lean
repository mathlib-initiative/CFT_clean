/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Induced
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Pseudofunctoriality of the induction functor `Rep.ind`

For group homomorphisms `φ : G →* H`, `ψ : H →* L`, induction along the
composite `ψ.comp φ` agrees with the composite of the two inductions:

    Rep.ind (ψ.comp φ) A ≅ Rep.ind ψ (Rep.ind φ A)   (naturally in `A`).

This is a standard consequence of the adjunction `Rep.indResAdjunction`
(`Rep.ind φ ⊣ Rep.res φ`) together with uniqueness of left adjoints:

* the composite `indFunctor φ ⋙ indFunctor ψ` is left adjoint to
  `resFunctor ψ ⋙ resFunctor φ` (adjunctions compose);
* `resFunctor ψ ⋙ resFunctor φ = resFunctor (ψ.comp φ)` (restriction is
  strictly functorial: `MonoidHom.comp` is definitionally associative), so this
  composite is also left adjoint to `resFunctor (ψ.comp φ)`;
* `indFunctor (ψ.comp φ)` is left adjoint to `resFunctor (ψ.comp φ)` too, and
  left adjoints to a fixed functor are unique up to iso.

Mathlib provides no `indComp`/pseudofunctoriality lemma for `Rep.ind`
(verified against `RepresentationTheory/Induced.lean`), so this reusable
infrastructure is built here.

## Main definitions

* `Rep.indFunctorCompIso k φ ψ` — the natural isomorphism
  `indFunctor k (ψ.comp φ) ≅ indFunctor k φ ⋙ indFunctor k ψ`.
* `Rep.indComp φ ψ A` — the object-level isomorphism
  `Rep.ind (ψ.comp φ) A ≅ Rep.ind ψ (Rep.ind φ A)`.

## Reuse

`Rep.indFunctor` / `Rep.indResAdjunction` / `Rep.resFunctor` (Mathlib
`RepresentationTheory/Induced.lean`, `Rep/Res.lean`), `Adjunction.comp` /
`Adjunction.ofNatIsoRight` / `Adjunction.leftAdjointUniq` (Mathlib
`CategoryTheory/Adjunction`).
-/

@[expose] public section

open CategoryTheory

namespace Rep

universe u

variable (k : Type u) [CommRing k]
variable {G H L : Type u} [Group G] [Group H] [Group L]

/-- Restriction along a composite is (strictly) the composite of restrictions:
`resFunctor ψ ⋙ resFunctor φ = resFunctor (ψ.comp φ)`.  Both send `A` to the
representation on `A.V` with action `A.ρ ∘ ψ ∘ φ`; `MonoidHom.comp` is
definitionally associative, so the two functors coincide up to a componentwise
identity isomorphism.  Tagged `implicit_reducible`: an iso relabel (`NatIso.ofComponents` of
`Iso.refl`), so consumers may see through it at `.implicit`. -/
@[implicit_reducible]
noncomputable def resFunctorCompIso (φ : G →* H) (ψ : H →* L) :
    resFunctor.{u} (k := k) ψ ⋙ resFunctor.{u} (k := k) φ ≅ resFunctor.{u} (k := k) (ψ.comp φ) :=
  NatIso.ofComponents (fun _ => Iso.refl _)

variable {k}

/-- Pseudofunctoriality of the induction functor, functor level: induction along
a composite `ψ.comp φ` is naturally isomorphic to the composite of the two
induction functors.

Proof: `indFunctor φ ⋙ indFunctor ψ` is left adjoint to
`resFunctor ψ ⋙ resFunctor φ = resFunctor (ψ.comp φ)`, and so is
`indFunctor (ψ.comp φ)`; left adjoints to a fixed functor are unique. -/
noncomputable def indFunctorCompIso (φ : G →* H) (ψ : H →* L) :
    indFunctor.{u} k (ψ.comp φ) ≅ indFunctor.{u} k φ ⋙ indFunctor.{u} k ψ :=
  Adjunction.leftAdjointUniq (indResAdjunction k (ψ.comp φ))
    (((indResAdjunction k φ).comp (indResAdjunction k ψ)).ofNatIsoRight
      (resFunctorCompIso k φ ψ))

/-- Pseudofunctoriality of induction, object level: for `A : Rep k G`,

    Rep.ind (ψ.comp φ) A ≅ Rep.ind ψ (Rep.ind φ A).

The packaged isomorphism is honest (no `sorry`): it is the `A`-component of the
natural isomorphism `indFunctorCompIso φ ψ`. -/
noncomputable def indComp (φ : G →* H) (ψ : H →* L) (A : Rep.{u} k G) :
    Rep.ind (ψ.comp φ) A ≅ Rep.ind ψ (Rep.ind φ A) :=
  (indFunctorCompIso φ ψ).app A


/-- **Generator formula for `indComp`.** Pseudofunctoriality of induction sends the base
generator `⟦single 1 ⊗ a⟧` of `Rep.ind (ψ.comp φ) A` to the iterated generator
`⟦single 1 ⊗ ⟦single 1 ⊗ a⟧⟧` of `Rep.ind ψ (Rep.ind φ A)`.

Derived from `Adjunction.homEquiv_leftAdjointUniq_hom_app` together with the unit
formulas for `Adjunction.comp` (`comp_unit_app`) and `Adjunction.ofNatIsoRight`, unfolding
the `indResAdjunction` units on the base generator. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (generator formula: `Rep.ind` pseudofunctor)
theorem indComp_hom_mk (φ : G →* H) (ψ : H →* L) (A : Rep.{u} k G) (a : A) :
    (indComp φ ψ A).hom.hom (Representation.IndV.mk (ψ.comp φ) A.ρ 1 a)
      = Representation.IndV.mk ψ (Rep.ind φ A).ρ 1 (Representation.IndV.mk φ A.ρ 1 a) := by
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app
    (indResAdjunction k (ψ.comp φ))
    (((indResAdjunction k φ).comp (indResAdjunction k ψ)).ofNatIsoRight
      (resFunctorCompIso k φ ψ)) A
  rw [Adjunction.homEquiv_unit] at h
  have h2 := DFunLike.congr_fun (congrArg Rep.Hom.hom h) a
  rw [indComp, indFunctorCompIso]
  simp only [Adjunction.ofNatIsoRight_unit, Adjunction.comp_unit_app, resFunctorCompIso,
    NatIso.ofComponents_hom_app, NatTrans.comp_app, Functor.whiskerLeft_app, Iso.refl_hom,
    Rep.hom_comp, Representation.IntertwiningMap.comp_apply, indResAdjunction,
    Adjunction.mkOfHomEquiv_unit_app, indResHomEquiv, Representation.IndV.mk,
    TensorProduct.mk_apply, LinearMap.comp_apply] at h2 ⊢
  exact h2

/-- **Generator formula for `indMap`.** The functorial action of `Rep.ind φ` on a morphism
`f : A ⟶ B` sends the generator `⟦single h ⊗ a⟧` to `⟦single h ⊗ f a⟧`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (generator formula: `Rep.indMap`)
theorem indMap_mk {A B : Rep.{u} k G} (f : A ⟶ B) (h : H) (a : A) :
    (indMap φ f).hom (Representation.IndV.mk φ A.ρ h a)
      = Representation.IndV.mk φ B.ρ h (f.hom a) := by
  simp [indMap, Representation.IndV.mk, Representation.Coinvariants.map_mk,
    LinearMap.lTensor_tmul]

/-- Transport of an induction generator along an equality of the inducing group homomorphism:
`eqToHom` for `Rep.ind f A` (varying `f`) acts as the identity on `IndV.mk`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (eqToHom transport on `Rep.ind` generators)
theorem ind_eqToHom_mk {φ₁ φ₂ : G →* H} (hφ : φ₁ = φ₂) (A : Rep.{u} k G) (h : H) (a : A) :
    (eqToHom (congrArg (fun f => Rep.ind f A) hφ)).hom
        (Representation.IndV.mk φ₁ A.ρ h a)
      = Representation.IndV.mk φ₂ A.ρ h a := by
  subst hφ
  simp

/-- `eqToIso` variant of `ind_eqToHom_mk`: transport of an induction generator along an
equality of the inducing group homomorphism, phrased on `(eqToIso _).hom`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (eqToIso transport on `Rep.ind` generators)
theorem ind_eqToIso_mk {φ₁ φ₂ : G →* H} (hφ : φ₁ = φ₂) (A : Rep.{u} k G) (h : H) (a : A) :
    (eqToIso (congrArg (fun f => Rep.ind f A) hφ)).hom.hom
        (Representation.IndV.mk φ₁ A.ρ h a)
      = Representation.IndV.mk φ₂ A.ρ h a := by
  subst hφ
  simp

/-- **Generator formula for `indComp` at an arbitrary index.** Pseudofunctoriality of induction
sends the generator `⟦single l ⊗ a⟧` of `Rep.ind (ψ.comp φ) A` to
`⟦single l ⊗ ⟦single 1 ⊗ a⟧⟧`.  Extends `indComp_hom_mk` (the base index `1`) to arbitrary
`l : L` by equivariance of the isomorphism (the index rides along the induced `L`-action via
`Representation.ind_mk`). -/
-- blueprint.tex profinite-cohom:functor-limit (c) (generator formula: `Rep.ind` pseudofunctor)
theorem indComp_hom_mk_index (φ : G →* H) (ψ : H →* L) (A : Rep.{u} k G) (l : L) (a : A) :
    (indComp φ ψ A).hom.hom (Representation.IndV.mk (ψ.comp φ) A.ρ l a)
      = Representation.IndV.mk ψ (Rep.ind φ A).ρ l (Representation.IndV.mk φ A.ρ 1 a) := by
  have hl : Representation.IndV.mk (ψ.comp φ) A.ρ l a
      = (Rep.ind (ψ.comp φ) A).ρ l⁻¹ (Representation.IndV.mk (ψ.comp φ) A.ρ 1 a) := by
    rw [show (Rep.ind (ψ.comp φ) A).ρ l⁻¹
        = Representation.ind (ψ.comp φ) A.ρ l⁻¹ from rfl, Representation.ind_mk]
    simp
  rw [hl, hom_comm_apply, indComp_hom_mk,
    show (Rep.ind ψ (Rep.ind φ A)).ρ l⁻¹
      = Representation.ind ψ (Rep.ind φ A).ρ l⁻¹ from rfl, Representation.ind_mk]
  simp

/-- **Generator formula for the inverse of `indComp`.** The inverse of the pseudofunctoriality
iso sends `⟦single l ⊗ ⟦single h ⊗ a⟧⟧` (an iterated generator of `Rep.ind ψ (Rep.ind φ A)`) to
the generator `⟦single (ψ h · l) ⊗ a⟧` of `Rep.ind (ψ.comp φ) A`.  The inner `H`-index `h` is
first normalised to `1` using the coinvariant relation of the outer induction
(`Coinvariants.mk_tmul_inv`), then `indComp_hom_mk_index` is inverted. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (generator formula: inverse `Rep.ind` pseudofn)
theorem indComp_inv_mk_index (φ : G →* H) (ψ : H →* L) (A : Rep.{u} k G) (l : L) (h : H) (a : A) :
    (indComp φ ψ A).inv.hom
        (Representation.IndV.mk ψ (Rep.ind φ A).ρ l (Representation.IndV.mk φ A.ρ h a))
      = Representation.IndV.mk (ψ.comp φ) A.ρ (ψ h * l) a := by
  have hinner : Representation.IndV.mk ψ (Rep.ind φ A).ρ l (Representation.IndV.mk φ A.ρ h a)
      = Representation.IndV.mk ψ (Rep.ind φ A).ρ (ψ h * l) (Representation.IndV.mk φ A.ρ 1 a) := by
    have hmk : Representation.IndV.mk φ A.ρ h a
        = (Rep.ind φ A).ρ h⁻¹ (Representation.IndV.mk φ A.ρ 1 a) := by
      rw [show (Rep.ind φ A).ρ h⁻¹ = Representation.ind φ A.ρ h⁻¹ from rfl,
        Representation.ind_mk]
      simp
    rw [hmk]
    simp only [Representation.IndV.mk, LinearMap.coe_comp, Function.comp_apply,
      TensorProduct.mk_apply]
    rw [Representation.Coinvariants.mk_tmul_inv]
    congr 2
    simp [Representation.ofMulAction_single]
  rw [hinner, ← indComp_hom_mk_index]
  simp

end Rep
