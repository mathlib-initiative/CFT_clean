/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryaginNat

public import CFT.RepresentationTheory.Homological.ContCohomology.TateDeltaDeflationNegOne


/-!
# δ-naturality of the A-side finite-heart deflation

This module proves that the negative-degree A-side deflation
`ClassFieldTheory.finiteHeartADeflation`
(`FiniteNakayamaTatePontryaginNat.lean:193`) — built on
`ContinuousCohomology.deflation` and the compatible-pair transport iso
`TateCohomology.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ)
(resFixedTrivIso …)` — commutes with the Tate connecting homomorphism `tateδ`
along a dimension-shift short exact sequence.

Concretely, for a short exact sequence `S : 0 → X₁ → X₂ → X₃ → 0` of `Γ`-modules
(with `Rep.res π`-pullback short exact over `Γ'`, and left-exactly-restricted to
`ker π`-invariants over `Γ' ⧸ ker π`), the square

    Ĥᵐ(Γ', res X₃) --tateδ--> Ĥᵐ⁺¹(Γ', res X₁)
        |                          |
      defl                       defl
        v                          v
    Ĥᵐ(Γ, X₃)     --tateδ--> Ĥᵐ⁺¹(Γ, X₁)

commutes, where `defl = finiteHeartADeflation` (equivalently the underlying
`ContinuousCohomology.deflation` transported back along `(kerQuotEquiv,
resFixedTrivIso)`).

## Route

Assemble the two δ-naturality engines already in the codebase:

* `ContinuousCohomology.tateδ_comp_deflation` — δ-naturality of the raw
  quotient `deflation` over `Γ'` for the normal subgroup `ker π`;
* `TateCohomology.tateCohomologyIsoOfCompatiblePair_δ_naturality` — δ-naturality
  of the compatible-pair transport iso `(kerQuotEquiv, resFixedTrivIso)` that
  reindexes `Ĥ(Γ' ⧸ ker π, (res X)^{ker π})` back to `Ĥ(Γ, X)`.

The naturality squares of `resFixedTrivIso` (whose underlying `k`-linear map is
the identity of the coefficient module, codomain-restricted to the invariants)
are discharged pointwise on the invariants `Subtype`.

We do **not** reintroduce a deflation↔corestriction bridge (refuted upstream) and
do **not** route through a Tate–Nakayama-square transport
(blueprint `rem:finrec-inflation-lean`).

This is `class-formations-8-3-1-1-1-1-1-4-1-2-1-1-2-1-2`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open TateCohomology ContinuousCohomology

namespace ClassFieldTheory

universe u

/-- `Fintype` from `Finite`, for the Mathlib `tateCohomology`/`TateCohomology.δ` API (which takes
`[Fintype]` where the statements below bind `[Finite]`). One named module-local instance instead
of a file-level `attribute [local instance] Fintype.ofFinite` (`TechDebt.md` Part II). -/
noncomputable local instance instFintypeOfFiniteFiniteHeartADeflationDelta
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]

section FiniteHeartADeflationDelta

variable (π : Γ' →* Γ) (hπ : Function.Surjective π)

/-- The compatible-pair transport iso used inside `finiteHeartADeflation`:
`Ĥⁿ(Γ, X) ≅ Ĥⁿ(Γ' ⧸ ker π, (res π X)^{ker π})`, from the group iso
`kerQuotEquiv π hπ : (Γ' ⧸ ker π) ≃* Γ` and the trivial-kernel descent
coefficient iso `resFixedTrivIso`.  `finiteHeartADeflation π hπ X i hi` is
`deflation (res π X) (ker π) (2 - i) ≫ (aDeflationTransportIso X (2 - i)).inv`. -/
-- blueprint.tex tn:nakayama-tate (dual form) — A-side deflation transport iso
@[implicit_reducible]
noncomputable def aDeflationTransportIso (X : Rep ℤ Γ) (n : ℤ) :
    tateCohomology X n ≅
      tateCohomology (Rep.quotientToInvariants (Rep.res π X) π.ker) n :=
  TateCohomology.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ)
    (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) X) n

/-- `finiteHeartADeflation` is, definitionally, `deflation` followed by the
inverse of the compatible-pair transport iso `aDeflationTransportIso`. -/
-- blueprint.tex tn:nakayama-tate (dual form) — deflation = quotient-deflation ≫ transport.inv
lemma finiteHeartADeflation_eq (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A]
    (i : ℤ) (hi : 2 ≤ i) :
    finiteHeartADeflation π hπ A i hi
      = ContinuousCohomology.deflation (Rep.res π A) π.ker (2 - i) (by omega)
          ≫ (aDeflationTransportIso π hπ A (2 - i)).inv :=
  rfl

end FiniteHeartADeflationDelta

section CompatSquares

variable (π : Γ' →* Γ) (hπ : Function.Surjective π)

omit [Finite Γ'] [Finite Γ] in
/-- **Coefficient-naturality square of `resFixedTrivIso`.**  For a morphism
`f : X ⟶ Y` of `Γ`-modules, restricting `f` along `kerQuotEquiv` and then
including into the `ker π`-invariants equals including first and then applying the
invariants-functor image of `res π f`.  Both underlying maps send `a ↦ ⟨f a, _⟩`,
so the square holds on the invariants `Subtype`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — naturality of the trivial-kernel descent
lemma resFixedTrivIso_naturality (X Y : Rep ℤ Γ) (f : X ⟶ Y) :
    (Rep.resFunctor (kerQuotEquiv π hπ).toMonoidHom).map f
        ≫ (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) Y).hom
      = (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) X).hom
          ≫ (Rep.quotientToInvariantsFunctor (k := ℤ) π.ker).map
              ((Rep.resFunctor π).map f) := by
  apply Rep.hom_ext
  refine DFunLike.ext _ _ fun a => Subtype.ext ?_
  exact (resFixedTrivIso_hom_hom_apply π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) Y
    (f.hom a)).trans (congrArg f.hom
      (resFixedTrivIso_hom_hom_apply π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) X a)).symm

end CompatSquares

section Naturality

variable (π : Γ' →* Γ) (hπ : Function.Surjective π)
  {S : ShortComplex (Rep ℤ Γ)}

set_option backward.isDefEq.respectTransparency false in
/-- **Core δ-naturality of the A-side deflation (deflation form).**  For a short
exact sequence `S` of `Γ`-modules whose `res π`-pullback is short exact over `Γ'`
and stays short exact on `ker π`-invariants over `Γ' ⧸ ker π`, and every degree
`m ≤ -1`, the raw quotient `deflation` transported back along the compatible pair
`(kerQuotEquiv, resFixedTrivIso)` commutes with the Tate connecting map `tateδ`:

    (defl X₃ ≫ transport.inv) ≫ tateδ_S  =  tateδ_res ≫ (defl X₁ ≫ transport.inv).

Assembled from `ContinuousCohomology.tateδ_comp_deflation` (deflation leg) and
`TateCohomology.tateCohomologyIsoOfCompatiblePair_δ_naturality` (transport leg). -/
-- blueprint.tex tn:nakayama-tate (dual form); profinite-cohom:tate-les (δ vs deflation)
theorem deflationTransport_tateδ_naturality
    (hS : S.ShortExact)
    (hSres : (S.map (Rep.resFunctor π)).ShortExact)
    (hSfix : ((S.map (Rep.resFunctor π)).map
      (Rep.quotientToInvariantsFunctor (k := ℤ) π.ker)).ShortExact)
    (m : ℤ) (hm : m ≤ -1) :
    (ContinuousCohomology.deflation (Rep.res π S.X₃) π.ker m (by omega)
        ≫ (aDeflationTransportIso π hπ S.X₃ m).inv) ≫ TateCohomology.δ hS m
      = TateCohomology.δ hSres m ≫
        (ContinuousCohomology.deflation (Rep.res π S.X₁) π.ker (m + 1) (by omega)
          ≫ (aDeflationTransportIso π hπ S.X₁ (m + 1)).inv) := by
  -- Deflation leg (raw quotient deflation over `Γ'`, normal subgroup `ker π`).
  -- Type-ascribed to the `Rep.res π S.Xⱼ` spelling (defeq to `(S.map _).Xⱼ`).
  have hdefl :
      TateCohomology.δ hSres m
          ≫ ContinuousCohomology.deflation (Rep.res π S.X₁) π.ker (m + 1) (by omega)
        = ContinuousCohomology.deflation (Rep.res π S.X₃) π.ker m (by omega)
            ≫ TateCohomology.δ hSfix m :=
    ContinuousCohomology.tateδ_comp_deflation hSres π.ker hSfix m hm
  -- Transport leg: compatible-pair δ-naturality of `(kerQuotEquiv, resFixedTrivIso)`.
  have htrans := TateCohomology.tateCohomologyIsoOfCompatiblePair_δ_naturality
    (kerQuotEquiv π hπ) hSfix hS
    (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) S.X₁)
    (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) S.X₂)
    (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) S.X₃)
    (resFixedTrivIso_naturality π hπ S.X₁ S.X₂ S.f)
    (resFixedTrivIso_naturality π hπ S.X₂ S.X₃ S.g)
    m
  -- `htrans`:
  --   iso φ₃ m .hom ≫ tateδ hSfix m = tateδ hS m ≫ iso φ₁ (m+1) .hom
  -- Rearrange to the inverse form:
  --   iso φ₃ m .inv ≫ tateδ hS m = tateδ hSfix m ≫ iso φ₁ (m+1) .inv
  have key : (aDeflationTransportIso π hπ S.X₃ m).hom ≫ TateCohomology.δ hSfix m
      = TateCohomology.δ hS m ≫ (aDeflationTransportIso π hπ S.X₁ (m + 1)).hom := htrans
  have htrans' :
      (aDeflationTransportIso π hπ S.X₃ m).inv ≫ TateCohomology.δ hS m
        = TateCohomology.δ hSfix m ≫ (aDeflationTransportIso π hπ S.X₁ (m + 1)).inv :=
    calc (aDeflationTransportIso π hπ S.X₃ m).inv ≫ TateCohomology.δ hS m
        = (aDeflationTransportIso π hπ S.X₃ m).inv
            ≫ (TateCohomology.δ hS m ≫ (aDeflationTransportIso π hπ S.X₁ (m + 1)).hom)
            ≫ (aDeflationTransportIso π hπ S.X₁ (m + 1)).inv := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = (aDeflationTransportIso π hπ S.X₃ m).inv
            ≫ ((aDeflationTransportIso π hπ S.X₃ m).hom ≫ TateCohomology.δ hSfix m)
            ≫ (aDeflationTransportIso π hπ S.X₁ (m + 1)).inv := by rw [← key]
      _ = TateCohomology.δ hSfix m ≫ (aDeflationTransportIso π hπ S.X₁ (m + 1)).inv := by
          simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  -- Assemble.
  rw [Category.assoc, htrans', ← Category.assoc, ← hdefl, Category.assoc]

/-- **Degree-equality transport of the deflation-transport composite.**  For a
degree equality `d₁ = d₂` (both `≤ 0`), the deflation-transport composite at `d₁`
equals the one at `d₂` conjugated by the corresponding `eqToHom` degree casts.
Proved by `subst`ing the degree equality. -/
-- blueprint.tex tn:nakayama-tate (dual form) — degree-cast of the A-side deflation composite
private lemma deflationTransport_deg_cast (X : Rep ℤ Γ) {d₁ d₂ : ℤ} (e : d₁ = d₂)
    (hd₁ : d₁ ≤ 0) (hd₂ : d₂ ≤ 0) :
    ContinuousCohomology.deflation (Rep.res π X) π.ker d₁ hd₁
        ≫ (aDeflationTransportIso π hπ X d₁).inv
      = eqToHom (congrArg (tateCohomology (Rep.res π X)) e)
          ≫ (ContinuousCohomology.deflation (Rep.res π X) π.ker d₂ hd₂
              ≫ (aDeflationTransportIso π hπ X d₂).inv)
          ≫ eqToHom (congrArg (tateCohomology X) e).symm := by
  subst e
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **δ-naturality of `finiteHeartADeflation`** (deliverable).  For a short exact
sequence `S` of `ℤ`-free f.g. `Γ`-modules whose `res π`-pullback is short exact
over `Γ'` and stays short exact on `ker π`-invariants, and Tate index `i ≥ 3`
(so the two swept degrees `2 - i` and `2 - (i - 1) = (2 - i) + 1` are `≤ -1` and
`≤ 0`), the A-side deflation `finiteHeartADeflation` commutes with the Tate
connecting map `tateδ`:

    defl X₃ i ≫ tateδ_S = tateδ_res ≫ (eqToHom ≫ defl X₁ (i-1)).

The two `eqToHom` casts reconcile the two spellings `(2 - i) + 1` (the target
degree of `tateδ_res`) and `2 - (i - 1)` (the degree of
`finiteHeartADeflation … (i-1)`) of the same integer; they are `𝟙` up to the
degree rewrite.  See `deflationTransport_tateδ_naturality` for the cast-free
deflation-level form. -/
-- blueprint.tex tn:nakayama-tate (dual form) — A-slot δ-naturality of the finite-heart deflation
theorem finiteHeartADeflation_tateδ_naturality
    [Module.Free ℤ S.X₁] [Module.Finite ℤ S.X₁]
    [Module.Free ℤ S.X₃] [Module.Finite ℤ S.X₃]
    (hS : S.ShortExact)
    (hSres : (S.map (Rep.resFunctor π)).ShortExact)
    (hSfix : ((S.map (Rep.resFunctor π)).map
      (Rep.quotientToInvariantsFunctor (k := ℤ) π.ker)).ShortExact)
    (i : ℤ) (hi : 3 ≤ i) :
    finiteHeartADeflation π hπ S.X₃ i (by omega) ≫ TateCohomology.δ hS (2 - i)
      = TateCohomology.δ hSres (2 - i) ≫
          eqToHom (congrArg (tateCohomology (Rep.res π S.X₁))
            (show (2 : ℤ) - i + 1 = 2 - (i - 1) by ring))
          ≫ finiteHeartADeflation π hπ S.X₁ (i - 1) (by omega)
          ≫ eqToHom (congrArg (tateCohomology S.X₁)
            (show (2 : ℤ) - (i - 1) = 2 - i + 1 by ring)) := by
  rw [finiteHeartADeflation_eq π hπ S.X₃ i (by omega),
      deflationTransport_tateδ_naturality π hπ hS hSres hSfix (2 - i) (by omega)]
  congr 1
  rw [finiteHeartADeflation_eq π hπ S.X₁ (i - 1) (by omega)]
  exact deflationTransport_deg_cast π hπ S.X₁
    (show (2 : ℤ) - i + 1 = 2 - (i - 1) by ring) (by omega) (by omega)

end Naturality

end ClassFieldTheory
