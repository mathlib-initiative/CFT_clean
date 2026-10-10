/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnLayerIso

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateExplicit


/-!
# Part 9: BRIDGE-2 — the `Ĥ⁰` representative identity for the faithful layer iso

This module supplies the degree-`0` representative bridge (`BRIDGE-2`) of the
`δ`-value assembly for the UN-column surjectivity SES.  It lives strictly *below*
`NegOneUniversalNormDescentML` (same import discipline as
`NegOneNormPreimageASubStep2.lean`) and only depends on the faithful layer iso
`unSurjColumnResidualLayerRepIso` (`UNSurjectivityColumnLayerIso.lean`) and the
abstract `Ĥ⁰` representative model `tateH0Class` (`groupCohomology.TateExplicit`).

## Main results

* `groupCohomology.tateH0Class_map` — **coefficient naturality of `tateH0Class`**: the
  degree-`0` companion of `TateCohomology.tateNegClass_map`.  Applying the Tate
  cohomology functor's action on a `Rep`-morphism `φ : A ⟶ B` to the invariant
  class `tateH0Class A x` yields `tateH0Class B y` for any invariant `y` whose
  underlying vector is `φ.hom x`.
* `ClassFieldTheory.unSurjColumnResidualLayerRepIso_tateH0Class` — **BRIDGE-2**:
  the `Ĥ⁰` class `[c₀]` formed on the faithful residual side
  `unResidualRepFaithful` and transported via
  `(tateCohomologyFunctor 0).map (unSurjColumnResidualLayerRepIso …).hom` equals
  `tateH0Class (unSurjColumn A A'' j U).X₁ y`, where `y` is any invariant of
  `S.X₁ = unResidualRep A A'' j U` whose underlying `A^U`-value is the residual
  representative `i(c₀) = (fixedRepMap A' A i U).hom c₀` (the value law
  `unSurjColumnResidualLayerRepIso_hom_coe`).

## Blueprint provenance

blueprint.tex `cf:tate-les-lc-surj` (~7404–7470) and `cup:tate-explicit`
(Prop. 2.14, the `p = 0` invariant branch).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

-- `Fintype` out of `[Finite]`: `port-source` carried
-- `attribute [local instance] Fintype.ofFinite`; Mathlib's root `tateCohomology(Functor)`
-- (which replace the retired `TateCohomology` abbrevs) take `[Fintype _]`.  A named,
-- module-specific `local instance` supplies the same `Fintype.ofFinite` datum
-- (`TechDebt.md` Part III, "Replacing `attribute [local instance] Fintype.ofFinite`").
noncomputable local instance instFintypeOfFiniteUNSurjColumnResidualLayerTateH0
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

namespace groupCohomology

variable {k : Type u} {H : Type u} [CommRing k] [Group H] [Finite H]

-- Upstream seam (annotated): Mathlib has no `(tateCohomologyFunctor n).map f =
-- homologyMap (tateComplex.map f) n` lemma, so reading `tateH0ToTateZero_naturality` as a
-- statement about `(tateCohomologyFunctor 0).map φ` unfolds `tateCohomologyFunctor`.
set_option backward.isDefEq.respectTransparency false in
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = 0 branch): naturality of `tateH0Class`
/-- **Coefficient naturality of `tateH0Class`** (degree-`0` companion to
`TateCohomology.tateNegClass_map`).  For a `Rep`-morphism `φ : A ⟶ B` of finite-group
representations, applying the degree-`0` Tate cohomology functor's action on `φ` to the
invariant-represented class `tateH0Class A x` yields `tateH0Class B y`, where `y ∈ B^H`
is any invariant whose underlying vector is `φ.hom x`.

Proof route: naturality of the tying surjection `H⁰ ↠ Ĥ⁰`
(`TateCohomology.tateH0ToTateZero_naturality`) reduces the identity to the invariants
level, where `groupCohomology.map_id_comp_H0Iso_hom` and the codomain-restriction shape of
`(invariantsFunctor k H).map φ` read off the underlying vector. -/
theorem tateH0Class_map {A B : Rep k H} (φ : A ⟶ B) (x : A.ρ.invariants)
    (y : B.ρ.invariants) (hy : (y : B.V) = φ.hom (x : A.V)) :
    (tateCohomologyFunctor 0).map φ (tateH0Class A x) = tateH0Class B y := by
  -- Coefficient naturality of the tying surjection `H⁰ ↠ Ĥ⁰`.
  have hnat := TateCohomology.tateH0ToTateZero_naturality φ
  -- The invariant identity in `H⁰`: the coefficient map sends `[x]` to `[y]`.
  have hH0 : (groupCohomology.map (MonoidHom.id H) φ 0).hom
        ((groupCohomology.H0Iso A).inv.hom x)
      = (groupCohomology.H0Iso B).inv.hom y := by
    apply (ModuleCat.mono_iff_injective (groupCohomology.H0Iso B).hom).1 inferInstance
    rw [groupCohomology.map_id_comp_H0Iso_hom_apply, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
    -- `(invariantsFunctor k H).map φ x = y`, read off on underlying vectors via `codRestrict`.
    apply Subtype.ext
    simp only [LinearMap.codRestrict_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype]
    exact hy.symm
  rw [tateH0Class, tateH0Class, ← hH0]
  -- Naturality of `tateH0ToTateZero`, read off on the class representative.
  have happ := congrArg
    (fun m : groupCohomology A 0 ⟶ tateCohomology B 0 =>
      (ConcreteCategory.hom m) ((groupCohomology.H0Iso A).inv.hom x)) hnat
  exact happ.symm

end groupCohomology

namespace ClassFieldTheory

open groupCohomology Representation ContinuousCohomology

variable {k : Type u} {G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

-- blueprint.tex cf:tate-les-lc-surj (~7404–7470) / cup:tate-explicit (Prop. 2.14, p = 0 branch)
/-- **BRIDGE-2 (`Ĥ⁰` representative identity).**  The target `Ĥ⁰` class `[c₀]`, formed on
the faithful residual side `unResidualRepFaithful A' A A'' i j U` and transported to
`Ĥ⁰(S.X₁)` (`S = unSurjColumn A A'' j U`) via the layer iso
`(tateCohomologyFunctor 0).map (unSurjColumnResidualLayerRepIso …).hom`, equals
`tateH0Class S.X₁ y`, where `y` is any invariant of `S.X₁ = unResidualRep A A'' j U`
whose underlying `A^U`-value is the residual representative
`i(c₀) = (fixedRepMap A' A i U).hom c₀`.

The content is: `tateH0Class` is natural in the coefficient along a `Rep`-morphism
(`groupCohomology.tateH0Class_map`), and the underlying value of the transported invariant is
computed by `unSurjColumnResidualLayerRepIso_hom_coe`
(`v ↦ (fixedRepMap A' A i U).hom v`). -/
theorem unSurjColumnResidualLayerRepIso_tateH0Class (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (c₀ : (unResidualRepFaithful A' A A'' i j U).ρ.invariants)
    (y : ((unSurjColumn A A'' j U).X₁).ρ.invariants)
    (hy : (y.1.1.1 : Rep.quotientToInvariants A U.toSubgroup)
        = (fixedRepMap A' A i U.toSubgroup).hom
          (c₀.1.1 : Rep.quotientToInvariants A' U.toSubgroup)) :
    (tateCohomologyFunctor 0).map
        (unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono U).hom
        (tateH0Class (unResidualRepFaithful A' A A'' i j U) c₀)
      = tateH0Class (unSurjColumn A A'' j U).X₁ y := by
  refine tateH0Class_map
    (unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono U).hom c₀ y ?_
  -- The underlying-value hypothesis of `tateH0Class_map`, computed via the layer iso's
  -- value law `unSurjColumnResidualLayerRepIso_hom_coe`.
  apply Subtype.ext
  apply Subtype.ext
  rw [unSurjColumnResidualLayerRepIso_hom_coe]
  exact hy

end ClassFieldTheory
