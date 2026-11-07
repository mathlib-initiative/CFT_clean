/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Cochain

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateComparison

public import CFT.RepresentationTheory.Homological.TateCohomology.Shapiro

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.Algebra.Homology.HomologySequence


/-!
# Descent of the cochain cup to a Tate cup family (`cup:tate`)

blueprint.tex `\label{cup:tate}` proof (existence half): "the product of cocycles
is a cocycle whose class depends only on the classes of the factors; this defines
the cup".

This module descends the chain-level cup product `cochainCup` (from `cup-12-2-2`)
to Tate cohomology classes, assembling the family

  `tateCupOfDiagonal D : TateCupFamily k G`,

i.e. for every pairing `φ : A ⊗ B ⟶ C` and bidegree `(p, q)`, a `ModuleCat k`
morphism `Ĥᵖ(G, A) ⊗ Ĥᵍ(G, B) ⟶ Ĥᵖ⁺ᵍ(G, C)` out of the monoidal tensor product.

## Construction

For each `A : Rep k G` write `K A := Hom_G(X_•, A)` for the `Hom`-cochain complex
of the complete standard resolution (`homCochainComplex`, Mathlib's
`ChainComplex.linearYonedaObj`).  The chain-level cup `cochainCup D φ` is a
`k`-bilinear map `(K A)ₚ × (K B)_q → (K C)_{p+q}` obeying the Leibniz rule
`cochainCup_leibniz`.  By the Leibniz rule a product of cocycles is a cocycle and
its class depends only on the classes of the two factors, so the cup descends to
a `k`-linear map on homology

  `linearYonedaCupHomology D φ p q : Hᵖ(K A) ⊗ Hᵍ(K B) ⟶ Hᵖ⁺ᵍ(K C)`.

Transporting along the comparison bridge
`tateCohomologyIsoLinearYonedaHomology` (`cup-12-2-1`) on all three factors gives
the member of the Tate cup family in bidegree `(p, q)`.

## Main declarations

* `groupCohomology.homCochainComplex` — the `Hom_G(X_•, A)` cochain complex.
* `groupCohomology.linearYonedaCupHomology` — the descent of `cochainCup` to homology
  (well-definedness on classes, from `cochainCup_leibniz`).
* `groupCohomology.tateCupOfDiagonal` — the resulting `TateCupFamily k G`, obtained from a
  diagonal approximation and pairing.

The return type of `tateCupOfDiagonal` is written out explicitly rather than as
the abbreviation `groupCohomology.TateCupFamily k G` (defined in `CFT/Cup/Tate.lean`): it
is definitionally equal to `TateCupFamily k G`, and stating it here avoids
importing `groupCohomology.Tate`, so that the existence wiring in `CFT/Cup/Tate.lean`
(`cup-12-2-6`) can import *this* file without an import cycle.

## Reuse

`cup:tate` is a `build` node.  We consume `cochainCup` / `cochainCup_leibniz`
(`groupCohomology.Cochain`), the comparison bridge `tateCohomologyIsoLinearYonedaHomology`
(`groupCohomology.TateComparison`), Mathlib's `ChainComplex.linearYonedaObj` and homology
API, and the `ModuleCat k` monoidal structure; nothing is redefined here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

open scoped TensorProduct

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/Diagonal.lean` does.
noncomputable local instance fintypeOfFiniteCochainDescent : Fintype G := Fintype.ofFinite G

open TateCohomology

local notation3 "X" => completeStandardComplex k G

/-- The `Hom`-cochain complex `Hom_G(X_•, A)` of the complete standard resolution
`X_• = TateCohomology.completeStandardComplex k G`, i.e. Mathlib's
`ChainComplex.linearYonedaObj`: in degree `i` the `k`-module of `G`-maps
`X_i ⟶ A`, differential precomposition with `∂`.  This is the cochain complex
whose cohomology the diagonal-approximation cup acts on. -/
-- blueprint.tex cup:tate (proof, "the identifications `Hom_G(X_•, A)`")
noncomputable abbrev homCochainComplex (A : Rep k G) :
    HomologicalComplex (ModuleCat k) (ComplexShape.up ℤ) :=
  (TateCohomology.completeStandardResolution k G).complex.linearYonedaObj k A

/-! ### Degree-`0` invariants model of `(homCochainComplex A).homology 0`

blueprint.tex `\label{cup:tate}` proof (ii).  A bridge-independent identification
of degree-`0` invariants `Aᴳ` with classes in `(homCochainComplex A).homology 0`,
built directly from the complete standard resolution (its augmentation), with no
reference to the Tate comparison bridge `tateComplexIsoLinearYoneda`.  This is the
degree-`0` handle shared by the cup side (`cup-12-2-4-2-1`) and the bridge side
(`cup-12-2-4-2-2`): it plays here the role the bar-resolution degree-`0`
comparison glue plays in `ShapiroGlue.lean`
(`barResolution_homologyπ_comp_groupCohomologyIso_inv_H0Iso`). -/

/-- The `G`-map `k → A`, `x ↦ x • a`, attached to a `G`-invariant `a ∈ Aᴳ`,
viewed as a morphism `Rep.trivial k G k ⟶ A`; `k`-linear in `a`.  (An invariant
vector is exactly an equivariant map out of the trivial representation.) -/
-- blueprint.tex cup:tate (proof (ii)) — invariant as a map out of the trivial rep
noncomputable def invariantTrivialHom (A : Rep k G) :
    A.ρ.invariants →ₗ[k] (Rep.trivial k G k ⟶ A) where
  toFun a := Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap
    (Rep.trivial k G k).ρ A.ρ (LinearMap.toSpanSingleton k A a.1)
    (fun g x => by
      simp only [LinearMap.toSpanSingleton_apply, map_smul, a.2 g, Representation.trivial_apply]))
  map_add' a b := by
    apply Rep.hom_ext
    ext
    simp [Rep.add_hom, LinearMap.toSpanSingleton_apply]
  map_smul' r a := by
    apply Rep.hom_ext
    ext
    simp [Rep.smul_hom, LinearMap.toSpanSingleton_apply, smul_smul, mul_comm]

/-- The degree-`0` cochain `X₀ ⟶ A` attached to a `G`-invariant `a ∈ Aᴳ`: the
augmentation `ε : X₀ ⟶ k` of the complete standard resolution followed by the
`G`-map `k → A` determined by `a` (`invariantTrivialHom`).  `k`-linear in `a`. -/
-- blueprint.tex cup:tate (proof (ii)) — degree-0 cochain of an invariant
-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]` — transparent wrapper, the
-- composite `Linear.leftComp _ _ ε ∘ₗ invariantTrivialHom A` of two known maps.
@[implicit_reducible]
noncomputable def invariantCochainZero (A : Rep k G) :
    A.ρ.invariants →ₗ[k] ((completeStandardResolution k G).complex.X 0 ⟶ A) :=
  (Linear.leftComp k A ((completeStandardResolution k G).augmentation)) ∘ₗ
    invariantTrivialHom A

omit [Finite G] in
/-- Value of `invariantTrivialHom`: the `G`-map attached to `a ∈ Aᴳ` sends `x ↦ x • a`. -/
theorem invariantTrivialHom_hom_apply (A : Rep k G) (a : A.ρ.invariants) (x : k) :
    (invariantTrivialHom A a).hom x = x • (a : A) :=
  rfl

/-- `invariantCochainZero A a` is the augmentation followed by `invariantTrivialHom A a`. -/
theorem invariantCochainZero_apply (A : Rep k G) (a : A.ρ.invariants) :
    invariantCochainZero A a
      = (completeStandardResolution k G).augmentation ≫ invariantTrivialHom A a :=
  rfl

/-- `∂₁ ≫ ε = 0` for the complete standard resolution: the first differential
`X₁ ⟶ X₀` composed with the augmentation vanishes.  Reindexed from
`standardComplex_d_comp_completeAugmentation`. -/
lemma completeStandardComplex_d_one_zero_comp_augmentation :
    (completeStandardResolution k G).complex.d 1 0 ≫
        (completeStandardResolution k G).augmentation = 0 := by
  exact TateCohomology.standardComplex_d_comp_completeAugmentation k G

/-- The degree-`0` cochain `invariantCochainZero A a` is a cocycle, packaged as a
morphism into cycles: `Aᴳ ⟶ Z⁰(Hom_G(X_•, A))`. -/
-- blueprint.tex cup:tate (proof (ii)) — invariants land in degree-0 cocycles
noncomputable def invariantsToHomCochainCyclesH0 (A : Rep k G) :
    (Rep.invariantsFunctor k G).obj A ⟶ (homCochainComplex A).cycles 0 :=
  (homCochainComplex A).liftCycles (ModuleCat.ofHom (invariantCochainZero A)) 1 (by simp)
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      change (completeStandardResolution k G).complex.d 1 0 ≫ invariantCochainZero A a = 0
      rw [invariantCochainZero_apply, ← Category.assoc,
        completeStandardComplex_d_one_zero_comp_augmentation, Limits.zero_comp])

/-- **Bridge-independent invariants → degree-`0` homology map.** Sends a
`G`-invariant `a ∈ Aᴳ` to the class of its degree-`0` cocycle
`invariantCochainZero A a` (augmentation followed by `x ↦ x • a`) in
`(homCochainComplex A).homology 0`.  Built directly from the complete standard
resolution — no reference to the Tate comparison bridge. -/
-- blueprint.tex cup:tate (proof (ii)) — invariants → Hom-complex degree-0 homology
-- PORT (PORT_STANDARD.md rule 3): `@[implicit_reducible]` — transparent wrapper, the composite
-- `invariantsToHomCochainCyclesH0 A ≫ homologyπ 0` of two known maps.
@[implicit_reducible]
noncomputable def invariantsToHomCochainH0 (A : Rep k G) :
    (Rep.invariantsFunctor k G).obj A ⟶ (homCochainComplex A).homology 0 :=
  invariantsToHomCochainCyclesH0 A ≫ (homCochainComplex A).homologyπ 0

-- BUMP: A.1 — `↑((homCochainComplex A).X p)` vs `X.X p ⟶ A` (`linearYonedaObj` carrier)
-- is `default`-only defeq; per-declaration option (file-wide breaks 4 green declarations).
attribute [local implicit_reducible] CategoryTheory.linearYoneda ChainComplex.linearYonedaObj groupCohomology.invariantsToHomCochainCyclesH0 in
/-- **Cocycle-representative characterization (cycles level).** The cocycle
representing `invariantsToHomCochainH0 A a` is `invariantCochainZero A a`:
following `invariantsToHomCochainCyclesH0` by the inclusion of cycles recovers the
explicit degree-`0` cochain. -/
@[reassoc (attr := simp)]
lemma invariantsToHomCochainCyclesH0_i (A : Rep k G) :
    invariantsToHomCochainCyclesH0 A ≫ (homCochainComplex A).iCycles 0
      = ModuleCat.ofHom (invariantCochainZero A) := by
  simp [invariantsToHomCochainCyclesH0]

/-- **Cocycle-representative characterization (homology level).**
`invariantsToHomCochainH0` factors as the cocycle map
`invariantsToHomCochainCyclesH0` followed by the homology projection
`homologyπ 0`.  Together with `invariantsToHomCochainCyclesH0_i` this pins down the
explicit degree-`0` cocycle represented by `invariantsToHomCochainH0 A a`,
analogously to `homologyπ_comp_groupCohomologyIso_inv_H0Iso`. -/
lemma invariantsToHomCochainH0_eq_homologyπ (A : Rep k G) :
    invariantsToHomCochainH0 A
      = invariantsToHomCochainCyclesH0 A ≫ (homCochainComplex A).homologyπ 0 :=
  rfl

attribute [local implicit_reducible] LinearEquiv.funUnique LinearEquiv.toModuleIso Representation.IntertwiningMap.comp ChainComplex.linearYonedaObj groupCohomology.cochainsIso₀ MulAction.toEndHom CochainComplex.ConnectData.cochainComplex MulEquiv.toMonoidHom Representation.ofMulAction classifyingSpaceUniversalCover Equiv.piUnique Rep.standardComplex.ε Submodule.subtype Rep.standardComplex Equiv.funUnique CategoryTheory.linearYoneda MonoidAlgebra.mapDomainLinearMap Function.Injective CochainComplex.ConnectData.X Action.ofMulAction AddEquiv.funUnique Representation.linearize TypeCat.endEquiv MonoidAlgebra.single in
/-- **Degree-`0` cocycle↔augmentation-cochain identity for the Tate comparison.**
The chain-level comparison `tateComplexIsoLinearYoneda A` sends, in degree `0`, a
degree-`0` cocycle of the inhomogeneous cochains (i.e. an invariant `a ∈ Aᴳ`, read
off by `groupCohomology.cocyclesIso₀`) to its augmentation cochain
`invariantCochainZero A a` (`X₀ ⟶ A`, the augmentation followed by `x ↦ x • a`).
This is the genuine degree-`0` content isolated by `cup-12-2-4-2-2`; its proof
(deferred) computes `(tateComplexIsoLinearYoneda A).hom.f 0 =
tateComplexIsoLinearYoneda.componentPos A 0` on the constant/invariant cochain via
`inhomogeneousCochainsStandardIso_hom_f_zero`, in analogy with
`barResolution_homologyπ_comp_groupCohomologyIso_inv_H0Iso`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(ii) — degree-0 cocycle ↦ augmentation cochain
-- Proof length (PORT_STANDARD rule 7, ~44 lines): necessary — two independent elementwise
-- computations (the `cocyclesIso₀` value and the degree-0 comparison) glued at the augmentation.
-- Extracted here: `invariantCochainZero_apply`, `invariantTrivialHom_hom_apply` (were
-- `have … := rfl` ladders) and `tateComplexIsoLinearYoneda_hom_f_zero` (was a `rw [show … from
-- rfl]` through the comparison).  The remaining length is the elementwise reading of Mathlib's
-- `cocyclesIso₀` and augmentation (declared `.types` seam, Mathlib carriers only; see annotation).
-- Not circular.
lemma iCycles_comp_tateComplexIsoLinearYoneda_hom_f_zero (A : Rep k G) :
    (groupCohomology.inhomogeneousCochains A).iCycles 0 ≫
        (tateComplexIsoLinearYoneda A).hom.f 0
      = (groupCohomology.cocyclesIso₀ A).hom ≫
          ModuleCat.ofHom (invariantCochainZero A) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  -- `f`: the degree-`0` cochain represented by the cocycle `z` (a function
  -- `(Fin 0 → G) → A`); `a`: the invariant `z` maps to under `cocyclesIso₀`.
  set f : (Fin 0 → G) → A :=
    ((groupCohomology.inhomogeneousCochains A).iCycles 0).hom z with hf
  set a : A.ρ.invariants := (groupCohomology.cocyclesIso₀ A).hom.hom z with ha
  -- `cocyclesIso₀_hom_comp_f` reads off `a.1 = f default` (value at the augmentation).
  have hrel : (a : A) = f default := by
    have hcomp := groupCohomology.cocyclesIso₀_hom_comp_f A
    apply_fun (fun m => ModuleCat.Hom.hom m z) at hcomp
    simp only [ModuleCat.hom_comp, groupCohomology.shortComplexH0,
      groupCohomology.cochainsIso₀] at hcomp
    rw [ha, hf]
    exact hcomp
  -- Reduce both sides to their values on the element `z`.
  change ((tateComplexIsoLinearYoneda A).hom.f 0).hom f
      = (ModuleCat.ofHom (invariantCochainZero A)).hom a
  -- Degree-`0` comparison acts as `(diagonalHomEquiv 0 A).symm` on cochains.
  have hlhs : ((tateComplexIsoLinearYoneda A).hom.f 0).hom f
      = (Rep.diagonalHomEquiv k G 0 A).symm f := by
    exact tateComplexIsoLinearYoneda_hom_f_zero A f
  rw [hlhs]
  -- RHS: `invariantCochainZero A a = augmentation ≫ (x ↦ x • a)`.
  change (Rep.diagonalHomEquiv k G 0 A).symm f = invariantCochainZero A a
  rw [invariantCochainZero_apply]
  -- Compare both `G`-maps via `diagonalHomEquiv` (injective).
  apply (Rep.diagonalHomEquiv k G 0 A).injective
  rw [LinearEquiv.apply_symm_apply]
  funext y
  rw [TateCohomology.diagonalHomEquiv_apply]
  -- Evaluate the augmentation cochain on the generator `single (partialProd y) 1`.
  change f y = (invariantTrivialHom A a).hom
    ((completeStandardResolution k G).augmentation.hom
      (MonoidAlgebra.single (Fin.partialProd y) (1 : k)))
  -- `f y = f default = a.1` (`Fin 0 → G` is a subsingleton); and the augmentation
  -- cochain sends the generator to `ε(single _ 1) • a = 1 • a = a.1`.
  rw [show (completeStandardResolution k G).augmentation.hom
        (MonoidAlgebra.single (Fin.partialProd y) (1 : k)) = (1 : k) from by
    change (Rep.standardComplex.ε k G).hom.toLinearMap
        (MonoidAlgebra.single (Fin.partialProd y) (1 : k)) = 1
    simp [Rep.standardComplex.ε, Finsupp.linearCombination_single]]
  rw [Subsingleton.elim y default, ← hrel]
  -- `invariantTrivialHom A a` is `x ↦ x • a.1`, so its value at `1` is `a.1`.
  rw [invariantTrivialHom_hom_apply, one_smul]

attribute [local implicit_reducible] HomologicalComplex.homologyFunctor ChainComplex.linearYonedaObj CochainComplex.ConnectData.cochainComplex CochainComplex.ConnectData.X tateComplexFunctor tateCohomologyFunctor groupCohomology.cochainsFunctor CategoryTheory.linearYoneda in
/-- **Degree-`0` comparison bridge = norm-quotient / invariants identification**
(`cup:tate` (ii)).  In degree `0` the comparison bridge
`tateCohomologyIsoLinearYonedaHomology A 0` (`Ĥ⁰(G,A) ≅ H⁰(homCochainComplex A)`)
intertwines the tying-sequence surjection
`TateCohomology.tateH0ToTateZero A : H⁰(G,A) ⟶ Ĥ⁰(G,A)` with the
bridge-independent invariants identification `invariantsToHomCochainH0 A`
(`Aᴳ ⟶ H⁰(homCochainComplex A)`) transported through `groupCohomology.H0Iso`
(`H⁰ ≅ (-)ᴳ`).  This is the bookkeeping bridge lemma feeding the degree-zero
assembly `tateCupOfDiagonal_degree_zero` (`cup-12-2-4-2`): it rewrites the Tate
side `tateH0ToTateZero ≫ bridge` in the `(-)ᴳ` model.

Proof: both sides are maps `H⁰(G,A) ⟶ (homCochainComplex A).homology 0`; cancel
the mono `homologyι 0` and the epi `homologyπ 0`, then transport through the
opcycles seam.  On the Tate side the bridge `.hom` is `homologyMap` of the
comparison (`tateCohomologyIsoLinearYonedaHomology_hom`), whose composite with
`homologyι` is `opcyclesMap` (`homologyι_naturality`); `tateH0ToTateZero` composed
with `homologyι` is the norm-quotient opcycles seam
(`tateH0ToTateZero_comp_homologyι`), and `pOpcycles_tateSnakeSeamOpcycles` /
`p_opcyclesMap` collapse the seam to `f.f 0` at the cochain level.  On the
invariants side `homologyπ ≫ H0Iso.hom` is `cocyclesIso₀`
(`groupCohomology.π_comp_H0Iso_hom`) and `invariantsToHomCochainH0` unfolds to its
cocycle representative (`invariantsToHomCochainCyclesH0_i`).  Both sides then
reduce to the degree-`0` cocycle↔augmentation-cochain identity
`iCycles_comp_tateComplexIsoLinearYoneda_hom_f_zero`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(ii) — degree-0 comparison bridge = norm quotient
theorem tateH0ToTateZero_comp_tateCohomologyIsoLinearYonedaHomology_zero (A : Rep k G) :
    TateCohomology.tateH0ToTateZero A ≫ (tateCohomologyIsoLinearYonedaHomology A 0).hom
      = (groupCohomology.H0Iso A).hom ≫ invariantsToHomCochainH0 A := by
  have hcrisp := iCycles_comp_tateComplexIsoLinearYoneda_hom_f_zero A
  refine (cancel_mono ((homCochainComplex A).homologyι 0)).1 ?_
  refine (cancel_epi ((groupCohomology.inhomogeneousCochains A).homologyπ 0)).1 ?_
  -- Unfold the comparison bridge (`.hom` as a `homologyMap`) and the invariants
  -- cocycle representative, then push everything through the opcycles model.
  rw [tateCohomologyIsoLinearYonedaHomology_hom, invariantsToHomCochainH0]
  simp only [Category.assoc]
  -- Tate side: `homologyMap ≫ homologyι = homologyι ≫ opcyclesMap`; collapse the
  -- (definitional) `eqToHom`; convert `tateH0ToTateZero ≫ homologyι` to the seam.
  rw [HomologicalComplex.homologyι_naturality,
    show eqToHom (TateCohomology.tateCohomology_def A 0)
        = 𝟙 ((tateComplex A).homology 0) from rfl]
  erw [Category.id_comp]
  rw [reassoc_of% TateCohomology.tateH0ToTateZero_comp_homologyι]
  -- Both sides: `homologyπ ≫ homologyι = iCycles ≫ pOpcycles`.
  rw [HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.homology_π_ι]
  -- Tate side: collapse the seam through `pOpcycles` naturality.
  erw [TateCohomology.pOpcycles_tateSnakeSeamOpcycles_assoc]
  rw [HomologicalComplex.p_opcyclesMap]
  -- Invariants side: `invCyc ≫ iCycles = invariantCochainZero`; `π ≫ H0Iso.hom = cocyclesIso₀`.
  rw [← Category.assoc (invariantsToHomCochainCyclesH0 A), invariantsToHomCochainCyclesH0_i]
  rw [← Category.assoc ((groupCohomology.inhomogeneousCochains A).homologyπ 0),
    groupCohomology.π_comp_H0Iso_hom]
  -- Reduce to the degree-`0` cocycle↔augmentation-cochain identity.
  rw [← Category.assoc ((groupCohomology.inhomogeneousCochains A).iCycles 0), hcrisp,
    Category.assoc]

/-- The chain-level Tate cup product `cochainCup D φ` packaged as a `k`-bilinear
map on the underlying cochain modules `(X_p ⟶ A) × (X_q ⟶ B) → (X_{p+q} ⟶ C)`.
Bilinearity is `cochainCup_add_left/right`, `cochainCup_smul_left/right`. -/
-- blueprint.tex cup:tate (proof, existence: `(f, g) ↦ (f ⊗ g) φ` is bilinear)
noncomputable def cochainCupBilin (D : DiagonalApprox k G) {A B C : Rep k G}
    (φ : A ⊗ B ⟶ C) (p q : ℤ) :
    ((X).X p ⟶ A) →ₗ[k] ((X).X q ⟶ B) →ₗ[k] ((X).X (p + q) ⟶ C) :=
  LinearMap.mk₂ k (cochainCup D φ p q)
    (cochainCup_add_left D φ p q)
    (fun r f g => cochainCup_smul_left D φ p q r f g)
    (cochainCup_add_right D φ p q)
    (fun r f g => cochainCup_smul_right D φ p q r f g)

omit [Finite G] in
/-- Vanishing of the chain-level cup on a zero first argument. -/
theorem cochainCup_zero_left (D : DiagonalApprox k G) {A B C : Rep k G}
    (φ : A ⊗ B ⟶ C) (p q : ℤ) (g : (X).X q ⟶ B) : cochainCup D φ p q 0 g = 0 := by
  simp
-- (the zero scalar collapses the bilinear cup on the left)

omit [Finite G] in
/-- Vanishing of the chain-level cup on a zero second argument. -/
theorem cochainCup_zero_right (D : DiagonalApprox k G) {A B C : Rep k G}
    (φ : A ⊗ B ⟶ C) (p q : ℤ) (f : (X).X p ⟶ A) : cochainCup D φ p q f 0 = 0 := by
  simp

/-- The chain-level cup as a `ModuleCat k` morphism out of the tensor product of
the cochain modules `Hom_G(X_p, A) ⊗ Hom_G(X_q, B) ⟶ Hom_G(X_{p+q}, C)`,
obtained from `cochainCupBilin` via `TensorProduct.lift`. -/
-- blueprint.tex cup:tate (proof, existence: chain-level cup on cochains)
noncomputable def cochainCupMap (D : DiagonalApprox k G) {A B C : Rep k G}
    (φ : A ⊗ B ⟶ C) (p q : ℤ) :
    (homCochainComplex A).X p ⊗ (homCochainComplex B).X q ⟶
      (homCochainComplex C).X (p + q) :=
  ModuleCat.ofHom (TensorProduct.lift (cochainCupBilin D φ p q))

/-- `cochainCupMap` on a pure tensor is the chain-level cup `cochainCup`.  The consumer-facing
API of `cochainCupMap`/`cochainCupBilin`: proofs rewrite with it instead of unfolding. -/
@[simp]
theorem cochainCupMap_tmul (D : DiagonalApprox k G) {A B C : Rep k G}
    (φ : A ⊗ B ⟶ C) (p q : ℤ) (f : (homCochainComplex A).X p) (g : (homCochainComplex B).X q) :
    (cochainCupMap D φ p q).hom (f ⊗ₜ[k] g) = cochainCup D φ p q f g :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- **Cocycle-level cup** (`cup:tate`, existence, first descent bullet: "the
product of cocycles is a cocycle").  The chain-level cup `cochainCupMap` restricts
to a `ModuleCat k` morphism on the cocycle (cycles) modules,

  `Zᵖ(Hom_G(X_•, A)) ⊗ Zᵍ(Hom_G(X_•, B)) ⟶ Zᵖ⁺ᵍ(Hom_G(X_•, C))`,

out of the monoidal tensor product.  For cocycles `f` (with `∂ f = 0`) and `g`
(with `∂ g = 0`), the Leibniz rule `cochainCup_leibniz` degenerates — both
summands on the right vanish — so `∂(f · g) = 0` and the cup lands in cocycles.
The cocycle condition is discharged through Mathlib's `liftCycles`. -/
-- blueprint.tex cup:tate (proof: "the product of cocycles is a cocycle")
noncomputable def cyclesCup (D : DiagonalApprox k G) {A B C : Rep k G}
    (φ : A ⊗ B ⟶ C) (p q : ℤ) :
    (homCochainComplex A).cycles p ⊗ (homCochainComplex B).cycles q ⟶
      (homCochainComplex C).cycles (p + q) :=
  (homCochainComplex C).liftCycles
    (MonoidalCategory.tensorHom ((homCochainComplex A).iCycles p)
        ((homCochainComplex B).iCycles q) ≫ cochainCupMap D φ p q)
    (p + q + 1) (by simp) (by
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro za zb
      -- `∂ f = 0` for the cocycle `f = iCycles za`.
      have hcaz : (X).d (p + 1) p ≫ (homCochainComplex A).iCycles p za = 0 := by
        have h := congr($((homCochainComplex A).iCycles_d p (p + 1)) za)
        simp only [homCochainComplex, ChainComplex.linearYonedaObj_d, ModuleCat.comp_apply,
          ModuleCat.hom_zero, LinearMap.zero_apply] at h
        exact h
      -- `∂ g = 0` for the cocycle `g = iCycles zb`.
      have hcbz : (X).d (q + 1) q ≫ (homCochainComplex B).iCycles q zb = 0 := by
        have h := congr($((homCochainComplex B).iCycles_d q (q + 1)) zb)
        simp only [homCochainComplex, ChainComplex.linearYonedaObj_d, ModuleCat.comp_apply,
          ModuleCat.hom_zero, LinearMap.zero_apply] at h
        exact h
      change ((X).d (p + q + 1) (p + q) ≫
          cochainCup D φ p q ((homCochainComplex A).iCycles p za)
            ((homCochainComplex B).iCycles q zb)) = 0
      rw [cochainCup_leibniz, hcaz, hcbz, cochainCup_zero_left, cochainCup_zero_right]
      simp)

/-- The underlying cochain of the cocycle-level cup: `cyclesCup` followed by the inclusion of
cocycles is the chain-level cup `cochainCupMap` on the two cocycle representatives.  The
consumer-facing API of `cyclesCup` (its `liftCycles` construction need not be unfolded). -/
@[reassoc (attr := simp)]
theorem cyclesCup_i (D : DiagonalApprox k G) {A B C : Rep k G}
    (φ : A ⊗ B ⟶ C) (p q : ℤ) :
    cyclesCup D φ p q ≫ (homCochainComplex C).iCycles (p + q)
      = MonoidalCategory.tensorHom ((homCochainComplex A).iCycles p)
          ((homCochainComplex B).iCycles q) ≫ cochainCupMap D φ p q :=
  HomologicalComplex.liftCycles_i _ _ _ _ _

set_option backward.isDefEq.respectTransparency.types false in
/-- **Well-definedness of the cup on classes, first factor** (`cup:tate`, proof:
"class depends only on the classes of the factors").  If the first cocycle factor
is replaced by a coboundary — i.e. it is `toCycles y` for a cochain `y` in the
previous degree — then its cup with any cocycle `zb` has trivial cohomology
class.  This is `cochainCup_leibniz` with `∂ (of the other factor) = 0`: the
product `(∂ y) · zb` equals `∂ (y · zb)` up to sign, hence a coboundary, hence
zero in homology. -/
-- blueprint.tex cup:tate (proof: coboundary in first slot ↦ trivial class)
-- Proof length (PORT_STANDARD rule 7, ~57 lines): necessary — the Leibniz rule at cycles level plus
-- the degree reindexing `p + 1 + q` vs `p + q + 1` (`homologyπ` of a boundary).  The symmetric
-- right-hand case shares the idea but not the degree frame (`_right_aux`), so a common lemma would
-- have to abstract the reindexing; not attempted beyond the shared `cochainCup_leibniz`.
-- Not circular.
theorem homologyπ_cyclesCup_boundary_left (D : DiagonalApprox k G) {A B C : Rep k G}
    (φ : A ⊗ B ⟶ C) (p q : ℤ)
    (y : (homCochainComplex A).X ((ComplexShape.up ℤ).prev p))
    (zb : (homCochainComplex B).cycles q) :
    (homCochainComplex C).homologyπ (p + q)
        ((cyclesCup D φ p q)
          (((homCochainComplex A).toCycles ((ComplexShape.up ℤ).prev p) p y) ⊗ₜ[k] zb)) = 0 := by
  -- Reindex `p = r + 1`, so that `(prev p) + 1` is definitionally `p`.
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by ring⟩
  revert y
  rw [show (ComplexShape.up ℤ).prev (r + 1) = r from by simp]
  intro y
  -- The cocycle `g = iCycles zb`, together with its cocycle condition `∂ g = 0`.
  set g : (X).X q ⟶ B := (homCochainComplex B).iCycles q zb with hg
  have hcbz : (X).d (q + 1) q ≫ g = 0 := by
    have h := congr($((homCochainComplex B).iCycles_d q (q + 1)) zb)
    simp only [homCochainComplex, ChainComplex.linearYonedaObj_d, ModuleCat.comp_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply] at h
    exact h
  -- The witnessing coboundary `w' = y ⌣ g` in degree `r + q = prev (p + q)`.
  set w' : (X).X (r + q) ⟶ C := cochainCup D φ r q y g with hw'
  -- `iCycles (toCycles y) = ∂ y` at the chain level.
  have hdy : (homCochainComplex A).iCycles (r + 1)
        ((homCochainComplex A).toCycles r (r + 1) y) = (X).d (r + 1) r ≫ y := by
    have h := congr($((homCochainComplex A).toCycles_i r (r + 1)) y)
    simp only [homCochainComplex, ChainComplex.linearYonedaObj_d, ModuleCat.comp_apply] at h
    exact h
  -- The cocycle `cyclesCup (toCycles y ⊗ zb)` is the coboundary of `w'`.
  have hz : (cyclesCup D φ (r + 1) q)
        (((homCochainComplex A).toCycles r (r + 1) y) ⊗ₜ[k] zb)
      = (homCochainComplex C).toCycles (r + q) (r + 1 + q) w' := by
    -- `iCycles` is a monomorphism, so it suffices to compare after `iCycles`.
    apply (ModuleCat.mono_iff_injective ((homCochainComplex C).iCycles (r + 1 + q))).mp
      inferInstance
    -- Right-hand side: `iCycles (toCycles w') = ∂ w'`.
    have hR : (homCochainComplex C).iCycles (r + 1 + q)
          ((homCochainComplex C).toCycles (r + q) (r + 1 + q) w')
        = (X).d (r + 1 + q) (r + q) ≫ w' := by
      have h := congr($((homCochainComplex C).toCycles_i (r + q) (r + 1 + q)) w')
      simp only [homCochainComplex, ChainComplex.linearYonedaObj_d, ModuleCat.comp_apply] at h
      exact h
    -- Left-hand side: `iCycles (cyclesCup t) = cochainCup (∂ y) g` via `cyclesCup_i`.
    have hL : (homCochainComplex C).iCycles (r + 1 + q)
          ((cyclesCup D φ (r + 1) q)
            (((homCochainComplex A).toCycles r (r + 1) y) ⊗ₜ[k] zb))
        = cochainCup D φ (r + 1) q ((X).d (r + 1) r ≫ y) g := by
      have h := congr($(cyclesCup_i D φ (r + 1) q)
        (((homCochainComplex A).toCycles r (r + 1) y) ⊗ₜ[k] zb))
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
        cochainCupMap_tmul] at h
      rw [h, hdy, ← hg]
    rw [hL, hR]
    -- Leibniz rule at bidegree `(r, q)`: the second summand vanishes (`∂ g = 0`).
    have hleib := cochainCup_leibniz D φ r q y g
    rw [hcbz, cochainCup_zero_right, comp_zero, smul_zero, add_zero, ← hw'] at hleib
    -- Collapse the reindexing `eqToHom` (degree `r + q + 1 = r + 1 + q`).
    have e : (r + q + 1 : ℤ) = r + 1 + q := by ring
    rw [eq_comm]
    refine (cancel_epi ((X).XIsoOfEq e).hom).mp ?_
    rw [← Category.assoc, (X).XIsoOfEq_hom_comp_d e (r + q)]
    exact hleib
  rw [hz, ← ModuleCat.comp_apply,
    (homCochainComplex C).toCycles_comp_homologyπ (r + q) (r + 1 + q)]
  simp

set_option backward.isDefEq.respectTransparency.types false in
/-- **Well-definedness of the cup on classes, second factor** (`cup:tate`, proof:
"class depends only on the classes of the factors").  Symmetric to
`homologyπ_cyclesCup_boundary_left`: if the second cocycle factor is a coboundary
`toCycles y`, its cup with any cocycle `za` has trivial cohomology class. -/
-- blueprint.tex cup:tate (proof: coboundary in second slot ↦ trivial class)
-- Auxiliary version with the coboundary degree `i` and its successor `j` free variables
-- linked by `hij : i + 1 = j`, so that `subst` removes all dependent-index rewriting.
-- Proof length (PORT_STANDARD rule 7, ~56 lines): necessary — mirror of
-- `homologyπ_cyclesCup_boundary_left` in the other degree frame (`p + (i + 1)` vs `p + i + 1`);
-- already factored as the `_aux` of `homologyπ_cyclesCup_boundary_right`.  Not circular.
private theorem homologyπ_cyclesCup_boundary_right_aux (D : DiagonalApprox k G) {A B C : Rep k G}
    (φ : A ⊗ B ⟶ C) (p i j : ℤ) (hij : i + 1 = j)
    (za : (homCochainComplex A).cycles p)
    (y : (homCochainComplex B).X i) :
    (homCochainComplex C).homologyπ (p + j)
        ((cyclesCup D φ p j)
          (za ⊗ₜ[k] ((homCochainComplex B).toCycles i j y))) = 0 := by
  subst hij
  set f : (X).X p ⟶ A := (homCochainComplex A).iCycles p za with hf
  -- View the coboundary cochain as an honest `G`-map `X_i ⟶ B` (definitionally `y`).
  let y' : (X).X i ⟶ B := y
  -- The cocycle condition `∂ f = 0`.
  have hcaz : (X).d (p + 1) p ≫ f = 0 := by
    have h := congr($((homCochainComplex A).iCycles_d p (p + 1)) za)
    simp only [homCochainComplex, ChainComplex.linearYonedaObj_d, ModuleCat.comp_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply] at h
    exact h
  -- The underlying cochain of the second (coboundary) factor is `∂ y`.
  have htc : (homCochainComplex B).iCycles (i + 1)
        ((homCochainComplex B).toCycles i (i + 1) y) = (X).d (i + 1) i ≫ y' := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.toCycles_i]
    simp only [homCochainComplex, ChainComplex.linearYonedaObj_d]
    rfl
  set w := (cyclesCup D φ p (i + 1))
    (za ⊗ₜ[k] ((homCochainComplex B).toCycles i (i + 1) y)) with hw
  -- The underlying cochain of the cocycle-level cup is the cochain-level cup.
  have hiw : (homCochainComplex C).iCycles (p + (i + 1)) w
      = cochainCup D φ p (i + 1) f ((X).d (i + 1) i ≫ y') := by
    have h := congr($(cyclesCup_i D φ p (i + 1))
      (za ⊗ₜ[k] ((homCochainComplex B).toCycles i (i + 1) y)))
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      cochainCupMap_tmul] at h
    rw [hw, h, ← hf, htc]
  -- Degree-reindexing witness (`p + (i+1)` versus `p + i + 1`).
  have hqi : (p + (i + 1) : ℤ) = p + i + 1 := by ring
  have hdreix : (X).d (p + (i + 1)) (p + i)
      = eqToHom (congrArg (fun n => (X).X n) hqi) ≫ (X).d (p + i + 1) (p + i) := by
    rw [show eqToHom (congrArg (fun n => (X).X n) hqi)
        = (HomologicalComplex.XIsoOfEq X hqi).hom from rfl,
      HomologicalComplex.XIsoOfEq_hom_comp_d]
  -- Leibniz at bidegree `(p, i)`: the first summand dies by the cocycle condition.
  have hleib := cochainCup_leibniz D φ p i f y'
  rw [hcaz, cochainCup_zero_left, comp_zero, zero_add] at hleib
  -- The class of `w` is trivial: `w` is `toCycles` of the witness cochain.
  set z : (homCochainComplex C).X (p + i) :=
    (Int.negOnePow p : ℤ) • cochainCup D φ p i f y' with hz
  -- The underlying cochain of the boundary `toCycles z`.
  have hdz : (homCochainComplex C).iCycles (p + (i + 1))
        ((homCochainComplex C).toCycles (p + i) (p + (i + 1)) z)
      = (X).d (p + (i + 1)) (p + i) ≫ z := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.toCycles_i]
    simp only [homCochainComplex, ChainComplex.linearYonedaObj_d]
    rfl
  have hwz : w = (homCochainComplex C).toCycles (p + i) (p + (i + 1)) z := by
    have hinj : Function.Injective ((homCochainComplex C).iCycles (p + (i + 1))) :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    apply hinj
    rw [hiw, hdz, hz, Preadditive.comp_zsmul, hdreix, Category.assoc, hleib,
      Preadditive.comp_zsmul, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      one_smul]
    simp
  rw [hwz, ← ModuleCat.comp_apply, HomologicalComplex.toCycles_comp_homologyπ]
  simp

-- blueprint.tex cup:tate (proof: coboundary in second slot ↦ trivial class)
theorem homologyπ_cyclesCup_boundary_right (D : DiagonalApprox k G) {A B C : Rep k G}
    (φ : A ⊗ B ⟶ C) (p q : ℤ)
    (za : (homCochainComplex A).cycles p)
    (y : (homCochainComplex B).X ((ComplexShape.up ℤ).prev q)) :
    (homCochainComplex C).homologyπ (p + q)
        ((cyclesCup D φ p q)
          (za ⊗ₜ[k] ((homCochainComplex B).toCycles ((ComplexShape.up ℤ).prev q) q y))) = 0 := by
  refine homologyπ_cyclesCup_boundary_right_aux D φ p ((ComplexShape.up ℤ).prev q) q ?_ za y
  rw [CochainComplex.prev]; ring

omit [Finite G] in
/-- Exactness of `toCycles → cycles → homology` for a `ModuleCat`-valued cochain complex, as a
`Function.Exact` of the underlying linear maps: `homology` is the cokernel of `toCycles`.
(Extracted from the construction of `linearYonedaCupHomology`, where it is used twice.) -/
theorem exact_toCycles_homologyπ
    (K : HomologicalComplex (ModuleCat.{u} k) (ComplexShape.up ℤ)) (p : ℤ) :
    Function.Exact (K.toCycles ((ComplexShape.up ℤ).prev p) p).hom (K.homologyπ p).hom := by
  rw [LinearMap.exact_iff]
  exact ((ShortComplex.mk _ _ (K.toCycles_comp_homologyπ ((ComplexShape.up ℤ).prev p) p)
    ).moduleCat_exact_iff_range_eq_ker.mp (ShortComplex.exact_of_g_is_cokernel _
      (K.homologyIsCokernel ((ComplexShape.up ℤ).prev p) p rfl))).symm

/-- **Descent of the chain-level cup to homology** (`cup:tate`, existence).
Given a diagonal approximation `D` and a pairing `φ : A ⊗ B ⟶ C`, the chain-level
cup product `cochainCup D φ` descends to a `k`-linear map on the cohomology of the
`Hom`-complexes,

  `Hᵖ(Hom_G(X_•, A)) ⊗ Hᵍ(Hom_G(X_•, B)) ⟶ Hᵖ⁺ᵍ(Hom_G(X_•, C))`,

out of the `ModuleCat k` monoidal tensor product.  Well-definedness on classes is
the content of the Leibniz rule `cochainCup_leibniz`: the cup of two cocycles is a
cocycle (via `cyclesCup`), and adding a coboundary to either factor changes the
product by a coboundary (`homologyπ_cyclesCup_boundary_left/right`); the descent
is then the first isomorphism theorem through the surjection `homologyπ ⊗
homologyπ`, whose kernel is spanned by those coboundary subspaces
(`TensorProduct.map_ker`, right-exactness of `⊗`). -/
-- blueprint.tex cup:tate (proof: "the product of cocycles is a cocycle whose
-- class depends only on the classes of the factors")
-- Length (PORT_STANDARD rule 7, ~42 lines): necessary — first isomorphism theorem through
-- `homologyπ ⊗ homologyπ` (right-exactness of `⊗`).  Extracted: `exact_toCycles_homologyπ`
-- (was two copies of the same 8-line block).  Not circular: the boundary lemmas come first.
noncomputable def linearYonedaCupHomology (D : DiagonalApprox k G) {A B C : Rep k G}
    (φ : A ⊗ B ⟶ C) (p q : ℤ) :
    (homCochainComplex A).homology p ⊗ (homCochainComplex B).homology q ⟶
      (homCochainComplex C).homology (p + q) := by
  -- Surjectivity of `homologyπ` in each factor (`homologyπ` is an epimorphism).
  have hπA : Function.Surjective ((homCochainComplex A).homologyπ p).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hπB : Function.Surjective ((homCochainComplex B).homologyπ q).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  -- Exactness `toCycles → cycles → homology`: `homology` is the cokernel of `toCycles`.
  have hexA := exact_toCycles_homologyπ (homCochainComplex A) p
  have hexB := exact_toCycles_homologyπ (homCochainComplex B) q
  -- The chain-level cup composed with the projection to homology in the target.
  set L : (((homCochainComplex A).cycles p) ⊗[k] ((homCochainComplex B).cycles q)) →ₗ[k]
      (homCochainComplex C).homology (p + q) :=
    (cyclesCup D φ p q ≫ (homCochainComplex C).homologyπ (p + q)).hom with hL
  -- `e = homologyπ ⊗ homologyπ` on cycles is surjective.
  have he : Function.Surjective
      (TensorProduct.map ((homCochainComplex A).homologyπ p).hom
        ((homCochainComplex B).homologyπ q).hom) :=
    TensorProduct.map_surjective hπA hπB
  -- Well-definedness: `L` vanishes on the kernel of `e`.  By right-exactness of the
  -- tensor product, that kernel is spanned by the two "one factor is a coboundary"
  -- subspaces, on each of which `L` vanishes by the Leibniz boundary lemmas.
  have hker : LinearMap.ker (TensorProduct.map ((homCochainComplex A).homologyπ p).hom
        ((homCochainComplex B).homologyπ q).hom) ≤ LinearMap.ker L := by
    rw [TensorProduct.map_ker hexA hπA hexB hπB]
    apply sup_le
    · rw [LinearMap.range_le_ker_iff]
      apply TensorProduct.ext'
      intro n m
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.lTensor_tmul]
      rw [hL, ModuleCat.comp_apply]
      exact homologyπ_cyclesCup_boundary_right D φ p q n m
    · rw [LinearMap.range_le_ker_iff]
      apply TensorProduct.ext'
      intro m n
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.rTensor_tmul]
      rw [hL, ModuleCat.comp_apply]
      exact homologyπ_cyclesCup_boundary_left D φ p q m n
  -- Descend `L` through the surjection `e` using the first isomorphism theorem.  The `ofHom` is
  -- ascribed at the `ModuleCat.of` of the homology carriers: left to unification against the
  -- expected type it is elaborated at the unfolded `ShortComplex.homology` data, and the API
  -- lemma `linearYonedaCupHomology_homologyπ_tmul` then needed a transparency flag.
  exact (ModuleCat.ofHom
    (((LinearMap.ker (TensorProduct.map ((homCochainComplex A).homologyπ p).hom
        ((homCochainComplex B).homologyπ q).hom)).liftQ L hker).comp
      ((TensorProduct.map ((homCochainComplex A).homologyπ p).hom
        ((homCochainComplex B).homologyπ q).hom).quotKerEquivOfSurjective he).symm.toLinearMap) :
      ModuleCat.of k (((homCochainComplex A).homology p) ⊗[k] ((homCochainComplex B).homology q)) ⟶
        ModuleCat.of k ((homCochainComplex C).homology (p + q)))

/-- **Descent characterization of `linearYonedaCupHomology` on chain-level classes**
(`cup:tate`, proof: "the product of cocycles is a cocycle whose class depends only
on the classes of the factors").  On the class `⟦za⟧ ⊗ₜ ⟦zb⟧` of a pair of cocycles
(elements of the Mathlib `cycles` objects, projected to homology via `homologyπ`),
the descended cup `linearYonedaCupHomology D φ p q` computes as the homology class
of the chain-level cocycle cup `cyclesCup D φ p q (za ⊗ₜ zb)` (whose underlying
cochain is `cochainCup D φ p q` of the two representatives, cf. `cyclesCup`).  This
is what lets a chain-level Leibniz computation on `Hom_G(X_•, -)` descend to
homology classes.  The proof is the first-isomorphism-theorem computation baked
into the construction of `linearYonedaCupHomology`. -/
-- blueprint.tex cup:tate (proof: "class depends only on the classes of the factors")
theorem linearYonedaCupHomology_homologyπ_tmul (D : DiagonalApprox k G) {A B C : Rep k G}
    (φ : A ⊗ B ⟶ C) (p q : ℤ)
    (za : (homCochainComplex A).cycles p) (zb : (homCochainComplex B).cycles q) :
    (linearYonedaCupHomology D φ p q).hom
        ((((homCochainComplex A).homologyπ p).hom za) ⊗ₜ[k]
          (((homCochainComplex B).homologyπ q).hom zb))
      = ((homCochainComplex C).homologyπ (p + q)).hom
          ((cyclesCup D φ p q).hom (za ⊗ₜ[k] zb)) := by
  -- Rewrite the source class as `e (za ⊗ₜ zb)` for `e = homologyπ ⊗ homologyπ`.
  -- Then unfold the descent (`liftQ ∘ quotKerEquivOfSurjective.symm`) and evaluate it there.
  rw [← TensorProduct.map_tmul, linearYonedaCupHomology, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply]

/-- **The Tate cup family of a diagonal approximation** (`cup:tate`, existence).
From a diagonal approximation `D` on the complete standard resolution, the
descended cochain cup `linearYonedaCupHomology D` transported along the comparison
bridge `tateCohomologyIsoLinearYonedaHomology` (`cup-12-2-1`) on all three
factors yields a global Tate cup family: for every pairing `φ : A ⊗ B ⟶ C` and
bidegree `(p, q)`, the `ModuleCat k` morphism

  `Ĥᵖ(G, A) ⊗ Ĥᵍ(G, B) ⟶ Ĥᵖ⁺ᵍ(G, C)`.

The stated return type is definitionally `groupCohomology.TateCupFamily k G` (see the
module docstring); it is written out to avoid importing `groupCohomology.Tate`. -/
-- blueprint.tex cup:tate (proof: "this defines the cup")
-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]` — transparent wrapper, the
-- composite `(bridge ⊗ bridge) ≫ linearYonedaCupHomology D φ p q ≫ bridge⁻¹` of known maps.
@[implicit_reducible]
noncomputable def tateCupOfDiagonal (D : DiagonalApprox k G) :
    ∀ (A B C : Rep k G), (A ⊗ B ⟶ C) → ∀ p q : ℤ,
      (tateCohomology A p ⊗ tateCohomology B q ⟶
        tateCohomology C (p + q)) :=
  fun A B C φ p q =>
    MonoidalCategory.tensorHom (tateCohomologyIsoLinearYonedaHomology A p).hom
        (tateCohomologyIsoLinearYonedaHomology B q).hom ≫
      linearYonedaCupHomology D φ p q ≫
      (tateCohomologyIsoLinearYonedaHomology C (p + q)).inv

/-! ## Connecting-map compatibility of `tateCupOfDiagonal` (`cup:tate` (iii),(iv))

Blueprint `\label{cup:tate}` proof: "(iii),(iv) follow exactly as in the proof of
`\cref{cup:delta}`, using the chain-level Leibniz rule".  The connecting map
`TateCohomology.tateδ` is the snake-lemma boundary of the `Hom`-complexes, and
the chain-level Leibniz rule `cochainCup_leibniz` intertwines it with the cochain
cup; descending along the comparison bridge `tateCohomologyIsoLinearYonedaHomology`
gives the two identities.  The statements are verbatim the clauses
`IsTateCup.delta_left` / `IsTateCup.delta_right` (see `CFT/Cup/Tate.lean`) with
`F := tateCupOfDiagonal D`; their proofs (the substantive homological step) are
deferred. -/

/- **First-slot `δ`-compatibility of `tateCupOfDiagonal`** (`cup:tate` (iii),
`delta_left`) is `groupCohomology.tateCupOfDiagonal_delta_left`, stated and proved in
`groupCohomology.HomComplexConnecting` (downstream of the `Hom`-complex connecting map
`homComplexδ` and its two ingredient lemmas `tateδ_bridge_compat` and
`linearYonedaCupHomology_delta_left`, which cannot be referenced here without an
import cycle).  It is consumed by `groupCohomology.Tate`.  (Relocated for exactly the
same reason as `tateCupOfDiagonal_delta_right`, just below.) -/

/- **Second-slot `δ`-compatibility of `tateCupOfDiagonal`** (`cup:tate` (iv),
`delta_right`) is `groupCohomology.tateCupOfDiagonal_delta_right`, stated and proved in
`groupCohomology.HomComplexConnecting` (downstream of the `Hom`-complex connecting map
`homComplexδ` and its two ingredient lemmas `tateδ_bridge_compat` and
`linearYonedaCupHomology_homComplexδ_right`, which cannot be referenced here
without an import cycle).  It is consumed by `groupCohomology.Tate`. -/

/- **Annihilating two-sided `δ`-compatibility of `tateCupOfDiagonal`**
(`cup:delta-both-tate`(a), chain-level core) is
`groupCohomology.tateCupOfDiagonal_delta_both`, stated and proved in
`groupCohomology.TateConnectingCochain` (downstream of `exists_tateδ_cochain_repr` and
the per-slot descent helpers `tateδ_cup_left_descent` / `tateδ_cup_right_descent`,
which cannot be referenced here without an import cycle).  It is consumed by
`groupCohomology.Tate`. -/

/-! ## The degree-`0` invariants pairing -/

/-- The `k`-bilinear pairing `Aᴳ × Bᴳ → Cᴳ` induced by a pairing `φ : A ⊗ B ⟶ C`:
`(a, b) ↦ φ(a ⊗ b)`, which lands in the invariants because `φ` is `G`-equivariant
and `a, b` are fixed. -/
-- blueprint.tex cup:tate (Prop. 2.13)(ii)
noncomputable def invariantsBilin (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    A.ρ.invariants →ₗ[k] B.ρ.invariants →ₗ[k] C.ρ.invariants :=
  LinearMap.mk₂ k
    (fun a b => ⟨φ.hom (a.1 ⊗ₜ[k] b.1), by
      rw [Representation.mem_invariants]
      intro g
      have ha : A.ρ g a.1 = a.1 := (Representation.mem_invariants _ _).1 a.2 g
      have hb : B.ρ g b.1 = b.1 := (Representation.mem_invariants _ _).1 b.2 g
      have key : (A ⊗ B).ρ g (a.1 ⊗ₜ[k] b.1) = a.1 ⊗ₜ[k] b.1 := by
        rw [Rep.tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul, ha, hb]
      rw [← Rep.hom_comm_apply φ g, key]⟩)
    (fun a₁ a₂ b => by ext; simp [add_tmul, map_add])
    (fun r a b => by
      ext
      simp only [SetLike.val_smul, ← TensorProduct.smul_tmul', map_smul])
    (fun a b₁ b₂ => by ext; simp [tmul_add, map_add])
    (fun r a b => by
      ext
      simp only [SetLike.val_smul, TensorProduct.tmul_smul, map_smul])

omit [Finite G] in
/-- Value of `invariantsBilin`: the invariant `φ(a ⊗ b)`.  The consumer-facing API of
`invariantsBilin` (its `LinearMap.mk₂` construction need not be unfolded). -/
@[simp]
theorem invariantsBilin_apply_coe (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (a : A.ρ.invariants) (b : B.ρ.invariants) :
    (invariantsBilin A B C φ a b : C) = φ.hom ((a : A) ⊗ₜ[k] (b : B)) :=
  rfl

/-- The degree-`0` cup pairing `H⁰(G, A) ⊗ H⁰(G, B) ⟶ H⁰(G, C)` induced by a
pairing `φ : A ⊗ B ⟶ C`, obtained from `invariantsBilin` by transporting along
the invariants identification `groupCohomology.H0Iso` (`H⁰ ≅ (-)ᴳ`). -/
-- blueprint.tex cup:tate (Prop. 2.13)(ii)
noncomputable def invariantsCup (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    groupCohomology.H0 A ⊗ groupCohomology.H0 B ⟶ groupCohomology.H0 C :=
  MonoidalCategory.tensorHom (groupCohomology.H0Iso A).hom (groupCohomology.H0Iso B).hom ≫
    ModuleCat.ofHom (TensorProduct.lift (invariantsBilin A B C φ)) ≫
    (groupCohomology.H0Iso C).inv

omit [Finite G] in
/-- **Augmentation normalisation of the chain-level cup in bidegree `(0,0)`**
(`cup:tate` (ii), `eq:cup-diag-aug`).  A `G`-invariant of `A` is the same datum as
a morphism `aHat : 𝟙_ (Rep k G) ⟶ A` out of the monoidal unit (`= Aᴳ`); via the
augmentation `ε : X₀ ⟶ 𝟙_` it gives the degree-`0` cochain `ε ≫ aHat : X₀ ⟶ A`.
The chain-level cup of two such degree-`0` cochains is again the degree-`0`
cochain of the *invariants pairing* value: `ε` postcomposed with the map
`𝟙_ ⟶ C`, `1 ↦ φ(a ⊗ b)` (namely `(λ_ 𝟙_).inv ≫ (aHat ⊗ bHat) ≫ φ`).

This is exactly the content of the augmentation normalisation
`D.φ 0 0 ≫ (ε ⊗ ε) ≫ (λ_ 𝟙_).hom = ε` (`DiagonalApprox.aug`): combined with the
monoidal interchange law it turns the diagonal-approximation cup into the
invariants pairing in bidegree `(0,0)`.  `D.aug` is the only new input; no added
hypotheses.  This is the chain-level lemma feeding the degree-zero assembly
`tateCupOfDiagonal_degree_zero` (`cup-12-2-4-2`). -/
-- blueprint.tex cup:tate (Prop. 2.13)(ii), eq:cup-diag-aug (chain-level (0,0))
theorem cochainCup_zero_zero_aug (D : DiagonalApprox k G) {A B C : Rep k G}
    (φ : A ⊗ B ⟶ C) (aHat : 𝟙_ (Rep k G) ⟶ A) (bHat : 𝟙_ (Rep k G) ⟶ B) :
    cochainCup D φ 0 0
        (completeStandardComplex.augmentation k G ≫ aHat)
        (completeStandardComplex.augmentation k G ≫ bHat)
      = completeStandardComplex.augmentation k G ≫
          (λ_ (𝟙_ (Rep k G))).inv ≫ MonoidalCategory.tensorHom aHat bHat ≫ φ := by
  -- The augmentation normalisation, rearranged: `φ_{0,0} ≫ (ε ⊗ ε) = ε ≫ (λ_).inv`.
  have key : D.φ 0 0 ≫ MonoidalCategory.tensorHom
        (completeStandardComplex.augmentation k G)
        (completeStandardComplex.augmentation k G)
      = completeStandardComplex.augmentation k G ≫ (λ_ (𝟙_ (Rep k G))).inv :=
    (Iso.eq_comp_inv (λ_ (𝟙_ (Rep k G)))).mpr (by rw [Category.assoc]; exact D.aug)
  rw [cochainCup_def, ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc,
    reassoc_of% key]

/-! ## `IsTateCup` clauses (i) functorial and (ii) degree-zero

Blueprint `\label{cup:tate}` proof: "(i) tautologically; (ii) from
`eq:cup-diag-aug`". -/

/-- The coefficient chain map `Hom_G(X_•, A) ⟶ Hom_G(X_•, A')` induced by a
morphism `fA : A ⟶ A'` of coefficient modules, given degreewise by
postcomposition with `fA` (`Linear.rightComp`).  This is the action of the
`Hom`-cochain complex `homCochainComplex` on morphisms (the coefficient
functoriality of `Hom_G(X_•, -)`); its `homologyMap` is what
`linearYonedaCupHomology` is natural against and what
`(tateCohomologyFunctor _).map fA` corresponds to through the comparison bridge
`tateCohomologyIsoLinearYonedaHomology`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(i) — coefficient functoriality of `Hom_G(X_•, -)`
noncomputable def homCochainComplexMap {A A' : Rep k G} (fA : A ⟶ A') :
    homCochainComplex A ⟶ homCochainComplex A' where
  f i := ModuleCat.ofHom (Linear.rightComp k ((X).X i) fA)
  comm' i j _ := by
    ext g
    exact (Category.assoc ((completeStandardResolution k G).complex.d j i) g fA).symm

/-- Degreewise action of `homCochainComplexMap fA`: postcomposition with `fA`. -/
@[simp]
theorem homCochainComplexMap_f_hom_apply {A A' : Rep k G} (fA : A ⟶ A') (i : ℤ)
    (g : (homCochainComplex A).X i) :
    ((homCochainComplexMap fA).f i).hom g = g ≫ fA := rfl


/-- **Coefficient naturality of `componentNegEquiv`.** The strictly-negative
dualisation equivalence `componentNegEquiv` is natural in the coefficient module:
precomposing a chain `c` with the coefficient chain map `chainsMap (.id G) fA`
and then transporting equals transporting `c` and postcomposing the resulting
`Hom_G`-cochain with `fA`.  Each factor of `componentNegEquiv`
(`linearEquivFunOnFinite`, `diagonalHomEquiv`, and the `homCongr` precomposition
by the self-duality) is coefficient-natural. -/
-- blueprint.tex cup:tate (Prop. 2.13)(i) — coefficient naturality of `componentNegEquiv`
private lemma componentNegEquiv_naturality {A A' : Rep k G} (fA : A ⟶ A') (n : ℕ)
    (c : (Fin n → G) →₀ A) :
    tateComplexIsoLinearYoneda.componentNegEquiv A' n
        (((groupHomology.chainsMap (MonoidHom.id G) fA).f n).hom c)
      = tateComplexIsoLinearYoneda.componentNegEquiv A n c ≫ fA := by
  rw [tateComplexIsoLinearYoneda.componentNegEquiv_eq,
    tateComplexIsoLinearYoneda.componentNegEquiv_eq, Category.assoc]
  congr 1
  refine (Rep.diagonalHomEquiv k G n A').injective ?_
  rw [LinearEquiv.apply_symm_apply]
  funext i
  rw [diagonalHomEquiv_comp_apply, LinearEquiv.apply_symm_apply]
  simp [Finsupp.linearEquivFunOnFinite_apply, groupHomology.chainsMap_id_f_hom_eq_mapRange]

set_option backward.isDefEq.respectTransparency false in
/-- **Chain-level naturality of the comparison of complexes** (`cup:tate` (i),
helper).  The comparison isomorphism `tateComplexIsoLinearYoneda` is natural in
the coefficient module `A`: the coefficient chain map `tateComplex.map fA` (on
the Tate complex) corresponds, through the comparison, to the coefficient chain
map `homCochainComplexMap fA` (degreewise postcomposition with `fA`) on the
`Hom_G(X_•, -)` complex.  This is the chain-level square whose homology gives the
bridge naturality `tateCohomologyIsoLinearYonedaHomology_naturality`.  It is
checked degreewise: nonnegative degrees `Int.ofNat n` (cf.
`tateComplexIsoLinearYoneda.componentPos`) in `cup-12-2-4-1-1-1`, and strictly
negative degrees `Int.negSucc n` (cf. `tateComplexIsoLinearYoneda.componentNeg`)
in `cup-12-2-4-1-1-2`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(i) — chain-level comparison naturality
theorem tateComplexIsoLinearYoneda_naturality {A A' : Rep k G} (fA : A ⟶ A') :
    tateComplex.map fA ≫ (tateComplexIsoLinearYoneda A').hom =
      (tateComplexIsoLinearYoneda A).hom ≫ homCochainComplexMap fA := by
  apply HomologicalComplex.hom_ext
  intro i
  match i with
  | Int.ofNat n =>
      -- Degreewise square, nonnegative degree.  After `HomologicalComplex.comp_f`
      -- and the defeqs `(tateComplex.map fA).f (ofNat n) = (cochainsMap (.id G) fA).f n`,
      -- `(tateComplexIsoLinearYoneda A).hom.f (ofNat n)`
      --   `= (inhomogeneousCochainsStandardIso A).hom.f n`
      -- (`componentPos = eval.mapIso (inhomogeneousCochainsStandardIso)`), and
      -- `(homCochainComplexMap fA).f (ofNat n) = rightComp fA`, this is the
      -- coefficient naturality of `inhomogeneousCochainsStandardIso`.
      refine ModuleCat.hom_ext (LinearMap.ext fun g => ?_)
      -- `g : (Fin n → G) → A` is a degree-`n` inhomogeneous cochain of `A`.
      -- The Tate coefficient map is degreewise postcomposition of cochain values
      -- with `fA` (`cochainsMap` = `compLeft`).
      have hmap : ((tateComplex.map fA).f (Int.ofNat n)).hom g
          = fun x => fA.hom (g x) := rfl
      simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
        homCochainComplexMap_f_hom_apply, hmap,
        tateComplexIsoLinearYoneda_hom_f_ofNat]
      -- goal: `isoStd.inv ≫ (freeLiftLEquiv A').symm (fun x => fA (g x))`
      --     = `(isoStd.inv ≫ (freeLiftLEquiv A).symm g) ≫ fA`.
      rw [freeLiftLEquiv_symm_naturality fA g]
      exact (Category.assoc _ _ _).symm
  | Int.negSucc n =>
      -- Degreewise square in strictly negative degree: `(tateComplex.map fA).f (negSucc n)`
      -- is `(chainsMap (.id G) fA).f n` (ConnectData.map on `negSucc`), and the iso
      -- components are `componentNeg`; the square is coefficient naturality of
      -- `componentNegEquiv`.
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
        tateComplexIsoLinearYoneda_hom_f_negSucc, tateComplexIsoLinearYoneda_hom_f_negSucc]
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun c => ?_
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
        homCochainComplexMap_f_hom_apply]
      exact componentNegEquiv_naturality fA n c

/-- **Naturality of the comparison bridge** (`cup:tate` (i), helper).  The
comparison isomorphism `tateCohomologyIsoLinearYonedaHomology` intertwines the
coefficient functoriality of Tate cohomology `(tateCohomologyFunctor p).map fA`
with the homology of the coefficient chain map `homCochainComplexMap fA`.  Both
sides are `homologyMap` of the natural comparison of complexes, so this is the
homology of the chain-level naturality `tateComplexIsoLinearYoneda_naturality`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(i) — comparison-bridge naturality
theorem tateCohomologyIsoLinearYonedaHomology_naturality {A A' : Rep k G} (fA : A ⟶ A')
    (p : ℤ) :
    (tateCohomologyFunctor p).map fA ≫
        (tateCohomologyIsoLinearYonedaHomology A' p).hom =
      (tateCohomologyIsoLinearYonedaHomology A p).hom ≫
        HomologicalComplex.homologyMap (homCochainComplexMap fA) p := by
  rw [tateCohomologyIsoLinearYonedaHomology_hom, tateCohomologyIsoLinearYonedaHomology_hom]
  -- `tateCohomologyFunctor p = tateComplexFunctor ⋙ homologyFunctor p`, so the
  -- coefficient map is `homologyMap` of the Tate coefficient chain map.
  -- Stated with the `eqToHom (tateCohomology_def ..)` conjugation so that it is well-typed at the
  -- `tateCohomology` carriers; the two `eqToHom`s then cancel against the bridge's by
  -- `eqToHom_trans_assoc`/`eqToHom_refl` (no `Category.id_comp` across the two carriers).
  have hmap : (tateCohomologyFunctor p).map fA =
      eqToHom (TateCohomology.tateCohomology_def A p) ≫
        HomologicalComplex.homologyMap (tateComplex.map fA) p ≫
          eqToHom (TateCohomology.tateCohomology_def A' p).symm := rfl
  rw [hmap]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have h' := congrArg (fun φ => HomologicalComplex.homologyMap φ p)
    (tateComplexIsoLinearYoneda_naturality fA)
  simp only [HomologicalComplex.homologyMap_comp] at h'
  rw [h']

attribute [local implicit_reducible] CategoryTheory.linearYoneda ChainComplex.linearYonedaObj Function.Surjective in
/-- **Naturality of the descended cochain cup** (`cup:tate` (i), helper).  For a
commuting square of pairings `(fA ⊗ fB) ≫ φ' = φ ≫ fC`, the descent
`linearYonedaCupHomology D` is natural in all three coefficient modules against
the homology maps `homologyMap (homCochainComplexMap ·)`.  This is tautological
from the chain-level cup: `cochainCup D φ' (f ≫ fA) (g ≫ fB) = cochainCup D φ f g
≫ fC` (by the square), and both the cocycle restriction and the homology descent
are natural; see `cup-12-2-4-1-2`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(i) — descent naturality (chain-level cup)
-- Proof length (PORT_STANDARD rule 7, ~67 lines): necessary — the chain-level identity
-- `(f ≫ fA) · (g ≫ fB) = (f · g) ≫ fC` pushed through `homologyπ` on both sides and through the
-- descent characterization `linearYonedaCupHomology_homologyπ_tmul`; the cocycle step uses the
-- shared `cyclesCup_i`/`cochainCupMap_tmul` API.  A general "descent is natural" lemma for
-- `Submodule.liftQ` descents would shorten it; not extracted (single consumer).  Not circular.
theorem linearYonedaCupHomology_naturality (D : DiagonalApprox k G)
    {A B C A' B' C' : Rep k G} (fA : A ⟶ A') (fB : B ⟶ B') (fC : C ⟶ C')
    (φ : A ⊗ B ⟶ C) (φ' : A' ⊗ B' ⟶ C')
    (_hcomm : MonoidalCategory.tensorHom fA fB ≫ φ' = φ ≫ fC) (p q : ℤ) :
    MonoidalCategory.tensorHom
          (HomologicalComplex.homologyMap (homCochainComplexMap fA) p)
          (HomologicalComplex.homologyMap (homCochainComplexMap fB) q) ≫
        linearYonedaCupHomology D φ' p q =
      linearYonedaCupHomology D φ p q ≫
        HomologicalComplex.homologyMap (homCochainComplexMap fC) (p + q) := by
  -- (1) The tautological cochain-level identity `f · g ↦ (f ≫ fA) · (g ≫ fB) = (f · g) ≫ fC`.
  have hmap : MonoidalCategory.tensorHom ((homCochainComplexMap fA).f p)
        ((homCochainComplexMap fB).f q) ≫ cochainCupMap D φ' p q
      = cochainCupMap D φ p q ≫ (homCochainComplexMap fC).f (p + q) := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    -- Both sides are the chain-level cup on cochains (`cochainCupMap_tmul`).
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      homCochainComplexMap_f_hom_apply, homCochainComplexMap_f_hom_apply, cochainCupMap_tmul,
      cochainCupMap_tmul, homCochainComplexMap_f_hom_apply]
    rw [cochainCup_def, cochainCup_def, ← MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      _hcomm]
    simp only [Category.assoc]
  -- (2) Cocycle-level naturality: descend (1) through the cocycle restriction `cyclesCup`.
  have hcycM : MonoidalCategory.tensorHom
        (HomologicalComplex.cyclesMap (homCochainComplexMap fA) p)
        (HomologicalComplex.cyclesMap (homCochainComplexMap fB) q) ≫ cyclesCup D φ' p q
      = cyclesCup D φ p q ≫ HomologicalComplex.cyclesMap (homCochainComplexMap fC) (p + q) := by
    rw [← cancel_mono ((homCochainComplex C').iCycles (p + q)), Category.assoc,
      cyclesCup_i D φ' p q, Category.assoc, HomologicalComplex.cyclesMap_i,
      ← Category.assoc (cyclesCup D φ p q),
      cyclesCup_i D φ p q, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      HomologicalComplex.cyclesMap_i, HomologicalComplex.cyclesMap_i,
      ← MonoidalCategory.tensorHom_comp_tensorHom_assoc, hmap, Category.assoc]
  -- (3) Descend (2) to homology using surjectivity of `homologyπ` in each factor and the
  -- descent characterization `linearYonedaCupHomology_homologyπ_tmul`.
  have hπA : Function.Surjective ((homCochainComplex A).homologyπ p).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hπB : Function.Surjective ((homCochainComplex B).homologyπ q).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  refine ModuleCat.hom_ext (TensorProduct.ext' fun ha hb => ?_)
  obtain ⟨za, rfl⟩ := hπA ha
  obtain ⟨zb, rfl⟩ := hπB hb
  -- Element form of (2) at `za ⊗ zb`.
  have hcycE : (cyclesCup D φ' p q).hom
        (((HomologicalComplex.cyclesMap (homCochainComplexMap fA) p).hom za) ⊗ₜ[k]
          ((HomologicalComplex.cyclesMap (homCochainComplexMap fB) q).hom zb))
      = (HomologicalComplex.cyclesMap (homCochainComplexMap fC) (p + q)).hom
          ((cyclesCup D φ p q).hom (za ⊗ₜ[k] zb)) := by
    have h := congr($hcycM (za ⊗ₜ[k] zb))
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at h
    exact h
  -- Naturality of `homologyπ` in the three coefficient chain maps, in `.hom` form.
  have hnA : (HomologicalComplex.homologyMap (homCochainComplexMap fA) p).hom
        (((homCochainComplex A).homologyπ p).hom za)
      = ((homCochainComplex A').homologyπ p).hom
          ((HomologicalComplex.cyclesMap (homCochainComplexMap fA) p).hom za) := by
    have h := congr($(HomologicalComplex.homologyπ_naturality (homCochainComplexMap fA) p) za)
    simpa only [ModuleCat.comp_apply] using h
  have hnB : (HomologicalComplex.homologyMap (homCochainComplexMap fB) q).hom
        (((homCochainComplex B).homologyπ q).hom zb)
      = ((homCochainComplex B').homologyπ q).hom
          ((HomologicalComplex.cyclesMap (homCochainComplexMap fB) q).hom zb) := by
    have h := congr($(HomologicalComplex.homologyπ_naturality (homCochainComplexMap fB) q) zb)
    simpa only [ModuleCat.comp_apply] using h
  have hnC : (HomologicalComplex.homologyMap (homCochainComplexMap fC) (p + q)).hom
        (((homCochainComplex C).homologyπ (p + q)).hom ((cyclesCup D φ p q).hom (za ⊗ₜ[k] zb)))
      = ((homCochainComplex C').homologyπ (p + q)).hom
          ((HomologicalComplex.cyclesMap (homCochainComplexMap fC) (p + q)).hom
            ((cyclesCup D φ p q).hom (za ⊗ₜ[k] zb))) := by
    have h := congr($(HomologicalComplex.homologyπ_naturality (homCochainComplexMap fC) (p + q))
        ((cyclesCup D φ p q).hom (za ⊗ₜ[k] zb)))
    simpa only [ModuleCat.comp_apply] using h
  -- Evaluate the tensored homology maps and the composites on the class `⟦za⟧ ⊗ ⟦zb⟧`.
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    hnA, hnB, linearYonedaCupHomology_homologyπ_tmul,
    linearYonedaCupHomology_homologyπ_tmul, hnC]
  exact congrArg _ hcycE

/-- **Functoriality (clause (i)) of `tateCupOfDiagonal`** (`cup:tate` (i)).
For a commuting square of pairings `(fA ⊗ fB) ≫ φ' = φ ≫ fC`, the Tate cup family
`tateCupOfDiagonal D` is natural in all three coefficient modules.  Tautological
from the construction: the cochain cup is natural in the coefficient functor
`Hom_G(X_•, -)` (`linearYonedaCupHomology_naturality`, through the API lemmas
`cyclesCup_i` and `cochainCupMap_tmul`), and the comparison bridge
is natural (`tateCohomologyIsoLinearYonedaHomology_naturality`), so naturality
passes through.  This is exactly the shape of `groupCohomology.IsTateCup.functorial` for
`F := tateCupOfDiagonal D`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(i) ("tautologically")
theorem tateCupOfDiagonal_functorial (D : DiagonalApprox k G)
    {A B C A' B' C' : Rep k G} (fA : A ⟶ A') (fB : B ⟶ B') (fC : C ⟶ C')
    (φ : A ⊗ B ⟶ C) (φ' : A' ⊗ B' ⟶ C')
    (_hcomm : MonoidalCategory.tensorHom fA fB ≫ φ' = φ ≫ fC) (p q : ℤ) :
    MonoidalCategory.tensorHom ((tateCohomologyFunctor p).map fA)
        ((tateCohomologyFunctor q).map fB) ≫
        tateCupOfDiagonal D A' B' C' φ' p q =
      tateCupOfDiagonal D A B C φ p q ≫
        (tateCohomologyFunctor (p + q)).map fC := by
  have hA := tateCohomologyIsoLinearYonedaHomology_naturality fA p
  have hB := tateCohomologyIsoLinearYonedaHomology_naturality fB q
  have hC := tateCohomologyIsoLinearYonedaHomology_naturality fC (p + q)
  have hcup := linearYonedaCupHomology_naturality D fA fB fC φ φ' _hcomm p q
  have hC' : HomologicalComplex.homologyMap (homCochainComplexMap fC) (p + q) ≫
      (tateCohomologyIsoLinearYonedaHomology C' (p + q)).inv =
      (tateCohomologyIsoLinearYonedaHomology C (p + q)).inv ≫
        (tateCohomologyFunctor (p + q)).map fC := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hC, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  simp only [tateCupOfDiagonal, Category.assoc]
  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, hA, hB,
    ← MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    ← Category.assoc (MonoidalCategory.tensorHom
      (HomologicalComplex.homologyMap (homCochainComplexMap fA) p)
      (HomologicalComplex.homologyMap (homCochainComplexMap fB) q)),
    hcup, Category.assoc, hC']

omit [Finite G] in
/-- **Invariants-pairing normalisation of the invariant degree-`0` cochains**
(`cup:tate` (ii), `eq:cup-diag-aug`).  The chain-level cup of the two degree-`0`
cochains `ε ≫ (x ↦ x • a)` and `ε ≫ (x ↦ x • b)` attached to invariants
`a ∈ Aᴳ`, `b ∈ Bᴳ` is the degree-`0` cochain attached to the invariant
`φ(a ⊗ b) ∈ Cᴳ` (`invariantsBilin`).  This is the value form of the augmentation
normalisation, extracting from `cochainCup_zero_zero_aug` the identity of maps
`𝟙_ ⟶ C`. -/
private theorem leftUnitor_tensorHom_invariantTrivialHom (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) (a : A.ρ.invariants) (b : B.ρ.invariants) :
    (λ_ (𝟙_ (Rep k G))).inv ≫ MonoidalCategory.tensorHom
          (invariantTrivialHom A a) (invariantTrivialHom B b) ≫ φ
      = invariantTrivialHom C (invariantsBilin A B C φ a b) := by
  apply Rep.hom_ext
  ext
  simp only [Rep.hom_comp, Rep.hom_tensorHom,
    Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.comp_apply,
    Rep.hom_inv_leftUnitor, Representation.Equiv.coe_toIntertwiningMap,
    Representation.TensorProduct.lid_symm_apply]
  rw [Representation.IntertwiningMap.tensor_apply, invariantTrivialHom_hom_apply,
    invariantTrivialHom_hom_apply, invariantTrivialHom_hom_apply, invariantsBilin_apply_coe,
    one_smul, one_smul, one_smul]

/-- **Chain-level core of the degree-`(0,0)` cup** (`cup:tate` (ii)).  Through the
bridge-independent invariants→homology maps `invariantsToHomCochainH0`, the
descended cup `linearYonedaCupHomology D φ 0 0` is the invariants pairing
`invariantsBilin`.  This is the `(-)ᴳ`-model identity feeding the assembly
`tateCupOfDiagonal_degree_zero`; it is `cochainCup_zero_zero_aug` transported to
homology classes via `linearYonedaCupHomology_homologyπ_tmul`. -/
-- Proof length (PORT_STANDARD rule 7, ~54 lines): necessary — the degree-(0,0) chain identity
-- `cochainCup_zero_zero_aug` transported through four cocycle representatives (`hiA`, `hiB`,
-- `hiC`, `hiZC`), each a `congr` of an existing API lemma.  Not circular.
theorem invariantsToHomCochainH0_cup_zero (D : DiagonalApprox k G) {A B C : Rep k G}
    (φ : A ⊗ B ⟶ C) :
    MonoidalCategory.tensorHom (invariantsToHomCochainH0 A) (invariantsToHomCochainH0 B)
        ≫ linearYonedaCupHomology D φ 0 0
      = ModuleCat.ofHom (TensorProduct.lift (invariantsBilin A B C φ))
          ≫ invariantsToHomCochainH0 C := by
  refine ModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_)
  set za := (invariantsToHomCochainCyclesH0 A).hom a with hza
  set zb := (invariantsToHomCochainCyclesH0 B).hom b with hzb
  set c := invariantsBilin A B C φ a b with hc
  -- LHS: descend `cyclesCup` on the two invariant cocycles.
  have hL : (MonoidalCategory.tensorHom (invariantsToHomCochainH0 A)
        (invariantsToHomCochainH0 B) ≫ linearYonedaCupHomology D φ 0 0).hom (a ⊗ₜ[k] b)
      = ((homCochainComplex C).homologyπ (0 + 0)).hom
          ((cyclesCup D φ 0 0).hom (za ⊗ₜ[k] zb)) := by
    rw [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      invariantsToHomCochainH0_eq_homologyπ, invariantsToHomCochainH0_eq_homologyπ,
      ModuleCat.comp_apply, ModuleCat.comp_apply, ← hza, ← hzb,
      linearYonedaCupHomology_homologyπ_tmul]
  -- RHS: `invariantsBilin a b = c`, then the invariant cocycle `zc`.
  have hR : (ModuleCat.ofHom (TensorProduct.lift (invariantsBilin A B C φ))
        ≫ invariantsToHomCochainH0 C).hom (a ⊗ₜ[k] b)
      = (invariantsToHomCochainH0 C).hom c := by
    rw [ModuleCat.comp_apply, ModuleCat.ofHom_apply, TensorProduct.lift.tmul, ← hc]
  -- The two representing cocycles agree.
  have hcyc : (cyclesCup D φ 0 0).hom (za ⊗ₜ[k] zb)
      = (invariantsToHomCochainCyclesH0 C).hom c := by
    refine (ModuleCat.mono_iff_injective ((homCochainComplex C).iCycles (0 + 0))).1
      inferInstance ?_
    -- underlying cochain of the cocycle-level cup
    have hiC : ((homCochainComplex C).iCycles (0 + 0)).hom
          ((cyclesCup D φ 0 0).hom (za ⊗ₜ[k] zb))
        = cochainCup D φ 0 0 (((homCochainComplex A).iCycles 0).hom za)
            (((homCochainComplex B).iCycles 0).hom zb) := by
      have h := congr($(cyclesCup_i D φ 0 0) (za ⊗ₜ[k] zb))
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
        cochainCupMap_tmul] at h
      exact h
    -- the underlying cochains of the invariant cocycles are the augmentation cochains
    have hiA : ((homCochainComplex A).iCycles 0).hom za
        = completeStandardComplex.augmentation k G ≫ invariantTrivialHom A a := by
      have := congr($(invariantsToHomCochainCyclesH0_i A) a)
      simp only [ModuleCat.comp_apply] at this
      exact this
    have hiB : ((homCochainComplex B).iCycles 0).hom zb
        = completeStandardComplex.augmentation k G ≫ invariantTrivialHom B b := by
      have := congr($(invariantsToHomCochainCyclesH0_i B) b)
      simp only [ModuleCat.comp_apply] at this
      exact this
    have hiZC : ((homCochainComplex C).iCycles (0 + 0)).hom
          ((invariantsToHomCochainCyclesH0 C).hom c)
        = completeStandardComplex.augmentation k G ≫ invariantTrivialHom C c := by
      have := congr($(invariantsToHomCochainCyclesH0_i C) c)
      simp only [ModuleCat.comp_apply] at this
      exact this
    rw [hiC, hiA, hiB, cochainCup_zero_zero_aug, hiZC,
      leftUnitor_tensorHom_invariantTrivialHom]
  rw [hL, hR, hcyc, invariantsToHomCochainH0_eq_homologyπ, ModuleCat.comp_apply]
  -- `homologyπ (0 + 0)` vs `homologyπ 0`: the degree `0 + 0` of the descended cup (`Int` numerals).
  rfl

-- blueprint.tex cup:tate (Prop. 2.13)(ii) ("from eq:cup-diag-aug")
/-- **Degree-`(0,0)` normalisation (clause (ii)) of `tateCupOfDiagonal`**
(`cup:tate` (ii)).  In bidegree `(0, 0)` the cup is induced by the invariants
pairing `Aᴳ × Bᴳ → Cᴳ` (`invariantsCup`) through the norm quotients
`Ĥ⁰ = (-)ᴳ/N_G` (the surjections `tateH0ToTateZero`).  This is the augmentation
normalisation `eq:cup-diag-aug`.  This is exactly the shape of
`groupCohomology.IsTateCup.degree_zero` for `F := tateCupOfDiagonal D`. -/
theorem tateCupOfDiagonal_degree_zero (D : DiagonalApprox k G)
    (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    MonoidalCategory.tensorHom (TateCohomology.tateH0ToTateZero A)
        (TateCohomology.tateH0ToTateZero B) ≫ tateCupOfDiagonal D A B C φ 0 0 =
      invariantsCup A B C φ ≫ TateCohomology.tateH0ToTateZero C := by
  -- The degree-`0` comparison bridge = norm-quotient / invariants identification.
  have hbrA := tateH0ToTateZero_comp_tateCohomologyIsoLinearYonedaHomology_zero A
  have hbrB := tateH0ToTateZero_comp_tateCohomologyIsoLinearYonedaHomology_zero B
  have hbrC := tateH0ToTateZero_comp_tateCohomologyIsoLinearYonedaHomology_zero C
  -- Rewrite the target side `(H0Iso C).inv ≫ tateH0ToTateZero C` in the `(-)ᴳ` model.
  have hC' : (groupCohomology.H0Iso C).inv ≫ TateCohomology.tateH0ToTateZero C
      = invariantsToHomCochainH0 C ≫ (tateCohomologyIsoLinearYonedaHomology C 0).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, hbrC, Iso.inv_hom_id_assoc]
  rw [tateCupOfDiagonal, MonoidalCategory.tensorHom_comp_tensorHom_assoc, hbrA, hbrB,
    ← MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    reassoc_of% (invariantsToHomCochainH0_cup_zero D φ), invariantsCup, Category.assoc,
    Category.assoc, hC']
  -- The residual `0 + 0` versus `0` on the target index is definitional.
  rfl

end groupCohomology
