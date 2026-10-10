/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation

public import CFT.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Part 9: plain-coefficient chain-level term of the degree-`(≤ -2)` deflation

This module builds the **plain-coefficient** chain-level analogue of
`ClassFieldTheory.restrictedDeflationChainsTerm`
(`RestrictedDeflationNeg.lean`), needed by the deflation term-continuity
deliverable (blueprint.tex 7268–7302, `\label{cf:universal-norms-lc}`).

For a finite group `G`, a discrete `G`-module `A : Rep k G`, and a finite normal
subgroup `U ⊆ G`, the deflation on homology `deflationHomology A U n`
(`Deflation.lean:403`) is, by `deflationHomology_eq_map`, a single
`groupHomology.map (mk' U) (deflCoeff A U) n`, i.e. `homologyMap` of the ONE chain
map `chainsMap (mk' U) (deflCoeff A U)` on `inhomogeneousChains`.

The degree-`(≤ -2)` clause of the deflation on Tate cohomology
(`deflationTateNeg = deflation … i` for `i ≤ -2`, `Deflation.lean:453/1527`) is
`deflationHomology` transported across the homology-duality iso
`tateNegIsoHomology` (`Ĥⁱ ≅ Hₙ`, `n = -i-1 ≥ 1`).  So the underlying ShortComplex
chain map term `γ.τ₂` at chain level is exactly the degree-`n` term of that chain
map: `(chainsMap (mk' U) (deflCoeff A U)).f n`, sending
`Finsupp.single x a ↦ Finsupp.single (mk' U ∘ x) ((deflCoeff A U).hom a)`
(`groupHomology.chainsMap_f_single`).

## Main definitions

* `ClassFieldTheory.deflationChainsTerm A U n` — the degree-`n` term of the
  deflation chain map `chainsMap (mk' U) (deflCoeff A U)`.

* `ClassFieldTheory.deflationHomology_mkQ` — the induced-homology `mkQ`
  identity pinning `deflationChainsTerm` to `deflationHomology` on the concrete
  `Zₙ/Bₙ` homology models, so downstream continuity work
  (`class-formations-6-5-5-5-2-2-2-3`) can rewrite its continuity goal against
  the concrete term map.

## Reuse

`deflCoeff` / `deflationHomology` / `deflationHomology_eq_map` come from
`Deflation.lean`.  The `Zₙ/Bₙ` short-complex homology bookkeeping mirrors the
restricted analogue in `RestrictedDeflationNeg.lean`; the concrete `Zₙ/Bₙ` description of
`homologyMap` is the shared `ShortComplex.moduleCatHomologyIso_hom_homologyMap_mkQ`
(`CFT/Algebra/Homology/ShortComplex/ModuleCat.lean`).
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G] (A : Rep k G)
  (U : Subgroup G) [U.Normal] [Finite U]

/-- **Chain-level degree-`n` term of the plain-coefficient deflation.**  By
`deflationHomology_eq_map`, `deflationHomology A U n` is
`groupHomology.map (mk' U) (deflCoeff A U) n
  = HomologicalComplex.homologyMap (chainsMap (mk' U) (deflCoeff A U)) n`,
i.e. `homologyMap` of ONE chain map on `inhomogeneousChains`.  This is that chain
map's degree-`n` term
`(chainsMap (mk' U) (deflCoeff A U)).f n :
  (inhomogeneousChains A).X n ⟶ (inhomogeneousChains (Rep.quotientToInvariants A U)).X n`,
sending `single x a ↦ single (mk' U ∘ x) ((deflCoeff A U).hom a)`.

Plain-coefficient analogue of
`ClassFieldTheory.restrictedDeflationChainsTerm`. -/
-- blueprint.tex profinite-cohom:deflation (clause (i)); cf:universal-norms-lc (7268–7302)
noncomputable def deflationChainsTerm (n : ℕ) :
    (groupHomology.inhomogeneousChains A).X n ⟶
      (groupHomology.inhomogeneousChains (Rep.quotientToInvariants A U)).X n :=
  (groupHomology.chainsMap (QuotientGroup.mk' U) (deflCoeff A U)).f n

-- Transparent wrapper (the degree-`n` term of one `groupHomology.chainsMap`):
-- tagged so proofs need no defeq marker to see through it (port standard rule 2).
attribute [implicit_reducible] deflationChainsTerm

omit [Finite G] in
/-- `deflationChainsTerm` on a basis element `single x a`. -/
-- blueprint.tex profinite-cohom:deflation-chain (reindex along `mk' U` + `deflCoeff`)
lemma deflationChainsTerm_single (n : ℕ) (x : Fin n → G) (a : A) :
    (deflationChainsTerm A U n).hom (Finsupp.single x a)
      = Finsupp.single (QuotientGroup.mk' U ∘ x) ((deflCoeff A U).hom a) :=
  groupHomology.chainsMap_f_single _ _ n x a

/-- Local name of the shared `ShortComplex.moduleCatHomologyIso_hom_homologyMap_mkQ`
(`CFT/Algebra/Homology/ShortComplex/ModuleCat.lean`), which replaced this
module's own proof; kept so that the module's declarations are unchanged. -/
private lemma moduleCatHomologyIso_hom_homologyMap_mkQ'
    {S S' : ShortComplex (ModuleCat k)} [S.HasHomology] [S'.HasHomology]
    (γ : S ⟶ S') (z : LinearMap.ker S.g.hom)
    (hz : γ.τ₂.hom z.val ∈ LinearMap.ker S'.g.hom) :
    S'.moduleCatHomologyIso.hom.hom
        ((ShortComplex.homologyMap γ).hom
          (S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom) :=
  ShortComplex.moduleCatHomologyIso_hom_homologyMap_mkQ γ z hz

-- `[Finite G]` is auto-included from the section `variable`s and is not used by this
-- statement; it is kept because the statement is the ported one (port standard rule 5).
set_option linter.unusedSectionVars false in
/-- **Induced-homology `mkQ` identity pinning `deflationChainsTerm` to
`deflationHomology`.**  On the concrete `Zₙ/Bₙ` homology models
`((inhomogeneousChains ·).sc n).moduleCatHomologyIso`, transporting a chains
cocycle class `mk z` back through the source model's `moduleCatHomologyIso.inv`,
applying `deflationHomology A U n`, and re-identifying with the target model
yields the class of `deflationChainsTerm A U n z`.

Proof: `deflationHomology` folds to
`groupHomology.map (mk' U) (deflCoeff A U) n
  = HomologicalComplex.homologyMap (chainsMap (mk' U) (deflCoeff A U)) n`
(`deflationHomology_eq_map`), which on the `.sc n` model is `ShortComplex.homologyMap`
of `(shortComplexFunctor _ _ n).map (chainsMap (mk' U) (deflCoeff A U))`, whose
`τ₂` is `deflationChainsTerm A U n`; so the single-`γ` helper
`ShortComplex.moduleCatHomologyIso_hom_homologyMap_mkQ` applies directly.

Plain-coefficient analogue of
`ClassFieldTheory.restrictedDeflationHomologyLE_mkQ`. -/
-- blueprint.tex profinite-cohom:deflation (clause (i)); cf:universal-norms-lc (7268–7302)
lemma deflationHomology_mkQ (n : ℕ)
    (z : LinearMap.ker ((groupHomology.inhomogeneousChains A).sc n).g.hom)
    (hz : (deflationChainsTerm A U n).hom z.val ∈
        LinearMap.ker ((groupHomology.inhomogeneousChains
          (Rep.quotientToInvariants A U)).sc n).g.hom) :
    ((groupHomology.inhomogeneousChains
          (Rep.quotientToInvariants A U)).sc n).moduleCatHomologyIso.hom.hom
        ((deflationHomology A U n).hom
          (((groupHomology.inhomogeneousChains A).sc n).moduleCatHomologyIso.inv.hom
            (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk
          (⟨(deflationChainsTerm A U n).hom z.val, hz⟩ :
            LinearMap.ker
              ((groupHomology.inhomogeneousChains (Rep.quotientToInvariants A U)).sc n).g.hom) := by
  rw [deflationHomology_eq_map]
  exact ShortComplex.moduleCatHomologyIso_hom_homologyMap_mkQ
    ((HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.down ℕ) n).map
      (groupHomology.chainsMap (QuotientGroup.mk' U) (deflCoeff A U))) z hz

end ClassFieldTheory
