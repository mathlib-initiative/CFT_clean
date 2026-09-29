/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.Deflation

/-!
# Part 9: plain-coefficient chain-level term of the degree-`(≤ -2)` deflation

This module builds the **plain-coefficient** chain-level analogue of
`CFT.ClassFormations.restrictedDeflationChainsTerm`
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

* `CFT.ClassFormations.deflationChainsTerm A U n` — the degree-`n` term of the
  deflation chain map `chainsMap (mk' U) (deflCoeff A U)`.

* `CFT.ClassFormations.deflationHomology_mkQ` — the induced-homology `mkQ`
  identity pinning `deflationChainsTerm` to `deflationHomology` on the concrete
  `Zₙ/Bₙ` homology models, so downstream continuity work
  (`class-formations-6-5-5-5-2-2-2-3`) can rewrite its continuity goal against
  the concrete term map.

## Reuse

`deflCoeff` / `deflationHomology` / `deflationHomology_eq_map` come from
`Deflation.lean`.  The `Zₙ/Bₙ` short-complex homology bookkeeping mirrors the
restricted analogue in `RestrictedDeflationNeg.lean`; the private helper
`moduleCatHomologyIso_hom_homologyMap_mkQ` of `WholeLayerCompact.lean` is
re-derived locally (that file is downstream), exactly as
`RestrictedDeflationNeg.lean` does.
-/

open CategoryTheory Representation CFT.ProfiniteCohomology CFT.Foundations

namespace CFT.ClassFormations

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
`CFT.ClassFormations.restrictedDeflationChainsTerm`. -/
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

-- BUMP: A.1 — the `↥(S.g.hom).ker ≡ ↑S.moduleCatLeftHomologyData.K` carrier seam is baked into
-- the statement, so the `rw`s on `moduleCatCyclesIso_inv_iCycles_apply`/`_inv_π` only unify at
-- `default` transparency (BUMP.md A.1, translation 5).
set_option backward.isDefEq.respectTransparency.types false in
/-- **The concrete `Zₙ/Bₙ` description of `ShortComplex.homologyMap`** for a
morphism `γ` of module short complexes.  Local re-derivation of the private
helper `moduleCatHomologyIso_hom_homologyMap_mkQ` of `WholeLayerCompact.lean`
(that file is downstream), mirroring the copy in `RestrictedDeflationNeg.lean`.
Transporting a cocycle class `mk z` back through `moduleCatHomologyIso.inv`,
applying `homologyMap γ`, and re-identifying with the concrete model of `S'` via
`moduleCatHomologyIso.hom` yields the class of the term map `γ.τ₂` on cocycles. -/
private lemma moduleCatHomologyIso_hom_homologyMap_mkQ'
    {S S' : ShortComplex (ModuleCat k)} [S.HasHomology] [S'.HasHomology]
    (γ : S ⟶ S') (z : LinearMap.ker S.g.hom)
    (hz : γ.τ₂.hom z.val ∈ LinearMap.ker S'.g.hom) :
    S'.moduleCatHomologyIso.hom.hom
        ((ShortComplex.homologyMap γ).hom
          (S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom) := by
  have hcyceq : (ShortComplex.cyclesMap γ).hom (S.moduleCatCyclesIso.inv.hom z)
      = S'.moduleCatCyclesIso.inv.hom (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom) := by
    apply (ModuleCat.mono_iff_injective S'.iCycles).1 inferInstance
    rw [← ModuleCat.comp_apply, ShortComplex.cyclesMap_i, ModuleCat.comp_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
    rfl
  have hBrel : S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk z)
      = S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom z) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ShortComplex.moduleCatCyclesIso_inv_π, ModuleCat.hom_comp, LinearMap.comp_apply]
    rfl
  have hnat : (ShortComplex.homologyMap γ).hom
        (S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom z))
      = S'.homologyπ.hom ((ShortComplex.cyclesMap γ).hom (S.moduleCatCyclesIso.inv.hom z)) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ShortComplex.homologyπ_naturality,
      ModuleCat.hom_comp, LinearMap.comp_apply]
  have hDrel : S'.homologyπ.hom
        (S'.moduleCatCyclesIso.inv.hom (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom))
      = S'.moduleCatHomologyIso.inv.hom
          (Submodule.Quotient.mk (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom)) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ShortComplex.moduleCatCyclesIso_inv_π, ModuleCat.hom_comp, LinearMap.comp_apply]
    rfl
  rw [hBrel, hnat, hcyceq, hDrel, ← ModuleCat.comp_apply, Iso.inv_hom_id,
    ModuleCat.id_apply]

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
`moduleCatHomologyIso_hom_homologyMap_mkQ'` applies directly.

Plain-coefficient analogue of
`CFT.ClassFormations.restrictedDeflationHomologyLE_mkQ`. -/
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
  exact moduleCatHomologyIso_hom_homologyMap_mkQ'
    ((HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.down ℕ) n).map
      (groupHomology.chainsMap (QuotientGroup.mk' U) (deflCoeff A U))) z hz

end CFT.ClassFormations
