/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityNonposPrimary

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityRows

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimaryRows

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.DualExactRow

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESFiveLemmaPackage

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteTopologyLC

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESMapContinuityLC

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.HomRepProfiniteTopologyLC


/-!
# The exact-row lemmas of the `i ≤ 0` `p`-primary five-lemma ladder (`dual-5-1-3-2`)

Task `dual-5-1-3-2`.  The `i ≤ 0`, `p`-primary analogue of the exact-row lemmas of
`GeneralBijectivityRows` (`dual-4-4-rows`, non-primary `i ≤ 0`) and mirror of the
pos `p`-primary rows `GeneralBijectivityPosPrimaryRows` (`dual-5-2-2-2`).  Building
on the extracted ladder maps (`CFT/Duality/GeneralBijectivityNonposPrimary.lean`,
task `dual-5-1-3-1`), we prove the `Function.Exact` facts consumed as
`FiveLemmaLadder` row fields by the `dual-5-1-3-5` assembly.

## The two rows

* **Lower row** `exactL₂/₃/₄NonposPrimary` — the `ℚ/ℤ`-dual of the `p`-primary
  (discrete `AddCommGroup.primaryComponent`) restriction of the A-side positive
  Tate LES of the presentation `0 → R → F → A → 0` (`foundations:les`, target
  degrees `2-i ≥ 2`, `3-i ≥ 3` DISCRETE).  **LANDED here.**  Route: apply
  `exact_primaryComponentMap` to the A-side positive Tate LES `Function.Exact`
  facts (`aSidePositiveTateLES_functionExact_rows`), then dualise with the general
  discrete Pontryagin-dual exactness `compLeftQModZd_exact_disc` (built here from
  `characterModule_dual_exact`).  The connecting-rung sign `(-1)^{|i-1|+1}` is
  peeled by `exact_zsmul_left`/`exact_zsmul_right`; the `(2-i)+1 = 3-i` degree cast
  is reconciled through the `p`-primary degree cast `ppCast`
  (`GeneralBijectivityPosPrimaryRows.lean`) and the dual degree cast `pdCast`.

* **Upper row** `exactU₂/₃/₄NonposPrimary` — the `p`-Sylow-comap restriction of the
  level-compact Tate LES `cf:tate-les-lc` of the dual SES
  `0 → Hom(A,C) → Hom(F,C) → Hom(R,C) → 0` (source degrees `i-1 ≤ -1`, `i ≤ 0`
  COMPACT profinite).  Deferred to the proof child `dual-5-1-3-2-1`: the analytic
  content is the exactness of the compact-profinite `p`-Sylow functor along the
  incarnations `eSrc`, mirror of `PSylowANegExactRow`/`exact_pSylowMap`.

Blueprint `dual:abstract`(ii) / `dual:ii-content` Step 3 (the five-lemma ladder
rows, `i ≤ 0`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## The general discrete Pontryagin (`ℚ/ℤ`) dual exactness

The lower row lives over the *discrete* `p`-primary components
`AddCommGroup.primaryComponent (TateDisc M n) p` (`n = 2-i, 3-i ≥ 2`), whose
topological `ℚ/ℤ`-dual `- →ₜ+ QModZd` coincides with the algebraic character module
(continuity is automatic on a discrete group).  So — unlike the *compact* pos
`p`-primary lower row (`compLeftQModZd_exact`, `PSylowDualExactRow.lean`, which
needs Pontryagin duality of compact groups) — the discrete dual exactness is the
algebraic `characterModule_dual_exact`, transported across the general
discrete-group codomain bridge `dCharEquiv`. -/

section DiscreteDual

/-- **Continuous `ℚ/ℤ`-character ↔ algebraic character module**, general discrete
version of `ctsHomCharacterEquiv` (`CodomainDualBridge.lean`).  For a discrete
`AddCommGroup` `X`, a continuous character `X →ₜ+ QModZd` is the same data as an
algebraic character-module element `CharacterModule X = X →+ ℚ/ℤ` (continuity is
automatic; `QModZd = AddCircle (1:ℚ)` definitionally). -/
-- blueprint.tex dual:abstract (ii) Step 3 (discrete continuous = algebraic ℚ/ℤ-dual)
noncomputable def dCharEquiv (X : Type*) [AddCommGroup X] [TopologicalSpace X]
    [DiscreteTopology X] :
    (X →ₜ+ QModZd) ≃+ CharacterModule X where
  toFun φ := QModZd.equiv.toAddMonoidHom.comp φ.toAddMonoidHom
  invFun c := ⟨QModZd.ofHom c, continuous_of_discreteTopology⟩
  left_inv φ := by apply ContinuousAddMonoidHom.ext; intro x; rfl
  right_inv c := by ext x; rfl
  map_add' φ ψ := by ext x; rfl

/-- **Value of `dCharEquiv`**: the algebraic character of a continuous character `φ`
is `φ` read in `ℚ/ℤ`.  Definitional; consumer API for `dCharEquiv`. -/
theorem dCharEquiv_apply {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [DiscreteTopology X] (φ : X →ₜ+ QModZd) (x : X) :
    dCharEquiv X φ x = QModZd.equiv (φ x) := rfl

/-- **Value of `dCharEquiv.symm`**: the continuous character of an algebraic character
`c` is `QModZd.ofHom c`.  Definitional; consumer API for `dCharEquiv`. -/
theorem dCharEquiv_symm_apply {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [DiscreteTopology X] (c : CharacterModule X) (x : X) :
    (dCharEquiv X).symm c x = QModZd.ofHom c x := rfl

/-- **`dCharEquiv` intertwines the two duals**: precomposition with a (discrete,
hence continuous) `g : Y →+ Z` on continuous characters corresponds, under
`dCharEquiv`, to the algebraic character-module dual of `g`.  Definitional; the
consumer API for `dCharEquiv`. -/
theorem dCharEquiv_symm_comp {Y Z : Type} [AddCommGroup Y] [TopologicalSpace Y]
    [DiscreteTopology Y] [AddCommGroup Z] [TopologicalSpace Z] [DiscreteTopology Z]
    (g : Y →+ Z) :
    (ContinuousAddMonoidHom.compLeft QModZd
        ⟨g, continuous_of_discreteTopology⟩).toAddMonoidHom.comp
      (dCharEquiv Z).symm.toAddMonoidHom
      = (dCharEquiv Y).symm.toAddMonoidHom.comp
          (CharacterModule.dual g.toIntLinearMap).toAddMonoidHom := rfl

/-- **Discrete Pontryagin (`ℚ/ℤ`) dual exactness.**  A `Function.Exact` pair of
additive maps `f, g` of discrete abelian groups is sent by the topological
`ℚ/ℤ`-dual `compLeft QModZd (-)` to a `Function.Exact` pair in reverse order.
Transports `characterModule_dual_exact` across the discrete codomain bridge
`dCharEquiv`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (discrete ℚ/ℤ-dual of exact pair is exact)
theorem compLeftQModZd_exact_disc {X Y Z : Type}
    [AddCommGroup X] [TopologicalSpace X] [DiscreteTopology X]
    [AddCommGroup Y] [TopologicalSpace Y] [DiscreteTopology Y]
    [AddCommGroup Z] [TopologicalSpace Z] [DiscreteTopology Z]
    (f : X →+ Y) (g : Y →+ Z) (h : Function.Exact f g) :
    Function.Exact
      (ContinuousAddMonoidHom.compLeft QModZd
        ⟨g, continuous_of_discreteTopology⟩).toAddMonoidHom
      (ContinuousAddMonoidHom.compLeft QModZd
        ⟨f, continuous_of_discreteTopology⟩).toAddMonoidHom := by
  have hCM : Function.Exact
      (CharacterModule.dual g.toIntLinearMap).toAddMonoidHom
      (CharacterModule.dual f.toIntLinearMap).toAddMonoidHom :=
    ContinuousCohomology.characterModule_dual_exact
      (f := f.toIntLinearMap) (g := g.toIntLinearMap) h
  exact (Function.Exact.iff_of_ladder_addEquiv
    (dCharEquiv Z).symm (dCharEquiv Y).symm (dCharEquiv X).symm
    (dCharEquiv_symm_comp g) (dCharEquiv_symm_comp f)).mpr hCM

end DiscreteDual

/-! ## The dual degree cast on `p`-primary discrete-torsion dual objects -/

section PrimaryDualCast

/-- **The additive degree-cast bijection** on the `p`-primary discrete-torsion dual
objects `(↥(primaryComponent (TateDisc M m) p) →ₜ+ QModZd) ≃+
(↥(primaryComponent (TateDisc M n) p) →ₜ+ QModZd)` from a degree equality `m = n`.
The `p`-primary analog of `tdCast` (`GeneralBijectivityRows`). -/
noncomputable def pdCast (M : Rep ℤ G) (p : ℕ) {m n : ℤ} (h : m = n) :
    (↥(AddCommGroup.primaryComponent (TateDisc M m) p) →ₜ+ QModZd) ≃+
      (↥(AddCommGroup.primaryComponent (TateDisc M n) p) →ₜ+ QModZd) := by
  subst h; exact AddEquiv.refl _

omit [TotallyDisconnectedSpace G] in
/-- `pdCast` at a reflexivity proof is the identity (definitional; the consumer API
for `pdCast`). -/
@[simp]
theorem pdCast_rfl (M : Rep ℤ G) (p : ℕ) (m : ℤ) :
    pdCast M p (rfl : m = m) = AddEquiv.refl _ := rfl

omit [TotallyDisconnectedSpace G] in
/-- `pdCast` at a reflexivity proof acts as the identity (definitional). -/
@[simp]
theorem pdCast_rfl_apply (M : Rep ℤ G) (p : ℕ) (m : ℤ)
    (χ : ↥(AddCommGroup.primaryComponent (TateDisc M m) p) →ₜ+ QModZd) :
    pdCast M p (rfl : m = m) χ = χ := rfl

omit [TotallyDisconnectedSpace G] in
/-- **Naturality of `pdCast` along the `ρ`-rung lower map** (`p`-primary analog of
`ladderMapGrho_tdCast_natural`).  A degree equality `m = n` intertwines the
`ρ`-dual lower maps at the two degrees through the degree casts `pdCast`. -/
theorem pdCast_ladderMapGrho_natural {R F : Rep ℤ G} (ρ : R ⟶ F) (p : ℕ)
    {m n : ℤ} (h : m = n) :
    (ladderMapGrhoNonposPrimary ρ n p).comp (pdCast F p h).toAddMonoidHom
      = (pdCast R p h).toAddMonoidHom.comp (ladderMapGrhoNonposPrimary ρ m p) := by
  subst h
  ext χ
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.coe_toAddMonoidHom, pdCast_rfl_apply, pdCast_rfl_apply]

omit [TotallyDisconnectedSpace G] in
/-- **`pdCast` absorbs the `eqToHom` degree cast inside `ladderMapG2NonposPrimary`**
(`p`-primary analog of `tateDual_comp_eqToHom`).  Precomposing the `ℚ/ℤ`-dual of
the cast connecting map with `pdCast` recovers the uncast connecting dual. -/
theorem compLeftQModZd_primaryDual_eqToHom {M M' : Rep ℤ G} {j j' j'' : ℤ}
    (φ : tateProfinite M j ⟶ tateProfinite M' j') (p : ℕ) (h : j' = j'')
    (hc : tateProfinite M' j' = tateProfinite M' j'') :
    (ContinuousAddMonoidHom.compLeft QModZd
        ⟨primaryComponentMap
          (show TateDisc M j →+ TateDisc M' j'' from (φ ≫ eqToHom hc).hom.toAddMonoidHom) p,
          continuous_of_discreteTopology⟩).toAddMonoidHom.comp (pdCast M' p h).toAddMonoidHom
      = (ContinuousAddMonoidHom.compLeft QModZd
          ⟨primaryComponentMap
            (show TateDisc M j →+ TateDisc M' j' from φ.hom.toAddMonoidHom) p,
            continuous_of_discreteTopology⟩).toAddMonoidHom := by
  subst h
  rw [pdCast_rfl, AddEquiv.toAddMonoidHom_eq_coe, AddEquiv.toAddMonoidHom_refl,
    AddMonoidHom.comp_id, eqToHom_refl, Category.comp_id]

end PrimaryDualCast

/-! ## Lower-row exactness (`ℚ/ℤ`-dual of the A-side `p`-primary positive Tate LES) -/

namespace ThetaResolutionVerticalsNonposPrimary

variable {C : Rep ℤ G} {fmC : FormationModule C} {hCd : IsDiscrete C}
  {p : ℕ} {i : ℤ} {hi : i ≤ 0} {A F R : Rep ℤ G} [Module.Finite ℤ A]
  [Module.Finite ℤ F] [Module.Free ℤ F] [Module.Finite ℤ R] [Module.Free ℤ R]
  (V : ThetaResolutionVerticalsNonposPrimary C fmC hCd p i hi A F R)

/-- **`exactL₄NonposPrimary`** (`dual:abstract`(ii) Step 3, dual node
`D(F,2-i)(p)`): `Function.Exact g₃ g₄`, exactness at the `D(F)`-node of the
`ℚ/ℤ`-dual lower row at degree `2-i`.  Purely functorial (only the `π`- and
`ρ`-duals; no connecting rung, no degree cast).  The underlying exactness is the
`p`-primary restriction (`exact_primaryComponentMap`) of the A-side positive
Tate LES exactness at `F` (`aSidePositiveTateLES_functionExact_rows`, `n = 2-i`),
dualised by `compLeftQModZd_exact_disc`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (lower row, dual node D(F,2-i)(p))
theorem exactL₄NonposPrimary (hp : p.Prime) :
    Function.Exact
      (ladderMapGpiNonposPrimary V.π (2 - i) p)
      (ladderMapGrhoNonposPrimary V.ρ (2 - i) p) := by
  obtain ⟨δ, _hagree, hF, _hA, _hR⟩ :=
    aSidePositiveTateLES_functionExact_rows A F R V.ρ V.π V.hρπ V.hSE V.hRd V.hFd V.hAd
  have hex := hF (2 - i) (by omega)
  have hpc := exact_primaryComponentMap
    (isTorsion_tateProfinite_general R (show (1 : ℤ) ≤ 2 - i by omega)) hp
    (tateProfiniteMap R F V.ρ (2 - i)).hom.toAddMonoidHom
    (tateProfiniteMap F A V.π (2 - i)).hom.toAddMonoidHom hex
  rw [ladderMapGrhoNonposPrimary, ladderMapGpiNonposPrimary]
  exact compLeftQModZd_exact_disc
      (primaryComponentMap
        (show TateDisc R (2 - i) →+ TateDisc F (2 - i) from
          (tateProfiniteMap R F V.ρ (2 - i)).hom.toAddMonoidHom) p)
      (primaryComponentMap
        (show TateDisc F (2 - i) →+ TateDisc A (2 - i) from
          (tateProfiniteMap F A V.π (2 - i)).hom.toAddMonoidHom) p)
      hpc

/-- **`exactL₃NonposPrimary`** (`dual:abstract`(ii) Step 3, dual node
`D(A,2-i)(p)`): `Function.Exact g₂ g₃`, exactness at the `D(A)`-node of the
`ℚ/ℤ`-dual lower row.  The connecting rung `g₂ = ladderMapG2NonposPrimary` carries
the connecting-rung sign `(-1)^{|i-1|+1}` (peeled by `exact_zsmul_left`) and the
`(2-i)+1 = 2-(i-1)` degree cast on its `R`-domain (reconciled through the
`p`-primary degree cast `ppCast`, which does not affect exactness at the
`D(A,2-i)` node).  The underlying exactness is the `p`-primary restriction
(`exact_primaryComponentMap`) of the A-side positive Tate LES exactness at `A`
(`aSidePositiveTateLES_functionExact_rows`, `n = 2-i`), dualised by
`compLeftQModZd_exact_disc`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (lower row, dual node D(A,2-i)(p))
theorem exactL₃NonposPrimary (hp : p.Prime) :
    Function.Exact
      (ladderMapG2NonposPrimary (ShortComplex.mk V.ρ V.π V.hρπ) V.hSE
        V.hRd V.hFd V.hAd p i hi)
      (ladderMapGpiNonposPrimary V.π (2 - i) p) := by
  obtain ⟨δ, hagree, _hF, hA, _hR⟩ :=
    aSidePositiveTateLES_functionExact_rows A F R V.ρ V.π V.hρπ V.hSE V.hRd V.hFd V.hAd
  set δ0 := tateProfiniteδPosDisc (ShortComplex.mk V.ρ V.π V.hρπ) V.hSE V.hRd V.hFd V.hAd
    (2 - i) (show (1 : ℤ) ≤ 2 - i by omega) with hδ0
  have hdeg : (2 - i) + 1 = 2 - (i - 1) := by ring
  have hc : tateProfinite R ((2 - i) + 1) = tateProfinite R (2 - (i - 1)) := by rw [hdeg]
  have hex : Function.Exact (tateProfiniteMap F A V.π (2 - i)) (δ (2 - i) (by omega)) :=
    hA (2 - i) (by omega)
  rw [hagree (2 - i) (by omega)] at hex
  have hpc := exact_primaryComponentMap
    (isTorsion_tateProfinite_general F (show (1 : ℤ) ≤ 2 - i by omega)) hp
    (tateProfiniteMap F A V.π (2 - i)).hom.toAddMonoidHom δ0.hom.toAddMonoidHom hex
  -- Reconcile `pcm (δ0 ≫ eqToHom)` with `ppCast ∘ pcm δ0`.
  have key : primaryComponentMap ((δ0 ≫ eqToHom hc).hom.toAddMonoidHom) p
      = (ppCast R p hdeg).toAddMonoidHom.comp (primaryComponentMap δ0.hom.toAddMonoidHom p) := by
    have hcomp : (δ0 ≫ eqToHom hc).hom.toAddMonoidHom
        = ((eqToHom hc).hom.toAddMonoidHom).comp δ0.hom.toAddMonoidHom := by ext x; rfl
    rw [hcomp, primaryComponentMap_comp, primaryComponentMap_eqToHom_eq_ppCast hdeg hc]
  have hpc' : Function.Exact
      ⇑(primaryComponentMap (tateProfiniteMap F A V.π (2 - i)).hom.toAddMonoidHom p)
      ⇑(primaryComponentMap ((δ0 ≫ eqToHom hc).hom.toAddMonoidHom) p) := by
    rw [key]
    exact hpc.comp_injective (g' := (ppCast R p hdeg).toAddMonoidHom)
      (ppCast R p hdeg).injective (by simp)
  have hdual := compLeftQModZd_exact_disc
    (primaryComponentMap
      (show TateDisc F (2 - i) →+ TateDisc A (2 - i) from
        (tateProfiniteMap F A V.π (2 - i)).hom.toAddMonoidHom) p)
    (primaryComponentMap
      (show TateDisc A (2 - i) →+ TateDisc R (2 - (i - 1)) from
        (δ0 ≫ eqToHom hc).hom.toAddMonoidHom) p)
    hpc'
  rw [ladderMapG2NonposPrimary, ladderMapGpiNonposPrimary]
  refine exact_zsmul_left ((isUnit_one.neg).pow _) ?_
  exact hdual

set_option backward.isDefEq.respectTransparency false in
/-- **`exactL₂NonposPrimary`** (`dual:abstract`(ii) Step 3, dual node
`D(R,3-i)(p)`): `Function.Exact g₁ g₂`, exactness at the `D(R)`-node of the
`ℚ/ℤ`-dual lower row.  The connecting rung `g₂ = ladderMapG2NonposPrimary` carries
the sign `(-1)^{|i-1|+1}` (peeled by `exact_zsmul_right`) and the
`(2-i)+1 = 2-(i-1)` degree cast; both the `ρ`-rung `g₁` and the connecting rung
are reconciled against the underlying exactness (at raised degree `(2-i)+1`)
through the degree casts `pdCast` via `Function.Exact.iff_of_ladder_addEquiv`.
The underlying exactness is the `p`-primary restriction
(`exact_primaryComponentMap`) of the A-side positive Tate LES exactness at
`R^{(2-i)+1}` (`aSidePositiveTateLES_functionExact_rows`, `n = 2-i`), dualised by
`compLeftQModZd_exact_disc`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (lower row, dual node D(R,3-i)(p))
theorem exactL₂NonposPrimary (hp : p.Prime) :
    Function.Exact
      (ladderMapGrhoNonposPrimary V.ρ (2 - (i - 1)) p)
      (ladderMapG2NonposPrimary (ShortComplex.mk V.ρ V.π V.hρπ) V.hSE
        V.hRd V.hFd V.hAd p i hi) := by
  obtain ⟨δ, hagree, _hF, _hA, hR⟩ :=
    aSidePositiveTateLES_functionExact_rows A F R V.ρ V.π V.hρπ V.hSE V.hRd V.hFd V.hAd
  set δ0 := tateProfiniteδPosDisc (ShortComplex.mk V.ρ V.π V.hρπ) V.hSE V.hRd V.hFd V.hAd
    (2 - i) (show (1 : ℤ) ≤ 2 - i by omega) with hδ0
  have hdeg : (2 - i) + 1 = 2 - (i - 1) := by ring
  have hc : tateProfinite R ((2 - i) + 1) = tateProfinite R (2 - (i - 1)) := by rw [hdeg]
  have hex : Function.Exact (δ (2 - i) (by omega))
      (tateProfiniteMap R F V.ρ ((2 - i) + 1)) := hR (2 - i) (by omega)
  rw [hagree (2 - i) (by omega)] at hex
  have hpc := exact_primaryComponentMap
    (isTorsion_tateProfinite_general A (show (1 : ℤ) ≤ 2 - i by omega)) hp
    δ0.hom.toAddMonoidHom (tateProfiniteMap R F V.ρ ((2 - i) + 1)).hom.toAddMonoidHom hex
  have hdual := compLeftQModZd_exact_disc
    (primaryComponentMap
      (show TateDisc A (2 - i) →+ TateDisc R ((2 - i) + 1) from δ0.hom.toAddMonoidHom) p)
    (primaryComponentMap
      (show TateDisc R ((2 - i) + 1) →+ TateDisc F ((2 - i) + 1) from
        (tateProfiniteMap R F V.ρ ((2 - i) + 1)).hom.toAddMonoidHom) p)
    hpc
  rw [ladderMapG2NonposPrimary]
  refine exact_zsmul_right ((isUnit_one.neg).pow _) ?_
  refine (Function.Exact.iff_of_ladder_addEquiv
    (pdCast F p hdeg) (pdCast R p hdeg) (AddEquiv.refl _) ?_ ?_).mpr hdual
  · exact pdCast_ladderMapGrho_natural V.ρ p hdeg
  · simpa using compLeftQModZd_primaryDual_eqToHom δ0 p hdeg hc

end ThetaResolutionVerticalsNonposPrimary

/-! ## Upper-row exactness (`p`-Sylow-comap of the level-compact Tate LES) -/

section Upper

variable {C : Rep ℤ G}

/-- **Commutativity of the source profinite incarnation `Ĥⁱ_prof(Hom(A,C))`**
(`i ≤ 0`).  Mirror of `tateProfiniteProfiniteGrpCommGroup`: the profinite group
`homRepProfiniteGrp A C hlc i hi` is the cofiltered limit of the finite abelian
layers `Ĥⁱ(G/U,Hom(A,C)^U)`, so its group law is commutative; we read this off any
`AddEquiv` (`homRep_addEquiv_profiniteGrp`) onto the abelian `tateProfinite`. -/
-- blueprint.tex dual:topological-pairing (a) (`Ĥⁱ_prof(Hom(A,C))` (i≤0) is abelian)
noncomputable instance homRepProfiniteGrpCommGroup
    (A C : Rep ℤ G) [Module.Finite ℤ A] (hlc : IsLevelCompact (homRep A C))
    (i : ℤ) (hi : i ≤ 0) :
    CommGroup ↥(homRepProfiniteGrp A C hlc i hi) :=
  { (inferInstance : Group _) with
    mul_comm := fun x y => by
      obtain ⟨e⟩ := homRep_addEquiv_profiniteGrp A C hlc i hi
      apply Additive.ofMul.injective
      apply e.injective
      change e (Additive.ofMul x + Additive.ofMul y) = e (Additive.ofMul y + Additive.ofMul x)
      rw [map_add, map_add, add_comm] }

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **The `p`-Sylow-comap restriction of a `Function.Exact` pair of level-compact
Tate maps is `Function.Exact`** (`dual:abstract`(ii) Step 3, upper-row analytic
core).  Given two additive maps `φ, ψ` of the compact profinite source Tate groups
`tateProfinite (homRep -,C) -` that are `Function.Exact` and whose incarnation
composite `eN⁻¹ ∘ φ ∘ eM` is continuous on the compact profinite incarnations, the
`p`-Sylow-comap restrictions `sylowComapUpperRestrict … φ`,
`sylowComapUpperRestrict … ψ` are again `Function.Exact`.

Mirror of `exact_pSylowComapCtsMap_at_F`/`_at_A` (`PSylowANegExactRow.lean`): the
exactness of the incarnation composites is transported from `hex` through the
`eM/eN/eP` ladder, then run through the exact profinite `p`-Sylow functor
`exact_pSylowMap` (needs continuity on compact profinite groups), and finally
transported back onto the `p`-Sylow comap subgroups by
`comap_abelianProfinitePSylow_addEquiv` and `iff_of_ladder_addEquiv`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (p-Sylow-comap of exact level-compact Tate pair)
theorem exact_sylowComapUpperRestrict {M N P : Rep ℤ G}
    [Module.Finite ℤ M] [Module.Finite ℤ N] [Module.Finite ℤ P]
    (p : ℕ) (hp : p.Prime) (iM iN iP : ℤ) (hiM : iM ≤ 0) (hiN : iN ≤ 0) (hiP : iP ≤ 0)
    (hlcM : IsLevelCompact (homRep M C)) (hlcN : IsLevelCompact (homRep N C))
    (hlcP : IsLevelCompact (homRep P C))
    (eM : Additive ↥(homRepProfiniteGrp M C hlcM iM hiM) ≃+ ↥(tateProfinite (homRep M C) iM))
    (eN : Additive ↥(homRepProfiniteGrp N C hlcN iN hiN) ≃+ ↥(tateProfinite (homRep N C) iN))
    (eP : Additive ↥(homRepProfiniteGrp P C hlcP iP hiP) ≃+ ↥(tateProfinite (homRep P C) iP))
    (φ : ↥(tateProfinite (homRep M C) iM) →+ ↥(tateProfinite (homRep N C) iN))
    (ψ : ↥(tateProfinite (homRep N C) iN) →+ ↥(tateProfinite (homRep P C) iP))
    (hcont : Continuous ⇑(eN.symm.toAddMonoidHom.comp (φ.comp eM.toAddMonoidHom)))
    (hex : Function.Exact φ ψ) :
    Function.Exact
      (sylowComapUpperRestrict p iM iN hiM hiN hlcM hlcN eM eN φ)
      (sylowComapUpperRestrict p iN iP hiN hiP hlcN hlcP eN eP ψ) := by
  classical
  set gφ := eN.symm.toAddMonoidHom.comp (φ.comp eM.toAddMonoidHom) with hgφ
  set gψ := eP.symm.toAddMonoidHom.comp (ψ.comp eN.toAddMonoidHom) with hgψ
  -- (1) Transport `hex` to `Function.Exact gφ gψ` across the `eM/eN/eP` ladder.
  have comm₁₂ : φ.comp eM.toAddMonoidHom = eN.toAddMonoidHom.comp gφ := by
    refine AddMonoidHom.ext fun a => ?_
    change φ (eM a) = eN (eN.symm (φ (eM a)))
    rw [AddEquiv.apply_symm_apply]
  have comm₂₃ : ψ.comp eN.toAddMonoidHom = eP.toAddMonoidHom.comp gψ := by
    refine AddMonoidHom.ext fun a => ?_
    change ψ (eN a) = eP (eP.symm (ψ (eN a)))
    rw [AddEquiv.apply_symm_apply]
  have hExactG : Function.Exact gφ gψ :=
    Function.Exact.of_ladder_addEquiv_of_exact' eM eN eP comm₁₂ comm₂₃ hex
  -- (2) Run through the exact profinite `p`-Sylow functor (needs `gφ` continuous).
  have hExactPSyl := exact_pSylowMap hp gφ gψ hcont hExactG
  -- (3) Transport back onto the `p`-Sylow comap subgroups.
  have hsM := comap_abelianProfinitePSylow_addEquiv eM p
  have hsN := comap_abelianProfinitePSylow_addEquiv eN p
  have hsP := comap_abelianProfinitePSylow_addEquiv eP p
  refine (Function.Exact.iff_of_ladder_addEquiv
    (AddEquiv.addSubgroupCongr hsM.symm) (AddEquiv.addSubgroupCongr hsN.symm)
    (AddEquiv.addSubgroupCongr hsP.symm) ?_ ?_).mpr hExactPSyl
  · ext x; rfl
  · ext x; rfl

/-! ### Continuity of the source LES-map incarnations (`dual-5-1-3-2-1`)

The upper-row analytic core `exact_sylowComapUpperRestrict` requires that the
incarnation composite `eN⁻¹ ∘ φ ∘ eM` of each level-compact Tate map `φ`
(`S.mapι`, `S.mapj`, `S.delta`) be continuous on the compact profinite source
incarnations `homRepProfiniteGrp - C`.  This is the mirror of the fact that the
target-side incarnation maps `tateProfiniteProfiniteGrpMap` /
`tateProfiniteConnectingProfiniteGrpMap` (`PSylowANegExactRow.lean`) are genuine
`ProfiniteGrp` morphisms; on the `Hom(-,C)` source side the corresponding
`ProfiniteGrp`-morphism incarnations of the level-compact Tate LES maps are not yet
constructed, so the continuity facts are deferred to the proof child
`dual-5-1-3-2-1` (build the source-side `ProfiniteGrp`-morphism incarnations of
`S.mapι`/`S.mapj`/`S.delta` from `IsContinuousFixedMap` and derive continuity via
the cone-leg laws `hSrcπ`, mirroring `eTgt_tateProfiniteProfiniteGrpMap`). -/

variable {A F R : Rep ℤ G} [Module.Finite ℤ A] [Module.Finite ℤ F] [Module.Finite ℤ R]

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ ↑A] [Module.Finite ℤ ↑F] [Module.Finite ℤ ↑R] in
/-- Continuity of the `ι`-map source incarnation `eF⁻¹ ∘ (S.mapι i)_* ∘ eA`
(degree `i ≤ 0`).  Deferred to `dual-5-1-3-2-1`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (source ι-incarnation is continuous)
theorem continuous_incarnation_mapι
    (S : LevelCompactSES (homRep A C) (homRep F C) (homRep R C)) (i : ℤ) (hi : i ≤ 0)
    (hlcA : IsLevelCompact (homRep A C)) (hlcF : IsLevelCompact (homRep F C))
    (eA : Additive ↥(homRepProfiniteGrp A C hlcA i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    (hSrcA : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp A C hlcA i hi)),
        (tateProfiniteπ (homRep A C) i hi U) (eA (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram A C hlcA i hi) U a)
    (eF : Additive ↥(homRepProfiniteGrp F C hlcF i hi) ≃+ ↥(tateProfinite (homRep F C) i))
    (hSrcF : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp F C hlcF i hi)),
        (tateProfiniteπ (homRep F C) i hi U) (eF (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram F C hlcF i hi) U a)
    -- Upper-row LES-map continuity datum (`cf:tate-les-lc`(i) "with continuous
    -- maps"): `S.mapι i = tateLESMapι (homRep A C) (homRep F C) S.i i`, so the
    -- underlying coefficient map `S.i` is a continuous fixed map for the
    -- incarnation topologies `hlcA`/`hlcF`; supplied by the assembly via
    -- `isContinuousFixedMap_dualSC_f`.  With it the LES map is continuous for
    -- `tateProfiniteTopologyLC` (`continuous_tateLESMapι`), which `dual-5-1-3-2-1`
    -- chains with `eSrc_continuous_toLC`/`eSrc_symm_continuous_ofLC`.
    (hcf : IsContinuousFixedMap hlcA hlcF S.i) :
    Continuous ⇑(eF.symm.toAddMonoidHom.comp
      ((S.mapι i).hom.toAddMonoidHom.comp eA.toAddMonoidHom)) := by
  -- Three legs, all through the level-compact topology `tateProfiniteTopologyLC`:
  -- `eA` (ambient → topLC), the LES map (topLC → topLC), `eF.symm` (topLC → ambient).
  let := tateProfiniteTopologyLC (homRep A C) hlcA i hi
  let := tateProfiniteTopologyLC (homRep F C) hlcF i hi
  have hEA := eSrc_continuous_toLC A C hlcA i hi eA hSrcA
  have hmid := continuous_tateLESMapι hlcA hlcF hcf i hi
  have hEF := eSrc_symm_continuous_ofLC F C hlcF i hi eF hSrcF
  exact (hEF.comp (hmid.comp hEA)).congr fun _ => rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ ↑A] [Module.Finite ℤ ↑F] [Module.Finite ℤ ↑R] in
/-- Continuity of the `j`-map source incarnation `eR⁻¹ ∘ (S.mapj n)_* ∘ eF`
(degree `n ≤ 0`).  Deferred to `dual-5-1-3-2-1`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (source j-incarnation is continuous)
theorem continuous_incarnation_mapj
    (S : LevelCompactSES (homRep A C) (homRep F C) (homRep R C)) (n : ℤ) (hn : n ≤ 0)
    (hlcF : IsLevelCompact (homRep F C)) (hlcR : IsLevelCompact (homRep R C))
    (eF : Additive ↥(homRepProfiniteGrp F C hlcF n hn) ≃+ ↥(tateProfinite (homRep F C) n))
    (hSrcF : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp F C hlcF n hn)),
        (tateProfiniteπ (homRep F C) n hn U) (eF (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram F C hlcF n hn) U a)
    (eR : Additive ↥(homRepProfiniteGrp R C hlcR n hn) ≃+ ↥(tateProfinite (homRep R C) n))
    (hSrcR : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp R C hlcR n hn)),
        (tateProfiniteπ (homRep R C) n hn U) (eR (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram R C hlcR n hn) U a)
    -- Upper-row LES-map continuity datum (`cf:tate-les-lc`(i) "with continuous
    -- maps"): `S.mapj n = tateLESMapj (homRep F C) (homRep R C) S.j n`; the
    -- underlying coefficient map `S.j` is a continuous fixed map for the
    -- incarnation topologies `hlcF`/`hlcR` (supplied via
    -- `isContinuousFixedMap_dualSC_g`), so `continuous_tateLESMapj` applies.
    (hcf : IsContinuousFixedMap hlcF hlcR S.j) :
    Continuous ⇑(eR.symm.toAddMonoidHom.comp
      ((S.mapj n).hom.toAddMonoidHom.comp eF.toAddMonoidHom)) := by
  let := tateProfiniteTopologyLC (homRep F C) hlcF n hn
  let := tateProfiniteTopologyLC (homRep R C) hlcR n hn
  have hEF := eSrc_continuous_toLC F C hlcF n hn eF hSrcF
  have hmid := continuous_tateLESMapj hlcF hlcR hcf n hn
  have hER := eSrc_symm_continuous_ofLC R C hlcR n hn eR hSrcR
  exact (hER.comp (hmid.comp hEF)).congr fun _ => rfl

omit [Module.Finite ℤ ↑A] [Module.Finite ℤ ↑F] [Module.Finite ℤ ↑R] in
/-- Continuity of the connecting-map source incarnation
`eA⁻¹ ∘ (S.delta (i-1) ≫ cast)_* ∘ eR` (degrees `i-1 ≤ -1`, target `i ≤ 0`).
Deferred to `dual-5-1-3-2-1`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (source δ-incarnation is continuous)
theorem continuous_incarnation_delta
    (S : LevelCompactSES (homRep A C) (homRep F C) (homRep R C)) (i : ℤ) (hi : i ≤ 0)
    (him1 : i - 1 ≤ 0) (hd : i - 1 ≤ -1)
    (hlcR : IsLevelCompact (homRep R C)) (hlcA : IsLevelCompact (homRep A C))
    (eR : Additive ↥(homRepProfiniteGrp R C hlcR (i - 1) him1)
      ≃+ ↥(tateProfinite (homRep R C) (i - 1)))
    (hSrcR : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp R C hlcR (i - 1) him1)),
        (tateProfiniteπ (homRep R C) (i - 1) him1 U) (eR (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram R C hlcR (i - 1) him1) U a)
    (eA : Additive ↥(homRepProfiniteGrp A C hlcA i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    (hSrcA : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp A C hlcA i hi)),
        (tateProfiniteπ (homRep A C) i hi U) (eA (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram A C hlcA i hi) U a)
    -- Upper-row connecting-map continuity datum (`cf:tate-les-lc`(i) "with
    -- continuous maps"): continuity of the recast connecting map
    -- `S.delta (i-1) ≫ cast` from `topLC(hlcR, i-1)` to `topLC(hlcA, i)`.  The
    -- assembly discharges it via `tateδLES_continuous`
    -- (`topLC(S.hA'', i-1) → topLC(S.hA', i)`, using the SES fields the connecting
    -- map was built from) composed with `continuous_tateProfinite_eqToHom` for the
    -- `(i-1)+1 = i` recast; `dual-5-1-3-2-1` chains it with the `eR`/`eA` legs.
    (hδcont : @Continuous _ _
      (tateProfiniteTopologyLC (homRep R C) hlcR (i - 1) him1)
      (tateProfiniteTopologyLC (homRep A C) hlcA i hi)
      ⇑((S.delta (i - 1) hd ≫
          eqToHom (by rw [show (i - 1) + 1 = i from by ring])).hom)) :
    Continuous ⇑(eA.symm.toAddMonoidHom.comp
      (((S.delta (i - 1) hd ≫
          eqToHom (by rw [show (i - 1) + 1 = i from by ring])).hom.toAddMonoidHom).comp
        eR.toAddMonoidHom)) := by
  -- The middle leg (continuity of the recast connecting map for the level-compact
  -- topologies) is supplied as the datum `hδcont`; frame it with the `eR`/`eA.symm`
  -- legs, both through `tateProfiniteTopologyLC`.
  let := tateProfiniteTopologyLC (homRep R C) hlcR (i - 1) him1
  let := tateProfiniteTopologyLC (homRep A C) hlcA i hi
  have hER := eSrc_continuous_toLC R C hlcR (i - 1) him1 eR hSrcR
  have hEA := eSrc_symm_continuous_ofLC A C hlcA i hi eA hSrcA
  exact (hEA.comp (hδcont.comp hER)).congr fun _ => rfl

/-- **`exactU₄NonposPrimary`** (`dual:abstract`(ii) Step 3 / `cf:tate-les-lc`(i),
upper row, node `Θⁱ(Hom(F,C))(p)`): `Function.Exact f₃ f₄`, exactness at the
`A`-node of the `p`-Sylow-comap level-compact Tate LES at degree `i ≤ 0`.  Purely
functorial (`S.mapι i` then `S.mapj i`, no degree cast).  The underlying exactness
is `exactU₄` (`GeneralBijectivityRows`, the full-map version); the `p`-Sylow-comap
transport is `exact_sylowComapUpperRestrict`. -/
-- blueprint.tex dual:abstract (ii) Step 3 / cf:tate-les-lc (i) (upper row, node Θⁱ(Hom(F,C))(p))
theorem exactU₄NonposPrimary
    (S : LevelCompactSES (homRep A C) (homRep F C) (homRep R C)) (p : ℕ) (hp : p.Prime)
    (i : ℤ) (hi : i ≤ 0)
    (hlcA : IsLevelCompact (homRep A C)) (hlcF : IsLevelCompact (homRep F C))
    (hlcR : IsLevelCompact (homRep R C))
    (eA : Additive ↥(homRepProfiniteGrp A C hlcA i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    (hSrcA : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp A C hlcA i hi)),
        (tateProfiniteπ (homRep A C) i hi U) (eA (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram A C hlcA i hi) U a)
    (eF : Additive ↥(homRepProfiniteGrp F C hlcF i hi) ≃+ ↥(tateProfinite (homRep F C) i))
    (hSrcF : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp F C hlcF i hi)),
        (tateProfiniteπ (homRep F C) i hi U) (eF (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram F C hlcF i hi) U a)
    (eR : Additive ↥(homRepProfiniteGrp R C hlcR i hi) ≃+ ↥(tateProfinite (homRep R C) i))
    (hSrcR : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp R C hlcR i hi)),
        (tateProfiniteπ (homRep R C) i hi U) (eR (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram R C hlcR i hi) U a)
    -- Upper-row ι-map continuity datum (`cf:tate-les-lc`(i) "with continuous maps").
    (hcfι : IsContinuousFixedMap hlcA hlcF S.i) :
    Function.Exact
      (ladderMapF3NonposPrimary S p i hi hlcA hlcF eA eF)
      (ladderMapF4NonposPrimary S p i hi hlcF hlcR eF eR) := by
  -- Kept from the `port-source` statement but unused by this proof.
  have _ := hSrcR
  refine exact_sylowComapUpperRestrict p hp i i i hi hi hi hlcA hlcF hlcR eA eF eR
    (S.mapι i).hom.toAddMonoidHom (S.mapj i).hom.toAddMonoidHom
    (continuous_incarnation_mapι S i hi hlcA hlcF eA hSrcA eF hSrcF hcfι) ?_
  exact exactU₄ S i hi

set_option backward.isDefEq.respectTransparency false in
/-- **`exactU₃NonposPrimary`** (`dual:abstract`(ii) Step 3 / `cf:tate-les-lc`(i),
upper row, node `Θⁱ(Hom(A,C))(p)`): `Function.Exact f₂ f₃`, exactness at the
`A'`-node at degree `i = (i-1)+1` (`S.delta (i-1)` recast, then `S.mapι i`).  The
underlying exactness is `exactU₃` (`GeneralBijectivityRows`); the `p`-Sylow-comap
transport is `exact_sylowComapUpperRestrict`. -/
-- blueprint.tex dual:abstract (ii) Step 3 / cf:tate-les-lc (i) (upper row, node Θⁱ(Hom(A,C))(p))
theorem exactU₃NonposPrimary
    (S : LevelCompactSES (homRep A C) (homRep F C) (homRep R C)) (p : ℕ) (hp : p.Prime)
    (i : ℤ) (hi : i ≤ 0) (him1 : i - 1 ≤ 0) (hd : i - 1 ≤ -1)
    (hlcR : IsLevelCompact (homRep R C)) (hlcA : IsLevelCompact (homRep A C))
    (hlcF : IsLevelCompact (homRep F C))
    (eR : Additive ↥(homRepProfiniteGrp R C hlcR (i - 1) him1)
      ≃+ ↥(tateProfinite (homRep R C) (i - 1)))
    (hSrcR : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp R C hlcR (i - 1) him1)),
        (tateProfiniteπ (homRep R C) (i - 1) him1 U) (eR (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram R C hlcR (i - 1) him1) U a)
    (eA : Additive ↥(homRepProfiniteGrp A C hlcA i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    (hSrcA : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp A C hlcA i hi)),
        (tateProfiniteπ (homRep A C) i hi U) (eA (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram A C hlcA i hi) U a)
    (eF : Additive ↥(homRepProfiniteGrp F C hlcF i hi) ≃+ ↥(tateProfinite (homRep F C) i))
    (hSrcF : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp F C hlcF i hi)),
        (tateProfiniteπ (homRep F C) i hi U) (eF (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram F C hlcF i hi) U a)
    -- Upper-row connecting-map continuity datum (`cf:tate-les-lc`(i) "with
    -- continuous maps"), threaded into `continuous_incarnation_delta`.
    (hδcont : @Continuous _ _
      (tateProfiniteTopologyLC (homRep R C) hlcR (i - 1) him1)
      (tateProfiniteTopologyLC (homRep A C) hlcA i hi)
      ⇑((S.delta (i - 1) hd ≫
          eqToHom (by rw [show (i - 1) + 1 = i from by ring])).hom)) :
    Function.Exact
      (ladderMapF2NonposPrimary S p i hi him1 hd hlcR hlcA eR eA)
      (ladderMapF3NonposPrimary S p i hi hlcA hlcF eA eF) := by
  -- Kept from the `port-source` statement but unused by this proof.
  have _ := hSrcF
  refine exact_sylowComapUpperRestrict p hp (i - 1) i i him1 hi hi hlcR hlcA hlcF eR eA eF
    ((S.delta (i - 1) hd ≫
      eqToHom (by rw [show (i - 1) + 1 = i from by ring])).hom.toAddMonoidHom)
    (S.mapι i).hom.toAddMonoidHom
    (continuous_incarnation_delta S i hi him1 hd hlcR hlcA eR hSrcR eA hSrcA hδcont) ?_
  exact exactU₃ S i hi

set_option backward.isDefEq.respectTransparency false in
/-- **`exactU₂NonposPrimary`** (`dual:abstract`(ii) Step 3 / `cf:tate-les-lc`(i),
upper row, node `Θⁱ⁻¹(Hom(R,C))(p)`): `Function.Exact f₁ f₂`, exactness at the
`A''`-node at degree `i-1` (`S.mapj (i-1)` then `S.delta (i-1)` recast).  The
underlying exactness is `exactU₂` (`GeneralBijectivityRows`); the `p`-Sylow-comap
transport is `exact_sylowComapUpperRestrict`. -/
-- blueprint.tex dual:abstract (ii) Step 3 / cf:tate-les-lc (i) (upper row, node Θⁱ⁻¹(Hom(R,C)))
theorem exactU₂NonposPrimary
    (S : LevelCompactSES (homRep A C) (homRep F C) (homRep R C)) (p : ℕ) (hp : p.Prime)
    (i : ℤ) (hi : i ≤ 0) (him1 : i - 1 ≤ 0) (hd : i - 1 ≤ -1)
    (hlcF : IsLevelCompact (homRep F C)) (hlcR : IsLevelCompact (homRep R C))
    (hlcA : IsLevelCompact (homRep A C))
    (eF : Additive ↥(homRepProfiniteGrp F C hlcF (i - 1) him1)
      ≃+ ↥(tateProfinite (homRep F C) (i - 1)))
    (hSrcF : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp F C hlcF (i - 1) him1)),
        (tateProfiniteπ (homRep F C) (i - 1) him1 U) (eF (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram F C hlcF (i - 1) him1) U a)
    (eR : Additive ↥(homRepProfiniteGrp R C hlcR (i - 1) him1)
      ≃+ ↥(tateProfinite (homRep R C) (i - 1)))
    (hSrcR : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp R C hlcR (i - 1) him1)),
        (tateProfiniteπ (homRep R C) (i - 1) him1 U) (eR (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram R C hlcR (i - 1) him1) U a)
    (eA : Additive ↥(homRepProfiniteGrp A C hlcA i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    (hSrcA : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp A C hlcA i hi)),
        (tateProfiniteπ (homRep A C) i hi U) (eA (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram A C hlcA i hi) U a)
    -- Upper-row j-map continuity datum (`cf:tate-les-lc`(i) "with continuous maps").
    (hcfj : IsContinuousFixedMap hlcF hlcR S.j) :
    Function.Exact
      (ladderMapF1NonposPrimary S p i him1 hlcF hlcR eF eR)
      (ladderMapF2NonposPrimary S p i hi him1 hd hlcR hlcA eR eA) := by
  -- Kept from the `port-source` statement but unused by this proof.
  have _ := hSrcA
  refine exact_sylowComapUpperRestrict p hp (i - 1) (i - 1) i him1 him1 hi hlcF hlcR hlcA
    eF eR eA (S.mapj (i - 1)).hom.toAddMonoidHom
    ((S.delta (i - 1) hd ≫
      eqToHom (by rw [show (i - 1) + 1 = i from by ring])).hom.toAddMonoidHom)
    (continuous_incarnation_mapj S (i - 1) him1 hlcF hlcR eF hSrcF eR hSrcR hcfj) ?_
  exact exactU₂ S i hi

end Upper

end TateCohomology
