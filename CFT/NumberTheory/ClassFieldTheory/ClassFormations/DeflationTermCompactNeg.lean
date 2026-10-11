/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationTermCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationChainsTerm


/-!
# Part 9: continuity of the degree-`(≤ -2)` deflation term map (`cf:universal-norms-lc`)

This module discharges the continuity half of the `i ≤ -2` deflation
term-continuity deliverable (blueprint.tex 7268–7302,
`\label{cf:universal-norms-lc}`), the third of the three continuity lemmas of the
parent `class-formations-6-5-5-5-2-2-2`.

For `i ≤ -2` the deflation `deflation (Rep.quotientToInvariants A V) (quotOfQuotONS V U) i`
(= `deflationHomology`) is a single change-of-group map along `mk' (U/V)` with
coefficient morphism `deflCoeff (Rep.quotientToInvariants A V) (U/V)`; the concrete degree-`n`
term of its underlying chain map is
`deflationChainsTerm (Rep.quotientToInvariants A V) (U/V) n`
(`CFT/ClassFormations/DeflationChainsTerm.lean`), sending on a basis vector
`single x a ↦ single (mk' (U/V) ∘ x) ((deflCoeff (Rep.quotientToInvariants A V) (U/V)).hom a)`
(`deflationChainsTerm_single`).

## Main results

* `wholeCoeffTopology_continuous_deflCoeff` — the coefficient-level factor:
  `(deflCoeff (Rep.quotientToInvariants A V) (U/V)).hom : A^V → (A^V)^{U/V}` is continuous for the
  raw level-compact coefficient topology `wholeCoeffTopology hlc V` on `A^V` and
  the transferred intermediate layer topology on `(A^V)^{U/V}` (the factor of
  `interTermTopology`). On underlying vectors it is the folded coefficient norm
  `N_{U/V} = ∑_{τ ∈ U/V} ρ(τ)`, a finite sum of single-layer actions, transported
  across the `layerEquiv` identification of `interTopology`. Mirrors
  `interTermTopology_continuous_coeffNormNormKer` (degree `-1`) and
  `coeffTopology_continuous_deflCoeffNeg` (Duality).

* `wholeTermTopology_continuous_deflationChainsTerm` — the term-level statement:
  `(deflationChainsTerm (Rep.quotientToInvariants A V) (U/V) n).hom` is continuous from
  `wholeTermTopology hlc V (-(n+1))` to `interTermTopology A V U hlc (-(n+1))`.
  Proof mirrors `wholeTermTopology_continuous_chain_d` /
  `TateCohomology.termTopology_continuous_deflNegTermMap`: transport both `Finsupp`
  topologies to `Pi` through `Finsupp.addEquivFunOnFinite`, reduce continuity into
  the codomain to each coordinate `t`, expand into a finite fiber-sum of
  singleton contributions, and close each one with the coefficient continuity
  `wholeCoeffTopology_continuous_deflCoeff` and the coordinate evaluations.

The identification of `deflationChainsTerm` with the abstract ShortComplex term
map `γ.τ₂` of `deflation … i` (i ≤ -2) at the homology level is the pin
`deflationHomology_mkQ` (`class-formations-6-5-5-5-2-2-2-3-1`); this module
supplies the continuity of that concrete term map, consumed by the downstream
compactness assembly `class-formations-6-5-5-5-2-2-2` / `…-2-4`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

/-- `Fintype` from `Finite`, module-local: the definition bodies and Mathlib APIs used here bind
`[Fintype _]`, while this module binds `[Finite _]` (`port-source`'s signatures; replaces its
file-level `attribute [local instance] Fintype.ofFinite`, PORT_STANDARD.md rule 1). -/
noncomputable local instance instFintypeOfFiniteDeflationTermCompactNeg (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {A : Rep k G} (V U : OpenNormalSubgroup G) [Finite (G ⧸ V.toSubgroup)]

omit [CompactSpace G] in
/-- **Coefficient-level continuity of the deflation coefficient morphism**
(`cf:universal-norms-lc`, blueprint.tex 7268–7302, degrees `i ≤ -2`).

`(deflCoeff (Rep.quotientToInvariants A V) (U/V)).hom : A^V → (A^V)^{U/V}` — on underlying
vectors
the folded coefficient norm `N_{U/V} = ∑_{τ ∈ U/V} ρ(τ)` (`deflCoeff_hom_apply`)
— is continuous for the raw level-compact coefficient topology
`wholeCoeffTopology hlc V` on `A^V` and the transferred intermediate layer
topology `(interLevelCompact A V hlc).topology (U/V)` on `(A^V)^{U/V}` (the factor
topology of `interTermTopology`).

Proof: `continuous_induced_rng` peels the `layerEquiv`-induced target layer down to
`hlc.topology (π⁻¹(U/V))`; the closed embedding `incl = sigmaMap A 1 : A^{π⁻¹(U/V)}
↪ A^V` (`hlc.continuous_sigmaMap`) reduces continuity into that layer to continuity
into `A^V` of `incl ∘ layerEquiv ∘ deflCoeff`, which on underlying vectors is the
finite sum of coset actions `∑_{τ ∈ U/V} sigmaMap A (out τ)`, closed by
`continuous_finsetSum` / `hlc.continuous_sigmaMap`. Mirrors
`interTermTopology_continuous_coeffNormNormKer`. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302), degrees i ≤ -2
-- Length (~55 lines): necessary as written — five lines only register the bundled
-- `IsLevelCompact` layer topologies/facts as local instances (fields, not instances), the rest is
-- the embedding reduction and a finite-sum rewrite on underlying vectors. The general step it
-- shared with `interTermTopology_continuous_coeffNormNormKer` (the closed embedding
-- `A^P ↪ A^V`) was extracted as `IsLevelCompact.isEmbedding_sigmaMap_one`; the remaining common
-- tail (sum of coset actions) differs in its index type (`quotOfQuotONS` vs `quotOfQuot`).
-- The construction is not at fault and the strategy is direct (not circular).
theorem wholeCoeffTopology_continuous_deflCoeff (hlc : IsLevelCompact A) :
    @Continuous _ _ (wholeCoeffTopology hlc V)
      ((interLevelCompact A V hlc).topology (quotOfQuotONS V U).toOpenSubgroup)
      ⇑(deflCoeff (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuotONS V U).toSubgroup).hom := by
  classical
  set A' : Rep k (G ⧸ V.toSubgroup) := Rep.quotientToInvariants A V.toSubgroup with hA'
  set W'op : OpenSubgroup (G ⧸ V.toSubgroup) := (quotOfQuotONS V U).toOpenSubgroup with hW'op
  set P : OpenSubgroup G := preimSub V W'op with hP
  let tCoV : TopologicalSpace A' := wholeCoeffTopology hlc V
  let tP : TopologicalSpace (invSub A P) := hlc.topology P
  have : T2Space A' := hlc.t2Space V.toOpenSubgroup
  have : IsTopologicalAddGroup A' := hlc.topologicalAddGroup V.toOpenSubgroup
  -- `V ⊆ P`, so the identity action `sigmaMap A 1` is the inclusion `A^P ↪ A^V`.
  have hVP : ∀ v : G, v ∈ V.toOpenSubgroup → (1 : G)⁻¹ * v * (1 : G) ∈ P := by
    intro v hv
    have hmk : (QuotientGroup.mk' V.toSubgroup) v = 1 := (QuotientGroup.eq_one_iff _).2 hv
    rw [hP, mem_preimSub]
    simp only [inv_one, one_mul, mul_one, hmk]
    exact one_mem _
  set incl : invSub A P →ₗ[k] invSub A V.toOpenSubgroup :=
    sigmaMap A (1 : G) hVP with hincl
  have hemb : @Topology.IsEmbedding _ _ tP tCoV incl :=
    hlc.isEmbedding_sigmaMap_one P V.toOpenSubgroup hVP
  -- The conjugation hypothesis for the coset action maps `sigmaMap A (out τ)`.
  have hτ : ∀ τ : ↥(quotOfQuotONS V U).toSubgroup, ∀ v : G,
      v ∈ V.toOpenSubgroup →
      ((τ.1 : G ⧸ V.toSubgroup).out)⁻¹ * v * ((τ.1 : G ⧸ V.toSubgroup).out)
        ∈ V.toOpenSubgroup :=
    fun _ v hv => (inferInstance : (V.toSubgroup).Normal).conj_mem' v hv _
  -- The finite sum of coset actions `N = ∑_{τ ∈ U/V} (out τ)·(-)` on `A^V`.
  have hΨcont : @Continuous _ _ tCoV tCoV
      (fun a : A' => ∑ τ : ↥(quotOfQuotONS V U).toSubgroup,
        sigmaMap A ((τ.1 : G ⧸ V.toSubgroup).out) (hτ τ) a) := by
    refine continuous_finsetSum Finset.univ (fun τ _ => ?_)
    exact hlc.continuous_sigmaMap V.toOpenSubgroup V.toOpenSubgroup _ (hτ τ)
  -- Peel the `layerEquiv`-induced intermediate layer topology on `(A^V)^{U/V}`.
  refine continuous_induced_rng.2 ?_
  -- Reduce along the closed embedding `incl : A^P ↪ A^V`.
  rw [hemb.continuous_iff]
  -- On underlying `A`-values, `incl ∘ layerEquiv ∘ deflCoeff` is the finite sum of
  -- coset actions.
  refine hΨcont.congr (fun c => ?_)
  apply Subtype.ext
  simp only [Function.comp_apply, hincl, sigmaMap_apply, map_one, Module.End.one_apply]
  rw [layerEquiv_apply_coe]
  rw [← Representation.IntertwiningMap.toLinearMap_apply, deflCoeff_hom_apply]
  rw [normEndo_apply]
  change ((∑ τ : ↥(quotOfQuotONS V U).toSubgroup,
        sigmaMap A ((τ.1 : G ⧸ V.toSubgroup).out) (hτ τ) c) : invSub A V.toOpenSubgroup).1
      = ((∑ τ : ↥(quotOfQuotONS V U).toSubgroup,
          A'.ρ (τ.1) c) : A'.V).1
  rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [sigmaMap_apply]
  conv_rhs => rw [show (τ.1 : G ⧸ V.toSubgroup)
      = QuotientGroup.mk ((τ.1 : G ⧸ V.toSubgroup).out) from (Quotient.out_eq _).symm]
  rw [fixedRep_ρ_mk_coe]

/-- **Term-level continuity of the degree-`(≤ -2)` deflation term map**
(`cf:universal-norms-lc`, blueprint.tex 7268–7302), the third of the three
continuity lemmas of `class-formations-6-5-5-5-2-2-2`.

`(deflationChainsTerm (Rep.quotientToInvariants A V) (U/V) n).hom` — the concrete degree-`n` term
of the deflation chain map, sending `single x a ↦ single (mk' (U/V) ∘ x)
((deflCoeff (Rep.quotientToInvariants A V) (U/V)).hom a)` — is continuous from the source
whole-layer topology `wholeTermTopology hlc V (-(n+1))` on `(Fin n → G⧸V) →₀ A^V`
to the target intermediate term topology `interTermTopology A V U hlc (-(n+1))` on
`(Fin n → (G⧸V)⧸(U/V)) →₀ (A^V)^{U/V}`. (For `n ≥ 1` this is the degrees
`i = -(n+1) ≤ -2` clause; `n = 0` is the norm seam, handled independently.)

Proof: transport both `Finsupp` term topologies to `Pi` through
`Finsupp.addEquivFunOnFinite`; continuity into the codomain reduces to each
coordinate `t : Fin n → (G⧸V)⧸(U/V)`, which is the fiber-sum
`∑_{x} (single (mk' ∘ x) (N_{U/V} (coord_x))) t`, a finite sum of singleton
contributions closed by `wholeCoeffTopology_continuous_deflCoeff` and the
coordinate evaluations. Mirrors `wholeTermTopology_continuous_chain_d` and
`TateCohomology.termTopology_continuous_deflNegTermMap`. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302), degrees i ≤ -2
-- Length (~95 lines): about 35 lines are local-instance registrations of the four bundled term
-- and coefficient topologies plus the two `Finsupp.addEquivFunOnFinite` transports; the rest is
-- the coordinatewise reduction (`continuous_pi`, finite sum of singletons). A general lemma
-- "a `Finsupp` map of the form `single x a ↦ single (f x) (φ a)` is continuous for the
-- `addEquivFunOnFinite`-induced topologies when `φ` is" would remove the middle third; it has
-- several port-source siblings (`wholeTermTopology_continuous_chain_d`,
-- `termTopology_continuous_deflNegTermMap`) and is recorded in the task notes as the extraction
-- target. The strategy is direct (not circular); the construction is not at fault.
theorem wholeTermTopology_continuous_deflationChainsTerm (hlc : IsLevelCompact A)
    (n : ℕ) :
    @Continuous _ _ (wholeTermTopology hlc V (-(n + 1 : ℤ)))
      (interTermTopology A V U hlc (-(n + 1 : ℤ)))
      ⇑(deflationChainsTerm (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuotONS V U).toSubgroup n).hom := by
  classical
  set A' : Rep k (G ⧸ V.toSubgroup) := Rep.quotientToInvariants A V.toSubgroup with hA'
  -- Coefficient factor topologies (source raw, target transferred).
  let τMV : TopologicalSpace A' := wholeCoeffTopology hlc V
  let τMU : TopologicalSpace
      (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuotONS V U).toSubgroup) :=
    (interLevelCompact A V hlc).topology (quotOfQuotONS V U).toOpenSubgroup
  have : IsTopologicalAddGroup A' :=
    wholeCoeffTopology_isTopologicalAddGroup hlc V
  have : IsTopologicalAddGroup
      (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuotONS V U).toSubgroup) :=
    (interLevelCompact A V hlc).topologicalAddGroup (quotOfQuotONS V U).toOpenSubgroup
  let tDomX : TopologicalSpace ((tateComplex A').X (-(n + 1 : ℤ))) :=
    wholeTermTopology hlc V (-(n + 1 : ℤ))
  let tCodX : TopologicalSpace
      ((tateComplex (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuotONS V U).toSubgroup)).X (-(n + 1 : ℤ))) :=
    interTermTopology A V U hlc (-(n + 1 : ℤ))
  let tDom : TopologicalSpace ((Fin n → (G ⧸ V.toSubgroup)) →₀ A') :=
    wholeTermTopology hlc V (-(n + 1 : ℤ))
  let tCod : TopologicalSpace
      ((Fin n → ((G ⧸ V.toSubgroup) ⧸ (quotOfQuotONS V U).toSubgroup)) →₀
        (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuotONS V U).toSubgroup)) :=
    interTermTopology A V U hlc (-(n + 1 : ℤ))
  -- The two `Finsupp` term topologies are (definitionally) the induced product
  -- topologies through `Finsupp.addEquivFunOnFinite`.
  set eD : ((Fin n → (G ⧸ V.toSubgroup)) →₀ A') ≃+
      ((Fin n → (G ⧸ V.toSubgroup)) → A') :=
    Finsupp.addEquivFunOnFinite with hEDdef
  set eC : ((Fin n → ((G ⧸ V.toSubgroup) ⧸ (quotOfQuotONS V U).toSubgroup)) →₀
        (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuotONS V U).toSubgroup)) ≃+
      ((Fin n → ((G ⧸ V.toSubgroup) ⧸ (quotOfQuotONS V U).toSubgroup)) →
        (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuotONS V U).toSubgroup)) :=
    Finsupp.addEquivFunOnFinite with hECdef
  have hDomEq : wholeTermTopology hlc V (-(n + 1 : ℤ))
      = TopologicalSpace.induced eD Pi.topologicalSpace := rfl
  have hCodEq : interTermTopology A V U hlc (-(n + 1 : ℤ))
      = TopologicalSpace.induced eC Pi.topologicalSpace := rfl
  -- Coordinate evaluations `x ↦ x g` on the induced domain topology are continuous.
  have hDomEval : ∀ g : Fin n → (G ⧸ V.toSubgroup),
      @Continuous _ _ (wholeTermTopology hlc V (-(n + 1 : ℤ))) τMV
        (fun x : (Fin n → (G ⧸ V.toSubgroup)) →₀ A' => x g) := by
    intro g
    have he : @Continuous _ _ (wholeTermTopology hlc V (-(n + 1 : ℤ)))
        Pi.topologicalSpace (⇑eD) := by
      rw [hDomEq]; exact continuous_induced_dom
    exact (continuous_apply g).comp he
  -- Continuity into the induced codomain reduces to each coordinate `t`.
  rw [hCodEq]
  refine continuous_induced_rng.mpr (continuous_pi (fun t => ?_))
  -- Reduce coordinate `t` of the image to a finite sum of singleton contributions.
  have hcoord : (fun x : (Fin n → (G ⧸ V.toSubgroup)) →₀ A' =>
        (eC ((deflationChainsTerm (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuotONS V U).toSubgroup n).hom x)) t)
      = fun x => ∑ g : Fin n → (G ⧸ V.toSubgroup),
          (eC ((deflationChainsTerm (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuotONS V U).toSubgroup n).hom (Finsupp.single g (x g)))) t := by
    funext x
    conv_lhs => rw [show ((deflationChainsTerm (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuotONS V U).toSubgroup n).hom x)
        = (deflationChainsTerm (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuotONS V U).toSubgroup n).hom (∑ g, Finsupp.single g (x g)) from
        congrArg _ (Finsupp.univ_sum_single x).symm]
    rw [hECdef, map_sum]
    exact (congrFun (map_sum Finsupp.addEquivFunOnFinite
        (fun g => (deflationChainsTerm (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuotONS V U).toSubgroup n).hom (Finsupp.single g (x g)))
        Finset.univ) t).trans (Finset.sum_apply t Finset.univ _)
  refine Continuous.congr ?_ (fun x => (congrFun hcoord x).symm)
  refine continuous_finsetSum Finset.univ (fun g _ => ?_)
  -- `deflationChainsTerm_single`: `single g a ↦ single (mk' ∘ g) (deflCoeff.hom a)`.
  have key : ∀ a : A',
      (deflationChainsTerm (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuotONS V U).toSubgroup n).hom
          (Finsupp.single g a)
        = Finsupp.single (QuotientGroup.mk' (quotOfQuotONS V U).toSubgroup ∘ g)
            ((deflCoeff (Rep.quotientToInvariants A V.toSubgroup)
              (quotOfQuotONS V U).toSubgroup).hom a) :=
    fun a => deflationChainsTerm_single (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuotONS V U).toSubgroup n g a
  simp only [key]
  change @Continuous _ _ (wholeTermTopology hlc V (-(n + 1 : ℤ))) _
    (fun x : (Fin n → (G ⧸ V.toSubgroup)) →₀ A' =>
      (Finsupp.single (QuotientGroup.mk' (quotOfQuotONS V U).toSubgroup ∘ g)
        ((deflCoeff (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuotONS V U).toSubgroup).hom (x g))) t)
  simp only [Finsupp.single_apply]
  by_cases h : (QuotientGroup.mk' (quotOfQuotONS V U).toSubgroup ∘ g) = t
  · simp only [ite_eq_left h]
    exact (wholeCoeffTopology_continuous_deflCoeff V U hlc).comp (hDomEval g)
  · simp only [ite_eq_right h]; exact continuous_const

end ClassFieldTheory
