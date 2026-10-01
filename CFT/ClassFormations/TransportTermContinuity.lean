/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.DeflationTermCompact
import CFT.Foundations.TateGroupIso

/-!
# Part 9: term-map continuity of the third-isomorphism transport chain iso

This module states (and reduces) the term-map continuity that is the real content
of the third-isomorphism transport homeomorphism
(`class-formations-6-5-5-5-2-3`, blueprint.tex 7268–7302,
`\label{cf:universal-norms-lc}`).

## Setup

For `A : Rep k G`, `V U : OpenNormalSubgroup G` with `V ≤ U`, set
* `e := (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm : (G ⧸ U) ≃* ((G ⧸ V) ⧸ (U/V))`
  (a group isomorphism `H₁ ≃* H₂`, `H₁ = G ⧸ U`, `H₂ = (G ⧸ V) ⧸ (U/V)`);
* `φ := infTransCoeffIso A V U hVU : Rep.res e.toMonoidHom B ≅ Rep.quotientToInvariants A U`,
  where `B := (A.quotientToInvariants V).quotientToInvariants (quotOfQuot V U)` is the
  intermediate coefficient, `φ` the identity on underlying vectors of `A`;
* `f := tateComplexIsoOfCompatiblePair e φ :
    tateComplex B ≅ tateComplex (Rep.quotientToInvariants A U)`
  (`CFT/Foundations/TateGroupIso.lean:158`),
  `f = relabelTateIso e B ≪≫ (tateComplexFunctor k H₁).mapIso φ`.

## Main statements

The two term-map continuity theorems `tateTransportTerm_continuous_hom` and
`tateTransportTerm_continuous_inv` (`(f.hom.f i).hom` continuous
`interTermTopology → wholeTermTopology`, and its inverse the other way) are
stated and proved in the assembly site
`CFT/ClassFormations/TransportReindexContinuity.lean`, which imports this module
and so has both halves of the reduction in scope. This module provides the
identity-coefficient half (`tateTransportCoeff_continuous_hom` / `_inv`).

## Route (reduction)

`f.hom.f i = (relabelTate e B).f i ≫ (tateComplex.map φ.hom).f i`, so continuity
factors through a middle Pi/`Finsupp` topology as:
(a) `relabelTate e B .f i` — a coordinate reindex (`LinearEquiv.funCongrLeft`
    along `e` for `i = n ≥ 0`; `Finsupp.mapDomain.linearEquiv` along `e.symm`
    for `i = negSucc`), a homeomorphism of product/`Finsupp` spaces with the
    same coefficient factor topology; and
(b) `tateComplex.map φ.hom .f i` — pointwise postcomposition by the identity-on-
    `A`-vectors coefficient equiv `infTransCoeffLinearEquiv`, continuous both ways
    because the two compact coefficient-layer subspace topologies agree.

These two facts (per direction) are the deliverables of the child tasks
`class-formations-6-5-5-5-2-3-2-1` (reindex) and
`class-formations-6-5-5-5-2-3-2-2` (identity-coefficient), assembled here.
-/

open CategoryTheory Representation CFT.Foundations

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

variable (A : Rep k G) (V U : OpenNormalSubgroup G)
  (hVU : (V : Subgroup G) ≤ (U : Subgroup G))

/-- The group isomorphism
`e = (QuotientGroup.quotientQuotientEquivQuotient V U).symm : (G ⧸ U) ≃* ((G ⧸ V) ⧸ (U/V))`
input to the third-isomorphism transport chain iso. -/
noncomputable abbrev transportEquiv :
    (G ⧸ U.toSubgroup) ≃*
      ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup) :=
  (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup hVU).symm

/-- The compatible coefficient isomorphism `φ = infTransCoeffIso A V U`. -/
noncomputable abbrev transportCoeffIso :
    Rep.res (transportEquiv V U hVU).toMonoidHom
        ((A.quotientToInvariants V.toSubgroup).quotientToInvariants
          (quotOfQuot V.toSubgroup U.toSubgroup)) ≅
      A.quotientToInvariants U.toSubgroup :=
  infTransCoeffIso A V.toSubgroup U.toSubgroup hVU

/-- The third-isomorphism transport chain iso
`f = tateComplexIsoOfCompatiblePair e φ :
  tateComplex B ≅ tateComplex (Rep.quotientToInvariants A U)`. -/
noncomputable abbrev transportTateIso :
    tateComplex ((A.quotientToInvariants V.toSubgroup).quotientToInvariants
        (quotOfQuot V.toSubgroup U.toSubgroup)) ≅
      tateComplex (A.quotientToInvariants U.toSubgroup) :=
  tateComplexIsoOfCompatiblePair (transportEquiv V U hVU) (transportCoeffIso A V U hVU)

/-!
**Term-map continuity** (`tateTransportTerm_continuous_hom` / `_inv`).
The two degree-`i` chain-component continuity statements for `f.hom` / `f.symm.hom`
are stated *and proved* in `CFT/ClassFormations/TransportReindexContinuity.lean`
(the assembly site), where both halves of the reduction are simultaneously in
scope: the reindex continuity `interReindex_continuous_hom` / `_inv` (that file)
and the identity-coefficient continuity `tateTransportCoeff_continuous_hom` /
`_inv` (below). They cannot be proved here because the reindex file imports this
one. -/

/-!
## Part (b): identity-coefficient term-map continuity (`class-formations-6-5-5-5-2-3-2-2`)

Here we prove the coefficient half of the reduction: for every `i : ℤ` the
degree-`i` component of `tateComplex.map φ.hom` (and of `tateComplex.map φ.inv`)
is continuous, from the **middle** Pi/`Finsupp` term topology
`transportMidTermTopology` (coefficient factor `interCoeffTopology A V U hlc`) to
the target `wholeTermTopology hlc U i` (coefficient factor
`wholeCoeffTopology hlc U`), and vice versa.

Since `tateComplex.map ψ` acts **coordinatewise** by postcomposition with the
coefficient linear map `ψ.hom` (nonnegative degree: `compLeft`; strictly negative
degree: `Finsupp.mapRange.linearMap`), the term-level continuity follows from the
coefficient-level continuity of `ψ.hom` by `continuous_pi` /
`continuous_induced_rng`, mirroring the differential-continuity proofs of
`WholeLayerCompact.lean` and `flexTermTopology_continuous_inclusion_negSucc`.
This reduction (a genuine, machine-checked propagation through the Pi/`Finsupp`
tower) leaves exactly one strictly smaller obligation per direction — the
coefficient-layer continuity `transportCoeff_continuous_hom` /
`transportCoeff_continuous_inv` — deferred to `class-formations-6-5-5-5-2-3-2-2-1`.
-/

section CoeffTermContinuity

variable [Finite (G ⧸ U.toSubgroup)]

/-- **Generic term topology.** For a `(G ⧸ U)`-representation `M` and a factor
topology `τ` on its underlying module, the Pi/`Finsupp` topology on the
degree-`j` term of `tateComplex M`. `wholeTermTopology hlc U` is (defeq) this at
`M = Rep.quotientToInvariants A U`, `τ = wholeCoeffTopology hlc U`. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
@[reducible] noncomputable def tateTermTopo (M : Rep k (G ⧸ U.toSubgroup))
    (τ : TopologicalSpace M.V) : ∀ j : ℤ, TopologicalSpace ((tateComplex M).X j)
  | (m : ℕ) =>
      @Pi.topologicalSpace (Fin m → (G ⧸ U.toSubgroup)) (fun _ => M.V) (fun _ => τ)
  | .negSucc m =>
      TopologicalSpace.induced
        (Finsupp.addEquivFunOnFinite :
          ((Fin m → (G ⧸ U.toSubgroup)) →₀ M.V) ≃+ ((Fin m → (G ⧸ U.toSubgroup)) → M.V))
        (@Pi.topologicalSpace (Fin m → (G ⧸ U.toSubgroup)) (fun _ => M.V) (fun _ => τ))

/-- **Coefficient-wise term-map continuity engine.** If a coefficient morphism
`ψ : M ⟶ N` of `(G ⧸ U)`-representations is continuous on underlying modules for
factor topologies `τM`, `τN` (topological additive groups), then for every `i`
the degree-`i` component `(tateComplex.map ψ).f i` is continuous for the
corresponding `tateTermTopo` term topologies. In nonnegative degree the term map
is coordinatewise postcomposition (`compLeft`); in strictly negative degree it is
`Finsupp.mapRange.linearMap ψ.hom`. Mirrors
`flexTermTopology_continuous_inclusion_negSucc`. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
theorem tateTermTopo_continuous_map {M N : Rep k (G ⧸ U.toSubgroup)} (ψ : M ⟶ N)
    (τM : TopologicalSpace M.V) (τN : TopologicalSpace N.V)
    (_hM : @IsTopologicalAddGroup _ τM _) (hN : @IsTopologicalAddGroup _ τN _)
    (hψ : @Continuous _ _ τM τN ⇑ψ.hom) (i : ℤ) :
    @Continuous _ _ (tateTermTopo U M τM i) (tateTermTopo U N τN i)
      ⇑((tateComplex.map ψ).f i).hom := by
  classical
  let : TopologicalSpace M.V := τM
  let : TopologicalSpace N.V := τN
  let : IsTopologicalAddGroup N.V := hN
  match i with
  | (n : ℕ) =>
      -- Nonnegative degree: the term map is `fun c x => ψ.hom (c x)` (rfl).
      change @Continuous ((Fin n → (G ⧸ U.toSubgroup)) → M.V)
          ((Fin n → (G ⧸ U.toSubgroup)) → N.V) Pi.topologicalSpace Pi.topologicalSpace
          (fun c => fun x => ψ.hom (c x))
      exact continuous_pi (fun x => hψ.comp (continuous_apply x))
  | .negSucc m =>
      -- Strictly negative degree: the term map is `Finsupp.mapRange.linearMap ψ.hom`.
      have hmap : ((tateComplex.map ψ).f (Int.negSucc m)).hom
          = Finsupp.mapRange.linearMap ψ.hom.toLinearMap := by
        simp only [CochainComplex.ConnectData.map_f]
        exact groupHomology.chainsMap_id_f_hom_eq_mapRange m ψ
      set L := ψ.hom.toLinearMap with hL
      rw [hmap]
      set eM : ((Fin m → (G ⧸ U.toSubgroup)) →₀ M.V) ≃+
          ((Fin m → (G ⧸ U.toSubgroup)) → M.V) := Finsupp.addEquivFunOnFinite with hEM
      set eN : ((Fin m → (G ⧸ U.toSubgroup)) →₀ N.V) ≃+
          ((Fin m → (G ⧸ U.toSubgroup)) → N.V) := Finsupp.addEquivFunOnFinite with hEN
      let tDom : TopologicalSpace ((Fin m → (G ⧸ U.toSubgroup)) →₀ M.V) :=
        tateTermTopo U M τM (Int.negSucc m)
      let tCod : TopologicalSpace ((Fin m → (G ⧸ U.toSubgroup)) →₀ N.V) :=
        tateTermTopo U N τN (Int.negSucc m)
      let tDomX : TopologicalSpace ((tateComplex M).X (Int.negSucc m)) :=
        tateTermTopo U M τM (Int.negSucc m)
      let tCodX : TopologicalSpace ((tateComplex N).X (Int.negSucc m)) :=
        tateTermTopo U N τN (Int.negSucc m)
      have hDomEq : tateTermTopo U M τM (Int.negSucc m)
          = TopologicalSpace.induced eM (@Pi.topologicalSpace _ _ (fun _ => τM)) := rfl
      have hCodEq : tateTermTopo U N τN (Int.negSucc m)
          = TopologicalSpace.induced eN (@Pi.topologicalSpace _ _ (fun _ => τN)) := rfl
      rw [hCodEq]
      refine continuous_induced_rng.mpr (continuous_pi (fun t => ?_))
      have hDomEval : @Continuous ((Fin m → (G ⧸ U.toSubgroup)) →₀ M.V) _
          (tateTermTopo U M τM (Int.negSucc m)) τM
          (fun x : (Fin m → (G ⧸ U.toSubgroup)) →₀ M.V => x t) := by
        have he : @Continuous ((Fin m → (G ⧸ U.toSubgroup)) →₀ M.V) _
            (tateTermTopo U M τM (Int.negSucc m))
            (@Pi.topologicalSpace _ _ (fun _ => τM)) (⇑eM) := by
          rw [hDomEq]; exact continuous_induced_dom
        exact (continuous_apply t).comp he
      have hcoord : (fun x : (Fin m → (G ⧸ U.toSubgroup)) →₀ M.V =>
            (eN (Finsupp.mapRange.linearMap L x)) t) = fun x => L (x t) := by
        funext x
        change (Finsupp.mapRange.linearMap L x) t = _
        rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply]
      exact (hψ.comp hDomEval).congr (fun x => (congrFun hcoord x).symm)

/-- **Middle Pi/`Finsupp` term topology** on the terms of
`tateComplex (Rep.res e.toMonoidHom B)` (the codomain of `relabelTate e B` and
domain of `tateComplex.map φ.hom`), with coefficient factor
`interCoeffTopology A V U hlc`. Shared with the reindex half
(`class-formations-6-5-5-5-2-3-2-1`), which reuses this definition. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
@[reducible] noncomputable def transportMidTermTopology (hlc : IsLevelCompact A) (j : ℤ) :
    TopologicalSpace
      ((tateComplex (Rep.res (transportEquiv V U hVU).toMonoidHom
        ((A.quotientToInvariants V.toSubgroup).quotientToInvariants
          (quotOfQuot V.toSubgroup U.toSubgroup)))).X j) :=
  tateTermTopo U
    (Rep.res (transportEquiv V U hVU).toMonoidHom
      ((A.quotientToInvariants V.toSubgroup).quotientToInvariants
        (quotOfQuot V.toSubgroup U.toSubgroup)))
    (interCoeffTopology A V U hlc) j

omit [CompactSpace G] [Finite (G ⧸ U.toSubgroup)] in
/-- **Coefficient-layer continuity, forward direction.** The underlying linear map
of `φ.hom = (infTransCoeffIso A V U hVU).hom` — `infTransCoeffLinearEquiv`, the
identity on underlying vectors of `A` — is continuous from the compact
coefficient-layer topology `interCoeffTopology A V U hlc` (on `(A^V)^{U/V}`) to
`wholeCoeffTopology hlc U` (on `A^U`). Both are subspace topologies transported
from `hlc` at the same subgroup (`preimSub V (U/V) = U`, `ChangeCompat.lean`), so
the identity-on-vectors map is a homeomorphism of the coefficient layers. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
theorem transportCoeff_continuous_hom (hlc : IsLevelCompact A) :
    @Continuous _ _ (interCoeffTopology A V U hlc) (wholeCoeffTopology hlc U)
      ⇑(transportCoeffIso A V U hVU).hom.hom := by
  classical
  -- `W = U/V` and its preimage `P = π⁻¹(U/V)`, which equals `U` since `V ≤ U`.
  set W := quotOfQuotOpen V U with hW
  -- `π⁻¹(U/V) = U` (ChangeCompat `comap_quotOfQuot`, needs `V ≤ U`).
  have hPU : preimSub V W = U.toOpenSubgroup := by
    ext x
    rw [mem_preimSub]
    change (QuotientGroup.mk' V.toSubgroup) x ∈ quotOfQuot V.toSubgroup U.toSubgroup ↔
        x ∈ U.toOpenSubgroup
    rw [← Subgroup.mem_comap, comap_quotOfQuot V.toSubgroup U.toSubgroup hVU]
    rfl
  -- Identity-on-vectors transport of the `hlc` layer across a subgroup equality.
  have key : ∀ (P Q : OpenSubgroup G) (hPQ : P = Q),
      @Continuous _ _ (hlc.topology P) (hlc.topology Q)
        (fun a : invSub A P => (⟨(a : A), hPQ ▸ a.2⟩ : invSub A Q)) := by
    rintro P Q rfl
    exact @continuous_id _ (hlc.topology P)
  -- Register the layer topologies as instances so ordinary continuity lemmas apply.
  let τP : TopologicalSpace (invSub A (preimSub V W)) := hlc.topology (preimSub V W)
  let τU : TopologicalSpace (invSub A U.toOpenSubgroup) := hlc.topology U.toOpenSubgroup
  let τI : TopologicalSpace (invSub (A.quotientToInvariants V.toSubgroup) (quotOfQuotOpen V U)) :=
    interCoeffTopology A V U hlc
  -- The domain topology `interCoeffTopology` is induced along `layerEquiv`.
  have htop : interCoeffTopology A V U hlc
      = TopologicalSpace.induced (layerEquiv A V W) (hlc.topology (preimSub V W)) :=
    interLevelCompact_topology A V hlc W
  have hlay : @Continuous _ _ (interCoeffTopology A V U hlc)
      (hlc.topology (preimSub V W)) (layerEquiv A V W) := by
    rw [htop]; exact continuous_induced_dom
  have hψ := key (preimSub V W) U.toOpenSubgroup hPU
  have hfun : ⇑(transportCoeffIso A V U hVU).hom.hom
      = (fun a : invSub A (preimSub V W) =>
          (⟨(a : A), hPU ▸ a.2⟩ : invSub A U.toOpenSubgroup)) ∘ ⇑(layerEquiv A V W) := by
    funext b
    apply Subtype.ext
    rw [Function.comp_apply, layerEquiv_apply_coe]
    exact infTransCoeffIso_hom_hom_apply_coe A V.toSubgroup U.toSubgroup hVU b
  rw [hfun]
  exact hψ.comp hlay

omit [CompactSpace G] [Finite (G ⧸ U.toSubgroup)] in
/-- **Coefficient-layer continuity, inverse direction.** The underlying linear map
of `φ.inv = (infTransCoeffIso A V U hVU).inv` (`infTransCoeffLinearEquiv.symm`,
again the identity on underlying vectors of `A`) is continuous from
`wholeCoeffTopology hlc U` back to `interCoeffTopology A V U hlc`. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
theorem transportCoeff_continuous_inv (hlc : IsLevelCompact A) :
    @Continuous _ _ (wholeCoeffTopology hlc U) (interCoeffTopology A V U hlc)
      ⇑(transportCoeffIso A V U hVU).inv.hom := by
  classical
  set W := quotOfQuotOpen V U with hW
  have hPU : preimSub V W = U.toOpenSubgroup := by
    ext x
    rw [mem_preimSub]
    change (QuotientGroup.mk' V.toSubgroup) x ∈ quotOfQuot V.toSubgroup U.toSubgroup ↔
        x ∈ U.toOpenSubgroup
    rw [← Subgroup.mem_comap, comap_quotOfQuot V.toSubgroup U.toSubgroup hVU]
    rfl
  have key : ∀ (P Q : OpenSubgroup G) (hPQ : P = Q),
      @Continuous _ _ (hlc.topology P) (hlc.topology Q)
        (fun a : invSub A P => (⟨(a : A), hPQ ▸ a.2⟩ : invSub A Q)) := by
    rintro P Q rfl
    exact @continuous_id _ (hlc.topology P)
  let τP : TopologicalSpace (invSub A (preimSub V W)) := hlc.topology (preimSub V W)
  let τU : TopologicalSpace (invSub A U.toOpenSubgroup) := hlc.topology U.toOpenSubgroup
  let τI : TopologicalSpace (invSub (A.quotientToInvariants V.toSubgroup) (quotOfQuotOpen V U)) :=
    interCoeffTopology A V U hlc
  have htop : interCoeffTopology A V U hlc
      = TopologicalSpace.induced (layerEquiv A V W) (hlc.topology (preimSub V W)) :=
    interLevelCompact_topology A V hlc W
  rw [htop]
  refine continuous_induced_rng.mpr ?_
  have hψ := key U.toOpenSubgroup (preimSub V W) hPU.symm
  have hfun : ⇑(layerEquiv A V W) ∘ ⇑(transportCoeffIso A V U hVU).inv.hom
      = (fun a : invSub A U.toOpenSubgroup =>
          (⟨(a : A), hPU.symm ▸ a.2⟩ : invSub A (preimSub V W))) := by
    funext y
    apply Subtype.ext
    rw [Function.comp_apply, layerEquiv_apply_coe]
    have h := infTransCoeffIso_hom_hom_apply_coe A V.toSubgroup U.toSubgroup hVU
      ((transportCoeffIso A V U hVU).inv.hom y)
    rw [Rep.hom_inv_apply] at h
    exact h.symm
  rw [hfun]
  exact hψ

/-- **Identity-coefficient term-map continuity, forward direction.** For every
`i : ℤ`, the degree-`i` component of `tateComplex.map φ.hom` is continuous from
the middle term topology `transportMidTermTopology` to `wholeTermTopology hlc U i`.
Propagates the coefficient continuity `transportCoeff_continuous_hom` through the
Pi/`Finsupp` term tower via `tateTermTopo_continuous_map`. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
theorem tateTransportCoeff_continuous_hom (hlc : IsLevelCompact A) (i : ℤ) :
    @Continuous _ _ (transportMidTermTopology A V U hVU hlc i) (wholeTermTopology hlc U i)
      ⇑((tateComplex.map (transportCoeffIso A V U hVU).hom).f i).hom :=
  tateTermTopo_continuous_map U (transportCoeffIso A V U hVU).hom
    (interCoeffTopology A V U hlc) (wholeCoeffTopology hlc U)
    (interCoeffTopology_isTopologicalAddGroup A V U hlc)
    (wholeCoeffTopology_isTopologicalAddGroup hlc U)
    (transportCoeff_continuous_hom A V U hVU hlc) i

/-- **Identity-coefficient term-map continuity, inverse direction.** For every
`i : ℤ`, the degree-`i` component of `tateComplex.map φ.inv` is continuous from
`wholeTermTopology hlc U i` back to the middle term topology
`transportMidTermTopology`. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
theorem tateTransportCoeff_continuous_inv (hlc : IsLevelCompact A) (i : ℤ) :
    @Continuous _ _ (wholeTermTopology hlc U i) (transportMidTermTopology A V U hVU hlc i)
      ⇑((tateComplex.map (transportCoeffIso A V U hVU).inv).f i).hom :=
  tateTermTopo_continuous_map U (transportCoeffIso A V U hVU).inv
    (wholeCoeffTopology hlc U) (interCoeffTopology A V U hlc)
    (wholeCoeffTopology_isTopologicalAddGroup hlc U)
    (interCoeffTopology_isTopologicalAddGroup A V U hlc)
    (transportCoeff_continuous_inv A V U hVU hlc) i

end CoeffTermContinuity

end CFT.ClassFormations
