/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TransportTermContinuity


/-!
# Part 9: reindex continuity of the relabeling chain iso `relabelTate e B`

This module discharges the *reindex* half of the term-map continuity reduction
set up in `CFT/ClassFormations/TransportTermContinuity.lean`
(`class-formations-6-5-5-5-2-3-2-1`, blueprint.tex `\label{cf:universal-norms-lc}`,
blueprint.tex 7268–7302).

## Setup

With `e := transportEquiv V U hVU : (G ⧸ U) ≃* ((G ⧸ V) ⧸ (U/V))` and
`B := (A.quotientToInvariants V).quotientToInvariants (quotOfQuot V U)` the
intermediate coefficient, the group-relabeling chain iso
`relabelTate e B : tateComplex B ⟶ tateComplex (Rep.res e.toMonoidHom B)`
(`CFT/Foundations/TateGroupIso.lean`) has degree-`i` component that is a *pure
coordinate reindex* on each Tate term:
* `i = (n : ℤ)`: `LinearEquiv.funCongrLeft k B.V (piCongrRight fun _ => e)`
  on the `Pi` term `(Fin n → H) → B.V`, i.e. `f ↦ f ∘ (piCongrRight e)`
  (see `relabelCochains_f_isIso`);
* `i = Int.negSucc m`: `Finsupp.mapDomain.linearEquiv B.V k
  (piCongrRight fun _ => e.symm)` on the `Finsupp` term `(Fin m → H) →₀ B.V`
  (see `relabelChains_f_isIso`).

## Middle term topology

`interMidTermTopology A V U hVU hlc i` is a `Pi` / `Finsupp` topology on
`(tateComplex (Rep.res e.toMonoidHom B)).X i` whose coefficient factor is the
*same* intermediate coefficient topology `interCoeffTopology A V U hlc` used by
`interTermTopology`. (`B.V = (Rep.res e ..).V` on underlying vectors, so the two
factors are defeq.)

## Main results

* `interReindex_continuous_hom` — for every `i : ℤ`, the degree-`i` component of
  `relabelTate e B` is continuous from `interTermTopology A V U hlc i` to
  `interMidTermTopology A V U hVU hlc i`.
* `interReindex_continuous_inv` — its inverse component is continuous the other
  way.

Both are continuous permutations of product / `Finsupp` coordinates, mirroring
the reindex handling inside `wholeTermTopology_continuous_chain_d`
(`CFT/ClassFormations/WholeLayerCompact.lean`).
-/

@[expose] public section

open CategoryTheory Representation TateCohomology

noncomputable section

namespace ClassFieldTheory

universe u

/-! ## Generic coordinate-reindex continuity lemmas -/

/-- Precomposition on a `Pi` type by a fixed reindexing function is continuous
for the product topologies, regardless of the (single) factor topology `tM`. -/
theorem continuous_precomp_pi {ι κ : Type*} {M : Type*} (tM : TopologicalSpace M)
    (σ : κ → ι) :
    @Continuous (ι → M) (κ → M)
      (@Pi.topologicalSpace ι (fun _ => M) (fun _ => tM))
      (@Pi.topologicalSpace κ (fun _ => M) (fun _ => tM))
      (fun f => fun x : κ => f (σ x)) := by
  let := tM
  exact continuous_pi fun x => continuous_apply (σ x)

/-- A `Finsupp` map that is a pure coordinate reindex `(φ f) b = f (σ b)` is
continuous for the topologies induced from the product topology through
`Finsupp.addEquivFunOnFinite`, regardless of the (single) factor topology `tM`. -/
theorem continuous_finsupp_reindex {ι κ : Type*} [Finite ι] [Finite κ]
    {M : Type*} [AddCommMonoid M] (tM : TopologicalSpace M)
    (φ : (ι →₀ M) → (κ →₀ M)) (σ : κ → ι)
    (h : ∀ (f : ι →₀ M) (b : κ), (φ f) b = f (σ b)) :
    @Continuous _ _
      (TopologicalSpace.induced
        (Finsupp.addEquivFunOnFinite : (ι →₀ M) ≃+ (ι → M))
        (@Pi.topologicalSpace ι (fun _ => M) (fun _ => tM)))
      (TopologicalSpace.induced
        (Finsupp.addEquivFunOnFinite : (κ →₀ M) ≃+ (κ → M))
        (@Pi.topologicalSpace κ (fun _ => M) (fun _ => tM)))
      φ := by
  let := tM
  let : TopologicalSpace (ι →₀ M) :=
    TopologicalSpace.induced Finsupp.addEquivFunOnFinite Pi.topologicalSpace
  let : TopologicalSpace (κ →₀ M) :=
    TopologicalSpace.induced Finsupp.addEquivFunOnFinite Pi.topologicalSpace
  refine continuous_induced_rng.mpr ?_
  have hcomp :
      (⇑(Finsupp.addEquivFunOnFinite : (κ →₀ M) ≃+ (κ → M)) ∘ φ)
        = (fun g : ι → M => fun x : κ => g (σ x))
            ∘ ⇑(Finsupp.addEquivFunOnFinite : (ι →₀ M) ≃+ (ι → M)) := by
    funext f b
    exact h f b
  rw [hcomp]
  exact (continuous_precomp_pi tM σ).comp continuous_induced_dom

/-! ## The middle term topology on the relabeled complex -/

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

variable (A : Rep k G) (V U : OpenNormalSubgroup G)
  (hVU : (V : Subgroup G) ≤ (U : Subgroup G))

/-- The intermediate coefficient `B = (A^V)^{U/V}` over `H₂ = (G ⧸ V) ⧸ (U/V)`. -/
local notation3 "Bcoeff" =>
  (A.quotientToInvariants V.toSubgroup).quotientToInvariants
    (quotOfQuot V.toSubgroup U.toSubgroup)

/-- The relabeled coefficient `Rep.res e B` over `H₁ = G ⧸ U`; its underlying
module is defeq to `B.V`. -/
local notation3 "Bres" => Rep.res (transportEquiv V U hVU).toMonoidHom Bcoeff

/-- **Middle term topology.** The `Pi` / `Finsupp` topology on each term of the
relabeled Tate complex `tateComplex (Rep.res e B)` (over `H₁ = G ⧸ U`), whose
coefficient factor is the intermediate coefficient topology
`interCoeffTopology A V U hlc` — the same factor as `interTermTopology`. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
@[reducible] def interMidTermTopology (hlc : IsLevelCompact A) :
    ∀ i : ℤ, TopologicalSpace ((tateComplex Bres).X i)
  | (n : ℕ) =>
      @Pi.topologicalSpace (Fin n → (G ⧸ U.toSubgroup))
        (fun _ => Bres) (fun _ => interCoeffTopology A V U hlc)
  | .negSucc m =>
      TopologicalSpace.induced
        (Finsupp.addEquivFunOnFinite :
          ((Fin m → (G ⧸ U.toSubgroup)) →₀ Bres) ≃+
            ((Fin m → (G ⧸ U.toSubgroup)) → Bres))
        (@Pi.topologicalSpace (Fin m → (G ⧸ U.toSubgroup))
          (fun _ => Bres) (fun _ => interCoeffTopology A V U hlc))

/-! ## Reindex continuity of `relabelTate e B` -/

/-- The degree-`n` reindexing bijection `(Fin n → H₁) ≃ (Fin n → H₂)` along `e`. -/
local notation3 "reindexEquiv" n =>
  Equiv.piCongrRight (fun _ : Fin n => (transportEquiv V U hVU).toEquiv)

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The degree-`n` component of `relabelCochains e B` is the reindexing `funCongrLeft` along
`piCongrRight e`; shared by both reindex-continuity directions. -/
private theorem relabelCochains_f_eq_funCongrLeft (n : ℕ) :
    (relabelCochains (transportEquiv V U hVU) Bcoeff).f n
      = (LinearEquiv.funCongrLeft k _ (reindexEquiv n)).toModuleIso.hom := by
  apply ModuleCat.hom_ext
  simp only [relabelCochains, groupCohomology.cochainsMap_f]
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The degree-`m` component of `relabelChains e B` is `mapDomain` along
`piCongrRight e.symm`; shared by both reindex-continuity directions. -/
private theorem relabelChains_f_eq_mapDomain (m : ℕ) :
    (relabelChains (transportEquiv V U hVU) Bcoeff).f m
      = (Finsupp.mapDomain.linearEquiv _ k
          (Equiv.piCongrRight fun _ : Fin m =>
            (transportEquiv V U hVU).symm.toEquiv)).toModuleIso.hom := by
  apply ModuleCat.hom_ext
  simp only [relabelChains, groupHomology.chainsMap_f,
    resSymmResHom_hom_toLinearMap, Finsupp.mapRange.linearMap_id]
  rfl

/-- The inverse of the degree-`n` component of `relabelTate e B`, as a module iso inverse. -/
private theorem inv_relabelTate_f_ofNat (n : ℕ) :
    CategoryTheory.inv ((relabelTate (transportEquiv V U hVU) Bcoeff).f (n : ℤ))
      = (LinearEquiv.funCongrLeft k _ (reindexEquiv n)).toModuleIso.inv := by
  have hchange :
      CategoryTheory.inv ((relabelTate (transportEquiv V U hVU) Bcoeff).f (n : ℤ))
        = CategoryTheory.inv ((relabelCochains (transportEquiv V U hVU) Bcoeff).f n) := rfl
  rw [hchange]
  apply CategoryTheory.IsIso.inv_eq_of_hom_inv_id
  rw [relabelCochains_f_eq_funCongrLeft]
  exact CategoryTheory.Iso.hom_inv_id _

/-- The inverse of the degree-`(-m-1)` component of `relabelTate e B`, as a module iso inverse. -/
private theorem inv_relabelTate_f_negSucc (m : ℕ) :
    CategoryTheory.inv ((relabelTate (transportEquiv V U hVU) Bcoeff).f (Int.negSucc m))
      = (Finsupp.mapDomain.linearEquiv _ k
          (Equiv.piCongrRight fun _ : Fin m =>
            (transportEquiv V U hVU).symm.toEquiv)).toModuleIso.inv := by
  have hchange :
      CategoryTheory.inv ((relabelTate (transportEquiv V U hVU) Bcoeff).f (Int.negSucc m))
        = CategoryTheory.inv ((relabelChains (transportEquiv V U hVU) Bcoeff).f m) := rfl
  rw [hchange]
  apply CategoryTheory.IsIso.inv_eq_of_hom_inv_id
  rw [relabelChains_f_eq_mapDomain]
  exact CategoryTheory.Iso.hom_inv_id _

/-- **Reindex continuity, forward direction.** For every `i : ℤ`, the degree-`i`
component of `relabelTate e B` is continuous from `interTermTopology A V U hlc i`
to the middle term topology `interMidTermTopology A V U hVU hlc i`. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
theorem interReindex_continuous_hom (hlc : IsLevelCompact A) (i : ℤ) :
    @Continuous _ _ (interTermTopology A V U hlc i)
      (interMidTermTopology A V U hVU hlc i)
      ((relabelTate (transportEquiv V U hVU) Bcoeff).f i).hom := by
  obtain (n | m) := i
  · -- nonnegative degree: `f ↦ f ∘ (piCongrRight e)` on `Pi`
    have hEq := relabelCochains_f_eq_funCongrLeft V U hVU (A := A) n
    have hfun :
        ⇑((relabelTate (transportEquiv V U hVU) Bcoeff).f (n : ℤ)).hom
          = fun (f : (Fin n → _) → _) (x : Fin n → (G ⧸ U.toSubgroup)) =>
              f ((reindexEquiv n) x) := by
      change ⇑((relabelCochains (transportEquiv V U hVU) Bcoeff).f n).hom = _
      rw [hEq]; rfl
    exact @Continuous.congr _ _ (interTermTopology A V U hlc (n : ℤ))
      (interMidTermTopology A V U hVU hlc (n : ℤ)) _ _
      (continuous_precomp_pi (show TopologicalSpace Bres from interCoeffTopology A V U hlc)
        (reindexEquiv n))
      (fun x => (congrFun hfun x).symm)
  · -- strictly negative degree: `mapDomain (piCongrRight e.symm)` on `Finsupp`
    have hEq := relabelChains_f_eq_mapDomain V U hVU (A := A) m
    have hfun :
        ⇑((relabelTate (transportEquiv V U hVU) Bcoeff).f (Int.negSucc m)).hom
          = Finsupp.mapDomain
              (Equiv.piCongrRight fun _ : Fin m => (transportEquiv V U hVU).symm.toEquiv) := by
      change ⇑((relabelChains (transportEquiv V U hVU) Bcoeff).f m).hom = _
      rw [hEq]; rfl
    refine @Continuous.congr _ _ (interTermTopology A V U hlc (Int.negSucc m))
      (interMidTermTopology A V U hVU hlc (Int.negSucc m)) _ _
      (continuous_finsupp_reindex (show TopologicalSpace Bres from interCoeffTopology A V U hlc) _
        (Equiv.piCongrRight fun _ : Fin m =>
          (transportEquiv V U hVU).symm.toEquiv).symm (fun f b => ?_))
      (fun x => (congrFun hfun x).symm)
    exact Finsupp.mapDomain_equiv_apply f b

/-- **Reindex continuity, inverse direction.** For every `i : ℤ`, the inverse of
the degree-`i` component of `relabelTate e B` is continuous from the middle term
topology `interMidTermTopology A V U hVU hlc i` back to
`interTermTopology A V U hlc i`. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
theorem interReindex_continuous_inv (hlc : IsLevelCompact A) (i : ℤ) :
    @Continuous _ _ (interMidTermTopology A V U hVU hlc i)
      (interTermTopology A V U hlc i)
      (CategoryTheory.inv ((relabelTate (transportEquiv V U hVU) Bcoeff).f i)).hom := by
  obtain (n | m) := i
  · have hinv := inv_relabelTate_f_ofNat V U hVU (A := A) n
    have hfun :
        ⇑(CategoryTheory.inv ((relabelTate (transportEquiv V U hVU) Bcoeff).f (n : ℤ))).hom
          = fun (g : (Fin n → (G ⧸ U.toSubgroup)) → _) (y : Fin n → _) =>
              g ((reindexEquiv n).symm y) := by
      rw [hinv]; rfl
    exact @Continuous.congr _ _ (interMidTermTopology A V U hVU hlc (n : ℤ))
      (interTermTopology A V U hlc (n : ℤ)) _ _
      (continuous_precomp_pi (show TopologicalSpace Bres from interCoeffTopology A V U hlc)
        (reindexEquiv n).symm)
      (fun x => (congrFun hfun x).symm)
  · have hinv := inv_relabelTate_f_negSucc V U hVU (A := A) m
    have hfun :
        ⇑(CategoryTheory.inv
              ((relabelTate (transportEquiv V U hVU) Bcoeff).f (Int.negSucc m))).hom
          = Finsupp.mapDomain
              (Equiv.piCongrRight fun _ : Fin m =>
                (transportEquiv V U hVU).symm.toEquiv).symm := by
      rw [hinv]; rfl
    refine @Continuous.congr _ _ (interMidTermTopology A V U hVU hlc (Int.negSucc m))
      (interTermTopology A V U hlc (Int.negSucc m)) _ _
      (continuous_finsupp_reindex (show TopologicalSpace Bres from interCoeffTopology A V U hlc) _
        (Equiv.piCongrRight fun _ : Fin m =>
          (transportEquiv V U hVU).symm.toEquiv).symm.symm (fun f b => ?_))
      (fun x => (congrFun hfun x).symm)
    exact Finsupp.mapDomain_equiv_apply f b

/-! ## Assembly: term-map continuity of the transport chain iso

Combines the reindex half (`interReindex_continuous_hom` / `_inv`, this file) with
the identity-coefficient half (`tateTransportCoeff_continuous_hom` / `_inv`,
`TransportTermContinuity.lean`) through the shared middle Pi/`Finsupp` topology
(`interMidTermTopology` = `transportMidTermTopology`, defeq), using the
factorization `f.hom = relabelTate e B ≫ tateComplex.map φ.hom` of
`transportTateIso = tateComplexIsoOfCompatiblePair e φ`. Discharges the two
sorries of `class-formations-6-5-5-5-2-3` (`tateTransportTerm_continuous_hom` /
`_inv`). -/

/-- **Term-map continuity, forward direction.** For every `i : ℤ`, the degree-`i`
chain component of `f.hom` is continuous from `interTermTopology A V U hlc i` to
`wholeTermTopology hlc U i`. Composes the reindex continuity with the
identity-coefficient continuity through the middle term topology. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
theorem tateTransportTerm_continuous_hom (hlc : IsLevelCompact A) (i : ℤ) :
    @Continuous _ _ (interTermTopology A V U hlc i) (wholeTermTopology hlc U i)
      ((transportTateIso A V U hVU).hom.f i).hom := by
  have hcont := @Continuous.comp _ _ _
    (interTermTopology A V U hlc i)
    (interMidTermTopology A V U hVU hlc i)
    (wholeTermTopology hlc U i) _ _
    (tateTransportCoeff_continuous_hom A V U hVU hlc i)
    (interReindex_continuous_hom A V U hVU hlc i)
  exact @Continuous.congr _ _ (interTermTopology A V U hlc i) (wholeTermTopology hlc U i)
    _ _ hcont (fun x => rfl)

-- BUMP: A.1 — flexibility / restricted-deflation `eqToHom` seams need the pre-v4.35 defeq check;
-- Mathlib's knob.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Term-map continuity, inverse direction.** For every `i : ℤ`, the degree-`i`
chain component of `f.symm.hom` is continuous from `wholeTermTopology hlc U i` to
`interTermTopology A V U hlc i`. Composes the inverse coefficient continuity with
the inverse reindex continuity through the middle term topology. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
theorem tateTransportTerm_continuous_inv (hlc : IsLevelCompact A) (i : ℤ) :
    @Continuous _ _ (wholeTermTopology hlc U i) (interTermTopology A V U hlc i)
      ((transportTateIso A V U hVU).symm.hom.f i).hom := by
  -- Compose inverse coefficient (`whole → transportMid = interMid`) with inverse
  -- reindex (`interMid → interTerm`) through the shared middle topology.
  -- `f.symm.hom.f i = (tateComplex.map φ.inv).f i ≫ inv ((relabelTate e B).f i)`
  -- (using `(inv F).f i = inv (F.f i)` on the reindex half).
  have hrel : ((relabelTateIso (transportEquiv V U hVU) Bcoeff).inv).f i
      = CategoryTheory.inv ((relabelTate (transportEquiv V U hVU) Bcoeff).f i) := by
    rw [relabelTateIso, asIso_inv]
    exact (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℤ) i).map_inv
      (relabelTate (transportEquiv V U hVU) Bcoeff)
  have hfacf : (transportTateIso A V U hVU).symm.hom.f i
      = (tateComplex.map (transportCoeffIso A V U hVU).inv).f i ≫
        CategoryTheory.inv ((relabelTate (transportEquiv V U hVU) Bcoeff).f i) := by
    have h1 : (transportTateIso A V U hVU).symm.hom.f i
        = (tateComplex.map (transportCoeffIso A V U hVU).inv).f i ≫
          ((relabelTateIso (transportEquiv V U hVU) Bcoeff).inv).f i := by
      simp only [transportTateIso, tateComplexIsoOfCompatiblePair, Iso.symm_hom,
        Iso.trans_inv, Functor.mapIso_inv, tateComplexFunctor_map,
        HomologicalComplex.comp_f]
    rw [h1, hrel]
  have hcont := @Continuous.comp _ _ _
    (wholeTermTopology hlc U i)
    (interMidTermTopology A V U hVU hlc i)
    (interTermTopology A V U hlc i) _ _
    (interReindex_continuous_inv A V U hVU hlc i)
    (tateTransportCoeff_continuous_inv A V U hVU hlc i)
  refine @Continuous.congr _ _ (wholeTermTopology hlc U i) (interTermTopology A V U hlc i)
    _ _ hcont (fun x => ?_)
  rw [hfacf]
  rfl

end ClassFieldTheory

end
