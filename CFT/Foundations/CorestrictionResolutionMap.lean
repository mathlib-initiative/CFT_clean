/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual: see gate p15-finite-refactor-1-2-gate (2026-07-25).
import CFT.Foundations.CorestrictionBar
import CFT.Foundations.CorestrictionTransfer
import CFT.Foundations.ShapiroGlue

set_option backward.isDefEq.respectTransparency false

/-!
# Foundations: the resolution-level corestriction `corResolutionMap = N ∘ (- ∘ τ)`

Final assembly of the corrected route-B substrate for the transversal-independence
homotopy (blueprint.tex `\label{foundations:cor}`, remark: independence of the
choice of coset representatives).

For an open (finite-index) subgroup `H ⊆ G`, a `G`-module `A`, and a right-coset
section `rep : Quotient (rightRel H) → G` (`hrep : ∀ q, Quotient.mk _ (rep q) = q`)
this file assembles the two ingredients

* `corBarTau H rep hrep` (`CorestrictionBar.lean`), the section-dependent coset
  comparison `k[H]`-chain map `Rep.res H.subtype (barComplex k G) ⟶ barComplex k H`;
* `corHomNormComplex A H rep hrep` (`CorestrictionTransfer.lean`), the transfer
  norm `N_{G/H}` as a chain map of Hom-complexes
  `(res barComplex k G).linearYonedaObj k (res A) ⟶ (barComplex k G).linearYonedaObj k A`

into the **resolution-level corestriction chain map**

  `corResolutionMap A H rep hrep :`
  `(barComplex k H).linearYonedaObj k (res A) ⟶ (barComplex k G).linearYonedaObj k A`,

the composite `corHomNormComplex ∘ (- ∘ corBarTau)`: precompose a Hom-cochain with
the coset comparison `τ` (contravariant `linearYonedaObj` functoriality
`corBarTauPrecomp`), then apply the transfer norm `N` degreewise.

The identification of this resolution-level map with the explicit inhomogeneous
coset-transfer cochain map `corCochainMap'` (`Corestriction.lean`), transported
across `groupCohomology.inhomogeneousCochainsIso` on both ends, is stated as
`corResolutionMap_eq_corCochainMap'`; its degree-by-degree `freeLift`/basis proof
against the running-coset `corArgs'` tuples is deferred to the proof child.

-- blueprint.tex foundations:cor (remark: independence of the choice of coset representatives)

## Reuse

* `CFT.Foundations.corBarTau` / `corBarComponent` / `corBarComponent_hom_single`
  (`CorestrictionBar.lean`) — ingredient (a), the coset comparison chain map `τ`.
* `CFT.Foundations.corHomNormComplex` / `corHomNorm` / `corHomNorm_hom_apply`
  (`CorestrictionTransfer.lean`) — ingredient (b), the transfer norm `N` as a chain
  map of Hom-complexes.
* `CFT.Foundations.corCochainMap'` / `corCochain'` / `corCochain'_hom_apply`
  (`Corestriction.lean`) — the explicit inhomogeneous coset-transfer cochain map.
* `ChainComplex.linearYonedaObj`, `HomologicalComplex.unopFunctor`,
  `groupCohomology.inhomogeneousCochainsIso` (Mathlib).
-/

open CategoryTheory Opposite QuotientGroup

namespace CFT.Foundations

universe u

variable {G : Type u} [Group G] {k : Type u} [CommRing k]
variable (A : Rep k G) (H : Subgroup G) [Fintype (G ⧸ H)]
variable (rep : Quotient (QuotientGroup.rightRel H) → G)
  (hrep : ∀ q, Quotient.mk _ (rep q) = q)

-- blueprint.tex foundations:cor (remark: precompose a Hom-cochain with the coset comparison `τ`)
/-- The contravariant precomposition chain map on `linearYonedaObj` induced by the
coset comparison chain map `corBarTau : res (barComplex k G) ⟶ barComplex k H`, at
fixed coefficient `Rep.res H.subtype A`.  In degree `i` it sends a Hom-cochain
`g : (barComplex k H).X i ⟶ res A` to `(corBarTau).f i ≫ g`; it is the
complex-variable functoriality of `ChainComplex.linearYonedaObj`, namely
`((linearYoneda k (Rep k H)).obj (res A)).rightOp` applied by
`mapHomologicalComplex` to `corBarTau` and then `unop`'d. -/
noncomputable def corBarTauPrecomp :
    (Rep.barComplex k H).linearYonedaObj k (Rep.res H.subtype A) ⟶
      ChainComplex.linearYonedaObj
        (((Rep.resFunctor H.subtype).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          (Rep.barComplex k G)) k (Rep.res H.subtype A) :=
  (HomologicalComplex.unopFunctor _ _).map
    ((((linearYoneda k (Rep k H)).obj (Rep.res H.subtype A)).rightOp.mapHomologicalComplex
        (ComplexShape.down ℕ)).map (corBarTau H rep hrep)).op

omit [Fintype (G ⧸ H)] in
/-- The degree-`i` component of `corBarTauPrecomp` is precomposition by the coset
comparison component `corBarComponent`. -/
@[simp] theorem corBarTauPrecomp_f (i : ℕ) (g : (Rep.barComplex k H).X i ⟶ Rep.res H.subtype A) :
    (corBarTauPrecomp A H rep hrep).f i g = corBarComponent H rep hrep i ≫ g :=
  rfl

-- blueprint.tex foundations:cor (remark: independence of the choice of coset representatives)
/-- **The resolution-level corestriction chain map** `N_{G/H} ∘ (- ∘ τ)`.  It is the
composite of the contravariant precomposition by the coset comparison `τ`
(`corBarTauPrecomp`) with the transfer-norm chain map `N_{G/H}`
(`corHomNormComplex`):

  `(barComplex k H).linearYonedaObj k (res A) ⟶ (barComplex k G).linearYonedaObj k A`.

Across `groupCohomology.inhomogeneousCochainsIso` on both ends this recovers the
explicit inhomogeneous coset-transfer cochain map `corCochainMap'`
(`corResolutionMap_eq_corCochainMap'`), so on cohomology it induces the
corestriction `cor A H n`. -/
noncomputable def corResolutionMap :
    (Rep.barComplex k H).linearYonedaObj k (Rep.res H.subtype A) ⟶
      (Rep.barComplex k G).linearYonedaObj k A :=
  corBarTauPrecomp A H rep hrep ≫ corHomNormComplex A H rep hrep

/-- The degree-`i` component of `corResolutionMap` sends a Hom-cochain
`g : (barComplex k H).X i ⟶ res A` to the transfer norm of its precomposition with
the coset comparison, `N_{G/H} (corBarComponent i ≫ g)`. -/
@[simp] theorem corResolutionMap_f (i : ℕ) (g : (Rep.barComplex k H).X i ⟶ Rep.res H.subtype A) :
    (corResolutionMap A H rep hrep).f i g
      = corHomNorm A H rep hrep ((Rep.barComplex k G).X i)
          (corBarComponent H rep hrep i ≫ g) := by
  simp only [corResolutionMap, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply, corBarTauPrecomp_f]
  rfl

-- blueprint.tex foundations:cor (remark: the coset formula does not depend on the resolution model)
/-- **Identification of the resolution-level corestriction with the inhomogeneous
coset-transfer cochain map.**  Transported across
`groupCohomology.inhomogeneousCochainsIso` on both ends — the `H`-side with
coefficients `Rep.res H.subtype A`, the `G`-side with coefficients `A` — the
resolution-level map `corResolutionMap = N_{G/H} ∘ (- ∘ τ)` equals the explicit
inhomogeneous coset-transfer cochain map `corCochainMap' A rep hrep`.

The proof is the degree-by-degree `freeLift`/basis computation matching the transfer
norm of the coset comparison against the running-coset `corArgs'` tuples; it is
deferred to the proof child. -/
theorem corResolutionMap_eq_corCochainMap' :
    (groupCohomology.inhomogeneousCochainsIso (Rep.res H.subtype A)).hom
        ≫ corResolutionMap A H rep hrep
        ≫ (groupCohomology.inhomogeneousCochainsIso A).inv
      = corCochainMap' A rep hrep := by
  -- It suffices to prove the `.hom`-transposed square
  --   `iso_res.hom ≫ corResolutionMap = corCochainMap' ≫ iso_A.hom`
  -- since composing on the right with `iso_A.inv` cancels the `iso_A.hom` factor.
  have key :
      (groupCohomology.inhomogeneousCochainsIso (Rep.res H.subtype A)).hom
          ≫ corResolutionMap A H rep hrep
        = corCochainMap' A rep hrep
            ≫ (groupCohomology.inhomogeneousCochainsIso A).hom := by
    refine HomologicalComplex.hom_ext _ _ (fun i => ?_)
    refine ModuleCat.hom_ext (LinearMap.ext (fun y => ?_))
    -- Evaluation of `inhomogeneousCochainsIso.hom.f i` (a `freeLift` morphism) on the standard
    -- bar generator recovers the defining function, on both the `H`-side and the `G`-side.
    have evalH : ∀ (w : (Fin i → H) → (Rep.res H.subtype A)) (j : Fin i → H),
        Rep.Hom.hom (ModuleCat.Hom.hom
            ((groupCohomology.inhomogeneousCochainsIso (Rep.res H.subtype A)).hom.f i) w)
            (Finsupp.single j (MonoidAlgebra.single 1 1)) = w j :=
      fun w j =>
        congrFun (LinearEquiv.apply_symm_apply
          (Rep.freeLiftLEquiv k H (Fin i → H) (Rep.res H.subtype A)) w) j
    have evalG : ∀ (w : (Fin i → G) → A) (τ : Fin i → G),
        Rep.Hom.hom (ModuleCat.Hom.hom
            ((groupCohomology.inhomogeneousCochainsIso A).hom.f i) w)
            (Finsupp.single τ (MonoidAlgebra.single 1 1)) = w τ :=
      fun w τ =>
        congrFun (LinearEquiv.apply_symm_apply
          (Rep.freeLiftLEquiv k G (Fin i → G) A) w) τ
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    -- `w := iso_res.hom.f i y`, the `H`-side `freeLift` morphism attached to `y`.
    set w := ModuleCat.Hom.hom
        ((groupCohomology.inhomogeneousCochainsIso (Rep.res H.subtype A)).hom.f i) y with hw
    -- Both sides are `k[G]`-homs `free k G (Fin i → G) ⟶ A`; compare on bar generators.
    apply Rep.free_ext
    intro τ
    -- LHS: unfold the resolution-level corestriction as the transfer norm of the coset
    -- comparison, then evaluate.
    rw [corResolutionMap_f, corHomNorm_hom_apply, corHomNormLin_apply, evalG,
      show (corCochainMap' A rep hrep).f i = corCochain' A rep hrep i from rfl,
      corCochain'_hom_apply]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    congr 1
    -- `P.ρ (rep q) (single τ (single 1 1)) = single τ (single (rep q) 1)`
    have hρ : ((Rep.barComplex k G).X i).ρ (rep q)
            (Finsupp.single τ (MonoidAlgebra.single 1 1))
          = Finsupp.single τ (MonoidAlgebra.single (rep q) 1) := by
      change (Rep.free k G (Fin i → G)).ρ (rep q)
          (Finsupp.single τ (MonoidAlgebra.single 1 1)) = _
      rw [Representation.free_single_single]; simp
    rw [hρ, Rep.comp_apply, corBarComponent_hom_single, hw, evalH]
  calc
    (groupCohomology.inhomogeneousCochainsIso (Rep.res H.subtype A)).hom
          ≫ corResolutionMap A H rep hrep
          ≫ (groupCohomology.inhomogeneousCochainsIso A).inv
        = ((groupCohomology.inhomogeneousCochainsIso (Rep.res H.subtype A)).hom
            ≫ corResolutionMap A H rep hrep)
            ≫ (groupCohomology.inhomogeneousCochainsIso A).inv := by
          rw [Category.assoc]
      _ = (corCochainMap' A rep hrep
            ≫ (groupCohomology.inhomogeneousCochainsIso A).hom)
            ≫ (groupCohomology.inhomogeneousCochainsIso A).inv := by rw [key]
      _ = corCochainMap' A rep hrep := by
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

section SectionIndependenceHomotopy

-- blueprint.tex foundations:cor (remark: independence of the choice of coset representatives)
omit [Fintype (G ⧸ H)] in
/-- **`corBarTau` lifts `𝟙` on the trivial module `k`.**  The full comparison-map
condition of `ProjectiveResolution.liftHomotopy` (with `P = shRes H`,
`Q = barResolution k H`, and coefficient map `𝟙 (Rep.trivial k H k)`), namely
`corBarTau ≫ Q.π = P.π ≫ (single₀).map (𝟙)`.  A morphism into a `single₀` complex
is determined by its degree-`0` component (`to_single_hom_ext`), where it reduces to
the already-proven degree-`0` augmentation compatibility `corBarComponent_zero_comp_π`
(mirroring `barChangeOfGroupChainMap_lifts_id`). -/
theorem corBarTau_comp_π :
    corBarTau H rep hrep ≫ (Rep.barResolution k H).π
      = (shRes H).π ≫ (ChainComplex.single₀ (Rep k ↥H)).map (𝟙 (Rep.trivial k ↥H k)) := by
  apply HomologicalComplex.to_single_hom_ext (j := 0)
  have hL : (corBarTau H rep hrep ≫ (Rep.barResolution k ↥H).π).f 0
      = corBarComponent H rep hrep 0 ≫ (Rep.barResolution k ↥H).π.f 0 := rfl
  have hR : ((shRes H).π ≫ (ChainComplex.single₀ (Rep k ↥H)).map
        (𝟙 (Rep.trivial k ↥H k))).f 0 = (shRes H).π.f 0 := by
    simp
  rw [hL, hR, corBarComponent_zero_comp_π]
  simp only [shRes, Functor.mapProjectiveResolution_π, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
  rfl

variable (rep' : Quotient (QuotientGroup.rightRel H) → G)
  (hrep' : ∀ q, Quotient.mk _ (rep' q) = q)

-- blueprint.tex foundations:cor (remark: independence of the choice of coset representatives)
/-- **Resolution-level homotopy between the coset-comparison chain maps for two
sections.**  Both `corBarTau rep` and `corBarTau rep'` are comparison maps of the
`H`-projective resolutions `shRes H` and `barResolution k H` lifting `𝟙` on
`Rep.trivial k H k` (`corBarTau_comp_π`), so `ProjectiveResolution.liftHomotopy`
produces a homotopy between them. -/
noncomputable def corBarTau_homotopy :
    Homotopy (corBarTau (k := k) H rep hrep) (corBarTau (k := k) H rep' hrep') := by
  refine ProjectiveResolution.liftHomotopy (𝟙 (Rep.trivial k ↥H k))
    (P := shRes H) (Q := Rep.barResolution k ↥H)
    (corBarTau H rep hrep) (corBarTau H rep' hrep') ?_ ?_
  · exact corBarTau_comp_π H rep hrep
  · exact corBarTau_comp_π H rep' hrep'

-- blueprint.tex foundations:cor (remark: independence of the choice of coset representatives)
/-- **The resolution-level homotopy carried through the contravariant Hom functor.**
Applying the additive functor `((linearYoneda k (Rep k H)).obj (res A)).rightOp` to
`corBarTau_homotopy` (via `Functor.mapHomotopy`) and then `unop`ping
(`Homotopy.unop`) transports the homotopy across the exact functor stack that
defines `corBarTauPrecomp`, yielding
`Homotopy (corBarTauPrecomp rep) (corBarTauPrecomp rep')`. -/
noncomputable def corBarTauPrecomp_homotopy :
    Homotopy (corBarTauPrecomp A H rep hrep) (corBarTauPrecomp A H rep' hrep') :=
  Homotopy.unop
    ((((linearYoneda k (Rep k ↥H)).obj (Rep.res H.subtype A)).rightOp).mapHomotopy
      (corBarTau_homotopy H rep hrep rep' hrep'))

end SectionIndependenceHomotopy

section GroupCohomologyIsoComparison

open groupCohomology

-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) / foundations:shapiro (Prop. 1.13)
omit [Fintype (G ⧸ H)] in
/-- **The comparison half of the Route-A corestriction identity.**  For the
restricted bar resolution `shRes H` and the `H`-module `B := Rep.res H.subtype A`,
the forward comparison isomorphism `groupCohomologyIso B n (shRes H)` (identifying
`Hⁿ(H, B)` with the homology of `Hom(shRes H, B)`) is realised on `homologyMap`
by the coset-comparison precomposition chain map
`Ψ = (inhomogeneousCochainsIso B).hom ≫ corBarTauPrecomp`.

Proof: `groupCohomologyIso = groupCohomologyIsoExt ≪≫ (shRes H).isoExt`, and
`groupCohomologyIsoExt B n = (isoOfQuasiIsoAt (inhomogeneousCochainsIso B).hom n)
≪≫ (barResolution.extIso k H B n).symm`.  The `isoOfQuasiIsoAt` hom is
`homologyMap (inhomogeneousCochainsIso B).hom n`, and the remaining factor
`(barResolution.extIso k H B n).inv ≫ ((shRes H).isoExt n B).hom` is exactly
`isoExt_comparison_eq_homologyMap` for the two `H`-projective resolutions
`shRes H` and `barResolution k ↥H`, along the coset comparison chain map
`corBarTau` (which lifts `𝟙` on the trivial module, `corBarTau_comp_π`).  Note
`barResolution.extIso k ↥H B n` is defeq to `(barResolution k ↥H).isoExt n B` and
`corBarTauPrecomp A H (corRep H) (corRep_spec H)` is defeq to
`linYonedaPrecomp (shRes H) (barResolution k ↥H) (corBarTau H (corRep H) (corRep_spec H)) B`. -/
theorem groupCohomologyIso_hom_eq_corBarTauPrecomp (n : ℕ) :
    (groupCohomologyIso (Rep.res H.subtype A) n (shRes H)).hom
      = HomologicalComplex.homologyMap
          ((groupCohomology.inhomogeneousCochainsIso (Rep.res H.subtype A)).hom
            ≫ corBarTauPrecomp A H (corRep H) (corRep_spec H)) n := by
  set B := Rep.res H.subtype A with hB
  -- The coset comparison lifts the identity: degree-0 augmentation compatibility.
  have hshRes : (shRes H).π.f 0
      = (Rep.resFunctor H.subtype).map ((Rep.barResolution k G).π.f 0) := by
    simp only [shRes, Functor.mapProjectiveResolution_π, HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_map_f,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
    rfl
  have comm : (corBarTau H (corRep H) (corRep_spec H)).f 0 ≫ (Rep.barResolution k ↥H).π.f 0
      = (shRes H).π.f 0 :=
    (corBarComponent_zero_comp_π H (corRep H) (corRep_spec H)).trans hshRes.symm
  -- Ext resolution-comparison for `shRes H` vs `barResolution k ↥H` along `corBarTau`.
  have hcomp := isoExt_comparison_eq_homologyMap (R := k)
    (shRes H) (Rep.barResolution k ↥H) (corBarTau H (corRep H) (corRep_spec H)) comm B n
  rw [HomologicalComplex.homologyMap_comp]
  simp only [groupCohomologyIso, groupCohomologyIsoExt, Iso.trans_hom, Iso.symm_hom,
    isoOfQuasiIsoAt_hom, Category.assoc]
  exact congr_arg₂ (· ≫ ·) rfl hcomp

end GroupCohomologyIsoComparison

end CFT.Foundations
