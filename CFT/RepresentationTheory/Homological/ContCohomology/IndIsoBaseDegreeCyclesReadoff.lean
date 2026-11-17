/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.IndIsoBaseDegree

public import CFT.RepresentationTheory.Homological.ContCohomology.RestrictedBarResolution

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyIndIsoBaseCoinvariants

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyMackeyCoinvariantsBaseChar

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroGlueHomology

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroGlue


/-!
# Cycles-level degree-`0` Shapiro read-off: `cyclesMap` of the Shapiro chain map ↦ `indCoinvReadoff`

ROUTE-(B) prerequisite for the base-degree Shapiro read-off parent
`profinite-cohom-18-2-4-1-1-1-3-2-1-2-2-2-1-1-1-3-2-2-1-2-1-2-1-2-1` (read its
`notes:`).  This is the *cycles-level* half of the base-degree Shapiro
identification: no homology-object element naming is required, the whole
computation lives at the level of `cycles _ 0` and the underlying degree-`0`
modules.

For a group `G`, a subgroup `S ≤ G`, and `A' : Rep k S`, let

    P    := (Rep.resFunctor S.subtype).mapProjectiveResolution (Rep.barResolution k G)
    F    := (groupHomology.inhomogeneousChainsIso (Rep.ind S.subtype A')).hom ≫
              (groupHomology.coinvariantsTensorResProjectiveResolutionIso S A'
                (Rep.barResolution k G)).inv

be the restricted bar resolution `P` of `Rep.trivial k S k` and the degree-`0`
Shapiro chain map `F : inhomogeneousChains (ind S.subtype A') ⟶
P.complex.coinvariantsTensorObj A'`.

The parent's ROUTE-(A) glue
(`TateCohomology.homologyπ_comp_groupHomologyIso_inv_H0Iso`) is stated for an
arbitrary projective resolution together with an identity-covering comparison
chain map to the *bar resolution of `S`*.  Its explicit cycles → coinvariants
read-off is therefore, for `P` above,

    <explicitReadoffA>
      := HomologicalComplex.cyclesMap (mapHCφ) 0
           ≫ (HomologicalComplex.cyclesMap (inhomogeneousChainsIso A').inv 0
               ≫ (cyclesIso₀ A').hom ≫ (coinvariantsMk k S).app A')

where `φ := ProjectiveResolution.lift (𝟙 _) P (barResolution k S)` is the
identity-covering comparison chain map from the restricted bar resolution to the
intrinsic bar resolution of `S`, and `mapHCφ` is its `coinvariantsTensor`-image.
(The task's `notes:` write `<explicitReadoffA>` with the leading `cyclesMap mapHCφ`
transport suppressed; that transport is *necessary* for the read-off to typecheck,
since `cyclesMap F 0` lands over the restricted bar resolution `P` while the
degree-`0` bar comparison `barResolution_homologyπ_comp_groupHomologyIso_inv_H0Iso`
reads off cycles over the *intrinsic* `barResolution k S`.)

## Main result

* `ContinuousCohomology.indShapiroCyclesReadoff` : the degree-`0` cycles-level
  Shapiro coordinate read-off equals `indCoinvReadoff`, i.e.
  `<explicitReadoffA> (cyclesMap F 0 ((cyclesIso₀ (ind S.subtype A')).inv z))
     = indCoinvReadoff S A' z`.

## Reuse

`Rep.coinvariantsTensorIndIso` / `coinvariantsTensorIndHom_mk_tmul_indVMk` /
`Rep.ind` / `IndV.mk` (Mathlib `RepresentationTheory/Induced.lean`);
`groupHomology.inhomogeneousChainsIso` /
`coinvariantsTensorResProjectiveResolutionIso` (Mathlib `Shapiro.lean` /
`Basic.lean`); `groupHomology.cyclesIso₀` / `HomologicalComplex.cyclesMap`
(Mathlib `LowDegree.lean` / homology API); the ROUTE-(A) glue
`TateCohomology.barResolution_homologyπ_comp_groupHomologyIso_inv_H0Iso` and the
parent-module `indCoinvReadoff` / `indCoinvReadoff_indVMk`.

-- blueprint.tex foundations:shapiro (Prop 1.13); profinite-cohom:functor-limit (b)
-/

@[expose] public section

open CategoryTheory Rep Representation groupHomology Finsupp TensorProduct

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [DecidableEq G]
    (S : Subgroup G) [DecidableEq ↥S] (A' : Rep.{u} k S)

-- The restricted bar resolution `Res(S)(barResolution k G)` of `Rep.trivial k ↥S k`
-- is `restrictedBarResolution S`, reused from the shared low module
-- `ContinuousCohomology.RestrictedBarResolution` (single source of truth, also
-- used by the degree-`1` `HomologyRestrictionShapiroBarBridge.lean`).

/-- The degree-`0` Shapiro chain map `inhomogeneousChains (Ind_S^G A') ⟶
(Res(S) barResolution).coinvariantsTensorObj A'`. -/
noncomputable abbrev indShapiroChainMap :
    inhomogeneousChains (Rep.ind.{_, _, _, u} S.subtype A') ⟶
      (restrictedBarResolution S).complex.coinvariantsTensorObj A' :=
  (groupHomology.inhomogeneousChainsIso (Rep.ind.{_, _, _, u} S.subtype A')).hom
    ≫ (groupHomology.coinvariantsTensorResProjectiveResolutionIso S A'
        (Rep.barResolution k G)).inv

-- The identity-covering comparison chain map from the restricted bar resolution
-- to the intrinsic `Rep.barResolution k ↥S` is `restrictedBarComparison S`, reused
-- from the shared low module `ContinuousCohomology.RestrictedBarResolution`
-- (single source of truth, also used by `HomologyRestrictionShapiroBarBridge.lean`).

/-- The `coinvariantsTensor`-image (at coefficient `A'`) of the comparison chain
map `restrictedBarComparison`. -/
noncomputable abbrev indShapiroComparisonMap :
    (restrictedBarResolution S).complex.coinvariantsTensorObj A' ⟶
      HomologicalComplex.coinvariantsTensorObj A' (barComplex k ↥S) :=
  ((((Rep.coinvariantsTensor k ↥S).obj A').mapHomologicalComplex
      (ComplexShape.down ℕ)).map (restrictedBarComparison S))

omit [DecidableEq G] [DecidableEq ↥S] in
/-- The comparison lift `restrictedBarComparison` covers the identity augmentation. -/
theorem indShapiroComparison_comm :
    (restrictedBarComparison S).f 0 ≫ (Rep.barResolution k ↥S).π.f 0
      = (restrictedBarResolution S).π.f 0 := by
  have h := ProjectiveResolution.lift_commutes_zero (𝟙 (Rep.trivial k ↥S k))
    (restrictedBarResolution S) (Rep.barResolution k ↥S)
  -- BUMP (A.1): `simpa using h` no longer bridges the trailing `≫ 𝟙 _`; close by a term.
  exact h.trans (Category.comp_id _)

/-! ### STEP 2 helper lemmas: the pure module-level degree-`0` read-off.

The residual goal after STEP 1 is a composite of eight `k`-linear maps applied to
`z : (Ind_S^G A')_V`.  We package it as the linear map `indReadoffFull` and
identify it with `indCoinvReadoff` on `IndV.mk`-generators, computing the composite
layer by layer (`indStepCycles` → `indStepChains` → `indStepShapiro` →
`indStepComparison` → `indReadoffMk`) and discharging the residual group-coordinate
coefficient by the total bar augmentation (`augTot`) via the comparison lift's
augmentation compatibility (`indShapiroComparison_comm`). -/

section AugTot
variable {H : Type u}

/-- The total degree-`0` bar augmentation `∑ single c (single g r) ↦ ∑ r`. -/
-- BUMP (B.1): the inner layer of the `Rep.free` carrier is `MonoidAlgebra k H`; the
-- coefficient functional is precomposed with `MonoidAlgebra.coeffLinearEquiv`.
noncomputable def augTot : ((Fin 0 → H) →₀ MonoidAlgebra k H) →ₗ[k] k :=
  Finsupp.lsum (R := k) k (fun _ : Fin 0 → H =>
    Finsupp.linearCombination k (fun _ : H => (1:k)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)

theorem augTot_single (i : Fin 0 → H) (g : H) (r : k) :
    augTot (Finsupp.single i (MonoidAlgebra.single g r)) = r := by
  rw [augTot]
  simp [Finsupp.linearCombination_single]

variable [Group H]

/-- The bar augmentation on a general degree-`0` generator `single c (single g r) ↦ r`
(generalises `barResolution_augmentation_single` from `r = 1`, `g = 1`). -/
theorem barAug_gen (c : Fin 0 → H) (g : H) (r : k) :
    ((Rep.barResolution k H).π.f 0).hom (single c (MonoidAlgebra.single g r)) = r := by
  have e1 : single c (MonoidAlgebra.single g r)
      = r • ((Rep.barResolution k H).complex.X 0).ρ g
          (single c (MonoidAlgebra.single (1:H) (1:k))) := by
    symm
    change r • (((Rep.barComplex k H).X 0).ρ g) (single c (MonoidAlgebra.single (1:H) (1:k)))
      = single c (MonoidAlgebra.single g r)
    simp [Rep.free, Finsupp.smul_single]
  -- BUMP (A.1): instantiate `hom_comm_apply` explicitly so the carrier of the generator is
  -- unified at default transparency.
  have h2 := Rep.hom_comm_apply ((Rep.barResolution k H).π.f 0) g
    (single c (MonoidAlgebra.single (1:H) (1:k)))
  rw [e1, map_smul, h2, TateCohomology.barResolution_augmentation_single]
  change r • (1:k) = r
  rw [smul_eq_mul, mul_one]

/-- `augTot` equals the degree-`0` bar augmentation `(barResolution k H).π.f 0`. -/
theorem augTot_eq_barPi (w : ((Fin 0 → H) →₀ MonoidAlgebra k H)) :
    augTot w = ((Rep.barResolution k H).π.f 0).hom w := by
  induction w using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact (map_zero _).symm
  | add w1 w2 h1 h2 => rw [map_add, h1, h2]; exact (map_add _ _ _).symm
  | single c v =>
    induction v using MonoidAlgebra.induction_linear with
    | zero => rw [Finsupp.single_zero, map_zero]; exact (map_zero _).symm
    | add v1 v2 hv1 hv2 =>
      rw [Finsupp.single_add, map_add, hv1, hv2]; exact (map_add _ _ _).symm
    | single g r => rw [augTot_single, barAug_gen]

end AugTot

omit [DecidableEq G] [DecidableEq ↥S] in
/-- Degree-`0` `iCycles`-of-`cyclesIso₀⁻¹` read-off: `single default w`. -/
theorem indStepCycles (w : (Rep.ind S.subtype A').V) :
    (HomologicalComplex.iCycles (inhomogeneousChains (Rep.ind S.subtype A')) 0).hom
        ((groupHomology.cyclesIso₀ (Rep.ind S.subtype A')).inv.hom w)
      = Finsupp.single default w := by
  have hc := congrArg (fun m => ModuleCat.Hom.hom m w)
    (groupHomology.cyclesIso₀_inv_comp_iCycles (Rep.ind S.subtype A'))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
  rw [hc]
  simp only [groupHomology.chainsIso₀, LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom]
  rfl

omit [DecidableEq G] in
/-- Degree-`0` `inhomogeneousChainsIso.hom` read-off on `single default w`
(stated for a general `B : Rep k G` so the unfolding stays cheap; instantiated at
`B = Ind_S^G A'`). -/
theorem indStepChains (B : Rep.{u} k G) (w : B.V) :
    ((groupHomology.inhomogeneousChainsIso B).hom.f 0).hom
        (Finsupp.single default w)
      = Coinvariants.mk _ (w ⊗ₜ[k] single default (MonoidAlgebra.single (1:G) (1:k))) := by
  simp only [groupHomology.inhomogeneousChainsIso, HomologicalComplex.Hom.isoOfComponents_hom_f]
  exact Rep.finsuppToCoinvariantsTensorFree_single (A := B) (α := Fin 0 → G) default w

omit [DecidableEq G] [DecidableEq ↥S] in
/-- Degree-`0` `coinvariantsTensorResProjectiveResolutionIso.inv` read-off: the
Shapiro identity `⟦IndV.mk h x⟧ ⊗ v ↦ ⟦x ⊗ B.ρ h v⟧`. -/
theorem indStepShapiro (h : G) (x : A'.V) (v : (Rep.barComplex k G).X 0) :
    ((groupHomology.coinvariantsTensorResProjectiveResolutionIso S A'
        (Rep.barResolution k G)).inv.f 0).hom
        (Coinvariants.mk _ (Representation.IndV.mk S.subtype A'.ρ h x ⊗ₜ[k] v))
      = Coinvariants.mk _ (x ⊗ₜ[k] ((Rep.barComplex k G).X 0).ρ h v) := by
  simp only [groupHomology.coinvariantsTensorResProjectiveResolutionIso, Iso.app_inv,
    NatIso.mapHomologicalComplex, NatTrans.mapHomologicalComplex_app_f,
    Iso.symm_inv, Rep.coinvariantsTensorIndNatIso_hom_app]
  exact Rep.coinvariantsTensorIndHom_mk_tmul_indVMk S.subtype h x v

omit [DecidableEq G] in
open scoped Classical in
omit [DecidableEq ↥S] in
/-- Combined degree-`0` `inhomogeneousChainsIso.hom` + Shapiro read-off on the
generator `single default (IndV.mk h x)`.  The `exact` bridges the defeq
`barComplex k G = (barResolution k G).complex` between the two layers. -/
theorem indStepChainsShapiro (h : G) (x : A'.V) :
    ((groupHomology.coinvariantsTensorResProjectiveResolutionIso S A'
        (Rep.barResolution k G)).inv.f 0).hom
        (((groupHomology.inhomogeneousChainsIso (Rep.ind S.subtype A')).hom.f 0).hom
          (Finsupp.single default (Representation.IndV.mk S.subtype A'.ρ h x)))
      = Coinvariants.mk _ (x ⊗ₜ[k]
          ((Rep.barComplex k G).X 0).ρ h (single default (MonoidAlgebra.single (1:G) (1:k)))) := by
  rw [indStepChains (Rep.ind S.subtype A') (Representation.IndV.mk S.subtype A'.ρ h x)]
  exact indStepShapiro S A' h x (single default (MonoidAlgebra.single (1:G) (1:k)))

omit [DecidableEq G] [DecidableEq ↥S] in
/-- Degree-`0` comparison-map read-off: functoriality of `(A' ⊗ ·)_S` applied to
the comparison lift `restrictedBarComparison.f 0`. -/
theorem indStepComparison (x : A'.V) (w : ((restrictedBarResolution S).complex.X 0).V) :
    ((indShapiroComparisonMap S A').f 0).hom (Coinvariants.mk _ (x ⊗ₜ[k] w))
      = Coinvariants.mk _ (x ⊗ₜ[k] ((restrictedBarComparison S).f 0).hom w) := by
  simp only [indShapiroComparisonMap]
  rfl

omit [DecidableEq ↥S] in
omit [DecidableEq G] in
/-- The degree-`0` cycles → coinvariants read-off on a single generator
`⟦x ⊗ single i (single g r)⟧ ↦ r • ⟦x⟧`. -/
theorem indReadoffSingle (x : A'.V) (i : Fin 0 → ↥S) (g : ↥S) (r : k) :
    ((Rep.coinvariantsMk k ↥S).app A').hom
        ((groupHomology.chainsIso₀ A').hom.hom
          (((groupHomology.inhomogeneousChainsIso A').inv.f 0).hom
            (Coinvariants.mk _ (x ⊗ₜ[k] single i (MonoidAlgebra.single g r)))))
      = r • Coinvariants.mk A'.ρ x := by
  have h1 : ((groupHomology.inhomogeneousChainsIso A').inv.f 0).hom
        (Coinvariants.mk _ (x ⊗ₜ[k] single i (MonoidAlgebra.single g r)))
      = single i (r • A'.ρ g⁻¹ x) := by
    simp only [groupHomology.inhomogeneousChainsIso,
      HomologicalComplex.Hom.isoOfComponents_inv_f, Iso.symm_inv,
      LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom]
    -- `erw`: `rw` fails — the goal's `Coinvariants.mk` carries Mathlib's monoidal spelling
    -- `((curriedTensor (Rep k S)).obj A').obj (free …)).ρ`, the lemma `A'.ρ.tprod (free …)`.
    erw [Rep.coinvariantsTensorFreeToFinsupp_mk_tmul_single]
  rw [h1]
  have hv : ((groupHomology.chainsIso₀ A').hom.hom (single i (r • A'.ρ g⁻¹ x)))
      = r • A'.ρ g⁻¹ x := by
    rw [Subsingleton.elim i (default : Fin 0 → ↥S)]
    simp only [groupHomology.chainsIso₀, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom]
    exact Finsupp.single_eq_same
  rw [hv]
  simp only [Rep.coinvariantsMk, map_smul]
  congr 1
  exact Coinvariants.mk_self_apply (ρ := A'.ρ) g⁻¹ x

omit [DecidableEq ↥S] in
open scoped Classical in
omit [DecidableEq G] in
/-- The degree-`0` cycles → coinvariants read-off `⟦x ⊗ w⟧ ↦ augTot w • ⟦x⟧`. -/
theorem indReadoffMk (x : A'.V) (w : (Rep.barComplex k ↥S).X 0) :
    ((Rep.coinvariantsMk k ↥S).app A').hom
        ((groupHomology.chainsIso₀ A').hom.hom
          (((groupHomology.inhomogeneousChainsIso A').inv.f 0).hom
            (Coinvariants.mk _ (x ⊗ₜ[k] w))))
      = augTot w • Coinvariants.mk A'.ρ x := by
  -- `readoffLmap` is the composite as a genuine `k`-linear map in `w`.
  let readoffLmap : (Rep.barComplex k ↥S).X 0 →ₗ[k] A'.ρ.Coinvariants :=
    ((Rep.coinvariantsMk k ↥S).app A').hom ∘ₗ
      (groupHomology.chainsIso₀ A').hom.hom ∘ₗ
      ((groupHomology.inhomogeneousChainsIso A').inv.f 0).hom ∘ₗ
      (Coinvariants.mk _) ∘ₗ (TensorProduct.mk k A'.V ((Rep.barComplex k ↥S).X 0) x)
  change readoffLmap w = augTot w • Coinvariants.mk A'.ρ x
  have key : readoffLmap = (augTot (H := ↥S)).smulRight (Coinvariants.mk A'.ρ x) := by
    apply Finsupp.lhom_ext
    intro i v
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add v1 v2 hv1 hv2 =>
      rw [Finsupp.single_add, map_add, map_add, hv1, hv2]
    | single g r =>
      simp only [readoffLmap, LinearMap.comp_apply,
        LinearMap.smulRight_apply, augTot_single]
      exact indReadoffSingle S A' x i g r
  rw [key, LinearMap.smulRight_apply]

omit [DecidableEq G] [DecidableEq ↥S] in
/-- The restricted-bar augmentation has the same underlying map as the intrinsic
`barResolution k G` augmentation. -/
theorem indResPi (u : ((restrictedBarResolution S).complex.X 0).V) :
    ((restrictedBarResolution S).π.f 0).hom u
      = ((Rep.barResolution k G).π.f 0).hom u := rfl

omit [DecidableEq G] [DecidableEq ↥S] in
/-- The comparison lift's degree-`0` augmentation compatibility, elementwise. -/
theorem indComparison_aug_elt (u : ((restrictedBarResolution S).complex.X 0).V) :
    ((Rep.barResolution k ↥S).π.f 0).hom (((restrictedBarComparison S).f 0).hom u)
      = ((restrictedBarResolution S).π.f 0).hom u := by
  have h := congrArg (fun m => (Rep.Hom.hom m) u) (indShapiroComparison_comm S)
  simpa only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] using h

omit [DecidableEq G] [DecidableEq ↥S] in
/-- The total augmentation of the comparison image of the degree-`0` Shapiro
generator `B.ρ h (single default (single 1 1))` is `1 : k` (the group coordinate
`h` is discarded by the trivial augmentation coefficient). -/
theorem augTot_comparison_gen (h : G) :
    augTot (((restrictedBarComparison S).f 0).hom
      (((Rep.barComplex k G).X 0).ρ h
        (single default (MonoidAlgebra.single (1:G) (1:k))))) = 1 := by
  -- BUMP (A.1): `augTot ?w` does not unify with the `(barResolution k ↥S).complex.X 0` carrier
  -- at implicit transparency; feed the element explicitly.
  refine (augTot_eq_barPi (((restrictedBarComparison S).f 0).hom
    (((Rep.barComplex k G).X 0).ρ h (single default (MonoidAlgebra.single (1:G) (1:k)))))).trans ?_
  refine (indComparison_aug_elt S
    (((Rep.barComplex k G).X 0).ρ h (single default (MonoidAlgebra.single (1:G) (1:k))))).trans ?_
  refine (indResPi S
    (((Rep.barComplex k G).X 0).ρ h (single default (MonoidAlgebra.single (1:G) (1:k))))).trans ?_
  have key : ((Rep.barComplex k G).X 0).ρ h (single default (MonoidAlgebra.single (1:G) (1:k)))
      = single default (MonoidAlgebra.single h (1:k)) := by
    change (Representation.free k G (Fin 0 → G)) h
        (single default (MonoidAlgebra.single (1:G) (1:k)))
        = single default (MonoidAlgebra.single h (1:k))
    rw [Representation.free_single_single, mul_one]
  rw [key]
  exact barAug_gen default h 1

/-- The residual STEP-1 composite of eight degree-`0` linear maps, packaged as a
single `k`-linear map `(Ind_S^G A')_V →ₗ (A')`-coinvariants. -/
-- A transparent `∘ₗ`-composite of known maps, unfolded by `indReadoffFull_eq` and
-- `indShapiroCyclesReadoff`: `implicit_reducible` (PORT_STANDARD.md §3 rule 3).
@[implicit_reducible]
noncomputable def indReadoffFull : (Rep.ind S.subtype A').V →ₗ[k] A'.ρ.Coinvariants :=
  -- The `inhomogeneousChainsIso(ind).hom ≫ resIso.inv` junction is pre-composed inside
  -- the `indShapiroChainMap` abbrev (whose `coinvariantsTensorObj`/`barComplex`
  -- presentation defeq is bridged there at default transparency, as in STEP 1), so the
  -- point-free `∘ₗ` here never forces that whnf.
  ((Rep.coinvariantsMk k ↥S).app A').hom ∘ₗ
  (groupHomology.chainsIso₀ A').hom.hom ∘ₗ
  ((groupHomology.inhomogeneousChainsIso A').inv.f 0).hom ∘ₗ
  ((indShapiroComparisonMap S A').f 0).hom ∘ₗ
  ((indShapiroChainMap S A').f 0).hom ∘ₗ
  (HomologicalComplex.iCycles (inhomogeneousChains (Rep.ind S.subtype A')) 0).hom ∘ₗ
  (groupHomology.cyclesIso₀ (Rep.ind S.subtype A')).inv.hom

omit [DecidableEq G] [DecidableEq ↥S] in
open scoped Classical in
/-- `indReadoffFull` is the base-degree coordinate read-off `indCoinvReadoff`.

The eight-fold composite is only type-correct at default transparency (the
`Rep.ind`-coefficient `coinvariantsTensorObj` presentations are merely defeq), so
`rw`/`simp` cannot traverse it.  We therefore assemble the read-off with
`congrArg`/`Eq.trans`, which operate at default transparency: `hC` collapses the
middle three layers to a clean coinvariants element, and each layer equality is
lifted through the outer maps by `congrArg`. -/
theorem indReadoffFull_eq : indReadoffFull S A' = indCoinvReadoff S A' := by
  apply Representation.IndV.hom_ext
  intro h
  ext x
  change indReadoffFull S A' (Representation.IndV.mk S.subtype A'.ρ h x)
      = indCoinvReadoff S A' (Representation.IndV.mk S.subtype A'.ρ h x)
  rw [indCoinvReadoff_indVMk]
  -- The middle three layers (`chains → shapiro → comparison`) collapse to a clean
  -- coinvariants element with a stable type.
  have hC : ((indShapiroComparisonMap S A').f 0).hom
        (((groupHomology.coinvariantsTensorResProjectiveResolutionIso S A'
            (Rep.barResolution k G)).inv.f 0).hom
          (((groupHomology.inhomogeneousChainsIso (Rep.ind S.subtype A')).hom.f 0).hom
            (Finsupp.single default (Representation.IndV.mk S.subtype A'.ρ h x))))
      = Coinvariants.mk _ (x ⊗ₜ[k] ((restrictedBarComparison S).f 0).hom
          (((Rep.barComplex k G).X 0).ρ h
            (single default (MonoidAlgebra.single (1:G) (1:k))))) := by
    rw [indStepChainsShapiro]
    exact indStepComparison S A' x
      (((Rep.barComplex k G).X 0).ρ h (single default (MonoidAlgebra.single (1:G) (1:k))))
  -- Layer 1 (`iCycles ∘ cyclesIso₀⁻¹`), lifted through layers 2–8 by `congrArg`.
  refine Eq.trans (congrArg (fun t => ((Rep.coinvariantsMk k ↥S).app A').hom
    ((groupHomology.chainsIso₀ A').hom.hom
      (((groupHomology.inhomogeneousChainsIso A').inv.f 0).hom
        (((indShapiroComparisonMap S A').f 0).hom
          (((indShapiroChainMap S A').f 0).hom t)))))
    (indStepCycles S A' (Representation.IndV.mk S.subtype A'.ρ h x))) ?_
  -- Middle layers via `hC`, lifted through the outer three maps by `congrArg`.
  refine Eq.trans (congrArg (fun t => ((Rep.coinvariantsMk k ↥S).app A').hom
    ((groupHomology.chainsIso₀ A').hom.hom
      (((groupHomology.inhomogeneousChainsIso A').inv.f 0).hom t))) hC) ?_
  -- Outer three layers (`inhomogeneousChainsIso⁻¹ → chainsIso₀ → coinvariantsMk`),
  -- now over the intrinsic bar complex, followed by the augmentation read-off.
  -- `Eq.trans`/`exact` bridge the defeq `(barResolution k ↥S).complex.X 0 = (barComplex k ↥S).X 0`.
  refine Eq.trans (indReadoffMk S A' x (((restrictedBarComparison S).f 0).hom
    (((Rep.barComplex k G).X 0).ρ h (single default (MonoidAlgebra.single (1:G) (1:k)))))) ?_
  rw [augTot_comparison_gen, one_smul]

omit [DecidableEq G] in
omit [DecidableEq ↥S] in
open scoped Classical in
/-- **Cycles-level degree-`0` Shapiro coordinate read-off.**

The explicit degree-`0` cycles → coinvariants read-off from the parent's ROUTE-(A)
glue, applied to the cycle `cyclesMap F 0 ((cyclesIso₀ (ind S.subtype A')).inv z)`
obtained by pushing `z : (Ind_S^G A').V` through the degree-`0` Shapiro chain map,
equals the genuine base-degree coordinate read-off `indCoinvReadoff S A' z`.

This is the pure Ind/coinvariants content of the base-degree Shapiro
identification: the degree-`0` component of
`coinvariantsTensorResProjectiveResolutionIso` is the module-level
`coinvariantsTensorIndHom` read-off (`IndV.mk h x ⊗ y ↦ x ⊗ B.ρ h y`), and
composed with the degree-`0` bar augmentation it discards the group coordinate `g`,
reading off `Coinvariants.mk A'.ρ a` on `IndV.mk .. g a` — exactly
`indCoinvReadoff` (`indCoinvReadoff_indVMk`).

-- blueprint.tex foundations:shapiro (Prop 1.13); profinite-cohom:functor-limit (b) -/
theorem indShapiroCyclesReadoff (z : (Rep.ind S.subtype A').V) :
    ((groupHomology.cyclesIso₀ A').hom ≫ (Rep.coinvariantsMk k ↥S).app A').hom
      ((HomologicalComplex.cyclesMap
          (groupHomology.inhomogeneousChainsIso A').inv 0).hom
        ((HomologicalComplex.cyclesMap (indShapiroComparisonMap S A') 0).hom
          ((HomologicalComplex.cyclesMap (indShapiroChainMap S A') 0).hom
            ((groupHomology.cyclesIso₀ (Rep.ind S.subtype A')).inv.hom z))))
      = indCoinvReadoff S A' z := by
  -- Length (rule 7): ~45 lines, about half commentary.  Necessary: STEP 1 must fold the three
  -- `cyclesMap`s before any `iCycles` rewrite (presentation alignment, below); STEP 2 is one
  -- line.  Extraction: `e2`/`e3` are general degree-0 elementwise facts; extracted as private
  -- lemmas they no longer fire under `simp only` (tried 2026-10-02: "simp argument unused"), so
  -- they stay local.  Construction/strategy: the module read-off is already factored out as
  -- `indReadoffFull` + `indReadoffFull_eq`; not circular.
  -- STEP 1 (homological plumbing): conjugating the composite of `cyclesMap`s by
  -- `cyclesIso₀` reduces — via `iCycles` naturality (`cyclesMap_i`) and
  -- `cyclesIso₀_inv_comp_iCycles` — to the underlying degree-`0` chain maps.
  -- `iCycles` naturality, elementwise (avoids the `DecidableEq`-in-motive issue
  -- of a morphism-level `rw`).
  have e2 : ∀ {K L : ChainComplex (ModuleCat.{u} k) ℕ} (φ : K ⟶ L) (x),
      (HomologicalComplex.iCycles L 0).hom ((HomologicalComplex.cyclesMap φ 0).hom x)
        = (φ.f 0).hom ((HomologicalComplex.iCycles K 0).hom x) := by
    intro K L φ x
    have h := congrArg (fun m => ModuleCat.Hom.hom m x)
      (HomologicalComplex.cyclesMap_i (φ := φ) (i := 0))
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h
  -- `cyclesMap` functoriality, elementwise (folds the three transports into one).
  have e3 : ∀ {K L M : ChainComplex (ModuleCat.{u} k) ℕ} (f : K ⟶ L) (g : L ⟶ M) (x),
      (HomologicalComplex.cyclesMap g 0).hom ((HomologicalComplex.cyclesMap f 0).hom x)
        = (HomologicalComplex.cyclesMap (f ≫ g) 0).hom x := by
    intro K L M f g x
    have h := congrArg (fun m => ModuleCat.Hom.hom m x)
      (HomologicalComplex.cyclesMap_comp (φ := f) (ψ := g) (i := 0))
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h.symm
  -- `(cyclesIso₀ A').hom` factors through `iCycles`, elementwise.
  have e1 : ∀ w, (groupHomology.cyclesIso₀ A').hom.hom w
      = (chainsIso₀ A').hom.hom
          ((HomologicalComplex.iCycles (inhomogeneousChains A') 0).hom w) := by
    intro w
    simp only [groupHomology.cyclesIso₀, Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
      HomologicalComplex.iCyclesIso_hom]
  -- Fold ALL THREE `cyclesMap` transports FIRST (`e3` only), before any `iCycles`
  -- rewrite.  This is the key to the `barComplex`/`barResolution.complex` presentation
  -- alignment that blocked earlier sessions: the fold
  -- `(chainMap ≫ comparison) ≫ (inhomogeneousChainsIso A').inv` is elaborated at DEFAULT
  -- transparency (bridging the presentation defeq cheaply, without descending into
  -- `ProjectiveResolution.lift`), which succeeds only because `indShapiroComparisonMap`
  -- is ascribed to land over `barComplex k ↥S` (matching the domain of
  -- `inhomogeneousChainsIso A'`).  Once folded, the outer `cyclesMap`'s codomain is
  -- `inhomogeneousChains A'`, so `e1`/`e2` fire against `iCycles (inhomogeneousChains A')`
  -- with no residual presentation mismatch.
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, e3]
  simp only [e1, e2]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  -- STEP 2 (pure module read-off).  The bridge is fully discharged; the residual goal
  -- is the degree-`0` MODULE identity (no cycles/homology objects remain), which is
  -- exactly `indReadoffFull S A' z` (definitionally the eight-fold composite above).
  -- `indReadoffFull_eq` identifies it with `indCoinvReadoff` on `IndV.mk` generators
  -- (`IndV.hom_ext`), computing layer by layer and discharging the group coordinate via
  -- the total bar augmentation `augTot` (comparison lift covers the identity).
  exact DFunLike.congr_fun (indReadoffFull_eq S A') z

omit [DecidableEq ↥S] [DecidableEq G] in
/-- **The genuine Shapiro coinvariants trace `indTraceCoinv` on coinvariants classes.**

On the `G`-coinvariants class `⟦z⟧` of any `z : (Ind_S^G A').V`, the degree-`0`
Shapiro trace `(Ind_S^G A')_G ⟶ (A')_S` equals the genuine transversal read-off
`indCoinvReadoff S A' z`.  Both maps out of `(Ind_S^G A')_G = IndV`-coinvariants are
determined on the `IndV.mk h a` generators (`Representation.IndV.hom_ext`), where
the read-off is `⟦IndV.mk h a⟧ ↦ ⟦a⟧` (`indCoinvReadoff_indVMk`); the remaining
generator identity `indTraceCoinv ⟦IndV.mk h a⟧ = ⟦a⟧` is supplied by the single
owning lemma `indTraceCoinv_mk_indVMk`
(`HomologyMackeyCoinvariantsBaseChar`, owned by task `…-2-1-2-2-1-1`), reused here
rather than re-deferred, so this fact has exactly one owner. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree trace on coinvariants)
theorem indTraceCoinv_mk (z : (Rep.ind S.subtype A').V) :
    (indTraceCoinv S A').hom (Representation.Coinvariants.mk (Rep.ind S.subtype A').ρ z)
      = indCoinvReadoff S A' z := by
  classical
  have key : ((indTraceCoinv S A').hom ∘ₗ
        Representation.Coinvariants.mk (Rep.ind S.subtype A').ρ :
        (Rep.ind S.subtype A').V →ₗ[k] Representation.Coinvariants A'.ρ)
      = indCoinvReadoff S A' := by
    apply Representation.IndV.hom_ext
    intro h
    apply LinearMap.ext
    intro a
    change (indTraceCoinv S A').hom (Representation.Coinvariants.mk (Rep.ind S.subtype A').ρ
        (Representation.IndV.mk S.subtype A'.ρ h a))
      = indCoinvReadoff S A' (Representation.IndV.mk S.subtype A'.ρ h a)
    rw [indCoinvReadoff_indVMk]
    -- Remaining generator identity `indTraceCoinv ⟦IndV.mk h a⟧ = ⟦a⟧` is the single
    -- owner `indTraceCoinv_mk_indVMk` (HomologyMackeyCoinvariantsBaseChar, generic in
    -- the ambient group, owned by task `…-2-1-2-2-1-1`); reuse it, do not re-defer.
    exact indTraceCoinv_mk_indVMk S A' h a
  exact DFunLike.congr_fun key z

omit [DecidableEq G] in
open scoped Classical in
omit [DecidableEq ↥S] in
/-- **Base-degree (`n = 0`) value of Shapiro's `groupHomology.indIso` on coinvariants.**

After the `groupHomology.H0Iso` coinvariants↔H₀ identification on both ends, the
degree-`0` Shapiro iso `groupHomology.indIso S A' 0` is the genuine base-degree
coordinate read-off `indCoinvReadoff` (`⟦IndV.mk g a⟧ ↦ ⟦a⟧`), i.e. the base value
of the double-coset/transfer sum — never a Rep-level collapse.

This is the CRUX SUBSTRATE for FACTOR-2
(`profinite-cohom-18-2-4-1-1-1-3-2-1-2-2-2-1-1-1-3-2-2-1-2-1-2-1-2-1`).  The proof
routes through the *morphism-level* Shapiro base-degree identity
`H0π_comp_indIso_zero_hom_comp_H0Iso_hom`
(`H0π ≫ indIso 0 ≫ H0Iso.hom = indTraceCoinv ∘ coinvariantsMk`, i.e. the whole
homological-algebra sandwich discharged once and for all at the morphism level),
together with the elementwise `coinvariantsMk_comp_H0Iso_inv`
(`(H0Iso ind).inv ⟦z⟧ = H0π z`).  These reduce the base-degree value to the pure
coinvariants trace `indTraceCoinv_mk` — no named intermediate homology element and
no cycles-level `homologyπ`/`cyclesMap` reassociation remains.

Elaborated under `backward.isDefEq.respectTransparency false` (`set_option … in`
below) to let the H₀-junction reassociation typecheck.

-- blueprint.tex foundations:shapiro (Prop 1.13); profinite-cohom:functor-limit (b) -/
theorem indIso_zero_coinv_readoff (z : (Rep.ind S.subtype A').V) :
    (groupHomology.H0Iso A').hom.hom
        ((groupHomology.indIso S A' 0).hom.hom
          ((groupHomology.H0Iso (Rep.ind S.subtype A')).inv.hom
            (Representation.Coinvariants.mk (Rep.ind S.subtype A').ρ z)))
      = indCoinvReadoff S A' z := by
  -- (1) `(H0Iso ind).inv ⟦z⟧ = H0π z` (elementwise `coinvariantsMk_comp_H0Iso_inv`).
  have h1 : (groupHomology.H0Iso (Rep.ind S.subtype A')).inv.hom
        (Representation.Coinvariants.mk (Rep.ind S.subtype A').ρ z)
      = (groupHomology.H0π (Rep.ind S.subtype A')).hom z := by
    have h := congrArg (fun f => ModuleCat.Hom.hom f z)
      (groupHomology.coinvariantsMk_comp_H0Iso_inv (A := Rep.ind S.subtype A'))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h
  rw [h1]
  -- (2) the morphism-level Shapiro base-degree identity, read off at `z`.
  have h2 := congrArg (fun f => ModuleCat.Hom.hom f z)
    (H0π_comp_indIso_zero_hom_comp_H0Iso_hom S A')
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  rw [h2]
  -- (3) the pure coinvariants trace read-off.
  change (indTraceCoinv S A').hom
      (Representation.Coinvariants.mk (Rep.ind S.subtype A').ρ z) = _
  rw [indTraceCoinv_mk]

end ContinuousCohomology
