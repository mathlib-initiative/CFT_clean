/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.CompleteResolutionInstancesRestricted
import CFT.Foundations.CompleteResolutionComparison
import CFT.Foundations.CompleteResolutionComparisonExplicit
import CFT.Foundations.CompleteResolutionSeamNorm
import CFT.Foundations.DualStandardComplexDifferential

-- Route P (gate p15-finite-refactor-1-2-gate): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary
-- (Fintype.ofFinite; proof-irrelevance defeq).
attribute [local instance] Fintype.ofFinite

/-!
# Foundations: low-degree components of the inclusion-induced comparison lift

blueprint.tex `foundations:restr-complete` (Lemma 1.19).

Let `G` be a finite group, `H : Subgroup G`, and `k` a `CommRing`.  Write

* `Q := completeStandardResolution k ↥H` — the two-sided complete standard
  resolution of the subgroup `↥H`; its degree-`n` term uses `Fin (n+1) → ↥H`;
* `P := completeStandardResolutionRestricted (k := k) H = Res^G_H X_•(G)`; its
  degree-`n` term uses `Fin (n+1) → G`.

These are genuinely different complexes; the natural comparison chain map
covering `φ = 𝟙` is induced by the coordinatewise inclusion `↥H ↪ G`, i.e. the
`k[↥H]`-linear map of permutation modules `k[↥H^{n+1}] → k[G^{n+1}]`.

This module supplies the reusable inclusion-induced permutation-module map
`inclOfMulAction`, its degree-`0` component `gZero`, and the augmentation square
`hAug` of `CompleteResolution.Covers` for the identity `φ`.

## Main definitions

* `CFT.Foundations.inclOfMulAction n` — the `k[↥H]`-linear map
  `Rep.ofMulAction k ↥H (Fin (n+1) → ↥H) ⟶
    (Rep.resFunctor H.subtype).obj (Rep.ofMulAction k G (Fin (n+1) → G))`
  induced by `c ↦ H.subtype ∘ c`.
* `CFT.Foundations.gZero` — the degree-`0` component `Q.complex.X 0 ⟶ P.complex.X 0`.
* `CFT.Foundations.hAugRaw` — the augmentation compatibility on the underlying
  permutation modules, `inclOfMulAction 0 ≫ resFunctor.map (ε k G) = ε k ↥H`
  (the mathematical content of the `Covers` augmentation square).
* `CFT.Foundations.hAug` — the transported augmentation square
  `gZero ≫ P.augmentation = Q.augmentation` of `CompleteResolution.Covers` for
  the identity `φ` (definitionally `hAugRaw`).
-/

open CategoryTheory

universe u

namespace CFT.Foundations

variable {k : Type u} [CommRing k] {G : Type u} [Group G] [Finite G] (H : Subgroup G)

noncomputable local instance instFintypeSubgroupCRRLift : Fintype ↥H := Fintype.ofFinite _

/-- The coordinatewise inclusion `↥H^{n+1} → G^{n+1}`, `c ↦ H.subtype ∘ c`.  It is
`↥H`-equivariant because `↥H` acts on `G` through its inclusion `H.subtype`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
def inclCoord (n : ℕ) : (Fin (n + 1) → ↥H) → (Fin (n + 1) → G) :=
  fun c => H.subtype ∘ c

omit [Finite G] in
@[simp] lemma inclCoord_apply (n : ℕ) (c : Fin (n + 1) → ↥H) (i : Fin (n + 1)) :
    inclCoord H n c i = (c i : G) := rfl

omit [Finite G] in
/-- The coordinate inclusion intertwines the two `↥H`-actions: on `↥H^{n+1}` it is
translation `h • c = fun i => h * c i`, and `↥H` acts on `G^{n+1}` through
`H.subtype`. -/
lemma inclCoord_smul (n : ℕ) (h : ↥H) (c : Fin (n + 1) → ↥H) :
    inclCoord H n (h • c) = (H.subtype h) • inclCoord H n c := by
  funext i
  simp [inclCoord]

/-- The reusable **`k[↥H]`-linear inclusion-induced map** on permutation modules

  `Rep.ofMulAction k ↥H (Fin (n+1) → ↥H) ⟶
    (Rep.resFunctor H.subtype).obj (Rep.ofMulAction k G (Fin (n+1) → G))`,

built from the `↥H`-equivariant coordinate inclusion `inclCoord`.  On the
underlying `k`-modules it is `MonoidAlgebra.mapDomainLinearMap k k (inclCoord H n)`; the
`↥H`-equivariance is automatic since `↥H` acts on `G` through `H.subtype`.

blueprint.tex `foundations:restr-complete` (Lemma 1.19). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
noncomputable def inclOfMulAction (n : ℕ) :
    Rep.ofMulAction k ↥H (Fin (n + 1) → ↥H) ⟶
      (Rep.resFunctor H.subtype).obj (Rep.ofMulAction k G (Fin (n + 1) → G)) :=
  Rep.ofHom <|
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      (f := MonoidAlgebra.mapDomainLinearMap k k (inclCoord H n))
      (fun h v => by
        -- `f (ρ h v) = σ h (f v)`; both sides are linear in `v`, so check on `single`.
        induction v using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | single x r =>
            simp only [Representation.ofMulAction_single,
              MonoidAlgebra.mapDomainLinearMap_single, MonoidHom.comp_apply, inclCoord_smul])

omit [Finite G] in
@[simp] lemma inclOfMulAction_hom_single (n : ℕ) (c : Fin (n + 1) → ↥H) (r : k) :
    (inclOfMulAction H n).hom (MonoidAlgebra.single c r)
      = MonoidAlgebra.single (inclCoord H n c) r := by
  simp [inclOfMulAction, MonoidAlgebra.mapDomainLinearMap_single]

-- blueprint.tex foundations:restr-complete (Lemma 1.19)
-- The two endpoints are definitionally the permutation modules identified by
-- `standardComplex.xIso 0` (source) and the restricted-term identification
-- (target), but forcing that defeq through `completeStandardComplex` is costly,
-- so we transport `inclOfMulAction 0` along the explicit `xIso`/`eqToHom`
-- identifications instead.
/-- The degree-`0` component `Q.complex.X 0 ⟶ P.complex.X 0` of the inclusion-
induced comparison lift, transporting `inclOfMulAction 0` through
`standardComplex.xIso` on the source and the restricted-term identification on
the target.

blueprint.tex `foundations:restr-complete` (Lemma 1.19). -/
noncomputable def gZero :
    (completeStandardResolution k ↥H).complex.X 0
      ⟶ (completeStandardResolutionRestricted (k := k) H).complex.X 0 :=
  eqToHom (completeStandardComplex.X_zero k ↥H) ≫
    (Rep.standardComplex.xIso k ↥H 0).hom ≫
      inclOfMulAction H 0 ≫
        (Rep.resFunctor H.subtype).map (Rep.standardComplex.xIso k G 0).inv ≫
          eqToHom (by
            have h := completeStandardComplexRestricted.X (k := k) H 0
            rw [completeStandardComplex.X_zero] at h
            exact h.symm)

/-- Application of an `eqToHom` between representations to a vector is a `cast`
along the induced equality of carriers. -/
lemma eqToHom_hom_apply {Γ : Type u} [Group Γ] {A B : Rep k Γ} (h : A = B) (x : A.V) :
    (eqToHom h).hom.toLinearMap x
      = cast (congrArg (fun T : Rep k Γ => (T.V : Type u)) h) x := by
  subst h
  simp

omit [Finite G] in
/-- The **raw augmentation square** on the permutation modules: the inclusion-
induced map is compatible with the standard augmentations `ε`.  Both composites
send `single c 1 ↦ 1`.

This is the mathematical content of the augmentation square of
`CompleteResolution.Covers`; the transported form `hAug` (through the
`standardComplex.xIso` / restricted-term identifications defining `gZero`) is
definitionally this lemma.

blueprint.tex `foundations:restr-complete` (Lemma 1.19). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
lemma hAugRaw :
    inclOfMulAction H 0 ≫ (Rep.resFunctor H.subtype).map (Rep.standardComplex.ε k G)
      = Rep.standardComplex.ε k ↥H := by
  apply Rep.hom_injective
  apply Representation.IntertwiningMap.ext
  rw [Rep.hom_comp_toLinearMap]
  refine MonoidAlgebra.lhom_ext' fun c => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply,
    Representation.IntertwiningMap.coe_toLinearMap, MonoidAlgebra.lsingle_apply]
  rw [inclOfMulAction_hom_single]
  -- `ε` now factors through `coeffLinearEquiv`; cross that layer with `show` (it is `rfl`).
  change Finsupp.linearCombination k (fun _ => (1 : k))
      (Finsupp.single (inclCoord H 0 c) (1 : k))
    = Finsupp.linearCombination k (fun _ => (1 : k)) (Finsupp.single c (1 : k))
  rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single]

/-- The **transported augmentation square** of `CompleteResolution.Covers` for the
identity `φ`: the degree-`0` inclusion-induced component `gZero` is compatible
with the augmentations, `gZero ≫ P.augmentation = Q.augmentation`.

The `standardComplex.xIso` factors are identities (`Iso.refl`) and the
`eqToHom`/restricted-term identifications defining `gZero` are `eqToHom`s of
`rfl`-equalities (all the intervening objects are definitionally equal), so
`gZero ≫ P.augmentation` is definitionally the raw composite
`inclOfMulAction 0 ≫ resFunctor.map (ε k G)` and `Q.augmentation` is
definitionally `ε k ↥H`; the square is therefore exactly `hAugRaw`.

blueprint.tex `foundations:restr-complete` (Lemma 1.19). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
lemma hAug :
    gZero H ≫ (completeStandardResolutionRestricted (k := k) H).augmentation
      = (completeStandardResolution k ↥H).augmentation :=
  hAugRaw H

variable [DecidableEq G]

open scoped Classical in
/-- The fiber of the coset-representative index map over `d`. -/
noncomputable def cosetFiber (n : ℕ) (d : Fin (n + 1) → ↥H) : Finset (Fin (n + 1) → G) :=
  Finset.univ.filter (fun c => (fun i => cosetRep H (c i)) = d)

open scoped Classical in
lemma mem_cosetFiber (n : ℕ) (d : Fin (n + 1) → ↥H) (c : Fin (n + 1) → G) :
    c ∈ cosetFiber H n d ↔ (fun i => cosetRep H (c i)) = d := by
  simp [cosetFiber]

open scoped Classical in
/-- The transfer (preimage-sum) `k`-linear map, transpose of the coset map. -/
noncomputable def transferLinear (n : ℕ) :
    MonoidAlgebra k (Fin (n + 1) → ↥H) →ₗ[k] MonoidAlgebra k (Fin (n + 1) → G) :=
  Finsupp.linearCombination k
      (fun d => ∑ c ∈ cosetFiber H n d, MonoidAlgebra.single c (1 : k)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

open scoped Classical in
lemma transferLinear_single (n : ℕ) (d : Fin (n + 1) → ↥H) (r : k) :
    transferLinear H n (MonoidAlgebra.single d r)
      = ∑ c ∈ cosetFiber H n d, MonoidAlgebra.single c r := by
  rw [transferLinear]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [show (MonoidAlgebra.coeffLinearEquiv k) (MonoidAlgebra.single d r)
      = Finsupp.single d r from rfl, Finsupp.linearCombination_single, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [MonoidAlgebra.smul_single', mul_one]

open scoped Classical in
lemma transferLinear_ofMulAction_single (n : ℕ) (h : ↥H) (d : Fin (n + 1) → ↥H) (r : k) :
    transferLinear H n
        ((Representation.ofMulAction k ↥H (Fin (n + 1) → ↥H) h) (MonoidAlgebra.single d r))
      = (Representation.ofMulAction k G (Fin (n + 1) → G) (H.subtype h))
          (transferLinear H n (MonoidAlgebra.single d r)) := by
  classical
  rw [Representation.ofMulAction_single, transferLinear_single, transferLinear_single, map_sum]
  simp only [Representation.ofMulAction_single]
  refine (Finset.sum_bij' (fun c _ => (H.subtype h) • c) (fun c _ => (H.subtype h)⁻¹ • c)
    ?_ ?_ ?_ ?_ ?_).symm
  · intro c hc
    rw [mem_cosetFiber] at hc ⊢
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, H.subtype_apply]
    rw [cosetRep_smul, congrFun hc i]
  · intro c hc
    rw [mem_cosetFiber] at hc ⊢
    funext i
    have hcfi := congrFun hc i
    simp only [Pi.smul_apply, smul_eq_mul] at hcfi
    simp only [Pi.smul_apply, smul_eq_mul, H.subtype_apply]
    rw [← Subgroup.coe_inv, cosetRep_smul, hcfi, inv_mul_cancel_left]
  · intro c _; funext i; simp [Pi.smul_apply]
  · intro c _; funext i; simp [Pi.smul_apply]
  · intro c _; rfl

open scoped Classical in
/-- The reusable transfer map on permutation modules, transpose of `fPosComponent n`. -/
noncomputable def transferOfMulAction (n : ℕ) :
    Rep.ofMulAction k ↥H (Fin (n + 1) → ↥H) ⟶
      (Rep.resFunctor H.subtype).obj (Rep.ofMulAction k G (Fin (n + 1) → G)) :=
  Rep.ofHom <|
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      (f := transferLinear H n)
      (fun h v => by
        induction v using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | single x r => exact transferLinear_ofMulAction_single H n h x r)

open scoped Classical in
@[simp] lemma transferOfMulAction_hom_single (n : ℕ) (d : Fin (n + 1) → ↥H) (r : k) :
    (transferOfMulAction H n).hom (MonoidAlgebra.single d r)
      = ∑ c ∈ cosetFiber H n d, MonoidAlgebra.single c r := by
  change transferLinear H n (MonoidAlgebra.single d r) = _
  rw [transferLinear_single]

-- blueprint.tex foundations:restr-complete (Lemma 1.19)
/-- The degree `-1` component `gNegOne : Q.X (-1) ⟶ P.X (-1)`, transpose of `fPosComponent 0`
transported through `dualStandardComplex_xIso`. -/
noncomputable def gNegOne :
    (completeStandardResolution k ↥H).complex.X (-1)
      ⟶ (completeStandardResolutionRestricted (k := k) H).complex.X (-1) :=
  (dualStandardComplex_xIso k ↥H 0).hom
    ≫ transferOfMulAction H 0
    ≫ (Rep.resFunctor H.subtype).map (dualStandardComplex_xIso k G 0).inv

-- blueprint.tex foundations:restr-complete (Lemma 1.19)
/-- The degree `-2` component `gNegTwo : Q.X (-2) ⟶ P.X (-2)`, transpose of `fPosComponent 1`. -/
noncomputable def gNegTwo :
    (completeStandardResolution k ↥H).complex.X (-2)
      ⟶ (completeStandardResolutionRestricted (k := k) H).complex.X (-2) :=
  (dualStandardComplex_xIso k ↥H 1).hom
    ≫ transferOfMulAction H 1
    ≫ (Rep.resFunctor H.subtype).map (dualStandardComplex_xIso k G 1).inv

set_option backward.isDefEq.respectTransparency false in
open scoped Classical in
private lemma coaugXIso_one (Γ : Type u) [Group Γ] [Finite Γ] [DecidableEq Γ] :
    (dualStandardComplex_xIso k Γ 0).hom.hom.toLinearMap
        ((completeStandardComplex.coaugmentation k Γ).hom.toLinearMap (1 : k))
      = Representation.norm (Representation.ofMulAction k Γ (Fin (0 + 1) → Γ))
          (MonoidAlgebra.single (fun _ => (1 : Γ)) 1) := by
  have haug : (completeAugmentation k Γ).hom.toLinearMap
        (MonoidAlgebra.single (fun _ => (1 : Γ)) (1 : k)) = 1 := by
    change Finsupp.linearCombination k (fun _ => (1 : k))
        (Finsupp.single (fun _ => (1 : Γ)) (1 : k)) = 1
    rw [Finsupp.linearCombination_single, smul_eq_mul, mul_one]
  have key : (completeSeam k Γ ≫ (dualStandardComplex_xIso k Γ 0).hom).hom.toLinearMap
        (MonoidAlgebra.single (fun _ => (1 : Γ)) (1 : k))
      = ((Rep.standardComplex.xIso k Γ 0).hom
          ≫ Rep.norm (Rep.ofMulAction k Γ (Fin 1 → Γ))).hom.toLinearMap
          (MonoidAlgebra.single (fun _ => (1 : Γ)) (1 : k)) := by
    rw [completeSeam_comp_dualXIso_eq_norm]
  simp only [completeSeam, Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
    LinearMap.comp_apply] at key
  rw [haug] at key
  rw [completeStandardComplex.coaugmentation]
  exact key

open scoped Classical in
lemma transferOfMulAction_zero_norm :
    (transferOfMulAction H 0).hom.toLinearMap
        (Representation.norm (Representation.ofMulAction k ↥H (Fin (0 + 1) → ↥H))
          (MonoidAlgebra.single (fun _ => (1 : ↥H)) 1))
      = Representation.norm (Representation.ofMulAction k G (Fin (0 + 1) → G))
          (MonoidAlgebra.single (fun _ => (1 : G)) 1) := by
  classical
  have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
  change transferLinear H 0
      (Representation.norm (Representation.ofMulAction k ↥H (Fin (0 + 1) → ↥H))
        (MonoidAlgebra.single (fun _ => (1 : ↥H)) 1)) = _
  rw [Representation.norm, LinearMap.coe_sum, Finset.sum_apply, map_sum]
  simp only [Representation.ofMulAction_single, transferLinear_single]
  rw [Representation.norm, LinearMap.coe_sum, Finset.sum_apply]
  simp only [Representation.ofMulAction_single]
  have hLHS : ∀ h : ↥H, (h • (fun _ => (1 : ↥H)) : Fin (0 + 1) → ↥H)
      = (Equiv.funUnique (Fin (0 + 1)) ↥H).symm h := by
    intro h
    rw [Equiv.eq_symm_apply]
    change (h • (fun _ => (1 : ↥H)) : Fin (0 + 1) → ↥H) default = h
    rw [Pi.smul_apply, smul_eq_mul, mul_one]
  have hRHS : ∀ g : G, (g • (fun _ => (1 : G)) : Fin (0 + 1) → G)
      = (Equiv.funUnique (Fin (0 + 1)) G).symm g := by
    intro g
    rw [Equiv.eq_symm_apply]
    change (g • (fun _ => (1 : G)) : Fin (0 + 1) → G) default = g
    rw [Pi.smul_apply, smul_eq_mul, mul_one]
  calc ∑ h : ↥H, ∑ c ∈ cosetFiber H 0 (h • (fun _ => (1 : ↥H))), MonoidAlgebra.single c (1 : k)
      = ∑ h : ↥H, ∑ c ∈ cosetFiber H 0 ((Equiv.funUnique (Fin (0 + 1)) ↥H).symm h),
          MonoidAlgebra.single c (1 : k) := by
        refine Finset.sum_congr rfl fun h _ => by rw [hLHS h]
    _ = ∑ d : Fin (0 + 1) → ↥H, ∑ c ∈ cosetFiber H 0 d, MonoidAlgebra.single c (1 : k) :=
        Equiv.sum_comp (Equiv.funUnique (Fin (0 + 1)) ↥H).symm
          (fun d => ∑ c ∈ cosetFiber H 0 d, MonoidAlgebra.single c (1 : k))
    _ = ∑ c : Fin (0 + 1) → G, MonoidAlgebra.single c (1 : k) := by
        rw [← Finset.sum_fiberwise Finset.univ (fun c => (fun i => cosetRep H (c i)))
          (fun c => MonoidAlgebra.single c (1 : k))]
        rfl
    _ = ∑ g : G, MonoidAlgebra.single (g • (fun _ => (1 : G))) (1 : k) := by
        refine (Equiv.sum_comp (Equiv.funUnique (Fin (0 + 1)) G).symm
          (fun c => MonoidAlgebra.single c (1 : k))).symm.trans ?_
        refine Finset.sum_congr rfl fun g _ => by rw [hRHS g]

open scoped Classical in
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11)
set_option backward.isDefEq.respectTransparency false in
/-- **Coaugmentation square** for the identity `φ`:
`Q.coaugmentation ≫ gNegOne = P.coaugmentation`. -/
theorem hCoaug :
    (completeStandardResolution k ↥H).coaugmentation ≫ gNegOne H
      = (completeStandardResolutionRestricted (k := k) H).coaugmentation := by
  classical
  -- Unfold `gNegOne` to its (right-associated) definitional body; then prove the square pointwise
  -- on the underlying `k`-modules, dodging the `instances`-transparency defeq wall between
  -- `(completeStandardComplex).X (-1)` and `(dualStandardComplex).X 0` (cf. `gZero`).
  change completeStandardComplex.coaugmentation k ↥H
      ≫ ((dualStandardComplex_xIso k ↥H 0).hom ≫ transferOfMulAction H 0
        ≫ (Rep.resFunctor H.subtype).map (dualStandardComplex_xIso k G 0).inv)
      = (Rep.resFunctor H.subtype).map (completeStandardComplex.coaugmentation k G)
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  refine LinearMap.ext_ring ?_
  -- `(dualXIso_G).inv ∘ (dualXIso_G).hom = id` on underlying `k`-modules.
  have hinvhom : ∀ x, (dualStandardComplex_xIso k G 0).inv.hom.toLinearMap
        ((dualStandardComplex_xIso k G 0).hom.hom.toLinearMap x) = x := by
    intro x
    simp
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply]
  -- LHS: `↥H`-coaug ↦ `↥H`-norm ↦ (transfer) `G`-norm ↦ (dualXIso_G).inv; RHS: `G`-coaug.
  erw [coaugXIso_one ↥H, transferOfMulAction_zero_norm H, ← coaugXIso_one G]
  exact hinvhom _

-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11)
/-- **Norm-seam chain-map square** for the inclusion-induced lift.  In degree
`0 → -1` the degree-`0` component `gZero` composed with `P`'s seam differential
equals `Q`'s seam differential composed with the degree-`-1` component `gNegOne`.
It follows from the augmentation (`hAug`) and coaugmentation (`hCoaug`)
compatibilities via the seam factorisation `∂₀ = ε ≫ μ`. -/
theorem hSquare0 :
    gZero H ≫ (completeStandardResolutionRestricted (k := k) H).complex.d 0 (-1)
      = (completeStandardResolution k ↥H).complex.d 0 (-1) ≫ gNegOne H := by
  rw [(completeStandardResolutionRestricted (k := k) H).seam,
    (completeStandardResolution k ↥H).seam,
    ← Category.assoc, hAug, Category.assoc, hCoaug]

open scoped Classical in
/-- **Combinatorial heart of `hSquare1`** (fixed coface index `p`).  Summing the
inclusion of an arbitrary `G`-coordinate at position `p` over the coset fibre of
`c` equals summing, over `h : ↥H`, the coset fibre of the `↥H`-tuple obtained by
inserting `h` at `p`.  Both sides enumerate the `G`-tuples `d'` whose `p`-deleted
coset image is `c`. -/
lemma insertNth_cosetFiber_sum (p : Fin (0 + 1 + 1)) (c : Fin (0 + 1) → ↥H) :
    (∑ c' ∈ cosetFiber H 0 c, ∑ g : G,
        MonoidAlgebra.single (Fin.insertNth p g c') ((-1 : k) ^ (p : ℕ)))
      = ∑ h : ↥H, ∑ d' ∈ cosetFiber H 1 (Fin.insertNth p h c),
          MonoidAlgebra.single d' ((-1 : k) ^ (p : ℕ)) := by
  classical
  set S : Finset (Fin (0 + 1 + 1) → G) :=
    Finset.univ.filter (fun d' => (fun i => cosetRep H (Fin.removeNth p d' i)) = c) with hS
  -- Claim A: LHS = ∑_{d'∈S} single d' coef, via the bijection (c', g) ↦ insertNth p g c'.
  have hA : (∑ c' ∈ cosetFiber H 0 c, ∑ g : G,
        MonoidAlgebra.single (Fin.insertNth p g c') ((-1 : k) ^ (p : ℕ)))
      = ∑ d' ∈ S, MonoidAlgebra.single d' ((-1 : k) ^ (p : ℕ)) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij' (fun x _ => Fin.insertNth p x.2 x.1)
      (fun d' _ => (Fin.removeNth p d', d' p)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨c', g⟩ hx
      simp only [Finset.mem_product, mem_cosetFiber, Finset.mem_univ, and_true] at hx
      rw [hS, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      funext i
      rw [Fin.removeNth_insertNth]
      exact congrFun hx i
    · intro d' hd'
      rw [hS, Finset.mem_filter] at hd'
      simp only [Finset.mem_product, mem_cosetFiber, Finset.mem_univ, and_true]
      exact hd'.2
    · rintro ⟨c', g⟩ _
      simp [Fin.removeNth_insertNth, Fin.insertNth_apply_same]
    · intro d' _
      simp
    · rintro ⟨c', g⟩ _; rfl
  -- Claim B: RHS = ∑_{d'∈S} single d' coef, via fibre partition by `cosetRep (d' p)`.
  have hB : (∑ h : ↥H, ∑ d' ∈ cosetFiber H 1 (Fin.insertNth p h c),
          MonoidAlgebra.single d' ((-1 : k) ^ (p : ℕ)))
      = ∑ d' ∈ S, MonoidAlgebra.single d' ((-1 : k) ^ (p : ℕ)) := by
    rw [← Finset.sum_fiberwise S (fun d' => cosetRep H (d' p))
      (fun d' => MonoidAlgebra.single d' ((-1 : k) ^ (p : ℕ)))]
    refine Finset.sum_congr rfl fun h _ => ?_
    congr 1
    ext d'
    rw [mem_cosetFiber, hS, Finset.mem_filter, Finset.mem_filter]
    constructor
    · intro hd'
      refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · funext i
        have := congrFun hd' (p.succAbove i)
        rw [Fin.insertNth_apply_succAbove] at this
        exact this
      · have := congrFun hd' p
        rw [Fin.insertNth_apply_same] at this
        exact this
    · rintro ⟨⟨_, h1⟩, h2⟩
      funext j
      refine Fin.succAboveCases p ?_ ?_ j
      · rw [Fin.insertNth_apply_same]; exact h2
      · intro i; rw [Fin.insertNth_apply_succAbove]; exact congrFun h1 i
  rw [hA, hB]

set_option maxRecDepth 8000 in
open scoped Classical in
/-- **Core commutation identity** on the permutation modules for `hSquare1`.  The
transfer map intertwines the (self-dual) coface differentials: `transfer 0`
followed by the `G`-coface equals the `↥H`-coface followed by `transfer 1`.  On a
generator `single c 1` both sides enumerate, per coface index `p`, the `G`-tuples
`d'` whose `p`-deleted coset image is `c` (`insertNth_cosetFiber_sum`). -/
lemma transfer_coface_core :
    transferOfMulAction H 0
        ≫ (Rep.resFunctor H.subtype).map
            ((dualStandardComplex_xIso k G 0).inv ≫ (dualStandardComplex k G).d 0 1
              ≫ (dualStandardComplex_xIso k G 1).hom)
      = ((dualStandardComplex_xIso k ↥H 0).inv ≫ (dualStandardComplex k ↥H).d 0 1
            ≫ (dualStandardComplex_xIso k ↥H 1).hom)
          ≫ transferOfMulAction H 1 := by
  classical
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  refine MonoidAlgebra.lhom_ext' fun c => LinearMap.ext_ring ?_
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply]
  -- LHS: transfer then G-coface; RHS: ↥H-coface then transfer.
  change ((dualStandardComplex_xIso k G 0).inv ≫ (dualStandardComplex k G).d 0 1
            ≫ (dualStandardComplex_xIso k G 1).hom).hom.toLinearMap
        ((transferOfMulAction H 0).hom.toLinearMap (MonoidAlgebra.single c (1 : k)))
      = (transferOfMulAction H 1).hom.toLinearMap
        (((dualStandardComplex_xIso k ↥H 0).inv ≫ (dualStandardComplex k ↥H).d 0 1
            ≫ (dualStandardComplex_xIso k ↥H 1).hom).hom.toLinearMap (MonoidAlgebra.single c (1 :
              k)))
  -- toLinearMap-form restatements of the coface formula and the transfer generator lemma
  have hcofaceG : ∀ c' : Fin (0 + 1) → G,
      ((dualStandardComplex_xIso k G 0).inv ≫ (dualStandardComplex k G).d 0 1
          ≫ (dualStandardComplex_xIso k G 1).hom).hom.toLinearMap (MonoidAlgebra.single c' (1 : k))
        = ∑ p : Fin (0 + 2), ∑ g : G,
            MonoidAlgebra.single (Fin.insertNth p g c') ((-1 : k) ^ (p : ℕ)) :=
    fun c' => dualStandardComplex_xIso_conj_d 0 c'
  have hcofaceH :
      ((dualStandardComplex_xIso k ↥H 0).inv ≫ (dualStandardComplex k ↥H).d 0 1
          ≫ (dualStandardComplex_xIso k ↥H 1).hom).hom.toLinearMap (MonoidAlgebra.single c (1 : k))
        = ∑ p : Fin (0 + 2), ∑ h : ↥H,
            MonoidAlgebra.single (Fin.insertNth p h c) ((-1 : k) ^ (p : ℕ)) :=
    dualStandardComplex_xIso_conj_d 0 c
  have htr1 : ∀ (d : Fin (0 + 1 + 1) → ↥H) (r : k),
      (transferOfMulAction H 1).hom.toLinearMap (MonoidAlgebra.single d r)
        = ∑ d' ∈ cosetFiber H 1 d, MonoidAlgebra.single d' r :=
    fun d r => transferOfMulAction_hom_single H 1 d r
  -- reduce transfer 0 on the generator, then expand the G-coface on each fibre element
  rw [show (transferOfMulAction H 0).hom.toLinearMap (MonoidAlgebra.single c (1 : k))
        = ∑ c' ∈ cosetFiber H 0 c, MonoidAlgebra.single c' (1 : k) from
      transferOfMulAction_hom_single H 0 c 1]
  rw [map_sum]
  simp only [hcofaceG]
  -- RHS: expand the ↥H-coface, then transfer 1 on each generator
  rw [hcofaceH, map_sum]
  simp only [map_sum, htr1]
  -- both sides are now double/triple sums; reorganize and apply the combinatorial core per `p`
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact insertNth_cosetFiber_sum H p c

set_option maxRecDepth 8000 in
open scoped Classical in
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11)
/-- **One-below-seam chain-map square** for the inclusion-induced lift.  In degree
`-1 → -2` the component `gNegOne` composed with `P`'s differential equals `Q`'s
differential composed with `gNegTwo`.  Both differentials are `d_negSucc 0 1` of
the respective `dualStandardComplex`; conjugated through `dualStandardComplex_xIso`
they become the explicit cofaces, and the square is the transfer commutation
`transfer_coface_core`. -/
theorem hSquare1 :
    gNegOne H ≫ (completeStandardResolutionRestricted (k := k) H).complex.d (-1) (-2)
      = (completeStandardResolution k ↥H).complex.d (-1) (-2) ≫ gNegTwo H := by
  classical
  have hPd : (completeStandardResolutionRestricted (k := k) H).complex.d (-1) (-2)
      = (Rep.resFunctor H.subtype).map ((dualStandardComplex k G).d 0 1) := rfl
  have hQd : (completeStandardResolution k ↥H).complex.d (-1) (-2)
      = (dualStandardComplex k ↥H).d 0 1 := rfl
  rw [gNegOne, gNegTwo, hPd, hQd]
  have hcore := transfer_coface_core (k := k) H
  -- fold `GX0.inv ≫ dG.d` into `Gcoface0 ≫ GX1.inv` (an identity in `Rep k G`)
  have hG : (dualStandardComplex_xIso k G 0).inv ≫ (dualStandardComplex k G).d 0 1
      = ((dualStandardComplex_xIso k G 0).inv ≫ (dualStandardComplex k G).d 0 1
          ≫ (dualStandardComplex_xIso k G 1).hom) ≫ (dualStandardComplex_xIso k G 1).inv := by
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- restate the (definitionally equal) goal with `dualStandardComplex` endpoints so the
  -- `xIso` factors sit at their natural domains (dodging the `X (-1) = X 0` defeq wall)
  change (dualStandardComplex_xIso k ↥H 0).hom ≫ transferOfMulAction H 0
        ≫ (Rep.resFunctor H.subtype).map (dualStandardComplex_xIso k G 0).inv
        ≫ (Rep.resFunctor H.subtype).map ((dualStandardComplex k G).d 0 1)
      = (dualStandardComplex k ↥H).d 0 1 ≫ (dualStandardComplex_xIso k ↥H 1).hom
        ≫ transferOfMulAction H 1
        ≫ (Rep.resFunctor H.subtype).map (dualStandardComplex_xIso k G 1).inv
  -- fold `res(GX0.inv) ≫ res(dG.d)` via `hG`, then apply `hcore`
  rw [← Functor.map_comp, hG, Functor.map_comp, reassoc_of% hcore]
  -- cancel the residual `QX0H.hom ≫ QX0H.inv = 𝟙`
  simp only [Iso.hom_inv_id_assoc]

/-! ## Assembly of the full identity-covering comparison lift `g`

We now assemble the explicit low-degree data (`gZero`, `gNegOne`, `gNegTwo` with
their squares `hSquare0`, `hSquare1`) into a genuine chain map
`standardToRestrictedLift : Q.complex ⟶ P.complex` covering the identity `φ`,
with its degree `0`, `-1`, `-2` components pinned to the explicit maps.  The
construction mirrors `CompleteResolution.lift`
(CompleteResolutionComparison.lean:1330), but anchors THREE explicit low-degree
components (degrees `0`, `-1`, `-2`) instead of just the two seam anchors:
the non-negative rungs are propagated upward by `liftStepUp`, and the negative
rungs `≤ -3` downward by `liftStepDown`, with the downward recursion seeded one
step lower (at `gNegTwo`, using `hSquare1`). -/

/-- Non-negative half of the inclusion-induced comparison chain-map family,
built upward from the explicit degree-`0`/`-1` anchors `gZero`/`gNegOne` by
`liftStepUp`.  Mirror of `CompleteResolution.liftUp`. -/
private noncomputable def liftUpAux :
    ∀ m : ℕ,
      Σ' (a : (completeStandardResolution k ↥H).complex.X (Int.ofNat m)
                ⟶ (completeStandardResolutionRestricted (k := k) H).complex.X (Int.ofNat m))
         (_b : (completeStandardResolution k ↥H).complex.X (Int.ofNat m - 1)
                ⟶ (completeStandardResolutionRestricted (k := k) H).complex.X (Int.ofNat m - 1)),
        a ≫ (completeStandardResolutionRestricted (k := k) H).complex.d
              (Int.ofNat m) (Int.ofNat m - 1)
          = (completeStandardResolution k ↥H).complex.d (Int.ofNat m) (Int.ofNat m - 1) ≫ _b :=
  fun m => Nat.rec ⟨gZero H, gNegOne H, hSquare0 H⟩
    (fun m prev =>
      ⟨((completeStandardResolution k ↥H).liftStepUp
            (completeStandardResolutionRestricted (k := k) H)
            (Int.ofNat m) prev.1 prev.2.1 prev.2.2).choose,
        ((completeStandardResolution k ↥H).complex.XIsoOfEq
            (show Int.ofNat m + 1 - 1 = Int.ofNat m by ring)).hom ≫
          prev.1 ≫
          ((completeStandardResolutionRestricted (k := k) H).complex.XIsoOfEq
            (show Int.ofNat m + 1 - 1 = Int.ofNat m by ring)).inv,
        by
          have e : Int.ofNat m + 1 - 1 = Int.ofNat m := by ring
          have hcs' :
              ((completeStandardResolution k ↥H).liftStepUp
                    (completeStandardResolutionRestricted (k := k) H)
                    (Int.ofNat m) prev.1 prev.2.1 prev.2.2).choose ≫
                  (completeStandardResolutionRestricted (k := k) H).complex.d
                    (Int.ofNat m + 1) (Int.ofNat m) =
                (completeStandardResolution k ↥H).complex.d (Int.ofNat m + 1) (Int.ofNat m)
                  ≫ prev.1 :=
            ((completeStandardResolution k ↥H).liftStepUp
              (completeStandardResolutionRestricted (k := k) H)
              (Int.ofNat m) prev.1 prev.2.1 prev.2.2).choose_spec
          calc ((completeStandardResolution k ↥H).liftStepUp
                (completeStandardResolutionRestricted (k := k) H)
                (Int.ofNat m) prev.1 prev.2.1 prev.2.2).choose ≫
                (completeStandardResolutionRestricted (k := k) H).complex.d
                  (Int.ofNat m + 1) (Int.ofNat m + 1 - 1)
              = (((completeStandardResolution k ↥H).liftStepUp
                  (completeStandardResolutionRestricted (k := k) H)
                  (Int.ofNat m) prev.1 prev.2.1 prev.2.2).choose ≫
                  (completeStandardResolutionRestricted (k := k) H).complex.d
                    (Int.ofNat m + 1) (Int.ofNat m)) ≫
                    ((completeStandardResolutionRestricted (k := k) H).complex.XIsoOfEq e).inv := by
                rw [Category.assoc,
                  (completeStandardResolutionRestricted (k := k) H).complex.d_comp_XIsoOfEq_inv e]
            _ = ((completeStandardResolution k ↥H).complex.d (Int.ofNat m + 1) (Int.ofNat m)
                  ≫ prev.1) ≫
                  ((completeStandardResolutionRestricted (k := k) H).complex.XIsoOfEq e).inv := by
                rw [hcs']
            _ = (completeStandardResolution k ↥H).complex.d (Int.ofNat m + 1) (Int.ofNat m + 1 - 1)
                  ≫ ((completeStandardResolution k ↥H).complex.XIsoOfEq e).hom ≫ prev.1 ≫
                    ((completeStandardResolutionRestricted (k := k) H).complex.XIsoOfEq e).inv := by
                rw [(completeStandardResolution k ↥H).complex.d_comp_XIsoOfEq_hom_assoc e,
                  ← Category.assoc]⟩)
    m

/-- Negative half of the inclusion-induced comparison chain-map family, together
with the commuting square with the rung above.  The recursion is seeded with
THREE explicit rungs: `gNegOne` (degree `-1`, at `m = 0`) and `gNegTwo`
(degree `-2`, at `m = 1`, using `hSquare1`); the remaining rungs (`m ≥ 2`,
degrees `≤ -3`) are propagated downward by `liftStepDown`.  Mirror of
`CompleteResolution.liftDown`, anchoring one step lower. -/
private noncomputable def liftDownAux :
    ∀ m : ℕ,
      Σ' (a : (completeStandardResolution k ↥H).complex.X (Int.negSucc m)
                ⟶ (completeStandardResolutionRestricted (k := k) H).complex.X (Int.negSucc m))
         (_u : (completeStandardResolution k ↥H).complex.X (Int.negSucc m + 1)
                ⟶ (completeStandardResolutionRestricted (k := k) H).complex.X (Int.negSucc m + 1)),
        (completeStandardResolution k ↥H).complex.d (Int.negSucc m + 1) (Int.negSucc m) ≫ a
          = _u ≫ (completeStandardResolutionRestricted (k := k) H).complex.d
              (Int.negSucc m + 1) (Int.negSucc m) :=
  fun m => Nat.rec ⟨gNegOne H, gZero H, (hSquare0 H).symm⟩
    (fun m prev =>
      match m with
      | 0 => ⟨gNegTwo H, gNegOne H, (hSquare1 H).symm⟩
      | (m + 1) =>
        ⟨((completeStandardResolution k ↥H).liftStepDown
              (completeStandardResolutionRestricted (k := k) H)
              (Int.negSucc (m + 1)) prev.1 prev.2.1 prev.2.2).choose, prev.1,
          ((completeStandardResolution k ↥H).liftStepDown
              (completeStandardResolutionRestricted (k := k) H)
              (Int.negSucc (m + 1)) prev.1 prev.2.1 prev.2.2).choose_spec⟩)
    m

/-- The degreewise family of the inclusion-induced comparison lift: non-negative
degrees from `liftUpAux`, negative degrees from `liftDownAux`. -/
private noncomputable def liftFamily :
    ∀ n : ℤ, (completeStandardResolution k ↥H).complex.X n
      ⟶ (completeStandardResolutionRestricted (k := k) H).complex.X n :=
  fun n => Int.rec (fun m => (liftUpAux (k := k) H m).1) (fun m => (liftDownAux (k := k) H m).1) n

private lemma liftFamily_zero : liftFamily (k := k) H 0 = gZero H := rfl
private lemma liftFamily_negOne : liftFamily (k := k) H (-1) = gNegOne H := rfl
private lemma liftFamily_negTwo : liftFamily (k := k) H (-2) = gNegTwo H := rfl

/-- The value of the family one rung above a negative degree coincides with the
stored `u` of `liftDownAux`. -/
private lemma liftFamily_negSucc_succ (m : ℕ) :
    liftFamily (k := k) H (Int.negSucc m + 1) = (liftDownAux (k := k) H m).2.1 := by
  cases m with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- The commuting square between every pair of consecutive degrees. -/
private lemma liftFamily_comm (i : ℤ) :
    liftFamily (k := k) H (i + 1)
        ≫ (completeStandardResolutionRestricted (k := k) H).complex.d (i + 1) i
      = (completeStandardResolution k ↥H).complex.d (i + 1) i ≫ liftFamily H i := by
  cases i with
  | ofNat m =>
    exact ((completeStandardResolution k ↥H).liftStepUp
      (completeStandardResolutionRestricted (k := k) H) (Int.ofNat m)
      (liftUpAux (k := k) H m).1 (liftUpAux (k := k) H m).2.1
      (liftUpAux (k := k) H m).2.2).choose_spec
  | negSucc m =>
    rw [liftFamily_negSucc_succ (k := k) H m]
    exact (liftDownAux (k := k) H m).2.2.symm

-- blueprint.tex foundations:restr-complete (Lemma 1.19)
/-- **The inclusion-induced identity-covering comparison lift.**  The full chain
map `Q.complex ⟶ P.complex` (in our naming `(completeStandardResolution k ↥H)
⟶ (completeStandardResolutionRestricted H)`) assembled degreewise from the
explicit anchors `gZero`, `gNegOne`, `gNegTwo` and propagated by
`liftStepUp`/`liftStepDown`.

blueprint.tex `foundations:restr-complete` (Lemma 1.19). -/
noncomputable def standardToRestrictedLift :
    (completeStandardResolution k ↥H).complex
      ⟶ (completeStandardResolutionRestricted (k := k) H).complex :=
  ChainComplex.ofHom (X := (completeStandardResolution k ↥H).complex)
    (Y := (completeStandardResolutionRestricted (k := k) H).complex)
    (liftFamily (k := k) H) (liftFamily_comm H)

-- blueprint.tex foundations:restr-complete (Lemma 1.19)
/-- The identity `φ = 𝟙` is covered by `standardToRestrictedLift`: the two
`CompleteResolution.Covers` squares reduce to `hAug` and `hCoaug` (the `≫ φ` /
`φ ≫` factors collapse because `φ = 𝟙`). -/
theorem standardToRestrictedLift_covers :
    (completeStandardResolution k ↥H).Covers
      (completeStandardResolutionRestricted (k := k) H)
      (𝟙 (Rep.trivial k ↥H k)) (standardToRestrictedLift H) := by
  refine ⟨?_, ?_⟩
  · change liftFamily (k := k) H 0 ≫ (completeStandardResolutionRestricted (k := k) H).augmentation
      = (completeStandardResolution k ↥H).augmentation ≫ 𝟙 _
    rw [liftFamily_zero, Category.comp_id, hAug]
  · change (completeStandardResolution k ↥H).coaugmentation ≫ liftFamily (k := k) H (-1)
      = 𝟙 _ ≫ (completeStandardResolutionRestricted (k := k) H).coaugmentation
    rw [liftFamily_negOne, Category.id_comp, hCoaug]

@[simp] lemma standardToRestrictedLift_f_zero :
    (standardToRestrictedLift (k := k) H).f 0 = gZero H := rfl

@[simp] lemma standardToRestrictedLift_f_negOne :
    (standardToRestrictedLift (k := k) H).f (-1) = gNegOne H := rfl

@[simp] lemma standardToRestrictedLift_f_negTwo :
    (standardToRestrictedLift (k := k) H).f (-2) = gNegTwo H := rfl

end CFT.Foundations
