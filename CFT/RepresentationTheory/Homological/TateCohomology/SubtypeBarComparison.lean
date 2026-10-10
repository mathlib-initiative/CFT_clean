/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.RestrictedStandardComplex

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionInstances

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionInstancesRestricted

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionComparison

public import Mathlib.Algebra.Homology.Additive

/-!
# Foundations: the explicit subgroup-inclusion comparison chain map on the standard complexes

Positive-half (nonnegative degrees) piece of the explicit identity-covering comparison lift
between the `H`-complete resolutions (blueprint.tex `foundations:restr-complete`, Lemma 1.19,
and `foundations:tate-def`, Def. 1.11).

For a subgroup `H ⊆ G` this file builds the **explicit, recognisable comparison chain map**
induced by the subgroup inclusion `H.subtype : ↥H → G` on the standard (bar) resolutions:

  `barCmp : Rep.standardComplex k ↥H ⟶
            ((Rep.resFunctor H.subtype).mapHomologicalComplex _).obj (Rep.standardComplex k G)`

(the target being `restrictedStandardComplex H`).  Degreewise, in degree `n`,
`(standardComplex k ↥H).X n = Rep.ofMulAction k ↥H (Fin (n+1) → ↥H) = (Fin (n+1) → ↥H) →₀ k`
and the target is the restriction of `Rep.ofMulAction k G (Fin (n+1) → G)`.  The component is
`Finsupp.mapDomain (fun c => H.subtype ∘ c)` (postcompose each index tuple with the inclusion),
packaged as a `Rep k ↥H` morphism (it is `↥H`-equivariant since restriction acts on the target
through `H.subtype`).

This mirrors the STRUCTURE of `CFT/Foundations/CorestrictionBar.lean`
(`corBarComponent`/`corBarTau`), which builds the OPPOSITE-direction transfer map on
`barComplex`; here the map is the simpler natural `mapDomain` of `H.subtype` on
`standardComplex`.

-- blueprint.tex foundations:restr-complete (Lemma 1.19)

## Reuse

* `Rep.standardComplex`, `Rep.standardComplex.d`, `d_of`, `d_single`, `d_apply`, `ε`
  (Mathlib `RepresentationTheory/Homological/Resolution.lean`).
* `Rep.res`, `Rep.resFunctor`, `Functor.mapHomologicalComplex`, `res_map_hom_toLinearMap`
  (Mathlib `RepresentationTheory/Rep/Res.lean`).
* `TateCohomology.restrictedStandardComplex` (`RestrictedStandardComplex.lean`).
-/

@[expose] public section

-- Route P (gate p15-finite-refactor-1-2-gate): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary
-- (Fintype.ofFinite; proof-irrelevance defeq).
attribute [local instance] Fintype.ofFinite

open CategoryTheory Finsupp Rep

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G] (H : Subgroup G)

set_option backward.isDefEq.respectTransparency false in
/-- The degree-`n` component of the subgroup-inclusion comparison chain map:
`(standardComplex k ↥H).X n ⟶ (restrictedStandardComplex H).X n`, the `↥H`-equivariant `k`-linear
map `Finsupp.mapDomain (fun c => H.subtype ∘ c)` postcomposing each index tuple with the inclusion
`H.subtype : ↥H → G`.  It is `↥H`-equivariant because the restricted target acts through
`H.subtype`.

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
noncomputable def barCmpComponent (n : ℕ) :
    (Rep.standardComplex k ↥H).X n ⟶ (restrictedStandardComplex (k := k) H).X n :=
  Rep.ofHom ⟨MonoidAlgebra.mapDomainLinearMap k k (fun c : Fin (n + 1) → ↥H => H.subtype ∘ c),
    fun g => by
    ext c
    simp only [LinearMap.coe_comp, Function.comp_apply]
    change MonoidAlgebra.mapDomainLinearMap k k (fun c : Fin (n + 1) → ↥H => H.subtype ∘ c)
        ((Representation.ofMulAction k ↥H (Fin (n + 1) → ↥H) g) (MonoidAlgebra.single c 1))
      = (Representation.ofMulAction k G (Fin (n + 1) → G) (H.subtype g))
          (MonoidAlgebra.mapDomainLinearMap k k (fun c : Fin (n + 1) → ↥H => H.subtype ∘ c)
            (MonoidAlgebra.single c 1))
    rw [Representation.ofMulAction_single, MonoidAlgebra.mapDomainLinearMap_single,
      MonoidAlgebra.mapDomainLinearMap_single, Representation.ofMulAction_single]
    congr 1⟩

omit [Finite G] in
/-- The standard differential `(standardComplex k G).d (n + 1) n` on a generator
`MonoidAlgebra.single c r`, stated at the `.hom`-applied spelling consumers meet: the alternating
sum of the faces `single (c ∘ p.succAbove) (r * (-1) ^ p)`. -/
@[simp] lemma standardComplex_d_hom_single {G : Type u} [Group G] {n : ℕ}
    (c : Fin (n + 1 + 1) → G) (r : k) :
    ((Rep.standardComplex k G).d (n + 1) n).hom (MonoidAlgebra.single c r)
      = ∑ p : Fin (n + 1 + 1),
          MonoidAlgebra.single (c ∘ p.succAbove) (r * (-1 : k) ^ p.val) :=
  (Rep.standardComplex.d_apply k G (MonoidAlgebra.single c r)).trans
    (Rep.standardComplex.d_single c r)

omit [Finite G] in
/-- The defining degreewise formula on generators: the degree-`n` component sends the standard
generator `MonoidAlgebra.single c r` to `MonoidAlgebra.single (H.subtype ∘ c) r`. -/
@[simp] lemma barCmpComponent_hom_single (n : ℕ) (c : Fin (n + 1) → ↥H) (r : k) :
    (barCmpComponent H n).hom (MonoidAlgebra.single c r) = MonoidAlgebra.single (H.subtype ∘ c) r
      := by
  change MonoidAlgebra.mapDomainLinearMap k k (fun c : Fin (n + 1) → ↥H => H.subtype ∘ c)
    (MonoidAlgebra.single c r) = _
  rw [MonoidAlgebra.mapDomainLinearMap_single]

/-- The **subgroup-inclusion comparison chain map** on the standard resolutions,
`Rep.standardComplex k ↥H ⟶ restrictedStandardComplex H`, assembled from the components
`barCmpComponent`.  The chain-map square against the standard differentials is proved by reducing
to the generator `MonoidAlgebra.single c 1`, rewriting both sides with `standardComplex.d_single`,
and observing
that `mapDomain` of `H.subtype` commutes with the alternating-face differential because the face
maps are precomposition with `succAbove`, which commutes with postcomposition by `H.subtype`.

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
noncomputable def barCmp :
    Rep.standardComplex k ↥H ⟶ restrictedStandardComplex (k := k) H where
  f n := barCmpComponent H n
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.toLinearMap_injective
    refine MonoidAlgebra.lhom_ext' fun (c : Fin (j + 1 + 1) → ↥H) => LinearMap.ext_ring ?_
    change ((restrictedStandardComplex (k := k) H).d (j + 1) j).hom
          ((barCmpComponent H (j + 1)).hom (MonoidAlgebra.single c (1 : k)))
      = (barCmpComponent H j).hom
          (((Rep.standardComplex k ↥H).d (j + 1) j).hom (MonoidAlgebra.single c (1 : k)))
    rw [barCmpComponent_hom_single]
    -- The restricted `G`-differential agrees with the `G`-differential on underlying maps.
    change ((Rep.standardComplex k G).d (j + 1) j).hom (MonoidAlgebra.single (H.subtype ∘ c) (1 :
      k))
      = (barCmpComponent H j).hom
          (((Rep.standardComplex k ↥H).d (j + 1) j).hom (MonoidAlgebra.single c (1 : k)))
    rw [standardComplex_d_hom_single, standardComplex_d_hom_single, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (barCmpComponent_hom_single H j (c ∘ p.succAbove) _).symm

omit [Finite G] in
/-- The degree-`n` component of `barCmp` is `barCmpComponent`. -/
@[simp] lemma barCmp_f (n : ℕ) :
    (barCmp (k := k) H).f n = barCmpComponent H n := rfl

omit [Finite G] in
/-- Read-off of `barCmp` on the degree-0 generators: `(barCmp).f 0` sends `MonoidAlgebra.single c r`
to `MonoidAlgebra.single (H.subtype ∘ c) r`. -/
@[simp] lemma barCmp_f_zero_single (c : Fin 1 → ↥H) (r : k) :
    ((barCmp (k := k) H).f 0).hom (MonoidAlgebra.single c r) = MonoidAlgebra.single (H.subtype ∘ c)
      r := by
  rw [barCmp_f, barCmpComponent_hom_single]

omit [Finite G] in
/-- Read-off of `barCmp` on the degree-1 generators: `(barCmp).f 1` sends `MonoidAlgebra.single c r`
to `MonoidAlgebra.single (H.subtype ∘ c) r`. -/
@[simp] lemma barCmp_f_one_single (c : Fin 2 → ↥H) (r : k) :
    ((barCmp (k := k) H).f 1).hom (MonoidAlgebra.single c r) = MonoidAlgebra.single (H.subtype ∘ c)
      r := by
  rw [barCmp_f, barCmpComponent_hom_single]

omit [Finite G] in
/-- **Augmentation compatibility of `barCmp`.** The degree-0 component followed by the restricted
`G`-augmentation `res (standardComplex.ε k G)` equals the `↥H`-augmentation
`standardComplex.ε k ↥H`.  Both send the generator `MonoidAlgebra.single c 1 ↦ 1` (counit
`∑ nᵢ gᵢ ↦ ∑ nᵢ`), so `barCmp` intertwines the augmentations of the two standard resolutions.

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
theorem barCmpComponent_zero_comp_ε :
    barCmpComponent H 0 ≫ (Rep.resFunctor H.subtype).map (Rep.standardComplex.ε k G)
      = Rep.standardComplex.ε k ↥H := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  refine MonoidAlgebra.lhom_ext' fun (c : Fin 1 → ↥H) => LinearMap.ext_ring ?_
  change ((Rep.resFunctor H.subtype).map (Rep.standardComplex.ε k G)).hom
      ((barCmpComponent H 0).hom (MonoidAlgebra.single c (1 : k)))
    = (Rep.standardComplex.ε k ↥H).hom (MonoidAlgebra.single c (1 : k))
  rw [barCmpComponent_hom_single]
  have hres : ((Rep.resFunctor H.subtype).map (Rep.standardComplex.ε k G)).hom
      (MonoidAlgebra.single (H.subtype ∘ c) (1 : k))
      = (Rep.standardComplex.ε k G).hom (MonoidAlgebra.single (H.subtype ∘ c) (1 : k)) := rfl
  rw [hres, Rep.standardComplex.ε, Rep.standardComplex.ε]
  change Finsupp.linearCombination k (fun _ => (1 : k)) (Finsupp.single (H.subtype ∘ c) (1 : k))
    = Finsupp.linearCombination k (fun _ => (1 : k)) (Finsupp.single c (1 : k))
  rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single]

/-! ## Negative seam anchor `g₋₁` and the seam squares

The explicit identity-covering comparison lift between the `H`-complete
resolutions

  `Q := completeStandardResolution k ↥H`,  `P := completeStandardResolutionRestricted H`

has its negative-degree seam anchored by an equivariant map
`g₋₁ : Q.complex.X (-1) ⟶ P.complex.X (-1)` fitting into the coaugmentation
square (`CompleteResolution.Covers` second conjunct) and the degree `0,-1`
seam square.  The degree `-1` terms live in the DUAL half `dualStandardComplex`;
both coaugmentations are the (restricted) norm `μ`.
-/

-- `↥H` is finite because it is a subgroup of the finite group `G`.
noncomputable instance : Fintype (↥H) := Fintype.ofFinite _

/-- The **negative seam anchor** `g₋₁ : Q.complex.X (-1) ⟶ P.complex.X (-1)` of the
explicit identity-covering comparison lift between
`Q := completeStandardResolution k ↥H` and
`P := completeStandardResolutionRestricted H`.

The degree `-1` terms live in the dual half `dualStandardComplex`; a genuine
equivariant map making the coaugmentation square commute is furnished by the
coaugmentation-end base construction `CompleteResolution.liftBaseCoaug` (the
relative-injective coextension of the restricted norm `φ ≫ μ_P` along the
`k`-split coaugmentation mono `μ_Q`).  This is not a placeholder: it is the
explicit `freeCoextend` extension carrying the norm `μ` of `↥H` to the restricted
norm.

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
noncomputable def barCmpNegOne :
    (completeStandardResolution k ↥H).complex.X (-1) ⟶
      (completeStandardResolutionRestricted (k := k) H).complex.X (-1) :=
  ((completeStandardResolution k ↥H).liftBaseCoaug
    (completeStandardResolutionRestricted (k := k) H) (𝟙 _)).choose

/-- **Coaugmentation square** for the negative seam anchor: the norm seam of the
two-sided lift.  `μ_Q ≫ g₋₁ = 𝟙 ≫ μ_P`, i.e. `g₋₁` carries the `↥H`-norm to the
restricted `G`-norm.  This is the second conjunct of
`(completeStandardResolution k ↥H).Covers (completeStandardResolutionRestricted H) (𝟙) g`.

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
theorem barCmpNegOne_coaug_square :
    (completeStandardResolution k ↥H).coaugmentation ≫ barCmpNegOne H
      = (𝟙 (Rep.trivial k ↥H k)) ≫
          (completeStandardResolutionRestricted (k := k) H).coaugmentation :=
  ((completeStandardResolution k ↥H).liftBaseCoaug
    (completeStandardResolutionRestricted (k := k) H) (𝟙 _)).choose_spec

/-- The degree-0 comparison component `g₀ = barCmpComponent H 0` retyped at the
complete-resolution objects `Q.complex.X 0 ⟶ P.complex.X 0` (definitionally the
same map: both endpoints agree with the standard-complex objects at degree 0).
This retyping makes the seam-square composites syntactically homogeneous. -/
noncomputable def barCmpZero :
    (completeStandardResolution k ↥H).complex.X 0 ⟶
      (completeStandardResolutionRestricted (k := k) H).complex.X 0 :=
  barCmpComponent H 0

/-- **Augmentation compatibility at the seam**, packaged against the complete
resolutions' own augmentations: `g₀ ≫ ε_P = ε_Q`, where `g₀ = barCmpZero` is the
degree-0 component and `ε_Q`, `ε_P` are the augmentations of
`Q := completeStandardResolution k ↥H` and
`P := completeStandardResolutionRestricted H`.  This is
`barCmpComponent_zero_comp_ε` transported across the (definitional) identification
of the complete-resolution augmentations with `Rep.standardComplex.ε`. -/
theorem barCmpZero_comp_augmentation :
    barCmpZero H ≫ (completeStandardResolutionRestricted (k := k) H).augmentation
      = (completeStandardResolution k ↥H).augmentation :=
  barCmpComponent_zero_comp_ε H

/-- **Degree `0,-1` seam square** of the explicit comparison lift:
`g₀ ≫ ∂₀^P = ∂₀^Q ≫ g₋₁`, where `g₀ = barCmpZero` and `∂₀ = ε ≫ μ` is the
norm seam of each resolution.  It is reduced to the augmentation square
(`barCmpZero_comp_augmentation`) and the coaugmentation square
(`barCmpNegOne_coaug_square`) via the seam identity `∂₀ = ε ≫ μ`
(`CompleteResolution.seam`, i.e. `completeStandardComplex.d_zero_negOne_eq` and its
restricted analogue).

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
theorem barCmp_seam_square :
    barCmpZero H ≫ (completeStandardResolutionRestricted (k := k) H).complex.d 0 (-1)
      = (completeStandardResolution k ↥H).complex.d 0 (-1) ≫ barCmpNegOne H := by
  rw [(completeStandardResolutionRestricted (k := k) H).seam,
      (completeStandardResolution k ↥H).seam,
      ← Category.assoc, barCmpZero_comp_augmentation,
      Category.assoc, barCmpNegOne_coaug_square, Category.id_comp]

/-! ## Assembly of the two-sided identity-covering comparison chain map `g`

With `Q := completeStandardResolution k ↥H` and
`P := completeStandardResolutionRestricted H` (both terms of
`CompleteResolution k ↥H`), we assemble the full two-sided `ℤ`-indexed chain map

  `g : Q.complex ⟶ P.complex`

whose non-negative components are the explicit `barCmp` bar-comparison components,
whose seam anchors at degrees `0, -1` are `barCmpZero`/`barCmpNegOne`, and whose
negative tail (`n ≤ -2`) is propagated downward by the fundamental-lemma engine
`CompleteResolution.liftStepDown`.  This mirrors the proof of
`CompleteResolution.lift` in `CompleteResolutionComparison.lean`, but with the
non-negative anchors replaced by the explicit `barCmp` components and the
seam anchored by `barCmpZero`/`barCmpNegOne`.  We then read off
`Q.Covers P (𝟙 _) g`.
-/

/-- The negative tail of the comparison chain-map family, built downward from the
seam anchors `barCmpZero`/`barCmpNegOne` by `CompleteResolution.liftStepDown`.
This is the `g : Q → P` analogue of the private `CompleteResolution.liftDown`.
At index `m` it stores the map `a` at degree `Int.negSucc m`, the map `u` one
rung above (degree `Int.negSucc m + 1`), and the commuting square between them.

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
noncomputable def barCmpDown :
    ∀ m : ℕ, Σ' (a : (completeStandardResolution k ↥H).complex.X (Int.negSucc m) ⟶
                      (completeStandardResolutionRestricted (k := k) H).complex.X (Int.negSucc m))
                (_u : (completeStandardResolution k ↥H).complex.X (Int.negSucc m + 1) ⟶
                      (completeStandardResolutionRestricted (k := k) H).complex.X
                        (Int.negSucc m + 1)),
      (completeStandardResolution k ↥H).complex.d (Int.negSucc m + 1) (Int.negSucc m) ≫ a
        = _u ≫ (completeStandardResolutionRestricted (k := k) H).complex.d
                  (Int.negSucc m + 1) (Int.negSucc m) :=
  fun m => Nat.rec ⟨barCmpNegOne H, barCmpZero H, (barCmp_seam_square H).symm⟩
    (fun m prev =>
      ⟨((completeStandardResolution k ↥H).liftStepDown
            (completeStandardResolutionRestricted (k := k) H)
            (Int.negSucc m) prev.1 prev.2.1 prev.2.2).choose,
        prev.1,
        ((completeStandardResolution k ↥H).liftStepDown
            (completeStandardResolutionRestricted (k := k) H)
            (Int.negSucc m) prev.1 prev.2.1 prev.2.2).choose_spec⟩)
    m

/-- The degreewise family of the comparison chain map: on non-negative degrees
`Int.ofNat m` it is the explicit bar component `(barCmp H).f m` (retyped through
the definitional identifications of the complete-resolution objects with the
standard/restricted standard-complex objects), and on negative degrees
`Int.negSucc m` it is the downward-propagated map `(barCmpDown H m).1`. -/
noncomputable def barCmpFamily :
    ∀ n : ℤ, (completeStandardResolution k ↥H).complex.X n ⟶
      (completeStandardResolutionRestricted (k := k) H).complex.X n :=
  fun n => Int.rec (fun m => (barCmp (k := k) H).f m) (fun m => (barCmpDown H m).1) n

/-- **The explicit two-sided identity-covering comparison chain map**
`g : Q.complex ⟶ P.complex` between `Q := completeStandardResolution k ↥H` and
`P := completeStandardResolutionRestricted H`, assembled from the explicit
non-negative `barCmp` components, the seam anchors `barCmpZero`/`barCmpNegOne`,
and the downward `liftStepDown` tail.  Two-sided analogue of
`CompleteResolution.lift`, with recognisable degree `0, 1, -1` components
(see `barCmpLift_f_zero`, `barCmpLift_f_one`, `barCmpLift_f_negOne`).

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
noncomputable def barCmpLift :
    (completeStandardResolution k ↥H).complex ⟶
      (completeStandardResolutionRestricted (k := k) H).complex := by
  classical
  refine ChainComplex.ofHom
    (X := (completeStandardResolution k ↥H).complex)
    (Y := (completeStandardResolutionRestricted (k := k) H).complex)
    (barCmpFamily H) ?_
  intro i
  cases i with
  | ofNat m => exact (barCmp (k := k) H).comm (m + 1) m
  | negSucc m =>
      have hu : barCmpFamily (k := k) H (Int.negSucc m + 1) = (barCmpDown H m).2.1 := by
        cases m <;> rfl
      rw [show barCmpFamily (k := k) H (Int.negSucc m) = (barCmpDown H m).1 from rfl, hu]
      exact (barCmpDown H m).2.2.symm

/-- Degree-`0` component of `barCmpLift`: the explicit bar component
`barCmpComponent H 0`. -/
@[simp] theorem barCmpLift_f_zero :
    (barCmpLift (k := k) H).f 0 = barCmpComponent H 0 := rfl

/-- Degree-`1` component of `barCmpLift`: the explicit bar component
`barCmpComponent H 1`. -/
@[simp] theorem barCmpLift_f_one :
    (barCmpLift (k := k) H).f 1 = barCmpComponent H 1 := rfl

/-- Degree-`(-1)` component of `barCmpLift`: the negative seam anchor
`barCmpNegOne H`. -/
@[simp] theorem barCmpLift_f_negOne :
    (barCmpLift (k := k) H).f (-1) = barCmpNegOne H := rfl

/-- **The comparison chain map covers the identity.**
`Q.Covers P (𝟙 _) g` for `g = barCmpLift`: the augmentation square
(`barCmpZero_comp_augmentation`) and the coaugmentation square
(`barCmpNegOne_coaug_square`).  This is the explicit identity-covering lift
between the `↥H`-complete resolutions.

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
theorem barCmpLift_covers :
    (completeStandardResolution k ↥H).Covers
      (completeStandardResolutionRestricted (k := k) H)
      (𝟙 (Rep.trivial k ↥H k)) (barCmpLift H) := by
  refine ⟨?_, ?_⟩
  · change (barCmpLift H).f 0 ≫
      (completeStandardResolutionRestricted (k := k) H).augmentation
        = (completeStandardResolution k ↥H).augmentation ≫ 𝟙 _
    rw [barCmpLift_f_zero, Category.comp_id]
    exact barCmpZero_comp_augmentation H
  · change (completeStandardResolution k ↥H).coaugmentation ≫ (barCmpLift H).f (-1)
        = 𝟙 _ ≫ (completeStandardResolutionRestricted (k := k) H).coaugmentation
    rw [barCmpLift_f_negOne]
    exact barCmpNegOne_coaug_square H

end TateCohomology
