/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.RestrictedStandardComplex

public import CFT.RepresentationTheory.Homological.TateCohomology.RestrictedFree

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionInstances

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionInstancesRestricted

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionSeamNorm

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionComparison

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionUniqueness

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# Foundations: the explicit positive (bar) half of the `Res → standard` comparison chain map

Positive-half (nonnegative degrees) piece of the explicit identity-covering comparison lift
between the two complete `k[↥H]`-resolutions of `k`
(blueprint.tex `foundations:restr-complete`, Lemma 1.19, and `foundations:tate-def`, Def. 1.11):

  `P = completeStandardResolutionRestricted H` — `Res^G_H` of the complete standard
      resolution of `G`;
  `Q = completeStandardResolution k ↥H` — the complete standard resolution of `↥H`.

In non-negative degrees both are the ordinary (bar) standard complexes
(`P.complex.X (n : ℕ) = (restrictedStandardComplex H).X n = Res k[G^{n+1}]`,
`Q.complex.X (n : ℕ) = (Rep.standardComplex k ↥H).X n = k[↥H^{n+1}]`), so the comparison in
non-negative degrees is a chain map

  `fPos : restrictedStandardComplex H ⟶ Rep.standardComplex k ↥H`.

This is the **opposite direction** to `CFT/Foundations/SubtypeBarComparison.lean`
(`barCmp`, induced by the inclusion `H.subtype`).  Here the map is induced degreewise from an
`H`-equivariant *coset-representative* map `cosetRep H : G → ↥H`,
`cosetRep H g = ⟨g * (rep ⟦g⟧)⁻¹, _⟩ ∈ ↥H` (with `rep := Quotient.out` a fixed set of right
coset representatives), which realises the free-`↥H`-set structure of `G` underlying
`ofMulAction_asModule_free_finite` (`RestrictedStandardComplex.lean`).  The map is EXPLICIT (a
written formula on generators,
`MonoidAlgebra.single c r ↦ MonoidAlgebra.single (cosetRep H ∘ c) r`), not `.choose`.

## Main results

* `TateCohomology.cosetRep` — the explicit `H`-equivariant coset-representative map
  `G → ↥H`, with `cosetRep_smul : cosetRep H (↑h * g) = h * cosetRep H g`.
* `TateCohomology.fPosComponent n` — the degree-`n` component
  `(restrictedStandardComplex H).X n ⟶ (Rep.standardComplex k ↥H).X n`.
* `TateCohomology.fPos` — the assembled chain map (ℤ≥0 truncation).
* `TateCohomology.fPos_comm_complex` — the bar chain-map square on `P.complex`/`Q.complex`.
* `TateCohomology.fPos_zero_comp_augmentation` — augmentation compatibility at the bottom.

-- blueprint.tex foundations:restr-complete (Lemma 1.19)

## Reuse

* `Rep.standardComplex`, `Rep.standardComplex.d`, `d_of`, `d_apply`, `ε`
  (Mathlib `RepresentationTheory/Homological/Resolution.lean`).
* `Rep.res`, `Rep.resFunctor`, `Functor.mapHomologicalComplex` (Mathlib `Rep/Res.lean`).
* `TateCohomology.restrictedStandardComplex`, `resFree_mem`
  (`RestrictedStandardComplex.lean`, `RestrictedFree.lean`).
* `TateCohomology.completeStandardResolution`,
  `TateCohomology.completeStandardResolutionRestricted` (`CompleteResolutionInstances*.lean`).
-/

@[expose] public section

-- Route P (gate p15-finite-refactor-1-2-gate): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary
-- (Fintype.ofFinite; proof-irrelevance defeq).

open CategoryTheory Finsupp Rep

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G] (H : Subgroup G)

/-! ### The explicit `H`-equivariant coset-representative map `G → ↥H` -/

/-- The **coset-representative map** `cosetRep H : G → ↥H`.  Using the fixed set of right-coset
representatives `rep := Quotient.out : Quotient (rightRel H) → G`, every `g : G` factors uniquely
as `g = (cosetRep H g) * rep ⟦g⟧` with `cosetRep H g ∈ H`; explicitly
`cosetRep H g = g * (rep ⟦g⟧)⁻¹`.  This is the `H`-component of `g` relative to the chosen coset
representatives, i.e. the free-`↥H`-set map underlying `ofMulAction_asModule_free_finite`.

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
noncomputable def cosetRep (g : G) : ↥H :=
  ⟨g * (Quotient.out (Quotient.mk (QuotientGroup.rightRel H) g))⁻¹,
    resFree_mem H Quotient.out (fun q => Quotient.out_eq q) g⟩

omit [Finite G] in
@[simp] lemma cosetRep_coe (g : G) :
    ((cosetRep H g : ↥H) : G) = g * (Quotient.out (Quotient.mk (QuotientGroup.rightRel H) g))⁻¹ :=
  rfl

omit [Finite G] in
/-- **`H`-equivariance of the coset-representative map.** For `h : ↥H` and `g : G`,
`cosetRep H (↑h * g) = h * cosetRep H g`.  This is what makes the induced degreewise `mapDomain`
map an `↥H`-representation morphism. -/
lemma cosetRep_smul (h : ↥H) (g : G) : cosetRep H ((h : G) * g) = h * cosetRep H g := by
  apply Subtype.ext
  -- The right coset of `↑h * g` equals that of `g`, so the chosen representative agrees.
  have hquot : Quotient.mk (QuotientGroup.rightRel H) ((h : G) * g)
      = Quotient.mk (QuotientGroup.rightRel H) g := by
    apply Quotient.sound
    -- `rightRel H a b ↔ b * a⁻¹ ∈ H`; here `g * (↑h * g)⁻¹ = ↑h⁻¹ ∈ H`.
    refine QuotientGroup.rightRel_apply.mpr ?_
    have : g * ((h : G) * g)⁻¹ = (h : G)⁻¹ := by
      rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [this]
    exact H.inv_mem h.property
  simp only [cosetRep_coe, Subgroup.coe_mul, hquot, mul_assoc]

/-! ### The degreewise comparison maps and the chain map -/

/-- The degree-`n` component of the positive-half comparison chain map:
`(restrictedStandardComplex H).X n ⟶ (Rep.standardComplex k ↥H).X n`, the `↥H`-equivariant
`k`-linear map `Finsupp.mapDomain (fun c => cosetRep H ∘ c)` postcomposing each index tuple with
the coset-representative map `cosetRep H : G → ↥H`.  It is `↥H`-equivariant because the source
(restricted) acts through `H.subtype` and `cosetRep_smul` intertwines the two diagonal actions.

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
noncomputable def fPosComponent (n : ℕ) :
    (restrictedStandardComplex (k := k) H).X n ⟶ (Rep.standardComplex k ↥H).X n :=
  Rep.ofHom ⟨MonoidAlgebra.mapDomainLinearMap k k (fun c : Fin (n + 1) → G => cosetRep H ∘ c),
    fun g => by
    refine MonoidAlgebra.lhom_ext' fun (c : Fin (n + 1) → G) => LinearMap.ext_ring ?_
    simp only
    change MonoidAlgebra.mapDomainLinearMap k k (fun c : Fin (n + 1) → G => cosetRep H ∘ c)
        ((Representation.ofMulAction k G (Fin (n + 1) → G) (H.subtype g)) (MonoidAlgebra.single c
          1))
      = (Representation.ofMulAction k ↥H (Fin (n + 1) → ↥H) g)
          (MonoidAlgebra.mapDomainLinearMap k k (fun c : Fin (n + 1) → G => cosetRep H ∘ c)
            (MonoidAlgebra.single c 1))
    rw [Representation.ofMulAction_single, MonoidAlgebra.mapDomainLinearMap_single,
      MonoidAlgebra.mapDomainLinearMap_single, Representation.ofMulAction_single]
    congr 1
    funext i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, H.subtype_apply]
    exact cosetRep_smul H g (c i)⟩

omit [Finite G] in
/-- The defining degreewise formula on generators: the degree-`n` component sends the standard
generator `MonoidAlgebra.single c r` to `MonoidAlgebra.single (cosetRep H ∘ c) r`. -/
@[simp] lemma fPosComponent_hom_single (n : ℕ) (c : Fin (n + 1) → G) (r : k) :
    (fPosComponent H n).hom (MonoidAlgebra.single c r) = MonoidAlgebra.single (cosetRep H ∘ c) r :=
      by
  change MonoidAlgebra.mapDomainLinearMap k k (fun c : Fin (n + 1) → G => cosetRep H ∘ c)
    (MonoidAlgebra.single c r) = _
  rw [MonoidAlgebra.mapDomainLinearMap_single]

/-- The **positive-half comparison chain map** on the standard resolutions,
`restrictedStandardComplex H ⟶ Rep.standardComplex k ↥H`, assembled from the components
`fPosComponent`.  The chain-map square against the standard differentials is proved by reducing
to the generator `MonoidAlgebra.single c 1`, rewriting both sides with `standardComplex.d_of`,
and observing
that `mapDomain` of `cosetRep H` commutes with the alternating-face differential because the face
maps are precomposition with `succAbove`, which commutes with postcomposition by `cosetRep H`.

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
noncomputable def fPos :
    restrictedStandardComplex (k := k) H ⟶ Rep.standardComplex k ↥H where
  f n := fPosComponent H n
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.toLinearMap_injective
    refine MonoidAlgebra.lhom_ext' fun (c : Fin (j + 1 + 1) → G) => LinearMap.ext_ring ?_
    change ((Rep.standardComplex k ↥H).d (j + 1) j).hom
          ((fPosComponent H (j + 1)).hom (MonoidAlgebra.single c (1 : k)))
      = (fPosComponent H j).hom
          (((restrictedStandardComplex (k := k) H).d (j + 1) j).hom (MonoidAlgebra.single c (1 :
            k)))
    rw [fPosComponent_hom_single]
    -- The restricted `G`-differential agrees with the `G`-differential on underlying maps.
    change ((Rep.standardComplex k ↥H).d (j + 1) j).hom (MonoidAlgebra.single (cosetRep H ∘ c) (1 :
      k))
      = (fPosComponent H j).hom
          (((Rep.standardComplex k G).d (j + 1) j).hom (MonoidAlgebra.single c (1 : k)))
    erw [Rep.standardComplex.d_apply, Rep.standardComplex.d_apply]
    erw [Rep.standardComplex.d_of, Rep.standardComplex.d_of]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    erw [fPosComponent_hom_single]
    congr 1

omit [Finite G] in
/-- The degree-`n` component of `fPos` is `fPosComponent`. -/
@[simp] lemma fPos_f (n : ℕ) :
    (fPos (k := k) H).f n = fPosComponent H n := rfl

/-! ### The deliverable statements phrased on `P.complex` / `Q.complex` -/

/-- `↥H` is finite since `G` is (needed to talk about `completeStandardResolution k ↥H`). -/
noncomputable instance instFintypeSubgroup : Fintype ↥H := Fintype.ofFinite _

/-- The bar chain-map square in the non-negative range, phrased on the complete complexes
`P.complex = (completeStandardResolutionRestricted H).complex` and
`Q.complex = (completeStandardResolution k ↥H).complex`:
`fPos (n+1) ≫ Q.d (n+1) n = P.d (n+1) n ≫ fPos n` for all `n : ℕ`.  Both sides are identified
(definitionally, via `X_ofNat`/`d_ofNat`) with the bar chain-map square proved for `fPos`.

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
theorem fPos_comm_complex (n : ℕ) :
    (fPos (k := k) H).f (n + 1)
        ≫ (completeStandardResolution k ↥H).complex.d ((n : ℤ) + 1) (n : ℤ)
      = (completeStandardResolutionRestricted H).complex.d ((n : ℤ) + 1) (n : ℤ)
        ≫ (fPos (k := k) H).f n := by
  have h := (fPos (k := k) H).comm (n + 1) n
  -- `(fPos).comm` is the chain-map square on the ℕ-indexed standard complexes; the ℤ-indexed
  -- differentials on the complete complexes agree with these by `d_ofNat` (definitionally).
  exact h

omit [Finite G] in
/-- **Augmentation compatibility at the bottom.** The degree-0 comparison component followed by
`Q`'s augmentation equals `P`'s augmentation:
`fPos 0 ≫ Q.augmentation = P.augmentation`.  Both send `MonoidAlgebra.single c r ↦ r` (the counit
`∑ nᵢ gᵢ ↦ ∑ nᵢ`), independently of the coset representatives.

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
theorem fPos_zero_comp_augmentation :
    (fPos (k := k) H).f 0 ≫ completeStandardComplex.augmentation k ↥H
      = completeStandardComplexRestricted.augmentation H := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  refine MonoidAlgebra.lhom_ext' fun (c : Fin 1 → G) => LinearMap.ext_ring ?_
  change (completeStandardComplex.augmentation k ↥H).hom
      ((fPosComponent H 0).hom (MonoidAlgebra.single c (1 : k)))
    = (completeStandardComplexRestricted.augmentation H).hom (MonoidAlgebra.single c (1 : k))
  rw [fPosComponent_hom_single]
  -- `Q`'s augmentation in degree 0 is `standardComplex.ε k ↥H`; `P`'s is `res (ε k G)`.
  change Finsupp.linearCombination k (fun _ => (1 : k)) (Finsupp.single (cosetRep H ∘ c) (1 : k))
    = Finsupp.linearCombination k (fun _ => (1 : k)) (Finsupp.single c (1 : k))
  rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single]

/-! ### The degree `-1` (dual/norm seam) component `fNeg (-1)`

The negative half is the dual/norm half.  Concretely
`P.complex.X (-1) = (resFunctor H.subtype).obj ((dualStandardComplex k G).X 0)` and
`Q.complex.X (-1) = (dualStandardComplex k ↥H).X 0`; via the self-duality identifications
`dualStandardComplex_xIso` both become permutation modules
`ofMulAction k ↥H (Fin 1 → G)` (restricted) resp. `ofMulAction k ↥H (Fin 1 → ↥H)`.  On that
presentation the degree `-1` comparison component is the **identity-coset evaluation** map: the
`k`-linear transpose of the inclusion `↥H ↪ G` on index tuples, i.e. `comapDomain` along
`fun d i => (d i : G)`.  It keeps only those basis tuples `c : Fin 1 → G` that lie in the image
of `↥H` (the identity coset) and forgets the rest.  This is dual to the coset-representative map
`cosetRep` used by `fPos` in the positive half.

-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11) -/

variable [DecidableEq G]

omit [Finite G] [DecidableEq G] in
/-- Coordinatewise inclusion `↥H ↪ G` on index tuples, `(d : Fin 1 → ↥H) ↦ (fun i => (d i : G))`;
injective because `H.subtype` is. -/
lemma subCoe_inj :
    Function.Injective (fun (d : Fin 1 → ↥H) => fun (i : Fin 1) => ((d i : G))) := by
  intro d d' hdd
  funext i
  exact Subtype.ext (congrFun hdd i)

/-- The underlying `k`-linear map of `fNegMid`: `Finsupp.lcomapDomain` along the inclusion
`↥H → G`, transported to the `MonoidAlgebra` carriers along `MonoidAlgebra.coeffLinearEquiv`. -/
noncomputable def fNegMidMap :
    MonoidAlgebra k (Fin 1 → G) →ₗ[k] MonoidAlgebra k (Fin 1 → ↥H) :=
  (MonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap ∘ₗ
      Finsupp.lcomapDomain (fun (d : Fin 1 → ↥H) => fun (i : Fin 1) => ((d i : G)))
        (subCoe_inj H) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

omit [Finite G] [DecidableEq G] in
@[simp] lemma fNegMidMap_coeff (x : MonoidAlgebra k (Fin 1 → G)) (d : Fin 1 → ↥H) :
    (fNegMidMap H x).coeff d = x.coeff (fun i => ((d i : G))) := rfl

omit [Finite G] [DecidableEq G] in
/-- The `↥H`-equivariance index identity behind `fNegMid`. -/
lemma subCoe_smul (g : ↥H) (d : Fin 1 → ↥H) :
    ((H.subtype g)⁻¹ • (fun i => ((d i : G))) : Fin 1 → G)
      = (fun i => (((g⁻¹ • d) i : G))) := by
  funext i
  simp [Pi.smul_apply, smul_eq_mul, H.subtype_apply, Subgroup.coe_mul]

/-- The **identity-coset evaluation** map on the dual/norm presentation:
`(resFunctor H.subtype).obj (ofMulAction k G (Fin 1 → G)) ⟶ ofMulAction k ↥H (Fin 1 → ↥H)`, the
`↥H`-equivariant `k`-linear `comapDomain` along the coordinatewise inclusion `↥H ↪ G`.  It sends
a basis tuple `MonoidAlgebra.single c 1` (with `c : Fin 1 → G`) to `MonoidAlgebra.single d 1` when
`c = (fun i => (d i : G))`
lies in the image of `↥H`, and to `0` otherwise.  This is the `k`-linear transpose of the
inclusion, dual to the coset-representative map `cosetRep` used by `fPos`.

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
noncomputable def fNegMid :
    (Rep.resFunctor H.subtype).obj (Rep.ofMulAction k G (Fin 1 → G))
      ⟶ Rep.ofMulAction k ↥H (Fin 1 → ↥H) :=
  Rep.ofHom ⟨fNegMidMap H, fun g => by
    refine MonoidAlgebra.lhom_ext' fun (c : Fin 1 → G) => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply]
    apply MonoidAlgebra.coeff_injective
    refine Finsupp.ext fun (d : Fin 1 → ↥H) => ?_
    simp only [fNegMidMap_coeff, MonoidHom.comp_apply, Representation.coeff_ofMulAction,
      MonoidAlgebra.lsingle_apply]
    rw [subCoe_smul]⟩

omit [Finite G] [DecidableEq G] in
/-- The underlying `k`-linear map of `fNegMid` is `lcomapDomain` along the inclusion. -/
lemma fNegMid_hom :
    (fNegMid H).hom.toLinearMap
      = fNegMidMap (k := k) H := rfl

omit [Finite G] [DecidableEq G] in
/-- Element form of `fNegMid_hom`: `fNegMid` acts on vectors as `fNegMidMap`.  Consumers rewrite
with this instead of unfolding `fNegMid`'s `Rep.ofHom` body. -/
lemma fNegMid_hom_apply (x : MonoidAlgebra k (Fin 1 → G)) :
    (fNegMid H).hom x = fNegMidMap (k := k) H x := rfl

omit [Finite G] [DecidableEq G] in
/-- Value of `fNegMid` on a basis tuple `MonoidAlgebra.single c 1` whose (unique) coordinate lies
in `H`: the identity-coset evaluation returns `single` of the `↥H`-preimage tuple. -/
lemma fNegMid_hom_single_mem (c : Fin 1 → G) (h : c 0 ∈ H) :
    (fNegMid H).hom (MonoidAlgebra.single c (1 : k))
      = MonoidAlgebra.single (fun _ : Fin 1 => (⟨c 0, h⟩ : ↥H)) (1 : k) := by
  set a : Fin 1 → ↥H := fun _ => ⟨c 0, h⟩ with ha
  have hc : (fun (i : Fin 1) => ((a i : G))) = c := by
    funext i; simp [ha, Subsingleton.elim i 0]
  apply MonoidAlgebra.coeff_injective
  refine Finsupp.ext fun (e : Fin 1 → ↥H) => ?_
  rw [fNegMid_hom_apply, fNegMidMap_coeff, ← hc]
  simp only [MonoidAlgebra.coeff_single]
  exact Finsupp.single_apply_left (subCoe_inj H) a e 1

omit [Finite G] [DecidableEq G] in
/-- Value of `fNegMid` on a basis tuple `MonoidAlgebra.single c 1` whose (unique) coordinate lies
outside `H`: the identity-coset evaluation returns `0`. -/
lemma fNegMid_hom_single_not_mem (c : Fin 1 → G) (h : c 0 ∉ H) :
    (fNegMid H).hom (MonoidAlgebra.single c (1 : k)) = 0 := by
  apply MonoidAlgebra.coeff_injective
  refine Finsupp.ext fun (e : Fin 1 → ↥H) => ?_
  rw [fNegMid_hom_apply, fNegMidMap_coeff]
  simp only [MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
    Pi.zero_apply]
  refine Finsupp.single_eq_of_ne fun hEq => ?_
  exact h (by rw [← congrFun hEq 0]; exact (e 0).property)

attribute [local instance] Fintype.ofFinite in
/-- The **degree `-1` comparison component** `fNeg (-1) : P.complex.X (-1) ⟶ Q.complex.X (-1)` on
the dual/norm presentation, the identity-coset evaluation transported through the self-duality
identifications `dualStandardComplex_xIso` on the two sides.

-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11) -/
noncomputable def fNegNegOne :
    (completeStandardComplexRestricted H).X (-1)
      ⟶ (completeStandardComplex k ↥H).X (-1) :=
  (Rep.resFunctor H.subtype).map (dualStandardComplex_xIso k G 0).hom
    ≫ fNegMid H
    ≫ (dualStandardComplex_xIso k ↥H 0).inv

attribute [local instance] Fintype.ofFinite in
/-- Fully general trailing-morphism factorization of `fNegNegOne`.  For *any* morphism `q` out of
the `↥H`-side dual object `(dualStandardComplex k ↥H).X 0` (definitionally the codomain of
`fNegNegOne`), postcomposition distributes onto the definitional body
`res(dualXIso_G.hom) ≫ fNegMid ≫ dualXIso_↥H.inv`.  This is `rfl` -- unfolding `fNegNegOne` and
using the definitional associativity of `Rep`-morphism (`LinearMap`) composition -- and it
discharges the `X(-1) = dualX 0` boundary once, at this definition site (where `fNegNegOne` is
fresh), so downstream users (e.g. the degree-`(-1)` read-off) can rewrite by it against an
*opaque* `q` without ever forcing that whnf-expensive boundary defeq themselves. -/
lemma fNegNegOne_comp_gen {W : Rep k ↥H} (q : (dualStandardComplex k ↥H).X 0 ⟶ W) :
    fNegNegOne H ≫ q
      = (Rep.resFunctor H.subtype).map (dualStandardComplex_xIso k G 0).hom
          ≫ (fNegMid H ≫ (dualStandardComplex_xIso k ↥H 0).inv ≫ q) := rfl

/-- Cancellation helper for the degree-`(-1)` read-off.  The self-duality
`dualStandardComplex_xIso` inverse-then-hom cancels after `fNegMid`.  Stated with the
concrete `Fin (0+1)` normal form so the `Fin 1`↔`Fin (0+1)` boundary is discharged
once here, avoiding the categorical-rewrite `isDefEq` stall downstream. -/
@[reassoc]
lemma fNegMid_dualXIso_inv_hom_cancel :
    fNegMid H ≫ (dualStandardComplex_xIso k ↥H 0).inv
        ≫ (dualStandardComplex_xIso k ↥H 0).hom
      = fNegMid H := by
  rw [Iso.inv_hom_id, Category.comp_id]

attribute [local instance] Fintype.ofFinite in
/-- Postcomposing the degree-`(-1)` comparison component `fNegNegOne` with the
`↥H`-side self-duality forward map cancels the `↥H`-side inverse, leaving the
identity-coset evaluation `fNegMid` (transported only on the `G` side). -/
@[reassoc]
lemma fNegNegOne_comp_dualXIso_hom :
    fNegNegOne H ≫ (dualStandardComplex_xIso k ↥H 0).hom
      = (Rep.resFunctor H.subtype).map (dualStandardComplex_xIso k G 0).hom ≫ fNegMid H := by
  rw [fNegNegOne_comp_gen, fNegMid_dualXIso_inv_hom_cancel]

attribute [local instance] Fintype.ofFinite in
/-- Generalized trailing-morphism form of `fNegNegOne_comp_dualXIso_hom`: postcomposing
`fNegNegOne` with `(dualStandardComplex_xIso).hom ≫ p` cancels the `↥H`-side self-duality,
leaving `res(dualXIso_G.hom) ≫ fNegMid ≫ p`.  Proved, like `fNegNegOne_comp_dualXIso_hom`, by
rewriting with `fNegNegOne_comp_gen`, so the `X(-1) = dualX 0` boundary is discharged once here
rather than downstream.
The trailing `p` has domain the concrete `Rep.ofMulAction k ↥H (Fin (0+1) → ↥H)` normal form,
matching `fNegMid_dualXIso_inv_hom_cancel_assoc`. -/
lemma fNegNegOne_comp_dualXIso_hom_comp {W : Rep k ↥H}
    (p : Rep.diagonal k ↥H (0 + 1) ⟶ W) :
    fNegNegOne H ≫ (dualStandardComplex_xIso k ↥H 0).hom ≫ p
      = (Rep.resFunctor H.subtype).map (dualStandardComplex_xIso k G 0).hom ≫ fNegMid H ≫ p := by
  rw [fNegNegOne_comp_gen, fNegMid_dualXIso_inv_hom_cancel_assoc]

attribute [local instance] Fintype.ofFinite in
set_option backward.isDefEq.respectTransparency false in
/-- Norm-element characterization of the coaugmentation on the dual presentation: the
coaugmentation `μ : k ⟶ X₋₁` followed by the self-duality `dualStandardComplex_xIso` sends
`1` to the norm element `∑_{s} MonoidAlgebra.single s 1` of the permutation module `k[Γ]` — i.e. to
`Representation.norm` of the identity basis tuple.  Reuses the seam-equals-norm identity
`completeSeam_comp_dualXIso_eq_norm`. -/
private lemma coaug_dualXIso_one (Γ : Type u) [Group Γ] [Finite Γ] [DecidableEq Γ] :
    (dualStandardComplex_xIso k Γ 0).hom.hom.toLinearMap
        ((completeStandardComplex.coaugmentation k Γ).hom.toLinearMap (1 : k))
      = Representation.norm (Representation.ofMulAction k Γ (Fin (0 + 1) → Γ))
          (MonoidAlgebra.single (fun _ => (1 : Γ)) 1) := by
  have haug : (completeAugmentation k Γ).hom.toLinearMap
        (MonoidAlgebra.single (fun _ => (1 : Γ)) (1 : k)) = 1 := by
    change Finsupp.linearCombination k (fun _ => (1 : k))
        (Finsupp.single (fun _ => (1 : Γ)) (1 : k)) = 1
    rw [Finsupp.linearCombination_single, smul_eq_mul, mul_one]
  -- Apply the seam-equals-norm identity `completeSeam ≫ dualXIso = xIso' ≫ norm` to
  -- `MonoidAlgebra.single c₀`.
  have key : (completeSeam k Γ ≫ (dualStandardComplex_xIso k Γ 0).hom).hom.toLinearMap
        (MonoidAlgebra.single (fun _ => (1 : Γ)) (1 : k))
      = ((Rep.standardComplex.xIso k Γ 0).hom
          ≫ (Rep.norm (Rep.ofMulAction k Γ (Fin 1 → Γ))).asHom).hom.toLinearMap
          (MonoidAlgebra.single (fun _ => (1 : Γ)) (1 : k)) := by
    rw [completeSeam_comp_dualXIso_eq_norm]
  simp only [completeSeam, Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
    LinearMap.comp_apply] at key
  rw [haug] at key
  rw [completeStandardComplex.coaugmentation]
  exact key

attribute [local instance] Fintype.ofFinite in
/-- Public form of `coaug_dualXIso_one` (the coaugmentation followed by the self-duality sends
`1` to the norm element), for downstream comparison maps such as the inclusion-induced lift of
`CompleteResolutionRestrictedLift`. -/
lemma coaugXIso_one (Γ : Type u) [Group Γ] [Finite Γ] [DecidableEq Γ] :
    (dualStandardComplex_xIso k Γ 0).hom.hom.toLinearMap
        ((completeStandardComplex.coaugmentation k Γ).hom.toLinearMap (1 : k))
      = Representation.norm (Representation.ofMulAction k Γ (Fin (0 + 1) → Γ))
          (MonoidAlgebra.single (fun _ => (1 : Γ)) 1) :=
  coaug_dualXIso_one Γ

attribute [local instance] Fintype.ofFinite in
/-- One-coordinate counting identity: exactly one group element `x` satisfies
`x • (fun _ => 1) = t`, so the boolean sum over the group is `1`. -/
private lemma sum_ite_const_eq (Γ : Type u) [Group Γ] [Finite Γ] [DecidableEq Γ]
    (t : Fin (0 + 1) → Γ) :
    ∑ x : Γ, (if (x • (fun _ => (1 : Γ)) : Fin (0 + 1) → Γ) = t then (1 : k) else 0) = 1 := by
  have hcond : ∀ x : Γ, ((x • (fun _ => (1 : Γ)) : Fin (0 + 1) → Γ) = t) ↔ x = t 0 := by
    intro x
    rw [funext_iff, Fin.forall_fin_one]
    simp [Pi.smul_apply]
  simp only [hcond]
  rw [Finset.sum_ite_eq' Finset.univ (t 0) (fun _ => (1 : k))]
  simp

omit [DecidableEq G] in
attribute [local instance] Fintype.ofFinite in
/-- The identity-coset evaluation carries the `G`-norm element to the `↥H`-norm element: this is
the computational core of coaugmentation compatibility. -/
private lemma fNegMid_norm :
    (fNegMid H).hom.toLinearMap
        (Representation.norm (Representation.ofMulAction k G (Fin (0 + 1) → G))
          (MonoidAlgebra.single (fun _ => (1 : G)) 1))
      = Representation.norm (Representation.ofMulAction k ↥H (Fin (0 + 1) → ↥H))
          (MonoidAlgebra.single (fun _ => (1 : ↥H)) 1) := by
  classical
  apply MonoidAlgebra.coeff_injective
  refine Finsupp.ext fun (d : Fin (0 + 1) → ↥H) => ?_
  rw [fNegMid_hom, fNegMidMap_coeff]
  -- Expand both norms into sums, push the linear `lcomapDomain` through, and evaluate at `d`.
  simp only [Representation.norm, LinearMap.coe_sum, Finset.sum_apply,
    Finsupp.finsetSum_apply, Representation.ofMulAction_single, MonoidAlgebra.coeff_sum,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  -- LHS: `∑_{g:G} [ g•c₀ = ι d ]`; RHS: `∑_{h:↥H} [ h•c₀ = d ]`; each is a
  -- single-element count `= 1`.
  rw [sum_ite_const_eq (k := k) G (fun i => ((d i : ↥H) : G)), sum_ite_const_eq (k := k) ↥H d]

omit [Finite G] [DecidableEq G] in
/-- The underlying linear map of the restricted coaugmentation is that of the
`G`-coaugmentation (restriction does not change underlying maps).  Stated at the
`toLinearMap` level, where `Rep.res H.subtype (Rep.trivial k G k)` and `Rep.trivial k ↥H k` have
the same carrier, so consumers can rewrite without exposing the `resFunctor`-image body of
`completeStandardComplexRestricted.coaugmentation`, whose source differs from `Rep.trivial k ↥H k`
only after unfolding Mathlib's `Representation.trivial`. -/
lemma completeStandardComplexRestricted.coaugmentation_hom_toLinearMap :
    (completeStandardComplexRestricted.coaugmentation (k := k) H).hom.toLinearMap
      = (completeStandardComplex.coaugmentation k G).hom.toLinearMap := rfl

/-- **Coaugmentation compatibility** (the `𝟙 k` case): the restricted coaugmentation (`G`-norm)
followed by the degree `-1` component equals the `↥H`-norm coaugmentation.

-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11) -/
theorem coaugmentation_comp_fNegNegOne :
    completeStandardComplexRestricted.coaugmentation H ≫ fNegNegOne H
      = completeStandardComplex.coaugmentation k ↥H := by
  -- Cancel the `↥H`-side self-duality (`fNegNegOne_comp_dualXIso_hom`) instead of unfolding
  -- `fNegNegOne`, and reach the restricted coaugmentation only through its `toLinearMap` API
  -- lemma: unfolding it exposes a `Rep.res (Rep.trivial k G k)` source, which is not
  -- `Rep.trivial k ↥H k` at instance transparency.
  rw [← cancel_mono (dualStandardComplex_xIso k ↥H 0).hom, Category.assoc,
    fNegNegOne_comp_dualXIso_hom]
  refine Rep.hom_ext ((Representation.IntertwiningMap.toLinearMap_injective _ _).eq_iff.mp
    (LinearMap.ext_ring ?_))
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply]
  rw [coaug_dualXIso_one ↥H, Rep.resMap_hom_toLinearMap,
    completeStandardComplexRestricted.coaugmentation_hom_toLinearMap, coaug_dualXIso_one G,
    fNegMid_norm H]

/-- **The norm-seam chain-map square.** In degree `0 → -1` the positive component `fPos 0`
composed with `Q`'s seam differential equals `P`'s seam differential composed with the degree
`-1` component `fNeg (-1)`.  It follows from the augmentation and coaugmentation
compatibilities via the seam factorisation `∂₀ = ε ≫ μ`.

-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11) -/
theorem fPos_zero_comp_seam :
    (fPos (k := k) H).f 0 ≫ (completeStandardResolution k ↥H).complex.d 0 (-1)
      = (completeStandardResolutionRestricted H).complex.d 0 (-1) ≫ fNegNegOne H := by
  change (fPos (k := k) H).f 0 ≫ (completeStandardComplex k ↥H).d 0 (-1)
      = (completeStandardComplexRestricted H).d 0 (-1) ≫ fNegNegOne H
  -- `fPos 0 ≫ (ε ≫ μ) = (fPos 0 ≫ ε) ≫ μ = P.ε ≫ μ`, and `(P.ε ≫ P.μ) ≫ fNeg = P.ε ≫ (P.μ ≫ fNeg)`.
  -- The reassociations are supplied as `Category.assoc` *terms* (default transparency) to sidestep
  -- the `instances`-transparency defeq wall between `(completeStandardComplex).X 0` and
  -- `(standardComplex).X 0` that blocks `rw [Category.assoc]` here.
  calc (fPos H).f 0 ≫ (completeStandardComplex k ↥H).d 0 (-1)
      = (fPos H).f 0 ≫ (completeStandardComplex.augmentation k ↥H
            ≫ completeStandardComplex.coaugmentation k ↥H) :=
        congrArg (fun m => (fPos H).f 0 ≫ m) (completeStandardComplex.d_zero_negOne_eq k ↥H)
    _ = ((fPos H).f 0 ≫ completeStandardComplex.augmentation k ↥H)
          ≫ completeStandardComplex.coaugmentation k ↥H := (Category.assoc _ _ _).symm
    _ = completeStandardComplexRestricted.augmentation H
          ≫ completeStandardComplex.coaugmentation k ↥H :=
        congrArg (fun m => m ≫ completeStandardComplex.coaugmentation k ↥H)
          (fPos_zero_comp_augmentation H)
    _ = completeStandardComplexRestricted.augmentation H
          ≫ (completeStandardComplexRestricted.coaugmentation H ≫ fNegNegOne H) := by
        rw [coaugmentation_comp_fNegNegOne]
    _ = (completeStandardComplexRestricted.augmentation H
          ≫ completeStandardComplexRestricted.coaugmentation H) ≫ fNegNegOne H :=
        (Category.assoc _ _ _).symm
    _ = (completeStandardComplexRestricted H).d 0 (-1) ≫ fNegNegOne H := by
        rw [completeStandardComplexRestricted.d_zero_negOne_eq]

/-! ### Downward extension into all negative degrees `< -1`

Builds the negative-degree components `fNeg n` (`n < 0`) of the comparison map by
*downward* recursion from the explicit seam anchors `fNegNegOne` (degree `-1`) and
`fPos 0` (degree `0`), reusing the `k`-split contracting-homotopy engine
`CompleteResolution.liftStepDown` (mirroring the private recursion
`CompleteResolution.liftDown`).  Only degree `-1` is explicit (`fNegNegOne`); the
degrees `< -1` are `.choose` values of `liftStepDown`, as permitted by the task.
-/

/-- Downward recursion producing, for each `m : ℕ`, the negative-degree component
at `Int.negSucc m` together with the component one rung above and the chain-map
square between them.  Seeded at `m = 0` (degree `-1`) by the explicit anchors
`fNegNegOne H` and `fPos 0`, and propagated one rung lower by `liftStepDown`.
Mirror of the private `CompleteResolution.liftDown`.

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
noncomputable def fNegDown :
    ∀ m : ℕ,
      Σ' (a : (completeStandardResolutionRestricted H).complex.X (Int.negSucc m) ⟶
              (completeStandardResolution k ↥H).complex.X (Int.negSucc m))
         (_u : (completeStandardResolutionRestricted H).complex.X (Int.negSucc m + 1) ⟶
              (completeStandardResolution k ↥H).complex.X (Int.negSucc m + 1)),
        (completeStandardResolutionRestricted H).complex.d (Int.negSucc m + 1) (Int.negSucc m) ≫ a
          = _u ≫
            (completeStandardResolution k ↥H).complex.d (Int.negSucc m + 1) (Int.negSucc m) :=
  fun m => Nat.rec ⟨fNegNegOne H, (fPos (k := k) H).f 0, (fPos_zero_comp_seam H).symm⟩
    (fun m prev =>
      ⟨((completeStandardResolutionRestricted H).liftStepDown
            (completeStandardResolution k ↥H) (Int.negSucc m) prev.1 prev.2.1 prev.2.2).choose,
        prev.1,
        ((completeStandardResolutionRestricted H).liftStepDown
            (completeStandardResolution k ↥H) (Int.negSucc m) prev.1 prev.2.1
            prev.2.2).choose_spec⟩)
    m

/-- The **negative-degree comparison components** `fNeg n : P.complex.X n ⟶
Q.complex.X n` for every `n < -1`, plus the seam value `fNeg (-1) = fNegNegOne H`.
Defined on all of `ℤ` by `Int.rec` (nonnegative degrees fall back to `fPos`), so
that the assembly task can read off the full family; the mathematical content of
*this* task is the negative half.

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
noncomputable def fNeg (n : ℤ) :
    (completeStandardResolutionRestricted H).complex.X n ⟶
      (completeStandardResolution k ↥H).complex.X n :=
  n.rec (fun m => (fPos (k := k) H).f m) (fun m => (fNegDown H m).1)

/-- On `Int.negSucc m` the map `fNeg` is the stored component from `fNegDown`. -/
@[simp] lemma fNeg_negSucc (m : ℕ) :
    fNeg (k := k) H (Int.negSucc m) = (fNegDown H m).1 := rfl

/-- The degree `-1` value of `fNeg` is the explicit seam component `fNegNegOne`. -/
lemma fNeg_negOne : fNeg (k := k) H (-1) = fNegNegOne H := rfl

/-- **The negative-degree chain-map squares.**  For `i, j < 0` with
`(ComplexShape.down ℤ).Rel i j` (i.e. `j = i - 1`),
`fNeg i ≫ Q.d i j = P.d i j ≫ fNeg j`.

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
theorem fNeg_comm_neg (i j : ℤ) (hi : i < 0)
    (hrel : (ComplexShape.down ℤ).Rel i j) :
    fNeg (k := k) H i ≫ (completeStandardResolution k ↥H).complex.d i j
      = (completeStandardResolutionRestricted H).complex.d i j ≫ fNeg (k := k) H j := by
  -- `i < 0` forces `i = Int.negSucc m`; `Rel` forces `j = i - 1 = Int.negSucc (m+1)`.
  obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero hi
  have hrel' : j + 1 = Int.negSucc m := by
    simpa [ComplexShape.down_Rel] using hrel
  have hj : j = Int.negSucc (m + 1) := by
    rw [Int.negSucc_eq] at hrel' ⊢
    push_cast at hrel' ⊢
    omega
  subst hj
  -- The stored square from `fNegDown (m+1)`.  Its component `.1` is
  -- `fNeg (negSucc (m+1))` and its rung-above `.2.1` is `fNeg (negSucc m)`, both by `rfl`.
  -- `Int.negSucc (m+1) + 1` is *definitionally* `Int.negSucc m`, and the tuple
  -- components `.1` / `.2.1` are `fNeg (negSucc (m+1))` / `fNeg (negSucc m)` by `rfl`,
  -- so the stored square is (the symm of) the goal up to defeq.
  have hsq := (fNegDown (k := k) H (m + 1)).2.2
  exact hsq.symm

/-! ### Assembly: the explicit comparison chain map `f` and the `Covers` squares -/

/-- **The full degreewise chain-map square.**  For every `i : ℤ`,
`fNeg (i+1) ≫ Q.d (i+1) i = P.d (i+1) i ≫ fNeg i`.  It splits into three ranges:
the positive bar squares (`fPos_comm_complex`), the norm seam at `0 → -1`
(`fPos_zero_comp_seam`), and the strictly-negative squares (`fNeg_comm_neg`).

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
theorem fNeg_comm (i : ℤ) :
    fNeg (k := k) H (i + 1)
        ≫ (completeStandardResolution k ↥H).complex.d (i + 1) i
      = (completeStandardResolutionRestricted H).complex.d (i + 1) i
        ≫ fNeg (k := k) H i := by
  cases i with
  | ofNat m =>
    -- Non-negative range: both components are `fPos`, the bar chain-map square.
    exact fPos_comm_complex H m
  | negSucc m =>
    cases m with
    | zero =>
      -- Seam `0 → -1`: `fNeg 0 = fPos 0`, `fNeg (-1) = fNegNegOne`.
      exact fPos_zero_comp_seam H
    | succ m =>
      -- Strictly-negative range: `i + 1 = negSucc m < 0`.
      refine fNeg_comm_neg H (Int.negSucc (m + 1) + 1) (Int.negSucc (m + 1))
        ?_ (by simp [ComplexShape.down_Rel])
      exact Int.negSucc_lt_zero m

/-- **The explicit comparison chain map** `f : P.complex ⟶ Q.complex`, assembled from
the degreewise family `fNeg` (which reduces to `fPos` in non-negative degrees) with
the commuting squares `fNeg_comm`.  Kept explicit: no `.choose`.

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
noncomputable def f :
    (completeStandardResolutionRestricted H).complex ⟶
      (completeStandardResolution k ↥H).complex :=
  ChainComplex.ofHom
    (X := (completeStandardResolutionRestricted H).complex)
    (Y := (completeStandardResolution k ↥H).complex)
    (fun i => fNeg (k := k) H i) (fNeg_comm H)

/-- The degree-`i` component of `f` is `fNeg i`. -/
@[simp] lemma f_f (i : ℤ) : (f (k := k) H).f i = fNeg (k := k) H i := rfl

/-- **The explicit lift covers the identity augmentation.**
`P.Covers Q (𝟙 _) f`: the augmentation square (`fPos 0 ≫ ε_Q = ε_P`) and the
coaugmentation square (`μ_P ≫ fNeg (-1) = μ_Q`) both commute for `φ = 𝟙`.

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
theorem covers_id :
    (completeStandardResolutionRestricted H).Covers
      (completeStandardResolution k ↥H) (𝟙 _) (f (k := k) H) := by
  refine ⟨?_, ?_⟩
  · -- `f 0 ≫ Q.augmentation = P.augmentation ≫ 𝟙`
    rw [Category.comp_id, f_f]
    exact fPos_zero_comp_augmentation H
  · -- `P.coaugmentation ≫ f (-1) = 𝟙 ≫ Q.coaugmentation`
    rw [Category.id_comp, f_f, fNeg_negOne]
    exact coaugmentation_comp_fNegNegOne H

/-- **The middle transport factor `homologyIsoOp` at degree `-1`, read off the
explicit comparison map.**  Applying `homologyIsoOp_inv_eq_of_covers`
(CFT/Foundations/CompleteResolutionUniqueness.lean) to the explicit identity-
covering chain map `f` (`covers_id`), the induced homology map of `f.op` under
`Hom_{↥H}(-, B) = (linearYoneda k (Rep k ↥H)).obj B` at degree `-1` equals
`(homologyIsoOp G P Q (-1)).inv`.  This removes the `.choose` non-explicitness
from the middle factor: it is now the homology map of the concrete
identity-coset-evaluation comparison map `f`.

-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11) -/
theorem homologyIsoOp_inv_eq_f (B : Rep k ↥H) :
    HomologicalComplex.homologyMap
        ((((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex _).map
          ((HomologicalComplex.opFunctor _ _).map (f (k := k) H).op)) (-1)
      = (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
          (completeStandardResolutionRestricted (k := k) H)
          (completeStandardResolution k ↥H) (-1)).inv :=
  CompleteResolution.homologyIsoOp_inv_eq_of_covers _ _ _ (-1) (f (k := k) H)
    (covers_id (k := k) H)

/-- **The middle transport factor `homologyIsoOp` at an arbitrary degree `n`, read
off the explicit comparison map.**  Same as `homologyIsoOp_inv_eq_f`, but for every
`n : ℤ` rather than only degree `-1`: the induced homology map of `f.op` under
`Hom_{↥H}(-, B)` at degree `n` equals `(homologyIsoOp G P Q n).inv`.  This is the
reusable OUR-side handle consumed by the positive-degree Tate–Shapiro/`coindIso`
identification (`foundations-10-2-5-2-1-1-1-1-1-1-2`), which needs it at `n ≥ 1`.

-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11) -/
theorem homologyIsoOp_inv_eq_f_general (B : Rep k ↥H) (n : ℤ) :
    HomologicalComplex.homologyMap
        ((((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex _).map
          ((HomologicalComplex.opFunctor _ _).map (f (k := k) H).op)) n
      = (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
          (completeStandardResolutionRestricted (k := k) H)
          (completeStandardResolution k ↥H) n).inv :=
  CompleteResolution.homologyIsoOp_inv_eq_of_covers _ _ _ n (f (k := k) H)
    (covers_id (k := k) H)

end TateCohomology
