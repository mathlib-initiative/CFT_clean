/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Shapiro

public import CFT.RepresentationTheory.Homological.TateCohomology.TateChangeOfGroup

public import CFT.RepresentationTheory.Homological.TateCohomology.Corestriction


/-!
# Foundations: the strict pointwise value of Shapiro-inverse-then-trace

This module isolates the only genuinely *pointwise* (strict cochain equality, no
chain-homotopy) content behind the Route-A core identity
`coindResTrace_realizes_cor_chain` in `CFT/Foundations/TateChangeOfGroup.lean`.

Write `B := Rep.res H.subtype A` and
`R := (resFunctor H.subtype).mapProjectiveResolution (barResolution k G)`, the
*restricted* bar resolution.  Consider the strict cochain map

    M1 := (inhomogeneousCochainsIso (coind H.subtype B) ≪≫
            (linearYonedaObjResProjectiveResolutionIso (barResolution k G) B).symm).inv
          ≫ cochainsMap (MonoidHom.id G) (coindResTrace A H)

a morphism of complexes `R.complex.linearYonedaObj k B ⟶ inhomogeneousCochains A`.
Both `inhomogeneousCochainsIso` and `linearYonedaObjResProjectiveResolutionIso`
are strict degreewise isomorphisms (the latter built componentwise from
`Rep.resCoindHomEquiv`), and `cochainsMap` is a genuine chain map, so `M1`
carries **no** homotopy data — the only Ext/homotopy comparison
(`groupCohomologyIso B n R`) is deferred to sibling `-2`.

The `MODULE NOTE` from the task applies: `Shapiro.lean` imports
`TateChangeOfGroup.lean`, so the `shCounit` machinery cannot be imported back into
it; this module imports both.

## Main results

* `coindResShapiroCochain_apply_leftCoset` — the degreewise pointwise value of
  `M1` as a **left-coset** sum over `G ⧸ H`:
  `(M1.f n).hom f σ = Σ_{q : G ⧸ H} A.ρ q.out (f.hom (MonoidAlgebra.single σ (MonoidAlgebra.single
  q.out⁻¹ 1)))`.
* `coindResShapiroCochain_apply` — the same value reindexed to a **right-coset**
  sum over `Quotient (rightRel H)` using the normalised transversal `corRep`,
  matching the shape of `corCochain`'s coset-transfer formula
  (`CFT/Foundations/Corestriction.lean`):
  `(M1.f n).hom f σ = Σ_{q} A.ρ (corRep H q)⁻¹ (f.hom (MonoidAlgebra.single σ (MonoidAlgebra.single
  (corRep H q) 1)))`.

Blueprint: `foundations:tate-cor-res` (Prop. 1.20).
-/

@[expose] public section

open CategoryTheory Finsupp groupCohomology Rep Representation

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- The strict (homotopy-free) cochain map `M1` of the module docstring:
Shapiro's degreewise inverse iso followed by the finite-index trace
`coindResTrace`, a morphism
`R.complex.linearYonedaObj k B ⟶ inhomogeneousCochains A`
where `B := Rep.res H.subtype A` and `R` is the restricted bar resolution. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — strict Shapiro-inverse-then-trace map
noncomputable def coindResShapiroCochain (A : Rep k G) (H : Subgroup G) [Finite G] :
    ((resFunctor H.subtype).mapProjectiveResolution (barResolution k G)).complex.linearYonedaObj k
        (Rep.res H.subtype A) ⟶ inhomogeneousCochains A :=
  (groupCohomology.inhomogeneousCochainsIso (coind H.subtype (Rep.res H.subtype A)) ≪≫
      (groupCohomology.linearYonedaObjResProjectiveResolutionIso
        (barResolution k G) (Rep.res H.subtype A)).symm).inv
    ≫ groupCohomology.cochainsMap (MonoidHom.id G) (coindResTrace A H)

/-- **Left-regular action on a restricted bar generator.** The `H`-action on the `n`-th object
of the restricted bar resolution sends the generator `single σ (single c r)` to
`single σ (single (h * c) r)`.  This is Mathlib's `free_single_single` read through the
identifications `(F.mapProjectiveResolution P).complex.X n = F.obj (P.complex.X n)`,
`(barResolution k G).complex = barComplex k G` and `(barComplex k G).X n = free k G (Fin n → G)`,
all of which hold by unfolding Mathlib definitions only. -/
theorem resBarResolution_X_ρ_single_single (H : Subgroup G) (n : ℕ) (h : H) (σ : Fin n → G)
    (c : G) (r : k) :
    (((resFunctor H.subtype).mapProjectiveResolution (barResolution k G)).complex.X n).ρ h
      (Finsupp.single σ (MonoidAlgebra.single c r)) =
      Finsupp.single σ (MonoidAlgebra.single ((h : G) * c) r) :=
  free_single_single (h : G) c σ r

/-- **Coordinates of Shapiro's strict degreewise inverse.** For a cochain `f` on the restricted
bar resolution, the inverse of the strict Shapiro iso
`inhomogeneousCochainsIso (coind H.subtype B) ≪≫
(linearYonedaObjResProjectiveResolutionIso _ B).symm`
sends `f` to the cochain whose value at `σ`, read at `g : G`, is
`f (single σ (single g 1))`.
Only Mathlib definitions (`freeLiftLEquiv`, `resCoindHomEquiv`, the bar objects) unfold. -/
theorem shapiroCochainIso_inv_f_hom_apply_apply (A : Rep k G) (H : Subgroup G) (n : ℕ)
    (f : (((resFunctor H.subtype).mapProjectiveResolution
        (barResolution k G)).complex.linearYonedaObj k (Rep.res H.subtype A)).X n)
    (σ : Fin n → G) (g : G) :
    (((groupCohomology.inhomogeneousCochainsIso (coind H.subtype (Rep.res H.subtype A)) ≪≫
      (groupCohomology.linearYonedaObjResProjectiveResolutionIso
        (barResolution k G) (Rep.res H.subtype A)).symm).inv.f n).hom f σ : G → A) g
      = f.hom (Finsupp.single σ (MonoidAlgebra.single g (1 : k))) := by
  have h := congrArg f.hom (free_single_single (k := k) g (1 : G) σ (1 : k))
  rw [mul_one] at h
  exact h

attribute [local instance] Fintype.ofFinite in
/-- **Strict degreewise pointwise value of `M1` — left-coset form**
(`foundations:tate-cor-res`, Prop. 1.20).

For a cochain `f` on the restricted bar resolution and inhomogeneous arguments
`σ`, the value of `M1 = coindResShapiroCochain` is the left-coset transfer sum
`Σ_{q : G ⧸ H} A.ρ q.out (f (MonoidAlgebra.single σ (MonoidAlgebra.single q.out⁻¹ 1)))`,
over the `Quotient.out`
transversal of `G ⧸ H`.  This is the strict (no chain-homotopy) content behind
`coindResTrace_realizes_cor_chain`: it unfolds `cochainsMap`, the strict Shapiro
degreewise iso (`linearYonedaObjResProjectiveResolutionIso` via `resCoindHomEquiv`
and `inhomogeneousCochainsIso` via `freeLiftLEquiv`), and the trace's coset-sum
value (`coindResTrace_eq_shCounit` + `shCounit_hom_apply`). -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — pointwise value, left-coset form
theorem coindResShapiroCochain_apply_leftCoset (A : Rep k G) (H : Subgroup G)
    [Finite G] [Finite (G ⧸ H)] (n : ℕ)
    (f : (((resFunctor H.subtype).mapProjectiveResolution
        (barResolution k G)).complex.linearYonedaObj k (Rep.res H.subtype A)).X n)
    (σ : Fin n → G) :
    ((coindResShapiroCochain A H).f n).hom f σ
      = ∑ q : G ⧸ H, A.ρ (q.out : G)
          (f.hom (Finsupp.single σ (MonoidAlgebra.single (q.out : G)⁻¹ (1 : k)))) := by
  -- Peel `M1.f n` into the trace `cochainsMap` read-off (Mathlib) and the strict Shapiro
  -- inverse, rewrite the trace as the Shapiro counit, and read off coordinates.
  rw [coindResShapiroCochain, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    cochainsMap_id_f_hom_eq_compLeft, LinearMap.compLeft_apply, Function.comp_apply,
    IntertwiningMap.toLinearMap_apply, coindResTrace_eq_shCounit, shCounit_hom_apply]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [shapiroCochainIso_inv_f_hom_apply_apply]

/-- **Representative-independence of the coset-transfer summand.**
The summand `A.ρ g⁻¹ (f (MonoidAlgebra.single σ (MonoidAlgebra.single g 1)))` of the pointwise
transfer value
depends only on the right coset `⟦g⟧ ∈ H \ G`: if `⟦c⟧ = ⟦d⟧` then the two
summands agree.  This is exactly the `H`-equivariance of `f` (`hom_comm_apply`)
together with the left-regular action `free.ρ h (MonoidAlgebra.single σ (MonoidAlgebra.single c 1))
=
MonoidAlgebra.single σ (MonoidAlgebra.single (h*c) 1)`; it is what lets us replace the
`Quotient.out`
transversal by the normalised `corRep` transversal of `Corestriction.lean`. -/
-- blueprint.tex foundations:cor (remark: each entry lies in `H`, representative-independence)
theorem coindResShapiroCochain_summand_congr (A : Rep k G) (H : Subgroup G) (n : ℕ)
    (f : (((resFunctor H.subtype).mapProjectiveResolution
        (barResolution k G)).complex.linearYonedaObj k (Rep.res H.subtype A)).X n)
    (σ : Fin n → G) {c d : G}
    (h : Quotient.mk (QuotientGroup.rightRel H) c = Quotient.mk _ d) :
    A.ρ c⁻¹ (f.hom (Finsupp.single σ (MonoidAlgebra.single c (1 : k))))
      = A.ρ d⁻¹ (f.hom (Finsupp.single σ (MonoidAlgebra.single d (1 : k)))) := by
  -- `c ≈ d` gives `d * c⁻¹ ∈ H`; write `t := ⟨d*c⁻¹, _⟩ : H`, so `d = t*c`.
  have hmem : d * c⁻¹ ∈ H := QuotientGroup.rightRel_apply.mp (Quotient.exact h)
  set t : H := ⟨d * c⁻¹, hmem⟩ with ht
  have htc : ((t : H) : G) * c = d := by rw [ht]; simp [mul_assoc]
  -- `H`-equivariance of `f`: `f (free.ρ t (MonoidAlgebra.single σ (MonoidAlgebra.single c 1))) =
  -- A.ρ t (f (…))`.
  have hcomm : f.hom (Finsupp.single σ (MonoidAlgebra.single (((t : H) : G) * c) (1 : k)))
      = A.ρ ((t : H) : G) (f.hom (Finsupp.single σ (MonoidAlgebra.single c (1 : k)))) := by
    have hc := Rep.hom_comm_apply f t (Finsupp.single σ (MonoidAlgebra.single c (1 : k)))
    rw [resBarResolution_X_ρ_single_single, Rep.coe_res_obj_ρ', Subgroup.coe_subtype] at hc
    exact hc
  rw [← htc, hcomm, mul_inv_rev, map_mul, Module.End.mul_apply,
    ← Module.End.mul_apply, ← map_mul]
  simp

attribute [local instance] Fintype.ofFinite in
/-- **Strict degreewise pointwise value of `M1` — right-coset (`corRep`) form**
(`foundations:tate-cor-res`, Prop. 1.20).

Reindexing `coindResShapiroCochain_apply_leftCoset` from the left cosets `G ⧸ H`
(with `Quotient.out`) to the right cosets `Quotient (rightRel H)` with the
**normalised** transversal `corRep` of `CFT/Foundations/Corestriction.lean`
(via the inversion bijection `quotientRightRelEquivQuotientLeftRel` and the
representative-independence `coindResShapiroCochain_summand_congr`), the pointwise
value of `M1` takes the same right-coset transfer shape as `corCochain`:
`(M1.f n) f σ = Σ_{q} A.ρ (corRep H q)⁻¹ (f (MonoidAlgebra.single σ (MonoidAlgebra.single (corRep H
q) 1)))`.
Sibling `-2` feeds this value through `groupCohomologyIso B n R` (the homotopy
comparison) to reach `homologyMap corCochainMap`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — right-coset (corRep) pointwise value
theorem coindResShapiroCochain_apply (A : Rep k G) (H : Subgroup G)
    [Finite G] [Finite (G ⧸ H)] (n : ℕ)
    (f : (((resFunctor H.subtype).mapProjectiveResolution
        (barResolution k G)).complex.linearYonedaObj k (Rep.res H.subtype A)).X n)
    (σ : Fin n → G) :
    ((coindResShapiroCochain A H).f n).hom f σ
      = ∑ q : Quotient (QuotientGroup.rightRel H), A.ρ (corRep H q)⁻¹
          (f.hom (Finsupp.single σ (MonoidAlgebra.single (corRep H q) (1 : k)))) := by
  classical
  rw [coindResShapiroCochain_apply_leftCoset]
  -- inversion bijection `e : G ⧸ H ≃ H \ G`, `q ↦ ⟦q.out⁻¹⟩`.
  set e : G ⧸ H ≃ Quotient (QuotientGroup.rightRel H) :=
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm with he
  have heq : ∀ q : G ⧸ H, e q = Quotient.mk'' ((q.out : G)⁻¹) := by
    intro q
    conv_lhs => rw [← Quotient.out_eq' q]
    rfl
  -- pin `Fintype (G ⧸ H)` to `ofFinite` so `sum_equiv`'s `Finset.univ` matches the
  -- goal's sum (which elaborates through the file's `Fintype.ofFinite` instance)
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  refine Fintype.sum_equiv e
    (fun q => A.ρ (q.out : G) (f.hom (Finsupp.single σ (MonoidAlgebra.single (q.out : G)⁻¹ (1 :
      k)))))
    (fun q => A.ρ (corRep H q)⁻¹ (f.hom (Finsupp.single σ (MonoidAlgebra.single (corRep H q) (1 :
      k)))))
    (fun q => ?_)
  -- termwise: reconcile `q.out` (left) with `corRep (e q)` (right, normalised).
  have hval : A.ρ (q.out : G) (f.hom (Finsupp.single σ (MonoidAlgebra.single (q.out : G)⁻¹ (1 :
    k))))
      = A.ρ ((q.out : G)⁻¹)⁻¹
          (f.hom (Finsupp.single σ (MonoidAlgebra.single (q.out : G)⁻¹ (1 : k)))) := by
    rw [inv_inv]
  rw [hval]
  refine coindResShapiroCochain_summand_congr A H n f σ ?_
  -- `⟦q.out⁻¹⟧ = ⟦corRep (e q)⟧` since `corRep` represents its coset and `e q = ⟦q.out⁻¹⟧`.
  rw [corRep_spec, heq]

end TateCohomology
