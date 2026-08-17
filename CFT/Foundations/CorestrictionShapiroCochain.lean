/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.Shapiro
import CFT.Foundations.TateChangeOfGroup
import CFT.Foundations.Corestriction

attribute [local instance] Fintype.ofFinite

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

open CategoryTheory Finsupp groupCohomology Rep Representation

namespace CFT.Foundations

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

set_option backward.isDefEq.respectTransparency false in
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
  -- The whole strict composite `M1.f n` — the two strict degreewise isos
  -- (`resCoindHomEquiv` for `linearYonedaObjResProjectiveResolutionIso`, `freeLiftLEquiv`
  -- for `inhomogeneousCochainsIso`) followed by postcomposition with the trace
  -- (`cochainsMap`) — is definitionally the trace applied to `f` read at the bar
  -- generator `MonoidAlgebra.single σ (MonoidAlgebra.single 1 1)` via `resCoindToHom`.
  have hbig : ((coindResShapiroCochain A H).f n).hom f σ
      = (coindResTrace A H).hom
          ((resCoindToHom H.subtype ((barComplex k G).X n) (Rep.res H.subtype A) f).hom
            (Finsupp.single σ (MonoidAlgebra.single (1 : G) (1 : k)))) := rfl
  -- Rewrite the trace as the Shapiro counit and expand its left-coset value.
  rw [hbig, coindResTrace_eq_shCounit, shCounit_hom_apply]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  congr 1
  rw [resCoindToHom_hom_apply_coe, free_single_single, mul_one]
  rfl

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
    erw [Rep.coe_res_obj_ρ', Rep.coe_res_obj_ρ', free_single_single] at hc
    exact hc
  rw [← htc, hcomm, mul_inv_rev, map_mul, Module.End.mul_apply,
    ← Module.End.mul_apply, ← map_mul]
  simp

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
    change (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm q = _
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

end CFT.Foundations
