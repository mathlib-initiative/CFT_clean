/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.HomologyMackeyInvariantsSideBase
import CFT.ProfiniteCohomology.HomologyMackeyDeflationBase
import CFT.ProfiniteCohomology.HomologyRestrictionBaseTransferSum
import CFT.Foundations.HomologyGroupIsoBase

/-!
# ASSEMBLY of the base-degree (`n = 0`) `H0Iso` characterization of the invariants
# homology Mackey side (SIDE-A)

This module composes the three per-factor base-degree characterizations of the
four transport factors of `homologyMackeyInvariantsSide A U K 0` to prove the
SIDE-A base-degree bridge lemma: after transport through `groupHomology.H0Iso`,
the invariants Mackey side sends the coinvariants class `[x]` of `x ∈ A` to the
coinvariants class of the genuine `A^{U∩K}`-lift `invLiftNormSumCorLayer A K U x`
(= `normSumCorLayer A K U x`), the `G⧸U`-norm double-coset sum.

## Route

`homologyMackeyInvariantsSide A U K 0` is the four-factor composite

```
deflationHomology A U 0
  ≫ homologyRes (Rep.quotientToInvariants A U) (corLayerSubgroup K U) 0
  ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U) (tateLayerRelabelIso A K) 0).inv
  ≫ (groupHomology.functor k (K ⧸ U.subgroupOf K) 0).map fixedInclRes
```

We push the `H0Iso` identification through each factor:

* FACTOR-1 (deflation): `deflationHomology_H0Iso_base` — `[x] ↦ [⟨N_U x⟩]`.
* FACTOR-2 (homology restriction / Shapiro): `homologyRes_zero_H0Iso_coinv` —
  `[w] ↦ [∑_{c ∈ L\(G⧸U)} (Rep.quotientToInvariants A U).ρ (c.out) w]`.
* FACTOR-3 (group relabel iso): `groupHomologyIsoOfCompatiblePair_H0Iso_inv_coinvariantsMk`
  — `[v] ↦ [φ.hom v] = [v]` (the coefficient iso `tateLayerRelabelIso` is the identity).
* FACTOR-4 (coefficient inclusion): `H0π_comp_map` / `H0π_comp_H0Iso_hom` (as in the
  deflation factor) — `[v] ↦ [fixedInclRes v]`.

The substantive glue (`invLift_eq_fixedInclRes_transferSum`) reconciles the FACTOR-2
transversal `Quotient.out c` (over `rightCosets (corLayerSubgroup K U)`) with the
double-`out` lift `gcLift = corLayerLiftToG`: the underlying vector of
`(Rep.quotientToInvariants A U).ρ (Quotient.out c) ⟨N_U x⟩` in `A.V` is
`A.ρ (gcLift K U c) (N_U x)`,
because `(gcLift K U c : G⧸U) = Quotient.out c` (`corLayerLiftToG = Quotient.out ∘
Quotient.out`) and `Rep.quotientToInvariants A U` acts on invariants by `A.ρ` of any lift.
Summed and
included via `fixedInclRes` (identity on underlying vectors), this is exactly
`normSumCorLayer A K U x = invLiftNormSumCorLayer A K U x`.

## Reuse

`homologyMackeyInvariantsSide` (`HomologyMackeySides.lean`), `invLiftNormSumCorLayer`
(`HomologyMackeyInvariantsSideBase.lean`), `deflationHomology_H0Iso_base`
(`HomologyMackeyDeflationBase.lean`), `homologyRes_zero_H0Iso_coinv`
(`HomologyRestrictionBaseTransferSum.lean`),
`groupHomologyIsoOfCompatiblePair_H0Iso_inv_coinvariantsMk`
(`Foundations/HomologyGroupIsoBase.lean`), `corLayerLiftToG` / `gcLift`
(`DoubleCosetIndex.lean` / `DoubleCosetMatching.lean`), `H0π_comp_map` /
`H0π_comp_H0Iso_hom` / `coinvariantsMk_comp_H0Iso_inv` (Mathlib).

-- blueprint.tex profinite-cohom:functor-limit (b) (SIDE-A base-degree assembly)
-/

open CategoryTheory Rep Representation CFT.Foundations

namespace CFT.ProfiniteCohomology

-- Named replacement for `attribute [local instance] Fintype.ofFinite` (port standard rule 1).
private noncomputable local instance instFintypeOfFiniteLocal (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
  (A : Rep k G) (K U : Subgroup G) [U.Normal] [Finite ↥K] [Finite ↥U]

omit [Finite G] [Finite ↥K] in
/-- **Underlying-vector value of the FACTOR-2 transfer summand.**  For a double coset
`c : rightCosets (corLayerSubgroup K U)`, the underlying `A.V`-vector of the
`Rep.quotientToInvariants A U`-action of `Quotient.out c` on the norm lift `⟨N_U x⟩` is
`A.ρ (gcLift K U c) (N_U x)`.  The key input is that the double-`out` transversal lift
`corLayerLiftToG K U c` represents `Quotient.out c` in `G ⧸ U`. -/
-- blueprint.tex profinite-cohom:functor-limit (b/c) — transfer summand underlying vector
theorem coe_fixedRep_out_normLift (x : A.V)
    (c : rightCosets (corLayerSubgroup K U)) :
    (((Rep.quotientToInvariants A U).ρ (Quotient.out c)
        ⟨normEndo A U x, normEndo_mem_invariants A U x⟩ : (Rep.quotientToInvariants A U).V) : A.V)
      = A.ρ (gcLift K U c) (normEndo A U x) := by
  -- `(gcLift K U c : G ⧸ U) = Quotient.out c`.
  have hout : ((gcLift K U c : G) : G ⧸ U) = Quotient.out c := by
    simp only [gcLift, corLayerLiftToG]
    exact Quotient.out_eq (Quotient.out c : G ⧸ U)
  rw [← hout]
  rfl

omit [Finite ↥K] in
/-- **Substantive glue: the FACTOR-2 and FACTOR-4 transfer sum is the `A^{U∩K}`-lift.**  Applying
the coefficient inclusion `fixedInclRes` to the FACTOR-2 right-coset transfer sum
`∑_{c} (Rep.quotientToInvariants A U).ρ (c.out) ⟨N_U x⟩` yields exactly the canonical
`A^{U∩K}`-lift `invLiftNormSumCorLayer A K U x` of the `G⧸U`-norm double-coset sum
`normSumCorLayer A K U x`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — transfer sum = normSumCorLayer lift
theorem invLift_eq_fixedInclRes_transferSum (x : A.V) :
    (fixedInclRes (A := A) (H := K) (U := U)).hom
        (∑ c : rightCosets (corLayerSubgroup K U),
          ((Rep.quotientToInvariants A U).ρ (Quotient.out c)
            ⟨normEndo A U x, normEndo_mem_invariants A U x⟩ : (Rep.quotientToInvariants A U).V))
      = invLiftNormSumCorLayer A K U x := by
  apply Subtype.ext
  rw [invLiftNormSumCorLayer_coe, normSumCorLayer]
  -- `fixedInclRes` is the submodule inclusion `A^U ↪ A^{U∩K}`; it preserves the
  -- underlying `A.V`-vector, so both sides coincide after `map_sum` + the summand value.
  rw [map_sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [← coe_fixedRep_out_normLift A K U x c]
  rfl

omit [Finite G] [Finite ↥K] [Finite ↥U] in
/-- `tateLayerRelabelIso` is the identity on underlying vectors: the intended unfolding point
of the relabelling iso, so that its consumers rewrite instead of unfolding it. -/
theorem tateLayerRelabelIso_hom_hom_apply (v : (Rep.quotientToInvariants A U).V) :
    (tateLayerRelabelIso A K (U := U)).hom.hom v = v :=
  rfl

omit [Finite ↥K] in
/-- **SIDE-A base-degree (`n = 0`) `H0Iso` characterization of the invariants
Mackey side.**  Transporting `homologyMackeyInvariantsSide A U K 0` through
`groupHomology.H0Iso` sends the coinvariants class `[x]` of `x ∈ A` to the
coinvariants class of the genuine `A^{U∩K}`-lift `invLiftNormSumCorLayer A K U x`
of the `G⧸U`-norm double-coset sum `normSumCorLayer A K U x`.

Assembled from the three per-factor base-degree characterizations
(`deflationHomology_H0Iso_base`, `homologyRes_zero_H0Iso_coinv`,
`groupHomologyIsoOfCompatiblePair_H0Iso_inv_coinvariantsMk`) and the coefficient
inclusion factor (`H0π_comp_map` / `H0π_comp_H0Iso_hom`), reconciled with
`normSumCorLayer` by `invLift_eq_fixedInclRes_transferSum`. -/
-- Length (~60 lines): necessary — most of it is the explicit intermediate states `h1`–`h3` of
-- the four-factor composite, needed because each per-factor lemma is applied right-to-left
-- (`rw [← …]`). Every factor already has its own extracted lemma (`deflationHomology_H0Iso_base`,
-- `homologyRes_zero_H0Iso_coinv`, `groupHomologyIsoOfCompatiblePair_H0Iso_inv_coinvariantsMk`,
-- `invLift_eq_fixedInclRes_transferSum`), so there is nothing further to extract and no
-- construction to fix; the factor-by-factor strategy is direct, not circular.
-- blueprint.tex profinite-cohom:functor-limit (b) — SIDE-A base-degree characterization
theorem homologyMackeyInvariantsSide_H0Iso_base (x : A.V) :
    (groupHomology.H0Iso (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).hom.hom
        ((homologyMackeyInvariantsSide A U K 0).hom
          ((groupHomology.H0Iso A).inv.hom (Representation.Coinvariants.mk A.ρ x)))
      = Representation.Coinvariants.mk _ (invLiftNormSumCorLayer A K U x) := by
  have : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
  set w : (Rep.quotientToInvariants A U).V :=
    ⟨normEndo A U x, normEndo_mem_invariants A U x⟩ with hw
  -- Unfold the four-factor composite into nested applications.
  rw [homologyMackeyInvariantsSide]
  -- BUMP (A.1): rewrite `functor_map` first, so the last composite's middle object is
  -- `groupHomology _ 0` rather than `(functor _ _ 0).obj _` and `hom_comp` splits it.
  rw [groupHomology.functor_map]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  -- FACTOR-1 (deflation): `[x] ↦ (H0Iso A₁).inv [⟨N_U x⟩]`.
  have h1 : (deflationHomology A U 0).hom
        ((groupHomology.H0Iso A).inv.hom (Representation.Coinvariants.mk A.ρ x))
      = (groupHomology.H0Iso (Rep.quotientToInvariants A U)).inv.hom
          (Representation.Coinvariants.mk (Rep.quotientToInvariants A U).ρ w) := by
    rw [← deflationHomology_H0Iso_base A U x]
    simp only [Iso.hom_inv_id_apply]
  rw [h1]
  -- FACTOR-2 (homology restriction / Shapiro): read off the right-coset transfer sum.
  have h2 : (homologyRes (Rep.quotientToInvariants A U) (corLayerSubgroup K U) 0).hom
        ((groupHomology.H0Iso (Rep.quotientToInvariants A U)).inv.hom
          (Representation.Coinvariants.mk (Rep.quotientToInvariants A U).ρ w))
      = (groupHomology.H0Iso
            (Rep.res (corLayerSubgroup K U).subtype (Rep.quotientToInvariants A U))).inv.hom
          (Representation.Coinvariants.mk
            (Rep.res (corLayerSubgroup K U).subtype (Rep.quotientToInvariants A U)).ρ
            (∑ c : rightCosets (corLayerSubgroup K U),
              (Rep.quotientToInvariants A U).ρ (Quotient.out c) w)) := by
    rw [← homologyRes_zero_H0Iso_coinv (Rep.quotientToInvariants A U) (corLayerSubgroup K U) w]
    simp only [Iso.hom_inv_id_apply]
  rw [h2]
  -- FACTOR-3 (group relabel iso, inverse): the coefficient iso is the identity.
  have h3 : ((groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
          (tateLayerRelabelIso A K) 0).inv).hom
        ((groupHomology.H0Iso
            (Rep.res (corLayerSubgroup K U).subtype (Rep.quotientToInvariants A U))).inv.hom
          (Representation.Coinvariants.mk
            (Rep.res (corLayerSubgroup K U).subtype (Rep.quotientToInvariants A U)).ρ
            (∑ c : rightCosets (corLayerSubgroup K U),
              (Rep.quotientToInvariants A U).ρ (Quotient.out c) w)))
      = (groupHomology.H0Iso
            (Rep.res (restrictionQuotientMap K U) (Rep.quotientToInvariants A U))).inv.hom
          (Representation.Coinvariants.mk
            (Rep.res (restrictionQuotientMap K U) (Rep.quotientToInvariants A U)).ρ
            ((tateLayerRelabelIso A K).hom.hom
              (∑ c : rightCosets (corLayerSubgroup K U),
                (Rep.quotientToInvariants A U).ρ (Quotient.out c) w))) := by
    rw [← groupHomologyIsoOfCompatiblePair_H0Iso_inv_coinvariantsMk
          (corLayerEquiv K U) (tateLayerRelabelIso A K)
          (∑ c : rightCosets (corLayerSubgroup K U),
            (Rep.quotientToInvariants A U).ρ (Quotient.out c) w)]
    simp only [Iso.hom_inv_id_apply]
  rw [h3]
  -- `tateLayerRelabelIso` acts as the identity on underlying vectors.
  rw [tateLayerRelabelIso_hom_hom_apply]
  -- FACTOR-4 (coefficient inclusion) + final `H0Iso`: `[v] ↦ [fixedInclRes v]`.
  -- BUMP (B.5): `coinvariantsMk_comp_H0Iso_inv_apply` now states `Coinvariants.mk A.ρ x` directly.
  rw [groupHomology.coinvariantsMk_comp_H0Iso_inv_apply,
    groupHomology.H0π_comp_map_apply,
    groupHomology.H0π_comp_H0Iso_hom_apply]
  -- Reconcile the transfer sum with the canonical `A^{U∩K}`-lift.
  -- (A.3: `rw` now closes the goal itself; the trailing `rfl` is gone.)
  rw [invLift_eq_fixedInclRes_transferSum A K U x]

end CFT.ProfiniteCohomology
