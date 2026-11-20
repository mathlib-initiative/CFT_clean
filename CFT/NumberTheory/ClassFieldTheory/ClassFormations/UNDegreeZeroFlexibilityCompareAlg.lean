/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNDegreeZeroFlexibilityLimit


/-!
# The algebraic half of the UN degree-`0` residual-sub comparison

Task `class-formations-2-flexfamily-hyp-3-3-4-1-3-1-2-1-1-1`.  This module
supplies the purely-algebraic (no-compactness) building blocks for the
residual-sub degree-`0` identification `flexTateZeroLimit ≃+ A^G / N_G A`
(`\label{cf:universal-norms-lc}`, degree-`0` column), the object
`UNFlexibleFamily.flexTateZeroLimitQuotEquiv` whose sorry is assembled by the
compactness sibling `class-formations-2-flexfamily-hyp-3-3-4-1-3-1-2-1-1-2`.

It is the faithful `\UN` analogue of the `FlexibleFamily` module
`CFT/ClassFormations/DegreeZeroFlexibilityCompareAlg.lean`
(task `class-formations-2-1-3-1-5-1-1-4-1-2-1-1-1`), transported verbatim onto
the `UNFlexibleFamily` residual objects: the residual-sub layers
`layerTateZeroSub U = (A(U))^{G/U} / N_{G/U}(A(U))` with the norm transitions
`residualInvariantsTransition` (`= N_{U/V}`).

## Main definitions

* `UNFlexibleFamily.residualInvariantsLimit F` — the residual-invariants inverse
  limit `varprojlim_U (A(U))^{G/U}` of the residual invariants
  `(F.residualRep U).ρ.invariants` along `residualInvariantsTransition`
  (the coefficient norm `N_{U/V}`), as an `AddInvLim`.
* `UNFlexibleFamily.flexTateZeroDiag F` — the componentwise-`mk` additive map
  `residualInvariantsLimit → flexTateZeroLimit`.
* `UNFlexibleFamily.residualDenomLimit F` — the residual-denominator inverse limit
  `varprojlim_U N_{G/U}(A(U))`, realised as the additive subgroup of
  `residualInvariantsLimit` of families whose components all lie in the norm
  submodule `normSubmodule (F.residualRep U)`.
* `UNFlexibleFamily.flexTateZeroDiag_ker F` — the kernel identification: the
  kernel of `flexTateZeroDiag` is exactly `residualDenomLimit` (no compactness,
  via `mem_AddInvLim` / `Submodule.Quotient.mk_eq_zero`).

## Downstream algebraic maps (surjectivity deferred to the compactness sibling)

* `UNFlexibleFamily.residualInvariantsLimitTop F` — the top (`⊤`) projection
  `residualInvariantsLimit →+ invariants A.ρ`.
* `UNFlexibleFamily.residualDenomLimitToUniversal F` — the top (`⊤`) projection
  `residualDenomLimit →+ universalNorms A`, mirroring `layerNormLimitToUniversal`.

The *surjectivity* of these top projections (and of `flexTateZeroDiag`) is the
König compact-fibre content, deferred to
`class-formations-2-flexfamily-hyp-3-3-4-1-3-1-2-1-1-2`; here we build only the
maps, the kernel of `flexTateZeroDiag`, and the two membership facts.

## Caveat for the assembly sibling

By coherence the `⊤`-component of any `residualInvariantsLimit` family equals
`N_{G/V}(x_V)` for every `V`, hence is already a universal norm; so
`residualInvariantsLimitTop` lands in `universalNorms ⊆ A^G`, *not* surjectively
onto `A^G`.  A naive top-projection quotient therefore does not reach the target
`invariants A.ρ ⧸ (universalNorms A).comap (invariants A.ρ).subtype`; the sound
assembly routes through the full-layer comparison `tateZero_iso_quot`.  These
maps are provided as honest algebraic building blocks only.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology
open Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

namespace UNFlexibleFamily

variable {A : Rep k G} (F : UNFlexibleFamily A)

/-- **The residual-invariants inverse limit** `varprojlim_U (A(U))^{G/U}`: the
`AddInvLim` of the residual invariants `(F.residualRep U).ρ.invariants` along the
residual invariants norm transition `residualInvariantsTransition` (the
coefficient norm `N_{U/V}`), indexed by `OpenNormalSubgroup G` under reverse
inclusion.  Degree-`0` analogue of `negOneLimit`. -/
-- blueprint.tex cf:universal-norms-lc (degree-0 column, `varprojlim_U (A(U))^{G/U}`)
noncomputable def residualInvariantsLimit :
    AddSubgroup (∀ U : (OpenNormalSubgroup G)ᵒᵈ,
      (F.residualRep (OrderDual.ofDual U)).ρ.invariants) :=
  AddInvLim
    (M := fun U : (OpenNormalSubgroup G)ᵒᵈ => (F.residualRep (OrderDual.ofDual U)).ρ.invariants)
    (fun _i _j hh =>
      (F.residualInvariantsTransition (OrderDual.ofDual_le_ofDual.mpr hh)).toAddMonoidHom)

/-- **The componentwise-`mk` comparison map** `residualInvariantsLimit →+
flexTateZeroLimit`: send a coherent residual-invariants family `(x_U)` to the
coherent family of quotient classes `(mk x_U)`.  Coherence holds because the layer
transition `tateZeroSubTransition` is `Submodule.mapQ` of
`residualInvariantsTransition`. -/
-- blueprint.tex cf:universal-norms-lc (degree-0 column, comparison `numerator-limit → Θ⁰-limit`)
noncomputable def flexTateZeroDiag :
    F.residualInvariantsLimit →+ F.flexTateZeroLimit where
  toFun x :=
    ⟨fun U => Submodule.Quotient.mk (x.val U), by
      intro i j h
      change (F.tateZeroSubTransition (OrderDual.ofDual_le_ofDual.mpr h)).hom.toAddMonoidHom
          (Submodule.Quotient.mk (x.val j)) = Submodule.Quotient.mk (x.val i)
      rw [LinearMap.toAddMonoidHom_coe, tateZeroSubTransition, ModuleCat.hom_ofHom,
        Submodule.mapQ_apply]
      congr 1
      exact (mem_AddInvLim.mp x.property) h⟩
  map_zero' := by
    apply Subtype.ext; funext U
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.zero_mem _)
  map_add' _ _ := rfl

@[simp]
theorem flexTateZeroDiag_val_apply (x : F.residualInvariantsLimit)
    (U : (OpenNormalSubgroup G)ᵒᵈ) :
    (F.flexTateZeroDiag x).val U = Submodule.Quotient.mk (x.val U) :=
  rfl

/-- **The residual-denominator inverse limit** `varprojlim_U N_{G/U}(A(U))`,
realised as the additive subgroup of `residualInvariantsLimit` of families whose
components all lie in the norm submodule `normSubmodule (F.residualRep U)`.
Degree-`0` analogue of `augLimit`. -/
-- blueprint.tex cf:universal-norms-lc (degree-0 column, `varprojlim_U N_{G/U}(A(U))`)
noncomputable def residualDenomLimit : AddSubgroup ↥(F.residualInvariantsLimit) where
  carrier := {x | ∀ U : (OpenNormalSubgroup G)ᵒᵈ,
    x.val U ∈ ContinuousCohomology.normSubmodule (F.residualRep (OrderDual.ofDual U))}
  zero_mem' := fun _U => Submodule.zero_mem _
  add_mem' hx hy := fun U => Submodule.add_mem _ (hx U) (hy U)
  neg_mem' hx := fun U => Submodule.neg_mem _ (hx U)

@[simp]
theorem mem_residualDenomLimit {x : F.residualInvariantsLimit} :
    x ∈ F.residualDenomLimit ↔ ∀ U : (OpenNormalSubgroup G)ᵒᵈ,
      x.val U ∈ ContinuousCohomology.normSubmodule (F.residualRep (OrderDual.ofDual U)) :=
  Iff.rfl

/-- **The kernel of the componentwise-`mk` comparison map is the
residual-denominator limit** (no compactness): `x` maps to the zero coherent
family iff each `mk (x_U) = 0`, i.e. iff each `x_U` lies in the norm submodule.
Degree-`0` residual-sub analogue of `tateNegOneDiag_ker`. -/
-- blueprint.tex cf:universal-norms-lc (degree-0 column, `ker(mk) = N-limit`)
theorem flexTateZeroDiag_ker :
    F.flexTateZeroDiag.ker = F.residualDenomLimit := by
  ext x
  rw [AddMonoidHom.mem_ker, mem_residualDenomLimit]
  constructor
  · intro h U
    have hval : (F.flexTateZeroDiag x).val U = (0 : F.flexTateZeroLimit).val U := by rw [h]
    rw [flexTateZeroDiag_val_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at hval
    exact (Submodule.Quotient.mk_eq_zero _).mp hval
  · intro h
    apply Subtype.ext; funext U
    rw [flexTateZeroDiag_val_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h U)

/-- **The top (`⊤`) projection of the residual-invariants limit into `A^G`.**
Send a coherent residual-invariants family to the ambient `A`-value of its
`⊤`-component; it is `G`-invariant because the `⊤`-component lies in
`(A(⊤))^{G/⊤} ⊆ A^⊤ = A^G`.  This is a projection map only — its surjectivity onto
`A^G` (the compact-fibre content) is deferred to
`class-formations-2-flexfamily-hyp-3-3-4-1-3-1-2-1-1-2`. -/
-- blueprint.tex cf:universal-norms-lc (degree-0 column, top projection into A^G)
noncomputable def residualInvariantsLimitTop :
    F.residualInvariantsLimit →+ invariants A.ρ where
  toFun x :=
    ⟨((x.val (OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G))).val.val : A), by
      rw [Representation.mem_invariants]
      intro g
      have hmem := (x.val (OrderDual.toDual (topOpenNormal : OpenNormalSubgroup
          G))).val.val.property
      rw [Representation.mem_invariants] at hmem
      exact hmem ⟨g, Subgroup.mem_top g⟩⟩
  map_zero' := by apply Subtype.ext; rfl
  map_add' x y := by apply Subtype.ext; rfl

/-- **The top (`⊤`) projection of the residual-denominator limit into the
universal norms.**  The `⊤`-component `A`-value of a residual-denominator family
is a universal norm: by coherence it is `N_{G/V}(A(V)) ⊆ N_{G/V}A^V = normImage V`
for every `V` (via `layerNormTransition_top_coe`), mirroring
`layerNormLimitToUniversal`.  Its surjectivity onto `universalNorms` (the
compact-fibre content) is deferred to
`class-formations-2-flexfamily-hyp-3-3-4-1-3-1-2-1-1-2`. -/
-- blueprint.tex cf:universal-norms-lc (degree-0 column, `varprojlim_U N_{G/U}(A(U)) → N_G C`)
noncomputable def residualDenomLimitToUniversal :
    F.residualDenomLimit →+ universalNorms A where
  toFun x :=
    ⟨((x.val.val (OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G))).val.val : A), by
      rw [mem_universalNorms]
      intro V
      have hle : V ≤ (topOpenNormal : OpenNormalSubgroup G) := fun g _ => Subgroup.mem_top g
      set w : Rep.quotientToInvariants A V.toSubgroup :=
        (x.val.val (OrderDual.toDual V)).val.val with hw
      have hcoh := (mem_AddInvLim.mp x.val.property)
        (i := OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G))
        (j := OrderDual.toDual V) (OrderDual.toDual_le_toDual.mpr hle)
      rw [LinearMap.toAddMonoidHom_coe] at hcoh
      have key : ((x.val.val (OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G))).val.val : A)
          = ((layerNorm A V w : Rep.quotientToInvariants A V.toSubgroup) : A) := by
        have hv := congrArg
          (fun z : (F.residualRep (topOpenNormal : OpenNormalSubgroup G)).ρ.invariants =>
            ((z.val.val : Rep.quotientToInvariants A
              (topOpenNormal : OpenNormalSubgroup G).toSubgroup) : A)) hcoh
        simp only at hv
        rw [← hv, F.residualInvariantsTransition_coe, F.residualNormTransitionMap_coe]
        exact layerNormTransition_top_coe A V hle w
      rw [normImage, Submodule.mem_map]
      exact ⟨layerNorm A V w, ⟨w, rfl⟩, key.symm⟩⟩
  map_zero' := by apply Subtype.ext; rfl
  map_add' x y := by apply Subtype.ext; rfl

end UNFlexibleFamily

end ClassFieldTheory
