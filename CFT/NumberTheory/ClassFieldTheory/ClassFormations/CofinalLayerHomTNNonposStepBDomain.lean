/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposDomain

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerF2Bridged

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerF2Collapse

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPosResidualASideMatch

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.NaturalityGroupIso


/-!
# STEP B (`-6`) domain-path reconciliation (`class-formations-10-1-2-2-6-1`)

STEP B's final assembly (`class-formations-10-1-2-2-6`) chains the f2 bridged
identity (`cofinalNonposRelativeNTFactor_eq_reciprocityIso_bridged`,
`CofinalLayerF2Bridged.lean`) with the f1 domain bridge (`-4`,
`cofinalDomainBridge_eq_recLayer_domain`, `CofinalLayerHomTNNonposDomain.lean`).
The two lemmas read the STEP B **domain** through two *different* constructions of
the same map `Ĥ⁰(G/U, Hom(ℤ,C)^U) → cokernel(tateH0Norm(C^U))`:

* the f2 identity's domain route
  `cokernelNormTransport (cofinalResidualQuotientEquiv U)
      (cofinalResidualLayerCollapseIso C U)` ∘
   `tateZeroNormIso residual` ∘ `cofinalF2DomainCoeffBridge U htriv` ∘ `f1`;
* the f1 landed domain route `cofinalDomainCollapse U` ∘ `cofinalDomainBridge fm U hAU`.

This module reconciles them: fed the STEP B source element `domainEvalSrc U hAU x`
(for an invariant `x ∈ C^G`), the f2 domain route reads it as the same element of
`cokernel(tateH0Norm(C^U))` as the reciprocity domain reading
`recProjection ∘ (cohH0FixedIsoInvariants C U).inv` does.

## Route (machine-checked reduction)

The main theorem `cofinalF2DomainRoute_eq_recProjection` is a compiling glue that
consumes the *landed* child `-4`
(`cofinalDomainBridge_eq_recLayer_domain`) and reduces the remaining content to
two strictly smaller, mutually independent obligations:

* **(A)** `tateZeroNormIso_cofinalF2DomainCoeffBridge_reductionFactor_eq_cofinalDomainBridge`
  (`class-formations-10-1-2-2-6-1-1`): reassembly of the *first four factors* — the
  f2 route `tateZeroNormIso residual ∘ cofinalF2DomainCoeffBridge U htriv ∘ f1`
  equals `cofinalDomainBridge fm U hAU` (both `cofinalF2DomainCoeffBridge` and
  `cofinalDomainBridge` are built from the same `cofinalLayerCoeffEquiv`
  (`homFixedRepIso` transport), the same `ihomPreIso (trivialFixedZrepIso U)`
  Zrep-collapse, and the same `tateZeroNormIso residual` 4th factor; `f1` is
  literally `cofinalDomainBridge`'s factor 1);
* **(B)** `cokernelNormTransport_eq_cofinalDomainCollapse`
  (`class-formations-10-1-2-2-6-1-2`): the genuine Noether-III cokernel
  reconciliation — the `cokernel.map` change-of-group transport
  `cokernelNormTransport (cofinalResidualQuotientEquiv U)
      (cofinalResidualLayerCollapseIso C U)` equals the `.hom` of the
  `tateCohomologyIsoNormQuotient` sandwich `cofinalDomainCollapse U`.

The glue then rewrites by `-4`, (A) at `z = domainEvalSrc U hAU x`, and (B),
closing the goal.  Consumed by STEP B's assembly `-6`: composing this with
`reciprocityIso.hom.hom` gives `recLayerHom fm U x` (since
`rec = recProjection ≫ reciprocityIso.hom`, `FiniteReciprocity/Reciprocity.lean`).

Keep `A = ℤ`, `i = 0` exact.  No new axioms.

blueprint.tex: `tn:nakayama-tate`, `def:finrec-rec`, `foundations:inf`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep
open TateCohomology ClassFieldTheory
open ContinuousCohomology

namespace ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {C : Rep ℤ G}

omit [TotallyDisconnectedSpace G] in
open scoped Classical in
/-- **(A) f2 domain route (first four factors) = `cofinalDomainBridge`**
(`class-formations-10-1-2-2-6-1-1`).

For `z : Ĥ⁰(G/U, Hom(ℤ,C)^U)`, the composite of the f2 route's first four factors
— `f1 = cofinalNonposReductionFactor (Rep.trivial ℤ G ℤ) 0 (le_refl 0) U hAU`, then
the Hom-domain bridge `cofinalF2DomainCoeffBridge U htriv`, then the finite domain
bridge `tateZeroNormIso residual` — equals `f1`'s landed domain bridge
`cofinalDomainBridge fm U hAU` applied to `z`.

Both routes are assembled from the same building blocks: `cofinalF2DomainCoeffBridge`
is `cofinalLayerCoeffEquiv` (the `homFixedRepIso` transport, = factor 2 of
`cofinalDomainBridge`) followed by the `ihomPreIso (trivialFixedZrepIso U)`
Zrep-collapse (= factor 3), `f1` is `cofinalDomainBridge`'s factor 1, and
`tateZeroNormIso residual` is factor 4.  The equality is the reassociation /
`Multiplicative`-packaging reconciliation of these four factors. -/
-- blueprint.tex tn:nakayama-tate / def:finrec-rec (STEP B f2 route factors 1-4 = f1 domain bridge)
theorem tateZeroNormIso_cofinalF2DomainCoeffBridge_reductionFactor_eq_cofinalDomainBridge
    (fm : FormationModule C) (U : OpenNormalSubgroup G)
    (hAU : IsFixedBy (Rep.trivial ℤ G ℤ) (U : Subgroup G))
    (htriv : ∀ (u : ↥((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
      (a : Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G)),
      (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G)).ρ
          (u : G ⧸ (U : Subgroup G)) a = a)
    (z : ↥((_root_.tateCohomologyFunctor 0).obj
        (Rep.quotientToInvariants ((Rep.ihom (Rep.trivial ℤ G ℤ)).obj C) (U : Subgroup G)))) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    (tateZeroNormIso (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).hom.hom
        (Multiplicative.toAdd (cofinalF2DomainCoeffBridge U htriv
          (cofinalNonposReductionFactor (Rep.trivial ℤ G ℤ) 0 (le_refl 0) U hAU
            (Multiplicative.ofAdd z))))
      = (cofinalDomainBridge fm U hAU).hom.hom z := by
  let : (U : Subgroup G).Normal := U.isNormal'
  simp only [cofinalNonposReductionFactor, cofinalF2DomainCoeffBridge,
    cofinalLayerCoeffEquiv, cofinalDomainBridge,
    AddEquiv.toMultiplicative_apply_apply, MulEquiv.trans_apply,
    LinearEquiv.coe_toAddEquiv,
    Iso.trans_hom, Functor.mapIso_hom,
    ModuleCat.comp_apply]
  rfl

omit [TotallyDisconnectedSpace G] in
open scoped Classical in
/-- **(B) Noether-III cokernel reconciliation**
(`class-formations-10-1-2-2-6-1-2`): the `cokernel.map` change-of-group transport
`cokernelNormTransport (cofinalResidualQuotientEquiv U)
    (cofinalResidualLayerCollapseIso C U)` of the norm quotient equals the `.hom` of
the `tateCohomologyIsoNormQuotient` sandwich `cofinalDomainCollapse U`.

Both realize the change-of-group `Ĥ⁰(Q,(C^U)^N) ≅ Ĥ⁰(G/U,C^U)` at the cokernel
level: `cokernelNormTransport` via `cokernel.map` with
`groupCohomologyIsoOfCompatiblePair`, `cofinalDomainCollapse` via
`tateCohomologyIsoNormQuotient` conjugating `tateCohomologyIsoOfCompatiblePair`
(Noether-III). -/
-- blueprint.tex tn:nakayama-tate / foundations:inf (Noether-III cokernel reconciliation, deg 0)
theorem cokernelNormTransport_eq_cofinalDomainCollapse (U : OpenNormalSubgroup G) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    cokernelNormTransport (cofinalResidualQuotientEquiv U)
        (cofinalResidualLayerCollapseIso C U)
      = (cofinalDomainCollapse U).hom := by
  classical
  let : (U : Subgroup G).Normal := U.isNormal'
  set e := cofinalResidualQuotientEquiv U with he_def
  set φ := cofinalResidualLayerCollapseIso C U with hφ_def
  -- **Middle iso.**  The group-iso relabel `tateCohomologyGroupIso e φ 0` of `Ĥ⁰`
  -- (defeq `(tateCohomologyIsoOfCompatiblePair e φ.symm 0).inv`) equals the
  -- Noether-III change-of-group
  -- `tateCohomologyIsoOfCompatiblePair (QuotientGroup.quotientQuotientEquivQuotient).symm
  -- (infTransCoeffIso) 0`.  The `symm`-inverse identity across the inverse group iso
  -- is the already-proven generic `tateCP_symm_hom_eq` (with reversed coefficient
  -- `reverseCoeff`); the reversed coefficient equals `infTransCoeffIso` and
  -- `e = QuotientGroup.quotientQuotientEquivQuotient U U` definitionally (both are the same
  -- Noether-III `quotientQuotientEquivQuotient` for `H = F = U`, identity on underlying vectors).
  have hiso : (tateCohomologyGroupIso e φ 0).hom
      = (tateCohomologyIsoOfCompatiblePair
          (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
              (le_refl _)).symm
          (TateCohomology.infTransCoeffIso C (U : Subgroup G) (U : Subgroup G) (le_refl _))
          0).hom := by
    rw [tateCohomologyGroupIso_hom, ← tateCP_symm_hom_eq e φ.symm 0]
    -- The reversed coefficient `reverseCoeff e φ.symm` and `infTransCoeffIso C U U _` are both
    -- the identity on underlying `C`-vectors (their `_apply` lemmas); `e.symm` and
    -- `(quotientQuotientEquivQuotient U U _).symm` agree by the tagged relabels.
    refine congrArg Iso.hom (tateCohomologyIsoOfCompatiblePair_congr_group _ _ 0 rfl ?_)
    rw [reverseCoeff_hom_hom_toLinearMap, Iso.symm_inv]
    exact DFunLike.ext _ _ fun x => Subtype.ext
      ((cofinalResidualLayerCollapseIso_hom_apply_coe C U x).trans
        (TateCohomology.infTransCoeffIso_hom_hom_apply_coe C _ _ _ x).symm)
  -- **Rearrange** via the general norm-quotient group-iso naturality.
  have key := tateCohomologyIsoNormQuotient_naturality_groupIso e φ
  refine (cancel_epi (TateCohomology.tateCohomologyIsoNormQuotient
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).hom).1 ?_
  rw [key]
  unfold cofinalDomainCollapse
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  rw [hiso]

omit [TotallyDisconnectedSpace G] in
open scoped Classical in
/-- **STEP B (`-6`) domain-path reconciliation**
(`class-formations-10-1-2-2-6-1`): for an invariant `x ∈ C^G`, the f2 bridged
identity's domain route, fed `f1 (ofMul (domainEvalSrc U hAU x))`, reads it as the
reciprocity domain reading `recProjection ∘ (cohH0FixedIsoInvariants C U).inv` of
`x`.

Machine-checked reduction: rewrite by the landed child `-4`
(`cofinalDomainBridge_eq_recLayer_domain`), then by the reassembly `(A)` at
`z = domainEvalSrc U hAU x`, then by the Noether-III reconciliation `(B)`.
Consumed by STEP B's assembly `-6` (composing with `reciprocityIso.hom.hom`). -/
-- blueprint.tex tn:nakayama-tate / def:finrec-rec / foundations:inf (STEP B domain route)
theorem cofinalF2DomainRoute_eq_recProjection
    (fm : FormationModule C) (U : OpenNormalSubgroup G)
    (hAU : IsFixedBy (Rep.trivial ℤ G ℤ) (U : Subgroup G))
    (htriv : ∀ (u : ↥((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
      (a : Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G)),
      (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G)).ρ
          (u : G ⧸ (U : Subgroup G)) a = a)
    (x : @Representation.invariants ℤ G C.V _ _ _ C.hV2 C.ρ) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    (cokernelNormTransport (cofinalResidualQuotientEquiv U)
          (cofinalResidualLayerCollapseIso C U)).hom
        ((tateZeroNormIso (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).hom.hom
          (Multiplicative.toAdd (cofinalF2DomainCoeffBridge U htriv
            (cofinalNonposReductionFactor (Rep.trivial ℤ G ℤ) 0 (le_refl 0) U hAU
              (Multiplicative.ofAdd (domainEvalSrc U hAU x))))))
      = (recProjection (Rep.quotientToInvariants C (U : Subgroup G))).hom
          ((cohH0FixedIsoInvariants C (U : Subgroup G)).inv.hom x) := by
  let : (U : Subgroup G).Normal := U.isNormal'
  rw [← cofinalDomainBridge_eq_recLayer_domain fm U hAU x,
    tateZeroNormIso_cofinalF2DomainCoeffBridge_reductionFactor_eq_cofinalDomainBridge
      fm U hAU htriv (domainEvalSrc U hAU x),
    cokernelNormTransport_eq_cofinalDomainCollapse U]

end ClassFieldTheory
