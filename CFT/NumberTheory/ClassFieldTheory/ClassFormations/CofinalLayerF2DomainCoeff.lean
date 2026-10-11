/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposDomain

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualNTAsideTransport

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerNakayamaTatePontryagin


/-!
# `f2` DOMAIN coefficient-collapse reconciliation (`-3-3-1`)

This module reconciles the two ways the **domain coefficient factor** of the
STEP B middle factor `f2` is written:

* in `f2` itself (`cofinalLayerNakayamaTatePontryaginEquiv_eq`) the domain
  coefficient is folded by `cofinalLayerCoeffEquiv`
  (`CofinalLayerNakayamaTatePontryagin.lean`), the `homFixedRepIso`-transport
  `Ĥ⁰(Q, Hom(A^U, C^U)^N) ≃* Ĥ⁰(Q, Hom((A^U)^N, (C^U)^N))`;
* in the landed residual-core identity `-3-2`
  (`cofinalResidualCoreNakayamaTatePontryaginEquiv_eq_reciprocityIso`,
  `CofinalLayerF2ResidualCore.lean`) the residual Nakayama–Tate is fed its
  A-argument via `coeffModuleTateHomMap (C^U)^N (cofinalResidualZrepCollapseIsoQ U) 0`
  (`ResidualNTAsideTransport.lean`), the `MonoidalClosed.pre`-Zrep-collapse
  transport `Ĥ⁰(Q, Hom(Zrep, (C^U)^N)) ⟶ Ĥ⁰(Q, Hom((A^U)^N, (C^U)^N))`.

Both land in the SAME object `Ĥ⁰(Q, Hom((A^U)^N, (C^U)^N))`.

The reconciliation is threaded through an explicit **Hom-domain bridge**

  `cofinalF2DomainCoeffBridge : Ĥ⁰(Q, Hom(A^U, C^U)^N) ≃* Ĥ⁰(Q, Hom(Zrep, (C^U)^N))`

built from the *same first two factors* of `f1`'s `cofinalDomainBridge`
(`CofinalLayerHomTNNonposDomain.lean`): `cofinalLayerCoeffEquiv` (the
`homFixedRepIso` transport) followed by the `ihomPreIso (trivialFixedZrepIso U)`
Zrep-collapse (read backwards, `.symm`).

The mathematical content is a single `MonoidalClosed.pre` functoriality identity:
the `ihomPreIso (trivialFixedZrepIso U)`-collapse (read backwards) post-composed
with `coeffModuleTateHomMap (cofinalResidualZrepCollapseIsoQ U)` is the identity,
because `trivialFixedZrepIso U` and `cofinalResidualZrepCollapseIsoQ U` are the
SAME collapse `(A^U)^N ≅ Zrep` (their `.hom`s are definitionally equal), so
`pre φ.inv ≫ pre ψ.hom = pre (ψ.hom ≫ φ.inv) = pre (𝟙) = 𝟙` — pure `ihom`/`pre`
functoriality, no cup-product or duality content.

Keep `A = ℤ` trivial, `i = 0`.  No new axioms.  Consumed by `-3-3-2`.

blueprint.tex: `tn:nakayama-tate`, `cf:nakayama-tate-profinite` (cofinal coeff collapse).
-/

@[expose] public section

open CategoryTheory MonoidalClosed Rep
open TateCohomology TateCohomology

namespace ClassFieldTheory
-- Route P (p15-finite-refactor-8-4): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {C : Rep ℤ G}

set_option linter.unusedDecidableInType false in
omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **The `ihomPreIso (trivialFixedZrepIso U)` Zrep-collapse (read backwards)
post-composed with `coeffModuleTateHomMap (cofinalResidualZrepCollapseIsoQ U)` is
the identity** on `Ĥ⁰(Q, Hom((A^U)^N, (C^U)^N))`.

The core `MonoidalClosed.pre` functoriality identity behind the `f2` domain
coefficient reconciliation.  Since `(cofinalResidualZrepCollapseIsoQ U).hom` and
`(trivialFixedZrepIso U).hom` are the SAME morphism `(A^U)^N ⟶ Zrep`
(definitionally equal), the composite of `pre (trivialFixedZrepIso U).inv` and
`pre (cofinalResidualZrepCollapseIsoQ U).hom` is `pre (𝟙) = 𝟙`. -/
-- blueprint.tex cf:nakayama-tate-profinite (Hom-domain Zrep-collapse cancellation)
theorem ihomPreIso_trivialFixedZrep_symm_comp_coeffModuleTateHomMap
    (U : OpenNormalSubgroup G)
    [Finite (G ⧸ (U : Subgroup G))] [DecidableEq (G ⧸ (U : Subgroup G))]
    [DecidableEq ((G ⧸ (U : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))] :
    (tateCohomologyFunctor (R := ℤ) 0).map
        (ihomPreIso (trivialFixedZrepIso U)
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).symm.hom
      ≫ coeffModuleTateHomMap
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
          (cofinalResidualZrepCollapseIsoQ U) 0
      = 𝟙 _ := by
  set res := Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
    ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))) with hres
  -- The underlying `MonoidalClosed.pre` composite is the identity, since the two
  -- collapses `(A^U)^N ≅ Zrep` agree on `.hom`.
  have key : (MonoidalClosed.pre (trivialFixedZrepIso U).inv).app res
      ≫ (MonoidalClosed.pre (cofinalResidualZrepCollapseIsoQ U).hom).app res = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map,
        show (cofinalResidualZrepCollapseIsoQ U).hom = (trivialFixedZrepIso U).hom from rfl,
        Iso.hom_inv_id, MonoidalClosed.pre_id, NatTrans.id_app]
  calc (tateCohomologyFunctor (R := ℤ) 0).map
          (ihomPreIso (trivialFixedZrepIso U) res).symm.hom
        ≫ coeffModuleTateHomMap res (cofinalResidualZrepCollapseIsoQ U) 0
      = (tateCohomologyFunctor (R := ℤ) 0).map
            ((MonoidalClosed.pre (trivialFixedZrepIso U).inv).app res)
          ≫ (tateCohomologyFunctor (R := ℤ) 0).map
            ((MonoidalClosed.pre (cofinalResidualZrepCollapseIsoQ U).hom).app res) := rfl
    _ = (tateCohomologyFunctor (R := ℤ) 0).map
            ((MonoidalClosed.pre (trivialFixedZrepIso U).inv).app res
              ≫ (MonoidalClosed.pre (cofinalResidualZrepCollapseIsoQ U).hom).app res) := by
        rw [← Functor.map_comp]
    _ = (tateCohomologyFunctor (R := ℤ) 0).map (𝟙 _) := by rw [key]
    _ = 𝟙 _ := (tateCohomologyFunctor (R := ℤ) 0).map_id _

/-- **Hom-domain bridge `D`** (`-3-3-1`, deliverable 1).  The explicit domain
coefficient bridge

  `Ĥ⁰(Q, Hom(A^U, C^U)^N) ≃* Ĥ⁰(Q, Hom(Zrep, (C^U)^N))`,

built from the *same first two factors* of `f1`'s `cofinalDomainBridge`: the
`homFixedRepIso` transport `cofinalLayerCoeffEquiv` followed by the
`ihomPreIso (trivialFixedZrepIso U)` Zrep-collapse read backwards (`.symm`).  This
is the domain bridge `-3-3-2` uses to fold the `f2` domain coefficient factor into
the `-3-2` residual-core identity. -/
-- blueprint.tex cf:nakayama-tate-profinite (f2 Hom-domain coefficient bridge D)
-- `@[implicit_reducible]`: a transparent wrapper (a `MulEquiv.trans` of `cofinalLayerCoeffEquiv`
-- and a `toMultiplicative` `mapIso`), so consumers see through it at `.implicit`
-- (PORT_STANDARD rule 3).
@[implicit_reducible]
noncomputable def cofinalF2DomainCoeffBridge
    (U : OpenNormalSubgroup G)
    [Finite (G ⧸ (U : Subgroup G))] [DecidableEq (G ⧸ (U : Subgroup G))]
    [DecidableEq ((G ⧸ (U : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))]
    (htriv : ∀ (u : ↥((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
      (a : Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G)),
      (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G)).ρ (u : G ⧸ (U : Subgroup G))
          a = a) :
    Multiplicative ↥((tateCohomologyFunctor (R := ℤ) 0).obj
        (Rep.quotientToInvariants
          ((Rep.ihom (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))).obj
            (Rep.quotientToInvariants C (U : Subgroup G)))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))
      ≃* Multiplicative ↥((tateCohomologyFunctor (R := ℤ) 0).obj
        ((Rep.ihom (Zrep (G := (G ⧸ (U : Subgroup G)) ⧸
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))) :=
  (cofinalLayerCoeffEquiv
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
      (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
      (Rep.quotientToInvariants C (U : Subgroup G)) htriv 0).trans
    (AddEquiv.toMultiplicative
      (((tateCohomologyFunctor (R := ℤ) 0).mapIso
            (ihomPreIso (trivialFixedZrepIso U)
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                ((U : Subgroup G).map
                  (QuotientGroup.mk' (U : Subgroup G)))))).symm.toLinearEquiv.toAddEquiv))

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`f2` DOMAIN coefficient reconciliation** (`-3-3-1`, deliverable 2).

For `y : Ĥ⁰(Q, Hom(A^U, C^U)^N)`, the domain coefficient factor
`cofinalLayerCoeffEquiv` of `f2` equals the `coeffModuleTateHomMap`-Zrep-collapse
transport used by `-3-2`, applied to the Hom-domain bridge `cofinalF2DomainCoeffBridge`
of `y`:

```
cofinalLayerCoeffEquiv N (A^U) (C^U) htriv 0 y
  = ofAdd (coeffModuleTateHomMap (C^U)^N (cofinalResidualZrepCollapseIsoQ U) 0
             (toAdd (cofinalF2DomainCoeffBridge U htriv y)))
```

This is the exact `Multiplicative`/`toAdd`/`ofAdd` form `-3-3-2` chains into the
landed `-3-2` residual-core identity.  Immediate from
`ihomPreIso_trivialFixedZrep_symm_comp_coeffModuleTateHomMap`: the
`ihomPreIso`-collapse read backwards is undone by `coeffModuleTateHomMap`. -/
-- blueprint.tex cf:nakayama-tate-profinite (f2 domain coeff reconciliation)
theorem cofinalLayerCoeffEquiv_eq_coeffModuleTateHomMap_domainBridge
    (U : OpenNormalSubgroup G)
    [Finite (G ⧸ (U : Subgroup G))] [DecidableEq (G ⧸ (U : Subgroup G))]
    [DecidableEq ((G ⧸ (U : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))]
    (htriv : ∀ (u : ↥((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
      (a : Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G)),
      (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G)).ρ (u : G ⧸ (U : Subgroup G))
          a = a)
    (y : Multiplicative ↥((tateCohomologyFunctor (R := ℤ) 0).obj
        (Rep.quotientToInvariants
          ((Rep.ihom (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))).obj
            (Rep.quotientToInvariants C (U : Subgroup G)))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))) :
    cofinalLayerCoeffEquiv
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
        (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
        (Rep.quotientToInvariants C (U : Subgroup G)) htriv 0 y
      = Multiplicative.ofAdd
          ((coeffModuleTateHomMap
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
              (cofinalResidualZrepCollapseIsoQ U) 0).hom
            (Multiplicative.toAdd (cofinalF2DomainCoeffBridge U htriv y))) := by
  have hcancel := ihomPreIso_trivialFixedZrep_symm_comp_coeffModuleTateHomMap (C := C) U
  -- Pointwise cancellation `coeff (P_inv w) = w`, from `hcancel : P_inv ≫ coeff = 𝟙`
  -- (same idiom as `coeffModuleTateHomMap_symm_hom_apply`).
  have key : (coeffModuleTateHomMap
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
        (cofinalResidualZrepCollapseIsoQ U) 0).hom
      (((tateCohomologyFunctor (R := ℤ) 0).map
          (ihomPreIso (trivialFixedZrepIso U)
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).symm.hom).hom
        (Multiplicative.toAdd
          (cofinalLayerCoeffEquiv
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
            (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
            (Rep.quotientToInvariants C (U : Subgroup G)) htriv 0 y)))
      = Multiplicative.toAdd
          (cofinalLayerCoeffEquiv
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
            (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
            (Rep.quotientToInvariants C (U : Subgroup G)) htriv 0 y) := by
    have hc := congrArg (fun m : _ ⟶ _ => (ConcreteCategory.hom m)
      (Multiplicative.toAdd
        (cofinalLayerCoeffEquiv
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
          (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
          (Rep.quotientToInvariants C (U : Subgroup G)) htriv 0 y))) hcancel
    exact hc
  -- Conclude: `toAdd (D y)` is *definitionally* the `P_inv`-form, so `key` closes the goal.
  refine Multiplicative.toAdd.injective ?_
  rw [toAdd_ofAdd]
  exact key.symm

end ClassFieldTheory
