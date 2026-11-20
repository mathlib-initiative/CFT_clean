/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonpos

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposRecon

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerF2Collapse

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTateReciprocity

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ReciprocityLayerData

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.HomLayerCoeffReduction

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteLayerHomTN

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.NakayamaMap


/-!
# STEP B factor `f1` domain bridge (object identification), `A = ℤ`, `i = 0`

This module lands the **object identification** half (deliverable (a),
`class-formations-10-1-2-2-4-1`) of the domain-side factor `f1` of STEP B
(parent `class-formations-10-1-2-2-4`): the explicit iso

```
cofinalDomainBridge :
  Ĥ⁰(G/U, Hom(ℤ,C)^U)  ≅  cokernel (tateH0Norm ((C^U)^N))
```

with `A = Rep.trivial ℤ G ℤ`, `i = 0`, `U : OpenNormalSubgroup G`,
`N = (U:Subgroup G).map (mk' U)`, `Q = (G/U)/N`, and residual coefficient
`(C^U)^N = Rep.quotientToInvariants (Rep.quotientToInvariants C U) N` over `Q`.

It is a clean `≪≫` chain of already-landed isos, plus the one genuinely new
building block:

* `trivialFixedZrepIso` — the reusable trivial-coefficient collapse
  `((ℤ)^U)^N ≅ ℤ = Zrep` over `Q`, built by composing the general-base
  trivial-invariants identifications `trivialQuotInvIso`
  (`CofinalLayerF2Collapse.lean`) at the two levels `U` and `N`, transported
  through the invariants-on-a-quotient functor `Rep.quotientToInvariantsFunctor`.

The composite `cofinalDomainBridge` is:

```
f1 : Ĥ⁰(G/U, Hom(ℤ,C)^U)          ≅ Ĥ⁰(Q, Hom((ℤ)^U,C^U)^N)   -- homLayerCoeffReductionCohomologyIso
   ≫ Ĥ⁰(Q, Hom((ℤ)^U,C^U)^N)      ≅ Ĥ⁰(Q, Hom(((ℤ)^U)^N,(C^U)^N)) -- homFixedRepIso (triv N)
   ≫ Ĥ⁰(Q, Hom(((ℤ)^U)^N,residual)) ≅ Ĥ⁰(Q, Hom(Zrep, residual))  -- ihomPreIso trivialFixedZrepIso
   ≫ Ĥ⁰(Q, Hom(Zrep, residual))   ≅ cokernel (tateH0Norm residual)   -- tateZeroNormIso residual
```

This def carries **no proof obligation** (an iso `def` has no `sorry`); the
commuting-square compatibility with `recLayerHom` is the sibling proof task
`class-formations-10-1-2-2-4-2`.

Keep `A = ℤ`, `i = 0` exact; no new axioms.

blueprint.tex: `tn:nakayama-tate`, `def:finrec-rec`, `foundations:tate-def`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Opposite ContinuousCohomology
open TateCohomology (tateH0Norm)

namespace ClassFieldTheory

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable {C : Rep ℤ G}

/-- **Trivial-coefficient collapse** `((ℤ)^U)^N ≅ ℤ = Zrep` over `Q = (G/U)/N`
(`class-formations-10-1-2-2-4-1`, deliverable (1)).

For the trivial module `A = ℤ` over `G`, the iterated fixed layer
`Rep.quotientToInvariants (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) U) N` over `Q` is the
trivial
`Q`-representation on `ℤ`: the `U`-invariants of the trivial `G`-module `ℤ` are all
of `ℤ` (`trivialQuotInvIso` at level `U`), giving the trivial `G/U`-module `ℤ`,
whose `N`-invariants are again all of `ℤ` (`trivialQuotInvIso` at level `N`),
giving the trivial `Q`-module `ℤ`.  The middle level is transported through the
invariants-on-a-quotient functor `Rep.quotientToInvariantsFunctor N`
(`.obj X = X.quotientToInvariants N = Rep.quotientToInvariants X N`). -/
-- blueprint.tex tn:nakayama-tate / rem:finrec-inflation-lean ((ℤ)^U)^N = ℤ, A = ℤ trivial
@[implicit_reducible]
noncomputable def trivialFixedZrepIso (U : OpenNormalSubgroup G) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map U.isNormal' _ (QuotientGroup.mk'_surjective _)
    Rep.quotientToInvariants (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
      ≅ Rep.trivial ℤ ((G ⧸ (U : Subgroup G)) ⧸
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) ℤ :=
  letI : (U : Subgroup G).Normal := U.isNormal'
  letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map U.isNormal' _ (QuotientGroup.mk'_surjective _)
  (Rep.quotientToInvariantsFunctor (k := ℤ)
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))).mapIso
      (trivialQuotInvIso (U : Subgroup G))
    ≪≫ trivialQuotInvIso ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Every element of `N = U.map (mk' U)` is the trivial coset in `G ⧸ U`. -/
theorem coe_map_mk'_self_eq_one (U : Subgroup G) [U.Normal]
    (u : ↥(U.map (QuotientGroup.mk' U))) : (u : G ⧸ U) = 1 := by
  obtain ⟨g, hg, hgu⟩ := u.property
  rw [← hgu]
  exact (QuotientGroup.eq_one_iff g).mpr hg

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `N = U.map (mk' U)` acts trivially on `(ℤ)^U` (shared by `cofinalDomainBridge` and
`cofinalDomainPrefix_eq`). -/
theorem trivialFixed_map_mk'_triv (U : OpenNormalSubgroup G)
    (u : ↥((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
    (a : Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G)) :
    (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G)).ρ
      (u : G ⧸ (U : Subgroup G)) a = a := by
  rw [coe_map_mk'_self_eq_one (U : Subgroup G) u]; simp

-- `@[implicit_reducible]`: a transparent wrapper (a structure literal on `U.map (mk' U)`);
-- consumers need `↑(cofinalLayerNof U) = U.map (mk' U)` to hold at `.implicit`.
/-- `N = U.map (mk' U)` as an `OpenNormalSubgroup` of the discrete finite `G ⧸ U`. -/
@[implicit_reducible]
noncomputable def cofinalLayerNof (U : OpenNormalSubgroup G) :
    OpenNormalSubgroup (G ⧸ (U : Subgroup G)) where
  toSubgroup := (U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))
  isOpen' := by
    have : DiscreteTopology (G ⧸ (U : Subgroup G)) :=
      QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen
    exact isOpen_discrete _
  isNormal' := Subgroup.Normal.map U.isNormal' _ (QuotientGroup.mk'_surjective _)

/-- **STEP B factor `f1` domain bridge** (`class-formations-10-1-2-2-4-1`,
deliverable (2)).

For `fm : FormationModule C`, `U : OpenNormalSubgroup G` with
`hAU : IsFixedBy (Rep.trivial ℤ G ℤ) U`, the explicit iso

```
Ĥ⁰(G/U, Hom(ℤ,C)^U)  ≅  cokernel (tateH0Norm ((C^U)^N))
```

with `N = (U:Subgroup G).map (mk' U)` and residual `(C^U)^N = Rep.quotientToInvariants
(Rep.quotientToInvariants C
U) N` over `Q = (G/U)/N`, assembled as the composite of landed isos:

* `homLayerCoeffReductionCohomologyIso (Rep.trivial ℤ G ℤ) C U U hAU (le_refl _) 0`
  — the coefficient/degree reduction `Ĥ⁰(G/U, Hom(ℤ,C)^U) ≅ Ĥ⁰(Q, Hom((ℤ)^U,C^U)^N)`;
* `(tateCohomologyFunctor 0).mapIso (homFixedRepIso …)` — the trivial-`N`-action
  coefficient iso `Hom((ℤ)^U,C^U)^N ≅ Hom(((ℤ)^U)^N,(C^U)^N)` on the Tate layer;
* `(tateCohomologyFunctor 0).mapIso (ihomPreIso (trivialFixedZrepIso U) residual).symm`
  — the trivial-coefficient collapse `((ℤ)^U)^N ≅ Zrep` in the `Hom` domain;
* `tateZeroNormIso residual` — the finite domain bridge
  `Ĥ⁰(Q, Hom(ℤ,(C^U)^N)) ≅ cokernel (tateH0Norm ((C^U)^N))`.

This is the "safe first landing"; the compatibility square vs `recLayerHom` is
`class-formations-10-1-2-2-4-2`. -/
-- blueprint.tex tn:nakayama-tate / def:finrec-rec / foundations:tate-def
-- (STEP B factor f1 domain bridge, A = ℤ trivial, i = 0)
-- `@[implicit_reducible]`: a transparent wrapper, an iso composite (`≪≫` of four landed isos)
-- under the quotient instances;
-- `cofinalDomainBridge_eq_domainEvalBridge` unfolds it at `.implicit`.
@[implicit_reducible]
noncomputable def cofinalDomainBridge (fm : FormationModule C)
    (U : OpenNormalSubgroup G)
    (hAU : IsFixedBy (Rep.trivial ℤ G ℤ) (U : Subgroup G)) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    (_root_.tateCohomologyFunctor 0).obj
        (Rep.quotientToInvariants ((Rep.ihom (Rep.trivial ℤ G ℤ)).obj C) (U : Subgroup G))
      ≅ cokernel (tateH0Norm (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))) := by
  -- `fm` is part of port-source's interface but unused by the construction (sigdiff forbids `_fm`).
  have _ := fm
  classical
  letI : (U : Subgroup G).Normal := U.isNormal'
  -- Finite-quotient instances at `Γ = G ⧸ U` (discrete/profinite since `U` open).
  haveI : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.isOpen
  letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  letI : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
  haveI hN : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map U.isNormal' _ (QuotientGroup.mk'_surjective _)
  -- Finite-quotient instances at `Q = (G ⧸ U) ⧸ N`.
  haveI : Finite ((G ⧸ (U : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := inferInstance
  letI : Fintype ((G ⧸ (U : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := Fintype.ofFinite _
  letI : DecidableEq ((G ⧸ (U : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := Classical.decEq _
  -- **Factor 1**: coefficient/degree reduction (Tate-degree, `W = U`, `i = 0`).
  refine (homLayerCoeffReductionCohomologyIso (Rep.trivial ℤ G ℤ) C U U hAU (le_refl _) 0)
    ≪≫ ?_
  -- **Factor 2**: trivial-`N`-action coefficient iso on the Tate layer.
  refine (_root_.tateCohomologyFunctor 0).mapIso
      (homFixedRepIso (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
        (Rep.quotientToInvariants C (U : Subgroup G)) (cofinalLayerNof U)
        (trivialFixed_map_mk'_triv U))
    ≪≫ ?_
  -- **Factor 3**: trivial-coefficient collapse `((ℤ)^U)^N ≅ Zrep` in the `Hom` domain.
  refine (_root_.tateCohomologyFunctor 0).mapIso
      (ihomPreIso (trivialFixedZrepIso U)
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).symm
    ≪≫ ?_
  -- **Factor 4**: finite domain bridge `Ĥ⁰(Q, Hom(ℤ, residual)) ≅ cokernel N`.
  exact ClassFieldTheory.tateZeroNormIso
    (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))

/-- **STEP B factor `f1` domain Noether-III collapse at the cokernel level**
(`class-formations-10-1-2-2-4-2`, building block).

The deliverable's compatibility square relates `cofinalDomainBridge`, which lands
in `cokernel (tateH0Norm ((C^U)^N))` over the double quotient `Q = (G/U)/N`, to
the reciprocity domain reading `recProjection ∘ (cohH0FixedIsoInvariants C U).inv`
of `C^G`, which lands in `cokernel (tateH0Norm (C^U))` over `Γ = G/U`.  The two
cokernels are identified by the **same Noether-III collapse** the codomain factor
`f3` uses in `CofinalLayerHomTNNonpos.lean`
(`tateCohomologyIsoOfCompatiblePair (infTransEquiv U U).symm (infTransCoeffIso · U U)`),
here with coefficient `C` at degree `0`, conjugated through the degree-`0`
norm-quotient identification `tateCohomologyIsoNormQuotient` on both ends:

```
cokernel (tateH0Norm ((C^U)^N))
  ≅ Ĥ⁰(Q, (C^U)^N)               -- (tateCohomologyIsoNormQuotient residual).symm
  ≅ Ĥ⁰(G/U, C^U)                 -- tateCohomologyIsoOfCompatiblePair (Noether-III, coeff C, deg 0)
  ≅ cokernel (tateH0Norm (C^U))  -- tateCohomologyIsoNormQuotient (Rep.quotientToInvariants C U)
```

This is the reusable object identification consumed by the compatibility square
`cofinalDomainBridge_eq_recLayer_domain` (and by STEP B's assembly `-6`). -/
-- blueprint.tex tn:nakayama-tate / foundations:inf (Noether-III collapse on Ĥ⁰, coeff C, deg 0)
-- `@[implicit_reducible]`: a transparent wrapper, an iso composite (norm-quotient, Noether-III,
-- norm-quotient) under the quotient instances;
-- `cofinalDomainBridge_eq_domainEvalBridge` unfolds it at `.implicit`.
@[implicit_reducible]
noncomputable def cofinalDomainCollapse (U : OpenNormalSubgroup G) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    cokernel (tateH0Norm (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))
      ≅ cokernel (tateH0Norm (Rep.quotientToInvariants C (U : Subgroup G))) := by
  classical
  letI : (U : Subgroup G).Normal := U.isNormal'
  haveI : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.isOpen
  letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  letI : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
  haveI hN : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map U.isNormal' _ (QuotientGroup.mk'_surjective _)
  haveI : Finite ((G ⧸ (U : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := inferInstance
  letI : Fintype ((G ⧸ (U : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := Fintype.ofFinite _
  letI : DecidableEq ((G ⧸ (U : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := Classical.decEq _
  exact (TateCohomology.tateCohomologyIsoNormQuotient
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).symm
    ≪≫ TateCohomology.tateCohomologyIsoOfCompatiblePair
        (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
            (le_refl _)).symm
        (TateCohomology.infTransCoeffIso C (U : Subgroup G) (U : Subgroup G) (le_refl _)) 0
    ≪≫ TateCohomology.tateCohomologyIsoNormQuotient (Rep.quotientToInvariants C (U : Subgroup G))

/-- **STEP B factor `f1` DIRECT single-quotient domain iso**
(`class-formations-10-1-2-2-4-2-1`).

The DIRECT route, over the single quotient `Γ = G ⧸ U` (NO Noether-III double
collapse), of the STEP B domain source `Ĥ⁰(G/U, Hom(ℤ,C)^U)` onto
`cokernel (tateH0Norm (C^U))`:

```
Ĥ⁰(G/U, Hom(ℤ,C)^U)  ≅  cokernel (tateH0Norm (C^U))
```

with `A = Rep.trivial ℤ G ℤ`, `i = 0`, `U : OpenNormalSubgroup G`, coefficient
`C^U = Rep.quotientToInvariants C U` over `Γ = G ⧸ U`.

This is the single-level analogue of `cofinalDomainBridge` (which routes through the
double quotient `Q = (G/U)/N` and lands in `cokernel (tateH0Norm ((C^U)^N))`).
Because `A = ℤ` is *trivial* over `G`, the coefficient reduction collapses in one
step: `Hom(ℤ,C)^U ≅ Hom((ℤ)^U, C^U) ≅ Hom(ℤ_Γ, C^U)` as `Γ = G/U`-reps.

Route (each factor is IDENTITY on underlying `ℤ`-linear maps — recorded here so the
downstream proof tasks `-4-2-2` / `-4-2-3` reduce to a
`ModuleCat.hom_ext`/`Subtype.ext` underlying-vector computation):

* `homFixedRepIso (Rep.trivial ℤ G ℤ) C U htriv` — the trivial-`U`-action coefficient
  identification `Hom(ℤ,C)^U ≅ Hom((ℤ)^U, C^U)` (identity on underlying maps,
  `U`-invariance forces the image into `C^U`);
* `ihomPreIso (trivialQuotInvIso (U : Subgroup G)).symm (Rep.quotientToInvariants C U)` — the
  trivial-coefficient collapse `(ℤ)^U ≅ ℤ = Zrep_Γ` in the `Hom` domain (identity on
  vectors, `(ℤ)^U = ℤ`);
* `(tateCohomologyFunctor 0).mapIso` of the above `Γ`-rep iso, then
* `ClassFieldTheory.tateZeroNormIso (Rep.quotientToInvariants C U)` — the finite domain bridge
  `Ĥ⁰(Γ, Hom(ℤ_Γ, C^U)) ≅ cokernel (tateH0Norm (C^U))` (`evalZC`/`unitIsoSelf` =
  identity on vectors, then `tateCohomologyIsoNormQuotient`).

Finite-quotient instances at `Γ = G ⧸ U` exactly as in `cofinalDomainBridge`.
This def carries no proof obligation; it is consumed by the compatibility proof
tasks `-4-2-2` (`cofinalDomainBridge ≫ cofinalDomainCollapse = domainEvalBridge`)
and `-4-2-3` (`domainEvalBridge = recProjection ∘ (cohH0FixedIsoInvariants).inv`).

Keep `A = ℤ`, `i = 0` exact; no new axioms. -/
-- blueprint.tex tn:nakayama-tate / foundations:tate-def / def:finrec-rec
-- (STEP B factor f1 DIRECT single-quotient domain iso, A = ℤ trivial, i = 0)
-- `@[implicit_reducible]`: a transparent wrapper, an iso composite (`mapIso` of a coefficient
-- iso, then `tateZeroNormIso`);
-- `cofinalDomainBridge_eq_domainEvalBridge` unfolds it at `.implicit`.
@[implicit_reducible]
noncomputable def domainEvalBridge (U : OpenNormalSubgroup G)
    (hAU : IsFixedBy (Rep.trivial ℤ G ℤ) (U : Subgroup G)) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    (_root_.tateCohomologyFunctor 0).obj
        (Rep.quotientToInvariants ((Rep.ihom (Rep.trivial ℤ G ℤ)).obj C) (U : Subgroup G))
      ≅ cokernel (tateH0Norm (Rep.quotientToInvariants C (U : Subgroup G))) := by
  classical
  letI : (U : Subgroup G).Normal := U.isNormal'
  -- Finite-quotient instances at `Γ = G ⧸ U` (discrete/profinite since `U` open).
  haveI : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.isOpen
  letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  letI : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
  -- `U` acts trivially on `A = ℤ` (from `hAU`; automatic for the trivial rep).
  have htriv : ∀ (u : (U : Subgroup G)) (a : Rep.trivial ℤ G ℤ),
      (Rep.trivial ℤ G ℤ).ρ (u : G) a = a := fun u a => hAU a (u : G) u.property
  -- **Factor 1+2** (single-quotient `Γ`-rep coefficient-eval iso, identity on vectors):
  -- `Hom(ℤ,C)^U ≅ Hom((ℤ)^U, C^U) ≅ Hom(ℤ_Γ, C^U)`.
  refine (_root_.tateCohomologyFunctor 0).mapIso
      (homFixedRepIso (Rep.trivial ℤ G ℤ) C U htriv
        ≪≫ ihomPreIso (trivialQuotInvIso (U : Subgroup G)).symm (Rep.quotientToInvariants C
            (U : Subgroup G)))
    ≪≫ ?_
  -- **Factor 3**: finite domain bridge `Ĥ⁰(Γ, Hom(ℤ_Γ, C^U)) ≅ cokernel (tateH0Norm (C^U))`.
  exact ClassFieldTheory.tateZeroNormIso (Rep.quotientToInvariants C (U : Subgroup G))

/-- **The STEP B domain source element** `srcOf x ∈ Ĥ⁰(G/U, Hom(ℤ,C)^U)` carrying
an invariant `x ∈ C^G = C.ρ.invariants` (`class-formations-10-1-2-2-4-2-3`).

It is the canonical constant-map class: pull the degree-`0` Tate class
`tateH0Class (C^U) x` (`x` viewed as an invariant of `C^U = Rep.quotientToInvariants C U` via
`fixedInvariantsEquiv`) back through the coefficient-eval part of
`domainEvalBridge`, which is identity on the underlying vectors, so the underlying
`Hom(ℤ,C)^U`-vector is the constant hom `n ↦ n • x`.  Concretely it is packaged
through `domainEvalBridge.inv` with the norm-quotient stage explicitly *undone* by
`tateCohomologyIsoNormQuotient` — this is genuinely the same element as the
`evalZC⁻¹`-collapse class (the `tateCohomologyIsoNormQuotient` factor cancels the
norm-quotient factor inside `domainEvalBridge = mapIso F ≪≫ tateZeroEvalIso ≪≫
tateCohomologyIsoNormQuotient`, leaving `mapIso F .inv ∘ tateZeroEvalIso.inv ∘
tateH0Class`), and it makes the compatibility theorem
`domainEvalBridge_hom_domainEvalSrc` carry the genuine norm-quotient content lemma
`groupCohomology.tateCohomologyIsoNormQuotient_inv_cokernelπ_H0Iso_inv`. -/
-- blueprint.tex def:finrec-rec / tn:nakayama-tate (STEP B domain source element, A = ℤ, i = 0)
noncomputable def domainEvalSrc (U : OpenNormalSubgroup G)
    (hAU : IsFixedBy (Rep.trivial ℤ G ℤ) (U : Subgroup G))
    (x : @Representation.invariants ℤ G C.V _ _ _ C.hV2 C.ρ) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    (_root_.tateCohomologyFunctor 0).obj
        (Rep.quotientToInvariants ((Rep.ihom (Rep.trivial ℤ G ℤ)).obj C) (U : Subgroup G)) :=
  letI : (U : Subgroup G).Normal := U.isNormal'
  haveI : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.isOpen
  letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  letI : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
  (domainEvalBridge U hAU).inv.hom
    ((TateCohomology.tateCohomologyIsoNormQuotient (Rep.quotientToInvariants C
        (U : Subgroup G))).hom.hom
      (groupCohomology.tateH0Class (Rep.quotientToInvariants C (U : Subgroup G))
        ((fixedInvariantsEquiv C (U : Subgroup G)).symm x)))

omit [TotallyDisconnectedSpace G] in
/-- **STEP B factor `f1` domain compatibility (piece b.3)**
(`class-formations-10-1-2-2-4-2-3`): the direct domain iso `domainEvalBridge`
reads the STEP B source element `domainEvalSrc x` of an invariant `x ∈ C^G` as the
same element of `cokernel (tateH0Norm (C^U))` that the *reciprocity domain reading*
`recProjection ∘ (cohH0FixedIsoInvariants C U).inv` (used by `recLayerHom fm U`,
`Reciprocity.lean:127`) reads `x` as.

The genuine content is the norm-quotient representative bridge
`groupCohomology.tateCohomologyIsoNormQuotient_inv_cokernelπ_H0Iso_inv`: `recProjection =
cokernel.π (tateH0Norm (C^U))` corresponds to `tateH0Class` under
`tateCohomologyIsoNormQuotient (Rep.quotientToInvariants C U)`, the factor shared by both sides. -/
-- blueprint.tex def:finrec-rec / cf:rec / tn:nakayama-tate (STEP B f1 domain reading, A = ℤ, i = 0)
theorem domainEvalBridge_hom_domainEvalSrc (U : OpenNormalSubgroup G)
    (hAU : IsFixedBy (Rep.trivial ℤ G ℤ) (U : Subgroup G))
    (x : @Representation.invariants ℤ G C.V _ _ _ C.hV2 C.ρ) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    (domainEvalBridge U hAU).hom.hom (domainEvalSrc U hAU x)
      = (ClassFieldTheory.recProjection (Rep.quotientToInvariants C (U : Subgroup G))).hom
          ((cohH0FixedIsoInvariants C (U : Subgroup G)).inv.hom x) := by
  classical
  let : (U : Subgroup G).Normal := U.isNormal'
  have : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.isOpen
  let : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  let : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
  -- `(cohH0FixedIsoInvariants C U).inv = H0Iso.inv ∘ (fixedInvariantsEquiv).symm`.
  have hb : (cohH0FixedIsoInvariants C (U : Subgroup G)).inv.hom x
      = (groupCohomology.H0Iso (Rep.quotientToInvariants C (U : Subgroup G))).inv.hom
          ((fixedInvariantsEquiv C (U : Subgroup G)).symm x) := rfl
  -- Cancel `domainEvalBridge` around its own inverse in `domainEvalSrc`.
  rw [domainEvalSrc]
  simp only [ModuleCat.hom_inv_apply]
  -- `recProjection = cokernel.π`; RHS becomes `cokernel.π (H0Iso.inv b)`, and the
  -- norm-quotient bridge identifies it with `tateCohomologyIsoNormQuotient.hom (tateH0Class b)`.
  rw [ClassFieldTheory.recProjection, hb,
    ← groupCohomology.tateCohomologyIsoNormQuotient_inv_cokernelπ_H0Iso_inv]
  simp only [ModuleCat.hom_inv_apply]

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
-- blueprint.tex tn:nakayama-tate / foundations:inf
-- (STEP B factor f1 domain PREFIX: change of group + coefficient naturality, A = ℤ, i = 0)
/-- **Cokernel-free PREFIX of the `f1` domain iso-triangle**
(`class-formations-10-1-2-2-4-2-2-1`).  As morphisms into
`tateCohomology (Rep.quotientToInvariants C U) 0`, the double-quotient coefficient reduction
(`homLayerCoeffReductionCohomologyIso`, `homFixedRepIso` at `N = U.map (mk' U)`,
`ihomPreIso (trivialFixedZrepIso U)`, `tateZeroEvalIso` of the residual `(C^U)^N`, then the
Noether-III change of group `tateCohomologyIsoOfCompatiblePair`) equals the single-quotient
coefficient-eval (`homFixedRepIso` at `U`, `ihomPreIso (trivialQuotInvIso U)`,
`tateZeroEvalIso (C^U)`).

Proof: the Noether-III iso shares its group iso `e' = (infTransEquiv U U).symm` with
`f1 = (tateCohomologyIsoOfCompatiblePair e' φf1.symm 0).inv`, so sliding the coefficient
composite `mQ = f2 · f3 · evalRes` across it (`tateCohomologyIsoOfCompatiblePair_naturality`)
turns `map mQ ≫ CP.hom` into `(iso e' φf1.symm 0).hom ≫ map fA`, and `f1` cancels; the only
coefficient obligation is the underlying-vector square `hcomp`. -/
-- Long proof (≈73 proof lines incl. comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: two `set` coefficient composites (`fA`, `mQ`, ≈16 lines),
--   the coefficient square `hcomp`, the naturality slide `key`, the `f1` identification `hf1`
--   and the fold `hmid`; ≈10 lines are comments.
-- * Extract / fix a construction?  This lemma *is* the extraction from
--   `cofinalDomainBridge_eq_domainEvalBridge` (port-source's child `-4-2-2-1`).
-- * Suboptimal or circular?  No: one naturality slide plus one cancellation.
theorem cofinalDomainPrefix_eq (U : OpenNormalSubgroup G)
    (hAU : IsFixedBy (Rep.trivial ℤ G ℤ) (U : Subgroup G)) [(U : Subgroup G).Normal]
    [((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal]
    [Finite (G ⧸ (U : Subgroup G))] :
    (homLayerCoeffReductionCohomologyIso (Rep.trivial ℤ G ℤ) C U U hAU (le_refl _) 0).hom
        ≫ ((tateCohomologyFunctor 0).mapIso
            (homFixedRepIso (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
              (Rep.quotientToInvariants C (U : Subgroup G)) (cofinalLayerNof U)
              (trivialFixed_map_mk'_triv U))).hom
        ≫ ((tateCohomologyFunctor 0).mapIso
            (ihomPreIso (trivialFixedZrepIso U)
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).symm).hom
        ≫ (ClassFieldTheory.tateZeroEvalIso
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).hom
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
                (le_refl _)).symm
            (TateCohomology.infTransCoeffIso C (U : Subgroup G) (U : Subgroup G) (le_refl _)) 0).hom
      = ((tateCohomologyFunctor 0).mapIso
            (homFixedRepIso (Rep.trivial ℤ G ℤ) C U (fun u a => hAU a (u : G) u.property)
              ≪≫ ihomPreIso (trivialQuotInvIso (U : Subgroup G)).symm
                  (Rep.quotientToInvariants C (U : Subgroup G)))).hom
        ≫ (ClassFieldTheory.tateZeroEvalIso (Rep.quotientToInvariants C
            (U : Subgroup G))).hom := by
  have htriv' : ∀ (u : (U : Subgroup G)) (a : Rep.trivial ℤ G ℤ),
      (Rep.trivial ℤ G ℤ).ρ (u : G) a = a := fun u a => hAU a (u : G) u.property
  -- Abbreviations for the residual coefficient and the eval reduction morphism `fA`.
  set N : Subgroup (G ⧸ (U : Subgroup G)) :=
    (U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)) with hNdef
  set residual := Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G)) N with hres
  -- `fA : Hom(ℤ,C)^U ⟶ C^U` over `G/U`, built from the RHS coefficient factors.
  set fA :
      Rep.quotientToInvariants ((Rep.ihom (Rep.trivial ℤ G ℤ)).obj C) (U : Subgroup G) ⟶
        Rep.quotientToInvariants C (U : Subgroup G) :=
    (homFixedRepIso (Rep.trivial ℤ G ℤ) C U htriv'
        ≪≫ ihomPreIso (trivialQuotInvIso (U : Subgroup G)).symm
            (Rep.quotientToInvariants C (U : Subgroup G))).hom
      ≫ (ClassFieldTheory.evalZC (Rep.quotientToInvariants C (U : Subgroup G))).hom with hfA
  -- The `Rep Q`-coefficient composite `m_Q` slid across CP.
  set mQ :
      Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ)
          (U : Subgroup G))).obj
          (Rep.quotientToInvariants C (U : Subgroup G))) N ⟶ residual :=
    (homFixedRepIso (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
            (Rep.quotientToInvariants C (U : Subgroup G)) (cofinalLayerNof U)
              (trivialFixed_map_mk'_triv U)).hom
      ≫ (ihomPreIso (trivialFixedZrepIso U) residual).inv
      ≫ (ClassFieldTheory.evalZC residual).hom with hmQ
  -- The coefficient compatibility square (child obligation): cokernel-free, cohomology-
  -- free, identity on underlying ℤ-vectors.
  have hcomp :
      (Rep.resFunctor
            (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
              (le_refl _)).symm.toMonoidHom).map mQ
          ≫ (TateCohomology.infTransCoeffIso C (U : Subgroup G) (U : Subgroup G)
              (le_refl _)).hom
        = (homLayerCoeffReductionIso (Rep.trivial ℤ G ℤ) C U U hAU (le_refl _)).symm.hom
          ≫ fA := by
    rw [hmQ, hfA]
    ext
    rfl
  -- Change-of-group naturality slide (`e'`, coefficient composite `mQ`).
  have key := TateCohomology.tateCohomologyIsoOfCompatiblePair_naturality
    (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G) (le_refl _)).symm
    (homLayerCoeffReductionIso (Rep.trivial ℤ G ℤ) C U U hAU (le_refl _)).symm
    (TateCohomology.infTransCoeffIso C (U : Subgroup G) (U : Subgroup G) (le_refl _))
    mQ fA hcomp 0
  -- `f1`-morphism is definitionally the inverse leg of `(iso e' φf1.symm 0)`.
  have hf1 :
      (homLayerCoeffReductionCohomologyIso (Rep.trivial ℤ G ℤ) C U U hAU (le_refl _) 0).hom
        = (TateCohomology.tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
                (le_refl _)).symm
            (homLayerCoeffReductionIso (Rep.trivial ℤ G ℤ) C U U hAU (le_refl _)).symm 0).inv :=
    rfl
  -- Fold `f2 · f3 · evalRes` into `(tateCohomologyFunctor 0).map mQ`.
  have hmid :
      ((tateCohomologyFunctor 0).mapIso
            (homFixedRepIso (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
              (Rep.quotientToInvariants C (U : Subgroup G)) (cofinalLayerNof U)
              (trivialFixed_map_mk'_triv U))).hom
          ≫ ((tateCohomologyFunctor 0).mapIso
              (ihomPreIso (trivialFixedZrepIso U) residual).symm).hom
          ≫ (ClassFieldTheory.tateZeroEvalIso residual).hom
        = (tateCohomologyFunctor 0).map mQ := by
    rw [hmQ, Functor.map_comp, Functor.map_comp]
    simp only [ClassFieldTheory.tateZeroEvalIso,
      Functor.mapIso_hom, Functor.mapIso_symm, Functor.mapIso_inv, Iso.symm_hom]
    rfl
  -- Reassociate, fold `mQ`, slide across CP, cancel `f1`, fold the RHS eval.
  rw [show ∀ {V W X Y Z : ModuleCat ℤ} (a : V ⟶ W) (b : W ⟶ X) (c : X ⟶ Y)
          (d : Y ⟶ Z) (e : Z ⟶ _), a ≫ b ≫ c ≫ d ≫ e = a ≫ (b ≫ c ≫ d) ≫ e from
        fun a b c d e => by simp only [Category.assoc]]
  rw [hmid, key, ← Category.assoc, hf1, Iso.inv_hom_id, Category.id_comp, hfA]
  simp only [ClassFieldTheory.tateZeroEvalIso,
    Functor.mapIso_hom, Functor.map_comp]
  rfl

omit [TotallyDisconnectedSpace G] in
-- blueprint.tex tn:nakayama-tate / foundations:inf
-- (STEP B factor f1 domain iso-triangle, A = ℤ trivial, i = 0)
/-- **STEP B factor `f1` domain bridge iso-triangle** (`class-formations-10-1-2-2-4-2-2`,
piece b.2): the double-quotient domain route
(`cofinalDomainBridge` then the Noether-III cokernel collapse `cofinalDomainCollapse`)
equals the direct single-quotient domain iso `domainEvalBridge`, as an equality of isos
`Ĥ⁰(G/U, Hom(ℤ,C)^U) ≅ cokernel(tateH0Norm(C^U))`.

MACHINE-CHECKED REDUCTION.  The proof performs, and `lake build` verifies, the full
cancellation of the norm-quotient / cokernel layer:

* the two defs are folded (`Iso.trans`, `ModuleCat.comp_apply`) so the shared
  norm-quotient iso `tateCohomologyIsoNormQuotient (Rep.quotientToInvariants C U)` (`NQ_Cred`) sits
  outermost on both sides;
* the double-quotient round trip `NQ_res.inv ∘ NQ_res.hom` of the residual coefficient
  `(C^U)^N` is cancelled by the defeq-tolerant `ModuleCat.inv_hom_apply` (the `NQ_res.hom`
  sits at the end of the unsplit composite `(F3 ≪≫ tateZeroEvalIso ≪≫ NQ_res).hom`, whose
  `Iso.trans` node composes a `Rep.ihom`-typed object with a `CategoryTheory.ihom`-typed
  one — Mathlib's `MonoidalClosed (Rep k G)` instance — so it does not split at instance
  transparency and elementwise `erw` absorbs the mismatch);
* the shared `NQ_Cred` (and its internal `homologyIsoCokernelLift`, `homologyIsoSc'`
  factors) is peeled by `congrArg`, reducing to the residual PREFIX equality.

The residual PREFIX is cokernel-free (lands in `tateCohomology (Rep.quotientToInvariants C U) 0`):
it is
pure change-of-group + coefficient naturality relating the double-quotient coefficient
reduction (`homLayerCoeffReductionCohomologyIso`, `homFixedRepIso`,
`ihomPreIso (trivialFixedZrepIso _)`, `tateZeroEvalIso residual`,
`tateCohomologyIsoOfCompatiblePair` = Noether-III change of group) to the single-quotient
coefficient-eval (`homFixedRepIso`, `ihomPreIso (trivialQuotInvIso _)`,
`tateZeroEvalIso (Rep.quotientToInvariants C U)`).  It is proved as the separate lemma
`cofinalDomainPrefix_eq` (port-source's child `class-formations-10-1-2-2-4-2-2-1`). -/
-- Length (≈35 lines incl. comments): under the 40-line threshold since the PREFIX
-- `cofinalDomainPrefix_eq`, the triviality fact `trivialFixed_map_mk'_triv` and `cofinalLayerNof`
-- were extracted (≈160 lines before).
theorem cofinalDomainBridge_eq_domainEvalBridge (fm : FormationModule C)
    (U : OpenNormalSubgroup G)
    (hAU : IsFixedBy (Rep.trivial ℤ G ℤ) (U : Subgroup G)) :
    cofinalDomainBridge fm U hAU ≪≫ cofinalDomainCollapse U = domainEvalBridge U hAU := by
  classical
  apply Iso.ext
  refine ModuleCat.hom_ext ?_
  refine DFunLike.ext _ _ fun z => ?_
  -- Fold both sides so the shared `NQ_Cred` is outermost (defeq).
  change (cofinalDomainCollapse U).hom.hom ((cofinalDomainBridge fm U hAU).hom.hom z)
      = (domainEvalBridge U hAU).hom.hom z
  unfold cofinalDomainCollapse cofinalDomainBridge domainEvalBridge
  simp only [ClassFieldTheory.tateZeroNormIso, Iso.trans_hom, Iso.symm_hom,
    ModuleCat.comp_apply]
  -- Distribute the `evalZC ≫ NQ` nodes; cancel the residual norm-quotient round trip.
  -- `erw` (upstream, `CategoryTheory.ihom`): every plain `rw`/`simp` here fails with "target
  -- not type-correct at `.implicit`" because the unfolded composites join `Rep.ihom`- and
  -- `ihom`-typed objects; `sweep_erw.py run`: 0/3 demotable (task
  -- port-debt-classformations-cofinallayerhomtnnonposdomain-1, which also refuted the
  -- `Fintype`/`DecidableEq`-witness hypothesis).
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  erw [ModuleCat.inv_hom_apply]
  -- Peel the shared `NQ_Cred` (its `homologyIsoCokernelLift`/`homologyIsoSc'` factors).
  refine congrArg _ ?_
  refine congrArg _ ?_
  refine congrArg _ ?_
  -- Residual cokernel-free PREFIX in `tateCohomology (Rep.quotientToInvariants C U) 0`, applied
  -- to `z`: `cofinalDomainPrefix_eq` in the instance context the unfolded defs carry.
  let : (U : Subgroup G).Normal := U.isNormal'
  have : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.isOpen
  have : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map U.isNormal' _ (QuotientGroup.mk'_surjective _)
  have happ := congrArg (fun m => (ConcreteCategory.hom m) z)
    (cofinalDomainPrefix_eq (C := C) U hAU)
  simp only [ModuleCat.comp_apply] at happ
  exact happ

omit [TotallyDisconnectedSpace G] in
-- blueprint.tex tn:nakayama-tate / def:finrec-rec / cf:rec
-- (STEP B factor f1 domain compatibility, A = ℤ trivial, i = 0)
/-- **STEP B factor `f1` domain compatibility** (`class-formations-10-1-2-2-4-2`,
FINAL PIECE b.4): for an invariant `x ∈ C^G`, the double-quotient domain route
(`cofinalDomainBridge` applied to the STEP B source element `domainEvalSrc x`,
then transported along the Noether-III cokernel collapse `cofinalDomainCollapse`)
equals the reciprocity domain reading `recProjection ∘ (cohH0FixedIsoInvariants C
U).inv` of `x`.  This is the domain-side compatibility STEP B's final assembly
(`class-formations-10-1-2-2-6`) consumes.

Thin glue over the two genuinely-smaller lemmas:

* `cofinalDomainBridge_eq_domainEvalBridge` (b.2): `cofinalDomainBridge ≪≫
  cofinalDomainCollapse = domainEvalBridge` (double-quotient route = direct route),
  whose pointwise reading collapses the LHS composite to `domainEvalBridge.hom.hom`;
* `domainEvalBridge_hom_domainEvalSrc` (b.3): `domainEvalBridge` reads
  `domainEvalSrc x` as `recProjection ((cohH0FixedIsoInvariants C U).inv x)`. -/
theorem cofinalDomainBridge_eq_recLayer_domain (fm : FormationModule C)
    (U : OpenNormalSubgroup G)
    (hAU : IsFixedBy (Rep.trivial ℤ G ℤ) (U : Subgroup G))
    (x : @Representation.invariants ℤ G C.V _ _ _ C.hV2 C.ρ) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    (cofinalDomainCollapse U).hom.hom
        ((cofinalDomainBridge fm U hAU).hom.hom (domainEvalSrc U hAU x))
      = (ClassFieldTheory.recProjection (Rep.quotientToInvariants C (U : Subgroup G))).hom
          ((cohH0FixedIsoInvariants C (U : Subgroup G)).inv.hom x) := by
  classical
  let : (U : Subgroup G).Normal := U.isNormal'
  -- b.2 pointwise: the double-quotient composite reads any `z` as `domainEvalBridge`
  -- does (`(bridge ≪≫ collapse).hom.hom z` is defeq to `collapse.hom.hom (bridge.hom.hom z)`).
  have hpt : (cofinalDomainCollapse U).hom.hom
        ((cofinalDomainBridge fm U hAU).hom.hom (domainEvalSrc U hAU x))
      = (domainEvalBridge U hAU).hom.hom (domainEvalSrc U hAU x) := by
    rw [← cofinalDomainBridge_eq_domainEvalBridge fm U hAU, Iso.trans_hom,
      ModuleCat.comp_apply]
  -- b.3: `domainEvalBridge` reads the source element as the reciprocity domain reading.
  rw [hpt]
  exact domainEvalBridge_hom_domainEvalSrc U hAU x

end ClassFieldTheory
