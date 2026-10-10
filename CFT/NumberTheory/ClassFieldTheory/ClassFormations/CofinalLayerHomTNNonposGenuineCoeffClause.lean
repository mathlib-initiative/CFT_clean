/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateNonposLayerNatural

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.GenuineCSlotCollapse

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposResidualPrimalMatchGenuine

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryaginNatDeflGenuine


/-!
# GENUINE coefficient clause for the cofinal `i ≤ 0` relative-NT factor glue
(`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-6`)

This module supplies the GENUINE (`image(ψ)`-escaping) coefficient clause for the
`i ≤ 0` cofinal relative-NT factor glue (`cofinalNonposRelativeNTFactor_naturality`,
`NakayamaTateNonposLayerNatural.lean`, parent glue
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3`).

## Why this is needed

The landed capped coefficient clause `-3-3-1`
(`cofinalNonposReducedHomTransition_eq_finiteHeartHomDeflationMul`,
`NakayamaTateNonposLayerNatural.lean`) reconciles the native reduced-Hom transition
`tau1` with `finiteHeartHomDeflationMul`, which deflates the **pulled-back coarse**
coefficient `res q̄ C^W` — a strict subobject of the genuine fine module `C^V` — so
its reconciliation is capped at `image(ψ)` and, because `ψ` is non-surjective for
`i ≤ -1` (machine-refuted, `-3-3-4-2`), it cannot close the parent square.

This clause instead reconciles the SAME native transition `tau1` with the honest
genuine deflation `finiteHeartHomDeflationGenuineMul`
(`FiniteNakayamaTatePontryaginNatDeflGenuine.lean`), which deflates the GENUINE fine
class module `D = C^V` over `q̄.ker` fed the reusable class-formation coefficient
descent `φ = cofinalNonposGenuineCoeffDescent A C V.obj W.obj hVW`
(`GenuineCSlotCollapse.lean`, landed by `-3-3-6-1`), so NO `ψ` and NO `image(ψ)` cap
arises.

## The A-slot input transport (`-3-3-6` session 2, Finding B)

`finiteHeartHomDeflationGenuineMul q̄ hq̄ A^W C^V C^W φ i hi` has input
`Multiplicative (tateCohomology (ihom (res q̄ A^W) C^V) i)`, whereas `cofinalNonposEL
A i V x` lands in `Multiplicative (tateCohomology (ihom A^V C^V) i)`.  The A-slots
`res q̄ A^W` vs `A^V` are equal only up to the A-triviality iso, so the clause feeds
`eL_V x` through the A-slot-only transport `T^A_V` — which is exactly the
`(tateCohomologyFunctor i)`-`mapIso` of `residualNonposHomCoeffReconGenuine`
(A-slot recon `res q̄ A^W ≅ A^V` on the fine C^V coefficient, uses only `hfixA`, NO
`hfixC`, NO `ψ`), the very iso the genuine primal match precomposes on its RHS.

## Route

The clause is proved by the genuine analogue of the `-3-3-1` packaging peel: consume
the morphism-level genuine primal match `cofinalNonposHomSideLayerResidualPrimalMatchGenuine`
(`CofinalLayerHomTNNonposResidualPrimalMatchGenuine.lean`, `-3-3-6-2`) applied to the
`eL_V`-image of `x`, then `congrArg`/`toAdd.injective`/`simp`/`convert … <;> rfl` to
reconcile the two `deflation ≫ compatible-pair iso` presentations, with the genuine
`C^V`/`φ` in place of the coarse `res q̄ C^W`.

CONSTRAINTS.  `ClassFormations`-local (no `CFT/Duality/` import); carries
`[Module.Finite ℤ A]`, `[Module.Free ℤ A]`; no new axioms.

Source anchors: `blueprint.tex cf:nakayama-tate-profinite` (i ≤ 0, dual form),
`foundations:inf-res` (Prop. 1.29), `cf:inv-map` (ii), `tn:nakayama-tate` (dual form).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep ContinuousCohomology

namespace ClassFieldTheory

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] (C : Rep ℤ G)


/-- **A-slot input transport `T^A_V`** for the genuine coefficient clause
(`-3-3-6` session 2, Finding B).  The `(tateCohomologyFunctor i)`-`mapIso` of the
genuine A-slot coefficient recon `residualNonposHomCoeffReconGenuine`
(`res q̄ A^W ≅ A^V` precomposed on the fine `C^V` coefficient), packaged so the
`eL_V`-image of a Hom-layer class can be fed to `finiteHeartHomDeflationGenuineMul`,
whose input lives over the `res q̄ A^W` coefficient.  Uses only the A-triviality
`hfixA`; NO `hfixC` and NO `ψ`.  Its return type is intentionally left inferred
(ELABORATION.md technique 4): ascribing the nested `res (cofinalNonposReducedQuot …)`
coefficient forces an ascribed-vs-inferred `whnf` that is prohibitively expensive
(cf. the note on `cofinalNonposCoeffTransportTate`). -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, A-slot input transport T^A_V)
-- `@[implicit_reducible]`: a transparent wrapper (one `Functor.mapIso` of the tagged
-- `residualNonposHomCoeffReconGenuine`); consumers identify `T^A_V y` with the
-- `coeffModuleTateHomMap` transport of `y` (PORT_STANDARD.md rule 2).
@[implicit_reducible]
noncomputable def cofinalNonposGenuineAInputTransport (i : ℤ)
    (V W : OpenNormalSubgroup G)
    (hVW : (V : Subgroup G) ≤ (W : Subgroup G))
    (hfixA : IsFixedBy A (W : Subgroup G)) :=
  (_root_.tateCohomologyFunctor i).mapIso
    (residualNonposHomCoeffReconGenuine A C W V hVW hfixA)

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Module.Free ℤ A] in
/-- **GENUINE coefficient clause** (deliverable of
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-6`).

For a morphism `f : V ⟶ W` of the trivializing subsystem (so `hVW : V.obj ≤ W.obj`,
both trivialising `A`), the trivial-action coefficient iso `eL` (`cofinalNonposEL`)
intertwines the reduced Hom-side deflation transition `tau1 f`
(`cofinalNonposReducedHomTransition`, the `tateProfiniteDiagram` deflation through the
reduction factor `f1`) with the honest genuine Tate Hom deflation
`finiteHeartHomDeflationGenuineMul` over the reduced quotient surjection
`q̄ = cofinalNonposReducedQuot W.obj V.obj hVW : Q_V ↠ Q_W`, deflating the GENUINE
fine class module `D = C^V` fed the reusable class-formation coefficient descent
`φ = cofinalNonposGenuineCoeffDescent A C V.obj W.obj hVW`, after commuting the
A-slot input transport `T^A_V` (`cofinalNonposGenuineAInputTransport`) on `eL_V x`:

  `eL_W (tau1 f x)
     = finiteHeartHomDeflationGenuineMul q̄ hq̄ A^W C^V C^W φ i hi (T^A_V (eL_V x))`.

This is the genuine (`image(ψ)`-escaping) analogue of the landed capped clause
`cofinalNonposReducedHomTransition_eq_finiteHeartHomDeflationMul` (`-3-3-1`): NO
`hfixC`, NO `ψ = nonposCoeffTransportTateMor`, NO `image(ψ)` cap, because it deflates
`C^V` directly through its own ker-fixed points (`(C^V)^{ker q̄} ≅ C^W`) rather than
the strict inclusion `res q̄ C^W ↪ C^V`.  Both sides are the honest Tate deflation
over the quotient-of-quotient `Q_V ↠ Q_W`, so the two
`deflation ≫ tateCohomologyIsoOfCompatiblePair` presentations coincide; the proof
consumes the morphism-level genuine primal match
`cofinalNonposHomSideLayerResidualPrimalMatchGenuine` (`-3-3-6-2`). -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0) ; tn:nakayama-tate (dual form)
-- foundations:inf-res (Prop. 1.29) — genuine reduced Hom deflation = genuine Tate deflation over q̄
theorem cofinalNonposReducedHomTransition_eq_finiteHeartHomDeflationGenuineMul (i : ℤ) (hi : i ≤ 0)
    {V W : (trivializingProperty A).FullSubcategory} (f : V ⟶ W)
    (hVW : (V.obj : Subgroup G) ≤ (W.obj : Subgroup G))
    (x : letI : (V.obj : Subgroup G).Normal := V.obj.isNormal'
      letI : ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))).Normal :=
        Subgroup.Normal.map V.obj.isNormal' _ (QuotientGroup.mk'_surjective _)
      Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (V.obj : Subgroup G))).obj
            (Rep.quotientToInvariants C (V.obj : Subgroup G)))
            ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))))) :
    letI : (V.obj : Subgroup G).Normal := V.obj.isNormal'
    letI : (W.obj : Subgroup G).Normal := W.obj.isNormal'
    letI : ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))).Normal :=
      Subgroup.Normal.map V.obj.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))).Normal :=
      Subgroup.Normal.map W.obj.isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI : Finite (G ⧸ (V.obj : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen (V.obj : Subgroup G) V.obj.isOpen
    haveI : Finite (G ⧸ (W.obj : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen (W.obj : Subgroup G) W.obj.isOpen
    letI : Fintype ((G ⧸ (V.obj : Subgroup G)) ⧸
        ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))) :=
      Fintype.ofFinite _
    letI : Fintype ((G ⧸ (W.obj : Subgroup G)) ⧸
        ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) :=
      Fintype.ofFinite _
    letI : DecidableEq ((G ⧸ (V.obj : Subgroup G)) ⧸
        ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))) :=
      Classical.decEq _
    letI : DecidableEq ((G ⧸ (W.obj : Subgroup G)) ⧸
        ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) :=
      Classical.decEq _
    cofinalNonposEL A i W (cofinalNonposReducedHomTransition A i hi f x)
      = finiteHeartHomDeflationGenuineMul
          (cofinalNonposReducedQuot W.obj V.obj hVW)
          (cofinalNonposReducedQuot_surjective W.obj V.obj hVW)
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
            ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))))
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (V.obj : Subgroup G))
            ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (W.obj : Subgroup G))
            ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))))
          (cofinalNonposGenuineCoeffDescent A C V.obj W.obj hVW) i hi
          (AddEquiv.toMultiplicative
            (cofinalNonposGenuineAInputTransport A C i V.obj W.obj hVW
              W.property).toLinearEquiv.toAddEquiv
            (cofinalNonposEL A i V x)) := by
  -- Consume the morphism-level genuine primal match (`-3-3-6-2`), applied to the
  -- `eL_V`-image of `x`, mirroring the landed capped clause `-3-3-1`.
  have key := cofinalNonposHomSideLayerResidualPrimalMatchGenuine A C i hi
    W.obj V.obj hVW W.property
  have happ := congrArg
    (fun m => (ModuleCat.Hom.hom m) (Multiplicative.toAdd (cofinalNonposEL A i V x))) key
  refine Multiplicative.toAdd.injective ?_
  simp only [cofinalNonposEL, cofinalLayerCoeffEquiv_eq_mapIso,
    cofinalNonposReducedHomTransition, cofinalNonposReductionFactor,
    cofinalNonposHomTransition, cofinalNonposGenuineAInputTransport,
    finiteHeartHomDeflationGenuineMul] at happ ⊢
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    AddEquiv.toMultiplicative_apply_apply, AddEquiv.toMultiplicative_apply_symm_apply,
    AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, LinearEquiv.coe_toAddEquiv,
    LinearEquiv.coe_addEquiv_apply, LinearMap.toAddMonoidHom_coe,
    CategoryTheory.Iso.toLinearEquiv_apply, Functor.mapIso_hom, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.inv_hom_apply] at happ ⊢
  convert happ using 2
  rfl

end ClassFieldTheory
