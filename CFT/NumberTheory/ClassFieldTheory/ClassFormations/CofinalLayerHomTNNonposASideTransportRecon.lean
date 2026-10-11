/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposGenuineCoeffClause

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateNonposGenuineASideClause

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateNonposResidualCoeffIsoBridge

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualNTAsideTransport


/-!
# A-side transport reconciliation for the nonpos relative-NT factor glue (`i ≤ 0`)

Deliverable of `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-8`: the single
remaining identity making the parent glue `-3-3`
(`cofinalNonposRelativeNTFactor_naturality`, `NakayamaTateNonposLayerNatural.lean`)
thin.  It bridges the **genuine A-input transport** `T^A_V`
(`cofinalNonposGenuineAInputTransport`, Hom-side, deg `i`) fed to the genuine
coefficient clause `-3-3-6`/deflation primitive `-3-3-5` to the **residual A-coeff
iso** `e` (dual side, deg `2-i`) appearing inside the A-side transition
`tau2 = cofinalNonposReducedATransition` via `-3-3-7`.

## Statement

For a morphism `f : V ⟶ W` of the trivializing subsystem (`hVW : V.obj ≤ W.obj`,
both trivialising `A`), with `q̄ = cofinalNonposReducedQuot W.obj V.obj hVW`,
`A^W-par = Rep.quotientToInvariants
    (Rep.quotientToInvariants A W.obj) N_W`, `A^V-par = Rep.quotientToInvariants
        (Rep.quotientToInvariants A V.obj) N_V`,
`C^V-par = Rep.quotientToInvariants (Rep.quotientToInvariants C V.obj) N_V`,
`T^A_V = cofinalNonposGenuineAInputTransport A C i V.obj W.obj hVW W.property`,
for all `y : Multiplicative Ĥ^i(ihom(A^V-par)(C^V-par))`:

  `cofinalNonposReducedATransition A i hi f
      (nakayamaTatePontryaginEquiv C^V-par c_V hD_V hδ_V A^V-par i y)`
  `= PontryaginDual.map (finiteHeartAInflationCMH q̄ A^W-par i hi)
      (nakayamaTatePontryaginEquiv C^V-par c_V hD_V hδ_V (res q̄ A^W-par) i (T^A_V y))`.

## Route (all pieces landed)

* (a) `T^A_V = coeffModuleTateHomMap C^V-par ψ_A i` for the A-slot iso
  `ψ_A = residualCoeffReconIsoA A W.obj V.obj hVW W.property : res q̄ A^W-par ≅ A^V-par`,
  since `T^A_V = (tateCohomologyFunctor i).mapIso (residualNonposHomCoeffReconGenuine …)`
  and `residualNonposHomCoeffReconGenuine = ihomPreIso ψ_A C^V-par`, whose `.hom` is
  definitionally `(MonoidalClosed.pre ψ_A.hom).app C^V-par` — the very morphism
  `coeffModuleTateHomMap` wraps.
* (b) `nakayamaTatePontryaginEquiv_coeffModuleIso_naturality` (`ResidualNTAsideTransport`)
  at `C' = C^V-par`, `ψ = ψ_A`, `A₁ = res q̄ A^W-par`, `A₂ = A^V-par`, `x = y` moves the
  A-iso from the Hom side to the dual side
  `PontryaginDual.map (multiplicativeCtsHom ((tateCohomologyFunctor (2-i)).map ψ_A.hom)…)`.
* (c) That dual-side transport is identified with `e = pontryaginDualLayerCongr
  ((tateCohomologyFunctor (2-i)).mapIso (cofinalNonposResACoeffIso …))` from `tau2`
  via `-3-3-7`, using (c1) `pontryaginDualLayerCongr_mapIso_apply`
  (`NakayamaTateNonposResidualASideLeg`) and (c2) the A-iso identification
  `cofinalNonposResACoeffIso … = residualCoeffReconIsoA …`, itself the landed bridge
  `cofinalNonposResCoeffIso_eq_residualCoeffReconIso` (both A-isos are defeq abbrevs
  of the `k`-generic reconciliation isos it equates).

CONSTRAINTS.  `ClassFormations`-local (no `CFT/Duality/` import); no new axioms;
carries `[Module.Finite ℤ A]`, `[Module.Free ℤ A]`.

Source anchors: `blueprint.tex cf:nakayama-tate-profinite` (i ≤ 0, dual form),
`tn:nakayama-tate` (dual form, A-side coefficient functoriality),
`foundations:inf-res` (Prop. 1.29).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Opposite
open TateCohomology TateCohomology ClassFieldTheory ContinuousCohomology
open ContinuousCohomology (IsFixedBy)

namespace ClassFieldTheory

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
  {C : Rep ℤ G} (fm : FormationModule C)

omit [TotallyDisconnectedSpace G] in
/-- **A-side transport reconciliation** (`i ≤ 0`, deliverable
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-8`).  Bridges the genuine A-input
transport `T^A_V` (Hom-side, deg `i`) to the residual A-coeff iso inside `tau2`
(dual side, deg `2-i`), closing the parent nonpos relative-NT glue `-3-3`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, A-side transport reconciliation)
-- blueprint.tex tn:nakayama-tate (dual form, A-coefficient functoriality)
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem cofinalNonposASideTransportRecon (i : ℤ) (hi : i ≤ 0)
    {V W : (trivializingProperty A).FullSubcategory} (f : V ⟶ W) :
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
    letI : Fintype (G ⧸ (V.obj : Subgroup G)) := Fintype.ofFinite _
    letI : Fintype (G ⧸ (W.obj : Subgroup G)) := Fintype.ofFinite _
    letI : DecidableEq (G ⧸ (V.obj : Subgroup G)) := Classical.decEq _
    letI : DecidableEq (G ⧸ (W.obj : Subgroup G)) := Classical.decEq _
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
    haveI := neZero_twoSubToNat hi
    haveI hAnoethV : @IsNoetherian ℤ ↑A _ _ A.hV2 := by
      convert isNoetherian_of_isNoetherianRing_of_finite ℤ ↑A using 2
    haveI hfinAV : Module.Finite ℤ (Rep.quotientToInvariants A (V.obj : Subgroup G)) := by
      convert (@Module.Finite.iff_fg ℤ ↑A _ _ A.hV2
        (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
          (A.ρ.comp (V.obj : Subgroup G).subtype))).mpr
        (hAnoethV.noetherian (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
          (A.ρ.comp (V.obj : Subgroup G).subtype))) using 2
      exact Subsingleton.elim _ _
    haveI hfinAW : Module.Finite ℤ (Rep.quotientToInvariants A (W.obj : Subgroup G)) := by
      convert (@Module.Finite.iff_fg ℤ ↑A _ _ A.hV2
        (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
          (A.ρ.comp (W.obj : Subgroup G).subtype))).mpr
        (hAnoethV.noetherian (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
          (A.ρ.comp (W.obj : Subgroup G).subtype))) using 2
      exact Subsingleton.elim _ _
    -- `isTorsionFree_int_iff_isAddTorsionFree` and Mathlib's `IsAddTorsionFree → IsTorsionFree ℤ`
    -- instance are over `AddCommGroup.toIntModule`; the hypotheses are over `A.hV2` (the default
    -- since Mathlib #44219).
    haveI hATF : IsAddTorsionFree ↑A :=
      Module.isTorsionFree_int_iff_isAddTorsionFree.mp
        (by convert
            (inferInstance : Module.IsTorsionFree ℤ A) using 2; exact Subsingleton.elim _ _)
    haveI hTFA : Module.IsTorsionFree ℤ ↑A :=
      ⟨fun r hr x y h => zsmul_right_injective (n := r) (by simpa [isRegular_iff_ne_zero] using hr)
        (by simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h)⟩
    -- the invariants submodule inherits torsion-freeness (scalar action computed in `A`)
    haveI : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A (V.obj : Subgroup G)) :=
      ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
        have h' := congrArg Subtype.val h
        simp at h'
        simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
    haveI : Module.Free ℤ (Rep.quotientToInvariants A
        (V.obj : Subgroup G)) := Module.free_of_finite_type_torsion_free'
    -- the invariants submodule inherits torsion-freeness (scalar action computed in `A`)
    haveI : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A (W.obj : Subgroup G)) :=
      ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
        have h' := congrArg Subtype.val h
        simp at h'
        simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
    haveI : Module.Free ℤ (Rep.quotientToInvariants A
        (W.obj : Subgroup G)) := Module.free_of_finite_type_torsion_free'
    haveI hffV : Module.Finite ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A
        (V.obj : Subgroup G))
        ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))) :=
      module_finite_fixedRep _ _
    haveI hffW : Module.Finite ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A
        (W.obj : Subgroup G))
        ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) :=
      module_finite_fixedRep _ _
    haveI : Module.Free ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A
        (V.obj : Subgroup G))
        ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))) := inferInstance
    haveI : Module.Free ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A
        (W.obj : Subgroup G))
        ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) := inferInstance
    haveI hDV : TateCohomology.IsClassModule (Rep.quotientToInvariants C (V.obj : Subgroup G)) :=
      isClassModule_of_formationModule (formationModule_fixed (V.obj : Subgroup G) fm)
    ∀ (y : Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        ((Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (V.obj : Subgroup G))
            ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (V.obj : Subgroup G))
            ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))))),
    cofinalNonposReducedATransition A i hi f
        (nakayamaTatePontryaginEquiv
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (V.obj : Subgroup G))
            ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))
          (cofinalResidualCocycleLayer fm V.obj)
          (isClassModule_fixedRep
            ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))
            (Rep.quotientToInvariants C (V.obj : Subgroup G)) hDV)
          (cofinalResidualCocycleLayer_isFundamental fm V.obj)
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (V.obj : Subgroup G))
            ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))) i y)
      = PontryaginDual.map
          (finiteHeartAInflationCMH
            (cofinalNonposReducedQuot W.obj V.obj (leOfHom ((trivializingProperty A).ι.map f)))
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
              ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) i hi)
          (nakayamaTatePontryaginEquiv
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (V.obj : Subgroup G))
              ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))
            (cofinalResidualCocycleLayer fm V.obj)
            (isClassModule_fixedRep
              ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))
              (Rep.quotientToInvariants C (V.obj : Subgroup G)) hDV)
            (cofinalResidualCocycleLayer_isFundamental fm V.obj)
            (Rep.res
              (cofinalNonposReducedQuot W.obj V.obj (leOfHom ((trivializingProperty A).ι.map f)))
              (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
                ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))))) i
            (AddEquiv.toMultiplicative
              (cofinalNonposGenuineAInputTransport A C i V.obj W.obj
                (leOfHom ((trivializingProperty A).ι.map f)) W.property).toLinearEquiv.toAddEquiv
              y)) := by
  -- Length (rule 6, ~95 lines incl. this comment): necessary.  (i) ~35 lines re-enter the
  -- statement's `letI` instance telescope as local instances (the statement inlines them;
  -- `hT`'s type and the `refine` terms need them for synthesis); shrinking that needs a
  -- bundled residual-layer instance context shared by the whole cofinal family, not a local
  -- extraction.  (ii) The rest is a direct term-mode `Eq.trans` chain (the `-3-3-7` clause,
  -- route (a) `hT`, route (b) naturality, route (c)), not circular.  The chain is
  -- deliberately `refine`/`Eq.trans` rather than `rw`: the goal carries the statement's inlined
  -- instance proofs, so every `rw` on the whole goal paid ~50k heartbeats of motive
  -- abstraction (290k total, which needed `maxHeartbeats 800000`); the chain runs in ~75k
  -- with no `set_option`.  `set hVW` was replaced by `have` for the same reason (51k).
  classical
  let : (V.obj : Subgroup G).Normal := V.obj.isNormal'
  let : (W.obj : Subgroup G).Normal := W.obj.isNormal'
  let : ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))).Normal :=
    Subgroup.Normal.map V.obj.isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))).Normal :=
    Subgroup.Normal.map W.obj.isNormal' _ (QuotientGroup.mk'_surjective _)
  have : Finite (G ⧸ (V.obj : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (V.obj : Subgroup G) V.obj.isOpen
  have : Finite (G ⧸ (W.obj : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (W.obj : Subgroup G) W.obj.isOpen
  let : Fintype (G ⧸ (V.obj : Subgroup G)) := Fintype.ofFinite _
  let : Fintype (G ⧸ (W.obj : Subgroup G)) := Fintype.ofFinite _
  let : DecidableEq (G ⧸ (V.obj : Subgroup G)) := Classical.decEq _
  let : DecidableEq (G ⧸ (W.obj : Subgroup G)) := Classical.decEq _
  let : Fintype ((G ⧸ (V.obj : Subgroup G)) ⧸
      ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))) := Fintype.ofFinite _
  let : Fintype ((G ⧸ (W.obj : Subgroup G)) ⧸
      ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) := Fintype.ofFinite _
  let : DecidableEq ((G ⧸ (V.obj : Subgroup G)) ⧸
      ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))) := Classical.decEq _
  let : DecidableEq ((G ⧸ (W.obj : Subgroup G)) ⧸
      ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) := Classical.decEq _
  have := neZero_twoSubToNat hi
  have hfinAV := module_finite_fixedRep A (V.obj : Subgroup G)
  have hfinAW := module_finite_fixedRep A (W.obj : Subgroup G)
  have hfreeAV := module_free_fixedRep A (V.obj : Subgroup G)
  have hfreeAW := module_free_fixedRep A (W.obj : Subgroup G)
  have hffV := module_finite_fixedRep (Rep.quotientToInvariants A (V.obj : Subgroup G))
    ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))
  have hffW := module_finite_fixedRep (Rep.quotientToInvariants A (W.obj : Subgroup G))
    ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))
  have hfrV := module_free_fixedRep (Rep.quotientToInvariants A (V.obj : Subgroup G))
    ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))
  have hfrW := module_free_fixedRep (Rep.quotientToInvariants A (W.obj : Subgroup G))
    ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))
  have hDV : TateCohomology.IsClassModule (Rep.quotientToInvariants C (V.obj : Subgroup G)) :=
    isClassModule_of_formationModule (formationModule_fixed (V.obj : Subgroup G) fm)
  intro y
  -- `hVW` abbreviation for readability.
  have hVW : (V.obj : Subgroup G) ≤ (W.obj : Subgroup G) :=
    leOfHom ((trivializingProperty A).ι.map f)
  -- Route (a): `T^A_V y` is definitionally
  -- `Multiplicative.ofAdd ((coeffModuleTateHomMap C^V-par ψ_A i).hom (toAdd y))`, since
  -- `T^A_V = (tateCohomologyFunctor i).mapIso (ihomPreIso ψ_A C^V-par)` and
  -- `res (cofinalNonposReducedQuot …) = res (homReducedQuot …)` by the tagged abbreviation.
  -- Upstream carrier seam: this `rfl` is a default-transparency step and is NOT
  -- `.implicit`-clean (`by with_implicit rfl` fails). Besides the `Iso.toLinearEquiv` /
  -- `AddEquiv.toMultiplicative` projections, `ihomPreIso ψ_A C^V-par` lands in the
  -- `CategoryTheory.ihom` spelling while `coeffModuleTateHomMap` expects `Rep.ihom.obj …`
  -- (Mathlib `ihom` is a plain def). Recorded in `dashboard/annotations.json` as
  -- `…::upstream::cofinalNonposASideTransportRecon`.
  have hT : AddEquiv.toMultiplicative
        (cofinalNonposGenuineAInputTransport A C i V.obj W.obj hVW
          W.property).toLinearEquiv.toAddEquiv y
      = Multiplicative.ofAdd ((coeffModuleTateHomMap
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (V.obj : Subgroup G))
            ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))
          (residualCoeffReconIsoA A W.obj V.obj hVW W.property) i).hom
          (Multiplicative.toAdd y)) := rfl
  have hψ : cofinalNonposResACoeffIso A W.obj V.obj hVW W.property
      = residualCoeffReconIsoA A W.obj V.obj hVW W.property :=
    cofinalNonposResCoeffIso_eq_residualCoeffReconIso A W.obj V.obj hVW W.property
  -- Unfold `tau2` via the `-3-3-7` clause and strip the common `PontryaginDual.map`.
  refine (DFunLike.congr_fun (cofinalNonposGenuineASideClause A i hi f) _).trans ?_
  refine (MonoidHom.comp_apply _ _ _).trans (congrArg (PontryaginDual.map _) ?_)
  -- Routes (a)+(b): move the A-iso from the Hom side to the dual side.
  refine Eq.trans ?_ (congrArg _ hT).symm
  refine Eq.trans ?_ (nakayamaTatePontryaginEquiv_coeffModuleIso_naturality
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (V.obj : Subgroup G))
        ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))))
      (cofinalResidualCocycleLayer fm V.obj)
      (isClassModule_fixedRep
        ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G)))
        (Rep.quotientToInvariants C (V.obj : Subgroup G)) hDV)
      (cofinalResidualCocycleLayer_isFundamental fm V.obj)
      (residualCoeffReconIsoA A W.obj V.obj hVW W.property) i y).symm
  -- Route (c): identify the two dual-side transports.
  refine (congrFun (MulEquiv.coe_toMonoidHom _) _).trans
    ((pontryaginDualLayerCongr_mapIso_apply _ _ _).trans ?_)
  rw [hψ]

end ClassFieldTheory
