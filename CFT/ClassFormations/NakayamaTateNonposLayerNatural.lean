/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.CofinalLayerHomTNNonpos
import CFT.ClassFormations.PontryaginColimitLimitGeneral
import CFT.ClassFormations.CofinalTrivializingSubsystem
import CFT.ClassFormations.CofinalLayerHomTNNonposRecon
import CFT.ClassFormations.CofinalLayerHomTNNonposResidualPrimalMatch

/-!
# Per-factor scaffold for the cofinal `i ≤ 0` layer Nakayama–Tate naturality square

This module scaffolds the per-factor decomposition of the naturality square of
`cofinalNonposLayerNatIso` (`CFT/ClassFormations/NakayamaTateNonposLimitLeg.lean`,
the parent sorry `class-formations-8-1-1-1-2-1-3-1-2-2-1-1`), restricted to the
cofinal trivializing subsystem `(trivializingProperty A).ι` (`A^U = A`).

The per-`U` component `cofinalHomSideNonposLayerPontryaginEquiv`
(`CofinalLayerHomTNNonpos.lean`) factors as `f1.trans (f2.trans f3)`:

* **`cofinalNonposReductionFactor`** (`f1`) — the Hom-side coefficient/degree
  reduction iso `homLayerCoeffReductionCohomologyIso A C U U hAU (le_refl _) i`,
  packaged multiplicatively.  On the trivializing subsystem the reduction group is
  `W = U` itself and the induced `N = U.map (mk' U)` acts trivially, so Noether-III
  collapses and this factor is an **isomorphism** carrying no change-of-group
  content.
* **`cofinalNonposRelativeNTFactor`** (`f2`) — the cofinal relative Nakayama–Tate
  `cofinalLayerNakayamaTatePontryaginEquiv` over `Γ = G ⧸ U` (`N` acting trivially);
  the content-bearing factor.
* **`cofinalNonposASideFactor`** (`f3`) — the A-side dualization iso (Noether-III
  collapse at `H = F = U`, then the `Ĥ^{2-i} ↔ H^{2-i}` comparison, dualized); also
  an isomorphism on the trivializing subsystem.

Because both endpoints of a transition `f : V ⟶ W` trivialize `A`, factors `f1` and
`f3` are structural **isomorphisms** (the reduction and A-side dualization carry no
change-of-group content — Noether-III collapses to the identity).  Only the middle
factor `f2` carries the genuine Nakayama–Tate content across the change of quotient
`G/V.obj ↝ G/W.obj`.  Accordingly the two intermediate change-of-group transitions
of this scaffold are the iso-conjugations of the honest endpoint transitions:

* **`cofinalNonposReducedHomTransition`** (`tau1 f`) — the Hom-side deflation
  transition `Fmap f` conjugated through `f1`;
* **`cofinalNonposReducedATransition`** (`tau2 f`) — the A-side deflation-dual
  transition `Gmap f` conjugated through `f3`.

The three per-factor naturality lemmas are **stated** here with proofs deferred to
their dedicated children:

* `cofinalNonposReductionFactor_naturality` (`f1`) —
  `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-2`;
* `cofinalNonposRelativeNTFactor_naturality` (`f2`) —
  `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3`;
* `cofinalNonposASideFactor_naturality` (`f3`) —
  `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-4`.

Chained (in the assembly task `-5`) they discharge the pointwise square
`e_W (Fmap f x) = Gmap f (e_V x)` with `e_U = f1.trans (f2.trans f3)`.

CONSTRAINTS.  `ClassFormations`-local (no `CFT/Duality/` import); carries
`[Module.Finite ℤ A]`, `[Module.Free ℤ A]`; no new axioms; no consumption of the
refuted all-`N` `relativeHomFixedLayerPontryaginEquiv`.
-/

open CategoryTheory CategoryTheory.Limits Rep Opposite CFT.ProfiniteCohomology

namespace CFT.ClassFormations

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] (hA : IsDiscrete A)
  {C : Rep ℤ G} (fm : FormationModule C)

/-! ### The three factors of `cofinalHomSideNonposLayerPontryaginEquiv` -/

/-- **Factor `f1`: Hom-side coefficient/degree reduction** at `W = U`.  On the
trivializing subsystem this is an isomorphism (Noether-III collapses to the
identity), carrying no change-of-group content.  Multiplicative packaging of
`homLayerCoeffReductionCohomologyIso A C U U hAU (le_refl _) i`, exactly the `f1`
`let` of `cofinalHomSideNonposLayerPontryaginEquiv` (`CofinalLayerHomTNNonpos.lean`). -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, cofinal reduction factor f1)
noncomputable def cofinalNonposReductionFactor (i : ℤ) (hi : i ≤ 0)
    (U : OpenNormalSubgroup G) (hAU : IsFixedBy A (U : Subgroup G)) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G)))
      ≃* Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
          (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
              (Rep.quotientToInvariants C (U : Subgroup G)))
              ((U : Subgroup G).map
                (QuotientGroup.mk' (U : Subgroup G))))) :=
  AddEquiv.toMultiplicative
    (homLayerCoeffReductionCohomologyIso A C U U hAU (le_refl _) i).toLinearEquiv.toAddEquiv

/-- **Factor `f2`: cofinal relative Nakayama–Tate** over `Γ = G ⧸ U`, with
`N = U.map (mk' U)` acting trivially on `A^U`.  A *direct instance* of the landed
cofinal building block `cofinalLayerNakayamaTatePontryaginEquiv`
(`CofinalLayerNakayamaTatePontryagin.lean`) — **not** the refuted all-`N`
`relativeHomFixedLayerPontryaginEquiv`.  This is the content-bearing factor.  Same
`f2` `let` as `cofinalHomSideNonposLayerPontryaginEquiv`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, cofinal relative NT factor f2)
noncomputable def cofinalNonposRelativeNTFactor (i : ℤ) (hi : i ≤ 0)
    (U : OpenNormalSubgroup G) (hAU : IsFixedBy A (U : Subgroup G)) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
          (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
              (Rep.quotientToInvariants C (U : Subgroup G)))
              ((U : Subgroup G).map
                (QuotientGroup.mk' (U : Subgroup G)))))
      ≃* PontryaginDual (Multiplicative
          ↥((_root_.tateCohomologyFunctor (2 - i)).obj
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
              ((U : Subgroup G).map
                (QuotientGroup.mk' (U : Subgroup G)))))) := by
  classical
  haveI := neZero_twoSubToNat hi
  letI : (U : Subgroup G).Normal := (U).isNormal'
  haveI : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) (U).isOpen
  letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  haveI : DiscreteTopology (G ⧸ (U : Subgroup G)) :=
    QuotientGroup.discreteTopology (U).toOpenSubgroup.isOpen
  letI : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
  haveI hAnoeth : @IsNoetherian ℤ ↑A _ _ A.hV2 := by
    convert isNoetherian_of_isNoetherianRing_of_finite ℤ ↑A using 2 <;>
      try (first | rfl | exact Subsingleton.elim _ _)
  have hFG := hAnoeth.noetherian
    (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
      (A.ρ.comp (U : Subgroup G).subtype))
  haveI hfinA : Module.Finite ℤ (Rep.quotientToInvariants A (U : Subgroup G)) := by
    convert (@Module.Finite.iff_fg ℤ ↑A _ _ A.hV2
      (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
        (A.ρ.comp (U : Subgroup G).subtype))).mpr hFG using 2 <;>
      try (first | rfl | exact Subsingleton.elim _ _)
  -- `isTorsionFree_int_iff_isAddTorsionFree` and Mathlib's `IsAddTorsionFree → IsTorsionFree ℤ` instance are
  -- over `AddCommGroup.toIntModule`; the hypotheses are over `A.hV2` (the default since Mathlib #44219).
  haveI hATF : IsAddTorsionFree ↑A :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.mp
      (by convert (inferInstance : Module.IsTorsionFree ℤ A) using 2 <;> exact Subsingleton.elim _ _)
  haveI hTFA : Module.IsTorsionFree ℤ ↑A :=
    ⟨fun r hr x y h => zsmul_right_injective (by simpa [isRegular_iff_ne_zero] using hr)
      (by simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h)⟩
  -- the invariants submodule inherits torsion-freeness (scalar action computed in `A`)
  haveI hTF : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A (U : Subgroup G)) :=
    ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
      have h' := congrArg Subtype.val h
      simp at h'
      simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
  -- f.g. + torsion-free over the PID `ℤ` ⇒ free
  haveI hfreeA : Module.Free ℤ (Rep.quotientToInvariants A (U : Subgroup G)) := Module.free_of_finite_type_torsion_free'
  haveI hN : ((U : Subgroup G).map
      (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  have hD : CFT.TateNakayama.IsClassModule (Rep.quotientToInvariants C (U : Subgroup G)) :=
    isClassModule_of_formationModule (formationModule_fixed (U : Subgroup G) fm)
  have htriv : ∀ (u : ↥((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
      (a : Rep.quotientToInvariants A (U : Subgroup G)),
      (Rep.quotientToInvariants A (U : Subgroup G)).ρ (u : G ⧸ (U : Subgroup G)) a = a := by
    rintro u a
    have hu1 : (u : G ⧸ (U : Subgroup G)) = 1 := by
      obtain ⟨g, hg, hgu⟩ := u.2
      rw [← hgu]
      exact (QuotientGroup.eq_one_iff g).mpr hg
    rw [hu1]; simp
  -- Supply the CANONICAL fundamental cocycle for the residual class module
  -- `(C^U)^N` over `(G/U)/N` (`N = U.map (mk' U) = ⊥`): the SAME canonical transport
  -- `cofinalResidualCocycleLayer fm U` used in `cofinalHomSideNonposLayerPontryaginEquiv`
  -- (`CofinalLayerHomTNNonpos.lean`), so `cofinalHomSideNonposLayerPontryaginEquiv_factor`
  -- stays `rfl` (STEP 2, `class-formations-10-1-2-2-1`).
  let c := cofinalResidualCocycleLayer fm U
  have hcγ := cofinalResidualCocycleLayer_isFundamental (C := C) fm U
  exact cofinalLayerNakayamaTatePontryaginEquiv
    ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
    (Rep.quotientToInvariants A (U : Subgroup G)) hD c hcγ htriv i

open scoped Classical in
/-- **Factorization accessor** for the nonpos relative NT factor `f2`.
`cofinalNonposRelativeNTFactor` is *definitionally* the direct instance of the
cofinal layer duality `cofinalLayerNakayamaTatePontryaginEquiv` over `Γ = G ⧸ U`
with `A' = A^U`, class module `D = C^U`
(`isClassModule_of_formationModule (formationModule_fixed …)`), the **canonical**
residual fundamental cocycle `cofinalResidualCocycleLayer fm U` (with witness
`cofinalResidualCocycleLayer_isFundamental`), and the trivial-`N`-action hypothesis
(`N = U.map (mk' U)` acting trivially since every element is the trivial coset).
This is the `i ≤ 0` mirror of the pos accessor
`cofinalHomSidePosLayerRelativeNTEquiv_apply`; it lets the `f2`-factor naturality
glue (`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3`) name the `V`/`W`-side cocycles
and reconcile them across the change of quotient.  Proved by `rfl`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, cofinal relative NT factorization accessor)
theorem cofinalNonposRelativeNTFactor_apply (i : ℤ) (hi : i ≤ 0)
    (U : OpenNormalSubgroup G) (hAU : IsFixedBy A (U : Subgroup G))
    [Module.Finite ℤ (Rep.quotientToInvariants A (U : Subgroup G))]
    [Module.Free ℤ (Rep.quotientToInvariants A (U : Subgroup G))] :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    cofinalNonposRelativeNTFactor A fm i hi U hAU
      = cofinalLayerNakayamaTatePontryaginEquiv
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
          (Rep.quotientToInvariants A (U : Subgroup G))
          (isClassModule_of_formationModule (formationModule_fixed (U : Subgroup G) fm))
          (cofinalResidualCocycleLayer fm U)
          (cofinalResidualCocycleLayer_isFundamental fm U)
          (fun u a => by
            have hu1 : (u : G ⧸ (U : Subgroup G)) = 1 := by
              obtain ⟨g, hg, hgu⟩ := u.2
              rw [← hgu]
              exact (QuotientGroup.eq_one_iff g).mpr hg
            rw [hu1]; simp) i :=
  rfl

/-- **Factor `f3`: A-side dualization.**  Noether-III collapse at `H = F = U`
(`QuotientGroup.quotientQuotientEquivQuotient`/`infTransCoeffIso`), then the `Ĥ^{2-i} ↔ H^{2-i}` comparison
(`tateCohomologyIsoGroupCohomology`, `2 - i ≥ 2 ≥ 1`), dualized by
`pontryaginDualLayerCongr`.  On the trivializing subsystem this is an isomorphism
carrying no change-of-group content.  Same `f3` `let` as
`cofinalHomSideNonposLayerPontryaginEquiv`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, cofinal A-side dualization factor f3)
noncomputable def cofinalNonposASideFactor (i : ℤ) (hi : i ≤ 0)
    (U : OpenNormalSubgroup G) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI := neZero_twoSubToNat hi
    PontryaginDual (Multiplicative
          ↥((_root_.tateCohomologyFunctor (2 - i)).obj
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
              ((U : Subgroup G).map
                (QuotientGroup.mk' (U : Subgroup G))))))
      ≃* PontryaginDual (Multiplicative
          ↥((finiteLayerSystem A (2 - i).toNat).obj (op U))) := by
  classical
  haveI := neZero_twoSubToNat hi
  have hdeg2 : (((2 - i).toNat : ℤ)) = 2 - i := Int.toNat_of_nonneg (by omega)
  letI : (U : Subgroup G).Normal := (U).isNormal'
  haveI hN : ((U : Subgroup G).map
      (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  let aIso :=
    CFT.Foundations.tateCohomologyIsoOfCompatiblePair
      (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
        (le_refl _)).symm
      (CFT.Foundations.infTransCoeffIso A (U : Subgroup G) (U : Subgroup G)
        (le_refl _)) (2 - i)
  let hcast :
      tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (((2 - i).toNat : ℤ))
        ≅ tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i) :=
    eqToIso (by rw [hdeg2])
  let e3 : (finiteLayerSystem A (2 - i).toNat).obj (op U)
      ≅ (_root_.tateCohomologyFunctor (2 - i)).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) :=
    (CFT.Foundations.tateCohomologyIsoGroupCohomology
        (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i).toNat).symm ≪≫ hcast ≪≫ aIso.symm
  exact pontryaginDualLayerCongr e3

/-- **Factorization of the per-`U` cofinal equiv** as `f1.trans (f2.trans f3)`.
This is the shape the assembly task `-5` uses to reduce the pointwise square to the
three per-factor naturality lemmas.  Definitional (`rfl`): the three factors above
are the `let`s of `cofinalHomSideNonposLayerPontryaginEquiv`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, cofinal per-`U` equiv factorization)
theorem cofinalHomSideNonposLayerPontryaginEquiv_factor (i : ℤ) (hi : i ≤ 0)
    (U : OpenNormalSubgroup G) (hAU : IsFixedBy A (U : Subgroup G)) :
    cofinalHomSideNonposLayerPontryaginEquiv A hA fm i hi U hAU
      = (cofinalNonposReductionFactor A i hi U hAU).trans
          ((cofinalNonposRelativeNTFactor A fm i hi U hAU).trans
            (cofinalNonposASideFactor A i hi U)) :=
  rfl

/-! ### The endpoint transitions and the two intermediate change-of-group transitions -/

/-- **Hom-side deflation transition** `Fmap f` on the un-reduced Hom-side Tate
layer, for a morphism `f : V ⟶ W` of the trivializing subsystem (so
`V.obj ≤ W.obj`).  This is the object action of the restricted Hom-side functor
`(trivializingProperty A).ι ⋙ tateProfiniteFiniteDiagramOfFinite …`, as a
`MonoidHom` on the `Multiplicative` layers — the source side of the naturality
square. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, Hom-side deflation transition)
noncomputable def cofinalNonposHomTransition (i : ℤ) (hi : i ≤ 0)
    {V W : (trivializingProperty A).FullSubcategory} (f : V ⟶ W) :
    Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom A).obj C) (V.obj : Subgroup G))) →*
      Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom A).obj C) (W.obj : Subgroup G))) :=
  ((tateProfiniteDiagram ((Rep.ihom A).obj C) i hi).map
      ((trivializingProperty A).ι.map f)).hom.toAddMonoidHom.toMultiplicative

/-- **A-side deflation-dual transition** `Gmap f` on the A-side Pontryagin-dual
layer, for a morphism `f : V ⟶ W` of the trivializing subsystem.  This is the
object action of the restricted A-side functor
`(trivializingProperty A).ι ⋙ aSideLayerDualFunctor A (2 - i).toNat`, as a
`MonoidHom` — the target side of the naturality square. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, A-side deflation-dual transition)
noncomputable def cofinalNonposATransition (i : ℤ) (hi : i ≤ 0)
    {V W : (trivializingProperty A).FullSubcategory} (f : V ⟶ W) :
    haveI := neZero_twoSubToNat hi
    PontryaginDual (Multiplicative ↥((finiteLayerSystem A (2 - i).toNat).obj (op V.obj))) →*
      PontryaginDual (Multiplicative ↥((finiteLayerSystem A (2 - i).toNat).obj (op W.obj))) :=
  haveI := neZero_twoSubToNat hi
  (PontryaginDual.map (layerHomToMulCont
      ((finiteLayerSystem A (2 - i).toNat).map ((trivializingProperty A).ι.map f).op))).toMonoidHom

/-- **First intermediate transition `tau1 f`** between the `f1`-targets at `V` and
`W`, for a morphism `f : V ⟶ W` of the trivializing subsystem: the Hom-side
deflation transition `cofinalNonposHomTransition` conjugated through the reduction
factor `f1`.  This is the `i ≤ 0` cofinal analogue of the pos "reduced Hom
transition" `homSidePosLayerReducedHomTransition`.  Because `f1` is an isomorphism
on the trivializing subsystem, the `f1`-factor naturality is immediate; the genuine
Nakayama–Tate content sits in the `f2`-factor square relating `tau1` to `tau2`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, first intermediate transition tau1)
noncomputable def cofinalNonposReducedHomTransition (i : ℤ) (hi : i ≤ 0)
    {V W : (trivializingProperty A).FullSubcategory} (f : V ⟶ W) :
    letI : (V.obj : Subgroup G).Normal := V.obj.isNormal'
    letI : (W.obj : Subgroup G).Normal := W.obj.isNormal'
    letI : ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))).Normal :=
      Subgroup.Normal.map (V.obj).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))).Normal :=
      Subgroup.Normal.map (W.obj).isNormal' _ (QuotientGroup.mk'_surjective _)
    Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
          (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (V.obj : Subgroup G))).obj
              (Rep.quotientToInvariants C (V.obj : Subgroup G)))
              ((V.obj : Subgroup G).map
                (QuotientGroup.mk' (V.obj : Subgroup G))))) →*
      Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
          (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (W.obj : Subgroup G))).obj
              (Rep.quotientToInvariants C (W.obj : Subgroup G)))
              ((W.obj : Subgroup G).map
                (QuotientGroup.mk' (W.obj : Subgroup G))))) :=
  (cofinalNonposReductionFactor A i hi W.obj W.property).toMonoidHom.comp
    ((cofinalNonposHomTransition A i hi f).comp
      (cofinalNonposReductionFactor A i hi V.obj V.property).symm.toMonoidHom)

/-- **Second intermediate transition `tau2 f`** between the `f2`-targets at `V` and
`W`, for a morphism `f : V ⟶ W` of the trivializing subsystem: the A-side
deflation-dual transition `cofinalNonposATransition` conjugated through the A-side
dualization factor `f3`.  This is the `i ≤ 0` cofinal analogue of the pos "reduced
A transition" `homSidePosLayerReducedATransition` — defined by transport through
`f3`, so that the `f3`-factor naturality is immediate. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, second intermediate transition tau2)
noncomputable def cofinalNonposReducedATransition (i : ℤ) (hi : i ≤ 0)
    {V W : (trivializingProperty A).FullSubcategory} (f : V ⟶ W) :
    letI : (V.obj : Subgroup G).Normal := V.obj.isNormal'
    letI : (W.obj : Subgroup G).Normal := W.obj.isNormal'
    letI : ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))).Normal :=
      Subgroup.Normal.map (V.obj).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))).Normal :=
      Subgroup.Normal.map (W.obj).isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI := neZero_twoSubToNat hi
    PontryaginDual (Multiplicative
          ↥((_root_.tateCohomologyFunctor (2 - i)).obj
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (V.obj : Subgroup G))
              ((V.obj : Subgroup G).map
                (QuotientGroup.mk' (V.obj : Subgroup G)))))) →*
      PontryaginDual (Multiplicative
          ↥((_root_.tateCohomologyFunctor (2 - i)).obj
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
              ((W.obj : Subgroup G).map
                (QuotientGroup.mk' (W.obj : Subgroup G)))))) :=
  haveI := neZero_twoSubToNat hi
  (cofinalNonposASideFactor A i hi W.obj).symm.toMonoidHom.comp
    ((cofinalNonposATransition A i hi f).comp
      (cofinalNonposASideFactor A i hi V.obj).toMonoidHom)

/-! ### The three per-factor naturality lemmas (statements; proofs deferred) -/

/-- **`f1`-factor naturality** (reduction factor).  For a morphism `f : V ⟶ W` of
the trivializing subsystem, the reduction factor `f1` intertwines the Hom-side
deflation transition `Fmap f` (`cofinalNonposHomTransition`) with the first
intermediate transition `tau1 f` (`cofinalNonposReducedHomTransition`):
`f1_W ∘ Fmap f = tau1 f ∘ f1_V`.  On the trivializing subsystem `f1` is an
isomorphism, so this is the tautological iso-conjugation square.  Proof deferred. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, cofinal reduction-factor naturality)
theorem cofinalNonposReductionFactor_naturality (i : ℤ) (hi : i ≤ 0)
    {V W : (trivializingProperty A).FullSubcategory} (f : V ⟶ W)
    (x : Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom A).obj C) (V.obj : Subgroup G)))) :
    cofinalNonposReductionFactor A i hi W.obj W.property
        (cofinalNonposHomTransition A i hi f x)
      = cofinalNonposReducedHomTransition A i hi f
          (cofinalNonposReductionFactor A i hi V.obj V.property x) := by
  -- `tau1 f` is defined as `f1_W ∘ Fmap f ∘ f1_V.symm`; applying it to `f1_V x`
  -- cancels `f1_V.symm (f1_V x) = x` via `MulEquiv.symm_apply_apply`, leaving
  -- `f1_W (Fmap f x)`, which is exactly the LHS.  On the trivializing subsystem
  -- `f1` is an isomorphism, so this factor carries no change-of-group content.
  simp only [cofinalNonposReducedHomTransition, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]

/- **`f2`-factor naturality** (relative Nakayama–Tate factor — the content) is
stated and proved in the downstream module
`CofinalLayerHomTNNonposRelativeNTNatural.lean` as
`cofinalNonposRelativeNTFactor_naturality` (deliverable
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3`), which must live *below* the genuine
clause modules it consumes, so it cannot be stated here without an import cycle. -/

/-- **`f3`-factor naturality** (A-side dualization factor).  For a morphism
`f : V ⟶ W` of the trivializing subsystem, the A-side dualization factor `f3`
intertwines the second intermediate transition `tau2 f`
(`cofinalNonposReducedATransition`) with the A-side deflation-dual transition
`Gmap f` (`cofinalNonposATransition`): `f3_W ∘ tau2 f = Gmap f ∘ f3_V`.  Since
`tau2 f` is defined by transport through `f3`, this is the tautological
iso-conjugation square, closed by `MulEquiv.apply_symm_apply`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, cofinal A-side-factor naturality)
theorem cofinalNonposASideFactor_naturality (i : ℤ) (hi : i ≤ 0)
    {V W : (trivializingProperty A).FullSubcategory} (f : V ⟶ W)
    (x : Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom A).obj C) (V.obj : Subgroup G)))) :
    -- stated on `z := f2_V (f1_V x)`; since `f2_V ∘ f1_V` is a bijection this
    -- quantifies all `z`, and it is exactly the form the assembly `-5` chains.
    cofinalNonposASideFactor A i hi W.obj
        (cofinalNonposReducedATransition A i hi f
          (cofinalNonposRelativeNTFactor A fm i hi V.obj V.property
            (cofinalNonposReductionFactor A i hi V.obj V.property x)))
      = cofinalNonposATransition A i hi f
          (cofinalNonposASideFactor A i hi V.obj
            (cofinalNonposRelativeNTFactor A fm i hi V.obj V.property
              (cofinalNonposReductionFactor A i hi V.obj V.property x))) := by
  -- `tau2 f` is defined as `f3_W.symm ∘ Gmap f ∘ f3_V`, so applying `f3_W` collapses
  -- via `MulEquiv.apply_symm_apply`; the factor carries no change-of-group content.
  simp only [cofinalNonposReducedATransition, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]

/-! ### Deliverable 3 of `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-1-1`:
the underlying-morphism reconciliation lemma

The first (structural) clause of the `f2`-factor square (`-3-1`) needs to identify
the reduced Hom-side deflation `cofinalNonposReducedHomTransition` (`tau1`, the
`tateProfiniteDiagram` deflation through the reduction factor `f1`) with the
abstract Tate Hom deflation `finiteHeartHomDeflationMul` over the reduced quotient
surjection `q̄ : Q_V ↠ Q_W`, after commuting the trivial-action coefficient iso `eL`
(`cofinalLayerCoeffEquiv`, the `homFixedRepIso` transport `Hom(A,C)^N ≅ Hom(A^N,C^N)`)
and the coefficient transport iso `T_V` (`cofinalNonposCoeffTransportTate`).  Both
sides are the honest Tate deflation over the quotient-of-quotient `Q_V ↠ Q_W`, so
the two `deflation ≫ tateCohomologyIsoOfCompatiblePair` presentations coincide.

This is the honest reconciliation content the prerequisite task carries; `-3-1`
consumes it directly. -/

/-- **The `eL` coefficient iso of a trivializing layer** `U` (deliverable-2 bridge
`homFixedRepIso`, packaged for the cofinal nonpos clause).  A direct instance of
`cofinalLayerCoeffEquiv` over `Γ = G ⧸ U.obj` with `N = N_U = U.obj.map (mk' U.obj)`
(trivial), at coefficients `A^U`, `C^U`.  Its *inferred* return type is
`Ĥⁱ(Q_U, Hom(A^U,C^U)^{N_U}) ≃* Ĥⁱ(Q_U, Hom((A^U)^{N_U},(C^U)^{N_U}))` over `Q_U`;
the ascription is intentionally omitted so the `Fintype`/`DecidableEq (Q_U)`
instances chosen in the body are carried by the type (ELABORATION.md technique 4). -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, cofinal trivial-action coeff iso eL)
noncomputable def cofinalNonposEL (i : ℤ)
    (U : (trivializingProperty A).FullSubcategory) :
    letI : (U.obj : Subgroup G).Normal := U.obj.isNormal'
    letI : ((U.obj : Subgroup G).map (QuotientGroup.mk' (U.obj : Subgroup G))).Normal :=
      Subgroup.Normal.map U.obj.isNormal' _ (QuotientGroup.mk'_surjective _)
    Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (U.obj : Subgroup G))).obj
            (Rep.quotientToInvariants C (U.obj : Subgroup G)))
            ((U.obj : Subgroup G).map (QuotientGroup.mk' (U.obj : Subgroup G))))) ≃*
      Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        ((Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.obj : Subgroup G))
              ((U.obj : Subgroup G).map (QuotientGroup.mk' (U.obj : Subgroup G))))).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U.obj : Subgroup G))
            ((U.obj : Subgroup G).map (QuotientGroup.mk' (U.obj : Subgroup G)))))) := by
  classical
  letI : (U.obj : Subgroup G).Normal := U.obj.isNormal'
  haveI : Finite (G ⧸ (U.obj : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U.obj : Subgroup G) U.obj.isOpen
  letI : Fintype (G ⧸ (U.obj : Subgroup G)) := Fintype.ofFinite _
  haveI hN : ((U.obj : Subgroup G).map (QuotientGroup.mk' (U.obj : Subgroup G))).Normal :=
    Subgroup.Normal.map U.obj.isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : Fintype ((G ⧸ (U.obj : Subgroup G)) ⧸
      ((U.obj : Subgroup G).map (QuotientGroup.mk' (U.obj : Subgroup G)))) :=
    Fintype.ofFinite _
  letI : DecidableEq ((G ⧸ (U.obj : Subgroup G)) ⧸
      ((U.obj : Subgroup G).map (QuotientGroup.mk' (U.obj : Subgroup G)))) :=
    Classical.decEq _
  haveI hAnoeth : @IsNoetherian ℤ ↑A _ _ A.hV2 := by
    convert isNoetherian_of_isNoetherianRing_of_finite ℤ ↑A using 2 <;>
      try (first | rfl | exact Subsingleton.elim _ _)
  have hFG := hAnoeth.noetherian
    (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
      (A.ρ.comp (U.obj : Subgroup G).subtype))
  haveI hfinA : Module.Finite ℤ (Rep.quotientToInvariants A (U.obj : Subgroup G)) := by
    convert (@Module.Finite.iff_fg ℤ ↑A _ _ A.hV2
      (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
        (A.ρ.comp (U.obj : Subgroup G).subtype))).mpr hFG using 2 <;>
      try (first | rfl | exact Subsingleton.elim _ _)
  -- `isTorsionFree_int_iff_isAddTorsionFree` and Mathlib's `IsAddTorsionFree → IsTorsionFree ℤ` instance are
  -- over `AddCommGroup.toIntModule`; the hypotheses are over `A.hV2` (the default since Mathlib #44219).
  haveI hATF : IsAddTorsionFree ↑A :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.mp
      (by convert (inferInstance : Module.IsTorsionFree ℤ A) using 2 <;> exact Subsingleton.elim _ _)
  haveI hTFA : Module.IsTorsionFree ℤ ↑A :=
    ⟨fun r hr x y h => zsmul_right_injective (by simpa [isRegular_iff_ne_zero] using hr)
      (by simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h)⟩
  -- the invariants submodule inherits torsion-freeness (scalar action computed in `A`)
  haveI hTF : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A (U.obj : Subgroup G)) :=
    ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
      have h' := congrArg Subtype.val h
      simp at h'
      simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
  -- f.g. + torsion-free over the PID `ℤ` ⇒ free
  haveI hfreeA : Module.Free ℤ (Rep.quotientToInvariants A (U.obj : Subgroup G)) := Module.free_of_finite_type_torsion_free'
  have htriv : ∀ (u : ↥((U.obj : Subgroup G).map (QuotientGroup.mk' (U.obj : Subgroup G))))
      (a : Rep.quotientToInvariants A (U.obj : Subgroup G)),
      (Rep.quotientToInvariants A (U.obj : Subgroup G)).ρ (u : G ⧸ (U.obj : Subgroup G)) a = a := by
    rintro u a
    have hu1 : (u : G ⧸ (U.obj : Subgroup G)) = 1 := by
      obtain ⟨g, hg, hgu⟩ := u.2
      rw [← hgu]
      exact (QuotientGroup.eq_one_iff g).mpr hg
    rw [hu1]; simp
  exact cofinalLayerCoeffEquiv
    ((U.obj : Subgroup G).map (QuotientGroup.mk' (U.obj : Subgroup G)))
    (Rep.quotientToInvariants A (U.obj : Subgroup G)) (Rep.quotientToInvariants C (U.obj : Subgroup G)) htriv i

/-- **Deliverable 3: the underlying-morphism reconciliation lemma**
(`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-1-1`).

For a morphism `f : V ⟶ W` of the trivializing subsystem (so `hVW : V.obj ≤ W.obj`,
both trivialising `A`) with `C` fixed by `W.obj` (`hfixC`, the trivial-action
hypothesis of the C-side coefficient reconciliation, cf. the pos analogue
`coeffTransportMulEquiv`), the trivial-action coefficient iso `eL`
(`cofinalNonposEL`) intertwines the reduced Hom-side deflation transition `tau1 f`
(`cofinalNonposReducedHomTransition`, the `tateProfiniteDiagram` deflation through
the reduction factor `f1`) with the abstract Tate Hom deflation
`finiteHeartHomDeflationMul` over the reduced quotient surjection
`q̄ = cofinalNonposReducedQuot W.obj V.obj hVW : Q_V ↠ Q_W`, transported through the
coefficient transport iso `T_V` (`cofinalNonposCoeffTransportTate`):

  `eL_W (tau1 f x) = finiteHeartHomDeflationMul … q̄ hq̄ … (T_V (eL_V x))`.

Both sides are the honest Tate deflation over the quotient-of-quotient `Q_V ↠ Q_W`,
so the two `deflation ≫ tateCohomologyIsoOfCompatiblePair` presentations coincide
(`tateProfiniteDiagram`'s `(QuotientGroup.quotientQuotientEquivQuotient).symm`/`infTransCoeffIso` presentation vs
`finiteHeartHomDeflation`'s `kerQuotEquiv q̄ hq̄`/`resFixedTrivIso` presentation).
The coefficient clause `-3-1` consumes this directly. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0) ; tn:nakayama-tate (dual form)
-- foundations:inf-res (Prop. 1.29) — reduced Hom deflation = abstract Tate deflation over q̄
theorem cofinalNonposReducedHomTransition_eq_finiteHeartHomDeflationMul (i : ℤ) (hi : i ≤ 0)
    {V W : (trivializingProperty A).FullSubcategory} (f : V ⟶ W)
    (hVW : (V.obj : Subgroup G) ≤ (W.obj : Subgroup G))
    (hfixC : CFT.ProfiniteCohomology.IsFixedBy C (W.obj : Subgroup G))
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
      = finiteHeartHomDeflationMul
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (W.obj : Subgroup G))
            ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))))
          (cofinalNonposReducedQuot W.obj V.obj hVW)
          (cofinalNonposReducedQuot_surjective W.obj V.obj hVW)
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
            ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) i hi
          (AddEquiv.toMultiplicative
            (cofinalNonposCoeffTransportTate A C i V.obj W.obj hVW W.property
              hfixC).toLinearEquiv.toAddEquiv
            (cofinalNonposEL A i V x)) := by
  -- Consume the morphism-level primal match (child
  -- `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-1-1-1`), applied to the `eL_V`-image
  -- of `x`, mirroring the pos parent `cofinalHomSidePosLayerResidualASideMatch`.
  have key := cofinalNonposHomSideLayerResidualPrimalMatch A C i hi W.obj V.obj hVW
    W.property hfixC
  have happ := congrArg
    (fun m => (ModuleCat.Hom.hom m) (Multiplicative.toAdd (cofinalNonposEL A i V x))) key
  refine Multiplicative.toAdd.injective ?_
  simp only [cofinalNonposEL, cofinalLayerCoeffEquiv_eq_mapIso,
    cofinalNonposReducedHomTransition, cofinalNonposReductionFactor,
    cofinalNonposHomTransition, cofinalNonposCoeffTransportTate,
    finiteHeartHomDeflationMul, residualNonposHomCoeffRecon] at happ ⊢
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    AddEquiv.toMultiplicative_apply_apply, AddEquiv.toMultiplicative_apply_symm_apply,
    AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.toMultiplicative_apply_apply,
    AddMonoidHom.coe_coe, AddEquiv.coe_mk, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
    LinearEquiv.invFun_eq_symm, Equiv.coe_fn_mk, toAdd_ofAdd, LinearEquiv.coe_toAddEquiv,
    LinearEquiv.coe_addEquiv_apply, LinearMap.toAddMonoidHom_coe,
    CategoryTheory.Iso.toLinearMap_toLinearEquiv, CategoryTheory.Iso.toLinearEquiv_apply,
    CategoryTheory.Iso.toLinearEquiv_symm, Functor.mapIso_hom, Iso.trans_hom,
    Iso.symm_hom, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.inv_hom_apply, ModuleCat.hom_inv_apply] at happ ⊢
  convert happ using 2 <;> rfl

end CFT.ClassFormations
