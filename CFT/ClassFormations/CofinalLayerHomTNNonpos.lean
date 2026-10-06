/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.CofinalLayerHomTNPos
import CFT.ClassFormations.LayerHomTNNatural

/-!
# Per-`U` **cofinal** nonpositive-degree layer Nakayama–Tate `MulEquiv` (Pontryagin form, `i ≤ 0`)

This module is the `i ≤ 0` mirror of `cofinalHomSidePosLayerPontryaginEquiv`
(`CFT/ClassFormations/CofinalLayerHomTNPos.lean`).  It supplies the **corrected**
per-`U` nonpositive-degree layer duality of `cf:nakayama-tate-profinite`
(blueprint.tex `\label{cf:nakayama-tate-profinite}`), restricted to the **cofinal
trivializing subsystem** of open normal `U` with `A^U = A`
(`hAU : IsFixedBy A (U : Subgroup G)`).  It is the drop-in replacement for the
per-`U` component underlying the `i ≤ 0` assembly (formerly the now-removed
refuted all-`U` `layerNakayamaTateIsoComponent` / `layerNakayamaTateNatIso`,
`CFT/ClassFormations/LayerHomTNNatural.lean`) that
*does not* consume the refuted all-`N` `relativeHomFixedLayerPontryaginEquiv`: on
the trivializing subsystem the reduction subgroup can be taken to be `W = U`
itself, so the induced normal subgroup `N = U.map (mk' U) = ⊥` acts **trivially**
on `A^U`, and the relative Nakayama–Tate factor becomes a *direct instance* of the
landed cofinal building block `cofinalLayerNakayamaTatePontryaginEquiv` over
`Γ = G ⧸ U`.

## Route (three factors, mirror of `cofinalHomSidePosLayerPontryaginEquiv` at `i ≤ 0`)

For `U : OpenNormalSubgroup G` with `hAU : A^U = A` and `i ≤ 0`, the group
isomorphism
```
Multiplicative Ĥⁱ(G/U, Hom(A,C)^U) ≃* PontryaginDual (Multiplicative H^{2-i}(G/U, A^U))
```
is assembled from:

* **Reduction factor** (`homLayerCoeffReductionCohomologyIso A C U U hAU (le_refl _) i`):
  identifies `Ĥⁱ(G/U, Hom(A,C)^U) ≅ Ĥⁱ((G/U)/N, Hom(A^U, C^U)^N)` with
  `N = U.map (mk' U)`.  Here the Hom-side layer is *already* a Tate layer
  (`tateProfiniteDiagram`) so — unlike the positive-degree sibling — no
  `Ĥⁱ ↔ Hⁱ` conversion is threaded on the Hom side.
* **Cofinal relative NT factor** (`cofinalLayerNakayamaTatePontryaginEquiv` over
  `Γ = G ⧸ U`, `N` acting trivially since every element of `N` is the trivial
  coset): `Ĥⁱ(Γ/N, Hom(A^U,C^U)^N) ≃* PD(Ĥ^{2-i}(Γ/N, (A^U)^N))`.  **No** consumption
  of the false all-`N` `relativeHomFixedLayerPontryaginEquiv`.
* **A-side dualization factor** (`infTransEquiv`/`infTransCoeffIso` at `H = F = U`,
  Noether-III collapsing to the identity, followed here by the *positive-degree*
  `Ĥ^{2-i} ↔ H^{2-i}` comparison since `2 - i ≥ 2 ≥ 1`, dualized by
  `pontryaginDualLayerCongr`): `PD(Ĥ^{2-i}(Γ/N, (A^U)^N)) ≃* PD(H^{2-i}(G/U, A^U))`.

The output type matches the underlying carriers of the `i ≤ 0` assembly functors
`tateProfiniteFiniteDiagramOfFinite ((Rep.ihom A).obj C) i hi …` (Hom side) and
`aSideLayerDualFunctor A (2 - i).toNat` (A side), so the re-index
(`class-formations-8-1-1-1-2-1-3-1-2-2`(b)) can drop it in on the cofinal subsystem.

CONSTRAINTS.  Cycle-safe (`ClassFormations`-local, no `CFT/Duality/` import).  Carries
`[Module.Finite ℤ A]`, `[Module.Free ℤ A]`.  No new axioms.
-/

open CategoryTheory CategoryTheory.Limits Rep Opposite CFT.ProfiniteCohomology

namespace CFT.ClassFormations

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] {C : Rep ℤ G}

-- `hA` is kept for `port-source`'s signature (rule 5); the construction does not use it.
set_option linter.unusedVariables false in
/-- **Per-`U` cofinal nonpositive-degree layer Nakayama–Tate `MulEquiv` (Pontryagin
form, `i ≤ 0`).**  For `U : OpenNormalSubgroup G` with `hAU : A^U = A` on the
cofinal trivializing subsystem, the group isomorphism
`Multiplicative Ĥⁱ(G/U, Hom(A,C)^U) ≃* PontryaginDual (Multiplicative H^{2-i}(G/U, A^U))`,
of the same shape as the underlying carriers of the `i ≤ 0` assembly functors
(`tateProfiniteFiniteDiagramOfFinite ((Rep.ihom A).obj C) i hi …` on the Hom side,
`aSideLayerDualFunctor A (2 - i).toNat` on the A side), so that the assembly
re-index (`class-formations-8-1-1-1-2-1-3-1-2-2`) can drop it in on the cofinal
subsystem.

Unlike the refuted all-`N` route, here the reduction group is `W = U` itself, so
the induced `N = U.map (mk' U)` acts trivially on `A^U` and the relative factor is
a *direct instance* of `cofinalLayerNakayamaTatePontryaginEquiv`. -/
-- blueprint.tex cf:nakayama-tate-profinite (per-`U` cofinal layer NT MulEquiv, `i ≤ 0`)
noncomputable def cofinalHomSideNonposLayerPontryaginEquiv (hA : IsDiscrete A)
    (fm : FormationModule C) (i : ℤ) (hi : i ≤ 0) (U : OpenNormalSubgroup G)
    (hAU : IsFixedBy A (U : Subgroup G)) :
    Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G)))
      ≃* PontryaginDual (Multiplicative
        ↥((finiteLayerSystem A (2 - i).toNat).obj (op U))) := by
  classical
  haveI := neZero_twoSubToNat hi
  have hdeg2 : (((2 - i).toNat : ℤ)) = 2 - i := Int.toNat_of_nonneg (by omega)
  letI : (U : Subgroup G).Normal := (U).isNormal'
  -- Instances at the finite quotient `Γ = G ⧸ U`.
  haveI : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) (U).isOpen
  letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  haveI : DiscreteTopology (G ⧸ (U : Subgroup G)) :=
    QuotientGroup.discreteTopology (U).toOpenSubgroup.isOpen
  letI : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
  -- Finiteness/freeness of `A^{U}` as a `ℤ`-module.
  haveI hAnoeth : @IsNoetherian ℤ ↑A _ _ A.hV2 := by
    convert isNoetherian_of_isNoetherianRing_of_finite ℤ ↑A using 2
  have hFG := hAnoeth.noetherian
    (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
      (A.ρ.comp (U : Subgroup G).subtype))
  haveI hfinA : Module.Finite ℤ (Rep.quotientToInvariants A (U : Subgroup G)) := by
    convert (@Module.Finite.iff_fg ℤ ↑A _ _ A.hV2
      (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
        (A.ρ.comp (U : Subgroup G).subtype))).mpr hFG using 2
    exact Subsingleton.elim _ _
  -- `isTorsionFree_int_iff_isAddTorsionFree` and Mathlib's `IsAddTorsionFree → IsTorsionFree ℤ`
  -- instance are over `AddCommGroup.toIntModule`; the hypotheses are over `A.hV2` (the default
  -- since Mathlib #44219).
  haveI hATF : IsAddTorsionFree ↑A :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.mp
      (by convert (inferInstance : Module.IsTorsionFree ℤ A) using 2; exact Subsingleton.elim _ _)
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
  haveI hfreeA : Module.Free ℤ (Rep.quotientToInvariants A (U : Subgroup G)) :=
    Module.free_of_finite_type_torsion_free'
  haveI hN : ((U : Subgroup G).map
      (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  -- The fixed coefficient `C^U` is a class module for the finite group `G ⧸ U`.
  have hD : CFT.TateNakayama.IsClassModule (Rep.quotientToInvariants C (U : Subgroup G)) :=
    isClassModule_of_formationModule (formationModule_fixed (U : Subgroup G) fm)
  -- `N = U.map (mk' U)` acts trivially on `A^U`: every element of `N`
  -- is the trivial coset (`= 1` in `G ⧸ U`).
  have htriv : ∀ (u : ↥((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
      (a : Rep.quotientToInvariants A (U : Subgroup G)),
      (Rep.quotientToInvariants A (U : Subgroup G)).ρ (u : G ⧸ (U : Subgroup G)) a = a := by
    rintro u a
    have hu1 : (u : G ⧸ (U : Subgroup G)) = 1 := by
      obtain ⟨g, hg, hgu⟩ := u.2
      rw [← hgu]
      exact (QuotientGroup.eq_one_iff g).mpr hg
    rw [hu1]; simp
  -- **Factor 1: coefficient/degree reduction** at `W = U` (Tate-degree, no `Ĥ↔H`).
  let f1 : Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
          (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G)))
        ≃* Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
          (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
              (Rep.quotientToInvariants C (U : Subgroup G)))
              ((U : Subgroup G).map
                (QuotientGroup.mk' (U : Subgroup G))))) :=
    AddEquiv.toMultiplicative
      (homLayerCoeffReductionCohomologyIso A C U U hAU (le_refl _) i).toLinearEquiv.toAddEquiv
  -- **Factor 2: cofinal relative Nakayama–Tate** (direct instance, trivial `N`-action).
  -- Supply the CANONICAL fundamental cocycle for the residual class module
  -- `(C^U)^N` over `(G/U)/N` (`N = U.map (mk' U) = ⊥`): the transport of the layer
  -- fundamental cocycle `fundamentalCocycleLayer fm U` (STEP 2,
  -- `class-formations-10-1-2-2-1`), so the per-`U` component is canonical.
  let c := cofinalResidualCocycleLayer fm U
  have hcγ := cofinalResidualCocycleLayer_isFundamental (C := C) fm U
  let f2 := cofinalLayerNakayamaTatePontryaginEquiv
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
      (Rep.quotientToInvariants A (U : Subgroup G)) hD c hcγ htriv i
  -- **Factor 3: A-side dualization** (Noether-III at `H = F = U`, then `Ĥ^{2-i} ↔ H^{2-i}`,
  -- dualized).
  let f3 : PontryaginDual (Multiplicative
        ↥((_root_.tateCohomologyFunctor (2 - i)).obj
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
              ((U : Subgroup G).map
                (QuotientGroup.mk' (U : Subgroup G))))))
      ≃* PontryaginDual (Multiplicative
        ↥((finiteLayerSystem A (2 - i).toNat).obj (op U))) := by
    -- Noether-III collapse `Ĥ^{2-i}(Γ/N, (A^U)^N) ≅ Ĥ^{2-i}(G/U, A^U)`.
    let aIso :=
      CFT.Foundations.tateCohomologyIsoOfCompatiblePair
        (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
          (le_refl _)).symm
        (CFT.Foundations.infTransCoeffIso A (U : Subgroup G) (U : Subgroup G)
          (le_refl _)) (2 - i)
    -- `Ĥ^{2-i} ↔ H^{2-i}` comparison on the A side (`2 - i ≥ 1`), with degree relabel.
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
  exact f1.trans (f2.trans f3)

end CFT.ClassFormations
