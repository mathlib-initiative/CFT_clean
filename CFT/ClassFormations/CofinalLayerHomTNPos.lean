/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.LayerHomTNPosPerU
import CFT.ClassFormations.CofinalLayerNakayamaTatePontryagin
import CFT.ClassFormations.HomLayerReducedInflation
import CFT.ClassFormations.ReciprocityInflGamma

/-!
# Per-`U` **cofinal** positive-degree layer Nakayama–Tate `MulEquiv` (Pontryagin form, `i ≥ 2`)

This module supplies the **corrected** per-`U` positive-degree layer duality of
`cf:nakayama-tate-profinite` (blueprint.tex `\label{cf:nakayama-tate-profinite}`),
restricted to the **cofinal trivializing subsystem** of open normal `U` with
`A^U = A` (`hAU : IsFixedBy A (U.unop : Subgroup G)`).  It is the drop-in
replacement for the per-`U` factor `homSidePosLayerPontryaginEquiv`
(`CFT/ClassFormations/LayerHomTNPosPerU.lean`) that *does not* consume the refuted
all-`N` `relativeHomFixedLayerPontryaginEquiv`: on the trivializing subsystem the
reduction subgroup can be taken to be `W = U.unop` itself, so the induced normal
subgroup `N = U.unop.map (mk' U.unop) = ⊥` acts **trivially** on `A^U`, and the
relative Nakayama–Tate factor becomes a *direct instance* of the landed cofinal
building block `cofinalLayerNakayamaTatePontryaginEquiv` over `Γ = G ⧸ U.unop`.

## Route (three factors, mirror of `homSidePosLayerPontryaginEquiv` with `W = U.unop`)

For `U : (OpenNormalSubgroup G)ᵒᵖ` with `hAU : A^U = A` and `2 ≤ i`, the group
isomorphism
```
Multiplicative Hⁱ(G/U, Hom(A,C)^U) ≃* PontryaginDual (Multiplicative Ĥ^{2-i}(G/U, A^U))
```
is assembled from:

* **Reduction factor** (`homLayerCoeffReductionCohomologyIso A C U.unop U.unop hAU
  (le_refl _) i`, plus `Ĥⁱ ↔ Hⁱ` and the degree relabel): identifies
  `Hⁱ(G/U, Hom(A,C)^U) ≅ Ĥⁱ((G/U)/N, Hom(A^U, C^U)^N)` with `N = U.unop.map (mk' U.unop)`.
* **Cofinal relative NT factor** (`cofinalLayerNakayamaTatePontryaginEquiv` over
  `Γ = G ⧸ U.unop`, `N` acting trivially since every element of `N` is the trivial
  coset): `Ĥⁱ(Γ/N, Hom(A^U,C^U)^N) ≃* PD(Ĥ^{2-i}(Γ/N, (A^U)^N))`.  **No** consumption
  of the false all-`N` `relativeHomFixedLayerPontryaginEquiv`.
* **A-side dualization factor** (`infTransEquiv`/`infTransCoeffIso` at `H = F = U.unop`,
  Noether-III collapsing to the identity, dualized by `pontryaginDualLayerCongr`):
  `PD(Ĥ^{2-i}(Γ/N, (A^U)^N)) ≃* PD(Ĥ^{2-i}(G/U, A^U))`.

CONSTRAINTS.  Cycle-safe (`ClassFormations`-local, no `CFT/Duality/` import).  Carries
`[Module.Finite ℤ A]`, `[Module.Free ℤ A]`.  No new axioms.
-/

open CategoryTheory CategoryTheory.Limits Rep Opposite CFT.ProfiniteCohomology

namespace CFT.ClassFormations

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] {C : Rep ℤ G}

/-- **Factor 1 (reduction) of `cofinalHomSidePosLayerPontryaginEquiv`.**  On the
cofinal trivializing subsystem (reduction group `W = U.unop`, `hAU : A^U = A`) this
is the coefficient/degree relabel
`Multiplicative Hⁱ(G/U, Hom(A,C)^U) ≃* Multiplicative Ĥⁱ((G⧸U.unop)⧸N, Hom(A^U,C^U)^N)`
with `N = U.unop.map (mk' U.unop)`.  Extracted verbatim from the inline factor `f1`
of the current def, mirroring the all-`U` `homSidePosLayerReductionEquiv`
(`LayerHomTNPosPerU.lean`) but with `W = U.unop` so no `posLayerRedW` appears. -/
-- blueprint.tex cf:nakayama-tate-profinite (cofinal Hom-side reduction factor, `i ≥ 2`)
noncomputable def cofinalHomSidePosLayerReductionEquiv (i : ℤ) (hi : 2 ≤ i)
    (U : (OpenNormalSubgroup G)ᵒᵖ) (hAU : IsFixedBy A (U.unop : Subgroup G)) :
    Multiplicative ↥((finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).obj U)
      ≃* Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
          (Rep.quotientToInvariants
              ((Rep.ihom (Rep.quotientToInvariants A (U.unop : Subgroup G))).obj
                (Rep.quotientToInvariants C (U.unop : Subgroup G)))
              ((U.unop : Subgroup G).map
                (QuotientGroup.mk' (U.unop : Subgroup G))))) := by
  classical
  haveI : NeZero i.toNat := ⟨by omega⟩
  have hdeg : ((i.toNat : ℤ)) = i := Int.toNat_of_nonneg (by omega)
  letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
  let hom1 := (CFT.Foundations.tateCohomologyIsoGroupCohomology
    (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U.unop : Subgroup G)) i.toNat).symm
  let homcast :
      tateCohomology
          (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U.unop : Subgroup G)) ((i.toNat : ℤ))
        ≅ tateCohomology
          (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U.unop : Subgroup G)) i :=
    eqToIso (by rw [hdeg])
  let homred := homLayerCoeffReductionCohomologyIso A C U.unop U.unop hAU (le_refl _) i
  exact AddEquiv.toMultiplicative (hom1 ≪≫ homcast ≪≫ homred).toLinearEquiv.toAddEquiv

/-- **The CANONICAL residual layer fundamental cocycle** (`class-formations-10-1-2-2-1`
STEP 2).  For `U : OpenNormalSubgroup G` with `fm : FormationModule C`, the layer
fundamental cocycle `fundamentalCocycleLayer fm U : cocycles₂ (C^U)` over `G/U`,
transported down to the residual layer `(C^U)^N` over `(G/U)/N` with
`N = U.map (mk' U)`, via the reciprocity third-isomorphism machinery specialised
to `K = U` (so `reciprocityDelta U U = U.map (mk' U) = N` and
`(C^U).quotientToInvariants N = Rep.quotientToInvariants (C^U) N` definitionally).

This replaces the former arbitrary `Classical.choose`n residual cocycle: its Tate
class is the CANONICAL residual fundamental class (image of `γ_U` under the
inflation-transport), so that the per-`U` component can equal the canonical
`recLayerHom fm U` (STEP B, `class-formations-10-1-2-2`).

Moved here from `CofinalLayerHomTNNonpos.lean` (which imports this module) so that
the positive-degree relative NT factor `cofinalHomSidePosLayerRelativeNTEquiv` can
also instantiate the CANONICAL cocycle — the former positive-degree
`Classical.choose`n `cofinalHomSidePosLayerRelativeNTCocycle` did not match the
canonical residual clause `-3-3-3-3` (`CofinalLayerHomTNPosResidualNTNatural.lean`).
-/
-- blueprint.tex cf:rec / eq:finrec-infl-gamma (canonical residual layer cocycle, N = U/U)
noncomputable def cofinalResidualCocycleLayer (fm : FormationModule C)
    (U : OpenNormalSubgroup G) :
    groupCohomology.cocycles₂
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) :=
  reciprocityCocycleLayer fm U U (𝟙 U)

omit [TotallyDisconnectedSpace G] in
/-- **The canonical residual layer cocycle represents a fundamental class**
(`class-formations-10-1-2-2-1` STEP 2).  Direct instance of
`reciprocityLayer_isFundamental` at `K = U`: the Tate class of
`cofinalResidualCocycleLayer fm U` is a fundamental class of `(C^U)^N`. -/
-- blueprint.tex cf:inv-map (ii) (canonical residual layer cocycle is fundamental)
theorem cofinalResidualCocycleLayer_isFundamental (fm : FormationModule C)
    (U : OpenNormalSubgroup G) :
    CFT.TateNakayama.IsFundamentalClass
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
      (CFT.TateNakayama.tateClassOfCocycle _ (cofinalResidualCocycleLayer fm U)) :=
  reciprocityLayer_isFundamental fm U U (𝟙 U)

/-- **Factor 2 (relative Nakayama–Tate) of `cofinalHomSidePosLayerPontryaginEquiv`.**
On the cofinal trivializing subsystem the induced normal subgroup
`N = U.unop.map (mk' U.unop)` acts **trivially** on `A^U`, so the relative factor is
a *direct instance* of the landed cofinal building block
`cofinalLayerNakayamaTatePontryaginEquiv` over the finite quotient `Γ = G ⧸ U.unop`
with `A' = A^U`, `D = C^U` (a class module by `formationModule_fixed`).  It does
**not** consume the refuted all-`N` `relativeHomFixedLayerPontryaginEquiv`.
Extracted verbatim from the inline factor `f2`. -/
-- blueprint.tex cf:nakayama-tate-profinite (cofinal relative NT factor, `i ≥ 2`)
noncomputable def cofinalHomSidePosLayerRelativeNTEquiv (fm : FormationModule C)
    (i : ℤ) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (U.unop : Subgroup G))).obj
            (Rep.quotientToInvariants C (U.unop : Subgroup G)))
            ((U.unop : Subgroup G).map
              (QuotientGroup.mk' (U.unop : Subgroup G)))))
      ≃* PontryaginDual (Multiplicative
        ↥((_root_.tateCohomologyFunctor (2 - i)).obj
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
              ((U.unop : Subgroup G).map
                (QuotientGroup.mk' (U.unop : Subgroup G)))))) := by
  classical
  letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
  haveI : Finite (G ⧸ (U.unop : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U.unop : Subgroup G) (U.unop).isOpen
  letI : Fintype (G ⧸ (U.unop : Subgroup G)) := Fintype.ofFinite _
  haveI : DiscreteTopology (G ⧸ (U.unop : Subgroup G)) :=
    QuotientGroup.discreteTopology (U.unop).toOpenSubgroup.isOpen
  letI : DecidableEq (G ⧸ (U.unop : Subgroup G)) := Classical.decEq _
  haveI hAnoeth : @IsNoetherian ℤ ↑A _ _ A.hV2 := by
    convert isNoetherian_of_isNoetherianRing_of_finite ℤ ↑A using 2
  have hFG := hAnoeth.noetherian
    (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
      (A.ρ.comp (U.unop : Subgroup G).subtype))
  haveI hfinA : Module.Finite ℤ (Rep.quotientToInvariants A (U.unop : Subgroup G)) := by
    convert (@Module.Finite.iff_fg ℤ ↑A _ _ A.hV2
      (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
        (A.ρ.comp (U.unop : Subgroup G).subtype))).mpr hFG using 2
    first | rfl | exact Subsingleton.elim _ _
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
  haveI hTF : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A (U.unop : Subgroup G)) :=
    ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
      have h' := congrArg Subtype.val h
      simp at h'
      simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
  -- f.g. + torsion-free over the PID `ℤ` ⇒ free
  haveI hfreeA : Module.Free ℤ (Rep.quotientToInvariants A (U.unop : Subgroup G)) :=
    Module.free_of_finite_type_torsion_free'
  haveI hN : ((U.unop : Subgroup G).map
      (QuotientGroup.mk' (U.unop : Subgroup G))).Normal :=
    Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
  have hD : CFT.TateNakayama.IsClassModule (Rep.quotientToInvariants C (U.unop : Subgroup G)) :=
    isClassModule_of_formationModule (formationModule_fixed (U.unop : Subgroup G) fm)
  have htriv : ∀ (u : ↥((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))
      (a : Rep.quotientToInvariants A (U.unop : Subgroup G)),
      (Rep.quotientToInvariants A (U.unop : Subgroup G)).ρ
        (u : G ⧸ (U.unop : Subgroup G)) a = a := by
    rintro u a
    have hu1 : (u : G ⧸ (U.unop : Subgroup G)) = 1 := by
      obtain ⟨g, hg, hgu⟩ := u.2
      rw [← hgu]
      exact (QuotientGroup.eq_one_iff g).mpr hg
    rw [hu1]; simp
  -- Use the **CANONICAL** residual fundamental cocycle `cofinalResidualCocycleLayer`
  -- (`= reciprocityCocycleLayer fm U U (𝟙 U)`) and its fundamental-class witness for
  -- the residual class module `(C^U)^N` over `((G⧸U.unop)⧸N)` (`N = U.map (mk' U) = ⊥`),
  -- mirroring the negative-degree sibling `cofinalHomSideNonposLayerPontryaginEquiv`.
  -- This makes the `_apply` factorization expose the CANONICAL cocycle, so the
  -- residual clause `-3-3-3-3` (canonical, inflation-compatible) can `rw` into the
  -- parent equiv's factorization.  The former `Classical.choose`n cocycle was an
  -- arbitrary generator and did not match `-3-3-3-3`.
  exact cofinalLayerNakayamaTatePontryaginEquiv
    ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))
    (Rep.quotientToInvariants A (U.unop : Subgroup G)) hD
    (cofinalResidualCocycleLayer fm U.unop)
    (cofinalResidualCocycleLayer_isFundamental fm U.unop) htriv i

omit [TotallyDisconnectedSpace G] in
open scoped Classical in
/-- **Factorization accessor** for the relative NT factor
(`class-formations-8-1-1-1-2-1-3-1-2-1-1-1-3-1`, DELIVERABLE 3).
`cofinalHomSidePosLayerRelativeNTEquiv` is *definitionally* the direct instance of
the cofinal layer duality `cofinalLayerNakayamaTatePontryaginEquiv` over
`Γ = G ⧸ U.unop` with `A' = A^U`, class module `D = C^U`
(`isClassModule_of_formationModule (formationModule_fixed …)`), the **canonical**
residual fundamental cocycle `cofinalResidualCocycleLayer fm U.unop` (with witness
`cofinalResidualCocycleLayer_isFundamental`), and the trivial-`N`-action hypothesis
(`N = U.map (mk' U)`
acting trivially since every element is the trivial coset).  Exposing the equality
lets `-3-2`/`-3-3` name the U-side (and K-side) cocycles and reconcile them across
the inflation.  Proved by `rfl`. -/
-- blueprint.tex cf:nakayama-tate-profinite (cofinal relative NT factorization accessor)
theorem cofinalHomSidePosLayerRelativeNTEquiv_apply (fm : FormationModule C)
    (i : ℤ) (U : (OpenNormalSubgroup G)ᵒᵖ)
    [Module.Finite ℤ (Rep.quotientToInvariants A (U.unop : Subgroup G))]
    [Module.Free ℤ (Rep.quotientToInvariants A (U.unop : Subgroup G))] :
    cofinalHomSidePosLayerRelativeNTEquiv A fm i U
      = cofinalLayerNakayamaTatePontryaginEquiv
          ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))
          (Rep.quotientToInvariants A (U.unop : Subgroup G))
          (isClassModule_of_formationModule
            (formationModule_fixed (U.unop : Subgroup G) fm))
          (cofinalResidualCocycleLayer fm U.unop)
          (cofinalResidualCocycleLayer_isFundamental fm U.unop)
          (fun u a => by
            have hu1 : (u : G ⧸ (U.unop : Subgroup G)) = 1 := by
              obtain ⟨g, hg, hgu⟩ := u.2
              rw [← hgu]
              exact (QuotientGroup.eq_one_iff g).mpr hg
            rw [hu1]; simp) i :=
  rfl

/-- **Factor 3 (A-side dualization) of `cofinalHomSidePosLayerPontryaginEquiv`.**
The Pontryagin dual of the Noether-III reconciliation `(A^U)^N ≅ A^U`
(`infTransEquiv`/`infTransCoeffIso` at `H = F = U.unop`, collapsing to the
identity), dualized via `pontryaginDualLayerCongr`:
`PD(Ĥ^{2-i}((G⧸U.unop)⧸N, (A^U)^N)) ≃* PD(Ĥ^{2-i}(G/U, A^U))`.  Extracted verbatim
from the inline factor `f3`. -/
-- blueprint.tex cf:nakayama-tate-profinite (cofinal A-side dualization factor, `i ≥ 2`)
noncomputable def cofinalHomSidePosLayerASideEquiv (i : ℤ) (hi : 2 ≤ i)
    (U : (OpenNormalSubgroup G)ᵒᵖ) :
    PontryaginDual (Multiplicative
        ↥((_root_.tateCohomologyFunctor (2 - i)).obj
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
              ((U.unop : Subgroup G).map
                (QuotientGroup.mk' (U.unop : Subgroup G))))))
      ≃* PontryaginDual (Multiplicative
        ↥((tateProfiniteDiagram A (2 - i) (by omega)).obj U.unop)) := by
  classical
  letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
  let aIso :=
    CFT.Foundations.tateCohomologyIsoOfCompatiblePair
      (QuotientGroup.quotientQuotientEquivQuotient (U.unop : Subgroup G) (U.unop : Subgroup G)
        (le_refl _)).symm
      (CFT.Foundations.infTransCoeffIso A (U.unop : Subgroup G) (U.unop : Subgroup G)
        (le_refl _)) (2 - i)
  exact pontryaginDualLayerCongr aIso.symm

/-- **Per-`U` cofinal positive-degree layer Nakayama–Tate `MulEquiv` (Pontryagin
form, `i ≥ 2`).**  For `U : (OpenNormalSubgroup G)ᵒᵖ` with `hAU : A^U = A` on the
cofinal trivializing subsystem, the group isomorphism
`Multiplicative Hⁱ(G/U, Hom(A,C)^U) ≃* PontryaginDual (Multiplicative Ĥ^{2-i}(G/U, A^U))`,
of the same type as `homSidePosLayerPontryaginEquiv` so that the assembly re-index
(`class-formations-8-1-1-1-2-1-3-1-2`) can drop it in on the cofinal subsystem.

Unlike `homSidePosLayerPontryaginEquiv`, whose relative NT factor consumes the
**refuted** all-`N` `relativeHomFixedLayerPontryaginEquiv`, here the reduction group
is `W = U.unop` itself, so the induced `N = U.unop.map (mk' U.unop)` acts trivially
on `A^U` and the relative factor is a *direct instance* of
`cofinalLayerNakayamaTatePontryaginEquiv`. -/
-- blueprint.tex cf:nakayama-tate-profinite (per-`U` cofinal layer NT MulEquiv, `i ≥ 2`)
noncomputable def cofinalHomSidePosLayerPontryaginEquiv (hA : IsDiscrete A)
    (fm : FormationModule C) (i : ℤ) (hi : 2 ≤ i) (U : (OpenNormalSubgroup G)ᵒᵖ)
    (hAU : IsFixedBy A (U.unop : Subgroup G)) :
    Multiplicative ↥((finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).obj U)
      ≃* PontryaginDual (Multiplicative
        ↥((tateProfiniteDiagram A (2 - i) (by omega)).obj U.unop)) :=
  have _ := hA
  (cofinalHomSidePosLayerReductionEquiv A i hi U hAU).trans
    ((cofinalHomSidePosLayerRelativeNTEquiv A fm i U).trans
      (cofinalHomSidePosLayerASideEquiv A i hi U))

omit [TotallyDisconnectedSpace G] in
/-- **Computational `_apply` characterization** of the bundled cofinal equiv as the
composition of its three top-level factors `f3 (f2 (f1 x))`.  Proved by `rfl` since
`cofinalHomSidePosLayerPontryaginEquiv` is *defined* as
`f1.trans (f2.trans f3)`.  Downstream naturality
(`class-formations-8-1-1-1-2-1-3-1-2-1-1-1`) rewrites through this to reduce the
composite square to the per-factor squares, mirroring the all-`U`
`homSidePosLayerPontryaginEquiv_apply` (`LayerHomTNPosPerU.lean`). -/
theorem cofinalHomSidePosLayerPontryaginEquiv_apply (hA : IsDiscrete A)
    (fm : FormationModule C) (i : ℤ) (hi : 2 ≤ i) (U : (OpenNormalSubgroup G)ᵒᵖ)
    (hAU : IsFixedBy A (U.unop : Subgroup G))
    (x : Multiplicative ↥((finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).obj U)) :
    cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi U hAU x
      = cofinalHomSidePosLayerASideEquiv A i hi U
          (cofinalHomSidePosLayerRelativeNTEquiv A fm i U
            (cofinalHomSidePosLayerReductionEquiv A i hi U hAU x)) := rfl

/-- **Reduced A-side transition map** across the two cofinal trivializing worlds
`K.unop ≤ U.unop` for a transition `f : U ⟶ K` in `(OpenNormalSubgroup G)ᵒᵖ`.
This is the Pontryagin dual of the reduced **deflation** on the nonpositive-degree
A-side layer (`2 - i ≤ 0`), transported through the A-side factor
`cofinalHomSidePosLayerASideEquiv` at both endpoints (the Noether-III
reconciliation `(A^U)^N ≅ A^U`) with the honest deflation-dual
`PontryaginDual.map (layerHomToMulCont ((tateProfiniteDiagram A (2-i)).map f.unop))`
in the middle.  Mirrors the all-`U` `homSidePosLayerReducedATransition`
(`LayerHomTNPosPerU.lean`) but on the cofinal subsystem the reduction group is
`U.unop` itself, so no `posLayerRedW` appears. -/
-- blueprint.tex cf:nakayama-tate-profinite (cofinal reduced A-side transition, `i ≥ 2`)
noncomputable def cofinalHomSidePosLayerReducedATransition (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K) :
    PontryaginDual (Multiplicative
        ↥((_root_.tateCohomologyFunctor (2 - i)).obj
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
              ((U.unop : Subgroup G).map
                (QuotientGroup.mk' (U.unop : Subgroup G))))))
      →* PontryaginDual (Multiplicative
        ↥((_root_.tateCohomologyFunctor (2 - i)).obj
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (K.unop : Subgroup G))
              ((K.unop : Subgroup G).map
                (QuotientGroup.mk' (K.unop : Subgroup G)))))) :=
  (cofinalHomSidePosLayerASideEquiv A i hi K).symm.toMonoidHom.comp
    (((PontryaginDual.map
          (layerHomToMulCont
            ((tateProfiniteDiagram A (2 - i) (by omega)).map f.unop))).toMonoidHom).comp
      (cofinalHomSidePosLayerASideEquiv A i hi U).toMonoidHom)

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Module.Free ℤ A] in
/-- **Computational unfolding** of `cofinalHomSidePosLayerReducedATransition`:
transport into the honest `U`-layer via `cofinalHomSidePosLayerASideEquiv`, apply
the honest deflation-dual, and transport back via the `K`-side factor's inverse.
Proved by `rfl`.  This is the form the A-side factor naturality lemma rewrites
against, mirroring `homSidePosLayerReducedATransition_apply`. -/
theorem cofinalHomSidePosLayerReducedATransition_apply (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (χ : PontryaginDual (Multiplicative
        ↥((_root_.tateCohomologyFunctor (2 - i)).obj
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
              ((U.unop : Subgroup G).map
                (QuotientGroup.mk' (U.unop : Subgroup G))))))) :
    cofinalHomSidePosLayerReducedATransition A i hi f χ
      = (cofinalHomSidePosLayerASideEquiv A i hi K).symm
          (PontryaginDual.map
            (layerHomToMulCont ((tateProfiniteDiagram A (2 - i) (by omega)).map f.unop))
            (cofinalHomSidePosLayerASideEquiv A i hi U χ)) := rfl

omit [TotallyDisconnectedSpace G] [Module.Free ℤ A] in
/-- **Honest-transition form** of the unfolding: the middle deflation-dual step is
exactly `(aSidePosLayerDualFunctor A (2-i) _).map f` applied, so the A-side factor
naturality lemma can state its square against the honest A-side layer-dual functor.
Mirrors `homSidePosLayerReducedATransition_apply_aSide`. -/
theorem cofinalHomSidePosLayerReducedATransition_apply_aSide (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (χ : PontryaginDual (Multiplicative
        ↥((_root_.tateCohomologyFunctor (2 - i)).obj
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
              ((U.unop : Subgroup G).map
                (QuotientGroup.mk' (U.unop : Subgroup G))))))) :
    cofinalHomSidePosLayerReducedATransition A i hi f χ
      = (cofinalHomSidePosLayerASideEquiv A i hi K).symm
          ((aSidePosLayerDualFunctor A (2 - i) (by omega)).map f
            (cofinalHomSidePosLayerASideEquiv A i hi U χ)) := by
  rw [cofinalHomSidePosLayerReducedATransition_apply, aSidePosLayerDualFunctor_map_apply]

/-- **Reduced Hom-side transition map** across the two cofinal trivializing worlds
`K.unop ≤ U.unop` for a transition `f : U ⟶ K` in `(OpenNormalSubgroup G)ᵒᵖ` with
`hAU : A^U = A`.  This is the reduced (cohomological, `i ≥ 2`) inflation on the
Hom-side Tate layer between the `f1`-targets, packaged as a group homomorphism.
Its content is the honest reduced-target inflation `homLayerReducedInflation`
(a `groupCohomology.map` along the reduced surjection with the honest coefficient
inclusion, transported through `tateCohomologyIsoGroupCohomology`), specialised at
the cofinal reduction groups `W_U = U.unop`, `W_K = K.unop`, repackaged via
`AddMonoidHom.toMultiplicative`.  Mirrors the all-`U`
`homSidePosLayerReducedHomTransition` (`LayerHomTNPosPerUHomTransition.lean`).

`fm : FormationModule C` is carried to match the shared naturality-factor contract;
the honest reduced inflation itself does not consume it (the body names it in a
discarded `have` so the unused-variable linter stays on). -/
-- blueprint.tex cf:nakayama-tate-profinite (cofinal reduced Hom-side transition, `i ≥ 2`)
noncomputable def cofinalHomSidePosLayerReducedHomTransition (fm : FormationModule C)
    (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (hAU : IsFixedBy A (U.unop : Subgroup G)) :
    letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
    letI : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
    letI : ((U.unop : Subgroup G).map
        (QuotientGroup.mk' (U.unop : Subgroup G))).Normal :=
      Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K.unop : Subgroup G).map
        (QuotientGroup.mk' (K.unop : Subgroup G))).Normal :=
      Subgroup.Normal.map (K.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (U.unop : Subgroup G))).obj
            (Rep.quotientToInvariants C (U.unop : Subgroup G)))
          ((U.unop : Subgroup G).map
            (QuotientGroup.mk' (U.unop : Subgroup G))))) →*
      Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (K.unop : Subgroup G))).obj
            (Rep.quotientToInvariants C (K.unop : Subgroup G)))
          ((K.unop : Subgroup G).map
            (QuotientGroup.mk' (K.unop : Subgroup G))))) :=
  have _ := fm
  (homLayerReducedInflation A C U.unop K.unop U.unop K.unop
      (leOfHom f.unop) (leOfHom f.unop) hAU i hi).hom.toAddMonoidHom.toMultiplicative

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Module.Free ℤ A] in
/-- **Computational unfolding / defeq bridge** for
`cofinalHomSidePosLayerReducedHomTransition`: it is the `Multiplicative`
repackaging of the honest reduced-target inflation `homLayerReducedInflation`
specialised at the cofinal reduction groups `U.unop`, `K.unop`.  Proved by `rfl`.
Mirrors `homSidePosLayerReducedHomTransition_eq`. -/
theorem cofinalHomSidePosLayerReducedHomTransition_eq (fm : FormationModule C)
    (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (hAU : IsFixedBy A (U.unop : Subgroup G)) :
    cofinalHomSidePosLayerReducedHomTransition A fm i hi f hAU
      = (homLayerReducedInflation A C U.unop K.unop U.unop K.unop
          (leOfHom f.unop) (leOfHom f.unop) hAU i hi).hom.toAddMonoidHom.toMultiplicative := rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Module.Free ℤ A] in
/-- **Value unfolding** of `cofinalHomSidePosLayerReducedHomTransition` on an
element: apply the underlying reduced-target inflation `homLayerReducedInflation`
inside `Multiplicative.ofAdd`.  Proved by `rfl`.  Mirrors
`homSidePosLayerReducedHomTransition_apply`. -/
theorem cofinalHomSidePosLayerReducedHomTransition_apply (fm : FormationModule C)
    (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (hAU : IsFixedBy A (U.unop : Subgroup G))
    (x : Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (U.unop : Subgroup G))).obj
            (Rep.quotientToInvariants C (U.unop : Subgroup G)))
          ((U.unop : Subgroup G).map
            (QuotientGroup.mk' (U.unop : Subgroup G)))))) :
    cofinalHomSidePosLayerReducedHomTransition A fm i hi f hAU x
      = Multiplicative.ofAdd
          ((homLayerReducedInflation A C U.unop K.unop U.unop K.unop
              (leOfHom f.unop) (leOfHom f.unop) hAU i hi).hom (Multiplicative.toAdd x)) := rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Module.Free ℤ A] in
/-- **Per-transition naturality of the A-side dualization factor**
`cofinalHomSidePosLayerASideEquiv` (`f3`, `i ≥ 2`) on the cofinal trivializing
subsystem.  For a transition `f : U ⟶ K` in `(OpenNormalSubgroup G)ᵒᵖ` (so
`f.unop : K.unop ⟶ U.unop`, `K.unop ≤ U.unop`), the A-side factor intertwines
  * on the **source** (reduced) side, the reduced A-side transition
    `cofinalHomSidePosLayerReducedATransition` across the two cofinal worlds
    (reduction groups `U.unop`, `K.unop`), and
  * on the **target** (honest) side, the Pontryagin dual of the honest A-side
    **deflation** transition of `tateProfiniteDiagram A (2 - i)` along `f.unop`,
    `PontryaginDual.map (layerHomToMulCont ((tateProfiniteDiagram A (2-i)).map f.unop))`.

Since `cofinalHomSidePosLayerReducedATransition` is built via the transported route
through `cofinalHomSidePosLayerASideEquiv` at both endpoints, the square reduces to
`MulEquiv.apply_symm_apply`.  Mirror of the all-`U`
`homSidePosLayerASideEquiv_naturality` (`LayerHomTNPosPerU.lean`).  This is the
A-side leg of the per-factor decomposition assembled in
`class-formations-8-1-1-1-2-1-3-1-2-1-1-1-5`; specialising `f` to
`(trivializingProperty A).ι.op.map g` for a subsystem morphism `g` gives exactly
the honest deflation-dual leg (`layerPontryaginDualFunctor.map`) of
`cofinalPosLayerTransitionNaturality`. -/
-- blueprint.tex cf:nakayama-tate-profinite (cofinal A-side dualization factor naturality, `i ≥ 2`)
theorem cofinalHomSidePosLayerASideEquiv_naturality (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (χ : PontryaginDual (Multiplicative
        ↥((_root_.tateCohomologyFunctor (2 - i)).obj
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
              ((U.unop : Subgroup G).map
                (QuotientGroup.mk' (U.unop : Subgroup G))))))) :
    cofinalHomSidePosLayerASideEquiv A i hi K
        (cofinalHomSidePosLayerReducedATransition A i hi f χ)
      = PontryaginDual.map
          (layerHomToMulCont ((tateProfiniteDiagram A (2 - i) (by omega)).map f.unop))
          (cofinalHomSidePosLayerASideEquiv A i hi U χ) := by
  rw [cofinalHomSidePosLayerReducedATransition_apply, MulEquiv.apply_symm_apply]

omit [TotallyDisconnectedSpace G] [Module.Free ℤ A] in
-- BUMP: A.1 (`respectTransparency.types`): `(tateProfiniteDiagram …).obj U ≡
-- (tateCohomologyFunctor …).obj (Rep.quotientToInvariants …)` seam.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Honest-functor form** of `cofinalHomSidePosLayerASideEquiv_naturality`: the
target deflation-dual is stated as `(aSidePosLayerDualFunctor A (2-i) _).map f`
applied, matching the A-side layer-dual functor of the composite assembly.  Mirror
of the all-`U` `homSidePosLayerASideEquiv_naturality_aSide`. -/
-- blueprint.tex cf:nakayama-tate-profinite (cofinal A-side factor naturality, functor form)
theorem cofinalHomSidePosLayerASideEquiv_naturality_aSide (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (χ : PontryaginDual (Multiplicative
        ↥((_root_.tateCohomologyFunctor (2 - i)).obj
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
              ((U.unop : Subgroup G).map
                (QuotientGroup.mk' (U.unop : Subgroup G))))))) :
    cofinalHomSidePosLayerASideEquiv A i hi K
        (cofinalHomSidePosLayerReducedATransition A i hi f χ)
      = (aSidePosLayerDualFunctor A (2 - i) (by omega)).map f
          (cofinalHomSidePosLayerASideEquiv A i hi U χ) := by
  rw [cofinalHomSidePosLayerReducedATransition_apply_aSide, MulEquiv.apply_symm_apply]

end CFT.ClassFormations
