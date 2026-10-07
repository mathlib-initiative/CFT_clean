/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.TopologicalDual
import CFT.ClassFormations.CofinalLayerHomTNNonpos
import CFT.ClassFormations.FiniteNakayamaTatePontryaginApply
import CFT.Duality.FiniteLayerCupTNAgreementNonpos
import CFT.Duality.FiniteLayerDegOneInvMapBridge
import CFT.ClassFormations.CofinalLayerHomTNNonposApply
import CFT.Duality.FiniteLayerPairingResidualCollapseNonpos

/-!
# Finite-layer pairing reconciliation at each `U` (nonpos range `i ≤ 0`)

Deliverable of `dual-4-3-1-3-1-3` (final child of `dual-4-3-1-3-1`, the
finite-layer pairing reconciliation crux, blueprint
`\label{cf:nakayama-tate-profinite}`, case `i ≤ 0`).

This module lives in `CFT/Duality/` (so it may import both the topological
duality tree `CFT/Duality/TopologicalPairing.lean` /
`CFT/Duality/TopologicalDual.lean` and the class-formations Nakayama–Tate tree
`CFT/ClassFormations/CofinalLayerHomTNNonpos.lean`; the reconciliation must be a
`Duality`-local module because `ClassFormations` may not import `Duality`).

## The two finite-layer pairings

At each open normal `U` in the cofinal trivializing system (`hAU : A^U = A`)
there are two independent constructions of the finite Tate–Nakayama duality
pairing on layer `U`:

* the **theta side** `finiteLayerDualityPairing A C fmC i hi U`
  (`CFT/Duality/TopologicalPairing.lean`): the bi-additive map
  `(z, yU) ↦ inv_{G/U}(z ∪ yU)`, with `z ∪ yU` the finite-layer evaluation cup
  `profiniteLayerCup (homRep A C) A C (evalPairing A C) i (2-i) U` and
  `inv_{G/U} = invLayer C fmC U` the class-formation invariant map, valued in
  `QModZ = ℚ ⧸ zmultiples 1`;
* the **NT side** `cofinalHomSideNonposLayerPontryaginEquiv A hA fmC i hi U hAU`
  (`CFT/ClassFormations/CofinalLayerHomTNNonpos.lean`): the `MulEquiv`
  `Multiplicative Ĥⁱ(G/U, Hom(A,C)^U) ≃* PontryaginDual (Multiplicative
  H^{2-i}(G/U, A^U))`, whose induced character `(z, yU) ↦ ⟨NT z⟩(yU)` is
  `Circle`-valued.

## The reconciliation (`finiteLayerDualityPairing_eq_cofinalHomSideNonpos`)

The two pairings coincide after the standard codomain reading `QModZ ↪ Circle`
(`qCircleHom`, blueprint `foundations:H-2-ab`): for every layer class `z` and
`yU`,
```
(cofinalHomSideNonposLayerPontryaginEquiv A hA fmC i hi U hAU (ofAdd z)) (ofAdd yU)
  = qCircleHom (ofAdd (finiteLayerDualityPairing A C fmC i hi U z yU)).
```
The domain coordinates match definitionally: `homRep A C` is reducibly
`(Rep.ihom A).obj C`, so the theta-side Hom-layer
`tateCohomology (Rep.quotientToInvariants (homRep A C) U) i` is the NT-side domain
`(tateCohomologyFunctor i).obj (Rep.quotientToInvariants ((Rep.ihom A).obj C) U)`, and the A-side
`groupCohomology (Rep.quotientToInvariants A U) (2-i).toNat` is the NT-side A-side
`(finiteLayerSystem A (2-i).toNat).obj (op U)`.

Phrased this way it is directly consumable by the layer-character packaging
`dual-4-3-1-3-2`.

## Proof status

The proof combines the four landed building blocks
* `finiteLayerDualityPairing_eq_inv_cupChar` (theta side = `invLayer ∘ cup`),
* `profiniteLayerCup_evalPairing_eq_nakayamaPairing` (child `dual-4-3-1-3-1-2`:
  theta cup = finite `nakayamaPairing` through the coefficient reduction iso),
* `residualNakayamaTatePontryaginEquiv_apply` (child `dual-4-3-1-3-1-1`:
  NT side = `qCircleHom ∘ … ∘ invTop ∘ nakayamaPairing`),
* `finiteLayerInvMapBridge` (`invLayer` = `invTop` at `G/U`),

together with the residual (`(G/U)/N`, trivial `N`) collapse threading `f1`/`f2`/`f3`
of `cofinalHomSideNonposLayerPontryaginEquiv`.  The final glue is deferred to
`dual-4-3-1-3-1-3-1`; see the task notes for the precise remaining obligations.
-/

open CategoryTheory CategoryTheory.Limits Rep Opposite
open CFT.ProfiniteCohomology (qCircleHom IsDiscrete IsFixedBy)
open CFT.ClassFormations

namespace CFT.Duality

-- Finite refactor (p15-finite-refactor-10): uniform Fintype.ofFinite
attribute [local instance] Fintype.ofFinite

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

open CFT.FiniteReciprocity CFT.Foundations CFT.TateNakayama in
/-- **Theta-side reduction to `invTop ∘ (profinite cup)`** (`cf:nakayama-tate-profinite`,
step 1 of `dual-4-3-1-3-1-3-1`).  The theta-side finite-layer pairing
`finiteLayerDualityPairing A C fmC i hi U z yU`, read into `QModZ`, equals the
`CharacterModule`-side invariant value obtained through `invTop`/`zmodQZ`
(embedded into `QModZ` by `spanToZmultiples`), evaluated at the finite-layer
profinite cup class `profiniteLayerCup … (z ⊗ yU)` transported to `Ĥ²(G/U, C^U)`.
This is the pure `finiteLayerDualityPairing` unfold followed by the landed
invariant-map bridge `finiteLayerInvMapBridge` at `G/U`. -/
-- blueprint.tex cf:inv-map / dual:topological-pairing (b) (theta side = spanToZmultiples ∘ zmodQZ ∘ invTop)
theorem finiteLayerDualityPairing_eq_spanZmodInvTop
    (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (i : ℤ) (hi : i ≤ 0)
    (U : OpenNormalSubgroup G)
    [DecidableEq (G ⧸ (U : Subgroup G))]
    (hn : ((U.toOpenSubgroup : OpenSubgroup G) : Subgroup G).index ≠ 0)
    (z : ↥(_root_.tateCohomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i))
    (yU : ↥(groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i).toNat)) :
    letI : ((U.toOpenSubgroup : OpenSubgroup G) : Subgroup G).Normal := U.isNormal'
    (finiteLayerDualityPairing A C fmC i hi U z yU : QModZ)
      = spanToZmultiples (zmodQZ (G := G ⧸ (U : Subgroup G))
          (invTop (Rep.quotientToInvariants C (U : Subgroup G))
            (fundamentalCocycleLayer fmC U.toOpenSubgroup)
            (isClassModule_of_formationModule (formationModule_fixed (U : Subgroup G) fmC))
            (fundamentalCocycleLayer_isFundamental fmC U.toOpenSubgroup)
            ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2).inv.hom
              (ModuleCat.Hom.hom
                (CFT.ProfiniteCup.profiniteLayerCup (homRep A C) A C
                    (CFT.Cup.evalPairing A C) i (2 - i) (by omega) (by omega) U ≫
                  eqToHom (show groupCohomology (Rep.quotientToInvariants C (U : Subgroup G))
                        (i + (2 - i)).toNat
                      = groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2 by
                    congr 1; omega))
                (z ⊗ₜ[ℤ] yU))))) := by
  letI : ((U.toOpenSubgroup : OpenSubgroup G) : Subgroup G).Normal := U.isNormal'
  rw [show (finiteLayerDualityPairing A C fmC i hi U z yU : QModZ)
        = ((invLayer C fmC U.toOpenSubgroup
            (ModuleCat.Hom.hom
              (CFT.ProfiniteCup.profiniteLayerCup (homRep A C) A C
                  (CFT.Cup.evalPairing A C) i (2 - i) (by omega) (by omega) U ≫
                eqToHom (show groupCohomology (Rep.quotientToInvariants C (U : Subgroup G))
                      (i + (2 - i)).toNat
                    = groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2 by
                  congr 1; omega))
              (z ⊗ₜ[ℤ] yU)) : cyclicTarget _) : QModZ) from rfl]
  exact finiteLayerInvMapBridge fmC U.toOpenSubgroup hn _
    (fundamentalCocycleLayer_H2π fmC U.toOpenSubgroup) _ _ _

open CFT.Foundations in
/-- **Tate/ordinary degree-cast collapse.**  Sandwiching the degree-`n`
comparison iso `Ĥⁿ ≅ Hⁿ` (for `n = 2`) between the two `eqToHom` degree casts
collapses to the single `eqToHom` cast `Ĥ^d ≅ Ĥ²`.  Pure `eqToHom`/iso
bookkeeping (`subst n = 2`, then the comparison iso cancels its own inverse and
the `Hⁿ = H²` cast becomes the identity). -/
private lemma tateDegreeCollapse {Γ : Type} [Group Γ] [Finite Γ]
    (M : Rep ℤ Γ) (d : ℤ) (n : ℕ) [NeZero n] (hn2 : n = 2)
    (h1 : _root_.tateCohomology M d
        = _root_.tateCohomology M (n : ℤ))
    (h2 : groupCohomology M n = groupCohomology M 2)
    (h3 : _root_.tateCohomology M d = _root_.tateCohomology M 2)
    (w : ↥(_root_.tateCohomology M d)) :
    (tateCohomologyIsoGroupCohomology M 2).inv.hom
        ((eqToHom h2).hom
          ((tateCohomologyIsoGroupCohomology M n).hom ((eqToHom h1).hom w)))
      = (eqToHom h3).hom w := by
  subst hn2
  simp

open CFT.FiniteReciprocity CFT.Foundations CFT.TateNakayama in
/-- **Theta-side full reduction to `nakayamaPairing` at `G ⧸ U`**
(`cf:nakayama-tate-profinite`, deliverable of `dual-4-3-1-3-1-3-1-1`, `i ≤ 0`).

Extends `finiteLayerDualityPairing_eq_spanZmodInvTop` by rewriting its inner
`profiniteLayerCup … (z ⊗ yU)` class through the landed child `dual-4-3-1-3-1-2`
(`profiniteLayerCup_evalPairing_eq_nakayamaPairing`).  The theta-side
finite-layer pairing is thereby reduced *fully* to
`spanToZmultiples ∘ zmodQZ ∘ invTop_{G/U}` of the finite Nakayama–Tate cup
`nakayamaPairing (C^U) (A^U) i`, with the Hom factor transported by the
coefficient reduction iso `Ĥⁱ(G/U, homFixedRepIso)` and the `A`-factor by the
`Ĥ ↔ H` comparison iso `tateCohomologyIsoGroupCohomology`.

The genuine content is the degree bookkeeping reconciling the two formulations:
`finiteLayerDualityPairing_eq_spanZmodInvTop` casts to degree `2` and uses
`tateCohomologyIsoGroupCohomology _ 2`, while
`profiniteLayerCup_evalPairing_eq_nakayamaPairing` produces an `eqToHom` cast to
`(i+(2-i)).toNat` together with `tateCohomologyIsoGroupCohomology _
(i+(2-i)).toNat`.  These degrees are equal by `omega`, and the two comparison
isos cancel through the `Hⁿ = H²` cast (`tateDegreeCollapse`), leaving the single
`Ĥ^{i+(2-i)} = Ĥ²` cast that matches the finite NT cup form of
`residualNakayamaTatePontryaginEquiv_apply`.  This is the form the assembly
`dual-4-3-1-3-1-3-1` equates with the NT side. -/
-- blueprint.tex prop:profinite-cup-compat ↔ tn:nakayama-tate
-- (theta side = spanToZmultiples ∘ zmodQZ ∘ invTop ∘ nakayamaPairing, i ≤ 0)
theorem finiteLayerDualityPairing_eq_spanZmodInvTopNakayama
    (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (i : ℤ) (hi : i ≤ 0)
    (U : OpenNormalSubgroup G)
    [DecidableEq (G ⧸ (U : Subgroup G))]
    [NeZero (2 - i).toNat] [NeZero (i + (2 - i)).toNat]
    (hn : ((U.toOpenSubgroup : OpenSubgroup G) : Subgroup G).index ≠ 0)
    (htriv : ∀ (u : (U : Subgroup G)) (a : A), A.ρ (u : G) a = a)
    (z : ↥(_root_.tateCohomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i))
    (yU : ↥(groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i).toNat)) :
    letI : ((U.toOpenSubgroup : OpenSubgroup G) : Subgroup G).Normal := U.isNormal'
    (finiteLayerDualityPairing A C fmC i hi U z yU : QModZ)
      = spanToZmultiples (zmodQZ (G := G ⧸ (U : Subgroup G))
          (invTop (Rep.quotientToInvariants C (U : Subgroup G))
            (fundamentalCocycleLayer fmC U.toOpenSubgroup)
            (isClassModule_of_formationModule (formationModule_fixed (U : Subgroup G) fmC))
            (fundamentalCocycleLayer_isFundamental fmC U.toOpenSubgroup)
            ((eqToHom (show _root_.tateCohomology (Rep.quotientToInvariants C (U : Subgroup G))
                    (i + (2 - i))
                  = _root_.tateCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2 by
                congr 1; omega)).hom
              ((CFT.TateNakayama.nakayamaPairing (Rep.quotientToInvariants C (U : Subgroup G))
                  (Rep.quotientToInvariants A (U : Subgroup G)) i).hom
                (((_root_.tateCohomologyFunctor i).map
                      (CFT.ClassFormations.homFixedRepIso A C U htriv).hom).hom z
                  ⊗ₜ[ℤ]
                  ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A (U : Subgroup G))
                        (2 - i).toNat).inv ≫
                      eqToHom (show _root_.tateCohomology
                            (Rep.quotientToInvariants A (U : Subgroup G)) ((2 - i).toNat : ℤ)
                          = _root_.tateCohomology (Rep.quotientToInvariants A (U : Subgroup G))
                            (2 - i) by
                        rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ 2 - i)])).hom
                    yU))))) := by
  letI : ((U.toOpenSubgroup : OpenSubgroup G) : Subgroup G).Normal := U.isNormal'
  -- The inner `invTop`-argument equality: rewrite the profinite cup through the
  -- coefficient-reduction child lemma, then collapse the degree casts.
  have hB :
      (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2).inv.hom
          (ModuleCat.Hom.hom
            (CFT.ProfiniteCup.profiniteLayerCup (homRep A C) A C
                (CFT.Cup.evalPairing A C) i (2 - i) (by omega) (by omega) U ≫
              eqToHom (show groupCohomology (Rep.quotientToInvariants C (U : Subgroup G))
                    (i + (2 - i)).toNat
                  = groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2 by
                congr 1; omega))
            (z ⊗ₜ[ℤ] yU))
        = (eqToHom (show _root_.tateCohomology (Rep.quotientToInvariants C (U : Subgroup G))
                (i + (2 - i))
              = _root_.tateCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2 by
            congr 1; omega)).hom
          ((CFT.TateNakayama.nakayamaPairing (Rep.quotientToInvariants C (U : Subgroup G))
              (Rep.quotientToInvariants A (U : Subgroup G)) i).hom
            (((_root_.tateCohomologyFunctor i).map
                  (CFT.ClassFormations.homFixedRepIso A C U htriv).hom).hom z
              ⊗ₜ[ℤ]
              ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A (U : Subgroup G))
                    (2 - i).toNat).inv ≫
                  eqToHom (show _root_.tateCohomology
                        (Rep.quotientToInvariants A (U : Subgroup G)) ((2 - i).toNat : ℤ)
                      = _root_.tateCohomology (Rep.quotientToInvariants A (U : Subgroup G))
                        (2 - i) by
                    rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ 2 - i)])).hom
                yU)) := by
    rw [ModuleCat.comp_apply,
      profiniteLayerCup_evalPairing_eq_nakayamaPairing A C U i hi htriv]
    simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul]
    exact tateDegreeCollapse (Rep.quotientToInvariants C (U : Subgroup G)) (i + (2 - i))
      (i + (2 - i)).toNat (by omega) _ _ _ _
  rw [finiteLayerDualityPairing_eq_spanZmodInvTop A C fmC i hi U hn z yU, hB]

/-- **Finite-layer pairing reconciliation at `U` (`i ≤ 0`)**
(`cf:nakayama-tate-profinite`, deliverable of `dual-4-3-1-3-1`).

For `A : Rep ℤ G` finitely generated and `ℤ`-free (discrete), `C` a
`FormationModule`, `i ≤ 0`, and `U : OpenNormalSubgroup G` in the cofinal
trivializing system (`hAU : A^U = A`), the theta-side finite-layer pairing
`finiteLayerDualityPairing A C fmC i hi U` agrees — read into `Circle` through
the canonical `QModZ ↪ Circle` embedding `qCircleHom` — with the character
induced by the NT-side layer duality `cofinalHomSideNonposLayerPontryaginEquiv`.

The domain/codomain identifications are the definitional ones described in the
module header (`homRep A C` reducibly `(Rep.ihom A).obj C`; the A-side
`groupCohomology (Rep.quotientToInvariants A U) (2-i).toNat` reducibly
`(finiteLayerSystem A (2-i).toNat).obj (op U)`), so no explicit `eqToHom`
transport is needed on the two coordinates.  This is the finite-layer input the
layer-character packaging `dual-4-3-1-3-2` consumes. -/
-- blueprint.tex cf:nakayama-tate-profinite (finite-layer pairing reconciliation, i ≤ 0)
theorem finiteLayerDualityPairing_eq_cofinalHomSideNonpos
    (A C : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    (hA : IsDiscrete A) (fmC : FormationModule C) (i : ℤ) (hi : i ≤ 0)
    (U : OpenNormalSubgroup G) (hAU : IsFixedBy A (U : Subgroup G))
    (z : ↥(_root_.tateCohomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i))
    (yU : ↥(groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i).toNat)) :
    (cofinalHomSideNonposLayerPontryaginEquiv A hA fmC i hi U hAU (Multiplicative.ofAdd z))
        (Multiplicative.ofAdd yU)
      = qCircleHom (Multiplicative.ofAdd (finiteLayerDualityPairing A C fmC i hi U z yU)) := by
  classical
  letI : (U : Subgroup G).Normal := U.isNormal'
  haveI : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.isOpen
  haveI : Module.Finite ℤ (Rep.quotientToInvariants A (U : Subgroup G)) := module_finite_fixedRep _ _
  -- the invariants submodule inherits torsion-freeness (scalar action computed in `A`)
  -- `A` is torsion-free over `A.hV2` (from `[Module.Free ℤ A]`)
  haveI hTFA : Module.IsTorsionFree ℤ ↑A := inferInstance
  haveI : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A (U : Subgroup G)) :=
    ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
      have h' := congrArg Subtype.val h
      simp at h'
      simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
  haveI : Module.Free ℤ (Rep.quotientToInvariants A (U : Subgroup G)) := Module.free_of_finite_type_torsion_free'
  haveI : NeZero (2 - i).toNat := neZero_twoSubToNat hi
  haveI : NeZero (i + (2 - i)).toNat := by
    have h2 : (i + (2 - i)).toNat = 2 := by omega
    rw [h2]; infer_instance
  letI : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
  have hn : ((U.toOpenSubgroup : OpenSubgroup G) : Subgroup G).index ≠ 0 :=
    Subgroup.index_ne_zero_of_finite
  -- NT side: unfold `f1.trans (f2.trans f3)` to the residual `inv ∘ cup` form (child -1-2),
  -- then collapse the residual quotient `(G/U)/N ↔ G/U` (child -1-3); theta side: reduce
  -- `finiteLayerDualityPairing` to the same
  -- `spanToZmultiples ∘ zmodQZ ∘ invTop ∘ nakayamaPairing`
  -- value over `G/U` (child -1-1).  The two `ℚ/ℤ ↪ Circle` codomain readings
  -- `qModAddCircleEquiv` and `spanToZmultiples` agree definitionally.
  rw [cofinalHomSideNonposLayerPontryaginEquiv_apply A hA fmC i hi U hAU z yU,
    cofinalResidualInvTopNakayamaCollapse A fmC i hi U hAU z yU,
    finiteLayerDualityPairing_eq_spanZmodInvTopNakayama A C fmC i hi U hn
      (fun u a => hAU a u u.2) z yU]
  -- Codomain identity: `qModAddCircleEquiv = spanToZmultiples` on `ℚ/ℤ` is `rfl`
  -- (both are the canonical `Submodule.liftQ (span ℤ {1}) …`), and
  -- `_root_.tateCohomologyFunctor` is a thin abbrev of `_root_.tateCohomologyFunctor`.
  rfl

end CFT.Duality
