/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalDual

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPos

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPosApply

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryaginApply

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FiniteLayerCupTNAgreementPos

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FiniteLayerDegOneInvMapBridge

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.InvTopGroupIsoZmodQZ

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerF2Collapse

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualClassModule

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FiniteLayerPairingReconcileSlotsPos

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FiniteLayerPairingResidualCollapseNonpos


/-!
# Finite-layer pairing reconciliation at each `U` (positive range `i ≥ 2`)

Deliverable of `dual-4-3-3-2-4`: the `i ≥ 2` analogue of the nonpositive-degree
reconciliation `finiteLayerDualityPairing_eq_cofinalHomSideNonpos`
(`CFT/Duality/FiniteLayerPairingReconcileNonpos.lean`, `dual-4-3-1-3`).  Blueprint
`\label{cf:nakayama-tate-profinite}` (case `i ≥ 2`, swapped pairing
`cor:profinite-cup-pairing-swapped`).

This module lives in `CFT/Duality/` so it may import both the topological duality
tree (`CFT/Duality/TopologicalDual.lean`) and the class-formations Nakayama–Tate
tree (`CFT/ClassFormations/CofinalLayerHomTNPos.lean`); the reconciliation must be
a `Duality`-local module because `ClassFormations` may not import `Duality`.  It
mirrors `FiniteLayerPairingReconcileNonpos.lean`.

## The two finite-layer objects

At each open normal `U` in the cofinal trivializing system (`hAU : A^U = A`) there
are two independent constructions:

* the **theta side** swapped finite-layer pairing
  `finiteLayerDualityPairing₂ A C fm i hi U`
  (`CFT/Duality/TopologicalPairing.lean`): the bi-additive map
  `(w, xU) ↦ inv_{G/U}(w ∪ xU)`, valued in `QModZ`, with the negative `A`-factor
  `w : Ĥ^{2-i}(G/U, A^U)` first and the positive Hom-factor
  `xU : Hⁱ(G/U, Hom(A,C)^U)` second (the swapped coefficient pairing
  `(β_ A (Hom(A,C))).hom ≫ evalPairing`);
* the **NT side** cofinal positive-degree layer Nakayama–Tate `MulEquiv`
  `cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi (op U) hAU`
  (`CFT/ClassFormations/CofinalLayerHomTNPos.lean`): the group isomorphism
  `Multiplicative Hⁱ(G/U, Hom(A,C)^U) ≃* PontryaginDual (Multiplicative
  Ĥ^{2-i}(G/U, A^U))`, whose induced character is `Circle`-valued.

## The reconciliation (`finiteLayerDualityPairing₂_eq_cofinalHomSidePos`)

The two objects coincide after the standard codomain reading `QModZ ↪ Circle`
(`qCircleHom`, blueprint `foundations:H-2-ab`).  Unlike the nonpos reconciliation
— which uses the **unswapped** `finiteLayerDualityPairing` and carries **no**
sign — the pos identity carries the graded-commutativity sign
`(-1)^{(i*(2-i)).natAbs}` (from `profiniteCupSwapped_graded_comm`, `-1` for odd
`i`) explicitly on the theta side, matching the placement in
`thetaGeTwoCts_apply_layer` / `dualityPairing₂_reflection`:
```
(cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi (op U) hAU (ofAdd xU)) (ofAdd w)
  = qCircleHom (ofAdd ((-1)^{(i*(2-i)).natAbs} • finiteLayerDualityPairing₂ … U w xU)).
```
The domain/codomain identifications are the definitional ones (`homRep A C`
reducibly `(Rep.ihom A).obj C`, so the Hom-layer
`groupCohomology (Rep.quotientToInvariants (homRep A C) U) i.toNat` is the NT-side domain
`(finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).obj (op U)`; the A-side
`tateCohomology (Rep.quotientToInvariants A U) (2-i)` is reducibly
`(tateProfiniteDiagram A (2-i)).obj U`), so no explicit `eqToHom` transport is
needed on the two coordinates, exactly as in the nonpos statement.

Phrased this way it is directly consumable by the colimit-passage assembly
`dual-4-3-3-2-3`, which glues the theta-side coordinate `thetaGeTwoCts_apply_layer`
to the NT-side coordinate `nakayamaTatePosColimitLeg_aColimitLayerιHom`.

## Proof status

The proof mirrors the nonpos reconciliation and its building blocks
(`finiteLayerDualityPairing_eq_inv_cupChar`,
`profiniteLayerCup_evalPairing_eq_nakayamaPairing`,
`residualNakayamaTatePontryaginEquiv_apply`, `finiteLayerInvMapBridge`) adapted to
the swapped pairing and the pos cofinal factors
(`cofinalHomSidePosLayerReductionEquiv`, `cofinalHomSidePosLayerRelativeNTEquiv`,
`cofinalHomSidePosLayerASideEquiv`), carrying the graded-comm sign.  It is
deferred to the child subtree `dual-4-3-3-2-4-1`; see the task notes for the
precise remaining obligations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Opposite
open ContinuousCohomology (qCircleHom IsDiscrete IsFixedBy)
open ClassFieldTheory

namespace TateCohomology

/-- Module-local `Fintype` from `Finite` (replaces the blanket
`attribute [local instance] Fintype.ofFinite`; `TechDebt.md` rule-1 recipe). -/
noncomputable local instance instFintypeOfFiniteFiniteLayerPairingReconcilePos (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- Declared seam (PORT_STANDARD.md rule 2): `IsFundamentalClass` unfolds when the bridge's
-- fundamental-class argument is unified with the statement's; see dashboard/annotations.json.
open ClassFieldTheory TateCohomology TateCohomology in
omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **Theta-side reduction to `invTop ∘ (swapped profinite cup)`** (`cf:nakayama-tate-profinite`,
step 1 of `dual-4-3-3-2-4-1-2`, `i ≥ 2`).  The theta-side swapped finite-layer
pairing `finiteLayerDualityPairing₂ A C fmC i hi U w xU`, read into `QModZ`, equals
the `CharacterModule`-side invariant value obtained through `invTop`/`zmodQZ`
(embedded into `QModZ` by `spanToZmultiples`), evaluated at the swapped finite-layer
profinite cup class `profiniteLayerCup A (homRep A C) C ((β).hom ≫ evalPairing) (2-i) i
… (w ⊗ xU)` transported to `Ĥ²(G/U, C^U)`.

This is the pure `finiteLayerDualityPairing₂` unfold (its value is definitionally
`invLayer C fmC U (swapped cup class)`; the swapped analogue of
`finiteLayerDualityPairing_eq_inv_cupChar`) followed by the landed invariant-map
bridge `finiteLayerInvMapBridge` at `G/U`.  No graded-comm sign appears at this
step — the sign is carried in the `nakayamaPairing` reduction below
(`finiteLayerDualityPairing₂_eq_spanZmodInvTopNakayama`). -/
-- blueprint.tex cf:inv-map / dual:topological-pairing (b)
-- (theta side = spanToZmultiples ∘ zmodQZ ∘ invTop, i ≥ 2)
theorem finiteLayerDualityPairing₂_eq_spanZmodInvTop
    (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (i : ℤ) (hi : 2 ≤ i)
    (U : OpenNormalSubgroup G)
    [DecidableEq (G ⧸ (U : Subgroup G))]
    (hn : ((U.toOpenSubgroup : OpenSubgroup G) : Subgroup G).index ≠ 0)
    (w : ↥(tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i)))
    (xU : ↥(groupCohomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i.toNat)) :
    letI : ((U.toOpenSubgroup : OpenSubgroup G) : Subgroup G).Normal := U.isNormal'
    (finiteLayerDualityPairing₂ A C fmC i hi U w xU : QModZ)
      = spanToZmultiples (zmodQZ (G := G ⧸ (U : Subgroup G))
          (invTop (Rep.quotientToInvariants C (U : Subgroup G))
            (fundamentalCocycleLayer fmC U.toOpenSubgroup)
            (isClassModule_of_formationModule (formationModule_fixed (U : Subgroup G) fmC))
            (fundamentalCocycleLayer_isFundamental fmC U.toOpenSubgroup)
            ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C
                (U : Subgroup G)) 2).inv.hom
              (ModuleCat.Hom.hom
                (ContinuousCohomology.profiniteLayerCup A (homRep A C) C
                    ((β_ A (homRep A C)).hom ≫ groupCohomology.evalPairing A C) (2 - i) i
                    (by omega) (by omega) U ≫
                  eqToHom (show groupCohomology (Rep.quotientToInvariants C (U : Subgroup G))
                        ((2 - i) + i).toNat
                      = groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2 by
                    congr 1; omega))
                (w ⊗ₜ[ℤ] xU))))) := by
  let : ((U.toOpenSubgroup : OpenSubgroup G) : Subgroup G).Normal := U.isNormal'
  rw [finiteLayerDualityPairing₂_apply]
  exact finiteLayerInvMapBridge fmC U.toOpenSubgroup hn _
    (fundamentalCocycleLayer_H2π fmC U.toOpenSubgroup) _ _ _

open TateCohomology in
/-- **Tate/ordinary degree-cast collapse** (pos analogue of the nonpos
`tateDegreeCollapse`).  Sandwiching the degree-`n` comparison iso `Ĥⁿ ≅ Hⁿ`
(for `n = 2`) between the two `eqToHom` degree casts collapses to the single
`eqToHom` cast `Ĥ^d ≅ Ĥ²`.  Pure `eqToHom`/iso bookkeeping. -/
private lemma tateDegreeCollapse₂ {Γ : Type} [Group Γ] [Finite Γ]
    (M : Rep ℤ Γ) (d : ℤ) (n : ℕ) [NeZero n] (hn2 : n = 2)
    (h1 : tateCohomology M d
        = tateCohomology M (n : ℤ))
    (h2 : groupCohomology M n = groupCohomology M 2)
    (h3 : tateCohomology M d = tateCohomology M 2)
    (w : ↥(tateCohomology M d)) :
    (tateCohomologyIsoGroupCohomology M 2).inv.hom
        ((eqToHom h2).hom
          ((tateCohomologyIsoGroupCohomology M n).hom ((eqToHom h1).hom w)))
      = (eqToHom h3).hom w := by
  subst hn2
  simp

open ClassFieldTheory TateCohomology TateCohomology in
-- Long proof (≈85 lines, ≈45 of them the statements of `hB`/`hKey`'s targets), the three
-- questions.  Necessary?  Yes: the content is three landed steps (swapped-cup reduction,
-- degree-cast collapse, graded commutativity) plus the `ℤ`-`SMul` instance reconciliation
-- (`norm_cast`); the length is the restated `ModuleCat` composites the rewrites need.
-- Extraction: this lemma IS the extraction (it was the `hKey` block of the >100-line
-- `finiteLayerDualityPairing₂_eq_spanZmodInvTopNakayama`, now 11 lines); `hB` is the pos
-- analogue of the nonpos `hB` and is not reused elsewhere.  Construction wrong / strategy
-- circular?  No: the `hnak` step is Mathlib-level (`Rep.ihom`/`ihom` agree), not ours.
omit [TotallyDisconnectedSpace G] in
/-- **The signed core identity of the swapped finite-layer cup** (extracted from
`finiteLayerDualityPairing₂_eq_spanZmodInvTopNakayama`).  The graded-commutativity sign
`(-1)^{(i*(2-i)).natAbs}` times the swapped finite-layer cup `w ∪ xU`, transported to
`Ĥ²(G/U, C^U)`, is the degree-cast canonically-oriented finite Nakayama–Tate cup
`nakayamaPairing (C^U) (A^U) i` of the reduced Hom-class with `w`: the swapped-cup
reduction `profiniteLayerCup_evalPairing_swapped_eq_nakayamaPairing`, the degree-cast
collapse `tateDegreeCollapse₂`, then graded commutativity `tateCup_graded_comm`. -/
-- blueprint.tex prop:profinite-cup-compat ↔ tn:nakayama-tate (graded-comm sign, i ≥ 2)
private theorem profiniteLayerCupSwapped_sign_eq_nakayamaPairing
    (A C : Rep ℤ G) [Module.Finite ℤ A] (i : ℤ) (hi : 2 ≤ i)
    (U : OpenNormalSubgroup G)
    [NeZero i.toNat] [NeZero ((2 - i) + i).toNat]
    (htriv : ∀ (u : (U : Subgroup G)) (a : A), A.ρ (u : G) a = a)
    (w : ↥(tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i)))
    (xU : ↥(groupCohomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i.toNat)) :
    letI : ((U.toOpenSubgroup : OpenSubgroup G) : Subgroup G).Normal := U.isNormal'
    (((-1 : ℤ) ^ (i * (2 - i)).natAbs) •
        (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2).inv.hom
          (ModuleCat.Hom.hom
            (ContinuousCohomology.profiniteLayerCup A (homRep A C) C
                ((β_ A (homRep A C)).hom ≫ groupCohomology.evalPairing A C) (2 - i) i
                (by omega) (by omega) U ≫
              eqToHom (show groupCohomology (Rep.quotientToInvariants C (U : Subgroup G))
                    ((2 - i) + i).toNat
                  = groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2 by
                congr 1; omega))
            (w ⊗ₜ[ℤ] xU)))
      = (eqToHom (show tateCohomology (Rep.quotientToInvariants C (U : Subgroup G))
              (i + (2 - i))
            = tateCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2 by
          congr 1; omega)).hom
        ((TateCohomology.nakayamaPairing (Rep.quotientToInvariants C (U : Subgroup G))
            (Rep.quotientToInvariants A (U : Subgroup G)) i).hom
            (((tateCohomologyIsoGroupCohomology
                    (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i.toNat).inv ≫
                  eqToHom (show tateCohomology
                        (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) ((i).toNat : ℤ)
                      = tateCohomology
                        (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i by
                    rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i)]) ≫
                  (_root_.tateCohomologyFunctor i).map
                    (ClassFieldTheory.homFixedRepIso A C U htriv).hom).hom xU
                ⊗ₜ[ℤ] w)) := by
  classical
  let : ((U.toOpenSubgroup : OpenSubgroup G) : Subgroup G).Normal := U.isNormal'
  -- The (un-signed) transported swapped-cup class, in terms of the swapped
  -- finite Tate cup at `G ⧸ U` on `w ⊗ (homReduced xU)`.
  set homReduced :=
      ((tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i.toNat).inv ≫
        eqToHom (show tateCohomology
              (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) ((i).toNat : ℤ)
            = tateCohomology
              (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i by
          rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i)]) ≫
        (_root_.tateCohomologyFunctor i).map
          (ClassFieldTheory.homFixedRepIso A C U htriv).hom).hom xU with hhomReduced
  have hB :
      (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2).inv.hom
          (ModuleCat.Hom.hom
            (ContinuousCohomology.profiniteLayerCup A (homRep A C) C
                ((β_ A (homRep A C)).hom ≫ groupCohomology.evalPairing A C) (2 - i) i
                (by omega) (by omega) U ≫
              eqToHom (show groupCohomology (Rep.quotientToInvariants C (U : Subgroup G))
                    ((2 - i) + i).toNat
                  = groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2 by
                congr 1; omega))
            (w ⊗ₜ[ℤ] xU))
        = (eqToHom (show tateCohomology (Rep.quotientToInvariants C (U : Subgroup G))
                ((2 - i) + i)
              = tateCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2 by
            congr 1; omega)).hom
          ((groupCohomology.tateCup (Rep.quotientToInvariants A (U : Subgroup G))
              ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
                  (Rep.quotientToInvariants C (U : Subgroup G)))
              (Rep.quotientToInvariants C (U : Subgroup G))
              ((β_ (Rep.quotientToInvariants A (U : Subgroup G))
                  ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
                    (Rep.quotientToInvariants C (U : Subgroup G)))).hom ≫
                groupCohomology.evalPairing (Rep.quotientToInvariants A (U : Subgroup G))
                    (Rep.quotientToInvariants C (U : Subgroup G)))
              (2 - i) i).hom
            (w ⊗ₜ[ℤ] homReduced)) := by
    rw [ModuleCat.comp_apply,
      profiniteLayerCup_evalPairing_swapped_eq_nakayamaPairing A C U i hi htriv]
    simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      ModuleCat.id_apply]
    rw [hhomReduced]
    exact tateDegreeCollapse₂ (Rep.quotientToInvariants C (U : Subgroup G)) ((2 - i) + i)
      ((2 - i) + i).toNat (by omega) _ _ _ _
  -- The graded-comm rearrangement of the swapped Tate cup into `nakayamaPairing`.
  have hgc := groupCohomology.tateCup_graded_comm (k := ℤ) (G := G ⧸ (U : Subgroup G))
    ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
      (Rep.quotientToInvariants C (U : Subgroup G)))
    (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants C (U : Subgroup G))
    (groupCohomology.evalPairing (Rep.quotientToInvariants A (U : Subgroup G))
      (Rep.quotientToInvariants C (U : Subgroup G))) i (2 - i)
  rw [hB]
  -- Rewrite `nakayamaPairing` into the `groupCohomology.evalPairing` Tate-cup form (defeq:
  -- `Rep.ihom`/`ihom` and `TateCohomology.evalPairing`/`groupCohomology.evalPairing` agree),
  -- then apply graded commutativity on the RHS.
  have hnak :
      TateCohomology.nakayamaPairing (Rep.quotientToInvariants C (U : Subgroup G))
          (Rep.quotientToInvariants A (U : Subgroup G)) i
        = groupCohomology.tateCup
            ((Rep.ihom (Rep.quotientToInvariants A (U : Subgroup G))).obj
                (Rep.quotientToInvariants C (U : Subgroup G)))
            (Rep.quotientToInvariants A (U : Subgroup G))
            (Rep.quotientToInvariants C (U : Subgroup G))
            (groupCohomology.evalPairing (Rep.quotientToInvariants A (U : Subgroup G))
                (Rep.quotientToInvariants C (U : Subgroup G)))
            i (2 - i) := rfl
  rw [hnak, hgc]
  simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply,
    LinearMap.map_smul]
  -- Both sides are `(-1)^n • (swappedTateCup ≫ eqToHom).hom (w ⊗ homReduced)`;
  -- refold the `.hom` applications into single composites and collapse the
  -- (defeq) `eqToHom` degree casts (both `Ĥ^{(2-i)+i} → Ĥ²`) by `eqToHom_trans`.
  simp only [← ModuleCat.comp_apply, Category.assoc, eqToHom_trans]
  -- All cohomological content is now machine-checked: both sides are the graded-
  -- comm sign applied to the SAME element `(swappedTateCup ≫ eqToHom).hom (w ⊗
  -- homReduced)`.  The only residue is the `ℤ`-module `SMul` diamond on
  -- `tateCohomology (Rep.quotientToInvariants C U) 2` (the sign on the LHS is elaborated with the
  -- ambient `Module ℤ`; on the RHS it arrives from `tateCup_graded_comm`'s
  -- `ModuleCat`-scalar via `LinearMap.map_smul`).  Both `ℤ`-actions agree
  -- (`AddCommMonoid.subsingletonIntModule`); reconciling the two instances is the
  -- isolated remaining obligation.
  norm_cast

open ClassFieldTheory TateCohomology TateCohomology in
omit [TotallyDisconnectedSpace G] in
/-- **Theta-side full reduction to `nakayamaPairing` at `G ⧸ U`, with the
graded-comm sign** (`cf:nakayama-tate-profinite`, deliverable of
`dual-4-3-3-2-4-1-2`, `i ≥ 2`).

Extends `finiteLayerDualityPairing₂_eq_spanZmodInvTop` by rewriting its inner
swapped `profiniteLayerCup … (w ⊗ xU)` class through the landed child
`dual-4-3-3-2-4-1-1`
(`profiniteLayerCup_evalPairing_swapped_eq_nakayamaPairing`) and then applying
graded commutativity of the finite Tate cup (`tateCup_graded_comm`) to rearrange
the swapped-orientation cup into the canonically-oriented literal
`nakayamaPairing (C^U) (A^U) i`.  The graded-comm sign
`(-1)^{(i*(2-i)).natAbs}` produced by that rearrangement is carried on the
theta side (multiplying `finiteLayerDualityPairing₂`), matching the placement in
`dualityPairing₂_reflection` and in the main statement
`finiteLayerDualityPairing₂_eq_cofinalHomSidePos`.

The swapped finite-layer pairing (times the sign) is thereby reduced *fully* to
`spanToZmultiples ∘ zmodQZ ∘ invTop_{G/U}` of the finite Nakayama–Tate cup
`nakayamaPairing (C^U) (A^U) i`, with the Hom factor `xU` transported by
`Ĥ ↔ H` (`tateCohomologyIsoGroupCohomology`) then the coefficient reduction iso
`Ĥⁱ(G/U, homFixedRepIso)`, and the `A`-factor `w` (already Tate) untouched.  This
is the form the assembly `dual-4-3-3-2-4-1-4` equates with the NT side. -/
-- blueprint.tex prop:profinite-cup-compat ↔ tn:nakayama-tate
-- (theta side + sign = spanToZmultiples ∘ zmodQZ ∘ invTop ∘ nakayamaPairing, i ≥ 2)
theorem finiteLayerDualityPairing₂_eq_spanZmodInvTopNakayama
    (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (i : ℤ) (hi : 2 ≤ i)
    (U : OpenNormalSubgroup G)
    [DecidableEq (G ⧸ (U : Subgroup G))]
    [NeZero i.toNat] [NeZero ((2 - i) + i).toNat]
    (hn : ((U.toOpenSubgroup : OpenSubgroup G) : Subgroup G).index ≠ 0)
    (htriv : ∀ (u : (U : Subgroup G)) (a : A), A.ρ (u : G) a = a)
    (w : ↥(tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i)))
    (xU : ↥(groupCohomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i.toNat)) :
    letI : ((U.toOpenSubgroup : OpenSubgroup G) : Subgroup G).Normal := U.isNormal'
    (((-1 : ℤ) ^ (i * (2 - i)).natAbs) •
        (finiteLayerDualityPairing₂ A C fmC i hi U w xU : QModZ))
      = spanToZmultiples (zmodQZ (G := G ⧸ (U : Subgroup G))
          (invTop (Rep.quotientToInvariants C (U : Subgroup G))
            (fundamentalCocycleLayer fmC U.toOpenSubgroup)
            (isClassModule_of_formationModule (formationModule_fixed (U : Subgroup G) fmC))
            (fundamentalCocycleLayer_isFundamental fmC U.toOpenSubgroup)
            ((eqToHom (show tateCohomology (Rep.quotientToInvariants C (U : Subgroup G))
                    (i + (2 - i))
                  = tateCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2 by
                congr 1; omega)).hom
              ((TateCohomology.nakayamaPairing (Rep.quotientToInvariants C (U : Subgroup G))
                  (Rep.quotientToInvariants A (U : Subgroup G)) i).hom
                (((tateCohomologyIsoGroupCohomology
                        (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i.toNat).inv ≫
                    eqToHom (show tateCohomology
                          (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) ((i).toNat : ℤ)
                        = tateCohomology
                          (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i by
                      rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i)]) ≫
                    (_root_.tateCohomologyFunctor i).map
                      (ClassFieldTheory.homFixedRepIso A C U htriv).hom).hom xU
                  ⊗ₜ[ℤ] w))))) := by
  let : ((U.toOpenSubgroup : OpenSubgroup G) : Subgroup G).Normal := U.isNormal'
  -- Unfold the theta side, push the sign through the additive maps, and apply the
  -- signed core identity `profiniteLayerCupSwapped_sign_eq_nakayamaPairing`.
  rw [finiteLayerDualityPairing₂_eq_spanZmodInvTop A C fmC i hi U hn w xU,
    ← map_zsmul spanToZmultiples, ← map_zsmul (zmodQZ (G := G ⧸ (U : Subgroup G))),
    ← map_zsmul (invTop (Rep.quotientToInvariants C (U : Subgroup G))
        (fundamentalCocycleLayer fmC U.toOpenSubgroup)
        (isClassModule_of_formationModule (formationModule_fixed (U : Subgroup G) fmC))
        (fundamentalCocycleLayer_isFundamental fmC U.toOpenSubgroup)),
    profiniteLayerCupSwapped_sign_eq_nakayamaPairing A C i hi U htriv w xU]

-- Long proof (≈78 lines), the three questions.  Necessary?  Mostly: ≈20 lines are the
-- instance context (`Finite`/`Fintype`/`NeZero`/`Module.Free` of the layer) the landed
-- lemmas consume; the rest is the NT/theta rewrites, the codomain identification
-- (`spanToZmultiples_eq_qModAddCircleEquiv`), the residual backbone
-- (`cofinalResidualZmodQZInvTop_collapse`), three explicit `congrArg` peels (kept so that
-- unification never whnf's the `nakayamaPairing` argument) and the slot reconciliations.
-- Extraction: done — the `Module.Free` block is `module_free_fixedRep`, the backbone and
-- the codomain identity are reused lemmas (they were inline `have`s at port-source).
-- Construction wrong / strategy circular?  No.
omit [TotallyDisconnectedSpace G] in
/-- **Finite-layer pairing reconciliation at `U` (`i ≥ 2`)**
(`cf:nakayama-tate-profinite`, deliverable of `dual-4-3-3-2-4`).

For `A : Rep ℤ G` finitely generated and `ℤ`-free (discrete), `C` a
`FormationModule`, `i ≥ 2`, and `U : OpenNormalSubgroup G` in the cofinal
trivializing system (`hAU : A^U = A`), the theta-side swapped finite-layer pairing
`finiteLayerDualityPairing₂ A C fm i hi U` agrees — read into `Circle` through the
canonical `QModZ ↪ Circle` embedding `qCircleHom`, up to the graded-commutativity
sign `(-1)^{(i*(2-i)).natAbs}` — with the character induced by the NT-side layer
duality `cofinalHomSidePosLayerPontryaginEquiv`.

The graded-comm sign is carried explicitly on the theta side (as in
`thetaGeTwoCts_apply_layer` / `dualityPairing₂_reflection`), because the swapped
cup `profiniteCupSwapped` carries it by definition
(`profiniteCupSwapped_graded_comm`); the nonpos reconciliation
`finiteLayerDualityPairing_eq_cofinalHomSideNonpos` uses the unswapped pairing and
carries no sign.  The domain/codomain identifications are the definitional ones
described in the module header, so no explicit `eqToHom` transport is needed on
the two coordinates.  This is the finite-layer input the colimit-passage assembly
`dual-4-3-3-2-3` consumes. -/
-- blueprint.tex cf:nakayama-tate-profinite (finite-layer pairing reconciliation, i ≥ 2)
theorem finiteLayerDualityPairing₂_eq_cofinalHomSidePos
    (A C : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    (hA : IsDiscrete A) (fm : FormationModule C) (i : ℤ) (hi : 2 ≤ i)
    (U : OpenNormalSubgroup G) (hAU : IsFixedBy A (U : Subgroup G))
    (xU : ↥(groupCohomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i.toNat))
    (w : ↥(tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i))) :
    (cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi (op U) hAU
          (Multiplicative.ofAdd xU)) (Multiplicative.ofAdd w)
      = qCircleHom (Multiplicative.ofAdd
          (((-1 : ℤ) ^ (i * (2 - i)).natAbs) •
            finiteLayerDualityPairing₂ A C fm i hi U w xU)) := by
  classical
  let : (U : Subgroup G).Normal := U.isNormal'
  have : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.isOpen
  let : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  let : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
  have : NeZero i.toNat := ⟨by omega⟩
  have : NeZero ((2 - i) + i).toNat := ⟨by omega⟩
  have : Module.Finite ℤ (Rep.quotientToInvariants A (U : Subgroup G)) :=
    module_finite_fixedRep A (U : Subgroup G)
  have : Module.Free ℤ (Rep.quotientToInvariants A (U : Subgroup G)) :=
    module_free_fixedRep A (U : Subgroup G)
  have htriv : ∀ (u : (U : Subgroup G)) (a : A), A.ρ (u : G) a = a :=
    fun u a => hAU a u u.2
  have hn : ((U.toOpenSubgroup : OpenSubgroup G) : Subgroup G).index ≠ 0 :=
    Subgroup.index_ne_zero_of_finite
  -- NT side: unfold the pos cofinal layer NT `MulEquiv` character to the concrete
  -- `qCircleHom ∘ qModAddCircleEquiv ∘ zmodQZ ∘ invTop ∘ nakayamaPairing` over the
  -- residual quotient `Q = (G/U)/N` (`dual-4-3-3-2-4-1-3`); theta side: reduce the
  -- signed swapped finite-layer pairing to `spanToZmultiples ∘ zmodQZ ∘ invTop ∘
  -- nakayamaPairing` over `G/U` (`dual-4-3-3-2-4-1-2`).
  rw [cofinalHomSidePosLayerPontryaginEquiv_apply_eval A hA fm i hi U hAU xU w,
    finiteLayerDualityPairing₂_eq_spanZmodInvTopNakayama A C fm i hi U hn htriv w xU]
  -- Both sides are now `qCircleHom (ofAdd …)`; the codomain readings
  -- `spanToZmultiples` and `qModAddCircleEquiv` agree definitionally (both are the
  -- canonical `(1/#·)ℤ/ℤ ⊆ ℚ/ℤ` embedding).  The one residue is the residual
  -- `(G/U)/N ↔ G/U` collapse of `invTop ∘ nakayamaPairing` (trivial `N`), threading
  -- the reduction-equiv domain transport and the `infTransEquiv`/`infTransCoeffIso`
  -- Noether-III collapse to the identity.
  refine congrArg (fun t => qCircleHom (Multiplicative.ofAdd t)) ?_
  -- Residual `(G/U)/N ↔ G/U` collapse (pos analogue of nonpos `dual-4-3-1-3-1-3-1-3`).
  -- The residual quotient `Q := (G/U)/N` (`N := U.map (mk' U) = ⊥`), the residual
  -- group iso `e : Q ≃* G/U`, and the D-side layer collapse `φC : C_Q ≅ res e C_U`.
  set N : Subgroup (G ⧸ (U : Subgroup G)) :=
    (U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)) with hN
  let : N.Normal := by
    rw [hN]; exact Subgroup.Normal.map U.isNormal' _ (QuotientGroup.mk'_surjective _)
  -- Codomain reading: both `qModAddCircleEquiv` and `spanToZmultiples` are the
  -- canonical `(1/#·)ℤ/ℤ ⊆ ℚ/ℤ` embedding, so they agree pointwise.
  have hCod : ∀ y : ℚ ⧸ Submodule.span ℤ {(1 : ℚ)},
      (TateCohomology.qModAddCircleEquiv y : ClassFieldTheory.QModZ)
        = ClassFieldTheory.spanToZmultiples y :=
    fun y => (spanToZmultiples_eq_qModAddCircleEquiv y).symm
  rw [hCod]
  -- Group-iso invariance backbone of `zmodQZ ∘ invTop` at the residual relabel
  -- (`cofinalResidualZmodQZInvTop_collapse`, which rewrites the residual cocycle with
  -- `cofinalResidualCocycleLayer_eq_transport` instead of unfolding it).
  rw [← cofinalResidualZmodQZInvTop_collapse fm U]
  -- All that remains is the pure-cohomology transport of the `invTop` argument
  -- (`nakayamaPairing` over `Q` = the `compatiblePair` relabel of the one over
  -- `G/U`), the pos analogue of the nonpos coefficient-slot reconciliation.  Peel the
  -- three outer maps layer by layer (each `f` supplied explicitly) so unification stays
  -- shallow and never forces the whnf of the huge `nakayamaPairing` argument.
  refine congrArg ClassFieldTheory.spanToZmultiples ?_
  refine congrArg (ClassFieldTheory.zmodQZ
    (G := (G ⧸ (U : Subgroup G)) ⧸ N)) ?_
  refine congrArg
    (⇑(ClassFieldTheory.invTop
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G)) N)
        (ClassFieldTheory.cofinalResidualCocycleLayer fm U)
        (isClassModule_fixedRep N (Rep.quotientToInvariants C (U : Subgroup G))
          (isClassModule_of_formationModule (formationModule_fixed (U : Subgroup G) fm)))
        (ClassFieldTheory.cofinalResidualCocycleLayer_isFundamental fm U))) ?_
  -- Pure-cohomology residual transport `argQ = (CP e φC.symm 2).hom.hom argU`.  Relabel the
  -- residual `nakayamaPairing` over `Q` into the `(φA ⊗ φB)`-transport of the one over `G/U`
  -- (postcomposed with the `φC` relabel), reconcile the two coefficient slots to the honest
  -- theta-side classes, then absorb the `i+(2-i) ↔ 2` degree cast by `eqToHom` naturality.
  -- Pos analogue of the nonpos coefficient-slot reconciliation (`dual-4-3-1-3-1-3-1-3-2`).
  rw [ClassFieldTheory.nakayamaPairing_compatiblePair_groupIso
    (ClassFieldTheory.cofinalResidualQuotientEquiv U)
    (ClassFieldTheory.cofinalResidualLayerCollapseIso A U)
    (ClassFieldTheory.cofinalResidualLayerCollapseIso C U) i]
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    toAdd_ofAdd]
  rw [cofinalPosHomSlotReconcile A i hi U hAU xU, cofinalPosASideReconcile A i hi U w]
  exact tateCP_eqToHom_deg (ClassFieldTheory.cofinalResidualQuotientEquiv U)
    (ClassFieldTheory.cofinalResidualLayerCollapseIso C U).symm (by omega) _

end TateCohomology
