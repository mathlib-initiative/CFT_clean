/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.FiniteLayerCupTNAgreement
import CFT.Duality.FiniteLayerDegOneInvMapBridge
import CFT.ClassFormations.FiniteLayerDegOneTNCharApply
import CFT.ClassFormations.HomLayerDegreeOneCoeffTransport

/-!
# Finite-layer coordinate agreement in `CharacterModule` form (`i = 1`)

Assembly of `dual-4-3-2-2-1`: the geometric+character core of the finite-layer
coordinate agreement, independent of the Pontryagin/algebraic-`ℚ/ℤ`-dual
identification (`dual-4-3-2-1`).

At a trivial-action open normal `U₀ ◁ G`, the `i = 1` finite-layer both-positive
duality pairing `finiteLayerDualityPairing₁ A C fmC U₀` (`TopologicalPairing.lean`)
agrees, pointwise, with the value of the finite-layer Tate–Nakayama
`CharacterModule`-form isomorphism `finiteLayerDegOneTNCharacterModule A fmC U₀`
(`FiniteLayerDegOneTNChar.lean`), precomposed with the coefficient transport
`homFixedLayerDegreeOneCoeffTransport A C U₀ htriv` and evaluated at the `Ĥ¹ ≅ H¹`
image of `y_U`.

Both sides are `inv_{G/U₀} ∘ (both-positive cup for evalPairing)` at the finite
quotient `G ⧸ U₀`.  The proof glues the three route bridges:

* `finiteLayerDegOneTNCharacterModule_apply_apply` (`dual-4-3-2-2-1-1`) — the RHS
  value formula `= qModAddCircleEquiv (zmodQZ (invTop … (nakayamaPairing …)))`;
* `profiniteLayerCupPos_apply_eq_tateCup` (`dual-4-3-2-2-1-2`) — the finite-layer
  cup equals the degree-1 Tate–Nakayama cup on the transported classes;
* `finiteLayerInvMapBridge` (`dual-4-3-2-2-1-3`) — `invLayer` (into
  `cyclicTarget ⊆ QModZ`) equals `spanToZmultiples ∘ zmodQZ ∘ invTop`.

The `QModZ ↔ ℚ/ℤ` reconciliation is trivial: both `spanToZmultiples` and
`qModAddCircleEquiv` are the *same* canonical map
`ℚ ⧸ span ℤ {1} → QModZ = ℚ ⧸ zmultiples 1` (defeq), so `qzToQModZ` of the
task description is the identity up to defeq and no nontrivial `ℚ/ℤ` bridge is
needed.

**Transitive `sorry`.**  `finiteLayerInvMapBridge` currently rests on the still
`open` obligations `dual-4-3-2-2-1-3-1` / `dual-4-3-2-2-1-3-2` (the invariant
value core and the orphaned `invLayer_eq_tateNakayamaInv`).  This module
introduces no `sorry`/`axiom` of its own, but the whole chain is not transitively
`sorry`-free until those land.

Source anchors: `blueprint.tex cf:nakayama-tate-profinite` (`i = 1`, finite layer)
/ `tn:nakayama-tate` at the finite quotient `G ⧸ U₀`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
  CFT.Foundations CFT.TateNakayama groupCohomology
open CFT.ClassFormations
  (FormationModule finiteLayerDegOneTNCharacterModule
    finiteLayerDegOneTNCharacterModule_apply_apply
    homFixedLayerDegreeOneCoeffTransport homFixedRepIso
    fundamentalCocycleLayer fundamentalCocycleLayer_isFundamental
    fundamentalCocycleLayer_H2π
    invLayer cyclicTarget QModZ)
open CFT.FiniteReciprocity (invTop zmodQZ spanToZmultiples)

namespace CFT.Duality

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Naturality reordering of the degree-1 coefficient transport.**  The
coefficient transport `homFixedLayerDegreeOneCoeffTransport` (which transports the
coefficients *inside* Tate cohomology, after the `Ĥ¹ ≅ H¹` comparison) equals the
same value obtained by transporting the coefficients on ordinary cohomology
*first* and then applying the `Ĥ¹ ≅ H¹` comparison — i.e. the naturality square of
`tateCohomologyIsoGroupCohomology` (Mathlib `TateCohomology.isoGroupCohomology`) at
the coefficient identification `homFixedRepIso`.  This is exactly the form the cup
agreement `profiniteLayerCupPos_apply_eq_tateCup` produces for the transported
Hom-class. -/
-- blueprint.tex tn:nakayama-tate (coefficient identification, degree i = 1)
private lemma homFixedLayerTransport_eq (A C : Rep ℤ G) (U₀ : OpenNormalSubgroup G)
    (htriv : ∀ (u : (U₀ : Subgroup G)) (a : A), A.ρ (u : G) a = a)
    (x_U : groupCohomology (Rep.quotientToInvariants (homRep A C) (U₀ : Subgroup G)) 1) :
    homFixedLayerDegreeOneCoeffTransport A C U₀ htriv x_U
      = (tateCohomologyIsoGroupCohomology
            ((Rep.ihom (Rep.quotientToInvariants A (U₀ : Subgroup G))).obj
              (Rep.quotientToInvariants C (U₀ : Subgroup G))) 1).inv.hom
          ((groupCohomology.map (MonoidHom.id (G ⧸ (U₀ : Subgroup G)))
              (homFixedRepIso A C U₀ htriv).hom 1).hom x_U) := by
  have : (U₀ : Subgroup G).Normal := U₀.isNormal'
  rw [CFT.ClassFormations.homFixedLayerDegreeOneCoeffTransport_apply, Iso.trans_hom,
    ModuleCat.comp_apply, Iso.symm_hom, Functor.mapIso_hom]
  -- naturality of `(isoGroupCohomology 1).inv`
  have nat := (TateCohomology.isoGroupCohomology (R := ℤ)
      (G := G ⧸ (U₀ : Subgroup G)) 1).inv.naturality (homFixedRepIso A C U₀ htriv).hom
  have natApp := ConcreteCategory.congr_hom nat x_U
  -- `rw`/`simp only [ModuleCat.comp_apply]` do not fire here (`rw`: "did not find an occurrence
  -- of `(ConcreteCategory.hom (?f ≫ ?g)) ?x`"; `ModuleCat.hom_comp` likewise): the composite's
  -- middle object is `(groupCohomology.functor ℤ _ 1).obj _`, only `default`-defeq to
  -- `groupCohomology _ 1` (BUMP.md A.1, Mathlib's plain `groupCohomology.functor`); `erw`
  -- unifies at `default`. Neither a morphism-level restatement closed by `exact` (a hidden
  -- have/rw ladder, same seam) nor `dsimp only [groupCohomology.functor_obj, functor_map]`
  -- ("made no progress": Mathlib's `functor_map` is itself ill-typed at `.implicit`) helps.
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply] at natApp
  -- `groupCohomology.functor.map = groupCohomology.map (id) _ 1`
  simp only [groupCohomology.functor_map] at natApp
  -- `(isoGroupCohomology 1).inv.app M = (tateCohomologyIsoGroupCohomology M 1).inv`
  simp only [CFT.Foundations.tateCohomologyIsoGroupCohomology, Iso.app_inv]
  exact natApp.symm

/-- The two presentations of the canonical map `ℚ ⧸ span ℤ {1} → ℚ/ℤ` agree:
`spanToZmultiples` (into `QModZ`) and `qModAddCircleEquiv` (into `AddCircle (1 : ℚ)`,
which is `QModZ` by definition). -/
private lemma spanToZmultiples_eq_qModAddCircleEquiv (q : ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) :
    spanToZmultiples q = (qModAddCircleEquiv q : QModZ) := by
  induction q using Submodule.Quotient.induction_on with
  | _ q =>
    rw [spanToZmultiples, Submodule.liftQ_apply, qModAddCircleEquiv,
      LinearEquiv.coe_ofLinearMap, Submodule.liftQ_apply, AddMonoidHom.coe_toIntLinearMap,
      AddMonoidHom.coe_toIntLinearMap, CFT.ClassFormations.qmodHom]

-- Declared seam (PORT_STANDARD.md rule 2): the proof term unfolds
-- `CFT.FiniteReciprocity.zmodQZTorsionEquiv` (verdict `api-lemma`, dashboard/definitions)
-- together with Mathlib's Tate/homology plumbing, starting from `Cup.evalPairing A C` (over
-- `ihom`) used at `homRep A C = (Rep.ihom A).obj C`; the flag is not needed to elaborate, it
-- declares that seam. See dashboard/annotations.json.
set_option backward.isDefEq.respectTransparency false in
omit [TotallyDisconnectedSpace G] in
-- blueprint.tex cf:nakayama-tate-profinite (i = 1) / tn:nakayama-tate (dual form, finite layer)
/-- **Finite-layer coordinate agreement in `CharacterModule` form** (`i = 1`)
(`cf:nakayama-tate-profinite`, `i = 1`; `tn:nakayama-tate` at `G ⧸ U₀`).

Let `A : Rep ℤ G` be f.g. `ℤ`-free, `C` a formation module, and `U₀ ◁ G` open
normal acting trivially on `A` (`A^{U₀} = A`).  The finite-layer both-positive
duality pairing `finiteLayerDualityPairing₁ A C fmC U₀` agrees pointwise with the
`CharacterModule`-form finite Tate–Nakayama isomorphism
`finiteLayerDegOneTNCharacterModule A fmC U₀`, precomposed with the coefficient
transport `homFixedLayerDegreeOneCoeffTransport A C U₀ htriv` on the first factor
and evaluated at the `Ĥ¹ ≅ H¹` image `(tateCohomologyIsoGroupCohomology _ 1).inv`
of the second factor `y_U`.

Both sides are `inv_{G/U₀} ∘ (both-positive cup for evalPairing)` at `G ⧸ U₀`:
the LHS via `finiteLayerInvMapBridge` on `profiniteLayerCupPos_apply_eq_tateCup`,
the RHS via `finiteLayerDegOneTNCharacterModule_apply_apply`; the coefficient
transport is reordered by `homFixedLayerTransport_eq`.  The two `ℚ/ℤ`
presentations `spanToZmultiples` and `qModAddCircleEquiv` are the same canonical
map (`spanToZmultiples_eq_qModAddCircleEquiv`), so no nontrivial `ℚ/ℤ` reconciliation
is needed. -/
-- Long proof (≈50 tactic lines), PORT_STANDARD rule 7.
-- * Necessary? Mostly: three route bridges (`…_apply_apply`, `finiteLayerInvMapBridge`,
--   `profiniteLayerCupPos_apply_eq_tateCup`) each need their full argument lists restated, and
--   the `Ĥ² ≅ H²` comparison is moved across by `LinearEquiv.symm_apply_eq`.
-- * General lemma / construction? The `ℚ/ℤ` reconciliation and the coefficient-transport
--   reordering are already extracted (`spanToZmultiples_eq_qModAddCircleEquiv`,
--   `homFixedLayerTransport_eq`); the remaining inner `rfl` (degree casts and the two
--   `evalPairing` spellings over `Rep.ihom`/`ihom`) is part of the declared seam, which already
--   arises from the `Cup.evalPairing`/`homRep` spelling of the statement itself.
-- * Strategy? Direct and non-circular.
theorem finiteLayerDualityPairing₁_eq_charCoord
    (A C : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    (fmC : FormationModule C) (U₀ : OpenNormalSubgroup G)
    [DecidableEq (G ⧸ (U₀ : Subgroup G))]
    (htriv : ∀ (u : (U₀ : Subgroup G)) (a : A), A.ρ (u : G) a = a)
    (x_U : groupCohomology (Rep.quotientToInvariants (homRep A C) (U₀ : Subgroup G)) (1 : ℤ).toNat)
    (y_U : groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) (1 : ℤ).toNat) :
    finiteLayerDualityPairing₁ A C fmC U₀ x_U y_U
      = finiteLayerDegOneTNCharacterModule A fmC U₀
          (homFixedLayerDegreeOneCoeffTransport A C U₀ htriv x_U)
          ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A
              (U₀ : Subgroup G)) 1).inv.hom y_U) := by
  classical
  have : (U₀ : Subgroup G).Normal := U₀.isNormal'
  have : ((U₀.toOpenSubgroup : OpenSubgroup G) : Subgroup G).Normal := U₀.isNormal'
  have hobj : groupCohomology (Rep.quotientToInvariants C (U₀ : Subgroup G)) ((1 : ℤ) + 1).toNat
      = groupCohomology (Rep.quotientToInvariants C (U₀ : Subgroup G)) 2 := rfl
  have hn : ((U₀.toOpenSubgroup : OpenSubgroup G) : Subgroup G).index ≠ 0 :=
    Subgroup.index_ne_zero_of_finite
  -- RHS: unfold the `CharacterModule` value to `invTop ∘ nakayamaPairing`.
  rw [finiteLayerDegOneTNCharacterModule_apply_apply A fmC U₀
      (homFixedLayerDegreeOneCoeffTransport A C U₀ htriv x_U)
      ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1).inv.hom
          y_U)]
  -- LHS: unfold `finiteLayerDualityPairing₁` to `invLayer` of the both-positive cup.
  rw [finiteLayerDualityPairing₁_apply]
  -- LHS invariant map: `invLayer = spanToZmultiples ∘ zmodQZ ∘ invTop`.
  rw [finiteLayerInvMapBridge (C := C) fmC U₀.toOpenSubgroup hn
      (fundamentalCocycleLayer fmC U₀.toOpenSubgroup)
      (fundamentalCocycleLayer_H2π fmC U₀.toOpenSubgroup)
      (fmC.isClassModule_fixed U₀.toOpenSubgroup)
      (fundamentalCocycleLayer_isFundamental fmC U₀.toOpenSubgroup)]
  -- Step B: the two `invTop` arguments agree; then `spanToZmultiples`/`qModAddCircleEquiv`
  -- are the same canonical map (defeq), so the whole equality is definitional.
  have hB : (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C
      (U₀ : Subgroup G)) 2).inv.hom
        (ModuleCat.Hom.hom
          (CFT.ProfiniteCup.profiniteLayerCupPos (homRep A C) A C (CFT.Cup.evalPairing A C)
              1 1 le_rfl le_rfl U₀ ≫ eqToHom hobj)
          (x_U ⊗ₜ[ℤ] y_U))
      = (eqToHom (show tateCohomology (Rep.quotientToInvariants C (U₀ : Subgroup G)) (1 + (2 - 1))
              = tateCohomology (Rep.quotientToInvariants C
                  (U₀ : Subgroup G)) 2 from by norm_num)).hom
          ((nakayamaPairing (Rep.quotientToInvariants C (U₀ : Subgroup G))
              (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1).hom
            (homFixedLayerDegreeOneCoeffTransport A C U₀ htriv x_U ⊗ₜ[ℤ]
              (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A
                  (U₀ : Subgroup G)) 1).inv.hom
                y_U)) := by
    rw [ModuleCat.comp_apply, profiniteLayerCupPos_apply_eq_tateCup A C U₀ htriv x_U y_U,
      ← homFixedLayerTransport_eq A C U₀ htriv x_U, nakayamaPairing]
    -- Move the `Ĥ² ≅ H²` iso to the other side (`e.inv x = y ↔ x = e y`); this removes the
    -- only non-definitional step, after which every remaining degree `eqToHom` is a cast
    -- between definitionally-equal objects and the goal closes by `rfl`.
    rw [show (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C
        (U₀ : Subgroup G)) 2).inv.hom
          = ⇑(tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C
              (U₀ : Subgroup G)) 2).toLinearEquiv.symm
        from rfl, LinearEquiv.symm_apply_eq]
    rfl
  -- `spanToZmultiples` and `qModAddCircleEquiv` are the same canonical map
  -- `ℚ ⧸ span ℤ {1} → QModZ` (defeq), so the remaining equality is definitional.
  rw [hB, spanToZmultiples_eq_qModAddCircleEquiv]

end CFT.Duality
