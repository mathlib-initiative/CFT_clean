/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposStepBDomain

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposStepBCodomain

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.Reciprocity


/-!
# STEP B final assembly (`class-formations-10-1-2-2-6`)

This module discharges the last obligation of STEP B
(`class-formations-10-1-2-2`): the per-`U` cofinal degree-`0` Nakayama–Tate
component `cofinalHomSideNonposLayerPontryaginEquiv (ℤ, 0, U)`, read through the
domain identification (`domainEvalSrc`/`cohH0FixedIsoInvariants`) and the codomain
identification (`cofinalCodomainBridge`), equals the finite-layer reciprocity map
`recLayerHom fm U` on `classInv C = C^G`.

## Route

The three per-factor identifications are all landed:

* **f1 domain** (`-4`, via `-6-1`): the f2-identity's domain route composed with
  `f1 = cofinalNonposReductionFactor` reads `domainEvalSrc U hAU x` as
  `recProjection ∘ (cohH0FixedIsoInvariants C U).inv` of `x`
  (`cofinalF2DomainRoute_eq_recProjection`).
* **f2 heart** (`-3`): the middle NT factor equals `ρ_{G/U}⁻¹ = reciprocityIso …`
  through the domain/codomain bridges
  (`cofinalNonposRelativeNTFactor_eq_reciprocityIso_bridged`).
* **f3 codomain** (`-5`, via `-6-2`): the A-side dualisation factor composed with
  `cofinalCodomainBridge` telescopes to `cofinalCodomainBridgeResidual`
  (`cofinalNonposASideFactor_trans_cofinalCodomainBridge`), whose Q-based charDual /
  `tnTargetDual` / `abMapModule` reading is the f2-identity RHS codomain path
  (`cofinalCodomainBridgeResidual_eq_f2IdentityCodomainPath`).

Assembly, on the STEP B source `src := domainEvalSrc U hAU x` (`x : C^G`):

1. `cofinalHomSideNonposLayerPontryaginEquiv_factor`: `E = f1.trans (f2.trans f3)`,
   so `E (ofAdd src) = f3 (f2 (f1 (ofAdd src)))`.
2. `cofinalNonposASideFactor_trans_cofinalCodomainBridge` (`-5`):
   `cofinalCodomainBridge (f3 w') = cofinalCodomainBridgeResidual w'`,
   with `w' = f2 (f1 (ofAdd src))`.
3. `cofinalCodomainBridgeResidual_eq_f2IdentityCodomainPath` (`-6-2`): rewrite
   `toAdd (cofinalCodomainBridgeResidual w')` to the Q-based codomain route on `w'`.
4. `cofinalNonposRelativeNTFactor_eq_reciprocityIso_bridged` (`-3`), read
   backwards: that Q-route on `w' = f2 y` equals `reciprocityIso.hom.hom` of the f2
   domain route on `y = f1 (ofAdd src)`.
5. `cofinalF2DomainRoute_eq_recProjection` (`-6-1`): the f2 domain route on
   `y = f1 (ofAdd src)` equals `recProjection ∘ (cohH0FixedIsoInvariants C U).inv`
   of `x`.
6. `rec = recProjection ≫ reciprocityIso.hom` (`FiniteReciprocity/Reciprocity.lean`),
   so `reciprocityIso.hom.hom (recProjection.hom (inv x)) = rec.hom (inv x)
   = recLayerHom fm U x` (`recLayerHom` definition).

Keep `A = ℤ`, `i = 0` exact.  No new axioms.

blueprint.tex: `tn:nakayama-tate`, `def:finrec-rec`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep
open TateCohomology TateCohomology ClassFieldTheory ContinuousCohomology

namespace ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] {C : Rep ℤ G}

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- The image `N.map (mk' N)` of a normal subgroup `N` in `G ⧸ N` is trivial, so it acts
trivially on `(ℤ)^N`. -/
private theorem map_mk'_self_acts_trivially (N : Subgroup G) [N.Normal]
    (u : ↥(N.map (QuotientGroup.mk' N))) (a : Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) N) :
    (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) N).ρ (u : G ⧸ N) a = a := by
  have hu : (u : G ⧸ N) ∈ (⊥ : Subgroup (G ⧸ N)) := by
    rw [← QuotientGroup.map_mk'_self N]; exact u.property
  rw [Subgroup.mem_bot.mp hu]; simp

open scoped Classical in
/-- **STEP B final assembly (`class-formations-10-1-2-2-6`).**

For a layer `U : OpenNormalSubgroup G` (with `hAU : (ℤ)^U = ℤ` on the trivializing
subsystem) and an invariant `x ∈ C^G = classInv C`, the per-`U` cofinal degree-`0`
Nakayama–Tate component `E := cofinalHomSideNonposLayerPontryaginEquiv (ℤ, 0, U)`,
applied to the STEP B domain source `domainEvalSrc U hAU x` and read through the
codomain identification `cofinalCodomainBridge U hAU`, equals the finite-layer
reciprocity map `recLayerHom fm U x`.

This is the shape parallel to STEP A's
`aLayerPontryaginDualLeg_nakayamaTateProfiniteNonpos` (`Reciprocity.lean`), closing
the last obligation of `class-formations-10-1-2`. -/
-- blueprint.tex tn:nakayama-tate, def:finrec-rec (STEP B: per-U cofinal component = recLayerHom)
theorem cofinalCodomainBridge_cofinalHomSideNonposLayerPontryaginEquiv_domainEvalSrc
    (fm : FormationModule C) (U : OpenNormalSubgroup G)
    (hAU : IsFixedBy (Rep.trivial ℤ G ℤ) (U : Subgroup G))
    (x : classInv C) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    cofinalCodomainBridge U hAU
        (cofinalHomSideNonposLayerPontryaginEquiv (Rep.trivial ℤ G ℤ)
          isDiscrete_trivialZ fm 0 (le_refl 0) U hAU
          (Multiplicative.ofAdd (domainEvalSrc U hAU x)))
      = Multiplicative.ofAdd (recLayerHom fm U x) := by
  classical
  let : (U : Subgroup G).Normal := U.isNormal'
  -- `N = U.map (mk' U)` acts trivially on `(ℤ)^U` (every element is the trivial coset).
  have htriv := map_mk'_self_acts_trivially (U : Subgroup G)
  -- STEP 1: `E = f1.trans (f2.trans f3)`.
  rw [cofinalHomSideNonposLayerPontryaginEquiv_factor]
  simp only [MulEquiv.trans_apply]
  -- STEP 2 (`-5`): `cofinalCodomainBridge (f3 w') = cofinalCodomainBridgeResidual w'`.
  have h5 : ∀ w, cofinalCodomainBridge U hAU
        (cofinalNonposASideFactor (Rep.trivial ℤ G ℤ) 0 (le_refl 0) U w)
      = cofinalCodomainBridgeResidual U hAU w :=
    fun w => (MulEquiv.trans_apply _ _ w).symm.trans <| DFunLike.congr_fun
      (cofinalNonposASideFactor_trans_cofinalCodomainBridge U hAU) w
  rw [h5]
  -- Move to the additive side.
  refine Multiplicative.toAdd.injective.eq_iff.mp ?_
  rw [toAdd_ofAdd]
  -- STEP 3 (`-6-2`): rewrite `toAdd (cofinalCodomainBridgeResidual w')` to the Q-route.
  rw [cofinalCodomainBridgeResidual_eq_f2IdentityCodomainPath U hAU]
  -- STEP 4 (`-3`), backwards: the Q-route on `f2 y` is `reciprocityIso.hom.hom` of the
  -- f2 domain route on `y = f1 (ofAdd src)`.
  rw [← cofinalNonposRelativeNTFactor_eq_reciprocityIso_bridged fm U hAU htriv
      (cofinalNonposReductionFactor (Rep.trivial ℤ G ℤ) 0 (le_refl 0) U hAU
        (Multiplicative.ofAdd (domainEvalSrc U hAU x)))]
  -- STEP 5 (`-6-1`): the f2 domain route on `y = f1 (ofAdd src)` is the reciprocity
  -- domain reading of `x`.
  rw [cofinalF2DomainRoute_eq_recProjection fm U hAU htriv x]
  -- STEP 6: `rec = recProjection ≫ reciprocityIso.hom`, so this is `recLayerHom fm U x`.
  simp only [recLayerHom, ClassFieldTheory.finiteRec, LinearMap.toAddMonoidHom_coe,
    LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_comp]
  -- The `reciprocityIso` produced by the f2 bridge lemma and the one baked into
  -- `recLayerHom` agree except for the `DecidableEq (G ⧸ U)` instance: `recLayerHom`
  -- bakes `Classical.decEq`, the bridge lemma synthesises the ambient one.  They are
  -- equal by `Subsingleton.elim` (all `DecidableEq` instances are subsingletons);
  -- rewriting reconciles them syntactically so the goal closes by `rfl` (the
  -- residual `Fintype` difference is cheaply defeq).
  rw [Subsingleton.elim (Classical.decEq (G ⧸ (U : Subgroup G)))
      (inferInstance : DecidableEq (G ⧸ (U : Subgroup G)))]

end ClassFieldTheory
