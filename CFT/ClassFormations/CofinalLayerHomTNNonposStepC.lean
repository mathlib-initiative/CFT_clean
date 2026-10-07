/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.CofinalLayerHomTNNonposStepBAssembly
import CFT.ClassFormations.ReciprocityLayerProj

/-!
# STEP C final assembly (`class-formations-10-1-2-3`)

This module produces the actual restriction-square lemma consumed by the
final assembly `class-formations-10-1-4` (`abelianizedProj_recNakayamaMul`).

STEP C is the **middle square** of `class-formations-10-1`: under the coefficient
bridge `Hom(ℤ,C) ≅ C` (`ihomTrivialObjIso C`, transported by
`tateProfiniteMapIso … 0`), the degree-`0` profinite Nakayama–Tate iso
`nakayamaTateProfinite (Rep.trivial ℤ G ℤ) isDiscrete_trivialZ fm 0` restricts on
the layer `U` — via the domain layer projection `tateProfiniteπ … 0 U` and the
A-side codomain leg `aLayerPontryaginDualLeg (Rep.trivial ℤ G ℤ) 2 U`, read through
the codomain identification `cofinalCodomainBridge U hAU` — to the finite
Nakayama–Tate iso, i.e. equals `recLayerHom fm U x` (`nak ∘ bridge` restricts to
`ρ_{G/U}⁻¹`, `def:finrec-rec`).

## Route

The assembly chains three landed layer-restriction facts:

* **STEP A** (`class-formations-10-1-2-1`,
  `aLayerPontryaginDualLeg_nakayamaTateProfiniteNonpos`): the layer-`U` coordinate
  of the degree-`0` profinite Nakayama–Tate iso (domain via `tateProfiniteπ`,
  codomain via `aLayerPontryaginDualLeg`) equals the per-`U` cofinal component
  `cofinalHomSideNonposLayerPontryaginEquiv`.
* **domain reconciliation** (`tateProfiniteπ_bridge_proj_eq_domainEvalSrc`, filed
  as `class-formations-10-1-2-3-1`): the `U`-coordinate of the coefficient bridge
  composed with the domain projection reads the invariant `x` as the STEP B domain
  source `domainEvalSrc U hAU x`.  This is the coefficient-functoriality restriction
  of `tateProfiniteπ` (`tateProfiniteMap_comp_π`) folded with the domain-projection
  restriction (`class-formations-10-1-1`, `tateProfiniteπ_proj_eq_tateZeroπ`).
* **STEP B** (`class-formations-10-1-2-2-6`,
  `cofinalCodomainBridge_cofinalHomSideNonposLayerPontryaginEquiv_domainEvalSrc`):
  the per-`U` cofinal component, read through `cofinalCodomainBridge` on the STEP B
  source, equals `recLayerHom fm U x`.

The `nakayamaTateProfinite … 0 = nakayamaTateProfiniteNonpos … 0 (le_refl 0)`
reduction is the `dif_pos (le_refl 0)` branch of `nakayamaTateProfinite`.

Keep `A = ℤ`, `i = 0` exact.  No new axioms.

blueprint.tex: `cf:nakayama-tate-profinite`, `cf:rec-agrees-nakayama`,
`tn:nakayama-tate`, `def:finrec-rec`.
-/

open CategoryTheory CategoryTheory.Limits Rep
open CFT.Foundations CFT.TateNakayama CFT.FiniteReciprocity CFT.ProfiniteCohomology

namespace CFT.ClassFormations


variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {C : Rep ℤ G}

set_option maxRecDepth 4000

-- blueprint.tex thm:finrec-nakayama-map (eval-at-1)
open MonoidalCategory in
/-- **Factorization of the monoidal-unit self iso** in `Rep ℤ H`.
`MonoidalClosed.unitIsoSelf B : Hom(𝟙_, B) ≅ B` has forward map
`(λ_ _).inv ≫ (ihom.ev 𝟙_).app B` (left-unitor inverse then evaluation), mirroring
`evalPairing_zrep_eq` / `zdualAugmentationHom_eq_normElementHom`.  On an internal-hom
vector this evaluates it at `1 : (𝟙_).V = ℤ`. -/
lemma unitIsoSelf_hom_factor {H : Type} [Group H] (B : Rep ℤ H) :
    (MonoidalClosed.unitIsoSelf B).hom
      = (λ_ ((ihom (𝟙_ (Rep ℤ H))).obj B)).inv ≫ (ihom.ev (𝟙_ (Rep ℤ H))).app B := by
  simp only [MonoidalClosed.unitIsoSelf, Iso.symm_hom, Iso.app_inv,
    MonoidalClosed.unitNatIso, conjugateIsoEquiv_apply_inv]
  rw [conjugateEquiv_adjunction_id, ihom.ihom_adjunction_counit,
    MonoidalCategory.leftUnitorNatIso_inv_app]

-- BUMP: A.1 — the `A ⟹ C` / `(Rep.ihom A).obj C` and `tateCohomologyFunctor 0 .map` /
-- `tateCohomology` carrier seams inside this proof are `default`-defeq only.
set_option backward.isDefEq.respectTransparency.types false in
open MonoidalCategory in
/-- **STEP C finite coefficient reconciliation** (`class-formations-10-1-2-3-1-1`).

The pure finite-layer half of the STEP C domain reconciliation: the finite
coefficient functoriality `(tateCohomologyFunctor 0).map (fixedRepMap C Hom(ℤ,C) f U)`
applied to the finite `H⁰`-projection `tateZeroπ (C^U) ((fixedInvariantsEquiv C U).symm x)`
equals the STEP B domain source `domainEvalSrc U hAU x`.

Here `f = (ihomTrivialObjIso C).symm.hom : C ⟶ Hom(ℤ,C)` is the coefficient bridge,
and `fixedRepMap C Hom(ℤ,C) f U : C^U → Hom(ℤ,C)^U` is its finite-layer restriction —
exactly the finite-layer half of the coefficient bridge whose STEP B packaging
`domainEvalSrc` unfolds through `domainEvalBridge` (`homFixedRepIso`/`ihomPreIso`,
`tateZeroNormIso`) and `tateH0Class`/`tateCohomologyIsoNormQuotient`.

Deferred to `class-formations-10-1-2-3-1-1`: this is the finite coefficient-eval /
norm-quotient reconciliation.  Cross-check `domainEvalBridge_hom_domainEvalSrc`
(`CofinalLayerHomTNNonposDomain.lean`), which reads `domainEvalSrc` through
`recProjection`/`cohH0FixedIsoInvariants`; combined with the norm-quotient bridge
`tateCohomologyIsoNormQuotient_inv_cokernelπ_H0Iso_inv` and the presentation
compatibility of `tateZeroπ`, it identifies the two `Ĥ⁰(G/U, ·)` readings. -/
-- blueprint.tex cf:rec (i) / tn:nakayama-tate
-- (STEP C finite coefficient reconciliation, A = ℤ, i = 0)
theorem tateCohMap_fixedRepMap_tateZeroπ_eq_domainEvalSrc
    (U : OpenNormalSubgroup G)
    (hAU : IsFixedBy (Rep.trivial ℤ G ℤ) (U : Subgroup G))
    (x : classInv C) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    ((_root_.tateCohomologyFunctor 0).map
        (fixedRepMap C ((Rep.ihom (Rep.trivial ℤ G ℤ)).obj C)
          (ihomTrivialObjIso C).symm.hom (U : Subgroup G))).hom
        ((tateZeroπ (Rep.quotientToInvariants C (U : Subgroup G))).hom
          ((fixedInvariantsEquiv C (U : Subgroup G)).symm x))
      = domainEvalSrc U hAU x := by
  classical
  letI : (U : Subgroup G).Normal := U.isNormal'
  haveI : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.isOpen
  letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  letI : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
  have htriv : ∀ (u : (U : Subgroup G)) (a : Rep.trivial ℤ G ℤ),
      (Rep.trivial ℤ G ℤ).ρ (u : G) a = a := fun u a => hAU a (u : G) u.2
  -- **Categorical coefficient-eval identity** (the mathematical core): the finite
  -- coefficient bridge `fixedRepMap ((ihomTrivialObjIso C).symm.hom)` composed with
  -- the Hom-fixed / ihom-pre reconciliation `F` and the unit-iso evaluation
  -- `evalZC` is the identity on `C^U`.
  have hcomp :
      (fixedRepMap C ((Rep.ihom (Rep.trivial ℤ G ℤ)).obj C)
            (ihomTrivialObjIso C).symm.hom (U : Subgroup G)
          ≫ ((homFixedRepIso (Rep.trivial ℤ G ℤ) C U htriv).hom
              ≫ (ihomPreIso (trivialQuotInvIso (U : Subgroup G)).symm
                  (Rep.quotientToInvariants C (U : Subgroup G))).hom))
          ≫ (evalZC (Rep.quotientToInvariants C (U : Subgroup G))).hom
        = 𝟙 (Rep.quotientToInvariants C (U : Subgroup G)) := by
    letI : Module ℤ (↑(Rep.quotientToInvariants C (U : Subgroup G))) :=
      (Rep.quotientToInvariants C (U : Subgroup G)).hV2
    letI : Module ℤ (↑((ihom (𝟙_ (Rep ℤ (G ⧸ (U : Subgroup G))))).obj
        (Rep.quotientToInvariants C (U : Subgroup G)))) :=
      ((ihom (𝟙_ (Rep ℤ (G ⧸ (U : Subgroup G))))).obj
        (Rep.quotientToInvariants C (U : Subgroup G))).hV2
    letI : Module ℤ (↑(𝟙_ (Rep ℤ (G ⧸ (U : Subgroup G)))) →ₗ[ℤ]
        ↑(Rep.quotientToInvariants C (U : Subgroup G))) := LinearMap.module
    letI : Module ℤ (↑((ihom (𝟙_ (Rep ℤ G))).obj C)) :=
      ((ihom (𝟙_ (Rep ℤ G))).obj C).hV2
    apply Rep.hom_ext
    refine Representation.IntertwiningMap.ext ?_
    refine LinearMap.ext fun a => ?_
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
      LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply]
    rw [show (evalZC (Rep.quotientToInvariants C (U : Subgroup G)))
          = MonoidalClosed.unitIsoSelf (Rep.quotientToInvariants C (U : Subgroup G)) from rfl,
        unitIsoSelf_hom_factor]
    erw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
    erw [Rep.hom_inv_leftUnitor]
    rw [Representation.Equiv.coe_toIntertwiningMap,
      Representation.TensorProduct.lid_symm_apply]
    conv_lhs => rw [← Representation.IntertwiningMap.toLinearMap_apply]
    erw [Rep.ihom_ev_app_hom, TensorProduct.uncurry_apply]
    simp only [LinearMap.flip_apply, LinearMap.id_coe, id_eq]
    erw [ihomPreIso_hom_hom_apply]
    apply Subtype.ext
    rw [homFixedRepIso_hom_hom_apply_coe, fixedRepMap_val, Rep.hom_id,
      Representation.IntertwiningMap.id_apply]
    -- **Remaining elementary obligation** (fully reduced by all the categorical eval
    -- machinery above): the unit map `(ihomTrivialObjIso C).symm.hom =
    -- (MonoidalClosed.unitIsoSelf C).inv`, applied to `↑a` to give the internal-hom
    -- vector `z ↦ z • ↑a`, evaluated at the transported point `↑point = 1`, returns
    -- `↑a`.  Mathematically `(unitIsoSelf C).inv = curry (λ_ C).hom` so its functional
    -- is `z ↦ z • c` and at `1` gives `c` (mirrors
    -- `zdualAugmentationHom_eq_normElementHom`'s `hcurry`/`hunit`).  The only blocker
    -- is the ModuleCat/ℤ instance diamond (`AddCommGroup.toIntModule ↑C` vs `C.hV2`)
    -- on the final `1 • ↑a` / `smulRight` step; see child task for the diamond-free
    -- statement.
    have hcurry : (MonoidalClosed.unitIsoSelf C).inv
        = MonoidalClosed.curry (λ_ C).hom := by
      have e1 : (MonoidalClosed.unitIsoSelf C).inv
          = (CategoryTheory.conjugateEquiv (Adjunction.id (C := Rep ℤ G))
              (ihom.adjunction (𝟙_ (Rep ℤ G))) (leftUnitorNatIso (Rep ℤ G)).hom).app C := by
        simp only [MonoidalClosed.unitIsoSelf, Iso.symm_inv,
          MonoidalClosed.unitNatIso, Iso.app_hom, conjugateIsoEquiv_apply_hom]
      have hinv_coev : (MonoidalClosed.unitIsoSelf C).inv
          = (ihom.coev (𝟙_ (Rep ℤ G))).app C ≫
              (ihom (𝟙_ (Rep ℤ G))).map (λ_ C).hom := by
        rw [e1, conjugateEquiv_apply_app]
        simp only [ihom.ihom_adjunction_unit, leftUnitorNatIso_hom_app, Adjunction.id_counit,
          NatTrans.id_app, Functor.id_obj]
        show (ihom.coev (𝟙_ (Rep ℤ G))).app C ≫
            (ihom (𝟙_ (Rep ℤ G))).map (λ_ C).hom ≫
              (ihom (𝟙_ (Rep ℤ G))).map (𝟙 C) =
          (ihom.coev (𝟙_ (Rep ℤ G))).app C ≫
            (ihom (𝟙_ (Rep ℤ G))).map (λ_ C).hom
        rw [CategoryTheory.Functor.map_id, Category.comp_id]
      rw [hinv_coev, MonoidalClosed.curry_eq]
    have hbridge : (ihomTrivialObjIso C).symm.hom
        = MonoidalClosed.curry (λ_ C).hom := hcurry
    clear hcurry
    rw [hbridge, ← MonoidalClosed.homEquiv_apply_eq, Rep.homEquiv_def]
    -- Pin the ambient ℤ-module on `↑C` to `C.hV2` so that the internal-hom carrier's
    -- `LinearMap.module`/`SMulCommClass` instances are inferred consistently, avoiding
    -- the `AddCommGroup.toIntModule` vs `C.hV2` diamond during the reduction below.
    letI : Module ℤ (↑C) := C.hV2
    haveI : SMulCommClass ℤ ℤ (↑C) := inferInstance
    letI : Module ℤ (↑((Rep.trivial ℤ G ℤ).ihom.obj C)) :=
      ((Rep.trivial ℤ G ℤ).ihom.obj C).hV2
    -- The internal-hom carrier's ℤ-module is the pre-built `.hV2` (defeq
    -- `LinearMap.module`); using it directly avoids the `SMulCommClass` synthesis
    -- that a bare `LinearMap.module` would trigger.
    letI : Module ℤ (↑(𝟙_ (Rep ℤ G)) →ₗ[ℤ] ↑C) :=
      ((Rep.trivial ℤ G ℤ).ihom.obj C).hV2
    erw [Rep.tensorHomEquiv_apply]
    rw [← Representation.IntertwiningMap.toLinearMap_apply]
    erw [Rep.hom_ofHom]
    dsimp only [Representation.IntertwiningMap.toLinearMap]
    simp only [Rep.hom_hom_leftUnitor]
    -- Goal: `((curry ↑(TensorProduct.lid ℤ ↑C)).flip ↑a) point = ↑a`.  `flip`/`curry`
    -- are definitional, so reduce to `lid (point ⊗ ↑a)` and evaluate.
    change (TensorProduct.lid ℤ (↑C)) ((_ : ℤ) ⊗ₜ[ℤ] (↑a : C)) = ↑a
    rw [TensorProduct.lid_tmul]
    -- The transported evaluation point is defeq `(1 : ℤ)`; rewrite it to `1`
    -- (keeping the goal's ℤ-smul instance on `↑C`) and close with `one_smul`.
    rw [show (↑((Hom.hom (trivialQuotInvIso (U.toOpenSubgroup : Subgroup G)).symm.hom).toLinearMap
      (1 : ℤ)) : ℤ) = (1 : ℤ) from rfl]
    exact @one_smul ℤ (↑C) _ (C.hV2.toDistribMulAction.toMulAction) (↑a)
  -- **Key identity**: `domainEvalBridge.hom` sends the finite coefficient image of
  -- `tateZeroπ x` to the bare norm-quotient class `NQ.hom (tateZeroπ x)`.  The three
  -- finite coefficient-functoriality maps collapse to the identity via `hcomp`.
  have key :
      (domainEvalBridge U hAU).hom.hom
          (((_root_.tateCohomologyFunctor 0).map
              (fixedRepMap C ((Rep.ihom (Rep.trivial ℤ G ℤ)).obj C)
                (ihomTrivialObjIso C).symm.hom (U : Subgroup G))).hom
            ((tateZeroπ (Rep.quotientToInvariants C (U : Subgroup G))).hom
              ((fixedInvariantsEquiv C (U : Subgroup G)).symm x)))
        = (CFT.Foundations.tateCohomologyIsoNormQuotient
            (Rep.quotientToInvariants C (U : Subgroup G))).hom.hom
            ((tateZeroπ (Rep.quotientToInvariants C (U : Subgroup G))).hom
              ((fixedInvariantsEquiv C (U : Subgroup G)).symm x)) := by
    have hz := ConcreteCategory.congr_hom
      (congrArg (fun m => (_root_.tateCohomologyFunctor 0).map m) hcomp)
      ((tateZeroπ (Rep.quotientToInvariants C (U : Subgroup G))).hom
        ((fixedInvariantsEquiv C (U : Subgroup G)).symm x))
    simp only [Functor.map_comp, CategoryTheory.Functor.map_id, ModuleCat.hom_comp,
      LinearMap.comp_apply, ModuleCat.id_apply] at hz
    simp only [domainEvalBridge, tateZeroNormIso, tateZeroEvalIso, Iso.trans_hom,
      Functor.mapIso_hom, _root_.tateCohomologyFunctor, Functor.map_comp,
      ModuleCat.hom_comp, LinearMap.comp_apply]
    exact congrArg (CFT.Foundations.tateCohomologyIsoNormQuotient
      (Rep.quotientToInvariants C (U : Subgroup G))).hom.hom hz
  -- Assemble: `domainEvalSrc` is `domainEvalBridge.inv` of the norm-quotient class
  -- of `tateH0Class = tateZeroπ`; `key` inverts the bridge.
  rw [domainEvalSrc, CFT.ProfiniteCup.tateH0Class_eq_tateZeroπ, ← key,
    ModuleCat.inv_hom_apply]

/-- **STEP C domain reconciliation** (`class-formations-10-1-2-3-1`).

The `U`-coordinate of the coefficient bridge `bridge = tateProfiniteMapIso
(ihomTrivialObjIso C).symm 0` composed with the degree-`0` projection
`proj x = (tateProfiniteZeroInvLimIso C).inv (tateZeroDiagLinear C x)` reads the
invariant `x ∈ C^G = classInv C` as the STEP B domain source
`domainEvalSrc U hAU x ∈ Ĥ⁰(G/U, Hom(ℤ,C)^U)`.

Proof route (deferred to `class-formations-10-1-2-3-1`): the coefficient
functoriality `tateProfiniteMap_comp_π` moves `tateProfiniteπ (Hom(ℤ,C)) 0 U ∘
bridge` to `(tateCohomologyFunctor 0).map (fixedRepMap …) ∘ tateProfiniteπ C 0 U`;
the domain-projection restriction `tateProfiniteπ_proj_eq_tateZeroπ`
(`class-formations-10-1-1`) reads `tateProfiniteπ C 0 U (proj x)` as the finite
`H⁰`-projection `tateZeroπ (Rep.quotientToInvariants C U) ((fixedInvariantsEquiv C U).symm x)`; and
the finite coefficient iso (`fixedRepMap` of `ihomTrivialObjIso C`, i.e.
`Hom(ℤ,C)^U ≅ C^U`) reconciles that with `domainEvalSrc`, whose defining
`domainEvalBridge` is the finite coefficient-eval / norm-quotient package. -/
-- blueprint.tex cf:rec (i) / tn:nakayama-tate (STEP C domain reconciliation, A = ℤ, i = 0)
theorem tateProfiniteπ_bridge_proj_eq_domainEvalSrc
    (fm : FormationModule C) (U : OpenNormalSubgroup G)
    (hAU : IsFixedBy (Rep.trivial ℤ G ℤ) (U : Subgroup G))
    (x : classInv C) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    tateProfiniteπ ((Rep.ihom (Rep.trivial ℤ G ℤ)).obj C) 0 (le_refl 0) U
        ((tateProfiniteMapIso (ihomTrivialObjIso C).symm 0).hom.hom
          ((tateProfiniteZeroInvLimIso C).inv.hom (tateZeroDiagLinear C x)))
      = domainEvalSrc U hAU x := by
  letI : (U : Subgroup G).Normal := U.isNormal'
  -- **Step 1 (profinite coefficient functoriality).**  Apply
  -- `tateProfiniteMap_comp_π` to the coefficient map `f = (ihomTrivialObjIso C).symm.hom`
  -- (recall `(tateProfiniteMapIso (ihomTrivialObjIso C).symm 0).hom = tateProfiniteMap C _ f 0`)
  -- evaluated at the degree-`0` projection `proj x`.
  have h1 := congrArg
    (fun m : tateProfinite C 0 ⟶ _ => m.hom
      ((tateProfiniteZeroInvLimIso C).inv.hom (tateZeroDiagLinear C x)))
    (tateProfiniteMap_comp_π C ((Rep.ihom (Rep.trivial ℤ G ℤ)).obj C)
      (ihomTrivialObjIso C).symm.hom 0 (le_refl 0) U)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  -- **Step 2 (domain-projection restriction).**  `tateProfiniteπ_proj_eq_tateZeroπ`
  -- reads the `C`-side projection as the finite `H⁰`-projection.
  calc tateProfiniteπ ((Rep.ihom (Rep.trivial ℤ G ℤ)).obj C) 0 (le_refl 0) U
          ((tateProfiniteMapIso (ihomTrivialObjIso C).symm 0).hom.hom
            ((tateProfiniteZeroInvLimIso C).inv.hom (tateZeroDiagLinear C x)))
        = ((_root_.tateCohomologyFunctor 0).map
            (fixedRepMap C ((Rep.ihom (Rep.trivial ℤ G ℤ)).obj C)
              (ihomTrivialObjIso C).symm.hom (U : Subgroup G))).hom
            ((tateProfiniteπ C 0 (le_refl (0 : ℤ)) U).hom
              ((tateProfiniteZeroInvLimIso C).inv.hom (tateZeroDiagLinear C x))) := h1
      _ = ((_root_.tateCohomologyFunctor 0).map
            (fixedRepMap C ((Rep.ihom (Rep.trivial ℤ G ℤ)).obj C)
              (ihomTrivialObjIso C).symm.hom (U : Subgroup G))).hom
            ((tateZeroπ (Rep.quotientToInvariants C (U : Subgroup G))).hom
              ((fixedInvariantsEquiv C (U : Subgroup G)).symm x)) := by
          rw [tateProfiniteπ_proj_eq_tateZeroπ C U x]
      _ = domainEvalSrc U hAU x :=
          tateCohMap_fixedRepMap_tateZeroπ_eq_domainEvalSrc U hAU x

open scoped Classical in
/-- **STEP C final assembly (`class-formations-10-1-2-3`).**

For a layer `U : OpenNormalSubgroup G` (with `hAU : (ℤ)^U = ℤ` on the trivializing
subsystem) and an invariant `x ∈ C^G = classInv C`, the degree-`0` profinite
Nakayama–Tate iso `nakayamaTateProfinite (Rep.trivial ℤ G ℤ) isDiscrete_trivialZ
fm 0`, applied to the coefficient bridge of the projection of `x`, read on the
layer `U` via the A-side codomain leg `aLayerPontryaginDualLeg (Rep.trivial ℤ G ℤ)
(2 - 0) U` and the codomain identification `cofinalCodomainBridge U hAU`, equals
the finite-layer reciprocity map `recLayerHom fm U x`.

This is the middle square `nak ∘ bridge` restricts to `ρ_{G/U}⁻¹` (`def:finrec-rec`)
consumed by `class-formations-10-1-4` (`abelianizedProj_recNakayamaMul`). -/
-- blueprint.tex cf:nakayama-tate-profinite, cf:rec-agrees-nakayama (STEP C middle square)
theorem cofinalCodomainBridge_aLayerPontryaginDualLeg_nakayamaTateProfinite_bridge_proj
    (fm : FormationModule C) (U : OpenNormalSubgroup G)
    (hAU : IsFixedBy (Rep.trivial ℤ G ℤ) (U : Subgroup G))
    (x : classInv C) :
    letI := aSideTopology (Rep.trivial ℤ G ℤ) (2 - 0)
    cofinalCodomainBridge U hAU
        (aLayerPontryaginDualLeg (Rep.trivial ℤ G ℤ) (2 - 0) (by omega) U
          (Additive.toMul (nakayamaTateProfinite (Rep.trivial ℤ G ℤ) isDiscrete_trivialZ fm 0
            ((tateProfiniteMapIso (ihomTrivialObjIso C).symm 0).hom.hom
              ((tateProfiniteZeroInvLimIso C).inv.hom (tateZeroDiagLinear C x))))))
      = Multiplicative.ofAdd (recLayerHom fm U x) := by
  letI := aSideTopology (Rep.trivial ℤ G ℤ) (2 - 0)
  classical
  -- STEP A applied on the cofinal trivializing object `V = ⟨U, hAU⟩`.
  have stepA := aLayerPontryaginDualLeg_nakayamaTateProfiniteNonpos (Rep.trivial ℤ G ℤ)
    isDiscrete_trivialZ fm 0 (le_refl 0)
    (⟨U, hAU⟩ : (trivializingProperty (Rep.trivial ℤ G ℤ)).FullSubcategory)
    ((tateProfiniteMapIso (ihomTrivialObjIso C).symm 0).hom.hom
      ((tateProfiniteZeroInvLimIso C).inv.hom (tateZeroDiagLinear C x)))
  calc cofinalCodomainBridge U hAU
          (aLayerPontryaginDualLeg (Rep.trivial ℤ G ℤ) (2 - 0) (by omega) U
            (Additive.toMul (nakayamaTateProfinite (Rep.trivial ℤ G ℤ) isDiscrete_trivialZ fm 0
              ((tateProfiniteMapIso (ihomTrivialObjIso C).symm 0).hom.hom
                ((tateProfiniteZeroInvLimIso C).inv.hom (tateZeroDiagLinear C x))))))
      = cofinalCodomainBridge U hAU
          (cofinalHomSideNonposLayerPontryaginEquiv (Rep.trivial ℤ G ℤ)
            isDiscrete_trivialZ fm 0 (le_refl 0) U hAU
            (tateProfiniteπ ((Rep.ihom (Rep.trivial ℤ G ℤ)).obj C) 0 (le_refl 0) U
              ((tateProfiniteMapIso (ihomTrivialObjIso C).symm 0).hom.hom
                ((tateProfiniteZeroInvLimIso C).inv.hom (tateZeroDiagLinear C x))))) := by
        -- reduce `nakayamaTateProfinite … 0 = nakayamaTateProfiniteNonpos … 0 (le_refl 0)`
        rw [show (nakayamaTateProfinite (Rep.trivial ℤ G ℤ) isDiscrete_trivialZ fm 0)
              = nakayamaTateProfiniteNonpos (Rep.trivial ℤ G ℤ) isDiscrete_trivialZ fm 0
                  (le_refl 0) from by rw [nakayamaTateProfinite]; exact dif_pos (le_refl 0)]
        exact congrArg (cofinalCodomainBridge U hAU) stepA
    _ = cofinalCodomainBridge U hAU
          (cofinalHomSideNonposLayerPontryaginEquiv (Rep.trivial ℤ G ℤ)
            isDiscrete_trivialZ fm 0 (le_refl 0) U hAU
            (domainEvalSrc U hAU x)) := by
        rw [tateProfiniteπ_bridge_proj_eq_domainEvalSrc fm U hAU x]
    _ = Multiplicative.ofAdd (recLayerHom fm U x) :=
        cofinalCodomainBridge_cofinalHomSideNonposLayerPontryaginEquiv_domainEvalSrc
          fm U hAU x

end CFT.ClassFormations
