/-
Copyright (c) 2024 ff-core. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.Reciprocity

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposStepC

public import CFT.RepresentationTheory.Homological.ContCohomology.HMinusTwoAbelianization


/-!
# `cf:rec-agrees-nakayama` / `cf:rec-surjective` (assembly)

This file assembles the finite-layer agreement of the degree-`0` profinite
Tate–Nakayama duality map `Φ = recNakayamaMap fm` with the reciprocity
homomorphism `rec fm` and, from it, surjectivity of `rec` for level-compact `C`.

The single finite-layer square `abelianizedProj_recNakayamaMul`
(`cf:rec-agrees-nakayama`, finite layer) chains the three restriction squares
landed by the children of `class-formations-10-1`:

* domain (`class-formations-10-1-1`,
  `tateProfiniteπ_proj_eq_tateZeroπ` — consumed inside STEP C);
* middle `nak ∘ bridge` (`class-formations-10-1-2-3`,
  `cofinalCodomainBridge_aLayerPontryaginDualLeg_nakayamaTateProfinite_bridge_proj`);
* codomain `hab` (`class-formations-10-1-3`,
  `abelianizedProj_hTwoZPontryaginDualIsoAbelianization`).

Because the middle-square lemma lives in `CofinalLayerHomTNNonposStepC.lean`
(which imports `Reciprocity.lean`), these three assembled theorems cannot live in
`Reciprocity.lean` itself without a cyclic import; they were moved here, strictly
downstream of both the middle square and the codomain square.

The codomain identifications of the two squares — `layerPontryaginDualMulEquiv G U`
(square `10-1-3`, built from `layerDualAddEquiv`/`hTwoZDualIsoAbelianization`) and
`cofinalCodomainBridge U hAU` (STEP C, built from `tnTargetDual`) — are the two
finite `foundations:H-2-ab` / `def:finrec-rec` duality isos
`H²(G/U,ℤ)^∨ ≅ (G/U)ᵃᵇ`.  Their agreement is the finite-group coherence
`layerPontryaginDualMulEquiv_eq_cofinalCodomainBridge`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep groupCohomology
open ContinuousCohomology.profiniteAbelianization
open TateCohomology (Zrep)

namespace ClassFieldTheory
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The `.hom` of an `eqToIso` between two `ModuleCat.of` differing only in the
(`Subsingleton`) `Module ℤ` instance acts as the identity on elements. -/
private theorem char_eqToIso_hom_apply {A : Type} [AddCommGroup A] {m1 m2 : Module ℤ A}
    (h : @ModuleCat.of ℤ _ A _ m1 = @ModuleCat.of ℤ _ A _ m2) (z : A) :
    (ConcreteCategory.hom (eqToIso h).hom) z = z := by
  have hm : m1 = m2 := Subsingleton.elim _ _
  subst hm
  rfl

set_option linter.unusedDecidableInType false in
omit [TotallyDisconnectedSpace G] in
open ContinuousCohomology in
/-- **Forward evaluation of `tnTargetDual`.**  Unfolds `tnTargetDual` (an
`eqToIso`-mediated `CharacterModule.congr` of the Tate–group comparison composed
with `hTwoZDualIsoAbelianization`) applied to a character `d`, down to
`hTwoZDualIsoAbelianization` of the transported character. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), forward eval of tnTargetDual
private theorem tnTargetDual_toAddEquiv_apply_eval
    (U : OpenNormalSubgroup G) [(U : Subgroup G).Normal]
    [Finite (G ⧸ (U : Subgroup G))] [DecidableEq (G ⧸ (U : Subgroup G))]
    (d : CharacterModule
      (tateCohomology (Zrep (G := G ⧸ (U : Subgroup G))) 2)) :
    (ClassFieldTheory.tnTargetDual (G := G ⧸ (U : Subgroup G))).toLinearEquiv.toAddEquiv d
      = (TateCohomology.hTwoZDualIsoAbelianization (G ⧸ (U : Subgroup G))).hom
          (CharacterModule.congr
            (TateCohomology.tateCohomologyIsoGroupCohomology
              (Zrep (G := G ⧸ (U : Subgroup G))) 2).toLinearEquiv d) := by
  change (ConcreteCategory.hom
      (ClassFieldTheory.tnTargetDual (G := G ⧸ (U : Subgroup G))).hom) d = _
  simp only [ClassFieldTheory.tnTargetDual, Iso.trans_hom, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearEquiv.toModuleIso_hom, ConcreteCategory.hom_ofHom]
  rw [char_eqToIso_hom_apply, char_eqToIso_hom_apply]
  rfl

omit [TotallyDisconnectedSpace G] in
open ContinuousCohomology in
-- `(AddMonoidHom.comp ?g ?f) ?x` / `CharacterModule.dual` carrier seams in the
-- pointwise comparison are `default`-defeq only.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Coherence of the two finite layer duality isos.**  The codomain
identification `layerPontryaginDualMulEquiv G U` used by the `hab`-restriction
square (`class-formations-10-1-3`, built from `layerDualAddEquiv` /
`hTwoZDualIsoAbelianization`) agrees with the codomain identification
`cofinalCodomainBridge U hAU` used by the `nak ∘ bridge`-restriction square
(STEP C, `class-formations-10-1-2-3`, built from `tnTargetDual`).  Both are the
finite `foundations:H-2-ab` / `def:finrec-rec` duality `H²(G/U,ℤ)^∨ ≅ (G/U)ᵃᵇ`.

Proof: both sides factor through the shared `(characterModulePontryaginDualEquiv
_).symm` and end in `hTwoZDualIsoAbelianization (G/U)`.  The LHS route
(`layerPontryaginDualMulEquiv_apply`) precomposes with `layerCohAddEquiv.symm`
(built from `layerRepIso`); the RHS route unfolds `cofinalCodomainBridge`,
collapses the `pontryaginDualLayerCongr` / `characterModulePontryaginDualEquiv`
round-trip, and evaluates `tnTargetDual` forward.  The two transported
characters agree because `layerRepIso = trivialQuotInvIso` (definitionally) and
the `Ĥ² ↔ H²` Tate comparison round-trips. -/
-- blueprint.tex foundations:H-2-ab, tn:nakayama-tate, def:finrec-rec
-- (agreement of the two finite layer duality isos)
theorem layerPontryaginDualMulEquiv_eq_cofinalCodomainBridge
    (U : OpenNormalSubgroup G)
    (hAU : IsFixedBy (Rep.trivial ℤ G ℤ) (U : Subgroup G))
    (y : PontryaginDual
      (Multiplicative ↑((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)))) :
    layerPontryaginDualMulEquiv G U y = cofinalCodomainBridge U hAU y := by
  -- Length (~65 lines): necessary as written.  A fifth is instance/`set` setup that pins the
  -- layer's `Fintype`/`DecidableEq` and the folded layer object so that the internal isos of
  -- `cofinalCodomainBridge` are matched syntactically; the rest normalises both sides to
  -- `hTwoZDualIsoAbelianization` of a transported character (`hLHS`, `hRHS`) and compares the
  -- two coefficient collapses pointwise.  Extraction: `hRHS` is an evaluation lemma of
  -- `cofinalCodomainBridge` and would belong in `CofinalLayerHomTNNonposStepC` next to its
  -- definition; it has this single consumer, so it stays local.  Not circular; the only
  -- shortcut left is the `layerRepIso = trivialQuotInvIso` identification (a declared seam).
  classical
  let : (U : Subgroup G).Normal := U.isNormal'
  have hFin : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.isOpen
  let : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  let : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
  have : Finite (Group.Abelianization (G ⧸ (U : Subgroup G))) := Quotient.finite _
  -- The `Ĥ² ↔ H²` Tate comparison and the layer coefficient-collapse iso `eCoh`,
  -- with the *folded* layer object as domain (so the layer topology instance is
  -- found), matching the internal isos of `cofinalCodomainBridge`.
  set cmp := TateCohomology.tateCohomologyIsoGroupCohomology
    (Zrep (G := G ⧸ (U : Subgroup G))) 2 with hcmp
  let eCoh : (finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U) ≅
      tateCohomology (Zrep (G := G ⧸ (U : Subgroup G))) 2 :=
    (groupCohomology.functor ℤ (G ⧸ (U : Subgroup G)) 2).mapIso
        (trivialQuotInvIso (U : Subgroup G)) ≪≫ cmp.symm
  -- **LHS in `hTwoZDualIsoAbelianization` form** (`layerPontryaginDualMulEquiv_apply`).
  have hLHS : layerPontryaginDualMulEquiv G U y
      = (TateCohomology.hTwoZDualIsoAbelianization (G ⧸ U.toSubgroup)).hom
          (((characterModulePontryaginDualEquiv
              ↑((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U))).symm y).toAdd.comp
            (layerCohAddEquiv G U).symm.toAddMonoidHom) := by
    rw [layerPontryaginDualMulEquiv_apply]; rfl
  -- **RHS in `hTwoZDualIsoAbelianization` form.**  Unfold `cofinalCodomainBridge`
  -- (its `exact` term, by `rfl`), collapse the `pontryaginDualLayerCongr`/
  -- `characterModulePontryaginDualEquiv` round-trip, and apply the forward
  -- evaluation of `tnTargetDual`.
  have hRHS : cofinalCodomainBridge U hAU y
      = (TateCohomology.hTwoZDualIsoAbelianization (G ⧸ (U : Subgroup G))).hom
          (CharacterModule.congr cmp.toLinearEquiv
            (CharacterModule.dual eCoh.symm.hom.hom
              (((characterModulePontryaginDualEquiv
                  ↑((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U))).symm
                    y).toAdd))) := by
    have hApp : cofinalCodomainBridge U hAU y
        = AddEquiv.toMultiplicative
            (ClassFieldTheory.tnTargetDual
              (G := G ⧸ (U : Subgroup G))).toLinearEquiv.toAddEquiv
            ((characterModulePontryaginDualEquiv _).symm
              ((pontryaginDualLayerCongr eCoh).symm y)) := rfl
    rw [hApp, pontryaginDualLayerCongr_symm, pontryaginDualLayerCongr_eq_charDual_congr,
      MulEquiv.symm_apply_apply]
    exact tnTargetDual_toAddEquiv_apply_eval U _
  rw [hLHS, hRHS]
  -- Reduce to equality of the two transported characters on `H²(G/U, ℤ)`.
  congr 1
  -- Both characters send `z` to `c (c1.inv z)`; compute pointwise.
  refine AddMonoidHom.ext fun z => ?_
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
    CharacterModule.congr, LinearEquiv.coe_ofLinearMap, CharacterModule.dual_apply]
  -- Both sides are `c` applied to a coefficient-collapse image of `z`; match them.
  congr 1
  -- `layerCohAddEquiv.symm z = c1.inv z` (as `layerRepIso = trivialQuotInvIso`) and
  -- `eCoh.symm.hom (cmp.symm z) = c1.inv (cmp.hom (cmp.symm z)) = c1.inv z`.
  change ((groupCohomology.functor ℤ (G ⧸ U.toSubgroup) 2).mapIso
      (ContinuousCohomology.layerRepIso G U)).symm.hom.hom z
      = ((groupCohomology.functor ℤ (G ⧸ (U : Subgroup G)) 2).mapIso
          (trivialQuotInvIso (U : Subgroup G)) ≪≫ cmp.symm).symm.hom.hom
          (cmp.toLinearEquiv.symm z)
  rw [(rfl : ContinuousCohomology.layerRepIso G U = trivialQuotInvIso (U : Subgroup G))]
  simp only [Iso.trans_symm, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom,
    ModuleCat.hom_comp, LinearMap.comp_apply, Iso.toLinearEquiv_symm, Iso.toLinearEquiv_apply]
  congr 1
  exact (cmp.inv_hom_id_apply z).symm

open ContinuousCohomology in
/-- **Layer coordinate of the duality map `Φ` (`cf:rec-agrees-nakayama`, finite
layer).**  The `U`-component of the cone map applied to the degree-0 profinite
Tate–Nakayama duality map `Φ = recNakayamaMap fm` equals the finite-layer
reciprocity map `rec_{G/U} x = recLayerHom fm U x`.

This is the genuine finite-layer agreement content of `cf:rec-agrees-nakayama`:
under the coefficient bridge `Hom(ℤ,C) ≅ C`, the degree-0 profinite
Nakayama–Tate iso restricts on the layer `U` to the finite Nakayama–Tate iso
(`tn:nakayama-tate`), which by `def:finrec-rec` is `ρ_{G/U}⁻¹`
(STEP C, `cofinalCodomainBridge_aLayerPontryaginDualLeg_nakayamaTateProfinite_bridge_proj`);
the profinite `foundations:H-2-ab` iso `Θ²(G,ℤ)^∨ ≅ Gᵃᵇ` restricts on `U` to the
finite `foundations:H-2-ab` iso `H²(G/U,ℤ)^∨ ≅ (G/U)ᵃᵇ`
(`abelianizedProj_hTwoZPontryaginDualIsoAbelianization`); and the two finite
layer duality isos agree
(`layerPontryaginDualMulEquiv_eq_cofinalCodomainBridge`). -/
-- blueprint.tex cf:rec-agrees-nakayama (finite-layer agreement `proj_U ∘ Φ = rec_{G/U}`)
theorem abelianizedProj_recNakayamaMul {C : Rep ℤ G} (fm : FormationModule C)
    (hlc : IsLevelCompact C) (U : OpenNormalSubgroup G) (x : classInv C) :
    abelianizedProj G U (Additive.toMul (recNakayamaMap fm x))
      = Additive.toMul (recLayerHom fm U x) := by
  -- `hlc` is part of port-source's statement but not used by this finite-layer proof (binder
  -- names are compared by the signature diff, so it cannot become `_hlc`).
  have _ := hlc
  classical
  let := homTateTopologyAll (Rep.trivial ℤ G ℤ) isDiscrete_trivialZ fm 0
  let := aSideTopology (Rep.trivial ℤ G ℤ) (2 - 0)
  let := ContinuousCohomology.hTwoProfiniteZTopology G
  -- The trivial representation is fixed by every subgroup.
  have hAU : IsFixedBy (Rep.trivial ℤ G ℤ) (U : Subgroup G) := fun a g _ => rfl
  -- The layer character `χ = toMul (nak (bridge (proj x)))`.
  set χ := Additive.toMul
      (nakayamaTateProfinite (Rep.trivial ℤ G ℤ) isDiscrete_trivialZ fm 0
        ((tateProfiniteMapIso (ihomTrivialObjIso C).symm 0).hom.hom
          ((tateProfiniteZeroInvLimIso C).inv.hom (tateZeroDiagLinear C x)))) with hχ
  -- `toMul (Φ x) = hab (nak (bridge (proj x)))` unfolds to the profinite
  -- `foundations:H-2-ab` iso applied to `χ`.
  have hφ : Additive.toMul (recNakayamaMap fm x)
      = hTwoZPontryaginDualIsoAbelianization G χ := rfl
  rw [hφ, abelianizedProj_hTwoZPontryaginDualIsoAbelianization G U χ,
    layerPontryaginDualMulEquiv_eq_cofinalCodomainBridge U hAU
      (finiteLayerPontryaginDualLeg G U χ)]
  -- The two dual layer legs coincide (defeq); STEP C then closes the goal.
  exact cofinalCodomainBridge_aLayerPontryaginDualLeg_nakayamaTateProfinite_bridge_proj
    fm U hAU x

open ContinuousCohomology in
/-- **`cf:rec-agrees-nakayama` (HEADLINE).**  For a level-compact class formation
`(G, C)`, the degree-0 profinite Tate–Nakayama duality map
`Φ = recNakayamaMap fm : C^G → Gᵃᵇ` **equals** the assembled reciprocity
homomorphism `rec fm : C^G → Gᵃᵇ` of `cf:rec`.

Proof (`prop:profinite-cup-deflation-cup` + universal property of
`Gᵃᵇ = varprojlim_U (G/U)ᵃᵇ`).  Both `Φ` and `rec` land in the profinite
abelianization, which injects into `varprojlim_U (G/U)ᵃᵇ` via the cone map
(`toAbelianizedLimit_injective`); it therefore suffices to check equality on each
finite layer `U`.  There the projection of `rec` is `rec_{G/U}`
(`abelianizedProj_recMul`) and the projection of `Φ` is also `rec_{G/U}`
(`abelianizedProj_recNakayamaMul`, finite-layer agreement `def:finrec-rec`), so the
two agree coordinatewise, hence agree — the transition-compatibility half being
automatic since both are elements of the same coherent limit. -/
-- blueprint.tex cf:rec-agrees-nakayama (Prop; `Φ = rec`)
-- The `IsLevelCompact C` hypothesis is load-bearing (per seed 009 / SOURCE.md):
-- the blueprint's passage-to-the-limit step invokes `cf:universal-norms-lc` to
-- identify `varprojlim_U π_U` with the concrete projection `proj` realizes.
theorem recNakayamaMap_eq_rec {C : Rep ℤ G} (fm : FormationModule C)
    (hlc : IsLevelCompact C) :
    recNakayamaMap fm = rec fm := by
  ext x
  -- Compare in the multiplicative profinite abelianization: it suffices that
  -- `toMul (recNakayamaMap fm x) = toMul (rec fm x) = recMul fm x`.
  have key : Additive.toMul (recNakayamaMap fm x) = recMul fm x := by
    -- Inject into `varprojlim_U (G/U)ᵃᵇ` via the cone map and compare coordinatewise.
    apply toAbelianizedLimit_injective
    apply Subtype.ext
    funext U
    rw [toAbelianizedLimit_val_apply, toAbelianizedLimit_val_apply,
      abelianizedProj_recMul fm U x, abelianizedProj_recNakayamaMul fm hlc U x]
  rw [recMul] at key
  exact Additive.toMul.injective key
/-! ## `cf:rec-surjective`: surjectivity of `rec` for level-compact `C`

For a **level-compact** class formation `(G, C)` (`cf:level-compact`,
`IsLevelCompact`), the reciprocity homomorphism `rec : C^G → Gᵃᵇ` of `cf:rec` is
**surjective**.  The blueprint proof factors `rec` (via `cf:rec-agrees-nakayama`,
`recNakayamaMap_eq_rec`) as the composite

  `Φ : C^G ↠ Θ⁰(G,C) ≃ Gᵃᵇ`,

where the first arrow `C^G ↠ Θ⁰(G,C) = C^G / N_G C` is the quotient projection
— surjective because `C` is level-compact (`cf:universal-norms-lc`,
`universalNorms_limit_surjective`; the module-side onto-ness of
`varprojlim_U C^U → N_G C`) — and the second arrow is the degree-0 profinite
Nakayama–Tate duality isomorphism at `A = ℤ`, `i = 0`
(`cf:nakayama-tate-profinite`) composed with the profinite `foundations:H-2-ab`
identification `Θ²(G,ℤ)^∨ ≅ Gᵃᵇ`.  A surjection followed by an isomorphism is
surjective, so `rec` is surjective. -/

/-- **`cf:rec-surjective` (HEADLINE, Corollary).**  If `(G, C)` is a class
formation with `C` **level-compact** (`IsLevelCompact C`, `cf:level-compact`),
then the reciprocity homomorphism `rec fm : C^G → Gᵃᵇ` of `cf:rec` is
**surjective**.

The proof applies `cf:nakayama-tate-profinite` at `A = ℤ`, `i = 0` (using
`Hom(ℤ,C) ≅ C`), the profinite `foundations:H-2-ab` identification
`Θ²(G,ℤ)^∨ ≅ Gᵃᵇ`, and `cf:universal-norms-lc` for the level-compact quotient
projection `C^G ↠ Θ⁰(G,C)` being onto, then identifies the composite with `rec`
via `cf:rec-agrees-nakayama` (`recNakayamaMap_eq_rec`).  Deferred to
`class-formations-11`. -/
-- blueprint.tex cf:rec-surjective (Cor; rec : C^G → Gᵃᵇ surjective for level-compact C)
-- Deps: cf:nakayama-tate-profinite, cf:level-compact, cf:universal-norms, cf:rec,
-- prop:profinite-cup-deflation-cup, tn:nakayama-tate, def:finrec-rec,
-- cf:rec-agrees-nakayama.
theorem rec_surjective {C : Rep ℤ G} (fm : FormationModule C)
    (hlc : IsLevelCompact C) :
    Function.Surjective (rec fm) := by
  -- `cf:rec-agrees-nakayama`: for level-compact `C`, `rec fm = Φ = recNakayamaMap fm`.
  rw [← recNakayamaMap_eq_rec fm hlc]
  -- Bring the blueprint-convention degree-split topology instances (used to state
  -- `nak` and `hab`) into tactic scope, matching the `letI`s inside `recNakayamaMap`.
  let := homTateTopologyAll (Rep.trivial ℤ G ℤ) isDiscrete_trivialZ fm 0
  let := aSideTopology (Rep.trivial ℤ G ℤ) (2 - 0)
  let := ContinuousCohomology.hTwoProfiniteZTopology G
  change Function.Surjective (recNakayamaMap fm)
  -- `Φ = hab ∘ nak ∘ bridge ∘ proj`, where `hab` (`foundations:H-2-ab`), `nak`
  -- (`cf:nakayama-tate-profinite` at `A = ℤ`, `i = 0`) and `bridge` (coefficient
  -- iso `Hom(ℤ,C) ≅ C`) are isomorphisms, and
  -- `proj = (tateProfiniteZeroInvLimIso C).inv ∘ tateZeroDiagLinear C` is the
  -- level-compact quotient projection `C^G ↠ Θ⁰(G,C)`, surjective by
  -- `cf:universal-norms-lc` (`tateZeroDiagLinear_surjective`) composed with an iso.
  unfold recNakayamaMap
  -- Surjectivity of an `AddMonoidHom` composite reduces to that of each factor.
  have hcomp : ∀ {X Y Z : Type} [AddZeroClass X] [AddZeroClass Y] [AddZeroClass Z]
      {f : Y →+ Z} {g : X →+ Y}, Function.Surjective f → Function.Surjective g →
      Function.Surjective (f.comp g) := by
    intro X Y Z _ _ _ f g hf hg
    rw [AddMonoidHom.coe_comp]; exact hf.comp hg
  refine hcomp ?_ (hcomp ?_ (hcomp ?_ (hcomp ?_ (tateZeroDiagLinear_surjective C hlc))))
  · -- `hab`: `foundations:H-2-ab` iso `Θ²(G,ℤ)^∨ ≅ Gᵃᵇ`.
    rw [AddEquiv.coe_toAddMonoidHom]; exact EquivLike.surjective _
  · -- `nak`: `cf:nakayama-tate-profinite` at `A = ℤ`, `i = 0`.
    exact (nakayamaTateProfinite (Rep.trivial ℤ G ℤ) isDiscrete_trivialZ fm 0).surjective
  · -- `bridge`: coefficient functoriality iso `Θ⁰(G,C) ≅ Θ⁰(G, Hom(ℤ,C))`.
    rw [LinearMap.toAddMonoidHom_coe]
    exact (CategoryTheory.ConcreteCategory.bijective_of_isIso
      (tateProfiniteMapIso (ihomTrivialObjIso C).symm 0).hom).surjective
  · -- `(tateProfiniteZeroInvLimIso C).inv`: iso factor of the projection `proj`.
    rw [LinearMap.toAddMonoidHom_coe]
    exact (CategoryTheory.ConcreteCategory.bijective_of_isIso
      (tateProfiniteZeroInvLimIso C).inv).surjective
end ClassFieldTheory
