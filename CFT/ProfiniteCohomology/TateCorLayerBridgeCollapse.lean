/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.TateDeflationRestrictionCompat
import CFT.ProfiniteCohomology.TateCorestrictionLimit

/-!
# Tate-level layerBridge / U-corner corestriction collapse

This module provides the strictly **Tate-cohomology** (finite Tate degree
`i : ℤ`, `i ≤ 0`) ingredient of the homology-level layerBridge collapse
(`profinite-cohom-18-5-2-1-3-1-3-1-2-1-1`, phase (a)): it intertwines the
single-corLayer U-corner Tate block

  `isoCorU.hom ≫ tateCor (Rep.quotientToInvariants A U) (corLayerSubgroup H U) i`

(i.e. `tateLayerCor A H U hUH i`) with the iterated-corLayer presentation over the
doubly-layered quotient `(G/V)/(U/V)`, glued through the group-relabel **fold**
`corLayer_compat_layerBridge_fold` and the U-corner corestriction intertwining
`tateLayerCor_cor_Ucorner` (both `tateCor_comp_tateCohomologyIsoOfCompatiblePair`).

The key structural observation (see the task notes) is that the whole collapse
factors as:

* the **corestriction intertwining** `tateInfTrans_cor_Ucorner`: the general
  lemma `tateCor_comp_tateCohomologyIsoOfCompatiblePair` instantiated at the
  third-isomorphism relabel `e := (infTransEquiv V U hVU).symm` and the doubly
  corLayered subgroup `H₂ := corLayerSubgroup (corLayerSubgroup H V) (quotOfQuot V U)`,
  whose pullback `H₂.comap e` is `corLayerSubgroup H U` (the comap bridge
  `comap_corLayerSubgroup_infTransEquiv`); this moves the U-corner `tateCor`
  across the infTrans relabel, producing the iterated `tateCor` and the trailing
  `isoInfG` relabel; **plus**
* a **pure relabel-iso identity** (`tateCorLayerBridge_relabel`) — the Tate image
  of the fold — with no `tateCor` at all, identifying `isoCorU.hom` with the
  composite `LB ≫ isoCorKV.hom ≫ isoInfSub.hom` of the three relabel Tate isos.

The full collapse then glues these two facts:

  `isoCorU.hom ≫ tateCor (Rep.quotientToInvariants A U) (corLayerSubgroup H U) i`
    `= LB ≫ isoCorKV.hom ≫ tateCor(iterated) i ≫ isoInfG.hom`,

by rewriting `isoCorU.hom` with the pure relabel identity and then applying
`tateInfTrans_cor_Ucorner`.

**Status of this module.** The corestriction-intertwining half
(`tateInfTrans_cor_Ucorner`) is fully proved here (a faithful instantiation of
the general finite-group naturality lemma `tateCor_comp_tateCohomologyIsoOfCompatiblePair`).
The remaining pure relabel-iso identity (the Tate image of the fold, no `tateCor`)
and the final glue are still open — see the task notes of
`profinite-cohom-18-5-2-1-3-1-3-1-2-1-1-1` for the verified route.

-- blueprint.tex profinite-cohom:functor-limit (c) — Tate layerBridge/U-corner collapse
-/

open CategoryTheory Rep CFT.Foundations

namespace CFT.ProfiniteCohomology

universe u

section TateCorLayerBridgeCollapse

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G)

/-- The third-isomorphism relabel `G/U ≃* (G/V)/(U/V)`, oriented as the group iso
whose Tate transport is `isoInfG`. -/
noncomputable abbrev einfTrans {V U : Subgroup G} [V.Normal] [U.Normal]
    (hVU : V ≤ U) : (G ⧸ U) ≃* ((G ⧸ V) ⧸ quotOfQuot V U) :=
  haveI : (quotOfQuot V U).Normal :=
    (inferInstance : U.Normal).map (QuotientGroup.mk' V) (QuotientGroup.mk'_surjective V)
  (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm

omit [TotallyDisconnectedSpace G] in
/-- **Corestriction intertwining (U-corner over the infTrans relabel).**  The
general finite-group naturality `tateCor_comp_tateCohomologyIsoOfCompatiblePair`
instantiated at `e := (infTransEquiv V U hVU).symm`, coefficient iso
`φ := infTransCoeffIso A V U hVU`, and the doubly-corLayered subgroup
`H₂ := corLayerSubgroup (corLayerSubgroup H V) (quotOfQuot V U)`.  Its pullback
`H₂.comap e` is `corLayerSubgroup H U` (via `comap_corLayerSubgroup_infTransEquiv`),
so this moves the U-corner `tateCor (Rep.quotientToInvariants A U) (corLayerSubgroup H U)` across
the infTrans relabel `isoInfG = iso (infTransEquiv V U hVU).symm φ`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) — U-corner cor intertwining over infTrans
theorem tateInfTrans_cor_Ucorner
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (i : ℤ) :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : (quotOfQuot (V : Subgroup G) (U : Subgroup G)).Normal :=
      (inferInstance : (U : Subgroup G).Normal).map (QuotientGroup.mk' (V : Subgroup G))
        (QuotientGroup.mk'_surjective (V : Subgroup G))
    (tateCohomologyIsoOfCompatiblePair
          (compatiblePairSubEquiv (einfTrans hVU)
            (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
              (quotOfQuot (V : Subgroup G) (U : Subgroup G))))
          (compatiblePairSubCoeffIso (einfTrans hVU)
            (Foundations.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU)
            (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
              (quotOfQuot (V : Subgroup G) (U : Subgroup G)))) i).hom
        ≫ CFT.Foundations.tateCor (Rep.quotientToInvariants A (U : Subgroup G))
            ((corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
                (quotOfQuot (V : Subgroup G) (U : Subgroup G))).comap
              (einfTrans hVU).toMonoidHom) i
      = CFT.Foundations.tateCor
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
              (quotOfQuot (V : Subgroup G) (U : Subgroup G)))
            (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
              (quotOfQuot (V : Subgroup G) (U : Subgroup G))) i
          ≫ (tateCohomologyIsoOfCompatiblePair (einfTrans hVU)
              (Foundations.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU) i).hom :=
  tateCor_comp_tateCohomologyIsoOfCompatiblePair (einfTrans hVU)
    (Foundations.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU)
    (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
      (quotOfQuot (V : Subgroup G) (U : Subgroup G))) i

end TateCorLayerBridgeCollapse

section CorLayerBridgeCoeffIso

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G) (H : Subgroup G)
  {V U : Subgroup G} [V.Normal] [U.Normal] (hVU : V ≤ U)

/-- Inverse of the layer-bridge coefficient inclusion, available when `V ≤ H`
(and `V ≤ U`, both in force in the corestriction-layer context): then
`A^{U∩H} ⊆ A^V`, so every `y ∈ A^{U∩H}` lifts to `A^V ∩ A^{U∩H}`. Identity on
underlying `A`-vectors, the honest inverse of `layerBridgeCoeffLin`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) — inverse layer-bridge coefficient (V ≤ H)
noncomputable def corLayerBridgeCoeffLinInv (hVH : V ≤ H) :
    (singleLayerCoeff (U := U) A H).V →ₗ[k] (doublyLayeredCoeffRelabel A H hVU).V where
  toFun y :=
    ⟨⟨(y.1 : A.V), by
        intro g
        exact y.2 ⟨⟨(g : G), hVH g.2⟩, Subgroup.mem_subgroupOf.mpr (hVU g.2)⟩⟩, by
        intro w
        apply Subtype.ext
        have hmem : ((corLayerSubgroup H V).subtype (w.1) : G ⧸ V)
            ∈ (U ⊓ H).map (QuotientGroup.mk' V) := by
          rw [← quotOfQuot_inf_corLayerSubgroup H V U hVU]
          exact ⟨Subgroup.mem_subgroupOf.mp w.2, w.1.2⟩
        obtain ⟨g, hg, hgq⟩ := hmem
        have hact : (corLayerSubgroup H V).subtype
            (((quotOfQuot V U).subgroupOf (corLayerSubgroup H V)).subtype w) = (g : G ⧸ V) :=
          hgq.symm
        simp only [Rep.quotientToInvariants, MonoidHom.comp_apply]
        rw [hact]
        simp only [Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply]
        exact y.2 ⟨⟨(g : G), hg.2⟩, Subgroup.mem_subgroupOf.mpr hg.1⟩⟩
  map_add' x y := Subtype.ext (Subtype.ext rfl)
  map_smul' c x := Subtype.ext (Subtype.ext rfl)

/-- **The layer-bridge coefficient isomorphism** `A^V ∩ A^{U∩H} ≅ A^{U∩H}` for
`V ≤ U` and `V ≤ H`.  In this range `layerBridgeCoeffIncl` is a genuine iso (not
merely a strict mono): `V ≤ U ⊓ H` forces `A^{U∩H} ⊆ A^V`, so the double
`Subtype` coercion is a bijection.  Both maps are identity on underlying
`A`-vectors. -/
-- blueprint.tex profinite-cohom:functor-limit (c) — layer-bridge coefficient iso (V ≤ H)
noncomputable def corLayerBridgeCoeffIso (hVH : V ≤ H) :
    doublyLayeredCoeffRelabel A H hVU ≅ singleLayerCoeff A H where
  hom := layerBridgeCoeffIncl A H hVU
  inv := Rep.ofHom ⟨corLayerBridgeCoeffLinInv A H hVU hVH, fun g => by
    refine QuotientGroup.induction_on g fun h => ?_
    ext y
    simp only [corLayerBridgeCoeffLinInv, LinearMap.coe_comp, Function.comp_apply,
      Rep.res_obj_ρ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      layerBridgeEquiv_symm_mk, doublyLayeredCoeff, Rep.quotientToInvariants,
      Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
      LinearMap.coe_restrict_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rfl⟩
  hom_inv_id := by apply Rep.hom_ext; ext y; rfl
  inv_hom_id := by apply Rep.hom_ext; ext y; rfl

/-- The forward map of `corLayerBridgeCoeffIso` is the layer-bridge coefficient inclusion
(API lemma: consumers rewrite with it instead of unfolding the iso). -/
theorem corLayerBridgeCoeffIso_hom (hVH : V ≤ H) :
    (corLayerBridgeCoeffIso A H hVU hVH).hom = layerBridgeCoeffIncl A H hVU :=
  rfl

end CorLayerBridgeCoeffIso

section ChainTrans

variable {k H₁ H₂ H₃ : Type u} [CommRing k] [Group H₁] [Group H₂] [Group H₃]
  [Finite H₁] [Finite H₂] [Finite H₃]

/-- **Chain-level composition clause** for the compatible-pair Tate complex isomorphisms. -/
theorem tateComplexIsoOfCompatiblePair_hom_comp_hom (e₁ : H₁ ≃* H₂) (e₂ : H₂ ≃* H₃)
    {A : Rep k H₁} {B : Rep k H₂} {C : Rep k H₃}
    (φ₁ : Rep.res e₁.toMonoidHom B ≅ A) (φ₂ : Rep.res e₂.toMonoidHom C ≅ B) :
    (tateComplexIsoOfCompatiblePair e₂ φ₂).hom ≫ (tateComplexIsoOfCompatiblePair e₁ φ₁).hom =
      (tateComplexIsoOfCompatiblePair (e₁.trans e₂)
        ((Iso.refl _ : Rep.res (e₁.trans e₂).toMonoidHom C ≅
            Rep.res e₁.toMonoidHom (Rep.res e₂.toMonoidHom C))
          ≪≫ (Rep.resFunctor e₁.toMonoidHom).mapIso φ₂ ≪≫ φ₁)).hom := by
  refine HomologicalComplex.hom_ext _ _ fun m => ?_
  simp only [tateComplexIsoOfCompatiblePair, relabelTateIso, HomologicalComplex.comp_f,
    relabelTate]
  obtain (m | m) := m
  · apply ModuleCat.hom_ext
    refine LinearMap.ext fun g => funext fun y => ?_
    simp only [relabelCochains, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp]
    rfl
  · have key : groupHomology.chainsMap (e₁.trans e₂).symm.toMonoidHom
          (resSymmResHom (e₁.trans e₂) C) ≫
          groupHomology.chainsMap (MonoidHom.id H₁)
            ((Iso.refl (Rep.res (e₁.trans e₂).toMonoidHom C)).hom ≫
              (Rep.resFunctor e₁.toMonoidHom).map φ₂.hom ≫ φ₁.hom)
        = relabelChains e₂ C ≫ groupHomology.chainsMap (MonoidHom.id H₂) φ₂.hom ≫
            relabelChains e₁ B ≫ groupHomology.chainsMap (MonoidHom.id H₁) φ₁.hom := by
      simp only [relabelChains, ← groupHomology.chainsMap_comp]
      congr 1
    have key2 := congrArg (fun h => HomologicalComplex.Hom.f h m) key
    simp only [HomologicalComplex.comp_f] at key2
    exact key2.symm

/-- **Chain-level congruence in the group isomorphism.** -/
theorem tateComplexIsoOfCompatiblePair_congr {e e' : H₁ ≃* H₂}
    {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (φ' : Rep.res e'.toMonoidHom B ≅ A)
    (he : e = e') (hφ : φ.hom.hom.toLinearMap = φ'.hom.hom.toLinearMap) :
    tateComplexIsoOfCompatiblePair e φ = tateComplexIsoOfCompatiblePair e' φ' := by
  subst he
  rw [Iso.ext (Rep.hom_ext (Representation.IntertwiningMap.ext hφ))]

omit [Finite H₁] [Finite H₂] [Finite H₃] in
/-- An `eqToHom` between two restrictions of the same representation along equal group
homomorphisms is the identity on underlying vectors. -/
theorem eqToHom_res_congr_hom_apply {W Q : Type u} [Group W] [Group Q] (C : Rep k Q)
    {ψ ψ' : W →* Q} (h : ψ = ψ') (p : Rep.res ψ C = Rep.res ψ' C) (v : C.V) :
    (eqToHom p).hom v = v := by
  subst h
  rw [eqToHom_refl, Rep.hom_id, Representation.IntertwiningMap.id_apply]

omit [Finite H₁] [Finite H₂] [Finite H₃] in
/-- The underlying linear map of the composite coefficient iso of a composite compatible pair. -/
theorem compatiblePair_trans_coeff_toLinearMap (e₁ : H₁ ≃* H₂) (e₂ : H₂ ≃* H₃)
    {A : Rep k H₁} {B : Rep k H₂} {C : Rep k H₃}
    (φ₁ : Rep.res e₁.toMonoidHom B ≅ A) (φ₂ : Rep.res e₂.toMonoidHom C ≅ B) :
    ((Iso.refl _ : Rep.res (e₁.trans e₂).toMonoidHom C ≅
            Rep.res e₁.toMonoidHom (Rep.res e₂.toMonoidHom C))
          ≪≫ (Rep.resFunctor e₁.toMonoidHom).mapIso φ₂ ≪≫ φ₁).hom.hom.toLinearMap
      = φ₁.hom.hom.toLinearMap ∘ₗ φ₂.hom.hom.toLinearMap :=
  rfl

end ChainTrans

section RelabelIdentity

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G)

omit [TotallyDisconnectedSpace G] in
-- Proof strategy: no degreewise unfolding.  Both sides are folded into a single
-- compatible-pair iso (`tateComplexIsoOfCompatiblePair_hom_comp_hom`), and the two are
-- identified by `tateComplexIsoOfCompatiblePair_congr`: the group isomorphisms agree by the
-- fold `corLayer_compat_layerBridge_fold`, the coefficient composites agree on vectors through
-- the API lemmas `corLayerCoeffIso_hom`, `corLayerBridgeCoeffIso_hom`,
-- `layerBridgeCoeffIncl_hom_apply_coe`, `compatiblePairSubCoeffIso_hom_toLinearMap`,
-- `infTransCoeffIso_hom_hom_apply_coe`.
/-- **Chain-level pure relabel identity** (the strictly smaller obligation of
`tateCorLayerBridge_relabel`): the same fold-image identity, but at the level of
the underlying Tate cochain complexes (`tateComplexIsoOfCompatiblePair`), with NO
homology.  After `relabelTate_subgroupCongr_eqToHom'` turns the trailing object cast into a
relabel, both sides are single compatible-pair isos, equal because their group isomorphisms
agree by the group-relabel fold `corLayer_compat_layerBridge_fold` and their coefficient
composites agree on vectors. -/
-- blueprint.tex profinite-cohom:functor-limit (c)
--   (chain-level Tate image of the group-relabel fold)
theorem tateCorLayerBridge_relabel_chain
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (hVH : (V : Subgroup G) ≤ H) (hUH : (U : Subgroup G) ≤ H) (i : ℤ) :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : (quotOfQuot (V : Subgroup G) (U : Subgroup G)).Normal :=
      (inferInstance : (U : Subgroup G).Normal).map (QuotientGroup.mk' (V : Subgroup G))
        (QuotientGroup.mk'_surjective (V : Subgroup G))
    (tateComplexIsoOfCompatiblePair
          (layerBridgeEquiv H (V : Subgroup G) (U : Subgroup G) hVU).symm
          (corLayerBridgeCoeffIso A H hVU hVH)).hom
        ≫ (tateComplexIsoOfCompatiblePair (corLayerEquiv H (U : Subgroup G)).symm
            (corLayerCoeffIso (A := A) (H := H) hUH)).hom
      = (tateComplexIsoOfCompatiblePair
            (corLayerEquiv (corLayerSubgroup H (V : Subgroup G))
              (quotOfQuot (V : Subgroup G) (U : Subgroup G))).symm
            (corLayerCoeffIso (A := Rep.quotientToInvariants A (V : Subgroup G))
              (H := corLayerSubgroup H (V : Subgroup G))
              (Subgroup.map_mono hUH :
                quotOfQuot (V : Subgroup G) (U : Subgroup G) ≤
                  corLayerSubgroup H (V : Subgroup G)))).hom
        ≫ (tateComplexIsoOfCompatiblePair
            (compatiblePairSubEquiv (einfTrans hVU)
              (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
                (quotOfQuot (V : Subgroup G) (U : Subgroup G))))
            (compatiblePairSubCoeffIso (einfTrans hVU)
              (Foundations.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU)
              (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
                (quotOfQuot (V : Subgroup G) (U : Subgroup G))))).hom
        ≫ eqToHom (by
            have key : ∀ (S : Subgroup (G ⧸ (U : Subgroup G))) [Finite S],
                S = corLayerSubgroup H (U : Subgroup G) →
                tateComplex (Rep.res S.subtype (Rep.quotientToInvariants A (U : Subgroup G)))
                  = tateComplex (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
                      (Rep.quotientToInvariants A (U : Subgroup G))) := by
              intro S _ hS; subst hS; congr 1
            exact key _ (comap_corLayerSubgroup_infTransEquiv (H := H) hVU)) := by
  -- `i` is part of port-source's statement but unused at chain level; keep the binder
  -- (sigdiff compares binder names) and silence the linter with a use.
  have _ := i
  have : (V : Subgroup G).Normal := V.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (quotOfQuot (V : Subgroup G) (U : Subgroup G)).Normal :=
    (inferInstance : (U : Subgroup G).Normal).map (QuotientGroup.mk' (V : Subgroup G))
      (QuotientGroup.mk'_surjective (V : Subgroup G))
  rw [← relabelTate_subgroupCongr_eqToHom' (Rep.quotientToInvariants A (U : Subgroup G))
      (comap_corLayerSubgroup_infTransEquiv (H := H) hVU).symm, ← eqToIso.hom,
    ← tateComplexIsoOfCompatiblePair_hom]
  rw [tateComplexIsoOfCompatiblePair_hom_comp_hom, tateComplexIsoOfCompatiblePair_hom_comp_hom,
    tateComplexIsoOfCompatiblePair_hom_comp_hom]
  refine congrArg Iso.hom (tateComplexIsoOfCompatiblePair_congr _ _ ?_ ?_)
  · ext w
    simp only [MulEquiv.trans_apply]
    have hf := corLayer_compat_layerBridge_fold H hVU
      ((corLayerEquiv H (U : Subgroup G)).symm w)
    rw [MulEquiv.apply_symm_apply] at hf
    rw [hf, MulEquiv.symm_apply_apply]
  · rw [compatiblePair_trans_coeff_toLinearMap, compatiblePair_trans_coeff_toLinearMap,
      compatiblePair_trans_coeff_toLinearMap]
    rw [corLayerCoeffIso_hom, corLayerCoeffIso_hom, corLayerBridgeCoeffIso_hom,
      compatiblePairSubCoeffIso_hom_toLinearMap, eqToIso.hom]
    refine LinearMap.ext fun a => Subtype.ext ?_
    simp only [LinearMap.coe_comp, Function.comp_apply,
      Representation.IntertwiningMap.coe_toLinearMap]
    rw [eqToHom_res_congr_hom_apply]
    · simp only [corLayerCoeff, Rep.hom_ofHom, Representation.IntertwiningMap.coe_mk,
        Submodule.coe_inclusion]
      refine (layerBridgeCoeffIncl_hom_apply_coe A H hVU a).trans ?_
      rw [infTransCoeffIso_hom_hom_apply_coe, Submodule.coe_inclusion]
    · ext x
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype,
        MulEquiv.subgroupCongr_apply]

omit [TotallyDisconnectedSpace G] in
-- Upstream seam (Mathlib only): `exact h2` matches `homologyFunctor.obj (tateComplex _)` against
-- `tateCohomology _ i = (tateCohomologyFunctor i).obj _`, which unfolds Mathlib's plain-`def`
-- `tateCohomologyFunctor` / `tateComplexFunctor`.
set_option backward.isDefEq.respectTransparency false in
/-- **Pure relabel-iso identity** — the Tate image of the group-relabel fold
`corLayer_compat_layerBridge_fold`, carrying NO `tateCor`.  Every factor is a
`tateCohomologyIsoOfCompatiblePair` relabel iso. -/
-- blueprint.tex profinite-cohom:functor-limit (c) — Tate image of the group-relabel fold
theorem tateCorLayerBridge_relabel
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (hVH : (V : Subgroup G) ≤ H) (hUH : (U : Subgroup G) ≤ H) (i : ℤ) :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : (quotOfQuot (V : Subgroup G) (U : Subgroup G)).Normal :=
      (inferInstance : (U : Subgroup G).Normal).map (QuotientGroup.mk' (V : Subgroup G))
        (QuotientGroup.mk'_surjective (V : Subgroup G))
    (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (U : Subgroup G)).symm
          (corLayerCoeffIso (A := A) (H := H) hUH) i).hom
      = (tateCohomologyIsoOfCompatiblePair
            (layerBridgeEquiv H (V : Subgroup G) (U : Subgroup G) hVU).symm
            (corLayerBridgeCoeffIso A H hVU hVH) i).inv
        ≫ (tateCohomologyIsoOfCompatiblePair
              (corLayerEquiv (corLayerSubgroup H (V : Subgroup G))
                (quotOfQuot (V : Subgroup G) (U : Subgroup G))).symm
              (corLayerCoeffIso (A := Rep.quotientToInvariants A (V : Subgroup G))
                (H := corLayerSubgroup H (V : Subgroup G))
                (Subgroup.map_mono hUH :
                  quotOfQuot (V : Subgroup G) (U : Subgroup G) ≤
                    corLayerSubgroup H (V : Subgroup G))) i).hom
        ≫ (tateCohomologyIsoOfCompatiblePair
              (compatiblePairSubEquiv (einfTrans hVU)
                (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
                  (quotOfQuot (V : Subgroup G) (U : Subgroup G))))
              (compatiblePairSubCoeffIso (einfTrans hVU)
                (Foundations.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU)
                (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
                  (quotOfQuot (V : Subgroup G) (U : Subgroup G)))) i).hom
        ≫ eqToHom (by
            have key : ∀ (S : Subgroup (G ⧸ (U : Subgroup G))) [Finite S],
                S = corLayerSubgroup H (U : Subgroup G) →
                tateCohomology (Rep.res S.subtype (Rep.quotientToInvariants A (U : Subgroup G))) i =
                  tateCohomology
                    (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
                      (Rep.quotientToInvariants A (U : Subgroup G))) i := by
              intro S _ hS; subst hS; congr 1
            exact key _ (comap_corLayerSubgroup_infTransEquiv (H := H) hVU)) := by
  -- Move `LB.inv` to the left: reduce to the composite identity
  --   `LB.hom ≫ isoCorU.hom = isoCorKV.hom ≫ isoInfSub.hom ≫ eqToHom`.
  rw [Iso.eq_inv_comp]
  -- The cohomology-level identity is the image of the chain-level one under the homology
  -- functor (which preserves composition and `eqToHom`).
  have h2 := congrArg (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) i).map
    (tateCorLayerBridge_relabel_chain A H hVU hVH hUH i)
  simp only [Functor.map_comp, eqToHom_map] at h2
  simp only [tateCohomologyIsoOfCompatiblePair]
  exact h2

end RelabelIdentity

section Collapse

/-- An object cast between the Tate cohomologies of restrictions to two equal finite subgroups
is absorbed by the corestriction: `eqToHom P ≫ tateCor X T i = tateCor X S i` for `S = T`
(the `Finite` instances are subsingletons, so after `subst` the cast is the identity). -/
private lemma eqToHom_comp_tateCor_of_eq {k Q : Type u} [CommRing k] [Group Q] [Finite Q]
    (X : Rep k Q)
    {S T : Subgroup Q} [Finite ↥S] [Finite ↥T] (h : S = T) (i : ℤ)
    (P : tateCohomology (Rep.res S.subtype X) i = tateCohomology (Rep.res T.subtype X) i) :
    eqToHom P ≫ CFT.Foundations.tateCor X T i = CFT.Foundations.tateCor X S i := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G)

-- Proof length (~50 lines). Necessary? Mostly statement-sized `have`s: `hmid` restates the
-- U-corner block with the object cast. General lemma? The cast absorption was extracted as
-- `eqToHom_comp_tateCor_of_eq`; what remains is one rewrite by `tateCorLayerBridge_relabel`
-- and one by `tateInfTrans_cor_Ucorner`. Strategy: direct (two proven halves glued), not
-- circular; the length is the size of the Tate-iso expressions, not of the argument.
omit [TotallyDisconnectedSpace G] in
/-- **Tate-level layerBridge / U-corner corestriction collapse** — the deliverable.
The single-`corLayer` U-corner Tate block
  `isoCorU.hom ≫ tateCor (Rep.quotientToInvariants A U) (corLayerSubgroup H U) i`
equals the iterated-`corLayer` presentation
  `LB.inv ≫ isoCorKV.hom ≫ tateCor (iterated) i ≫ isoInfG.hom`,
where `isoCorU = tateCohomologyIsoOfCompatiblePair (corLayerEquiv H U).symm
(corLayerCoeffIso hUH) i`, `LB = tateCohomologyIsoOfCompatiblePair
(layerBridgeEquiv H V U hVU).symm (corLayerBridgeCoeffIso A H hVU hVH) i`,
`isoCorKV = tateCohomologyIsoOfCompatiblePair (corLayerEquiv (corLayerSubgroup H V)
(quotOfQuot V U)).symm (corLayerCoeffIso _) i`, and `isoInfG =
tateCohomologyIsoOfCompatiblePair (infTransEquiv V U hVU).symm (infTransCoeffIso …) i`
(the trailing infTrans relabel mandated by codomain agreement).

Proof: rewrite `isoCorU.hom` by the pure relabel-iso identity
`tateCorLayerBridge_relabel` (the Tate image of the group-relabel fold), then move
the U-corner `tateCor` across the infTrans relabel with the corestriction
intertwining `tateInfTrans_cor_Ucorner`.  The interior object cast between the
`comap` presentation of the corner subgroup and `corLayerSubgroup H U` is
discharged by proof irrelevance (`comap_corLayerSubgroup_infTransEquiv`). -/
-- blueprint.tex profinite-cohom:functor-limit (c)
--   (Tate layerBridge/U-corner collapse, deliverable)
theorem tateCorLayerBridge_Ucorner_collapse
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (hVH : (V : Subgroup G) ≤ H) (hUH : (U : Subgroup G) ≤ H) (i : ℤ) :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : (quotOfQuot (V : Subgroup G) (U : Subgroup G)).Normal :=
      (inferInstance : (U : Subgroup G).Normal).map (QuotientGroup.mk' (V : Subgroup G))
        (QuotientGroup.mk'_surjective (V : Subgroup G))
    (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (U : Subgroup G)).symm
          (corLayerCoeffIso (A := A) (H := H) hUH) i).hom
        ≫ CFT.Foundations.tateCor (Rep.quotientToInvariants A (U : Subgroup G))
            (corLayerSubgroup H (U : Subgroup G)) i
      = (tateCohomologyIsoOfCompatiblePair
            (layerBridgeEquiv H (V : Subgroup G) (U : Subgroup G) hVU).symm
            (corLayerBridgeCoeffIso A H hVU hVH) i).inv
        ≫ (tateCohomologyIsoOfCompatiblePair
              (corLayerEquiv (corLayerSubgroup H (V : Subgroup G))
                (quotOfQuot (V : Subgroup G) (U : Subgroup G))).symm
              (corLayerCoeffIso (A := Rep.quotientToInvariants A (V : Subgroup G))
                (H := corLayerSubgroup H (V : Subgroup G))
                (Subgroup.map_mono hUH :
                  quotOfQuot (V : Subgroup G) (U : Subgroup G) ≤
                    corLayerSubgroup H (V : Subgroup G))) i).hom
        ≫ CFT.Foundations.tateCor
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
              (quotOfQuot (V : Subgroup G) (U : Subgroup G)))
            (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
              (quotOfQuot (V : Subgroup G) (U : Subgroup G))) i
        ≫ (tateCohomologyIsoOfCompatiblePair (einfTrans hVU)
            (Foundations.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU) i).hom := by
  -- Object-cast lemma: absorb the `comap`-vs-`corLayerSubgroup H U` `eqToHom` into
  -- the U-corner `tateCor` (the two subgroups are equal via
  -- `comap_corLayerSubgroup_infTransEquiv`; proof irrelevance closes the rest).
  have hcast : ∀ (P : tateCohomology
        (Rep.res ((corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
            (quotOfQuot (V : Subgroup G) (U : Subgroup G))).comap
            (einfTrans hVU).toMonoidHom).subtype (Rep.quotientToInvariants A (U : Subgroup G))) i
        = tateCohomology
            (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
              (Rep.quotientToInvariants A (U : Subgroup G))) i),
      eqToHom P ≫ CFT.Foundations.tateCor (Rep.quotientToInvariants A (U : Subgroup G))
            (corLayerSubgroup H (U : Subgroup G)) i
        = CFT.Foundations.tateCor (Rep.quotientToInvariants A (U : Subgroup G))
            ((corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
                (quotOfQuot (V : Subgroup G) (U : Subgroup G))).comap
              (einfTrans hVU).toMonoidHom) i := by
    intro P
    exact eqToHom_comp_tateCor_of_eq _ (comap_corLayerSubgroup_infTransEquiv (H := H) hVU) i P
  -- Reduce the U-corner block via the corestriction intertwining (A) + the cast.
  have hmid : ∀ (P : tateCohomology
        (Rep.res ((corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
            (quotOfQuot (V : Subgroup G) (U : Subgroup G))).comap
            (einfTrans hVU).toMonoidHom).subtype (Rep.quotientToInvariants A (U : Subgroup G))) i
        = tateCohomology
            (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
              (Rep.quotientToInvariants A (U : Subgroup G))) i),
      (tateCohomologyIsoOfCompatiblePair
            (compatiblePairSubEquiv (einfTrans hVU)
              (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
                (quotOfQuot (V : Subgroup G) (U : Subgroup G))))
            (compatiblePairSubCoeffIso (einfTrans hVU)
              (Foundations.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU)
              (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
                (quotOfQuot (V : Subgroup G) (U : Subgroup G)))) i).hom
          ≫ eqToHom P ≫ CFT.Foundations.tateCor (Rep.quotientToInvariants A (U : Subgroup G))
              (corLayerSubgroup H (U : Subgroup G)) i
        = CFT.Foundations.tateCor
              (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
                (quotOfQuot (V : Subgroup G) (U : Subgroup G)))
              (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
                (quotOfQuot (V : Subgroup G) (U : Subgroup G))) i
          ≫ (tateCohomologyIsoOfCompatiblePair (einfTrans hVU)
              (Foundations.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU) i).hom := by
    intro P
    rw [hcast P]
    exact tateInfTrans_cor_Ucorner A H hVU i
  -- Main glue: rewrite `isoCorU.hom` by the pure relabel identity (B), then reduce
  -- the trailing U-corner block by `hmid`.
  rw [tateCorLayerBridge_relabel A H hVU hVH hUH i]
  simp only [Category.assoc]
  rw [hmid]

end Collapse

end CFT.ProfiniteCohomology
