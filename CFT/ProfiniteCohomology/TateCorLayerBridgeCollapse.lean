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

-- Finite refactor (p15-finite-refactor-1-1-1, FACT-1/P7): route every `Fintype`
-- through the single canonical `Fintype.ofFinite` app; the previous
-- statement-level `haveI/letI : Fintype _ := Fintype.ofFinite _` created
-- fvar-vs-app diamonds against the migrated closure and were removed.
attribute [local instance] Fintype.ofFinite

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

section RelabelIdentity

/-- Transport of the Tate complex of a restriction along an equality of finite subgroups
(the `Finite` instances are subsingletons); shared by the object casts below (the same helper
as in `TateDeflationRestrictionCompat.lean`, private there). -/
private lemma tateComplex_res_congr_subgroup {k Q : Type u} [CommRing k] [Group Q]
    (X : Rep k Q) {S T : Subgroup Q} [Finite ↥S] [Finite ↥T] (h : S = T) :
    tateComplex (Rep.res S.subtype X) = tateComplex (Rep.res T.subtype X) := by
  subst h; congr 1

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G)

-- Proof length (~90 lines). Necessary? Two symmetric degreewise halves (cochains `fL`, chains
-- `fK`) of the same group-relabel fold, plus the `suffices` restating the goal with a literal
-- `eqToHom hcx`. General lemma? The fold itself is `corLayer_compat_layerBridge_fold` and the
-- object cast `tateComplex_res_congr_subgroup` / `relabelTate_subgroupCongr_eqToHom'`; the two
-- halves differ in the API (`cochainsMap` vs `chainsMap`), as in the restriction-side sibling
-- `tateLayerRes_transport_lhs_coeffRelabel_chain`. Construction problem? The coefficient
-- isos are identity on vectors and are closed by `congr 1` (seam, declared below; verdicts:
-- `compatiblePairSubCoeffIso` difficult, `corLayerBridgeCoeffIso` difficult). Not circular.
omit [TotallyDisconnectedSpace G] in
-- Performance: measured proof cost ~5k heartbeats (`hygiene-heartbeats-20`);
-- the former `maxHeartbeats 3200000` override was retired (default budget suffices).
-- BUMP.md A.1: the `ConnectData.map_f` seam (`tateComplex` abbrev vs `.cochainComplex`) is
-- only unifiable at `default` transparency (BUMP.md A.1, translation 5; same knob as the
-- restriction-side sibling `tateLayerRes_transport_lhs_coeffRelabel`).
set_option backward.isDefEq.respectTransparency.types false in
/-- **Chain-level pure relabel identity** (the strictly smaller obligation of
`tateCorLayerBridge_relabel`): the same fold-image identity, but at the level of
the underlying Tate cochain complexes (`tateComplexIsoOfCompatiblePair`), with NO
homology.  Closable degreewise (`HomologicalComplex.hom_ext` → cochains/chains →
the group-relabel fold `corLayer_compat_layerBridge_fold` +
`relabelTate_subgroupCongr_eqToHom'` for the interior object cast), closely
mirroring the RESTRICTION-side sibling `tateLayerRes_transport_lhs_coeffRelabel`. -/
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
  have hcx : tateComplex (Rep.res ((corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
            (quotOfQuot (V : Subgroup G) (U : Subgroup G))).comap
            (einfTrans hVU).toMonoidHom).subtype (Rep.quotientToInvariants A (U : Subgroup G)))
        = tateComplex (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
            (Rep.quotientToInvariants A (U : Subgroup G))) := by
    exact tateComplex_res_congr_subgroup _ (comap_corLayerSubgroup_infTransEquiv (H := H) hVU)
  -- Restate the goal with the trailing object cast written *literally* as
  -- `eqToHom hcx` (defeq to the statement's inline proof by proof irrelevance),
  -- so `relabelTate_subgroupCongr_eqToHom'` can rewrite it syntactically.
  suffices key :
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
          ≫ eqToHom hcx by
    exact key
  -- Convert the trailing `eqToHom hcx` object cast into the pure
  -- `relabelTate (subgroupCongr …) ≫ tateComplex.map (eqToHom coeff-cast)` composite,
  -- oriented via `(comap_corLayerSubgroup_infTransEquiv H hVU).symm`.
  rw [← relabelTate_subgroupCongr_eqToHom' (Rep.quotientToInvariants A (U : Subgroup G))
      (comap_corLayerSubgroup_infTransEquiv (H := H) hVU).symm hcx]
  -- Expose the underlying `ConnectData.map` composites.
  simp only [tateComplexIsoOfCompatiblePair, Iso.trans_hom, relabelTateIso, asIso_hom,
    Functor.mapIso_hom, tateComplexFunctor_map, relabelTate, tateComplex.map,
    CochainComplex.ConnectData.map_comp_map, corLayerBridgeCoeffIso_hom]
  refine HomologicalComplex.hom_ext _ _ fun m => ?_
  simp only [CochainComplex.ConnectData.map_f]
  obtain (m | m) := m
  · -- cochains part `fL`
    simp only [relabelCochains, ← groupCohomology.cochainsMap_comp]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => funext fun g => ?_
    simp only [groupCohomology.cochainsMap_f, ModuleCat.hom_comp, LinearMap.coe_comp,
      Function.comp, LinearMap.compLeft_apply, LinearMap.funLeft_apply,
      ModuleCat.hom_ofHom]
    congr 1
    congr 1
    funext j
    simp only [Function.comp_apply, MonoidHom.coe_comp,
      MonoidHom.comp_id, MulEquiv.coe_toMonoidHom]
    -- Goal: `layerBridge.symm (corLayerEquiv(H,U).symm (g j))`
    --   `= corLayerEquiv(KV).symm (compatiblePairSubEquiv einfTrans (subgroupCongr (g j)))`.
    -- Close by the forward fold at `w := corLayerEquiv(H,U).symm (g j)`.
    have hf := corLayer_compat_layerBridge_fold H hVU
      ((corLayerEquiv H (U : Subgroup G)).symm (g j))
    rw [MulEquiv.apply_symm_apply] at hf
    rw [hf, MulEquiv.symm_apply_apply]
  · -- chains part `fK`
    simp only [relabelChains, ← groupHomology.chainsMap_comp]
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun x => ?_
    refine LinearMap.ext fun a => ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply,
      groupHomology.chainsMap_f_hom, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
    refine congrArg₂ Finsupp.single ?_ rfl
    funext j
    simp only [Function.comp_apply, MonoidHom.coe_comp, MonoidHom.id_comp,
      MulEquiv.coe_toMonoidHom, MulEquiv.symm_symm]
    -- Goal: `corLayerEquiv(H,U) (layerBridge (x j))`
    --   `= (subgroupCongr).symm`
    --     `(compatiblePairSubEquiv einfTrans .symm (corLayerEquiv(KV) (x j)))`.
    -- Close by the forward fold at `w := layerBridge (x j)`.
    have hf := corLayer_compat_layerBridge_fold H hVU
      (layerBridgeEquiv H (V : Subgroup G) (U : Subgroup G) hVU (x j))
    rw [MulEquiv.symm_apply_apply] at hf
    rw [← hf]
    simp only [MulEquiv.symm_apply_apply]

-- Proof length (~48 lines). Necessary? Mostly the restatement of the chain-level goal
-- (`suffices hchain`), which must be spelled out to apply the homology functor. General lemma?
-- The chain-level content is already extracted (`tateCorLayerBridge_relabel_chain`), and the
-- object cast by `tateComplex_res_congr_subgroup`. Strategy: reduce to chain level and apply
-- `homologyFunctor`; direct, not circular.
omit [TotallyDisconnectedSpace G] in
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
  -- The trailing `eqToHom` object cast (`comap` vs `corLayerSubgroup H U`) is the
  -- image, under the homology functor, of the chain-level cast `eqToHom hcx`.
  have hcx : tateComplex (Rep.res ((corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
            (quotOfQuot (V : Subgroup G) (U : Subgroup G))).comap
            (einfTrans hVU).toMonoidHom).subtype (Rep.quotientToInvariants A (U : Subgroup G)))
        = tateComplex (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
            (Rep.quotientToInvariants A (U : Subgroup G))) := by
    exact tateComplex_res_congr_subgroup _ (comap_corLayerSubgroup_infTransEquiv (H := H) hVU)
  -- Machine-checked reduction: it suffices to prove the identity at the level of
  -- the underlying Tate cochain complexes; applying the homology functor (which
  -- preserves composition) yields the cohomology-level goal.  The remaining
  -- obligation `hchain` is strictly smaller: no homology, purely chain iso
  -- composites, closable degreewise via the group-relabel fold and
  -- `relabelTate_subgroupCongr_eqToHom'` (cf. the RESTRICTION-side sibling
  -- `tateLayerRes_transport_lhs_coeffRelabel`).
  suffices hchain :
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
          ≫ eqToHom hcx by
    have h2 := congrArg
      (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) i).map hchain
    simp only [Functor.map_comp, eqToHom_map] at h2
    simp only [tateCohomologyIsoOfCompatiblePair]
    exact h2
  exact tateCorLayerBridge_relabel_chain A H hVU hVH hUH i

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
