/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualTateSurjInflationTransport

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPosResidualNTRecon

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ReciprocitySurjInflGamma

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerF2Collapse

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonpos

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPosResidualNTReconSpec

public import CFT.RepresentationTheory.Homological.ContCohomology.TateSeamH1ChangeOfGroup


/-!
# hgamma inflation fundamental-class compatibility at `q̄` (canonical residual cocycles)

Task `class-formations-8-…-3-3-3-2` (final assembly).

The inflation tool `nakayamaTatePontryaginEquiv_inflation_naturality`
(`FiniteNakayamaTatePontryaginNat.lean`) requires the fundamental-class
compatibility hypothesis

  `hgamma : (tateSurjInflation π C 2 _).hom (tateClassOfCocycle C c)
              = (Nat.card ↥π.ker) • tateClassOfCocycle (Rep.res π C) c'`.

For the residual clause `π = q̄ = homReducedQuot U K U K`, the class module on the
base `Q_U = (G/U)/N_U` is `Cres = Rep.quotientToInvariants (Rep.quotientToInvariants C U) N_U`, and
the CANONICAL
invariant-normalized residual fundamental cocycles are
`cofinalResidualCocycleLayer fm U` (base side) and its `K`-analog transported to
`Rep.res q̄ Cres` via `classIsoCocycle (residualCoeffReconIsoC …).symm`.

The originally-stated form with two *independently* `Classical.choose`n fundamental
cocycles and unit fixed to `1` was refuted (session 1): the two units are
independent, so the equality fails.  The CANONICAL invariant-normalized form
proved here is TRUE and is the honest `cf:inv-map`(ii) content
`inf(γ_{Q_U}^{can}) = #ker · γ_{Q_K}^{can}`.

## Assembly

The proof chains the two landed prerequisites:

* `residualTateSurjInflation_transport` (`-3-3-3-2-2`): slides
  `tateSurjInflation q̄ Cres 2` across the residual `⊥`-collapse group isos
  `cofinalResidualQuotientEquiv U/K` onto
  `tateSurjInflation (reciprocitySurj K U hKU) (Rep.quotientToInvariants C U) 2`;
* `tateSurjInflation_fixedIncl_inflGammaRel` (`-3-3-3-2-1`): the fm-canonical
  degree-2 inflation compatibility for `tateSurjInflation` at the reciprocity
  surjection (`inf(γ_K) = #ker · γ_U`).

together with the canonical-cocycle transport identity
`cofinalResidualCocycleLayer_eq_transport` and the compatible-pair Tate-iso action
on classes.

blueprint.tex: `eq:finrec-infl-gamma`, `cf:inv-map` (ii), `foundations:inf-res`
(Prop. 1.29).
-/

@[expose] public section

open CategoryTheory Rep groupCohomology
open TateCohomology TateCohomology ClassFieldTheory
open ContinuousCohomology (IsFixedBy)

namespace ClassFieldTheory
-- Route P (p15-finite-refactor-8-5): Fintype hypothesis binders generalized to [Finite _];
-- enumerations needed by definition bodies / Mathlib APIs supplied locally via Fintype.ofFinite
-- (proof-irrelevance defeq).
-- A named private local instance replaces port-source's file-level
-- `attribute [local instance] Fintype.ofFinite` (PORT_STANDARD rule 1).
noncomputable local instance instFintypeOfFiniteResidualInflationHgamma
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Action of the compatible-pair Tate iso on a `tateClassOfCocycle`** (reusable
helper `L1`).  For a group isomorphism `e : H1 ≃* H2`, a compatible coefficient iso
`φ : Rep.res e B ≅ A`, and a `2`-cocycle `c`, the degree-`2` compatible-pair Tate iso
carries the Tate class of `c` to the Tate class of the transported cocycle.

This is the `tateClassOfCocycle`/`mapCocycles₂` analog of
`tateCohomologyIsoOfCompatiblePair_hom_tateCocycleClass`, obtained by transporting
`tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology` through
`groupCohomology.H2π_comp_map_apply` (as in `classIsoCocycle_hcompat`). -/
-- blueprint.tex foundations:conj (Prop. 1.18) — compatible-pair Tate iso on tateClassOfCocycle
theorem tateCohomologyIsoOfCompatiblePair_hom_tateClassOfCocycle
    {H1 H2 : Type} [Group H1] [Group H2] [Finite H1] [Finite H2]
    (e : H1 ≃* H2) {A : Rep ℤ H1} {B : Rep ℤ H2}
    (φ : Rep.res e.toMonoidHom B ≅ A) (c : groupCohomology.cocycles₂ B) :
    (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ 2).hom.hom
        (TateCohomology.tateClassOfCocycle B c)
      = TateCohomology.tateClassOfCocycle A
          ((groupCohomology.mapCocycles₂ e.toMonoidHom φ.hom).hom c) := by
  have hcmp := TateCohomology.tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology e φ 2
  have key : (TateCohomology.tateCohomologyIsoGroupCohomology B 2).inv ≫
        (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ 2).hom
      = groupCohomology.map e.toMonoidHom φ.hom 2 ≫
        (TateCohomology.tateCohomologyIsoGroupCohomology A 2).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    simpa only [Nat.cast_ofNat] using hcmp
  have happ := congrArg (fun m => m.hom ((groupCohomology.H2π B).hom c)) key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  rw [TateCohomology.tateClassOfCocycle, TateCohomology.tateClassOfCocycle,
    ← groupCohomology.H2π_comp_map_apply]
  exact happ

set_option linter.unusedDecidableInType false in
omit [TotallyDisconnectedSpace G] in
/-- **STEP 1: the codomain compatible-pair Tate iso carries the canonical residual
fundamental class back to the layer fundamental class.**  For `C` a formation module
and `U : OpenNormalSubgroup G`, the *inverse* of the degree-`2` compatible-pair Tate
iso `tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
(cofinalResidualLayerCollapseIso C U).symm 2` sends the Tate class of the canonical
residual layer cocycle `cofinalResidualCocycleLayer fm U` (over `Q_U`) to the Tate
class of the layer fundamental cocycle `fundamentalCocycleLayer fm U` (over `G/U`).

This is the machine-checked STEP 1 of the `hgamma`-at-`q̄` assembly: it identifies the
inner term `iso_cod.inv.hom (tateClass Cres c_U)` with `tateClass M₂ γ_U`, obtained by
applying the reusable helper `tateCohomologyIsoOfCompatiblePair_hom_tateClassOfCocycle`
(`L1`) and the definitional cocycle transport `cofinalResidualCocycleLayer_eq_transport`,
then cancelling the iso with `Iso.inv_hom_id_apply`. -/
-- blueprint.tex eq:finrec-infl-gamma / cf:inv-map(ii) — STEP 1: iso_cod.inv on the canonical
-- residual class
theorem residualInflationHgamma_step1
    (C : Rep ℤ G) (fm : FormationModule C) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ (U : Subgroup G))]
    [DecidableEq (G ⧸ (U : Subgroup G))]
    [Finite ((G ⧸ (U : Subgroup G)) ⧸
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))]
    [DecidableEq ((G ⧸ (U : Subgroup G)) ⧸
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))] :
    (TateCohomology.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
        (cofinalResidualLayerCollapseIso C U).symm 2).inv.hom
        (tateClassOfCocycle
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
          (cofinalResidualCocycleLayer fm U))
      = tateClassOfCocycle (Rep.quotientToInvariants C (U : Subgroup G))
          (fundamentalCocycleLayer fm U.toOpenSubgroup) := by
  have hL1 := tateCohomologyIsoOfCompatiblePair_hom_tateClassOfCocycle
    (cofinalResidualQuotientEquiv U) (cofinalResidualLayerCollapseIso C U).symm
    (fundamentalCocycleLayer fm U.toOpenSubgroup)
  simp only [Iso.symm_hom] at hL1
  -- `cofinalResidualCocycleLayer_eq_transport` is `rfl`, so `tateClass Cres c_U` is
  -- defeq to the RHS of `hL1`.  Apply `iso.inv` to `hL1` and cancel with
  -- `Iso.inv_hom_id_apply` (the two class terms match up to that defeq).
  exact (congrArg
    (fun t => (TateCohomology.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
        (cofinalResidualLayerCollapseIso C U).symm 2).inv.hom t) hL1).symm.trans
    (Iso.hom_inv_id_apply _ _)

/-- **The domain-side coefficient iso `ψ` for the `hgamma`-at-`q̄` transport.**
Composite of the three vector-identity isos assembling
`Rep.res eDom (Rep.res π₂ (C^U)) ≅ Rep.res q̄ Cres`:

* `(fixedInflIso C (K ≤ U) hfixU).symm` — the identification
  `Rep.res π₂ (C^U) ≅ C^K` over `G/K` (valid because `C` is fixed by `U ⊇ K`),
  whiskered by `Rep.res eDom`;
* `(cofinalResidualLayerCollapseIso C K).symm` — `Rep.res eDom (C^K) ≅ (C^K)^{N_K}`;
* `(residualCoeffReconIsoC C U K …).symm` — `(C^K)^{N_K} ≅ Rep.res q̄ Cres`.

All three underlying maps are the identity on `C`-vectors, so `ψ`'s underlying map
agrees with `φ = (cofinalResidualLayerCollapseIso C U).symm` (`hψ` below). -/
-- blueprint.tex eq:finrec-infl-gamma — domain coeff iso for the q̄ transport
@[implicit_reducible]
noncomputable def residualInflationHgammaPsi
    (C : Rep ℤ G) (U K : OpenNormalSubgroup G) (hKU : K ⟶ U)
    (hfixU : IsFixedBy C (U : Subgroup G))
    [Finite (G ⧸ (U : Subgroup G))] [Finite (G ⧸ (K : Subgroup G))] :
    Rep.res (cofinalResidualQuotientEquiv K).toMonoidHom
        (Rep.res (reciprocitySurj K U hKU) (Rep.quotientToInvariants C (U : Subgroup G)))
      ≅ Rep.res (homReducedQuot U K U K (reciprocity_le_toSubgroup K U hKU)
          (reciprocity_le_toSubgroup K U hKU))
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) :=
  (Rep.resFunctor (cofinalResidualQuotientEquiv K).toMonoidHom).mapIso
      (ContinuousCohomology.fixedInflIso C (reciprocity_le_toSubgroup K U hKU) hfixU).symm
    ≪≫ (cofinalResidualLayerCollapseIso C K).symm
    ≪≫ (residualCoeffReconIsoC C U K (reciprocity_le_toSubgroup K U hKU) hfixU).symm

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **`ψ` is the same vector-identity as `φ = (cofinalResidualLayerCollapseIso C U).symm`.**
Discharges the `hψ` hypothesis of `residualTateSurjInflation_transport`: both
underlying maps send a `C^U`-vector to the same underlying `C`-vector. -/
-- blueprint.tex eq:finrec-infl-gamma — ψ vector-identity (hψ)
theorem residualInflationHgammaPsi_hom
    (C : Rep ℤ G) (U K : OpenNormalSubgroup G) (hKU : K ⟶ U)
    (hfixU : IsFixedBy C (U : Subgroup G))
    [Finite (G ⧸ (U : Subgroup G))] [Finite (G ⧸ (K : Subgroup G))]
    (x : (Rep.res (cofinalResidualQuotientEquiv U).toMonoidHom
            (Rep.quotientToInvariants C (U : Subgroup G))).V) :
    ((cofinalResidualLayerCollapseIso C U).symm).hom.hom x
      = (residualInflationHgammaPsi C U K hKU hfixU).hom.hom x := by
  rw [residualInflationHgammaPsi]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [ContinuousCohomology.fixedInflIso_inv_eq_fixedIncl]
  apply Subtype.ext
  apply Subtype.ext
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`#ker π₂ = #ker q̄`.**  The reciprocity surjection `π₂ = reciprocitySurj K U hKU` and the
residual reduced surjection `q̄ = homReducedQuot U K U K` have kernels of the same cardinality:
they are conjugate under the `⊥`-collapse group isos (`homReducedQuot_conj_reciprocitySurj`).
Shared `#ker` reconciliation of `residualInflationHgamma_step3` and
`residualInflationForwardHgammaClassId`. -/
-- blueprint.tex eq:finrec-infl-gamma — `#ker` reconciliation
theorem natCard_ker_reciprocitySurj_eq (U K : OpenNormalSubgroup G) (hKU : K ⟶ U) :
    Nat.card ↥(reciprocitySurj K U hKU).ker
      = Nat.card ↥(homReducedQuot U K U K (reciprocity_le_toSubgroup K U hKU)
          (reciprocity_le_toSubgroup K U hKU)).ker := by
  have hker := congrArg MonoidHom.ker (homReducedQuot_conj_reciprocitySurj U K hKU)
  simp only [MulEquiv.toMonoidHom_eq_coe] at hker
  rw [MonoidHom.ker_mulEquiv_comp, MonoidHom.ker_comp_mulEquiv] at hker
  rw [hker]
  exact Nat.card_congr
    ((cofinalResidualQuotientEquiv K).symm.subgroupMap (reciprocitySurj K U hKU).ker).toEquiv

set_option linter.unusedDecidableInType false in
omit [TotallyDisconnectedSpace G] in
/-- **STEP 3 of the `hgamma`-at-`q̄` assembly (the residual-collapse class transport).**
After STEP 1 + the compatible-pair transport `residualTateSurjInflation_transport`, the
remaining obligation is to identify the domain compatible-pair Tate iso `iso_dom`
applied to the inner reciprocity inflation term with `#ker q̄` times the transported
`K`-side canonical residual fundamental class.

Route (see task notes): use `tateCohomologyIsoOfCompatiblePair_naturality` to split
`iso_dom.hom = incl_* ≫ Ξ` where `incl_* = (tateCohomologyFunctor 2).map (fixedIncl (K≤U))`
(matching `residualInflationHgammaPsi`'s first `fixedInflIso` factor) and
`Ξ = tateCohomologyIsoOfCompatiblePair eDom ((collapse C K).symm ≪≫ (recon C U K …).symm) 2`;
rewrite `incl_*` of the inner term by `tateSurjInflation_fixedIncl_inflGammaRel fm K U hKU`
(STEP 2) to `#ker • tateClass (C^K) γ_K`; then evaluate `Ξ` on that class via the helper
`tateCohomologyIsoOfCompatiblePair_hom_tateClassOfCocycle` (L1) and match the resulting
transported cocycle with `classIsoCocycle (recon …).symm (cofinalResidualCocycleLayer fm K)`
using `cofinalResidualCocycleLayer_eq_transport` (K side) and `mapCocycles₂` functoriality;
`#ker q̄ = #ker (reciprocitySurj K U hKU)` via `homReducedQuot_conj_reciprocitySurj` +
`QuotientGroup.ker_map`. -/
-- blueprint.tex eq:finrec-infl-gamma / cf:inv-map(ii) — STEP 3: residual-collapse class transport
-- Long proof (≈60 lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  Yes: it is one naturality square of
--   `tateCohomologyIsoOfCompatiblePair` (`hcomp`), its application to the inflated class,
--   STEP 1 (`hgi`, via the API lemma `fixedInflIso_inv_eq_fixedIncl`), STEP 2
--   (`tateSurjInflation_fixedIncl_inflGammaRel`) and the `mapCocycles₂` functoriality of STEP 4.
-- * Extract / fix a construction?  Done: the `#ker π₂ = #ker q̄` reconciliation, shared verbatim
--   with `residualInflationForwardHgammaClassId`, is the lemma `natCard_ker_reciprocitySurj_eq`.
--   `residualInflationHgammaPsi` is a wrapper and is tagged.
-- * Suboptimal or circular?  No.
theorem residualInflationHgamma_step3
    (C : Rep ℤ G) (fm : FormationModule C)
    (U K : OpenNormalSubgroup G) (hKU : K ⟶ U)
    (hfixU : IsFixedBy C (U : Subgroup G))
    [Finite (G ⧸ (U : Subgroup G))] [Finite (G ⧸ (K : Subgroup G))]
    [DecidableEq (G ⧸ (U : Subgroup G))] [DecidableEq (G ⧸ (K : Subgroup G))]
    [Finite ((G ⧸ (U : Subgroup G)) ⧸
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))]
    [Finite ((G ⧸ (K : Subgroup G)) ⧸
        ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))))]
    [DecidableEq ((G ⧸ (U : Subgroup G)) ⧸
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))]
    [DecidableEq ((G ⧸ (K : Subgroup G)) ⧸
        ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))))] :
    (TateCohomology.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv K)
        (residualInflationHgammaPsi C U K hKU hfixU) 2).hom.hom
        ((tateSurjInflation (reciprocitySurj K U hKU) (Rep.quotientToInvariants C
            (U : Subgroup G)) 2
              (by norm_num)).hom
          (tateClassOfCocycle (Rep.quotientToInvariants C (U : Subgroup G))
            (fundamentalCocycleLayer fm U.toOpenSubgroup)))
      = (Nat.card ↥(homReducedQuot U K U K (reciprocity_le_toSubgroup K U hKU)
            (reciprocity_le_toSubgroup K U hKU)).ker)
          • tateClassOfCocycle
              (Rep.res (homReducedQuot U K U K (reciprocity_le_toSubgroup K U hKU)
                (reciprocity_le_toSubgroup K U hKU))
                (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                  ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))
              (classIsoCocycle (residualCoeffReconIsoC C U K
                  (reciprocity_le_toSubgroup K U hKU) hfixU).symm
                (cofinalResidualCocycleLayer fm K)) := by
  classical
  -- Abbreviations: the residual `⊥`-collapse group iso `e`, the domain coefficient
  -- inclusion `g = fixedIncl` (first `fixedInflIso` factor of `ψ`), and the last two
  -- factors `Ξ` of `ψ`.
  set e := cofinalResidualQuotientEquiv K with he_def
  set g := (ContinuousCohomology.fixedInflIso C
      (reciprocity_le_toSubgroup K U hKU) hfixU).symm.hom with hg_def
  set Ξ : Rep.res e.toMonoidHom (Rep.quotientToInvariants C (K : Subgroup G))
        ≅ Rep.res (homReducedQuot U K U K (reciprocity_le_toSubgroup K U hKU)
            (reciprocity_le_toSubgroup K U hKU))
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) :=
      (cofinalResidualLayerCollapseIso C K).symm
        ≪≫ (residualCoeffReconIsoC C U K (reciprocity_le_toSubgroup K U hKU) hfixU).symm
    with hΞ_def
  -- STEP: split `iso_dom.hom` via coefficient-naturality at the group iso `e`.
  -- `ψ = (resFunctor e).mapIso g_iso ≪≫ Ξ`, so the compatibility square holds
  -- definitionally with `fₐ = 𝟙`.
  have hcomp : (Rep.resFunctor e.toMonoidHom).map g ≫ Ξ.hom
      = (residualInflationHgammaPsi C U K hKU hfixU).hom ≫ 𝟙 _ := by
    rw [Category.comp_id]; rfl
  have hnat := TateCohomology.tateCohomologyIsoOfCompatiblePair_naturality
    e (residualInflationHgammaPsi C U K hKU hfixU) Ξ g (𝟙 _) hcomp 2
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at hnat
  -- `hnat : Ĥ²(g) ≫ (iso e Ξ).hom = (iso e ψ).hom`.
  -- STEP 1 identification of the inflation inclusion `g = fixedIncl`.
  have hgi : g = ContinuousCohomology.fixedIncl (reciprocity_le_toSubgroup K U hKU) := by
    rw [hg_def, Iso.symm_hom, ContinuousCohomology.fixedInflIso_inv_eq_fixedIncl]
  -- STEP 2 (`tateSurjInflation_fixedIncl_inflGammaRel`, delivered-U := K, delivered-K := U).
  have hstep2 := tateSurjInflation_fixedIncl_inflGammaRel (A := C) fm K U hKU
  -- Cocycle transport identity (STEP 4): `mapCocycles₂ e Ξ.hom` factors through the
  -- collapse then recon isos (functoriality of `mapCocycles₂`), matching
  -- `classIsoCocycle recon.symm (cofinalResidualCocycleLayer fm K)`.
  have hcomp2 :
      groupCohomology.mapCocycles₂ e.toMonoidHom Ξ.hom
        = groupCohomology.mapCocycles₂ e.toMonoidHom
              (cofinalResidualLayerCollapseIso C K).inv
          ≫ groupCohomology.mapCocycles₂ (MonoidHom.id _)
              (residualCoeffReconIsoC C U K (reciprocity_le_toSubgroup K U hKU) hfixU).symm.hom :=
    ShortComplex.cyclesMap'_comp
      (groupCohomology.mapShortComplexH2 e.toMonoidHom
        (cofinalResidualLayerCollapseIso C K).inv)
      (groupCohomology.mapShortComplexH2 (MonoidHom.id _)
        (residualCoeffReconIsoC C U K (reciprocity_le_toSubgroup K U hKU) hfixU).symm.hom)
      _ _ _
  have hcomp2app := congrArg
    (fun m => m.hom (fundamentalCocycleLayer fm K.toOpenSubgroup)) hcomp2
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomp2app
  have hcocy :
      (groupCohomology.mapCocycles₂ e.toMonoidHom Ξ.hom).hom
          (fundamentalCocycleLayer fm K.toOpenSubgroup)
        = classIsoCocycle (residualCoeffReconIsoC C U K
              (reciprocity_le_toSubgroup K U hKU) hfixU).symm
            (cofinalResidualCocycleLayer fm K) := by
    rw [classIsoCocycle, cofinalResidualCocycleLayer_eq_transport]
    exact hcomp2app
  -- Assemble; STEP 5 is `natCard_ker_reciprocitySurj_eq` (`#ker π₂ = #ker q̄`).
  rw [← hnat, ModuleCat.hom_comp, LinearMap.comp_apply, hgi, hstep2, map_nsmul,
    tateCohomologyIsoOfCompatiblePair_hom_tateClassOfCocycle, hcocy,
    natCard_ker_reciprocitySurj_eq U K hKU]

set_option linter.unusedDecidableInType false in
omit [TotallyDisconnectedSpace G] in
/-- **hgamma inflation fundamental-class compatibility at `q̄` for the canonical
residual fundamental cocycles.**  For `K ≤ U` (both `OpenNormalSubgroup`s), with
`C` a formation module fixed by `U`, the residual reduced surjection
`q̄ = homReducedQuot U K U K` inflates the CANONICAL invariant-normalized residual
fundamental class of `Cres = Rep.quotientToInvariants (Rep.quotientToInvariants C U) N_U` over
`Q_U` to
`#ker q̄` times the CANONICAL residual fundamental class transported to
`Rep.res q̄ Cres` from the `K`-side canonical cocycle.

This supplies the `hgamma` hypothesis of
`nakayamaTatePontryaginEquiv_inflation_naturality` at `π = q̄`. -/
-- blueprint.tex eq:finrec-infl-gamma / cf:inv-map(ii) — hgamma at q̄, canonical residual cocycles
theorem residualInflationHgamma
    (C : Rep ℤ G) (fm : FormationModule C)
    (U K : OpenNormalSubgroup G) (hKU : K ⟶ U)
    (hfixU : IsFixedBy C (U : Subgroup G))
    [Finite (G ⧸ (U : Subgroup G))] [Finite (G ⧸ (K : Subgroup G))]
    [DecidableEq (G ⧸ (U : Subgroup G))] [DecidableEq (G ⧸ (K : Subgroup G))]
    [Finite ((G ⧸ (U : Subgroup G)) ⧸
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))]
    [Finite ((G ⧸ (K : Subgroup G)) ⧸
        ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))))]
    [DecidableEq ((G ⧸ (U : Subgroup G)) ⧸
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))]
    [DecidableEq ((G ⧸ (K : Subgroup G)) ⧸
        ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))))] :
    (tateSurjInflation (homReducedQuot U K U K (reciprocity_le_toSubgroup K U hKU)
          (reciprocity_le_toSubgroup K U hKU))
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) 2 (le_refl 2)).hom
        (tateClassOfCocycle
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
          (cofinalResidualCocycleLayer fm U))
      = (Nat.card ↥(homReducedQuot U K U K (reciprocity_le_toSubgroup K U hKU)
            (reciprocity_le_toSubgroup K U hKU)).ker)
          • tateClassOfCocycle
              (Rep.res (homReducedQuot U K U K (reciprocity_le_toSubgroup K U hKU)
                (reciprocity_le_toSubgroup K U hKU))
                (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                  ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))
              (classIsoCocycle (residualCoeffReconIsoC C U K
                  (reciprocity_le_toSubgroup K U hKU) hfixU).symm
                (cofinalResidualCocycleLayer fm K)) := by
  -- MACHINE-CHECKED REDUCTION.  Writing `eCod = cofinalResidualQuotientEquiv U`,
  -- `φ = (cofinalResidualLayerCollapseIso C U).symm`, `γ_U = fundamentalCocycleLayer fm U`,
  -- `iso_cod = tateCohomologyIsoOfCompatiblePair eCod φ 2`, and
  -- `ψ = residualInflationHgammaPsi` (with `hψ = residualInflationHgammaPsi_hom`):
  --  * STEP 1 (`residualInflationHgamma_step1`): `iso_cod.inv (tateClass Cres c_U) = tateClass M₂
  -- γ_U`;
  --  * transport (`residualTateSurjInflation_transport`): `iso_cod.hom ≫ ts q̄ = ts π₂ ≫
  -- iso_dom.hom`.
  -- Chaining these rewrites `LHS = iso_dom.hom (ts π₂ (tateClass M₂ γ_U))`, which is the
  -- STEP-3 goal `residualInflationHgamma_step3`.
  have hstep1 := residualInflationHgamma_step1 C fm U
  have hclass :
      tateClassOfCocycle
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
          (cofinalResidualCocycleLayer fm U)
        = (TateCohomology.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
            (cofinalResidualLayerCollapseIso C U).symm 2).hom.hom
            (tateClassOfCocycle (Rep.quotientToInvariants C (U : Subgroup G))
              (fundamentalCocycleLayer fm U.toOpenSubgroup)) := by
    have h := congrArg
      (fun t => (TateCohomology.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
          (cofinalResidualLayerCollapseIso C U).symm 2).hom.hom t) hstep1
    simpa using h
  have htrans := residualTateSurjInflation_transport C U K hKU
    (residualInflationHgammaPsi C U K hKU hfixU)
    (residualInflationHgammaPsi_hom C U K hKU hfixU)
  have happ := congrArg
    (fun m => m.hom (tateClassOfCocycle (Rep.quotientToInvariants C (U : Subgroup G))
      (fundamentalCocycleLayer fm U.toOpenSubgroup))) htrans
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  rw [hclass]
  exact happ.trans (residualInflationHgamma_step3 C fm U K hKU hfixU)

set_option linter.unusedDecidableInType false in
/-- **STEP A — functoriality of `tateSurjInflation` in degree `2` on Tate classes.**
For a group hom `π : Γ' →* Γ` and a `2`-cocycle `c` on `M : Rep ℤ Γ`, the honest
surjection inflation sends the Tate class of `c` to the Tate class of the
coefficient-`𝟙` transported cocycle `(mapCocycles₂ π (𝟙 (res π M))).hom c` over `Γ'`.
This is the `tateClassOfCocycle` analogue of `tateSurjInflation_tateCocycleClass`,
obtained by unfolding `tateSurjInflation` to `groupCohomology.map π 𝟙` transported
through the `Ĥ² ≅ H²` comparison isos and applying `H2π_comp_map_apply`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — inflation functoriality on tateClassOfCocycle
theorem tateSurjInflation_tateClassOfCocycle
    {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]
    [DecidableEq Γ'] [DecidableEq Γ]
    (π : Γ' →* Γ) (M : Rep ℤ Γ) (c : groupCohomology.cocycles₂ M) :
    (tateSurjInflation π M 2 (le_refl 2)).hom (tateClassOfCocycle M c)
      = tateClassOfCocycle (Rep.res π M)
          ((groupCohomology.mapCocycles₂ π (𝟙 (Rep.res π M))).hom c) := by
  have key : tateSurjInflation π M 2 (le_refl 2)
      = (TateCohomology.tateCohomologyIsoGroupCohomology M 2).hom
        ≫ groupCohomology.map π (𝟙 (Rep.res π M)) 2
        ≫ (TateCohomology.tateCohomologyIsoGroupCohomology (Rep.res π M) 2).inv :=
    tateSurjInflation_two π M
  have happ := congrArg (fun m => m.hom (tateClassOfCocycle M c)) key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  rw [happ]
  simp only [tateClassOfCocycle]
  rw [Iso.inv_hom_id_apply, groupCohomology.H2π_comp_map_apply]

set_option linter.unusedDecidableInType false in
/-- **STEP B — morphism-naturality of `tateClassOfCocycle` in the coefficient module.**
The morphism analogue of `classIsoCocycle_hcompat`: for a plain `Rep`-morphism
`φ : X ⟶ Y` over a fixed finite group `Γ` and a `2`-cocycle `d` on `X`, the induced
degree-`2` map `(tateCohomologyFunctor 2).map φ` sends the Tate class of `d` to the
Tate class of the transported cocycle `(mapCocycles₂ (id) φ).hom d`.  Its proof —
via `tateIso_hom_naturality`, which never uses that the coefficient map is an iso —
is the exact port of `classIsoCocycle_hcompat` for a non-invertible `φ`. -/
-- blueprint.tex tn:splitting-module + tn:nakayama-tate — tateClassOfCocycle naturality (plain φ)
theorem tateClassOfCocycle_map_naturality
    {Γ : Type} [Group Γ] [Finite Γ] [DecidableEq Γ]
    {X Y : Rep ℤ Γ} (φ : X ⟶ Y) (d : groupCohomology.cocycles₂ X) :
    ((tateCohomologyFunctor (R := ℤ) (G := Γ) 2).map φ).hom
        (tateClassOfCocycle X d)
      = tateClassOfCocycle Y
          ((groupCohomology.mapCocycles₂ (MonoidHom.id Γ) φ).hom d) := by
  have hnat := ClassFieldTheory.tateIso_hom_naturality (G' := Γ) φ
  have key : (TateCohomology.tateCohomologyIsoGroupCohomology X 2).inv ≫
        (tateCohomologyFunctor (R := ℤ) (G := Γ) 2).map φ
      = groupCohomology.map (MonoidHom.id Γ) φ 2 ≫
        (TateCohomology.tateCohomologyIsoGroupCohomology Y 2).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact hnat
  have happ := congrArg (fun m => m.hom ((groupCohomology.H2π X).hom d)) key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  rw [tateClassOfCocycle, tateClassOfCocycle, ← groupCohomology.H2π_comp_map_apply]
  exact happ

/-- **hfix-FREE domain coefficient iso `ψ₀` for the honest (morphism-route) `hgamma`
transport.**  The `IsFixedBy`-free replacement for `residualInflationHgammaPsi`
(which bakes in `fixedInflIso`+`residualCoeffReconIsoC`, both needing `hfixU`):
`Rep.res eDom (Rep.res π₂ (C^U)) ≅ Rep.res q̄ Cres_U`.

Instead of routing through `C^K` (impossible as an iso without `hfixU`), it routes
through `C^U` directly, using that `N_U` is trivial (`cofinalResidualLayerCollapseIso`
is a vector-identity) and the strict monoid-hom conjugation
`homReducedQuot_conj_reciprocitySurj`
(`eCod_U ∘ q̄ = π₂ ∘ eDom`), so `Rep.res eDom (Rep.res π₂ C^U) = Rep.res q̄ (Rep.res eCod_U C^U)`
(the `eqToIso` factor, valid by `Rep.res`-composition defeq + the conjugation), and
then `(resFunctor q̄).mapIso (collapse C U)` back to `Rep.res q̄ Cres_U`. -/
-- blueprint.tex eq:finrec-infl-gamma — hfix-free domain coeff iso for the q̄ transport (morphism
-- route)
noncomputable def residualInflationForwardHgammaPsi
    (C : Rep ℤ G) (U K : OpenNormalSubgroup G) (hKU : K ⟶ U)
    [Finite (G ⧸ (U : Subgroup G))] [Finite (G ⧸ (K : Subgroup G))] :
    Rep.res (cofinalResidualQuotientEquiv K).toMonoidHom
        (Rep.res (reciprocitySurj K U hKU) (Rep.quotientToInvariants C (U : Subgroup G)))
      ≅ Rep.res (homReducedQuot U K U K (reciprocity_le_toSubgroup K U hKU)
          (reciprocity_le_toSubgroup K U hKU))
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) :=
  eqToIso (congrArg (fun f => Rep.res f (Rep.quotientToInvariants C (U : Subgroup G)))
      (homReducedQuot_conj_reciprocitySurj U K hKU).symm)
    ≪≫ ((Rep.resFunctor (homReducedQuot U K U K (reciprocity_le_toSubgroup K U hKU)
          (reciprocity_le_toSubgroup K U hKU))).mapIso
            (cofinalResidualLayerCollapseIso C U)).symm

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`ψ₀` is the vector-identity `(cofinalResidualLayerCollapseIso C U).symm`.**
Discharges the `hψ` hypothesis of `residualTateSurjInflation_transport` (both
underlying maps are the identity on `C`-vectors). -/
-- blueprint.tex eq:finrec-infl-gamma — ψ₀ vector-identity (hψ)
theorem residualInflationForwardHgammaPsi_hom
    (C : Rep ℤ G) (U K : OpenNormalSubgroup G) (hKU : K ⟶ U)
    [Finite (G ⧸ (U : Subgroup G))] [Finite (G ⧸ (K : Subgroup G))]
    (x : (Rep.res (cofinalResidualQuotientEquiv U).toMonoidHom
            (Rep.quotientToInvariants C (U : Subgroup G))).V) :
    ((cofinalResidualLayerCollapseIso C U).symm).hom.hom x
      = (residualInflationForwardHgammaPsi C U K hKU).hom.hom x := by
  rw [residualInflationForwardHgammaPsi]
  simp only [Iso.trans_hom, eqToIso.hom, Iso.symm_hom, Functor.mapIso_inv, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  rw [TateCohomology.hom_eqToHom_res_apply]
  rfl

set_option linter.unusedDecidableInType false in
omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **STEP C — the honest `cf:inv-map`(ii) inflation-of-fundamental-class identity.**
The genuinely-new content isolated by the STEP A/STEP B machine-checked reduction of
`residualInflationForwardHgamma`: a pure cocycle-*class* comparison over `Q_K`, with
the inflation functor and the forward-map functor already eliminated.  Writing
`φ = residualCoeffReconMorphismC C U K` (the honest forward morphism
`res q̄ Cres_U ⟶ Cres_K`), `q̄ = homReducedQuot U K U K`, `c_U = cofinalResidualCocycleLayer fm U`
and `c_K = cofinalResidualCocycleLayer fm K`:

  `[φ_* (inf-transported c_U)] = #ker q̄ • [c_K]`   in  `Ĥ²(Q_K, Cres_K)`,

where the inflation-transported cocycle is
`(mapCocycles₂ id φ) ((mapCocycles₂ q̄ 𝟙) c_U)`.

WARNING (refutation, parent notes).  This is a CLASS identity, NOT a cocycle equality:
`(mapCocycles₂ q̄ φ.hom) c_U = c_K` is FALSE for `#ker q̄ > 1` (it would force
`(#ker−1)•[c_K] = 0`).  The `#ker` compares two DIFFERENT fundamental cocycles' classes
and is genuine — do NOT attempt a cocycle-level equality.  Prove the class identity
directly, WITHOUT the hfix-consuming iso `residualCoeffReconIsoC` (reintroducing it
reintroduces `hfixU`).  Models for the `#ker` bookkeeping: `residualInflationHgamma`
(iso route, with `hfixU`) and `tateSurjInflation_fixedIncl_inflGammaRel` (reciprocity
inclusion). -/
-- blueprint.tex eq:finrec-infl-gamma / cf:inv-map(ii) — STEP C: honest
-- inflation-of-fundamental-class identity
-- Long proof (≈70 lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  Yes: reverse STEP A / STEP B, STEP 1
--   (`residualInflationHgamma_step1`), the compatible-pair transport, one naturality square
--   (`hcomp`) and STEP 2, each a few lines.
-- * Extract / fix a construction?  The steps are already extracted lemmas (STEP A/B/1/2, the
--   transport, and the `#ker π₂ = #ker q̄` reconciliation `natCard_ker_reciprocitySurj_eq` shared
--   with `residualInflationHgamma_step3`); what remains is their glue.
-- * Suboptimal or circular?  No; it is the morphism-route twin of `residualInflationHgamma`.
theorem residualInflationForwardHgammaClassId
    (C : Rep ℤ G) (fm : FormationModule C)
    (U K : OpenNormalSubgroup G) (hKU : K ⟶ U)
    [Finite (G ⧸ (U : Subgroup G))] [Finite (G ⧸ (K : Subgroup G))]
    [DecidableEq (G ⧸ (U : Subgroup G))] [DecidableEq (G ⧸ (K : Subgroup G))]
    [Finite ((G ⧸ (U : Subgroup G)) ⧸
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))]
    [Finite ((G ⧸ (K : Subgroup G)) ⧸
        ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))))]
    [DecidableEq ((G ⧸ (U : Subgroup G)) ⧸
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))]
    [DecidableEq ((G ⧸ (K : Subgroup G)) ⧸
        ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))))] :
    tateClassOfCocycle
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (K : Subgroup G))
          ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))))
        ((groupCohomology.mapCocycles₂ (MonoidHom.id _)
            (residualCoeffReconMorphismC C U K (reciprocity_le_toSubgroup K U hKU))).hom
          ((groupCohomology.mapCocycles₂
              (homReducedQuot U K U K (reciprocity_le_toSubgroup K U hKU)
                (reciprocity_le_toSubgroup K U hKU))
              (𝟙 (Rep.res (homReducedQuot U K U K (reciprocity_le_toSubgroup K U hKU)
                    (reciprocity_le_toSubgroup K U hKU))
                  (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                    ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))))).hom
            (cofinalResidualCocycleLayer fm U)))
      = (Nat.card ↥(homReducedQuot U K U K (reciprocity_le_toSubgroup K U hKU)
            (reciprocity_le_toSubgroup K U hKU)).ker)
          • tateClassOfCocycle
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (K : Subgroup G))
                ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))))
              (cofinalResidualCocycleLayer fm K) := by
  classical
  -- Reverse STEP A / STEP B: reduce the goal to the class identity over `Ĥ²(Q_K, Cres_K)`,
  --   `φ_* (inf_q̄ (tateClass Cres_U c_U)) = #ker q̄ • tateClass Cres_K c_K`.
  rw [← tateClassOfCocycle_map_naturality, ← tateSurjInflation_tateClassOfCocycle]
  -- STEP 1 (reuse `residualInflationHgamma_step1`):
  --   `tateClass Cres_U c_U = iso_cod.hom (tateClass C^U γ_U)`.
  have hstep1 := residualInflationHgamma_step1 C fm U
  have hclass :
      tateClassOfCocycle
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
          (cofinalResidualCocycleLayer fm U)
        = (TateCohomology.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
            (cofinalResidualLayerCollapseIso C U).symm 2).hom.hom
            (tateClassOfCocycle (Rep.quotientToInvariants C (U : Subgroup G))
              (fundamentalCocycleLayer fm U.toOpenSubgroup)) := by
    have h := congrArg
      (fun t => (TateCohomology.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv U)
          (cofinalResidualLayerCollapseIso C U).symm 2).hom.hom t) hstep1
    simpa using h
  -- transport (`residualTateSurjInflation_transport` with the hfix-free ψ₀).
  have happ := congrArg
    (fun m => m.hom (tateClassOfCocycle (Rep.quotientToInvariants C (U : Subgroup G))
      (fundamentalCocycleLayer fm U.toOpenSubgroup)))
    (residualTateSurjInflation_transport C U K hKU
      (residualInflationForwardHgammaPsi C U K hKU)
      (residualInflationForwardHgammaPsi_hom C U K hKU))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  -- happ : inf_q̄ (iso_cod.hom (tateClass C^U γ_U)) = iso_dom₀.hom (inf_π₂ (tateClass C^U γ_U)).
  rw [hclass, happ]
  -- Morphism STEP 3: naturality split with `g = fixedIncl`, `φ' = (collapse C K).symm`.
  have hcomp :
      (Rep.resFunctor (cofinalResidualQuotientEquiv K).toMonoidHom).map
          (ContinuousCohomology.fixedIncl (reciprocity_le_toSubgroup K U hKU))
        ≫ (cofinalResidualLayerCollapseIso C K).symm.hom
      = (residualInflationForwardHgammaPsi C U K hKU).hom
        ≫ residualCoeffReconMorphismC C U K (reciprocity_le_toSubgroup K U hKU) := by
    apply Rep.hom_ext
    apply DFunLike.ext
    intro x
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
    apply Subtype.ext
    apply Subtype.ext
    rw [residualCoeffReconMorphismC_hom_coe,
      ← residualInflationForwardHgammaPsi_hom C U K hKU]
    rfl
  have hnat := TateCohomology.tateCohomologyIsoOfCompatiblePair_naturality
    (cofinalResidualQuotientEquiv K) (residualInflationForwardHgammaPsi C U K hKU)
    (cofinalResidualLayerCollapseIso C K).symm
    (ContinuousCohomology.fixedIncl (reciprocity_le_toSubgroup K U hKU))
    (residualCoeffReconMorphismC C U K (reciprocity_le_toSubgroup K U hKU)) hcomp 2
  have hnatapp := congrArg
    (fun m => m.hom ((tateSurjInflation (reciprocitySurj K U hKU)
        (Rep.quotientToInvariants C (U : Subgroup G)) 2 (by norm_num)).hom
      (tateClassOfCocycle (Rep.quotientToInvariants C (U : Subgroup G))
        (fundamentalCocycleLayer fm U.toOpenSubgroup)))) hnat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnatapp
  -- hnatapp : iso_K.hom (fixedIncl_* Z) = φ_* (iso_dom₀.hom Z), with Z = inf_π₂ (tateClass C^U
  -- γ_U).
  rw [← hnatapp]
  -- STEP 2 (`tateSurjInflation_fixedIncl_inflGammaRel`): fixedIncl_* Z = #ker π₂ • tateClass C^K
  -- γ_K.
  rw [tateSurjInflation_fixedIncl_inflGammaRel (A := C) fm K U hKU]
  -- Push `iso_K.hom` across the scalar and onto the canonical residual K-cocycle.
  rw [map_nsmul, tateCohomologyIsoOfCompatiblePair_hom_tateClassOfCocycle,
    cofinalResidualCocycleLayer_eq_transport fm K, Iso.symm_hom]
  -- Reconcile the two `#ker` presentations `#ker π₂ = #ker q̄`.
  exact congrArg (fun n => n • _) (natCard_ker_reciprocitySurj_eq U K hKU)

set_option linter.unusedDecidableInType false in
omit [TotallyDisconnectedSpace G] in
/-- **hgamma, honest forward-morphism route (drops `hfixU`/`hfixC`).**  The exact
`hgamma` hypothesis consumed by the route-2 change-of-group core primitive
`nakayamaTatePontryaginEquiv_infMor_naturality`
(`InflationForwardMorphismNTNat.lean`), at
`π = q̄ = homReducedQuot U K U K`,
`C = Cres_U = Rep.quotientToInvariants (Rep.quotientToInvariants C U) N_U`,
`c = cofinalResidualCocycleLayer fm U`,
`D = Cres_K = Rep.quotientToInvariants (Rep.quotientToInvariants C K) N_K`,
`cD = cofinalResidualCocycleLayer fm K`, and the **honest forward morphism**
`φ = residualCoeffReconMorphismC C U K hKU : res q̄ Cres_U ⟶ Cres_K` (`K ≤ U` only).

The composite `φ_* ∘ inf` sends the canonical residual fundamental class of
`Cres_U` (over `Q_U`) to `#ker q̄` times the canonical residual fundamental class of
`Cres_K` (over `Q_K`).  This is the genuinely faithful `cf:inv-map`(ii) content:
**at cocycle level** it is the class identity
`[mapCocycles₂ q̄ φ.hom (cofinalResidualCocycleLayer fm U)] = #ker q̄ • [c_K]`, NOT a
cocycle equality (see the module note / the parent task `notes:` REFUTATION: the
task-invented cocycle-level relation `mapCocycles₂ q̄ φ.hom c_U = c_K` is FALSE for
`#ker q̄ > 1`, since by functoriality of `tateSurjInflation` the intended File-1/File-2
split statements each collapse to `(#ker−1)•(fundamental class) = 0`).  The
`#ker q̄ = [U:K]` factor here is honest (comparing two *different* fundamental
cocycles' classes) and does NOT cancel — it is threaded to cluster C, where it
cancels against the class-module-morphism duality factor `n = [U:K]`.

Drops `hfixU`/`hfixC`; carries only `K ≤ U`. -/
-- blueprint.tex eq:finrec-infl-gamma / cf:inv-map(ii) — hgamma, honest morphism route (no hfix)
theorem residualInflationForwardHgamma
    (C : Rep ℤ G) (fm : FormationModule C)
    (U K : OpenNormalSubgroup G) (hKU : K ⟶ U)
    [Finite (G ⧸ (U : Subgroup G))] [Finite (G ⧸ (K : Subgroup G))]
    [DecidableEq (G ⧸ (U : Subgroup G))] [DecidableEq (G ⧸ (K : Subgroup G))]
    [Finite ((G ⧸ (U : Subgroup G)) ⧸
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))]
    [Finite ((G ⧸ (K : Subgroup G)) ⧸
        ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))))]
    [DecidableEq ((G ⧸ (U : Subgroup G)) ⧸
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))]
    [DecidableEq ((G ⧸ (K : Subgroup G)) ⧸
        ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))))] :
    ((tateCohomologyFunctor (R := ℤ) 2).map
          (residualCoeffReconMorphismC C U K (reciprocity_le_toSubgroup K U hKU))).hom
        ((tateSurjInflation (homReducedQuot U K U K (reciprocity_le_toSubgroup K U hKU)
              (reciprocity_le_toSubgroup K U hKU))
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) 2 (le_refl 2)).hom
          (tateClassOfCocycle
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
            (cofinalResidualCocycleLayer fm U)))
      = (Nat.card ↥(homReducedQuot U K U K (reciprocity_le_toSubgroup K U hKU)
            (reciprocity_le_toSubgroup K U hKU)).ker)
          • tateClassOfCocycle
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (K : Subgroup G))
                ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))))
              (cofinalResidualCocycleLayer fm K) := by
  -- MACHINE-CHECKED REDUCTION.  STEP A (`tateSurjInflation_tateClassOfCocycle`,
  -- inflation functoriality in degree 2) rewrites
  --   `inf (tateClass Cres_U c_U) = tateClass (res q̄ Cres_U) ((mapCocycles₂ q̄ 𝟙) c_U)`;
  -- STEP B (`tateClassOfCocycle_map_naturality`, morphism-naturality of
  -- `tateClassOfCocycle` under the honest forward morphism `φ`) then rewrites
  --   `φ_* (tateClass (res q̄ Cres_U) d) = tateClass Cres_K ((mapCocycles₂ id φ.hom) d)`.
  -- Both are genuine functoriality content (verified by `lake build`); the ONLY
  -- remaining obligation is the honest `cf:inv-map`(ii) class identity STEP C,
  -- deferred to the strictly-smaller child (a pure cocycle-class comparison over
  -- `Q_K`, with the inflation functor and the forward-map functor eliminated).
  rw [tateSurjInflation_tateClassOfCocycle, tateClassOfCocycle_map_naturality]
  exact residualInflationForwardHgammaClassId C fm U K hKU

end ClassFieldTheory
