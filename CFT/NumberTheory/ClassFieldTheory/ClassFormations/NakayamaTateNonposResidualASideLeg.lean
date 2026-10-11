/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateNonposLayerNatural

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateNonposResidualNTRecon

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.HomLayerCoeffReductionInfNat


/-!
# A-side leg identity for the nonpos residual clause `-3-2` (`i ≤ 0`)

The nonpositive-degree residual clause of the cofinal Hom-side naturality square
(`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-2`) is assembled (`-3-2-3`) from the
landed nonpos **deflation** tool
`ClassFieldTheory.nakayamaTatePontryaginEquiv_deflation_naturality`
(`FiniteNakayamaTatePontryaginNatDefl.lean`) applied at the reduced quotient
surjection `q̄ : Q_{V.obj} ↠ Q_{W.obj}` (`cofinalNonposReducedQuot`).  That tool
produces its A-side leg as
`PontryaginDual.map (finiteHeartAInflationCMH q̄ M i hi)`, with
`M = Rep.quotientToInvariants (Rep.quotientToInvariants A W.obj) N_W`
— the Pontryagin dual of the honest Tate quotient **inflation**
`finiteHeartAInflation` (`tateSurjInflation` at degree `2 - i ≥ 2`) over `q̄`.

The honest cofinal A-side transition target is `cofinalNonposReducedATransition`
(`NakayamaTateNonposLayerNatural.lean`, the `tau2` intermediate), whose endpoints
are the W-native `finiteLayerSystem` layers, transported through the Noether-III
factor `cofinalNonposASideFactor` (`f3`).

This module supplies deliverable
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-2-2`: the A-side **leg** identity that
identifies the two legs after transport through the coefficient reconciliation iso
`cofinalNonposResACoeffIso` (deliverable (C) of `-3-2-1-2`).  It is the `i ≤ 0`
DEFLATION mirror of the pos-degree A-side match
`class-formations-8-1-1-1-2-1-3-1-2-1-1-1-3-3-2`, with the opposite variance
(`-4-1-3` delivers an A-side inflation-dual at degree `2 - i ≥ 2`, not a
deflation-dual).

## Naming (recon-`V`/`W` vs trivializing-layer `V`/`W`)

For a layer transition `f : V ⟶ W` of the trivializing subsystem we have
`V.obj ≤ W.obj`.  The reconciliation infrastructure `cofinalNonposReducedQuot` /
`cofinalNonposResACoeffIso` takes its *first* argument as the **larger** subgroup
(with `hWV : recon-W ≤ recon-V`), so here `recon-V := W.obj` and
`recon-W := V.obj`, `hWV := (V.obj ≤ W.obj)`.  Hence
`q̄ = cofinalNonposReducedQuot W.obj V.obj hVW : Q_{V.obj} →* Q_{W.obj}`, and the
A-side coefficient module for the tool is
`Rep.quotientToInvariants (Rep.quotientToInvariants A W.obj) N_{W.obj}` over `Q_{W.obj}`.

## Main result

* `ClassFieldTheory.cofinalNonposASideLeg` — the leg identity

  ```
  PontryaginDual.map (finiteHeartAInflationCMH q̄
      (Rep.quotientToInvariants (Rep.quotientToInvariants A W.obj) N_W) i hi)
    = (cofinalNonposReducedATransition A i hi f).comp
        (pontryaginDualLayerCongr
          ((tateCohomologyFunctor (2 - i)).mapIso
            (cofinalNonposResACoeffIso A W.obj V.obj hVW W.property))).symm.toMonoidHom
  ```

  Both sides are `MonoidHom`s `PD(Ĥ²⁻ⁱ(Q_{V.obj}, res q̄ M)) →* PD(Ĥ²⁻ⁱ(Q_{W.obj}, M))`, with
  `M = Rep.quotientToInvariants (Rep.quotientToInvariants A W.obj) N_W`.  The content is that the
  abstract quotient inflation `finiteHeartAInflation` (`tateSurjInflation` over `q̄`)
  and the honest profinite A-layer inflation `(finiteLayerSystem A (2-i).toNat).map …`
  (packaged in `cofinalNonposReducedATransition` via `cofinalNonposATransition`
  transported by `cofinalNonposASideFactor`) are the SAME inflation, reconciled by
  the Noether-III `(A^{W.obj})^{N_W} ≅ A^{W.obj}` identification.  Proof deferred.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Opposite
open TateCohomology TateCohomology ClassFieldTheory ContinuousCohomology
open ContinuousCohomology (IsFixedBy)

namespace ClassFieldTheory
-- Route P (p15-finite-refactor-8-5): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
/-- Mathlib's `tateCohomology` needs `Fintype`; the binders here are `[Finite _]`. Replaces
port-source's file-level `attribute [local instance] Fintype.ofFinite` (rule 1). -/
noncomputable local instance instFintypeOfFiniteNakayamaTateNonposResidualASideLeg
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-- `rfl`-unfolding of `pontryaginDualLayerCongr` (forward) as a `PontryaginDual.map`. -/
private lemma pdlc_apply' {X Y : ModuleCat ℤ}
    [TopologicalSpace (Multiplicative ↥X)] [DiscreteTopology (Multiplicative ↥X)]
    [TopologicalSpace (Multiplicative ↥Y)] [DiscreteTopology (Multiplicative ↥Y)]
    (e : X ≅ Y) (x : PontryaginDual (Multiplicative ↥Y)) :
    pontryaginDualLayerCongr e x = PontryaginDual.map (layerHomToMulCont e.hom) x := rfl

/-- `rfl`-unfolding of `(pontryaginDualLayerCongr _).symm` as a `PontryaginDual.map`. -/
private lemma pdlc_symm_apply' {X Y : ModuleCat ℤ}
    [TopologicalSpace (Multiplicative ↥X)] [DiscreteTopology (Multiplicative ↥X)]
    [TopologicalSpace (Multiplicative ↥Y)] [DiscreteTopology (Multiplicative ↥Y)]
    (e : X ≅ Y) (x : PontryaginDual (Multiplicative ↥X)) :
    (pontryaginDualLayerCongr e).symm x = PontryaginDual.map (layerHomToMulCont e.inv) x := rfl

-- port-source binds `[DecidableEq Γ]` explicitly (statement kept, TechDebt §12).
set_option linter.unusedDecidableInType false in
/-- `rfl`-identification of `pontryaginDualLayerCongr` of a `(tateCohomologyFunctor j)`
`mapIso` with `PontryaginDual.map` of the `multiplicativeCtsHom` of the underlying
degree-`j` Tate map.  Generic (only `ψ`, `j`, and the applied point vary); the layer
topology instances are picked up from the call site.  Consumed by the nonpos residual
assembly to turn the outer `pontryaginDualLayerCongr` into the `PontryaginDual.map
(multiplicativeCtsHom …)` produced by `nakayamaTatePontryaginEquiv_moduleIso_naturality`. -/
-- blueprint.tex foundations:H-2-ab (profinite remark) — dualised layer iso as `PontryaginDual.map`
lemma pontryaginDualLayerCongr_mapIso_apply {Γ : Type} [Group Γ] [Finite Γ] [DecidableEq Γ]
    {A₁ A₂ : Rep ℤ Γ} (ψ : A₁ ≅ A₂) (j : ℤ)
    [TopologicalSpace ↥((tateCohomologyFunctor (R := ℤ) (G := Γ) j).obj A₁)]
    [DiscreteTopology ↥((tateCohomologyFunctor (R := ℤ) (G := Γ) j).obj A₁)]
    [TopologicalSpace ↥((tateCohomologyFunctor (R := ℤ) (G := Γ) j).obj A₂)]
    [DiscreteTopology ↥((tateCohomologyFunctor (R := ℤ) (G := Γ) j).obj A₂)]
    (x : PontryaginDual (Multiplicative ↥((tateCohomologyFunctor (R := ℤ) (G := Γ) j).obj A₂))) :
    pontryaginDualLayerCongr ((tateCohomologyFunctor (R := ℤ) (G := Γ) j).mapIso ψ) x
      = PontryaginDual.map
          (multiplicativeCtsHom
            ((tateCohomologyFunctor (R := ℤ) (G := Γ) j).map ψ.hom).hom.toAddMonoidHom) x := rfl

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]

/-- **The A-side dualization factor `f3`, at the `ModuleCat` (un-dualized) level.**
This is the exact layer iso `e3` that `cofinalNonposASideFactor` dualizes: the
Noether-III collapse at `H = F = U`
(`QuotientGroup.quotientQuotientEquivQuotient`/`infTransCoeffIso`) followed by
the `Ĥ^{2-i} ↔ H^{2-i}` comparison (`tateCohomologyIsoGroupCohomology`, degree
relabel).  Exposing it as a named iso lets us state the ModuleCat-level primal match
`cofinalNonposASidePrimalMatch` and rewrite `cofinalNonposASideFactor` to
`pontryaginDualLayerCongr` of it (bridge lemma `cofinalNonposASideFactor_eq`). -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, A-side dualization iso, ModuleCat level)
@[implicit_reducible]
noncomputable def cofinalNonposASideFactorIso (i : ℤ) (hi : i ≤ 0)
    (U : OpenNormalSubgroup G) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI := neZero_twoSubToNat hi
    (finiteLayerSystem A (2 - i).toNat).obj (op U)
      ≅ (_root_.tateCohomologyFunctor (2 - i)).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := by
  classical
  haveI := neZero_twoSubToNat hi
  have hdeg2 : (((2 - i).toNat : ℤ)) = 2 - i := Int.toNat_of_nonneg (by omega)
  letI : (U : Subgroup G).Normal := (U).isNormal'
  haveI hN : ((U : Subgroup G).map
      (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  let aIso :=
    TateCohomology.tateCohomologyIsoOfCompatiblePair
      (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
        (le_refl _)).symm
      (TateCohomology.infTransCoeffIso A (U : Subgroup G) (U : Subgroup G)
        (le_refl _)) (2 - i)
  let hcast :
      tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (((2 - i).toNat : ℤ))
        ≅ tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i) :=
    eqToIso (by rw [hdeg2])
  exact (TateCohomology.tateCohomologyIsoGroupCohomology
      (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i).toNat).symm ≪≫ hcast ≪≫ aIso.symm

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Module.Free ℤ A] in
/-- **Bridge lemma**: `cofinalNonposASideFactor` is the Pontryagin dualization
(`pontryaginDualLayerCongr`) of the ModuleCat-level iso `cofinalNonposASideFactorIso`.
Definitional (`rfl`), since `cofinalNonposASideFactor` is *defined* as
`pontryaginDualLayerCongr e3` with `e3 = cofinalNonposASideFactorIso`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, A-side dualization factor bridge)
theorem cofinalNonposASideFactor_eq (i : ℤ) (hi : i ≤ 0) (U : OpenNormalSubgroup G) :
    cofinalNonposASideFactor A i hi U
      = pontryaginDualLayerCongr (cofinalNonposASideFactorIso A i hi U) := rfl

/-- **Degree relabel of the Tate coefficient-functoriality map.**  For `m = m'`,
`(tateCohomologyFunctor m).map φ` is the one at `m'` conjugated by the degree-cast
`eqToHom`s.  Local bookkeeping companion to `cofinalNonposASide_CP_degree_cast`. -/
private lemma cofinalNonposASide_functor_map_degree_cast {k H : Type}
    [CommRing k] [Group H] [Finite H] {X Y : Rep k H} (φ : X ⟶ Y) {m m' : ℤ} (h : m = m') :
    (_root_.tateCohomologyFunctor m).map φ
      = eqToHom (by rw [h]) ≫ (_root_.tateCohomologyFunctor m').map φ
          ≫ eqToHom (by rw [h]) := by
  subst h; simp

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
omit [Module.Finite ℤ A] [Module.Free ℤ A] in
/-- **Ordinary group-cohomology core of the A-side primal match** (`i ≤ 0`).
After stripping the Tate/group comparison isos `tateCohomologyIsoGroupCohomology`,
the primal A-side match reduces to this ordinary group-cohomology square: the
reduced-quotient inflation `map q̄ (𝟙)` followed by the coefficient reconciliation
`cofinalNonposResACoeffIso` and the V-side Noether-III relabel equals the W-side
Noether-III relabel followed by the honest finite-layer inflation `inflationMap`.

Proof: both composites fold, via `groupCohomology.map_comp`, to a single
`groupCohomology.map`; they agree by `groupCohomology.map_congr` — the change-of-group homs
agree (`homLayerCoeffReductionRelabelHom` with `W_U = U = W.obj`, `W_K = K = V.obj`,
using `homReducedQuot W V W V = q̄` and
`QuotientGroup.quotientQuotientEquivQuotient U U = quotientQuotientEquivQuotient`)
and the two coefficient morphisms are identity on underlying `A`-vectors. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); cf:nakayama-tate-profinite (i ≤ 0)
-- (ordinary group-cohomology core of the A-side primal match)
theorem cofinalNonposASideOrdinarySquare
    {V W : (trivializingProperty A).FullSubcategory} (f : V ⟶ W) (n : ℕ) :
    letI : (V.obj : Subgroup G).Normal := V.obj.isNormal'
    letI : (W.obj : Subgroup G).Normal := W.obj.isNormal'
    letI : ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))).Normal :=
      Subgroup.Normal.map (V.obj).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))).Normal :=
      Subgroup.Normal.map (W.obj).isNormal' _ (QuotientGroup.mk'_surjective _)
    groupCohomology.map
          (cofinalNonposReducedQuot W.obj V.obj (leOfHom ((trivializingProperty A).ι.map f)))
          (𝟙 (Rep.res (cofinalNonposReducedQuot W.obj V.obj
              (leOfHom ((trivializingProperty A).ι.map f)))
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
              ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))))) n
        ≫ groupCohomology.map (MonoidHom.id _)
            (cofinalNonposResACoeffIso A W.obj V.obj
              (leOfHom ((trivializingProperty A).ι.map f)) W.property).hom n
        ≫ groupCohomology.map
            (QuotientGroup.quotientQuotientEquivQuotient (V.obj : Subgroup G) (V.obj : Subgroup G)
              (le_refl _)).symm.toMonoidHom
            (infTransCoeffIso A (V.obj : Subgroup G) (V.obj : Subgroup G) (le_refl _)).hom n
      = groupCohomology.map
          (QuotientGroup.quotientQuotientEquivQuotient (W.obj : Subgroup G) (W.obj : Subgroup G)
            (le_refl _)).symm.toMonoidHom
          (infTransCoeffIso A (W.obj : Subgroup G) (W.obj : Subgroup G) (le_refl _)).hom n
        ≫ inflationMap (A := A) (leOfHom ((trivializingProperty A).ι.map f)) n := by
  classical
  let : (V.obj : Subgroup G).Normal := V.obj.isNormal'
  let : (W.obj : Subgroup G).Normal := W.obj.isNormal'
  let : ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))).Normal :=
    Subgroup.Normal.map (V.obj).isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))).Normal :=
    Subgroup.Normal.map (W.obj).isNormal' _ (QuotientGroup.mk'_surjective _)
  have hVW : (V.obj : Subgroup G) ≤ (W.obj : Subgroup G) :=
    leOfHom ((trivializingProperty A).ι.map f)
  rw [inflationMap,
    ← Category.assoc, ← groupCohomology.map_comp, ← groupCohomology.map_comp,
    ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ n
  · -- group-hom relabel triangle
    have hrel := homLayerCoeffReductionRelabelHom (G := G) W.obj V.obj W.obj V.obj
      hVW hVW (le_refl _) (le_refl _)
    -- `q̄ ∘ id ∘ ēV.symm = ēW.symm ∘ (quotient transition)`
    simp only [cofinalNonposReducedQuot, MonoidHom.comp_id]
    exact hrel.symm
  · -- coefficient morphisms agree on underlying `A`-vectors
    simp only [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap, fixedIncl_hom_toLinearMap]
    refine DFunLike.ext _ _ fun x => ?_
    refine Subtype.ext ?_
    simp only [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply,
      Rep.hom_id, Representation.IntertwiningMap.id_apply, Submodule.coe_inclusion]
    exact (infTransCoeffIso_hom_hom_apply_coe A _ _ _ _).trans
      ((cofinalNonposResCoeffIso_hom_apply_coe A W.obj V.obj hVW W.property x).trans
        (infTransCoeffIso_hom_hom_apply_coe A _ _ _ x).symm)

set_option backward.isDefEq.respectTransparency false in
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Module.Free ℤ A] in
/-- **Primal (ModuleCat-level) A-side match** (child
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-2-2-1`).  Stripped of all Pontryagin /
character machinery, the A-side leg identity reduces to this equation of
Tate-cohomology morphisms `Ĥ²⁻ⁱ(Q_{W.obj}, M) ⟶ Ĥ²⁻ⁱ(Q_{V.obj}, res q̄ M)`
(where `M = (A^{W.obj})^{N_W}`, `q̄ = cofinalNonposReducedQuot W.obj V.obj hVW`):
the abstract quotient **inflation** `finiteHeartAInflation q̄ M`
(`= tateSurjInflation q̄ M (2-i)`) equals the honest profinite A-layer inflation
`(finiteLayerSystem A (2-i).toNat).map ((trivializingProperty A).ι.map f).op`,
sandwiched by the Noether-III A-side dualization iso `cofinalNonposASideFactorIso`
(`f3`, the `(A^□)^{N_□} ≅ A^□` / `finiteLayerSystem` reconciliation) at both
endpoints and the (C) coefficient reconciliation `cofinalNonposResACoeffIso` on the
source.  Both sides are the SAME inflation; the content is that the abstract
quotient-inflation transport data and the honest layer-inflation transport data
agree under the `N_W = ⊥` collapse.  This is the `i ≤ 0` inflation-dual mirror of
the pos-degree primal match `cofinalHomSidePosLayerResidualASidePrimalMatch`.
Deferred to the child task. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); cf:nakayama-tate-profinite (i ≤ 0)
-- Long proof (≈46 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  Yes: three `_comp_isoGroupCohomology` restatements (≈15 lines of
--   explicit Noether-III / reconciliation terms) feed one rewrite into the ordinary square.
-- * Extract / fix a construction?  The ordinary core is already extracted
--   (`cofinalNonposASideOrdinarySquare`, `cofinalNonposASide_CP_degree_cast`); nothing further.
-- * Suboptimal or circular?  No.
theorem cofinalNonposASidePrimalMatch (i : ℤ) (hi : i ≤ 0)
    {V W : (trivializingProperty A).FullSubcategory} (f : V ⟶ W) :
    letI : (V.obj : Subgroup G).Normal := V.obj.isNormal'
    letI : (W.obj : Subgroup G).Normal := W.obj.isNormal'
    letI : ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))).Normal :=
      Subgroup.Normal.map (V.obj).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))).Normal :=
      Subgroup.Normal.map (W.obj).isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI := neZero_twoSubToNat hi
    finiteHeartAInflation
        (cofinalNonposReducedQuot W.obj V.obj (leOfHom ((trivializingProperty A).ι.map f)))
        (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
          ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) i hi
      = (cofinalNonposASideFactorIso A i hi W.obj).inv
        ≫ (finiteLayerSystem A (2 - i).toNat).map ((trivializingProperty A).ι.map f).op
        ≫ (cofinalNonposASideFactorIso A i hi V.obj).hom
        ≫ ((tateCohomologyFunctor (2 - i)).mapIso
            (cofinalNonposResACoeffIso A W.obj V.obj
              (leOfHom ((trivializingProperty A).ι.map f)) W.property)).inv := by
  classical
  let : (V.obj : Subgroup G).Normal := V.obj.isNormal'
  let : (W.obj : Subgroup G).Normal := W.obj.isNormal'
  let : ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))).Normal :=
    Subgroup.Normal.map (V.obj).isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))).Normal :=
    Subgroup.Normal.map (W.obj).isNormal' _ (QuotientGroup.mk'_surjective _)
  have := neZero_twoSubToNat hi
  have hdeg2 : (((2 - i).toNat : ℤ)) = 2 - i := Int.toNat_of_nonneg (by omega)
  simp only [← Category.assoc]
  rw [Iso.eq_comp_inv, ← Iso.comp_inv_eq]
  rw [finiteHeartAInflation, tateSurjInflation, cofinalNonposASideFactorIso,
    cofinalNonposASideFactorIso]
  simp only [Iso.trans_inv, Iso.symm_inv, eqToIso.inv,
    Functor.mapIso_hom, Category.assoc]
  rw [tateCohomologyIsoOfCompatiblePair_hom_degree_cast _ _ hdeg2.symm,
    tateCohomologyIsoOfCompatiblePair_hom_degree_cast _ _ hdeg2.symm,
    cofinalNonposASide_functor_map_degree_cast _ hdeg2.symm]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hcompW := (Iso.eq_comp_inv _).mpr
    (tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology
      (QuotientGroup.quotientQuotientEquivQuotient (W.obj : Subgroup G) (W.obj : Subgroup G)
        (le_refl _)).symm
      (infTransCoeffIso A (W.obj : Subgroup G) (W.obj : Subgroup G) (le_refl _)) (2 - i).toNat)
  have hcompV := (Iso.eq_comp_inv _).mpr
    (tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology
      (QuotientGroup.quotientQuotientEquivQuotient (V.obj : Subgroup G) (V.obj : Subgroup G)
        (le_refl _)).symm
      (infTransCoeffIso A (V.obj : Subgroup G) (V.obj : Subgroup G) (le_refl _)) (2 - i).toNat)
  have hcompC := (Iso.eq_comp_inv _).mpr
    (tateCohomologyFunctor_map_comp_isoGroupCohomology
      (cofinalNonposResACoeffIso A W.obj V.obj
        (leOfHom ((trivializingProperty A).ι.map f)) W.property).hom (2 - i).toNat)
  -- Replace each comparison iso by its group-cohomology intertwiner (`Iso.eq_comp_inv`
  -- form of the `_comp_isoGroupCohomology` lemmas), exposing an ordinary
  -- group-cohomology equation flanked by cancelling `tateCohomologyIsoGroupCohomology`
  -- inv/hom pairs.
  rw [hcompW, hcompV, hcompC]
  rw [groupCohomology.functor_map]
  simp only [quotOfQuot, Category.assoc, Category.comp_id, Iso.inv_hom_id,
    Iso.inv_hom_id_assoc]
  -- After cancelling the matching `tateCohomologyIsoGroupCohomology` inv/hom pairs, both
  -- sides share the common prefix `eqToHom ≫ TGI(M_W).hom`; the remaining cores are the
  -- ordinary group-cohomology square `cofinalNonposASideOrdinarySquare`.
  rw [cofinalNonposASideOrdinarySquare A f (2 - i).toNat]
  rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Module.Free ℤ A] in
/-- Pointwise `rfl`-evaluation of the deflation tool's A-side leg
`PontryaginDual.map (finiteHeartAInflationCMH q̄ M i hi)`, stated at the
`tateCohomologyFunctor`-object spelling of `cofinalNonposASideLeg` so that `rw` fires there. -/
private lemma cofinalNonposASideLeg_lhs_apply (i : ℤ) (hi : i ≤ 0)
    {V W : (trivializingProperty A).FullSubcategory} (f : V ⟶ W) :
    letI : (V.obj : Subgroup G).Normal := V.obj.isNormal'
    letI : (W.obj : Subgroup G).Normal := W.obj.isNormal'
    letI : ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))).Normal :=
      Subgroup.Normal.map (V.obj).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))).Normal :=
      Subgroup.Normal.map (W.obj).isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI := neZero_twoSubToNat hi
    ∀ (χ : PontryaginDual (Multiplicative ↥((tateCohomologyFunctor (2 - i)).obj
          (Rep.res (cofinalNonposReducedQuot W.obj V.obj
              (leOfHom ((trivializingProperty A).ι.map f)))
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
              ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))))))))
      (y : Multiplicative ↥((tateCohomologyFunctor (2 - i)).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
            ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))))),
    ((PontryaginDual.map (finiteHeartAInflationCMH
        (cofinalNonposReducedQuot W.obj V.obj (leOfHom ((trivializingProperty A).ι.map f)))
        (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
          ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) i hi) :
        PontryaginDual (Multiplicative ↥((tateCohomologyFunctor (2 - i)).obj
          (Rep.res (cofinalNonposReducedQuot W.obj V.obj
              (leOfHom ((trivializingProperty A).ι.map f)))
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
              ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))))))) →*
        PontryaginDual (Multiplicative ↥((tateCohomologyFunctor (2 - i)).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
            ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))))))) χ) y
      = χ (Multiplicative.ofAdd ((finiteHeartAInflation
          (cofinalNonposReducedQuot W.obj V.obj (leOfHom ((trivializingProperty A).ι.map f)))
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
            ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) i hi).hom
          (Multiplicative.toAdd y))) := fun _ _ => rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Module.Free ℤ A] in
/-- Pointwise `rfl`-evaluation of the honest cofinal A-side transition `tau2`
(`cofinalNonposReducedATransition`) after the coefficient-reconciliation transport, stated at
the spelling of `cofinalNonposASideLeg` so that `rw` fires there: a character `χ` is pulled
back along the ModuleCat composite of the primal match `cofinalNonposASidePrimalMatch`. -/
private lemma cofinalNonposASideLeg_rhs_apply (i : ℤ) (hi : i ≤ 0)
    {V W : (trivializingProperty A).FullSubcategory} (f : V ⟶ W) :
    letI : (V.obj : Subgroup G).Normal := V.obj.isNormal'
    letI : (W.obj : Subgroup G).Normal := W.obj.isNormal'
    letI : ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))).Normal :=
      Subgroup.Normal.map (V.obj).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))).Normal :=
      Subgroup.Normal.map (W.obj).isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI := neZero_twoSubToNat hi
    ∀ (χ : PontryaginDual (Multiplicative ↥((tateCohomologyFunctor (2 - i)).obj
          (Rep.res (cofinalNonposReducedQuot W.obj V.obj
              (leOfHom ((trivializingProperty A).ι.map f)))
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
              ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))))))))
      (y : Multiplicative ↥((tateCohomologyFunctor (2 - i)).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
            ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))))),
    ((cofinalNonposReducedATransition A i hi f).comp
          (pontryaginDualLayerCongr
            ((tateCohomologyFunctor (2 - i)).mapIso
              (cofinalNonposResACoeffIso A W.obj V.obj
                (leOfHom ((trivializingProperty A).ι.map f)) W.property))).symm.toMonoidHom) χ y
      = χ (Multiplicative.ofAdd
          (((tateCohomologyFunctor (2 - i)).mapIso
              (cofinalNonposResACoeffIso A W.obj V.obj
                (leOfHom ((trivializingProperty A).ι.map f)) W.property)).inv.hom
            ((cofinalNonposASideFactorIso A i hi V.obj).hom.hom
              (((finiteLayerSystem A (2 - i).toNat).map
                  ((trivializingProperty A).ι.map f).op).hom
                ((cofinalNonposASideFactorIso A i hi W.obj).inv.hom
                  (Multiplicative.toAdd y)))))) := fun _ _ => rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Module.Free ℤ A] in
/-- **A-side leg identity for the nonpos residual clause** (`i ≤ 0`, deliverable
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-2-2`).

For a layer transition `f : V ⟶ W` of the trivializing subsystem
(`V.obj ≤ W.obj`), write `q̄ = cofinalNonposReducedQuot W.obj V.obj hVW`.  The
A-side leg of the deflation tool `-4-1-3` at `π = q̄`, namely
`PontryaginDual.map (finiteHeartAInflationCMH q̄ M i hi)` with
`M = Rep.quotientToInvariants (Rep.quotientToInvariants A W.obj) N_W`,
agrees with the honest cofinal A-side transition
`cofinalNonposReducedATransition A i hi f` (`tau2`) after transport through the
coefficient reconciliation iso `cofinalNonposResACoeffIso` (deliverable (C) of
`-3-2-1-2`) on the source layer.

This is the inflation-dual analogue of the coefficient clause `-3-1`; it is what
lets the assembly `-3-2-3` chain the deflation tool's A-side leg into
`cofinalNonposReducedATransition` (`tau2`), consumed by the glue `-3-3`.  Content:
`tateSurjInflation q̄` (abstract quotient inflation) and the honest profinite
A-layer inflation packaged in `cofinalNonposATransition` are the SAME inflation,
reconciled by the Noether-III `(A^{W.obj})^{N_W} ≅ A^{W.obj}` identification. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); cf:nakayama-tate-profinite (i ≤ 0)
-- A-side leg identity of the nonpos residual clause
theorem cofinalNonposASideLeg (i : ℤ) (hi : i ≤ 0)
    {V W : (trivializingProperty A).FullSubcategory} (f : V ⟶ W) :
    letI : (V.obj : Subgroup G).Normal := V.obj.isNormal'
    letI : (W.obj : Subgroup G).Normal := W.obj.isNormal'
    letI : ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))).Normal :=
      Subgroup.Normal.map (V.obj).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))).Normal :=
      Subgroup.Normal.map (W.obj).isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI := neZero_twoSubToNat hi
    PontryaginDual.map (finiteHeartAInflationCMH
        (cofinalNonposReducedQuot W.obj V.obj (leOfHom ((trivializingProperty A).ι.map f)))
        (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
          ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) i hi)
      = (cofinalNonposReducedATransition A i hi f).comp
          (pontryaginDualLayerCongr
            ((tateCohomologyFunctor (2 - i)).mapIso
              (cofinalNonposResACoeffIso A W.obj V.obj
                (leOfHom ((trivializingProperty A).ι.map f)) W.property))).symm.toMonoidHom := by
  -- Content: the abstract quotient inflation `tateSurjInflation q̄` and the honest
  -- profinite A-layer inflation `(finiteLayerSystem A (2-i).toNat).map …` (packaged
  -- in `cofinalNonposReducedATransition` via `cofinalNonposATransition` transported
  -- by `cofinalNonposASideFactor`) are the SAME inflation, reconciled by the
  -- Noether-III `(A^{W.obj})^{N_W} ≅ A^{W.obj}` identification.
  -- MACHINE-CHECKED REDUCTION to the ModuleCat-level primal match
  -- `cofinalNonposASidePrimalMatch` (child `-3-2-2-1`): both legs are
  -- `PontryaginDual.map` of `layerHomToMulCont` of ModuleCat morphisms; going
  -- pointwise (`ext χ`, `ext y`) collapses every `pontryaginDualLayerCongr` /
  -- `PontryaginDual.map` layer to a character applied to `ofAdd (– (toAdd y))`,
  -- leaving exactly the primal ModuleCat equation applied at `toAdd y`.
  refine MonoidHom.ext (fun χ => ?_)
  refine PontryaginDual.ext (fun y => ?_)
  have happ := congrArg (fun m => (ModuleCat.Hom.hom m) (Multiplicative.toAdd y))
    (cofinalNonposASidePrimalMatch A i hi f)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  -- Both legs are evaluated pointwise by the `rfl`-lemmas `cofinalNonposASideLeg_lhs_apply` /
  -- `cofinalNonposASideLeg_rhs_apply`, stated at this goal's layer spelling so plain `rw`
  -- fires; what is left is `happ`.
  rw [cofinalNonposASideLeg_lhs_apply A i hi f, cofinalNonposASideLeg_rhs_apply A i hi f, happ]

end ClassFieldTheory
