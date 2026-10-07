/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.ResidualInflationHgamma
import CFT.ClassFormations.GenuineCSlotCollapse
import CFT.ClassFormations.RelativeInflation
import CFT.ClassFormations.ResidualTateSurjInflationTransport

/-!
# Genuine degree-2 fundamental-class inflation compatibility at `q̄` (`hgamma`)

Task `class-formations-8-…-3-3-9`.  This module supplies the exact `hgamma`
hypothesis consumed by `nakayamaTatePontryaginEquiv_deflationGenuine_naturality`
(`FiniteNakayamaTatePontryaginNatDeflGenuineNat.lean`) for the canonical cofinal
residual layer cocycles at `q̄ = cofinalNonposReducedQuot W V hVW`
(`V` finer, `W` coarser, `hVW : V ≤ W`).

The deliverable `cofinalNonposGenuineGammaRel` states that the degree-2 genuine-fine
inflation `RelativeInflation.tateInflation q̄.ker (C^V-par) 2` precomposed with the
compatible-pair transport `tateCohomologyIsoOfCompatiblePair (kerQuotEquiv q̄)
(genuineCSlotCollapse …)` carries the CANONICAL coarse residual fundamental class
`tateClassOfCocycle (C^W-par) (cofinalResidualCocycleLayer fm W)` to `#ker q̄` times
the CANONICAL fine residual fundamental class `tateClassOfCocycle (C^V-par)
(cofinalResidualCocycleLayer fm V)`.  Both cocycles are reciprocity-derived
(canonical), so the unit is forced to `1`.

## Route (presentation bridge; math content already landed)

The mathematical content — residual inflation of the canonical coarse fundamental
class equals `#ker q̄` times the canonical fine fundamental class — is already proved
in the honest forward-morphism presentation
`residualInflationForwardHgamma` (`ResidualInflationHgamma.lean`), which uses
`(tateCohomologyFunctor 2).map (residualCoeffReconMorphismC …) ∘ tateSurjInflation`.
This module supplies the **presentation bridge** `cofinalNonposGammaBridge`:

  `tateCohomologyIsoOfCompatiblePair (kerQuotEquiv q̄) (genuineCSlotCollapse …) ≫`
    `RelativeInflation.tateInflation q̄.ker (C^V-par) 2`
  `= tateSurjInflation q̄ (C^W-par) 2 ≫ (tateCohomologyFunctor 2).map`
      `(residualCoeffReconMorphismC C W V hVW)`

which reconciles the `RelativeInflation.tateInflation ≫ compatible-pair` presentation
(consumed by the deflation-genuine naturality) with the
`map(recon) ∘ tateSurjInflation` presentation (in which `residualInflationForwardHgamma`
is stated).  The bridge is a pure change-of-group functoriality identity: both sides
reduce, via `tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology`,
`tateCohomologyFunctor_map_comp_isoGroupCohomology`, and the defeq unfolding of
`RelativeInflation.tateInflation`, to `groupCohomology.map q̄ (identity-on-vectors
coefficient) 2` sandwiched by the positive-range comparison isos; the two coefficient
morphisms `res q̄ (C^W-par) → C^V-par` agree on underlying `C`-vectors, so
`groupCohomology.map_congr` (via `comp_kerQuotEquiv_mk'`, i.e. `kerQuotEquiv q̄ ∘ mk' q̄.ker = q̄`)
closes it.  No new fundamental-class or `#ker` content — that is entirely in
`residualInflationForwardHgamma`.

Source anchors: `blueprint.tex eq:finrec-infl-gamma`, `cf:nakayama-tate-profinite`
(i ≤ 0, deflation, canonical), `foundations:inf-res` (Prop. 1.29).
-/

open CategoryTheory Rep groupCohomology
open CFT.Foundations CFT.TateNakayama CFT.FiniteReciprocity
open CFT.ProfiniteCohomology (IsFixedBy)

namespace CFT.ClassFormations
-- Route P (p15-finite-refactor-8-5): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
/-- Mathlib's `tateCohomology` needs `Fintype`; the binders here are `[Finite _]`. Replaces
port-source's file-level `attribute [local instance] Fintype.ofFinite` (rule 1). -/
private noncomputable local instance instFintypeOfFiniteCofinalNonposGenuineGammaRel
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- port-source binds the `DecidableEq` instances explicitly (statement kept, TechDebt §12).
set_option linter.unusedDecidableInType false in
set_option backward.isDefEq.respectTransparency false in
omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Presentation bridge for the genuine residual `hgamma` at `q̄`.**  The
`RelativeInflation.tateInflation ≫ compatible-pair` presentation (with the honest
C-slot collapse `genuineCSlotCollapse`) coincides, as a morphism
`Ĥ²(Q_W, C^W-par) ⟶ Ĥ²(Q_V, C^V-par)`, with the `map(residualCoeffReconMorphismC) ∘
tateSurjInflation` presentation (in which `residualInflationForwardHgamma` is stated).
Pure change-of-group functoriality: both diagonals are `groupCohomology.map q̄` at
agreeing (vector-identity) coefficient morphisms. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); eq:finrec-infl-gamma — presentation bridge
theorem cofinalNonposGammaBridge
    (C : Rep ℤ G) (V W : OpenNormalSubgroup G)
    (hVW : (V : Subgroup G) ≤ (W : Subgroup G))
    [Finite ((G ⧸ (V : Subgroup G)) ⧸
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))]
    [Finite ((G ⧸ (W : Subgroup G)) ⧸
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))]
    [DecidableEq ((G ⧸ (V : Subgroup G)) ⧸
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))]
    [DecidableEq ((G ⧸ (W : Subgroup G)) ⧸
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))] :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map (V).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map (W).isNormal' _ (QuotientGroup.mk'_surjective _)
    (Foundations.tateCohomologyIsoOfCompatiblePair
          (kerQuotEquiv (cofinalNonposReducedQuot W V hVW)
            (cofinalNonposReducedQuot_surjective W V hVW))
          (genuineCSlotCollapse C V W hVW) 2).hom
        ≫ (RelativeInflation.tateInflation (cofinalNonposReducedQuot W V hVW).ker
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) 2)
      = tateSurjInflation (cofinalNonposReducedQuot W V hVW)
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
              ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) 2 (by norm_num)
        ≫ (tateCohomologyFunctor (2 : ℤ)).map
            (residualCoeffReconMorphismC C W V hVW) := by
  classical
  let : (V : Subgroup G).Normal := V.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  let : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map (V).isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map (W).isNormal' _ (QuotientGroup.mk'_surjective _)
  -- Unify `q̄ = cofinalNonposReducedQuot W V hVW` with its unfolded `homReducedQuot`
  -- form (the form carried by `residualCoeffReconMorphismC`'s domain), so the inner
  -- `Ĥ²(Q_V, res q̄ C^W-par)` comparison-iso junction between `tateSurjInflation` and
  -- the coefficient functoriality map cancels syntactically.
  simp only [cofinalNonposReducedQuot]
  -- **Helper (functoriality via the comparison isos).**  The Tate-range coefficient
  -- functoriality map coincides, under `tateCohomologyIsoGroupCohomology`, with the
  -- ordinary `groupCohomology.map (id)`.  (`exact` bridges the `↑(2:ℕ)` vs `(2:ℤ)`
  -- degree literals definitionally.)
  have hconv : ∀ {Q : Type} [Group Q] [Finite Q] [DecidableEq Q]
      {X Y : Rep ℤ Q} (φ : X ⟶ Y),
      (tateCohomologyFunctor (2 : ℤ)).map φ
        = ((Foundations.tateCohomologyIsoGroupCohomology X 2).hom
            ≫ groupCohomology.map (MonoidHom.id Q) φ 2)
          ≫ (Foundations.tateCohomologyIsoGroupCohomology Y 2).inv := by
    intro Q _ _ _ X Y φ
    have hnat := Foundations.tateCohomologyFunctor_map_comp_isoGroupCohomology
      (k := ℤ) (G := Q) φ 2
    rw [groupCohomology.functor_map] at hnat
    exact (CategoryTheory.Iso.eq_comp_inv _).mpr hnat
  -- **Helper (compatible-pair via the comparison isos).**
  have hcp := Foundations.tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology
    (kerQuotEquiv (homReducedQuot W V W V hVW hVW)
      (cofinalNonposReducedQuot_surjective W V hVW))
    (genuineCSlotCollapse C V W hVW) 2
  -- **Helper (surjective-quotient inflation, clean degree `2`).**  Working at a general
  -- `↑n` degree lets `Int.toNat_natCast` reduce `(↑n).toNat = n` (including the `NeZero`
  -- instance, present as `[NeZero n]`), so the internal comparison isos and degree-relabel
  -- `eqToHom`s reduce; the `(2 : ℤ)` specialisation follows definitionally.
  have hsurjGen : ∀ (n : ℕ) [NeZero n] (hn : 2 ≤ (n : ℤ)),
      tateSurjInflation (homReducedQuot W V W V hVW hVW)
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
            ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) (n : ℤ) hn
        = (Foundations.tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
                ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) n).hom
          ≫ groupCohomology.map (homReducedQuot W V W V hVW hVW)
              (𝟙 (Rep.res (homReducedQuot W V W V hVW hVW)
                (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
                  ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))))) n
          ≫ (Foundations.tateCohomologyIsoGroupCohomology
              (Rep.res (homReducedQuot W V W V hVW hVW)
                (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
                  ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))) n).inv := by
    intro n _ hn
    rw [tateSurjInflation]
    simp only [Int.toNat_natCast, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hsurj : tateSurjInflation (homReducedQuot W V W V hVW hVW)
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
          ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) (2 : ℤ) (by norm_num)
      = (Foundations.tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
              ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) 2).hom
        ≫ groupCohomology.map (homReducedQuot W V W V hVW hVW)
            (𝟙 (Rep.res (homReducedQuot W V W V hVW hVW)
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
                ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))))) 2
        ≫ (Foundations.tateCohomologyIsoGroupCohomology
            (Rep.res (homReducedQuot W V W V hVW hVW)
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
                ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))) 2).inv :=
    hsurjGen 2 (by norm_num)
  -- Restate the compatible-pair `.hom` with a `(2 : ℤ)` degree literal (defeq bridge).
  have hcp' : (Foundations.tateCohomologyIsoOfCompatiblePair
        (kerQuotEquiv (homReducedQuot W V W V hVW hVW)
          (cofinalNonposReducedQuot_surjective W V hVW))
        (genuineCSlotCollapse C V W hVW) (2 : ℤ)).hom
      = ((Foundations.tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
              ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) 2).hom
          ≫ groupCohomology.map
              (kerQuotEquiv (homReducedQuot W V W V hVW hVW)
                (cofinalNonposReducedQuot_surjective W V hVW)).toMonoidHom
              (genuineCSlotCollapse C V W hVW).hom 2)
        ≫ (Foundations.tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
                ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
              (homReducedQuot W V W V hVW hVW).ker) 2).inv :=
    (CategoryTheory.Iso.eq_comp_inv _).mpr hcp
  -- Rewrite the compatible-pair `.hom`, the surjective-quotient inflation, the coefficient
  -- functoriality map, and unfold `RelativeInflation.tateInflation` into `groupCohomology.map`
  -- / comparison-iso form.
  rw [hcp', hsurj, hconv, RelativeInflation.tateInflation, RelativeInflation.inflation,
    groupCohomology.infNatTrans_app]
  -- Cancel every internal comparison-iso junction (`isoGC.inv ≫ isoGC.hom`).
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  -- Cancel the leading `Ĥ²(Q_W, C^W-par) ≅ H²` comparison iso, left-associate, and
  -- cancel the trailing `H² ≅ Ĥ²(Q_V, C^V-par)` comparison iso.
  rw [Iso.cancel_iso_hom_left, ← Category.assoc, ← Category.assoc, cancel_mono]
  -- Fuse both diagonals into a single `groupCohomology.map` along `q̄`.
  rw [← groupCohomology.map_comp
      (kerQuotEquiv (homReducedQuot W V W V hVW hVW)
        (cofinalNonposReducedQuot_surjective W V hVW)).toMonoidHom
      (QuotientGroup.mk' (homReducedQuot W V W V hVW hVW).ker) _ _ 2,
    ← groupCohomology.map_comp (homReducedQuot W V W V hVW hVW)
      (MonoidHom.id _) _ _ 2]
  -- **Coefficient agreement (final leaf).**  The bridge is now a single
  -- `groupCohomology.map` identity: the two diagonals are `map` along the two
  -- factorisations of `q̄` (`q̄ = kerQuotEquiv q̄ ∘ mk' q̄.ker` on the left,
  -- `q̄ = q̄ ∘ id` on the right) at coefficient morphisms `res q̄ (C^W-par) ⟶ C^V-par`
  -- that agree on the underlying `C`-vectors.  `groupCohomology.map_congr` closes it: the group-hom
  -- leg is the first isomorphism theorem (`comp_kerQuotEquiv_mk'`), and the coefficient
  -- leg is the vector-identity agreement.  We use `DFunLike.ext` (not `LinearMap.ext`)
  -- for the coefficient leg so the underlying `ℤ`-module instance on the composite-group
  -- restriction `Rep.res (kerQuotEquiv q̄ ∘ mk') (C^W-par)` is taken from the coefficient
  -- terms themselves rather than re-synthesised — the latter yields
  -- `AddCommGroup.toIntModule`, forming a diamond with the `Rep`-native module `.hV2`
  -- that Lean's synthesized-instance defeq check (which ignores
  -- `respectTransparency false`) rejects.  No fundamental-class content remains.
  refine groupCohomology.map_congr ?_ ?_ 2
  · rw [MonoidHom.comp_id]
    exact comp_kerQuotEquiv_mk' _ _
  · refine DFunLike.ext _ _ fun x => ?_
    apply Subtype.ext; apply Subtype.ext; rfl

-- port-source binds the `DecidableEq` instances explicitly (statement kept, TechDebt §12).
set_option linter.unusedDecidableInType false in
set_option backward.isDefEq.respectTransparency false in
omit [TotallyDisconnectedSpace G] in
/-- **Genuine residual fundamental-class inflation compatibility `hgamma` at `q̄`**
(deliverable `class-formations-8-…-3-3-9`).  The exact `hgamma` hypothesis of
`nakayamaTatePontryaginEquiv_deflationGenuine_naturality` at
`π = q̄ = cofinalNonposReducedQuot W V hVW`, `ψ = genuineCSlotCollapse C V W hVW`,
for the CANONICAL cofinal residual layer cocycles: the genuine-fine Tate inflation of
the compatible-pair transport of the canonical coarse residual fundamental class of
`C^W-par` equals `#ker q̄` times the canonical fine residual fundamental class of
`C^V-par`.

Both cocycles are reciprocity-derived (canonical), so the unit is forced to `1`.
Proved by the presentation bridge `cofinalNonposGammaBridge` (change-of-group
functoriality) reducing to the landed honest-morphism content
`residualInflationForwardHgamma`. -/
-- blueprint.tex eq:finrec-infl-gamma; cf:nakayama-tate-profinite (i ≤ 0, deflation, canonical)
theorem cofinalNonposGenuineGammaRel
    (C : Rep ℤ G) (fm : FormationModule C) (V W : OpenNormalSubgroup G)
    (hVW : (V : Subgroup G) ≤ (W : Subgroup G))
    [Finite (G ⧸ (V : Subgroup G))] [Finite (G ⧸ (W : Subgroup G))]
    [DecidableEq (G ⧸ (V : Subgroup G))] [DecidableEq (G ⧸ (W : Subgroup G))]
    [Finite ((G ⧸ (V : Subgroup G)) ⧸
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))]
    [Finite ((G ⧸ (W : Subgroup G)) ⧸
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))]
    [DecidableEq ((G ⧸ (V : Subgroup G)) ⧸
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))]
    [DecidableEq ((G ⧸ (W : Subgroup G)) ⧸
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))] :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map (V).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map (W).isNormal' _ (QuotientGroup.mk'_surjective _)
    (RelativeInflation.tateInflation (cofinalNonposReducedQuot W V hVW).ker
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
          ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) 2).hom
        ((Foundations.tateCohomologyIsoOfCompatiblePair
            (kerQuotEquiv (cofinalNonposReducedQuot W V hVW)
              (cofinalNonposReducedQuot_surjective W V hVW))
            (genuineCSlotCollapse C V W hVW) 2).hom
          (tateClassOfCocycle
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
              ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))
            (cofinalResidualCocycleLayer fm W)))
      = (Nat.card ↥(cofinalNonposReducedQuot W V hVW).ker)
          • tateClassOfCocycle
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
                ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
              (cofinalResidualCocycleLayer fm V) := by
  classical
  let : (V : Subgroup G).Normal := V.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  let : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map (V).isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map (W).isNormal' _ (QuotientGroup.mk'_surjective _)
  -- Apply the presentation bridge, then the landed honest-morphism content.
  have hbridge := cofinalNonposGammaBridge C V W hVW
  have happ := congrArg (fun m => m.hom
    (tateClassOfCocycle
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))
      (cofinalResidualCocycleLayer fm W))) hbridge
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  -- The `map(recon) ∘ tateSurjInflation` presentation is exactly
  -- `residualInflationForwardHgamma` (matched up to defeq of the concrete-category
  -- application and the `homReducedQuot`/`cofinalNonposReducedQuot` unfolding).
  exact happ.trans (residualInflationForwardHgamma C fm W V (homOfLE hVW))

end CFT.ClassFormations
