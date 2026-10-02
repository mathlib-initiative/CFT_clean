/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.HomologyDeflationTransitionBridgeCorLayerFull

/-!
# Part 7 (c): atom-level naturality of the per-layer **Tate** corestriction

This module carries the atom-level naturality square of the per-layer Tate
corestriction and the resulting natural transformation of deflation inverse
systems, split out of `TateCorestrictionLimit.lean` so that the naturality proof
can consume the homology-level transition-bridge square
`deflationHomology_transition_bridge_corLayer`
(`HomologyDeflationTransitionBridgeCorLayerFull.lean`).  That square's own proof
depends on lemmas of `TateCorestrictionLimit.lean`
(`tateCorHomologyNeg_comp_deflationHomology_neg`, `tateLayerCor_cor_Ucorner`), so
it is necessarily *downstream* of `TateCorestrictionLimit`; the naturality
consumer therefore cannot live in `TateCorestrictionLimit` (that would form an
import cycle) and lives here instead.

## Main declarations

* `CFT.ProfiniteCohomology.tateLayerCor_naturality_atoms` — the atom-level
  naturality square (deliverable of `profinite-cohom-18-5-2`).
* `CFT.ProfiniteCohomology.tateLayerCorNatTrans` — the natural transformation of
  deflation inverse systems, `corLayerSourceDiagram ⟶ corLayerTargetDiagram`.
* `CFT.ProfiniteCohomology.tateLayerCorNatTrans_app` — its component formula.
-/

open CategoryTheory Rep Representation groupCohomology CFT.Foundations

namespace CFT.ProfiniteCohomology

/-- Module-local `Fintype` from `Finite` (replaces port-source's file-level
`attribute [local instance] Fintype.ofFinite`, PORT_STANDARD rule 1; TechDebt.md §21). -/
private noncomputable local instance instFintypeOfFiniteTateCorestrictionNaturality (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

section CorLayerCoeffCoe
variable {k G : Type u} [CommRing k] [Group G] {A : Rep k G} {H : Subgroup G}

-- Underlying-`A`-vector action of `corLayerCoeffIso` (the layer coefficient
-- identification `A^{W∩H} ↪ A^W`, `W ⊆ H`): it is `Submodule.inclusion`, hence the
-- identity on underlying vectors.  Companion to `infTransCoeffIso_hom_hom_apply_coe`
-- / `fixedRepCompatIso_hom_apply_coe`, used by the degree-(-1) `normEndo` descent.
private lemma corLayerCoeffIso_hom_hom_coe {W : Subgroup G} [W.Normal] (hWH : W ≤ H)
    (y : (Rep.res (corLayerEquiv H W).symm.toMonoidHom
        (Rep.quotientToInvariants (Rep.res H.subtype A) (W.subgroupOf H))).V) :
    ((corLayerCoeffIso hWH).hom.hom y : A.V) = (y : A.V) := rfl

end CorLayerCoeffCoe

section DeflationCompat

open CategoryTheory.Limits

universe u

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G) [Finite (G ⧸ H)]
  [CompactSpace H] [TotallyDisconnectedSpace H]

-- Elementwise action of the cross-subgroup object `eqToHom` on a `Ĥ₀` class: it
-- carries `⟦z⟧` to `⟦z'⟧` where `z'` has the same underlying `R`-vector as `z`
-- (its existence and the underlying-vector coincidence are proved once here, in a
-- clean context, by `subst`/`Subsingleton.elim`; the boundary
-- `i = -1` branch never re-runs the `subst` in its huge instanced context — the
-- documented `isDefEq` timeout of the naive in-branch version).  Cross-subgroup
-- analogue of the private `mHZ_eqToHom_mk` (`TateDeflationRestrictionCompat.lean`).
private lemma mHZ_eqToHom_mk_sub {K : Type u} [Group K] {R : Rep k K}
    {S₁ S₂ : Subgroup K} [n₁ : S₁.Normal] [n₂ : S₂.Normal]
    [ft₁ : Finite (K ⧸ S₁)] [ft₂ : Finite (K ⧸ S₂)] (hS : S₁ = S₂)
    (h : (modifiedHomologyZero (Rep.quotientToInvariants R S₁) : ModuleCat.{u} k)
          = modifiedHomologyZero (Rep.quotientToInvariants R S₂))
    (z : ↥(normKer (Rep.quotientToInvariants R S₁))) :
    ∃ z' : ↥(normKer (Rep.quotientToInvariants R S₂)),
      (ModuleCat.Hom.hom (eqToHom h)) (Submodule.Quotient.mk z)
          = (Submodule.Quotient.mk z' : ↥(modifiedHomologyZero (Rep.quotientToInvariants R S₂)))
        ∧ ((z' : (Rep.quotientToInvariants R S₂).V) : R.V) = ((z :
            (Rep.quotientToInvariants R S₁).V) : R.V) := by
  subst hS
  cases Subsingleton.elim ft₁ ft₂
  cases Subsingleton.elim n₁ n₂
  refine ⟨z, ?_, rfl⟩
  rw [Subsingleton.elim h rfl, eqToHom_refl]
  rfl

-- Underlying-map action of an object `eqToHom` in `ModuleCat`: dependent transport.
private lemma eqToHom_hom_apply_self {X Y : ModuleCat.{u} k} (h : X = Y) (z : X) :
    (ModuleCat.Hom.hom (eqToHom h)) z = h ▸ z := by
  cases h; rfl

-- The atom-level naturality square is proved in two degree-specific helpers, each
-- with its own (ideal, 400000) heartbeat budget: the negative-degree branch
-- (`_neg`, `i < 0`) and the degree-zero branch (`_zero`, `i = 0`) run mathematically
-- distinct arguments (the blueprint gives Tate degree 0 its own norm/
-- invariants–coinvariants presentation), so combining them into a single proof
-- overran a single 400000 budget after both branches were completed.  The public
-- `tateLayerCor_naturality_atoms` below simply dispatches on the sign of `i`.

-- `respectTransparency false`: the negative-degree branch cancels
-- `tateNegIsoHomology` inverse–hom pairs whose objects agree only up to the
-- `restrictionONS H •`/`•.subgroupOf H` defeq (a `def`, beyond `instances`
-- transparency), mirroring `ResSylow`/`ResCupCompat`. No heartbeat override.
-- The `i = -1` branch runs a full degree-(-1) presentation-iso descent (converting
-- every Tate factor to its `modifiedHomologyZeroIsoTateNegOne` `Submodule.mapQ`
-- form) whose two presentation-seam cancellations (`hpairB`, `hEqConj`) each cross
-- the `restrictionONS`↔`subgroupOf` defeq under the relaxed transparency toggle.
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
-- blueprint.tex profinite-cohom:functor-limit (c) (degree-(-1) residual `Ĥ₀` class identity)
-- Extracted elementwise finisher of the `i = -1` branch of
-- `tateLayerCor_naturality_atoms` (task profinite-cohom-18-5-2-1-3-1-3-2-1-1):
-- stated as a standalone declaration so the boundary-context instances are fixed
-- once in the signature and the `eqToHom`/`normEndo` descent runs in its own
-- heartbeat budget (the in-branch version times out at `isDefEq`).  Corestriction
-- analogue of `negOne_normEndo_coe` (`TateDeflationRestrictionCompat.lean`).
omit [TotallyDisconnectedSpace G] [Finite (G ⧸ H)] [TotallyDisconnectedSpace ↥H] in
theorem tateLayerCor_naturality_atoms_negOne_elem
    (V U : OpenNormalSubgroup G)
    [(V : Subgroup G).Normal] [(U : Subgroup G).Normal]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (hVH : (V : Subgroup G) ≤ H) (hUH : (U : Subgroup G) ≤ H)
    (hqn : (quotOfQuot (V : Subgroup G) (U : Subgroup G)).Normal)
    (hNK : quotOfQuot (V : Subgroup G) (U : Subgroup G) ≤ corLayerSubgroup H (V : Subgroup G))
    (hVUH : (V : Subgroup G).subgroupOf H ≤ (U : Subgroup G).subgroupOf H)
    (hmhz :
      (modifiedHomologyZero (Rep.quotientToInvariants
          (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype (Rep.quotientToInvariants A
              (V : Subgroup G)))
          ((quotOfQuot ((V : Subgroup G).subgroupOf H) ((U : Subgroup G).subgroupOf H)).comap
            (corLayerEquiv H (V : Subgroup G)).symm.toMonoidHom)) : ModuleCat.{u} k)
        = modifiedHomologyZero (Rep.quotientToInvariants
            (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype (Rep.quotientToInvariants A
                (V : Subgroup G)))
            ((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
              (corLayerSubgroup H (V : Subgroup G)))))
    (x : ↥(normKer ((Rep.res H.subtype A).quotientToInvariants ((V : Subgroup G).subgroupOf H)))) :
    Submodule.Quotient.mk
        ((corNormKerMap (A.quotientToInvariants (U : Subgroup G)) (corLayerSubgroup H
            (U : Subgroup G)))
          ((compatibleNormKerMap (corLayerEquiv H (U : Subgroup G)).symm (corLayerCoeffIso hUH))
            ((compatibleNormKerMap
                (QuotientGroup.quotientQuotientEquivQuotient (((V : Subgroup G)).subgroupOf H)
                    (((U : Subgroup G)).subgroupOf H) hVUH).symm
                (infTransCoeffIso (Rep.res H.subtype A) (((V : Subgroup G)).subgroupOf H)
                  (((U : Subgroup G)).subgroupOf H) hVUH))
              ((coeffNormNormKer ((Rep.res H.subtype A).quotientToInvariants
                  (((V : Subgroup G)).subgroupOf H))
                  (quotOfQuot (((V : Subgroup G)).subgroupOf H) (((U : Subgroup G)).subgroupOf H)))
                x)))) =
      ((Submodule.comap
              (normKer
                  ((A.quotientToInvariants (V : Subgroup G)).quotientToInvariants
                    (quotOfQuot (V : Subgroup G) (U : Subgroup G)))).subtype
              (Coinvariants.ker
                ((A.ρ.quotientToInvariants (V : Subgroup G)).quotientToInvariants
                  (quotOfQuot (V : Subgroup G) (U : Subgroup G))))).mapQ
          (Submodule.comap (normKer (A.quotientToInvariants (U : Subgroup G))).subtype
            (Coinvariants.ker (A.ρ.quotientToInvariants (U : Subgroup G))))
          (compatibleNormKerMap (QuotientGroup.quotientQuotientEquivQuotient ((V : Subgroup G))
              ((U : Subgroup G)) hVU).symm
            (infTransCoeffIso A ((V : Subgroup G)) ((U : Subgroup G)) hVU))
          (compatibleNormKerMap_augmentation_le _ _))
        (((Submodule.comap
                (normKer
                    (Rep.res
                      (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
                          (quotOfQuot (V : Subgroup G) (U : Subgroup G))).subtype
                      ((A.quotientToInvariants (V : Subgroup G)).quotientToInvariants
                        (quotOfQuot (V : Subgroup G) (U : Subgroup G))))).subtype
                (Coinvariants.ker
                  (MonoidHom.comp
                    ((A.ρ.quotientToInvariants (V : Subgroup G)).quotientToInvariants
                      (quotOfQuot (V : Subgroup G) (U : Subgroup G)))
                    (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
                        (quotOfQuot (V : Subgroup G) (U : Subgroup G))).subtype))).mapQ
            (Submodule.comap
              (normKer
                  ((A.quotientToInvariants (V : Subgroup G)).quotientToInvariants
                    (quotOfQuot (V : Subgroup G) (U : Subgroup G)))).subtype
              (Coinvariants.ker
                ((A.ρ.quotientToInvariants (V : Subgroup G)).quotientToInvariants
                  (quotOfQuot (V : Subgroup G) (U : Subgroup G)))))
            (corNormKerMap
              ((A.quotientToInvariants (V : Subgroup G)).quotientToInvariants
                (quotOfQuot (V : Subgroup G) (U : Subgroup G)))
              (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G)) (quotOfQuot (V : Subgroup G)
                  (U : Subgroup G))))
            (corNormKerMap_augmentation_le _ _))
          (((Submodule.comap
                  (normKer
                      ((Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype
                            (A.quotientToInvariants (V : Subgroup G))).quotientToInvariants
                        ((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
                          (corLayerSubgroup H (V : Subgroup G))))).subtype
                  (Coinvariants.ker
                    (Representation.quotientToInvariants
                      (MonoidHom.comp (A.ρ.quotientToInvariants (V : Subgroup G))
                        (corLayerSubgroup H (V : Subgroup G)).subtype)
                      ((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
                        (corLayerSubgroup H (V : Subgroup G)))))).mapQ
              (Submodule.comap
                (normKer
                    (Rep.res
                      (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
                          (quotOfQuot (V : Subgroup G) (U : Subgroup G))).subtype
                      ((A.quotientToInvariants (V : Subgroup G)).quotientToInvariants
                        (quotOfQuot (V : Subgroup G) (U : Subgroup G))))).subtype
                (Coinvariants.ker
                  (MonoidHom.comp
                    ((A.ρ.quotientToInvariants (V : Subgroup G)).quotientToInvariants
                      (quotOfQuot (V : Subgroup G) (U : Subgroup G)))
                    (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
                        (quotOfQuot (V : Subgroup G) (U : Subgroup G))).subtype)))
              (compatibleNormKerMap
                (corLayerEquiv (corLayerSubgroup H (V : Subgroup G))
                    (quotOfQuot (V : Subgroup G) (U : Subgroup G))).symm
                (corLayerCoeffIso hNK))
              (compatibleNormKerMap_augmentation_le _ _))
            ((ModuleCat.Hom.hom (eqToHom hmhz))
              (Submodule.Quotient.mk
                ((compatibleNormKerMap
                    (quotRelabelEquiv (corLayerEquiv H (V : Subgroup G)).symm
                      (quotOfQuot (((V : Subgroup G)).subgroupOf H)
                          (((U : Subgroup G)).subgroupOf H)))
                    (fixedRepCompatIso (corLayerEquiv H (V : Subgroup G)).symm
                      (quotOfQuot (((V : Subgroup G)).subgroupOf H)
                          (((U : Subgroup G)).subgroupOf H))
                      (corLayerCoeffIso hVH)))
                  ((coeffNormNormKer ((Rep.res H.subtype A).quotientToInvariants
                      (((V : Subgroup G)).subgroupOf H))
                      (quotOfQuot (((V : Subgroup G)).subgroupOf H)
                          (((U : Subgroup G)).subgroupOf H)))
                    x))))))
     := by
  obtain ⟨w', hmk, hcoe⟩ := mHZ_eqToHom_mk_sub
    (R := Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype (Rep.quotientToInvariants A
        (V : Subgroup G)))
    ((corLayerCrux_subgroupOf_eq_comap H V U hVU).symm) hmhz
    (compatibleNormKerMap
      (quotRelabelEquiv (corLayerEquiv H (V : Subgroup G)).symm
        (quotOfQuot ((V : Subgroup G).subgroupOf H) ((U : Subgroup G).subgroupOf H)))
      (fixedRepCompatIso (corLayerEquiv H (V : Subgroup G)).symm
        (quotOfQuot ((V : Subgroup G).subgroupOf H) ((U : Subgroup G).subgroupOf H))
        (corLayerCoeffIso hVH))
      (coeffNormNormKer ((Rep.res H.subtype A).quotientToInvariants ((V : Subgroup G).subgroupOf H))
        (quotOfQuot ((V : Subgroup G).subgroupOf H) ((U : Subgroup G).subgroupOf H))
        x))
  rw [hmk]
  simp only [Submodule.mapQ_apply]
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  rw [corNormKerMap_coe]
  conv_rhs => rw [compatibleNormKerMap_coe, corNormKerMap_coe, compatibleNormKerMap_coe]
  conv_lhs => rw [compatibleNormKerMap_coe, compatibleNormKerMap_coe]
  conv_lhs => rw [corLayerCoeffIso_hom_hom_coe, infTransCoeffIso_hom_hom_apply_coe]
  conv_rhs => rw [infTransCoeffIso_hom_hom_apply_coe, corLayerCoeffIso_hom_hom_coe]
  rw [hcoe]
  conv_rhs => rw [compatibleNormKerMap_coe, fixedRepCompatIso_hom_apply_coe,
    corLayerCoeffIso_hom_hom_coe]

-- `linter.unusedVariables` kept off: the bound `x` of the port-source statement's
-- `fun x hx => …` membership proof is unused, and renaming it changes the signature
-- (PORT_STANDARD rule 5; the sigdiff is textual).
set_option linter.unusedVariables false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
-- blueprint.tex profinite-cohom:functor-limit (c) (negative-degree branch, i < 0)
omit [TotallyDisconnectedSpace G] [Finite (G ⧸ H)] [TotallyDisconnectedSpace ↥H] in
theorem tateLayerCor_naturality_atoms_neg
    (V U : OpenNormalSubgroup G)
    [(V : Subgroup G).Normal] [(U : Subgroup G).Normal]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (hVH : (V : Subgroup G) ≤ H) (hUH : (U : Subgroup G) ≤ H)
    (i : ℤ) (hi : i ≤ 0) (hlt0 : i < 0) :
    tateProfiniteTransition (Rep.res H.subtype A)
        (V := restrictionONS H V) (U := restrictionONS H U)
        (fun x hx => Subgroup.mem_subgroupOf.mpr (hVU (Subgroup.mem_subgroupOf.mp hx))) i hi
        ≫ tateLayerCor A H (U : Subgroup G) hUH i
      = tateLayerCor A H (V : Subgroup G) hVH i
        ≫ tateProfiniteTransition A hVU i hi := by
  -- Length (~95 lines): necessary — after the finite crux `tateCor_comp_deflation` the residual
  -- is the transport of the deflation subgroup between the `restrictionONS`/`subgroupOf`
  -- presentations through `tateNegIsoHomology` and three relabelling isos. The 12-line crux
  -- prefix is shared with `tateLayerCor_naturality_atoms_zero`, but the residuals are degree-
  -- specific (homology vs. invariants presentations), so no common lemma states both; the
  -- presentation seam is the construction question (annotation). Not circular.
  classical
  have hqn : (quotOfQuot (V : Subgroup G) (U : Subgroup G)).Normal :=
    (‹(U : Subgroup G).Normal›).map (QuotientGroup.mk' (V : Subgroup G))
      (QuotientGroup.mk'_surjective _)
  have hNK : quotOfQuot (V : Subgroup G) (U : Subgroup G)
      ≤ corLayerSubgroup H (V : Subgroup G) := Subgroup.map_mono hUH
  have hcrux := tateCor_comp_deflation (Rep.quotientToInvariants A (V : Subgroup G))
    (corLayerSubgroup H (V : Subgroup G)) (quotOfQuot (V : Subgroup G) (U : Subgroup G)) hNK i hi
  simp only [TateCorDeflationSquare] at hcrux
  rw [tateProfiniteTransition_eq, tateProfiniteTransition_eq,
      tateLayerCor_eq, tateLayerCor_eq]
  conv_rhs => rw [Category.assoc]
  rw [← reassoc_of% hcrux]
  -- The goal is now the pure iso/transport residual (finite crux discharged).
  -- Step 1: transport the crux deflation's subgroup from `(quotOfQuot V U).subgroupOf K`
  -- to the `.comap (corLayerEquiv H V).symm` orientation of the V-corner, via the
  -- data-level `eqToHom` transport `deflation_subgroup_congr` and the subgroup
  -- identity `corLayerCrux_subgroupOf_eq_comap`.
  rw [deflation_subgroup_congr (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype
        (Rep.quotientToInvariants A (V : Subgroup G)))
            (corLayerCrux_subgroupOf_eq_comap H V U hVU) i hi]
  -- Step 2: apply the V-corner (deflation-side) intertwining to trade
  -- `isoCorV ≫ deflation_crux(comap)` for `deflation_H ≫ isoRelabelV`.
  simp only [Category.assoc]
  rw [reassoc_of% (tateLayerCor_deflation_Vcorner A H V U hVH i hi)]
  -- Step 3: unfold the crux `tateLayerCor` into its two atoms (the second
  -- `corLayerEquiv (K)(N)` group-relabel iso followed by the inner finite `tateCor`),
  -- exposing the iterated corLayer layer that the layerBridge machinery reconciles.
  rw [tateLayerCor_eq]
  rcases lt_or_eq_of_le hi with hlt | h0
  · rcases lt_or_eq_of_le (show i ≤ -1 by omega) with hlt2 | hm1
    · -- i ≤ -2 (negative degree): consume the homology transition-bridge square.
      have hi2 : i ≤ -2 := by omega
      obtain ⟨n, hmn⟩ : ∃ n : ℕ, i = -((n : ℤ) + 1) :=
        ⟨(-i - 1).toNat, by
          have hcast : ((-i - 1).toNat : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
          push_cast [hcast]; omega⟩
      have : NeZero n := ⟨by omega⟩
      have hsq := deflationHomology_transition_bridge_corLayer A H V U hVU hVH hUH i n hmn
      -- Generic Tate↔homology descent for compatible-pair transports (mirrors the
      -- restriction-side `hc*` conversions of
      -- `hSide_deflation_transition_transport_inner_neg`): every degree-`i`
      -- compatible-pair `.hom` descends to the covariant homology
      -- `groupHomologyIsoOfCompatiblePair.inv` conjugated by `tateNegIsoHomology`.
      have conv : ∀ {H₁ H₂ : Type u} [inst₁ : Group H₁] [inst₂ : Group H₂]
          [Finite H₁] [Finite H₂] (e : H₁ ≃* H₂) {P : Rep k H₁} {Q : Rep k H₂}
          (φ : Rep.res e.toMonoidHom Q ≅ P),
          (tateCohomologyIsoOfCompatiblePair e φ i).hom
            = (tateNegIsoHomology Q i n hmn).hom
              ≫ (groupHomologyIsoOfCompatiblePair e φ n).inv
              ≫ (tateNegIsoHomology P i n hmn).inv := by
        intro H₁ H₂ _ _ _ _ e P Q φ
        rw [← Category.assoc, Iso.eq_comp_inv, groupHomologyIsoOfCompatiblePair_inv_eq_map]
        exact tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology _ _ i n hmn
      -- Generic Tate↔homology descent for the finite Tate corestriction in
      -- negative degree (`tateCohomologyIsoGroupHomology_inv_comp_tateCor_comp_hom`).
      have convCor : ∀ {Γ : Type u} [inst : Group Γ] [Finite Γ] (P : Rep k Γ)
          (K : Subgroup Γ) [Finite K],
          tateCor P K i = (tateNegIsoHomology (Rep.res K.subtype P) i n hmn).hom
            ≫ tateCorHomologyNeg P K i n hmn
            ≫ (tateNegIsoHomology P i n hmn).inv := by
        intro Γ _ _ P K _
        rw [← tateCohomologyIsoGroupHomology_inv_comp_tateCor_comp_hom P K i n hmn]
        simp only [tateNegIsoHomology, tateCohomologyIsoGroupHomology, Category.assoc,
          Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
      -- The `deflation_subgroup_congr` `eqToHom`, conjugated by `tateNegIsoHomology`,
      -- descends to the homology-level `eqToHom` carried by the transition square.
      have hEqConj : ∀ {K : Type u} [inst : Group K] (R : Rep k K) {S₁ S₂ : Subgroup K}
          [S₁.Normal] [S₂.Normal] [ft₁ : Finite (K ⧸ S₁)] [ft₂ : Finite (K ⧸ S₂)]
          (h : S₁ = S₂) {W : ModuleCat k}
          (hT : (_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants R S₁)
            = (_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants R S₂))
          (f : groupHomology (Rep.quotientToInvariants R S₂) n ⟶ W),
          (tateNegIsoHomology (Rep.quotientToInvariants R S₁) i n hmn).inv ≫ eqToHom hT
              ≫ (tateNegIsoHomology (Rep.quotientToInvariants R S₂) i n hmn).hom ≫ f
            = eqToHom (by subst h; rfl) ≫ f := by
        intro K _ R S₁ S₂ _ _ ft₁ ft₂ h W hT f
        subst h
        cases Subsingleton.elim ft₁ ft₂
        simp only [eqToHom_refl, Category.id_comp, Iso.inv_hom_id_assoc]
      -- Cancellation of the `restrictionONS H U` vs `(U).subgroupOf H` inverse–hom
      -- pair left by the transition between the deflation/inflation side and the
      -- corestriction side; its objects agree only up to the (relaxed) defeq.
      have hpair : ∀ {W : ModuleCat k}
          (f : groupHomology (Rep.quotientToInvariants (Rep.res H.subtype A)
              ((U : Subgroup G).subgroupOf H)) n ⟶ W),
          (tateNegIsoHomology ((Rep.res H.subtype A).quotientToInvariants
                  (restrictionONS H U : Subgroup H)) i n hmn).inv
              ≫ (tateNegIsoHomology (Rep.quotientToInvariants (Rep.res H.subtype A)
                  ((U : Subgroup G).subgroupOf H)) i n hmn).hom ≫ f
            = f := fun f => Iso.inv_hom_id_assoc _ f
      simp only [deflation_apply_neg _ _ i hi n hmn, deflationTateNeg_eq _ _ i n hmn,
        conv, convCor, Category.assoc, hpair, Iso.inv_hom_id_assoc, 
]
      rw [hEqConj (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype
            (Rep.quotientToInvariants A (V : Subgroup G)))
                (corLayerCrux_subgroupOf_eq_comap H V U hVU).symm,
        reassoc_of% hsq]
      rfl
    · -- i = -1: degree-specific descent to the modified-homology (`H₀`) level.
      subst hm1
      -- Solve a conjugation equation `eX.hom ≫ f ≫ eY.inv = m` for `f`.
      have expand_conj' : ∀ {X₀ X Y₀ Y : ModuleCat.{u} k} (eX : X₀ ≅ X) (eY : Y₀ ≅ Y)
          (f : X ⟶ Y) (m : X₀ ⟶ Y₀),
          eX.hom ≫ f ≫ eY.inv = m → f = eX.inv ≫ m ≫ eY.hom := by
        intro X₀ X Y₀ Y eX eY f m Hh; rw [← Hh]; simp
      -- Descent of a degree-(-1) compatible-pair transport `.hom` to the
      -- modified-homology (`H₀`) `Submodule.mapQ` level (`_negOne_conj`).
      have convIso : ∀ {H₁ H₂ : Type u} [inst₁ : Group H₁] [inst₂ : Group H₂]
          [Finite H₁] [Finite H₂] (e : H₁ ≃* H₂) {P : Rep k H₁} {Q : Rep k H₂}
          (φ : Rep.res e.toMonoidHom Q ≅ P),
          (tateCohomologyIsoOfCompatiblePair e φ (-1)).hom
            = (modifiedHomologyZeroIsoTateNegOne Q).inv
              ≫ ModuleCat.ofHom (Submodule.mapQ _ _ (compatibleNormKerMap e φ)
                  (compatibleNormKerMap_augmentation_le e φ))
              ≫ (modifiedHomologyZeroIsoTateNegOne P).hom := by
        intro H₁ H₂ _ _ _ _ e P Q φ
        exact expand_conj' _ _ _ _ (tateCohomologyIsoOfCompatiblePair_negOne_conj e φ)
      -- Descent of the degree-(-1) finite Tate corestriction to `H₀` level.
      have convCor : ∀ {Γ : Type u} [inst : Group Γ] [Finite Γ] (P : Rep k Γ)
          (K : Subgroup Γ) [Finite K],
          tateCor P K (-1)
            = (modifiedHomologyZeroIsoTateNegOne (Rep.res K.subtype P)).inv
              ≫ ModuleCat.ofHom (Submodule.mapQ _ _ (corNormKerMap P K)
                  (corNormKerMap_augmentation_le P K))
              ≫ (modifiedHomologyZeroIsoTateNegOne P).hom := by
        intro Γ _ _ P K _
        exact expand_conj' _ _ _ _ (tateNegOne_cor_conj P K)
      -- Descent of the degree-(-1) deflation to `H₀` level.
      have convDefl : ∀ {Γ : Type u} [inst : Group Γ] [Finite Γ] (P : Rep k Γ)
          (S : Subgroup Γ) [S.Normal] [Finite ↑S],
          deflationTateNegOne P S
            = (modifiedHomologyZeroIsoTateNegOne P).inv
              ≫ ModuleCat.ofHom (Submodule.mapQ _ _ (coeffNormNormKer P S)
                  (coeffNormNormKer_augmentation_le P S))
              ≫ (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants P S)).hom := by
        intro Γ _ _ P S _ _
        exact expand_conj' _ _ _ _ (deflationTateNegOne_conj P S)
      -- LHS presentation seam (`restrictionONS H U` ↔ `U.subgroupOf H`): its two
      -- modified-homology `M` objects agree only up to the relaxed defeq, so it is
      -- cancelled by the local `hpairB` (mirrors the neg-branch `hpair`).
      have hpairB : ∀ {W : ModuleCat.{u} k}
          (f : modifiedHomologyZero
            (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H)) ⟶ W),
          (modifiedHomologyZeroIsoTateNegOne
              ((Rep.res H.subtype A).quotientToInvariants
                (restrictionONS H U : Subgroup H))).hom
            ≫ (modifiedHomologyZeroIsoTateNegOne
                (Rep.quotientToInvariants (Rep.res H.subtype A)
                    ((U : Subgroup G).subgroupOf H))).inv ≫ f
          = f := fun f => Iso.hom_inv_id_assoc _ f
      -- RHS presentation seam: the `deflation_subgroup_congr` `eqToHom`, conjugated
      -- by `M`, descends to the modified-homology `eqToHom` along the subgroup
      -- identity `corLayerCrux_subgroupOf_eq_comap` (mirrors the neg-branch `hEqConj`).
      have hEqConj : ∀ {K : Type u} [inst : Group K] (R : Rep k K) {S₁ S₂ : Subgroup K}
          [S₁.Normal] [S₂.Normal] [ft₁ : Finite (K ⧸ S₁)] [ft₂ : Finite (K ⧸ S₂)]
          (h : S₁ = S₂) {W : ModuleCat.{u} k}
          (hT : (_root_.tateCohomologyFunctor (-1)).obj (Rep.quotientToInvariants R S₁)
            = (_root_.tateCohomologyFunctor (-1)).obj (Rep.quotientToInvariants R S₂))
          (f : modifiedHomologyZero (Rep.quotientToInvariants R S₂) ⟶ W),
          (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants R S₁)).hom ≫ eqToHom hT
              ≫ (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants R S₂)).inv ≫ f
            = eqToHom (by subst h; cases Subsingleton.elim ft₁ ft₂; rfl) ≫ f := by
        intro K _ R S₁ S₂ _ _ ft₁ ft₂ h W hT f
        subst h
        cases Subsingleton.elim ft₁ ft₂
        simp only [eqToHom_refl, Category.id_comp, Iso.hom_inv_id_assoc]
      rw [deflation_apply_negOne, deflation_apply_negOne]
      simp only [convDefl, convIso, convCor, Category.assoc,
        Iso.hom_inv_id_assoc, 
        hpairB]
      rw [hEqConj (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype
            (Rep.quotientToInvariants A (V : Subgroup G)))
                (corLayerCrux_subgroupOf_eq_comap H V U hVU).symm]
      -- MACHINE-CHECKED REDUCTION: the descent above has converted every degree-(-1)
      -- Tate factor (`deflation`, the three `tateCohomologyIsoOfCompatiblePair`
      -- transports, the two finite `tateCor`) to its modified-homology (`H₀`)
      -- `Submodule.mapQ` form and cancelled every `modifiedHomologyZeroIsoTateNegOne`
      -- pair, including the two presentation seams (`restrictionONS`↔`subgroupOf`
      -- via `hpairB`; the `deflation_subgroup_congr` `eqToHom` via `hEqConj`).  The
      -- residual is the pure modified-homology `mapQ`-composite identity on
      -- norm-kernel/augmentation quotients — a linear-algebra `normEndo`
      -- identity with no Tate/homology machinery left, the degree-(-1) analogue of
      -- the neg-degree square `deflationHomology_transition_bridge_corLayer`.
      simp only [restrictionONS_toSubgroup]
      rw [Iso.cancel_iso_inv_left]
      simp only [← Category.assoc]
      rw [Iso.cancel_iso_hom_right]
      dsimp only [Rep.quotientToInvariants, modifiedHomologyZero]
      apply ModuleCat.hom_ext
      refine Submodule.quot_hom_ext _ _ _ ?_
      intro x
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
        Submodule.mapQ_apply]
      -- MACHINE-CHECKED REDUCTION (this task): the boundary
      -- `modifiedHomologyZeroIsoTateNegOne` isos are cancelled
      -- (`Iso.cancel_iso_inv_left`/`cancel_iso_hom_right` after normalising the
      -- `restrictionONS`↔`subgroupOf` presentation seam), and the resulting bare
      -- `Submodule.mapQ` composite is descended through `ModuleCat.hom_ext` +
      -- `Submodule.quot_hom_ext` to a concrete elementwise identity of
      -- `Submodule.Quotient.mk` classes in `modifiedHomologyZero (Rep.quotientToInvariants A U)`.
      -- No Tate / homology / iso machinery remains.  The residual obligation is a
      -- pure linear-algebra `normEndo` coincidence: on underlying `A`-vectors the
      -- LHS chain (`corNormKerMap` ∘ `compatibleNormKerMap corU` ∘
      -- `compatibleNormKerMap infTransH` ∘ `coeffNormNormKer`) and the RHS chain
      -- (`compatibleNormKerMap infG` ∘ `corNormKerMap` ∘ `compatibleNormKerMap corKN`
      -- ∘ `eqToHom` relabel ∘ `compatibleNormKerMap relabelV` ∘ `coeffNormNormKer`)
      -- both reduce to the same H-side norm `normEndo (Rep.quotientToInvariants (Rep.res H A)
      -- (V∩H)) (quotOfQuot (V∩H) (U∩H)) x`, since `corNormKerMap` (inclusion), the
      -- coefficient isos (`corLayerCoeffIso` inclusion / `infTransCoeffIso` /
      -- `fixedRepCompatIso` subtype strips) and the `eqToHom` subgroup relabel are
      -- all the identity on underlying vectors.
      -- Discharged by the extracted elementwise finisher (own heartbeat budget):
      -- the residual `eqToHom`/`normEndo` descent times out at `isDefEq` if run in
      -- this boundary context, so it lives in `tateLayerCor_naturality_atoms_negOne_elem`.
      exact tateLayerCor_naturality_atoms_negOne_elem A H V U hVU hVH hUH hqn hNK _ _ x
  · -- i = 0: handled by the degree-zero helper `tateLayerCor_naturality_atoms_zero`.
    omega

/-- The `A^S` invariants module (as a `ModuleCat`) only depends on the normal
subgroup `S` through its underlying set, so a propositional subgroup equality
transports it.  Proved by `subst` (the two `Normal` instances are defeq by proof
irrelevance), avoiding the `rw`-motive failure of an in-statement rewrite. -/
private lemma fixedRep_invariants_congr
    {Γ : Type u} [Group Γ] (P : Rep k Γ) {S₁ S₂ : Subgroup Γ}
    [S₁.Normal] [S₂.Normal] (hS : S₁ = S₂) :
    ModuleCat.of k (Rep.quotientToInvariants P S₁).ρ.invariants
      = ModuleCat.of k (Rep.quotientToInvariants P S₂).ρ.invariants := by
  subst hS; rfl

-- The `fixedRep_invariants_congr` transport is the identity on underlying `P`-vectors:
-- transporting an invariants element along the propositional subgroup equality preserves
-- its underlying vector (proof-irrelevance defeq after `subst`).
private lemma fixedRep_invariants_congr_transport
    {Γ : Type u} [Group Γ] (P : Rep k Γ) {S₁ S₂ : Subgroup Γ}
    [S₁.Normal] [S₂.Normal] (hS : S₁ = S₂)
    (z : ↑(ModuleCat.of k (Rep.quotientToInvariants P S₁).ρ.invariants)) :
    (((fixedRep_invariants_congr P hS ▸ z :
          ↑(ModuleCat.of k (Rep.quotientToInvariants P S₂).ρ.invariants)) :
        (Rep.quotientToInvariants P S₂).V) : P.V)
      = (((z : (Rep.quotientToInvariants P S₁).V) : P.V)) := by
  subst hS; rfl

/-- **`tateZeroπ` past a subgroup-orientation `eqToHom`.**  When two normal
subgroups `S₁ = S₂` of `Γ` agree propositionally, the degree-0 projection
`tateZeroπ (Rep.quotientToInvariants P S₁)` followed by the object `eqToHom` transporting
`Ĥ⁰(Rep.quotientToInvariants P S₁)` to `Ĥ⁰(Rep.quotientToInvariants P S₂)` equals a leading object
`eqToHom`
(at the invariants level) followed by `tateZeroπ (Rep.quotientToInvariants P S₂)`.  This is the
degree-0 reconciliation that lets the `tateZeroπ` push cascade continue past the
`deflation_subgroup_congr` `.comap`-vs-`.subgroupOf` cast in
`tateLayerCor_naturality_atoms_zero`.  We keep the trailing arrow `f` explicit so
the lemma can be `rw`-applied against the residual composite. -/
private lemma tateZeroπ_eqToHom_fixedRep_push
    {Γ : Type u} [Group Γ] (P : Rep k Γ) {S₁ S₂ : Subgroup Γ}
    [S₁.Normal] [S₂.Normal] [ft₁ : Finite (Γ ⧸ S₁)] [ft₂ : Finite (Γ ⧸ S₂)]
    (hS : S₁ = S₂) {W : ModuleCat k}
    (f : (_root_.tateCohomologyFunctor 0).obj
          (Rep.quotientToInvariants P S₂) ⟶ W)
    (h : (_root_.tateCohomologyFunctor 0).obj (Rep.quotientToInvariants P S₁)
        = (_root_.tateCohomologyFunctor 0).obj (Rep.quotientToInvariants P S₂)) :
    tateZeroπ (Rep.quotientToInvariants P S₁) ≫ eqToHom h ≫ f
      = eqToHom (fixedRep_invariants_congr P hS)
          ≫ tateZeroπ (Rep.quotientToInvariants P S₂) ≫ f := by
  subst hS
  cases Subsingleton.elim ft₁ ft₂
  simp only [eqToHom_refl, Category.id_comp]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [CompactSpace ↥H] [TotallyDisconnectedSpace ↥H] in
/-- **Single-layer degree-`0` coset-sum** for the corestriction/deflation naturality
square: the `corLayerSubgroup H U`-transversal sum defining `corInvariants (Rep.quotientToInvariants
A U)
(corLayerSubgroup H U)` reindexes, along `corCosetEquiv H U`, onto the `H\G`-transversal
sum `∑_{q ∈ H\G} A.ρ q.out⁻¹ (wL)`.  `H`-invariance of the underlying vector is derived
from `wL`'s `corLayerSubgroup H U`-invariance.  Mirrors `corInvariants_deflation_square_zero`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (finite crux, degree-0 LHS coset sum)
private lemma corInvariants_corLayer_cosetSum (U : Subgroup G) [U.Normal] (hUH : U ≤ H)
    [Finite (G ⧸ U)]
    [Finite ↥(corLayerSubgroup H U)]
    [Finite (Quotient (QuotientGroup.rightRel H))]
    (wL : ↥((Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants A U)).ρ.invariants)) :
    ((CFT.Foundations.corInvariants (Rep.quotientToInvariants A U) (corLayerSubgroup H U) wL :
        (Rep.quotientToInvariants A U).V) : A.V)
      = ∑ q : Quotient (QuotientGroup.rightRel H),
          A.ρ (q.out)⁻¹ ((wL : (Rep.quotientToInvariants A U).V) : A.V) := by
  -- Length (~60 lines): necessary — the single-layer coset sum is reindexed along
  -- `corCosetEquiv` and each term is identified on underlying vectors; the reusable step
  -- (`corInvariants_coe_apply'`, Foundations) is already used. Strategy direct, not circular.
  classical
  let iHU : Fintype (Quotient (QuotientGroup.rightRel (corLayerSubgroup H U))) :=
    Fintype.ofFinite _
  set xv : A.V := ((wL : (Rep.quotientToInvariants A U).V) : A.V) with hxv
  have hxinv : ∀ g : G, g ∈ H → A.ρ g xv = xv := by
    intro g hg
    have hk := (Representation.mem_invariants _ _).1 wL.2
      (⟨QuotientGroup.mk' U g, ⟨g, hg, rfl⟩⟩ : ↥(corLayerSubgroup H U))
    have hk' := congrArg (fun z => ((z : (Rep.quotientToInvariants A U).V) : A.V)) hk
    simpa [hxv, fixedRep_rho_coe, Rep.coe_res_obj_ρ'] using hk'
  have hcoeL : (((CFT.Foundations.corInvariants (Rep.quotientToInvariants A U)
        (corLayerSubgroup H U) wL : (Rep.quotientToInvariants A U).V)) : A.V)
      = ∑ c : Quotient (QuotientGroup.rightRel (corLayerSubgroup H U)),
          (((Rep.quotientToInvariants A U).ρ (c.out)⁻¹ (wL : (Rep.quotientToInvariants A U).V) :
            (Rep.quotientToInvariants A U).V) : A.V) := by
    rw [CFT.Foundations.corInvariants_coe_apply']
    rw [AddSubmonoidClass.coe_finsetSum]
  rw [hcoeL]
  refine (Fintype.sum_equiv (corCosetEquiv H U hUH)
    (fun q => A.ρ (q.out)⁻¹ xv)
    (fun c => (((Rep.quotientToInvariants A U).ρ (c.out)⁻¹
        (wL : (Rep.quotientToInvariants A U).V) : (Rep.quotientToInvariants A U).V) : A.V))
    ?_).symm
  intro q
  set c := corCosetEquiv H U hUH q with hc
  obtain ⟨gc, hgc⟩ := QuotientGroup.mk_surjective (c.out)
  have hce : corCosetEquiv H U hUH q
      = Quotient.mk _ (QuotientGroup.mk' U q.out) := by
    conv_lhs => rw [← q.out_eq]
    rw [corCosetEquiv_mk]
  have hcoset : (Quotient.mk (QuotientGroup.rightRel (corLayerSubgroup H U)) c.out)
      = Quotient.mk _ (QuotientGroup.mk' U q.out) := by
    rw [c.out_eq, hc, hce]
  have hrel : ((QuotientGroup.mk' U q.out : G ⧸ U) * (c.out)⁻¹)
      ∈ corLayerSubgroup H U :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact hcoset)
  have hrel' : ((QuotientGroup.mk (q.out * gc⁻¹) : G ⧸ U))
      ∈ corLayerSubgroup H U := by
    rw [← hgc] at hrel
    simpa [QuotientGroup.mk'_apply, QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hrel
  obtain ⟨h, hh, hmap⟩ := hrel'
  have hu : h⁻¹ * (q.out * gc⁻¹) ∈ U := QuotientGroup.eq.1 hmap
  have hmem : q.out * gc⁻¹ ∈ H := by
    have he : q.out * gc⁻¹ = h * (h⁻¹ * (q.out * gc⁻¹)) := by group
    rw [he]; exact mul_mem hh (hUH hu)
  have hlift : (c.out)⁻¹ = (QuotientGroup.mk (gc⁻¹) : G ⧸ U) := by
    rw [← hgc]; rfl
  have hterm : (((Rep.quotientToInvariants A U).ρ (c.out)⁻¹
        (wL : (Rep.quotientToInvariants A U).V) : (Rep.quotientToInvariants A U).V) : A.V)
      = A.ρ gc⁻¹ xv := by
    rw [hlift, fixedRep_rho_coe, hxv]
  rw [hterm]
  have hinj : Function.Injective (A.ρ (q.out)) := by
    intro a b hab
    have := congrArg (A.ρ (q.out)⁻¹) hab
    simpa [← Module.End.mul_apply, ← map_mul] using this
  apply hinj
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
    ← Module.End.mul_apply, ← map_mul]
  exact (hxinv _ hmem).symm

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [CompactSpace ↥H] [TotallyDisconnectedSpace ↥H] in
/-- **Double-layer degree-`0` coset-sum** for the corestriction/deflation naturality
square: the `corLayerSubgroup (corLayerSubgroup H V) N'`-transversal sum (with
`N' = quotOfQuot V U`), post-composed with the identity-on-underlying inflation-transitivity
relabel `QuotientGroup.quotientQuotientEquivQuotient`/`infTransCoeffIso`, reindexes onto the
`H\G`-transversal sum
`∑_{q ∈ H\G} A.ρ q.out⁻¹ (wR)`.  The double-layer analogue of
`corInvariants_corLayer_cosetSum`, reindexed along `corCosetEquiv (corLayerSubgroup H V) N'`
then `corCosetEquiv H V`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (finite crux, degree-0 RHS coset sum)
private lemma corInvariants_doubleLayer_cosetSum
    (V U : Subgroup G) [V.Normal] [U.Normal] (hVU : V ≤ U) (hVH : V ≤ H) (hUH : U ≤ H)
    [(quotOfQuot V U).Normal]
    [Finite (G ⧸ V)] [Finite (G ⧸ U)]
    [Finite ↥(corLayerSubgroup (corLayerSubgroup H V) (quotOfQuot V U))]
    [Finite (Quotient (QuotientGroup.rightRel H))]
    (wR : ↥((Rep.res (corLayerSubgroup (corLayerSubgroup H V) (quotOfQuot V U)).subtype
        (Rep.quotientToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U))).ρ.invariants)) :
    ((compatibleInvariantsMap (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm
        (infTransCoeffIso A V U hVU)
        (CFT.Foundations.corInvariants (Rep.quotientToInvariants (Rep.quotientToInvariants A V)
            (quotOfQuot V U))
          (corLayerSubgroup (corLayerSubgroup H V) (quotOfQuot V U)) wR) :
        (Rep.quotientToInvariants A U).V) : A.V)
      = ∑ q : Quotient (QuotientGroup.rightRel H),
          A.ρ (q.out)⁻¹ (((wR : (Rep.quotientToInvariants (Rep.quotientToInvariants A V)
              (quotOfQuot V U)).V) :
            (Rep.quotientToInvariants A V).V) : A.V) := by
  -- Length (~105 lines, > 100): extraction attempted — the single-layer half is already the
  -- separate lemma `corInvariants_corLayer_cosetSum`, and the `corInvariants` unfolding is the
  -- Foundations API `corInvariants_coe_apply'`. What remains is intrinsic: the double coset
  -- reindexing `corCosetEquiv (corLayerSubgroup H V) N'` composed with the `H\G` transversal
  -- lift (`hlift`, `hterm`), whose term identity needs both layers' invariance facts in scope;
  -- splitting it further would only move these hypotheses into signatures. Not circular.
  classical
  set N' := quotOfQuot V U with hN'
  let iL' : Fintype (Quotient (QuotientGroup.rightRel
      (corLayerSubgroup (corLayerSubgroup H V) N'))) := Fintype.ofFinite _
  have hNK : N' ≤ corLayerSubgroup H V := Subgroup.map_mono hUH
  -- underlying `A.V` vector of `wR`
  set xv : A.V := (((wR : (Rep.quotientToInvariants (Rep.quotientToInvariants A V) N').V) :
      (Rep.quotientToInvariants A V).V) : A.V) with hxv
  -- `H`-invariance of `xv`, from `wR`'s double-layer invariance (two `fixedRep_rho_coe` peels).
  have hxinv : ∀ g : G, g ∈ H → A.ρ g xv = xv := by
    intro g hg
    have hgmem : (QuotientGroup.mk' N' (QuotientGroup.mk' V g))
        ∈ corLayerSubgroup (corLayerSubgroup H V) N' :=
      ⟨QuotientGroup.mk' V g, ⟨g, hg, rfl⟩, rfl⟩
    have hk := (Representation.mem_invariants _ _).1 wR.2
      (⟨_, hgmem⟩ : ↥(corLayerSubgroup (corLayerSubgroup H V) N'))
    have hk' := congrArg
      (fun z => (((z : (Rep.quotientToInvariants (Rep.quotientToInvariants A V) N').V) :
          (Rep.quotientToInvariants A V).V) : A.V)) hk
    simpa [hxv, fixedRep_rho_coe, Rep.coe_res_obj_ρ', QuotientGroup.mk'_apply] using hk'
  -- drop the outer `infTransCoeffIso` / `compatibleInvariantsMap` legs (identity on `A.V`),
  -- then unfold the double-layer `corInvariants` coset sum.
  have hcoeL : ((compatibleInvariantsMap (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm
      (infTransCoeffIso A V U hVU)
        (CFT.Foundations.corInvariants (Rep.quotientToInvariants (Rep.quotientToInvariants A V) N')
          (corLayerSubgroup (corLayerSubgroup H V) N') wR) :
        (Rep.quotientToInvariants A U).V) : A.V)
      = ∑ c : Quotient (QuotientGroup.rightRel (corLayerSubgroup (corLayerSubgroup H V) N')),
          ((((Rep.quotientToInvariants (Rep.quotientToInvariants A V) N').ρ (c.out)⁻¹
              (wR : (Rep.quotientToInvariants (Rep.quotientToInvariants A V) N').V) :
                  (Rep.quotientToInvariants (Rep.quotientToInvariants A V) N').V) :
            (Rep.quotientToInvariants A V).V) : A.V) := by
    rw [compatibleInvariantsMap_coe, infTransCoeffIso_hom_hom_apply_coe]
    rw [CFT.Foundations.corInvariants_coe_apply']
    rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
  rw [hcoeL]
  -- reindex the double-layer transversal onto `H\G` via `corCosetEquiv H V` then
  -- `corCosetEquiv (corLayerSubgroup H V) N'`.
  let E : Quotient (QuotientGroup.rightRel H)
      ≃ Quotient (QuotientGroup.rightRel (corLayerSubgroup (corLayerSubgroup H V) N')) :=
    (corCosetEquiv H V hVH).trans (corCosetEquiv (H := corLayerSubgroup H V) N' hNK)
  refine (Fintype.sum_equiv E
    (fun q => A.ρ (q.out)⁻¹ xv)
    (fun c => ((((Rep.quotientToInvariants (Rep.quotientToInvariants A V) N').ρ (c.out)⁻¹
        (wR : (Rep.quotientToInvariants (Rep.quotientToInvariants A V) N').V) :
            (Rep.quotientToInvariants (Rep.quotientToInvariants A V) N').V) :
      (Rep.quotientToInvariants A V).V) : A.V))
    ?_).symm
  intro q
  set c := E q with hc
  obtain ⟨gbar, hgbar⟩ := QuotientGroup.mk_surjective (c.out)
  obtain ⟨g', hg'⟩ := QuotientGroup.mk_surjective gbar
  -- `E q = ⟦mk' N' (mk' V q.out)⟧`.
  have hce : c = Quotient.mk _ (QuotientGroup.mk' N' (QuotientGroup.mk' V q.out)) := by
    rw [hc, Equiv.trans_apply]
    conv_lhs => rw [← q.out_eq, corCosetEquiv_mk]
    rw [corCosetEquiv_mk]
  have hcoset : (Quotient.mk (QuotientGroup.rightRel
        (corLayerSubgroup (corLayerSubgroup H V) N')) c.out)
      = Quotient.mk _ (QuotientGroup.mk' N' (QuotientGroup.mk' V q.out)) := by
    rw [c.out_eq]; exact hce
  have hrel : ((QuotientGroup.mk' N' (QuotientGroup.mk' V q.out)) * (c.out)⁻¹)
      ∈ corLayerSubgroup (corLayerSubgroup H V) N' :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact hcoset)
  -- `c.out⁻¹` is the double `mk` of a `G`-lift `g'⁻¹`.
  have hlift : (c.out)⁻¹
      = ((QuotientGroup.mk (QuotientGroup.mk (g'⁻¹) : G ⧸ V)) : (G ⧸ V) ⧸ N') := by
    rw [← hgbar, ← hg', QuotientGroup.mk_inv, QuotientGroup.mk_inv]
  -- combine the two coset representatives into a single double `mk`.
  have hprod : (QuotientGroup.mk' N' (QuotientGroup.mk' V q.out)) * (c.out)⁻¹
      = ((QuotientGroup.mk (QuotientGroup.mk (q.out * g'⁻¹) : G ⧸ V)) : (G ⧸ V) ⧸ N') := by
    rw [hlift]
    simp only [QuotientGroup.mk'_apply, ← QuotientGroup.mk_mul]
  rw [hprod] at hrel
  -- descend the `N'` layer, then the `V` layer, to `q.out * g'⁻¹ ∈ H`.
  have hS : (QuotientGroup.mk (q.out * g'⁻¹) : G ⧸ V) ∈ corLayerSubgroup H V := by
    have hmem : (QuotientGroup.mk (q.out * g'⁻¹) : G ⧸ V)
        ∈ Subgroup.comap (QuotientGroup.mk' N')
            (corLayerSubgroup (corLayerSubgroup H V) N') := Subgroup.mem_comap.mpr hrel
    rwa [show corLayerSubgroup (corLayerSubgroup H V) N'
          = Subgroup.map (QuotientGroup.mk' N') (corLayerSubgroup H V) from rfl,
      Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hNK] at hmem
  have hH : q.out * g'⁻¹ ∈ H := by
    have hmem : q.out * g'⁻¹
        ∈ Subgroup.comap (QuotientGroup.mk' V) (corLayerSubgroup H V) :=
      Subgroup.mem_comap.mpr hS
    rwa [show corLayerSubgroup H V = Subgroup.map (QuotientGroup.mk' V) H from rfl,
      Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hVH] at hmem
  -- compute the double-layer coset term as `A.ρ g'⁻¹ xv` (two `fixedRep_rho_coe` peels).
  have hterm : ((((Rep.quotientToInvariants (Rep.quotientToInvariants A V) N').ρ (c.out)⁻¹
        (wR : (Rep.quotientToInvariants (Rep.quotientToInvariants A V) N').V) :
            (Rep.quotientToInvariants (Rep.quotientToInvariants A V) N').V) :
      (Rep.quotientToInvariants A V).V) : A.V) = A.ρ g'⁻¹ xv := by
    rw [hlift, fixedRep_rho_coe, fixedRep_rho_coe, hxv]
  rw [hterm]
  have hinj : Function.Injective (A.ρ (q.out)) := by
    intro a b hab
    have := congrArg (A.ρ (q.out)⁻¹) hab
    simpa [← Module.End.mul_apply, ← map_mul] using this
  apply hinj
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
    ← Module.End.mul_apply, ← map_mul]
  exact (hxinv _ hH).symm

-- `linter.unusedVariables` kept off: the bound `x` of the port-source statement's
-- `fun x hx => …` membership proof is unused, and renaming it changes the signature
-- (PORT_STANDARD rule 5; the sigdiff is textual).
set_option linter.unusedVariables false in
set_option maxHeartbeats 400000 in
-- blueprint.tex profinite-cohom:functor-limit (c) (degree-zero branch, i = 0)
omit [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace ↥H] in
theorem tateLayerCor_naturality_atoms_zero
    (V U : OpenNormalSubgroup G)
    [(V : Subgroup G).Normal] [(U : Subgroup G).Normal]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (hVH : (V : Subgroup G) ≤ H) (hUH : (U : Subgroup G) ≤ H)
    (i : ℤ) (hi : i ≤ 0) (h0eq : i = 0) :
    tateProfiniteTransition (Rep.res H.subtype A)
        (V := restrictionONS H V) (U := restrictionONS H U)
        (fun x hx => Subgroup.mem_subgroupOf.mpr (hVU (Subgroup.mem_subgroupOf.mp hx))) i hi
        ≫ tateLayerCor A H (U : Subgroup G) hUH i
      = tateLayerCor A H (V : Subgroup G) hVH i
        ≫ tateProfiniteTransition A hVU i hi := by
  -- Length (~140 lines, > 100): extraction done for the two coset sums
  -- (`corInvariants_corLayer_cosetSum`, `corInvariants_doubleLayer_cosetSum`) and the eqToHom
  -- push (`tateZeroπ_eqToHom_fixedRep_push`); the remaining length is the degree-0 descent of
  -- every Tate factor to its `tateZeroπ` presentation, one cancellation per factor of the
  -- square, each specific to its factor. The crux prefix is shared with `_neg` (12 lines; not
  -- worth a lemma whose statement would be the whole residual goal). Not circular.
  classical
  have hqn : (quotOfQuot (V : Subgroup G) (U : Subgroup G)).Normal :=
    (‹(U : Subgroup G).Normal›).map (QuotientGroup.mk' (V : Subgroup G))
      (QuotientGroup.mk'_surjective _)
  have hNK : quotOfQuot (V : Subgroup G) (U : Subgroup G)
      ≤ corLayerSubgroup H (V : Subgroup G) := Subgroup.map_mono hUH
  have hcrux := tateCor_comp_deflation (Rep.quotientToInvariants A (V : Subgroup G))
    (corLayerSubgroup H (V : Subgroup G)) (quotOfQuot (V : Subgroup G) (U : Subgroup G)) hNK i hi
  simp only [TateCorDeflationSquare] at hcrux
  rw [tateProfiniteTransition_eq, tateProfiniteTransition_eq,
      tateLayerCor_eq, tateLayerCor_eq]
  conv_rhs => rw [Category.assoc]
  rw [← reassoc_of% hcrux]
  -- The goal is now the pure iso/transport residual (finite crux discharged).
  -- Step 1: transport the crux deflation's subgroup from `(quotOfQuot V U).subgroupOf K`
  -- to the `.comap (corLayerEquiv H V).symm` orientation of the V-corner, via the
  -- data-level `eqToHom` transport `deflation_subgroup_congr` and the subgroup
  -- identity `corLayerCrux_subgroupOf_eq_comap`.
  rw [deflation_subgroup_congr (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype
        (Rep.quotientToInvariants A (V : Subgroup G)))
            (corLayerCrux_subgroupOf_eq_comap H V U hVU) i hi]
  -- Step 2: apply the V-corner (deflation-side) intertwining to trade
  -- `isoCorV ≫ deflation_crux(comap)` for `deflation_H ≫ isoRelabelV`.
  simp only [Category.assoc]
  rw [reassoc_of% (tateLayerCor_deflation_Vcorner A H V U hVH i hi)]
  -- Step 3: unfold the crux `tateLayerCor` into its two atoms (the second
  -- `corLayerEquiv (K)(N)` group-relabel iso followed by the inner finite `tateCor`),
  -- exposing the iterated corLayer layer that the layerBridge machinery reconciles.
  rw [tateLayerCor_eq]
  rcases lt_or_eq_of_le hi with hlt | h0
  · -- i < 0: handled by the negative-degree helper `tateLayerCor_naturality_atoms_neg`.
    omega
  · -- i = 0: degree-specific elementwise chase (no `NeZero n` homology bridge);
    -- deferred to the decomposition child.
    subst h0
    rw [deflation_apply_zero, deflation_apply_zero]
    -- Cancel the leading epi `tateZeroπ` on the common `Ĥ⁰` source (clean presentation).
    have : Epi (tateZeroπ (Rep.quotientToInvariants (Rep.res H.subtype A)
        ↑(restrictionONS H V).toOpenSubgroup)) :=
      (ModuleCat.epi_iff_surjective _).2 (tateZeroπ_surjective _)
    rw [← cancel_epi (tateZeroπ (Rep.quotientToInvariants (Rep.res H.subtype A)
        ↑(restrictionONS H V).toOpenSubgroup))]
    -- Reconcile the RHS deflation's `V.subgroupOf H` presentation with the LHS
    -- `restrictionONS H V` presentation (defeq by `restrictionONS_toSubgroup`), a
    -- cheap *syntactic* rewrite so the shared degree-0 `tateZeroπ` push fires on both.
    simp only [← restrictionONS_toSubgroup H V, ← restrictionONS_toSubgroup H U]
    -- Push `tateZeroπ` through every degree-0 leg, converting each Tate factor to its
    -- invariants-level form (`invariantsInclToFixed` / `compatibleInvariantsMap` /
    -- `corInvariants`), mirroring `tateCor_comp_deflation_zero`.
    simp only [reassoc_of% tateZeroπ_comp_deflationTateZero,
      
      reassoc_of% tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair,
      
      CFT.Foundations.tateZeroπ_comp_tateCor_zero,
      
      Category.assoc]
    -- The RHS still carries `tateZeroπ (comap) ≫ eqToHom ≫ isoCorKN ≫ …`.  Push
    -- `tateZeroπ` past the `deflation_subgroup_congr` (`.comap`-vs-`.subgroupOf`)
    -- `eqToHom` via `tateZeroπ_eqToHom_fixedRep_push`.  KEY: we do NOT introduce
    -- freshly-synthesised `Normal`/`Fintype` instances for the `comap`-oriented
    -- subgroup — the `rw` re-synthesises them exactly as the goal did, so the
    -- `tateZeroπ (Rep.quotientToInvariants P comap)` head matches syntactically (a local `haveI`
    -- with a *different* `Fintype` term is what made an earlier attempt miss the
    -- pattern / trip the whnf defeq wall).
    have hsub : Subgroup.comap (corLayerEquiv H (V : Subgroup G)).symm.toMonoidHom
          (quotOfQuot (↑(restrictionONS H V).toOpenSubgroup : Subgroup H)
            ↑(restrictionONS H U).toOpenSubgroup)
        = (quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
            (corLayerSubgroup H (V : Subgroup G)) :=
      (corLayerCrux_subgroupOf_eq_comap H V U hVU).symm
    rw [tateZeroπ_eqToHom_fixedRep_push
          (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype
            (Rep.quotientToInvariants A (V : Subgroup G))) hsub]
    -- Now `tateZeroπ (subgroupOf)` cascades through the remaining Tate legs
    -- (isoCorKN → tateCor_KN → isoInfG) to `tateZeroπ (Rep.quotientToInvariants A U)`.
    simp only [reassoc_of% tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair,
      tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair,
      reassoc_of% CFT.Foundations.tateZeroπ_comp_tateCor_zero]
    -- MACHINE-CHECKED REDUCTION (this task): the entire degree-0 Tate cascade is
    -- now discharged — both deflations, all four compatible-pair (`isoInfH`,
    -- `isoCorU`, `isoCorKN`, `isoInfG`) group-relabel isos, the two finite
    -- `tateCor`s, and the `deflation_subgroup_congr` `.comap`↔`.subgroupOf` object
    -- `eqToHom` have been pushed through `tateZeroπ`, converting every Tate factor
    -- to its invariants-level form.  No Tate / homology / iso machinery remains.
    -- The residual obligation is the PURE INVARIANTS-LEVEL coset-sum identity: the
    -- LHS composite (`invariantsInclToFixed` ∘ `compatibleInvariantsMap infTransH`
    -- ∘ `compatibleInvariantsMap corU` ∘ `corInvariants U`) and the RHS composite
    -- (`invariantsInclToFixed` ∘ `compatibleInvariantsMap relabelV` ∘ eqToHom
    -- relabel ∘ `compatibleInvariantsMap corKN` ∘ `corInvariants KN` ∘
    -- `compatibleInvariantsMap infG`), both trailed by `tateZeroπ (Rep.quotientToInvariants A U)`,
    -- agree — the degree-0 coset-transversal identity reindexed along
    -- `corCosetEquiv`, the analogue of `corInvariants_deflation_square_zero`
    -- (TateCorestrictionLimit.lean:343).  Deferred to the child below.
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    -- `tateZeroπ` is the *same* projection on both sides, so it suffices to show the
    -- pre-`tateZeroπ` invariants composites agree *exactly* (not merely modulo the
    -- norm submodule).  `congr 1` strips it; the two `Subtype.ext` peel the two
    -- invariants layers, leaving an equality of underlying `A.V`-vectors.
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    classical
    let iH : Fintype (Quotient (QuotientGroup.rightRel H)) := Fintype.ofFinite _
    let iHU : Fintype (Quotient (QuotientGroup.rightRel
      (corLayerSubgroup H ↑U.toOpenSubgroup))) := Fintype.ofFinite _
    -- **RHS coset-sum** (double-layer): `corInvariants_doubleLayer_cosetSum`.
    -- Use `Eq.trans` rather than `rw` for the two coset-sum rewrites: `rw` would build
    -- a rewrite motive over the whole (huge, transparency-sensitive) goal and overrun the
    -- heartbeat budget, whereas `.trans` only unifies each lemma's LHS with a side.
    refine (corInvariants_corLayer_cosetSum A H (↑U.toOpenSubgroup) hUH _).trans ?_
    refine Eq.trans ?_
      (corInvariants_doubleLayer_cosetSum A H (↑V.toOpenSubgroup) (↑U.toOpenSubgroup)
        hVU hVH hUH _).symm
    -- Both coset sums are now over `H\G`; it remains to identify the two underlying
    -- vectors, which agree because every pre-`corInvariants` leg (`invariantsInclToFixed`,
    -- the compatible-pair relabels, and the interior `eqToHom`) is the identity on the
    -- underlying `A.V`-vector `x.1.1`.
    refine Finset.sum_congr rfl (fun q _ => ?_)
    congr 1
    -- Residual: the two pre-`corInvariants` composites have the *same* underlying
    -- `A.V`-vector (`x.1.1`).  Both start from the shared `invariantsInclToFixed … x`;
    -- every outer leg (`compatibleInvariantsMap` for `corLayerCoeffIso`/`infTransCoeffIso`/
    -- `fixedRepCompatIso`/`quotRelabelEquiv`) is the identity on the underlying vector
    -- (their `_coe` lemmas are all `rfl`), and the interior object `eqToHom` is a
    -- dependent transport that preserves the underlying vector by proof irrelevance.
    -- The one non-`rfl` obstruction is that interior transport: expose it on the RHS by
    -- pushing the outer `corKN`/`corLayerCoeffIso` coercions through with `conv`-`rw`
    -- (a *focused* rewrite, avoiding the whole-goal `rw`-motive `isDefEq` blowup that a
    -- top-level `rw`/`simp` triggers here), then discharge it with
    -- `fixedRep_invariants_congr_transport` supplied with explicit arguments (again to
    -- avoid the metavariable `isDefEq` timeout).  Once the transport is gone, both
    -- coercion chains are definitionally the identity on `x.1.1`, so `rfl` closes it.
    conv_rhs => rw [eqToHom_hom_apply_self, compatibleInvariantsMap_coe,
      corLayerCoeffIso_hom_hom_coe]
    conv_rhs => rw [fixedRep_invariants_congr_transport
      (Rep.res (corLayerSubgroup H ↑V.toOpenSubgroup).subtype
          (Rep.quotientToInvariants A ↑V.toOpenSubgroup)) hsub]
    rfl

-- `linter.unusedVariables` kept off: the bound `x` of the port-source statement's
-- `fun x hx => …` membership proof is unused, and renaming it changes the signature
-- (PORT_STANDARD rule 5; the sigdiff is textual).
set_option linter.unusedVariables false in
omit [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace ↥H] in
/-- **Deflation-compatibility of the per-layer Tate corestriction** (deliverable of
`profinite-cohom-18-5-2`): the `tateLayerCor A H U hUH i` assemble into a **natural
transformation of deflation inverse systems** over `{U ⊴ G : U ⊆ H}`, from the
H-side deflation diagram reindexed along `U ↦ U.subgroupOf H`
(`corLayerSourceDiagram`) to the G-side deflation diagram restricted to
`{U ⊆ H}` (`corLayerTargetDiagram`).

The `U`-component is `tateLayerCor A H U hUH i`; the `naturality` field is the
commuting square

  `tateProfiniteTransition (Rep.res H.subtype A) (V∩H ≤ U∩H) i hi ≫ tateLayerCor A H U hUH i`
    `= tateLayerCor A H V hVH i ≫ tateProfiniteTransition A hVU i hi`

for `V ≤ U` (both `⊆ H`, open normal) — the naturality of Tate corestriction with
respect to deflation. This is the Tate/deflation analogue of the
ordinary-cohomology `layerCor_comp_canonicalInf` (inflation system), and is what
is consumed by the assembly task `profinite-cohom-18-5-3`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (atom-level naturality square)
theorem tateLayerCor_naturality_atoms
    (V U : OpenNormalSubgroup G)
    [(V : Subgroup G).Normal] [(U : Subgroup G).Normal]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (hVH : (V : Subgroup G) ≤ H) (hUH : (U : Subgroup G) ≤ H)
    (i : ℤ) (hi : i ≤ 0) :
    tateProfiniteTransition (Rep.res H.subtype A)
        (V := restrictionONS H V) (U := restrictionONS H U)
        (fun x hx => Subgroup.mem_subgroupOf.mpr (hVU (Subgroup.mem_subgroupOf.mp hx))) i hi
        ≫ tateLayerCor A H (U : Subgroup G) hUH i
      = tateLayerCor A H (V : Subgroup G) hVH i
        ≫ tateProfiniteTransition A hVU i hi := by
  rcases lt_or_eq_of_le hi with hlt | h0
  · exact tateLayerCor_naturality_atoms_neg A H V U hVU hVH hUH i hi hlt
  · exact tateLayerCor_naturality_atoms_zero A H V U hVU hVH hUH i hi h0

-- blueprint.tex profinite-cohom:functor-limit (c) (Tate corestriction commutes with deflation)
noncomputable def tateLayerCorNatTrans (i : ℤ) (hi : i ≤ 0) :
    corLayerSourceDiagram A H i hi ⟶ corLayerTargetDiagram A H i hi where
  app U :=
    haveI : ((U : CorIndex H).val : Subgroup G).Normal := (U : CorIndex H).val.isNormal'
    tateLayerCor A H (U : CorIndex H).val (U : CorIndex H).prop i
  naturality V U φ := by
    classical
    have hUN : ((U : CorIndex H).val : Subgroup G).Normal := (U : CorIndex H).val.isNormal'
    have hVN : ((V : CorIndex H).val : Subgroup G).Normal := (V : CorIndex H).val.isNormal'
    have hVU : ((V : CorIndex H).val : Subgroup G) ≤ ((U : CorIndex H).val : Subgroup G) :=
      fun _ hx => (leOfHom φ) hx
    have hVU_H : ((V : CorIndex H).val : Subgroup G).subgroupOf H
        ≤ ((U : CorIndex H).val : Subgroup G).subgroupOf H :=
      fun x hx => Subgroup.mem_subgroupOf.mpr (hVU (Subgroup.mem_subgroupOf.mp hx))
    have hsrc : (corLayerSourceDiagram A H i hi).map φ
        = tateProfiniteTransition (Rep.res H.subtype A) hVU_H i hi := rfl
    have htgt : (corLayerTargetDiagram A H i hi).map φ
        = tateProfiniteTransition A hVU i hi := rfl
    rw [hsrc, htgt]
    exact tateLayerCor_naturality_atoms A H (V : CorIndex H).val (U : CorIndex H).val
      hVU (V : CorIndex H).prop (U : CorIndex H).prop i hi

omit [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace ↥H] in
@[simp]
theorem tateLayerCorNatTrans_app (i : ℤ) (hi : i ≤ 0) (U : CorIndex H) :
    (tateLayerCorNatTrans A H i hi).app U =
      haveI : (U.val : Subgroup G).Normal := U.val.isNormal'
      tateLayerCor A H U.val U.prop i :=
  rfl

end DeflationCompat

end CFT.ProfiniteCohomology
