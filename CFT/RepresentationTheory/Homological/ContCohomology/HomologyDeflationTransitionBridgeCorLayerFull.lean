/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateCorestrictionLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyDeflationTransitionBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.TateCorLayerBridgeCollapse


/-!
# Reusable corestriction-side full Hₙ transition-bridge square

This module packages the assembled, full corestriction-side homology transition
bridge square — the corestriction analogue of the restriction-side full square
`deflationHomology_transition_bridge_layer`
(`HomologyDeflationTransitionBridge.lean`).  Unlike the restriction side, on the
corestriction side only the factor lemma
`deflationHomology_transition_bridge_corLayer_factor`
(`HomologyDeflationTransitionBridgeCorLayer.lean`) existed; the parent per-layer
Tate-corestriction naturality chase (`profinite-cohom-18-5-2-1-3-1-3`) was forced
to assemble the full homology square by hand.  This module states that full square
as a single reusable lemma so the parent chase can `rw` it directly.

This module lives *downstream* of `TateCorestrictionLimit` because the statement
consumes `corLayerEquiv` / `corLayerCoeffIso` / `corLayerCrux_subgroupOf_eq_comap`
(`CorestrictionLimit.lean` / `TateCorestrictionLimit.lean`) and the negative-degree
homology corestriction `tateCorHomologyNeg` (`Foundations/TateChangeOfGroup.lean`).

-- blueprint.tex profinite-cohom:functor-limit (c) — corestriction full Hₙ transition-bridge square
-/

@[expose] public section

open CategoryTheory Rep TateCohomology

namespace ContinuousCohomology

universe u

section HomologyUCorner

variable {k : Type u} [CommRing k]

/-- Naturality of the negative-degree homology corestriction under group
relabeling -- the groupHomology, `.inv`-oriented analogue of
`TateCohomology.tateCor_comp_tateCohomologyIsoOfCompatiblePair`.

Proof by conjugating the Tate lemma through the Tate<->homology comparison isos
`tateCohomologyIsoGroupHomology`, using
`tateCohomologyIsoGroupHomology_inv_comp_tateCor_comp_hom` and
`tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology` +
`groupHomologyIsoOfCompatiblePair_inv_eq_map`, for both the ambient and sub pairs. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) -- neg-degree homology corestriction
-- is natural in the group (homology U-corner intertwining)
theorem tateCorHomologyNeg_comp_groupHomologyIsoOfCompatiblePair
    {G₁ G₂ : Type u} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (e : G₁ ≃* G₂) {A : Rep k G₁} {B : Rep k G₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (H₂ : Subgroup G₂)
    [Finite ↥H₂] [Finite ↥(H₂.comap e.toMonoidHom)]
    (m : ℤ) (n : ℕ) (hmn : m = -(n + 1)) [NeZero n] :
    (groupHomologyIsoOfCompatiblePair (compatiblePairSubEquiv e H₂)
          (compatiblePairSubCoeffIso e φ H₂) n).inv
        ≫ tateCorHomologyNeg A (H₂.comap e.toMonoidHom) m n hmn
      = tateCorHomologyNeg B H₂ m n hmn
        ≫ (groupHomologyIsoOfCompatiblePair e φ n).inv := by
  have hStar : (tateCohomologyIsoOfCompatiblePair e φ m).hom
        ≫ (tateCohomologyIsoGroupHomology A m n hmn).hom
      = (tateCohomologyIsoGroupHomology B m n hmn).hom
        ≫ (groupHomologyIsoOfCompatiblePair e φ n).inv := by
    rw [tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology e φ m n hmn,
        groupHomologyIsoOfCompatiblePair_inv_eq_map]
  have hStarSub : (tateCohomologyIsoOfCompatiblePair (compatiblePairSubEquiv e H₂)
          (compatiblePairSubCoeffIso e φ H₂) m).hom
        ≫ (tateCohomologyIsoGroupHomology
              (Rep.res (H₂.comap e.toMonoidHom).subtype A) m n hmn).hom
      = (tateCohomologyIsoGroupHomology (Rep.res H₂.subtype B) m n hmn).hom
        ≫ (groupHomologyIsoOfCompatiblePair (compatiblePairSubEquiv e H₂)
            (compatiblePairSubCoeffIso e φ H₂) n).inv := by
    rw [tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology
          (compatiblePairSubEquiv e H₂) (compatiblePairSubCoeffIso e φ H₂) m n hmn,
        groupHomologyIsoOfCompatiblePair_inv_eq_map]
  have hCNA := tateCohomologyIsoGroupHomology_inv_comp_tateCor_comp_hom
    A (H₂.comap e.toMonoidHom) m n hmn
  have hCNB := tateCohomologyIsoGroupHomology_inv_comp_tateCor_comp_hom B H₂ m n hmn
  have hT := tateCor_comp_tateCohomologyIsoOfCompatiblePair e φ H₂ m
  rw [← hCNA, ← hCNB]
  rw [Category.assoc, Category.assoc]
  rw [← hStar]
  have hP_sub : (groupHomologyIsoOfCompatiblePair (compatiblePairSubEquiv e H₂)
          (compatiblePairSubCoeffIso e φ H₂) n).inv
        ≫ (tateCohomologyIsoGroupHomology
              (Rep.res (H₂.comap e.toMonoidHom).subtype A) m n hmn).inv
      = (tateCohomologyIsoGroupHomology (Rep.res H₂.subtype B) m n hmn).inv
        ≫ (tateCohomologyIsoOfCompatiblePair (compatiblePairSubEquiv e H₂)
            (compatiblePairSubCoeffIso e φ H₂) m).hom := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact hStarSub.symm
  rw [reassoc_of% hP_sub, reassoc_of% hT]

/-- **Per-corner Tate↔homology transfer, `.inv` orientation.**  The inverse of a
group-homology compatible-pair iso is the Tate compatible-pair iso `.hom`,
conjugated by the Tate↔homology comparison isos `tateCohomologyIsoGroupHomology`.
This is the corner building block of the layerBridge homology collapse (the exact
content of `hStar` in `tateCorHomologyNeg_comp_groupHomologyIsoOfCompatiblePair`,
packaged as a standalone rewrite). -/
-- blueprint.tex foundations:conj (Prop. 1.18) — Tate↔homology transfer of a relabel iso
theorem groupHomologyIsoOfCompatiblePair_inv_eq_conj
    {H₁ H₂ : Type u} [Group H₁] [Group H₂] [Finite H₁] [Finite H₂]
    (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (m : ℤ) (n : ℕ) (hmn : m = -(n + 1)) [NeZero n] :
    (groupHomologyIsoOfCompatiblePair e φ n).inv
      = (tateCohomologyIsoGroupHomology B m n hmn).inv
        ≫ (tateCohomologyIsoOfCompatiblePair e φ m).hom
        ≫ (tateCohomologyIsoGroupHomology A m n hmn).hom := by
  rw [groupHomologyIsoOfCompatiblePair_inv_eq_map,
      tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology e φ m n hmn,
      Iso.inv_hom_id_assoc]

/-- **Per-corner Tate↔homology transfer, `.hom` orientation.**  The forward map of
a group-homology compatible-pair iso is the Tate compatible-pair iso `.inv`,
conjugated by the Tate↔homology comparison isos.  Dual of
`groupHomologyIsoOfCompatiblePair_inv_eq_conj`, obtained by inverting the composite
iso identity. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — Tate↔homology transfer of a relabel iso (hom)
theorem groupHomologyIsoOfCompatiblePair_hom_eq_conj
    {H₁ H₂ : Type u} [Group H₁] [Group H₂] [Finite H₁] [Finite H₂]
    (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (m : ℤ) (n : ℕ) (hmn : m = -(n + 1)) [NeZero n] :
    (groupHomologyIsoOfCompatiblePair e φ n).hom
      = (tateCohomologyIsoGroupHomology A m n hmn).inv
        ≫ (tateCohomologyIsoOfCompatiblePair e φ m).inv
        ≫ (tateCohomologyIsoGroupHomology B m n hmn).hom := by
  set J : groupHomology A n ≅ groupHomology B n :=
    (tateCohomologyIsoGroupHomology A m n hmn).symm
      ≪≫ (tateCohomologyIsoOfCompatiblePair e φ m).symm
      ≪≫ (tateCohomologyIsoGroupHomology B m n hmn) with hJ
  have hInv : (groupHomologyIsoOfCompatiblePair e φ n).inv = J.inv := by
    rw [groupHomologyIsoOfCompatiblePair_inv_eq_conj e φ m n hmn, hJ]
    simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc]
  have hHom := (Iso.inv_eq_inv (groupHomologyIsoOfCompatiblePair e φ n) J).mp hInv
  rw [hHom, hJ]
  simp only [Iso.trans_hom, Iso.symm_hom]

end HomologyUCorner

section HomologyCorLayerBridge

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G)

-- Linters kept off: the two named `Fintype` instance binders `hFU`/`hFKV` are part of the
-- port-source statement; dropping them, unnaming them or weakening them to `Finite` would change
-- the signature (PORT_STANDARD rule 5; the sigdiff is textual). They became unused when the
-- corestriction API moved to `Finite`.
set_option linter.unusedFintypeInType false in
set_option linter.unusedVariables false in
omit [TotallyDisconnectedSpace G] in
/-- **Homology-level layerBridge / U-corner corestriction collapse.**

The homology (Tate degree `m = -(n+1)`, `n ≥ 1`) image of the Tate-level collapse
`tateCorLayerBridge_Ucorner_collapse`.  It rewrites the single-`corLayer`
U-corner homology block `isoCorU.inv ≫ tateCorHomologyNeg (Rep.quotientToInvariants A U)
(corLayerSubgroup H U)` into the iterated-`corLayer` presentation over the
doubly-layered quotient `(G/V)/(U/V)`.

Each Tate factor of the phase-(a) identity descends corner-by-corner through the
Tate↔homology comparison isos `tateCohomologyIsoGroupHomology`: a Tate
compatible-pair `.hom` becomes a homology compatible-pair `.inv`
(`groupHomologyIsoOfCompatiblePair_inv_eq_conj`) and a Tate `.inv` becomes a
homology `.hom` (`groupHomologyIsoOfCompatiblePair_hom_eq_conj`); the finite Tate
corestrictions `tateCor _ _ m` become `tateCorHomologyNeg _ _ m n hmn`
(`tateCohomologyIsoGroupHomology_inv_comp_tateCor_comp_hom`).  Because the
phase-(a) `isoLB` occurs as `.inv`, the layerBridge relabel `LB` here occurs as
`.hom` (this is the faithful image orientation, dual to the `deflation`-side
factor which relabels covariantly).  The trailing `infTrans` relabel `isoInfG.inv`
is mandatory for codomain agreement (both sides land in `groupHomology (Rep.quotientToInvariants
A U) n`). -/
-- blueprint.tex profinite-cohom:functor-limit (c) — homology layerBridge/U-corner collapse
theorem tateCorHomologyNeg_layerBridge_Ucorner_collapse
    {V U : OpenNormalSubgroup G}
    [(V : Subgroup G).Normal] [(U : Subgroup G).Normal]
    [(quotOfQuot (V : Subgroup G) (U : Subgroup G)).Normal]
    [hFU : Fintype ↥(corLayerSubgroup H (U : Subgroup G))]
    [hFKV : Fintype ↥(corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
        (quotOfQuot (V : Subgroup G) (U : Subgroup G)))]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (hVH : (V : Subgroup G) ≤ H) (hUH : (U : Subgroup G) ≤ H)
    (m : ℤ) (n : ℕ) (hmn : m = -(n + 1)) [NeZero n] :
    (groupHomologyIsoOfCompatiblePair (corLayerEquiv H (U : Subgroup G)).symm
          (corLayerCoeffIso (A := A) (H := H) hUH) n).inv
        ≫ tateCorHomologyNeg (Rep.quotientToInvariants A (U : Subgroup G))
            (corLayerSubgroup H (U : Subgroup G)) m n hmn
      = (groupHomologyIsoOfCompatiblePair
            (layerBridgeEquiv H (V : Subgroup G) (U : Subgroup G) hVU).symm
            (corLayerBridgeCoeffIso A H hVU hVH) n).hom
        ≫ (groupHomologyIsoOfCompatiblePair
              (corLayerEquiv (corLayerSubgroup H (V : Subgroup G))
                (quotOfQuot (V : Subgroup G) (U : Subgroup G))).symm
              (corLayerCoeffIso (A := Rep.quotientToInvariants A (V : Subgroup G))
                (H := corLayerSubgroup H (V : Subgroup G))
                (Subgroup.map_mono hUH :
                  quotOfQuot (V : Subgroup G) (U : Subgroup G) ≤
                    corLayerSubgroup H (V : Subgroup G))) n).inv
        ≫ tateCorHomologyNeg
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
              (quotOfQuot (V : Subgroup G) (U : Subgroup G)))
            (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
              (quotOfQuot (V : Subgroup G) (U : Subgroup G))) m n hmn
        ≫ (groupHomologyIsoOfCompatiblePair (einfTrans hVU)
            (TateCohomology.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU) n).inv := by
  -- Do *not* introduce proof-local ambient-quotient `Fintype` `haveI`s: leaving
  -- them to global instance resolution makes each comparison iso
  -- `tateCohomologyIsoGroupHomology` synthesised exactly as in phase (a)'s context,
  -- so the two directions telescope and match the phase-(a) collapse.
  -- Expand each homology factor (relabel isos and `tateCorHomologyNeg`) into its
  -- Tate↔homology-conjugated form, in a single `rw` so all comparison isos
  -- `tateCohomologyIsoGroupHomology` share one instance resolution and telescope.
  rw [groupHomologyIsoOfCompatiblePair_inv_eq_conj (corLayerEquiv H (U : Subgroup G)).symm
        (corLayerCoeffIso (A := A) (H := H) hUH) m n hmn,
      groupHomologyIsoOfCompatiblePair_hom_eq_conj
        (layerBridgeEquiv H (V : Subgroup G) (U : Subgroup G) hVU).symm
        (corLayerBridgeCoeffIso A H hVU hVH) m n hmn,
      groupHomologyIsoOfCompatiblePair_inv_eq_conj
        (corLayerEquiv (corLayerSubgroup H (V : Subgroup G))
          (quotOfQuot (V : Subgroup G) (U : Subgroup G))).symm
        (corLayerCoeffIso (A := Rep.quotientToInvariants A (V : Subgroup G))
          (H := corLayerSubgroup H (V : Subgroup G))
          (Subgroup.map_mono hUH :
            quotOfQuot (V : Subgroup G) (U : Subgroup G) ≤
              corLayerSubgroup H (V : Subgroup G))) m n hmn,
      groupHomologyIsoOfCompatiblePair_inv_eq_conj (einfTrans hVU)
        (TateCohomology.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU) m n hmn]
  -- Expand each `tateCorHomologyNeg` into its Tate-corestriction conjugate.
  simp only [← tateCohomologyIsoGroupHomology_inv_comp_tateCor_comp_hom]
  -- Telescope the comparison isos `tateCohomologyIsoGroupHomology`.
  simp only [Category.assoc]
  simp only [Iso.hom_inv_id_assoc]
  -- After telescoping, the goal is exactly the phase-(a) Tate collapse
  -- `tateCorLayerBridge_Ucorner_collapse` whiskered by the two surviving outer
  -- comparison isos `T1.inv … T2.hom`.  The two `Fintype` binders are interface-only
  -- (the corestriction API now takes `Finite`, so every factor routes through
  -- `Fintype.ofFinite`); they stay in the statement, named, as at `port-source`.
  rw [reassoc_of% (tateCorLayerBridge_Ucorner_collapse A H hVU hVH hUH m)]

end HomologyCorLayerBridge

section CorLayerFullSquare

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (A : Rep k G) (H : Subgroup G) [CompactSpace H]

/-- Object-level `groupHomology`/`Rep.quotientToInvariants` cast along a propositional subgroup
equality, packaging the `eqToHom` transport used in the corestriction full square
(the homology companion of the `deflation_subgroup_congr` cast).  `subst` on the
subgroup-equality hypothesis reduces the two (only propositionally equal)
`Normal` instances to a `Subsingleton.elim`. -/
theorem groupHomology_fixedRep_subgroup_congr {K : Type u} [Group K]
    (R : Rep k K) {S₁ S₂ : Subgroup K} [S₁.Normal] [S₂.Normal]
    (h : S₁ = S₂) (n : ℕ) :
    groupHomology (Rep.quotientToInvariants R S₁) n
      = groupHomology (Rep.quotientToInvariants R S₂) n := by
  subst h
  congr 1

/-- **Data-level subgroup transport for `deflationHomology`** (homology companion of
`deflation_subgroup_congr`).  If two normal subgroups `S₁ = S₂` are propositionally
equal, the homology deflations over them agree up to the canonical `eqToHom`
transport identifying their codomains `Hₙ(Γ/S₁, R^{S₁})` and `Hₙ(Γ/S₂, R^{S₂})`. -/
private theorem deflationHomology_subgroup_congr {Γ : Type u} [Group Γ]
    (R : Rep k Γ) {S₁ S₂ : Subgroup Γ} [S₁.Normal] [S₂.Normal]
    [Finite ↥S₁] [Finite ↥S₂] (h : S₁ = S₂) (n : ℕ) :
    deflationHomology R S₁ n = deflationHomology R S₂ n ≫ eqToHom (by subst h; rfl) := by
  subst h
  -- (FACT-1/P4) after uniform `Fintype.ofFinite`, `simp` closes it; the trailing
  -- `congr 1 <;> Subsingleton.elim` reconciliation is now dead.
  simp only [eqToHom_refl, Category.comp_id]

/-- **Abstract four-fold `groupHomology.map` fusion into a single map.**

Stated over *abstract* representations so its own proof never touches the heavy
comap-quotient / nested-`Rep.quotientToInvariants` objects that make the concrete
`deflationHomology_transition_bridge_corLayer_hstar` residual wall on the
`[Group _]` synthesis of the fused change-of-group (the same wall the sibling
`deflationHomology_transition_bridge_layer` hit; cf. `groupHomology_map_comp_of`).

After the `hstar` proof converts every `groupHomologyIsoOfCompatiblePair … |>.inv`
(resp. `.hom`) to a `groupHomology.map` (`groupHomologyIsoOfCompatiblePair_inv_eq_map`
/ `_hom`) and every `deflationHomology` to a `groupHomology.map`
(`deflationHomology_as_map`), the LHS is a chain of four `groupHomology.map`s and
the RHS a single `groupHomology.map`.  Applying this primitive by `refine … n ?_ ?_`
unifies every heavy object by pattern assignment (no `isDefEq`/`whnf` blow-up),
leaving exactly the two concrete legs:
* `hf` — the composite change-of-group homomorphisms agree, and
* `hφ` — the composite coefficient linear maps agree on carriers. -/
-- blueprint.tex profinite-cohom:functor-limit (c) — abstract 4-fold groupHomology.map fusion
theorem groupHomology_map_quad_eq_single
    {G₀ G₁ G₂ G₃ G₄ : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G₃] [Group G₄]
    {A₀ : Rep k G₀} {B₁ : Rep k G₁} {B₂ : Rep k G₂} {B₃ : Rep k G₃} {B₄ : Rep k G₄}
    (f₁ : G₀ →* G₁) (φ₁ : A₀ ⟶ Rep.res f₁ B₁)
    (f₂ : G₁ →* G₂) (φ₂ : B₁ ⟶ Rep.res f₂ B₂)
    (f₃ : G₂ →* G₃) (φ₃ : B₂ ⟶ Rep.res f₃ B₃)
    (f₄ : G₃ →* G₄) (φ₄ : B₃ ⟶ Rep.res f₄ B₄)
    (g : G₀ →* G₄) (ψ : A₀ ⟶ Rep.res g B₄) (n : ℕ)
    (hf : f₄.comp (f₃.comp (f₂.comp f₁)) = g)
    (hφ : (φ₁ ≫ (Rep.resFunctor f₁).map (φ₂ ≫ (Rep.resFunctor f₂).map
            (φ₃ ≫ (Rep.resFunctor f₃).map φ₄))).hom.toLinearMap
        = ψ.hom.toLinearMap) :
    groupHomology.map f₁ φ₁ n ≫ groupHomology.map f₂ φ₂ n
        ≫ groupHomology.map f₃ φ₃ n ≫ groupHomology.map f₄ φ₄ n
      = groupHomology.map g ψ n := by
  rw [← groupHomology.map_comp, ← groupHomology.map_comp, ← groupHomology.map_comp]
  exact groupHomology.map_congr (ψ := ψ) hf hφ n

/-- **Norm reindexing across `corLayerEquiv`** — the carrier core of
`deflationHomology_transition_bridge_corLayer_hstar`.  On underlying `A`-vectors, the norm over
the layer `(U∩H)/(V∩H) ⊆ H/(V∩H)` agrees with the norm over its image
`(U/V) ∩ corLayerSubgroup H V` under the layer-bridge iso `corLayerEquiv H V`: both are
`A`-valued finite sums `∑ A.ρ(lift) x`, matched summand by summand (`corLayerEquiv_map_layer`). -/
private theorem normEndo_corLayerEquiv_reindex
    (V U : OpenNormalSubgroup G)
    [(V : Subgroup G).Normal] [(U : Subgroup G).Normal]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (hVH : (V : Subgroup G) ≤ H) :
    haveI : (quotOfQuot (V : Subgroup G) (U : Subgroup G)).Normal :=
      layerBridge_quotOfQuot_normal
    haveI : Fintype ↥(corLayerSubgroup H (V : Subgroup G)) := Fintype.ofFinite _
    haveI : (restrictionONS H V : Subgroup H).Normal := (restrictionONS H V).isNormal'
    haveI : (restrictionONS H U : Subgroup H).Normal := (restrictionONS H U).isNormal'
    haveI : (quotOfQuot (restrictionONS H V : Subgroup H)
        (restrictionONS H U : Subgroup H)).Normal := layerBridge_quotOfQuot_normal
    haveI : Fintype (↥H ⧸ (restrictionONS H V : Subgroup H)) := Fintype.ofFinite _
    haveI : Fintype ↥(quotOfQuot (restrictionONS H V : Subgroup H)
        (restrictionONS H U : Subgroup H)) := Fintype.ofFinite _
    ∀ x : (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H V : Subgroup H)).V,
    ((normEndo (Rep.res (MulEquiv.refl (↥H ⧸ (restrictionONS H V : Subgroup H))).toMonoidHom
              (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H V : Subgroup H)))
            (Subgroup.comap (MulEquiv.refl (↥H ⧸ (restrictionONS H V : Subgroup H))).toMonoidHom
              (quotOfQuot (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H)))
            x : (Rep.quotientToInvariants (Rep.res H.subtype A)
              (restrictionONS H V : Subgroup H)).V) : A.V)
      = ((normEndo (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype
                (Rep.quotientToInvariants A (V : Subgroup G)))
              ((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
                (corLayerSubgroup H (V : Subgroup G)))
              ((corLayerCoeff hVH).hom.toLinearMap x) :
              (Rep.quotientToInvariants A (V : Subgroup G)).V) : A.V) := by
  -- Length (≈60 lines): necessary — a finite-sum reindexing along `corLayerEquiv H V`
  -- (per-summand identity by a representative chase, then `Fintype.sum_bijective` with an explicit
  -- bijection). Already the extracted carrier core of `…_hstar` (extraction done in
  -- port-profinitecohomology-l24-1); the bijection is specific to the two layer presentations,
  -- so no further general lemma. Strategy direct, not circular.
  have : (quotOfQuot (V : Subgroup G) (U : Subgroup G)).Normal :=
    layerBridge_quotOfQuot_normal
  have : (restrictionONS H V : Subgroup H).Normal := (restrictionONS H V).isNormal'
  have : (restrictionONS H U : Subgroup H).Normal := (restrictionONS H U).isNormal'
  have : (quotOfQuot (restrictionONS H V : Subgroup H)
      (restrictionONS H U : Subgroup H)).Normal := layerBridge_quotOfQuot_normal
  intro x
  rw [normEndo_apply, normEndo_apply,
    AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
  -- Both sides are now `A.V`-valued finite sums `∑ A.ρ(lift) ↑x` over the two
  -- subgroup presentations `S_L ⊆ H⁄(V∩H)` and `S_R ⊆ corLayerSubgroup H V`, which
  -- the layer-bridge iso `corLayerEquiv H V` matches bijectively
  -- (`corLayerEquiv_map_layer`).
  -- Per-summand identity `↑(F_L.ρ q x) = ↑(F_R.ρ (corLayerEquiv q) (corLayerCoeff x))`
  -- via representative chase (`ofQuotient_coe_apply` / `subtype_comp_corLayerEquiv`).
  have hsum : ∀ q : ↥H ⧸ (restrictionONS H V : Subgroup H),
      (((Rep.res (MulEquiv.refl (↥H ⧸ (restrictionONS H V : Subgroup H))).toMonoidHom
            (Rep.quotientToInvariants (Rep.res H.subtype A)
              (restrictionONS H V : Subgroup H))).ρ q x :
            (Rep.quotientToInvariants (Rep.res H.subtype A)
              (restrictionONS H V : Subgroup H)).V) : A.V)
        = (((Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype
              (Rep.quotientToInvariants A (V : Subgroup G))).ρ (corLayerEquiv H (V : Subgroup G) q)
            ((corLayerCoeff hVH).hom.toLinearMap x) :
            (Rep.quotientToInvariants A (V : Subgroup G)).V) : A.V) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H h =>
      -- `(corLayerSubgroup H V).subtype (corLayerEquiv H V (mk h)) = mk (h : G)`
      -- (`subtype_comp_corLayerEquiv`), which both sides normalise to via `simp`.
      simp only [Rep.res_obj_ρ, MulEquiv.coe_toMonoidHom, MulEquiv.refl_apply,
        Rep.quotientToInvariants,
        Representation.quotientToInvariants,
        Representation.ofQuotient_coe_apply, Representation.toInvariants,
        Representation.subrepresentation_apply, LinearMap.coe_restrict_apply,
        MonoidHom.comp_apply, Subgroup.coe_subtype]
      rfl
  -- Reindex the LHS sum along `corLayerEquiv H V`, which maps `S_L` bijectively
  -- onto `S_R` (`corLayerEquiv_map_layer`).
  have hmem : ∀ q : ↥H ⧸ (restrictionONS H V : Subgroup H),
      q ∈ quotOfQuot (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H) →
      corLayerEquiv H (V : Subgroup G) q ∈
        (quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
          (corLayerSubgroup H (V : Subgroup G)) := by
    intro q hq
    rw [← corLayerEquiv_map_layer H (V : Subgroup G) (U : Subgroup G) hVU]
    exact Subgroup.mem_map_of_mem _ hq
  refine Fintype.sum_bijective
    (fun i => (⟨corLayerEquiv H (V : Subgroup G) i.val, hmem i.val (Subgroup.mem_comap.mp
        i.property)⟩ :
        ↥((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
          (corLayerSubgroup H (V : Subgroup G))))) ?_ _ _ (fun i => hsum i.val)
  constructor
  · intro i i' hii
    exact Subtype.ext ((corLayerEquiv H (V : Subgroup G)).injective (Subtype.ext_iff.1 hii))
  · intro j
    obtain ⟨c, hc⟩ := j
    rw [← corLayerEquiv_map_layer H (V : Subgroup G) (U : Subgroup G) hVU] at hc
    obtain ⟨q, hq, hqeq⟩ := hc
    have hqe : (corLayerEquiv H (V : Subgroup G)).symm c = q :=
      (MulEquiv.symm_apply_eq _).mpr hqeq.symm
    refine ⟨⟨(corLayerEquiv H (V : Subgroup G)).symm c, ?_⟩, ?_⟩
    · have hmemq : (corLayerEquiv H (V : Subgroup G)).symm c
          ∈ quotOfQuot (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H) := by
        rw [hqe]; exact hq
      exact Subgroup.mem_comap.mpr hmemq
    · exact Subtype.ext (MulEquiv.apply_symm_apply _ _)

-- Declared seam (dashboard/annotations.json): the coefficient leg `hcoeff` is closed on
-- underlying vectors through the identity-on-vectors coefficient composites
-- (`corLayerBridgeCoeffIso`, `infTransBridgeCoeff`, `corLayerCoeffIso`, …), which only unfold at
-- default transparency.
set_option backward.isDefEq.respectTransparency false in
/-- **Pure deflation-side `infTrans`/`layerBridge` factor** of the corestriction
full Hₙ transition-bridge square (`profinite-cohom-18-5-2-1-3-1-3-1-2-1-2`).

This is the residual `hstar` left by the machine-checked reduction inside
`deflationHomology_transition_bridge_corLayer`.  It carries NO corestriction map
(every `tateCorHomologyNeg` factor was consumed by the parent reduction); it is
the deflation-side transition-bridge square: the `H`-side LAYER deflation
(`V∩H → U∩H`) composed with its `infTrans` relabel and the `layerBridge` fold
equals the `corLayerEquiv`-relabelled `V`-layer deflation.  It is the homology
image of the deflation-side residual of `tateLayerCor_naturality_atoms`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) — pure deflation-side factor of the
--   corLayer full square
theorem deflationHomology_transition_bridge_corLayer_hstar
    (V U : OpenNormalSubgroup G)
    [(V : Subgroup G).Normal] [(U : Subgroup G).Normal]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (hVH : (V : Subgroup G) ≤ H)
    (n : ℕ) [NeZero n] :
    haveI : (quotOfQuot (V : Subgroup G) (U : Subgroup G)).Normal :=
      layerBridge_quotOfQuot_normal
    haveI : Fintype ↥(corLayerSubgroup H (V : Subgroup G)) := Fintype.ofFinite _
    haveI : ((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
        (corLayerSubgroup H (V : Subgroup G))).Normal := inferInstance
    haveI : (restrictionONS H V : Subgroup H).Normal := (restrictionONS H V).isNormal'
    haveI : (restrictionONS H U : Subgroup H).Normal := (restrictionONS H U).isNormal'
    haveI : (quotOfQuot (restrictionONS H V : Subgroup H)
        (restrictionONS H U : Subgroup H)).Normal := layerBridge_quotOfQuot_normal
    haveI : Fintype ↥(quotOfQuot (restrictionONS H V : Subgroup H)
        (restrictionONS H U : Subgroup H)) := Fintype.ofFinite _
    deflationHomology
            (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H V : Subgroup H))
            (quotOfQuot (restrictionONS H V : Subgroup H)
              (restrictionONS H U : Subgroup H)) n
        ≫ (groupHomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (restrictionONS H V : Subgroup H)
                (restrictionONS H U : Subgroup H) (restrictionONS_mono H hVU)).symm
            (TateCohomology.infTransCoeffIso (Rep.res H.subtype A)
                (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H)
                (restrictionONS_mono H hVU)) n).inv
        ≫ (groupHomologyIsoOfCompatiblePair
            (layerBridgeEquiv H (V : Subgroup G) (U : Subgroup G) hVU).symm
            (corLayerBridgeCoeffIso A H hVU hVH) n).hom
      = (groupHomologyIsoOfCompatiblePair (corLayerEquiv H (V : Subgroup G)).symm
            (corLayerCoeffIso hVH) n).inv
        ≫ deflationHomology
            (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype
              (Rep.quotientToInvariants A (V : Subgroup G)))
            ((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
              (corLayerSubgroup H (V : Subgroup G))) n := by
  -- Length (≈55 lines): the group-hom leg `hf` (a representative chase) and the coefficient leg
  -- `hcoeff` of the four-fold `groupHomology.map` fusion; the long carrier reindexing was extracted
  -- to `normEndo_corLayerEquiv_reindex` (port-profinitecohomology-l24-1). What remains is the
  -- conversion of each factor to `groupHomology.map` plus the two legs — necessary. Construction
  -- issue: no vector-level API for the fused coefficient composite (see the annotation).
  -- Not circular.
  have : (V : Subgroup G).Normal := V.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (quotOfQuot (V : Subgroup G) (U : Subgroup G)).Normal :=
    layerBridge_quotOfQuot_normal
  have : Fintype ↥(corLayerSubgroup H (V : Subgroup G)) := Fintype.ofFinite _
  have : (restrictionONS H V : Subgroup H).Normal := (restrictionONS H V).isNormal'
  have : (restrictionONS H U : Subgroup H).Normal := (restrictionONS H U).isNormal'
  have : (quotOfQuot (restrictionONS H V : Subgroup H)
      (restrictionONS H U : Subgroup H)).Normal := layerBridge_quotOfQuot_normal
  have : Fintype (↥H ⧸ (restrictionONS H V : Subgroup H)) := Fintype.ofFinite _
  have : Fintype ↥(quotOfQuot (restrictionONS H V : Subgroup H)
      (restrictionONS H U : Subgroup H)) := Fintype.ofFinite _
  -- Consume the `infTrans` corner via its already-proven deflation-naturality
  -- factor lemma (machine-checked partial progress). This leaves the strictly
  -- smaller `layerBridge`/`corLayer` reconciliation with the `MulEquiv.refl`-
  -- wrapped deflation and the `infTransBridgeT`/`infTransBridgeCoeff` tail.
  rw [← Category.assoc, deflationHomology_transition_bridge_infTrans_factor A H hVU n]
  rw [Category.assoc, Category.assoc,
    groupHomologyIsoOfCompatiblePair_inv_eq_map,
    deflationHomology_as_map,
    groupHomologyIsoOfCompatiblePair_inv_eq_map,
    groupHomologyIsoOfCompatiblePair_hom,
    groupHomologyIsoOfCompatiblePair_inv_eq_map,
    deflationHomology_as_map]
  conv_rhs => rw [← groupHomology.map_comp]
  refine groupHomology_map_quad_eq_single _ _ _ _ _ _ _ _ _ _ n ?hf ?hcoeff
  case hf =>
    apply MonoidHom.ext
    intro x
    induction x using QuotientGroup.induction_on with
    | H h =>
      have hb : (infTransBridgeT H hVU).symm
          (QuotientGroup.mk (QuotientGroup.mk h)) = QuotientGroup.mk h :=
        (MulEquiv.symm_apply_eq _).mpr (infTransBridgeT_mk H hVU h).symm
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_symm, QuotientGroup.mk'_apply, MulEquiv.refl_symm, MulEquiv.refl_apply,
        hb]
      exact layerBridgeEquiv_symm_mk H hVU h
  -- The `hf` group-hom leg is fully discharged above (representative chase through
  -- `infTransBridgeT_mk` / `layerBridgeEquiv_symm_mk` / `corLayerEquiv`).  The one
  -- remaining obligation is the pure coefficient-carrier reconciliation `hcoeff`:
  -- the fused restriction-side coefficient composite (`resSymmResHom` / `coeffNorm` /
  -- `toCoinvariantsMkQ` / `infTransBridgeCoeff` / `corLayerBridgeCoeffIso`) agrees on
  -- underlying linear maps with the fused corestriction-side composite
  -- (`resSymmResHom` / `corLayerCoeffIso` / `coeffNorm` / `toCoinvariantsMkQ`).  This
  -- is the honest double-`Subtype`/natural-projection carrier identity (same core as
  -- the sibling residual `-3-5-1-2`); it carries no group-hom or categorical content.
  case hcoeff =>
    -- Peel the categorical/invariants wrapping: the shared terminal object is a
    -- double-`Subtype` (`↥(invariants (Rep.quotientToInvariants A V).ρ …)`), so equality of the
    -- two `.hom.toLinearMap`s reduces (verified compiling) to an identity of the
    -- underlying `A.V`-vectors.  What remains is the pure `normEndo` finite-sum
    -- reindexing across the layer-bridge group iso — see the task `notes:`.
    apply LinearMap.ext
    intro x
    refine Subtype.ext (Subtype.ext ?_)
    exact normEndo_corLayerEquiv_reindex A H V U hVU hVH x

/-- **Reusable corestriction-side full Hₙ transition-bridge square.**

This is the homology image (at Tate degree `m = -(n+1)`, `n ≥ 1`) of the residual
tail equality of `tateLayerCor_naturality_atoms`
(`TateCorestrictionLimit.lean`).  Each Tate factor of that residual descends
factor-by-factor to its homology analogue: the finite deflations `deflation`
become `deflationHomology`; each compatible-pair transport
`tateCohomologyIsoOfCompatiblePair _ _ i |>.hom` becomes the homology
compatible-pair `groupHomologyIsoOfCompatiblePair _ _ n |>.inv` — the direction
flip is because group-homology functoriality is *covariant*; the finite Tate
corestrictions `tateCor _ _ i` become `tateCorHomologyNeg _ _ m n hmn`; and the
`deflation_subgroup_congr` `eqToHom` cast becomes a `groupHomology` `eqToHom` cast
(the homology companion of the restriction-side `homologyLayerResCast`, along the
subgroup identity `corLayerCrux_subgroupOf_eq_comap`).

Stated at general `n : ℕ` `[NeZero n]` with degree data `(m : ℤ) (hmn : m = -(n+1))`
(required because the corestriction factors are `tateCorHomologyNeg`, which takes
`m` / `hmn`).

Proof deferred to `profinite-cohom-18-5-2-1-3-1-3-1-2`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) — corestriction full Hₙ transition-bridge square
theorem deflationHomology_transition_bridge_corLayer
    (V U : OpenNormalSubgroup G)
    [(V : Subgroup G).Normal] [(U : Subgroup G).Normal]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (hVH : (V : Subgroup G) ≤ H) (hUH : (U : Subgroup G) ≤ H)
    (m : ℤ) (n : ℕ) (hmn : m = -(n + 1)) [NeZero n] :
    haveI : (quotOfQuot (V : Subgroup G) (U : Subgroup G)).Normal :=
      layerBridge_quotOfQuot_normal
    haveI : Fintype ↥(corLayerSubgroup H (V : Subgroup G)) := Fintype.ofFinite _
    haveI : Fintype ↥(corLayerSubgroup H (U : Subgroup G)) := Fintype.ofFinite _
    haveI : Fintype ↥(corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
        (quotOfQuot (V : Subgroup G) (U : Subgroup G))) := Fintype.ofFinite _
    haveI : ((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
        (corLayerSubgroup H (V : Subgroup G))).Normal := inferInstance
    haveI : (restrictionONS H V : Subgroup H).Normal := (restrictionONS H V).isNormal'
    haveI : (restrictionONS H U : Subgroup H).Normal := (restrictionONS H U).isNormal'
    haveI : (quotOfQuot (restrictionONS H V : Subgroup H)
        (restrictionONS H U : Subgroup H)).Normal := layerBridge_quotOfQuot_normal
    haveI : Fintype ↥(quotOfQuot (restrictionONS H V : Subgroup H)
        (restrictionONS H U : Subgroup H)) := Fintype.ofFinite _
    haveI : Fintype ↥(quotOfQuot ((V : Subgroup G).subgroupOf H)
        ((U : Subgroup G).subgroupOf H)) := Fintype.ofFinite _
    -- LHS: the inflation-transitivity (`infTrans`) corner
    deflationHomology
            (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H V : Subgroup H))
            (quotOfQuot (restrictionONS H V : Subgroup H)
              (restrictionONS H U : Subgroup H)) n
        ≫ (groupHomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (restrictionONS H V : Subgroup H)
                (restrictionONS H U : Subgroup H) (restrictionONS_mono H hVU)).symm
            (TateCohomology.infTransCoeffIso (Rep.res H.subtype A)
                (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H)
                (restrictionONS_mono H hVU)) n).inv
        ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv H (U : Subgroup G)).symm
            (corLayerCoeffIso (A := A) (H := H) hUH) n).inv
        ≫ tateCorHomologyNeg (Rep.quotientToInvariants A (U : Subgroup G))
            (corLayerSubgroup H (U : Subgroup G)) m n hmn
      = -- RHS: the quotient-relabel / iterated-corLayer corner
        deflationHomology
            (Rep.quotientToInvariants (Rep.res H.subtype A) ((V : Subgroup G).subgroupOf H))
            (quotOfQuot ((V : Subgroup G).subgroupOf H)
              ((U : Subgroup G).subgroupOf H)) n
        ≫ (groupHomologyIsoOfCompatiblePair
            (quotRelabelEquiv (corLayerEquiv H (V : Subgroup G)).symm
              (quotOfQuot ((V : Subgroup G).subgroupOf H)
                ((U : Subgroup G).subgroupOf H)))
            (fixedRepCompatIso (corLayerEquiv H (V : Subgroup G)).symm
              (quotOfQuot ((V : Subgroup G).subgroupOf H)
                ((U : Subgroup G).subgroupOf H))
              (corLayerCoeffIso (A := A) (H := H) hVH)) n).inv
        ≫ eqToHom (groupHomology_fixedRep_subgroup_congr
            (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype
              (Rep.quotientToInvariants A (V : Subgroup G)))
            (corLayerCrux_subgroupOf_eq_comap H V U hVU).symm n)
        ≫ (groupHomologyIsoOfCompatiblePair
            (corLayerEquiv (corLayerSubgroup H (V : Subgroup G))
              (quotOfQuot (V : Subgroup G) (U : Subgroup G))).symm
            (corLayerCoeffIso (A := Rep.quotientToInvariants A (V : Subgroup G))
              (H := corLayerSubgroup H (V : Subgroup G))
              (Subgroup.map_mono hUH)) n).inv
        ≫ tateCorHomologyNeg
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
              (quotOfQuot (V : Subgroup G) (U : Subgroup G)))
            (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
              (quotOfQuot (V : Subgroup G) (U : Subgroup G))) m n hmn
        ≫ (groupHomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G) hVU).symm
            (TateCohomology.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU) n).inv := by
  -- Length (≈60 lines, half comments): necessary — three corner collapses (quotient relabel,
  -- `comap`↔`subgroupOf` cast, iterated-`corLayer` crux) then the `U`-corner collapse and the
  -- deflation-side factor `…_hstar`, each already a separate lemma; the remaining steps are their
  -- applications. The `congrArg`/`exact` (instead of `rw`) are forced by `rw`'s motive check on
  -- `restrictionONS_mono`. Strategy direct, not circular.
  -- Collapse the LHS `U`-corner (`isoCorU.inv ≫ tateCor(U)`) into the iterated-
  -- `corLayer` presentation FIRST, on the still-type-correct fresh goal (doing it
  -- after the RHS `simp only [MulEquiv.symm_symm] at ⊢` below makes the goal fail
  -- `rw`'s motive type-check under `instances` transparency).
  rw [← reassoc_of% (deflationHomology_compatiblePair_naturality_inv
      (corLayerEquiv H (V : Subgroup G)).symm
      (quotOfQuot ((V : Subgroup G).subgroupOf H) ((U : Subgroup G).subgroupOf H))
      (corLayerCoeffIso (A := A) (H := H) hVH) n)]
  rw [← reassoc_of% (deflationHomology_subgroup_congr
      (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype
        (Rep.quotientToInvariants A (V : Subgroup G)))
      (corLayerCrux_subgroupOf_eq_comap H V U hVU) n)]
  rw [groupHomologyIsoOfCompatiblePair_inv_eq_map
      (corLayerEquiv (corLayerSubgroup H (V : Subgroup G))
        (quotOfQuot (V : Subgroup G) (U : Subgroup G))).symm _ n]
  have hcrux := tateCorHomologyNeg_comp_deflationHomology_neg
      (Rep.quotientToInvariants A (V : Subgroup G))
      (corLayerSubgroup H (V : Subgroup G)) (quotOfQuot (V : Subgroup G) (U : Subgroup G))
      (Subgroup.map_mono hUH) m n hmn
  simp only [MulEquiv.symm_symm] at hcrux ⊢
  rw [reassoc_of% hcrux]
  -- Machine-checked reduction (this task): the RHS's `quotRelabel`-`V`-corner
  -- (`deflationHomology_compatiblePair_naturality_inv`), the `.comap`↔`.subgroupOf`
  -- deflation-subgroup cast (`deflationHomology_subgroup_congr` along
  -- `corLayerCrux_subgroupOf_eq_comap`), and the iterated-`corLayer` finite crux
  -- (`tateCorHomologyNeg_comp_deflationHomology_neg`) are all discharged above.
  -- What remains is the strictly-smaller `infTrans`/`corLayer` layer-bridge
  -- reconciliation between the restriction-side deflation corner
  -- (`D_infTransRes ≫ isoInfH.inv ≫ isoCorU.inv ≫ tateCor(U)`) and the
  -- corestriction-side corner (`isoCorV.inv ≫ tateCor(V) ≫ deflation(V,U) ≫ isoInfG.inv`).
  -- Collapse the LHS `U`-corner via `congrArg` (`rw`/`simp only [hcol]` fail: the
  -- goal is not type-correct under `instances` transparency, so `rw`'s motive
  -- type-check throws `function expected: restrictionONS_mono H`; `congrArg` +
  -- `Eq.trans` performs the substitution at `default` transparency instead).
  have hcol := tateCorHomologyNeg_layerBridge_Ucorner_collapse A H hVU hVH hUH m n hmn
  refine (congrArg
      (fun t => deflationHomology
            (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H V : Subgroup H))
            (quotOfQuot (restrictionONS H V : Subgroup H)
              (restrictionONS H U : Subgroup H)) n
          ≫ (groupHomologyIsoOfCompatiblePair
              (QuotientGroup.quotientQuotientEquivQuotient (restrictionONS H V : Subgroup H)
                  (restrictionONS H U : Subgroup H) (restrictionONS_mono H hVU)).symm
              (TateCohomology.infTransCoeffIso (Rep.res H.subtype A)
                  (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H)
                  (restrictionONS_mono H hVU)) n).inv
          ≫ t)
      hcol).trans ?_
  rw [← reassoc_of% hcrux]
  rw [groupHomologyIsoOfCompatiblePair_inv_eq_map
      (corLayerEquiv (corLayerSubgroup H (V : Subgroup G))
        (quotOfQuot (V : Subgroup G) (U : Subgroup G))).symm _ n]
  simp only [MulEquiv.symm_symm]
  -- After the collapse + iterated-crux substitutions both sides share the common
  -- tail `groupHomology.map (corLayerEquiv …) … ≫ tateCorHomologyNeg(iterated) ≫
  -- isoInfG.inv`.  What remains is the strictly-smaller *pure deflation-side*
  -- factor `hstar`: the `infTrans`/`layerBridge` corner of the `H`-side layer
  -- deflation equals the `corLayerEquiv`-relabelled `V`-layer deflation.  It
  -- carries NO corestriction map (all `tateCorHomologyNeg` factors are gone),
  -- hence is a genuinely smaller obligation; its proof is the homology image of
  -- the deflation-side residual of `tateLayerCor_naturality_atoms`.
  -- Close by whiskering `hstar` with the shared tail (`rw`/`rw [reassoc_of% …]`
  -- fail the `instances`-transparency motive check on this goal, so apply the
  -- reassociated equation directly with `exact`).
  exact (reassoc_of% (deflationHomology_transition_bridge_corLayer_hstar A H V U hVU hVH n)) _

end CorLayerFullSquare

end ContinuousCohomology
