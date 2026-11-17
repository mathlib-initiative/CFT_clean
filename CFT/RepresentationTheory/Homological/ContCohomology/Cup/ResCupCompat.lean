/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Compat

public import CFT.RepresentationTheory.Homological.ContCohomology.TateRestrictionLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.TateRestrictionLimitPi

public import CFT.RepresentationTheory.Homological.ContCohomology.RestrictionLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.HSideColimit

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.FunctorialTate

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateGroupIso

public import CFT.RepresentationTheory.Homological.TateCohomology.TateResCorBridge


/-!
# Part 8: finite-layer res–cup compatibility for `profiniteLayerCup`

This module provides the finite-layer input `profinite-cup-8-2-3` to clause (iii)
of `prop:profinite-cup-compat` (`profinite-cup-8-2`): at each open normal level
`U ⊴ G`, the per-layer restriction maps `tateLayerRes` (negative Tate factor) and
`layerRes` (positive factor / target) intertwine the level-`U` finite-layer cup
`profiniteLayerCup` over `G/U` with the restricted level-`(H∩U)` cup over
`H/(H∩U)`. This is the profinite/finite-layer avatar of blueprint
`cup:res-cor-inf` (iii).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TateCohomology groupCohomology ContinuousCohomology

namespace ContinuousCohomology

universe u

/-- Monoidal bookkeeping for the endgame of `profiniteLayerCup_layerRes_compat_id`: once the
`B`-factor chain `c₂ ≫ … ≫ c₅` is identified with `e₃ ≫ d₂ ≫ d₃` and the target chain
`t₁ ≫ e₂ ≫ t₂` with `e₄ ≫ t₁' ≫ t₂'`, the two whiskered composites agree by
`whisker_exchange`. Stated over an arbitrary monoidal category so that it is applied by
unification, without rewriting inside the cohomology objects. -/
private theorem resCupId_whiskerChain {C : Type*} [Category C] [MonoidalCategory C]
    {X₀ Y X P P₁ P₂ P₃ P₄ P₅ Q₁ Q₂ Q₃ T T₁ T₂ T₁' T₂' R : C}
    (a : X₀ ⟶ Y) (b : Y ⟶ X) (c₁ : P ⟶ P₁) (c₂ : P₁ ⟶ P₂) (c₃ : P₂ ⟶ P₃) (c₄ : P₃ ⟶ P₄)
    (e₁ : P₄ ⟶ P₅) (c₅ : P₅ ⟶ Q₃) (e₃ : P₁ ⟶ Q₁) (d₂ : Q₁ ⟶ Q₂) (d₃ : Q₂ ⟶ Q₃)
    (cup : X ⊗ Q₃ ⟶ T) (t₁ : T ⟶ T₁) (e₂ : T₁ ⟶ T₂) (t₂ : T₂ ⟶ R)
    (e₄ : T ⟶ T₁') (t₁' : T₁' ⟶ T₂') (t₂' : T₂' ⟶ R)
    (h₁ : c₂ ≫ c₃ ≫ c₄ ≫ e₁ ≫ c₅ = e₃ ≫ d₂ ≫ d₃)
    (h₂ : t₁ ≫ e₂ ≫ t₂ = e₄ ≫ t₁' ≫ t₂') :
    a ▷ P ≫ b ▷ P ≫ X ◁ c₁ ≫ X ◁ c₂ ≫ X ◁ c₃ ≫ X ◁ c₄ ≫ X ◁ e₁ ≫ X ◁ c₅ ≫ cup ≫ t₁ ≫ e₂ ≫ t₂
      = a ▷ P ≫ Y ◁ c₁ ≫ Y ◁ e₃ ≫ Y ◁ d₂ ≫ (b ▷ Q₂ ≫ X ◁ d₃ ≫ cup) ≫ e₄ ≫ t₁' ≫ t₂' := by
  have h₁' : X ◁ c₂ ≫ X ◁ c₃ ≫ X ◁ c₄ ≫ X ◁ e₁ ≫ X ◁ c₅ = X ◁ e₃ ≫ X ◁ d₂ ≫ X ◁ d₃ := by
    simp only [← MonoidalCategory.whiskerLeft_comp, h₁]
  rw [reassoc_of% h₁', h₂]
  simp only [Category.assoc, MonoidalCategory.whisker_exchange_assoc]

section ResCupCompat

-- Single canonical enumeration for every `Fintype` demand in this file. The source carried a
-- file-level `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1)
-- forbids; a named `local instance` is `instanceReducible`, so it unfolds at `.implicit`
-- transparency (same idiom as `CFT/ProfiniteCup/Compat.lean`).
noncomputable local instance
    instFintypeOfFiniteLocal_RepresentationTheory_Homological_ContCohomology_Cup_ResCupCompat
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A B : Rep k G)

omit [TotallyDisconnectedSpace G] in
/-- **`cup:tate`(i)-functoriality split of `profiniteLayerCup`** (base-group
generic form of `profiniteLayerCup_eq_map`). The level-`V` finite-layer cup with
general pairing `φ` factors as the *identity-pairing* cup (coefficient
`tensorCoeff : A^V ⊗ B^V → (A⊗B)^V`) followed by the induced ordinary-cohomology
map on the pairing `fixedRepMap (A⊗B) C φ V`. This is the exact lemma proved
inline inside `profiniteLayerCup_deflation_square` (Basic.lean), lifted to a named
helper so both the level-`U` cup over `G/U` and the restricted level-`(H∩U)` cup
over `H/(H∩U)` can be reduced to their identity-pairing cores. -/
-- blueprint.tex profinite-cup:deflation-cup (cup:tate(i) functoriality split)
theorem profiniteLayerCup_eq_id_comp_map (C : Rep k G) (φ : A ⊗ B ⟶ C)
    (i m : ℤ) (hm : 1 ≤ m) (hq : 1 ≤ i + m) (V : OpenNormalSubgroup G)
    [NeZero m.toNat] [NeZero (i + m).toNat] :
    profiniteLayerCup A B C φ i m hm hq V =
      profiniteLayerCup A B (A ⊗ B) (𝟙 (A ⊗ B)) i m hm hq V ≫
        groupCohomology.map (MonoidHom.id (G ⧸ (V : Subgroup G)))
          (fixedRepMap (A ⊗ B) C φ (V : Subgroup G)) (i + m).toNat := by
  have : (V : Subgroup G).Normal := V.isNormal'
  rw [profiniteLayerCup_eq_map A B C φ i m hm hq V,
      profiniteLayerCup_eq_map A B (A ⊗ B) (𝟙 (A ⊗ B)) i m hm hq V,
      fixedRepMap_id, CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [Category.assoc]
  have hcast : ∀ {X Y : Rep k (G ⧸ (V : Subgroup G))} (ψ : X ⟶ Y) {j : ℤ}
      (h : i + m = j),
      (tateCohomologyFunctor (i + m)).map ψ ≫
          eqToHom (show (tateCohomologyFunctor (i + m)).obj Y
            = (tateCohomologyFunctor j).obj Y from by rw [h])
        = eqToHom (show (tateCohomologyFunctor (i + m)).obj X
            = (tateCohomologyFunctor j).obj X from by rw [h])
          ≫ (tateCohomologyFunctor j).map ψ := by
    intro X Y ψ j h; subst h; simp
  have hn : i + m = ((i + m).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  -- BUMP (Mathlib v4.36): the `rw` chain now closes the goal by its own terminal `rfl`
  -- (`groupCohomology.functor_map` lands the final spelling); the former explicit `rfl` is
  -- redundant.
  rw [reassoc_of% hcast (fixedRepMap (A ⊗ B) C φ (V : Subgroup G)) hn,
      TateCohomology.tateCohomologyFunctor_map_comp_isoGroupCohomology,
      groupCohomology.functor_map]

set_option backward.isDefEq.respectTransparency false in
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Ordinary-cohomology form of the res-side layer composite** (mirror of the
inflation twin `map_infTransCoeffIso_comp_inflationMap`, Basic.lean). For a
discrete `G`-module `M`, a subgroup `H ≤ G` and an open normal `U ⊴ G`, the
blueprint's restriction-to-the-finite-subgroup-layer composite

1. restriction `res^{G/U}_{K}` to the image subgroup `K = corLayerSubgroup H U`
   (coefficients `M^U`),
2. the group-relabeling transport `groupCohomology.map (corLayerEquiv H U)
   (tateLayerRelabelIso M H).hom` (identity on underlying vectors,
   identifying `Hⁿ(K, (M^U)|_K) ≅ Hⁿ(H/(H∩U), (M^U)|_{H/(H∩U)})`),
3. the coefficient inclusion `M^U ↪ M^{H∩U}` (`fixedInclRes`, as a
   `groupCohomology.map` along the identity group hom),

equals the finite-layer restriction `layerRes M H U n`. This is the ordinary
cohomology core through which `tateComposite_eq_isoGC_layerRes` bridges the Tate
composite obtained by unfolding `tateLayerRes` to `layerRes`. -/
-- blueprint.tex profinite-cohom:functor-limit (b/c) — res composite = layerRes
theorem res_relabel_fixedInclRes_eq_layerRes (M : Rep k G) (H : Subgroup G)
    (U : Subgroup G) [U.Normal] (n : ℕ) :
    TateCohomology.res (Rep.quotientToInvariants M U) (corLayerSubgroup H U) n
        ≫ groupCohomology.map (corLayerEquiv H U).toMonoidHom
            (tateLayerRelabelIso M H (U := U)).hom n
        ≫ groupCohomology.map (MonoidHom.id (H ⧸ U.subgroupOf H))
            (fixedInclRes (A := M) (H := H) (U := U)) n
      = layerRes M H U n := by
  rw [TateCohomology.res, ← groupCohomology.map_comp, ← groupCohomology.map_comp, layerRes]
  refine groupCohomology.map_congr ?_ ?_ n
  · ext x; rfl
  · ext x; rfl

set_option backward.isDefEq.respectTransparency false in
omit [TotallyDisconnectedSpace G] in
/-- **Res-side positive-factor/target bridge: `layerRes` as a Tate composite**
(`profinite-cup-8-2-3-1-1`; mirror of the landed inflation helper
`tateInf_layer_eq_inflationMap`, Basic.lean). For a discrete `G`-module `M`, a
subgroup `H ≤ G`, an open normal `U ⊴ G` and `n ≥ 1`, the res-side **Tate
composite** obtained by unfolding `tateLayerRes` at positive degree — the
subgroup Tate restriction `tateRes` to `K = corLayerSubgroup H U ⊆ G/U`, the
group-relabel iso `tateCohomologyIsoOfCompatiblePair (corLayerEquiv H U)
(tateLayerRelabelIso …)`, then the coefficient inclusion `fixedInclRes`
(`M^U ↪ M^{H∩U}`) through the Tate cohomology functor — equals the ordinary
finite-layer restriction `layerRes M H U n` sandwiched by the positive-degree
comparison isos `tateCohomologyIsoGroupCohomology` (`Ĥⁿ ≅ Hⁿ`, `n ≥ 1`).

The glue in `profinite-cup-8-2-3-1` substitutes it on the positive `B`-factor
(degree `m`) and on the target (degree `i + m`) of the finite-layer res–cup
square, exactly as the deflation twin substitutes `tateInf_layer_eq_inflationMap`.

Proof (mirror route): peel the comparison iso `Ĥⁿ ≅ Hⁿ` off each factor of the
Tate composite — `tateCohomologyFunctor_map_comp_isoGroupCohomology` on
`fixedInclRes`, `tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology`
on the relabel iso, and the `n ≥ 1` agreement `tateRes_comp_iso_hom` on the
subgroup Tate restriction — collapsing the Tate composite (post-composed with
`isoGC` at the target) to `isoGC` at the source followed by the ordinary
composite `res ≫ relabel ≫ fixedInclRes`, which is `layerRes`
(`res_relabel_fixedInclRes_eq_layerRes`). -/
-- blueprint.tex profinite-cup:pairing (cor:profinite-cup-pairing, res positive-factor bridge)
theorem tateComposite_eq_isoGC_layerRes (M : Rep k G) (H : Subgroup G)
    (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n]
    [Finite ↥(corLayerSubgroup H (U : Subgroup G))]
    [Finite (↥H ⧸ (U : Subgroup G).subgroupOf H)] :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    tateRes (Rep.quotientToInvariants M (U : Subgroup G)) (corLayerSubgroup H (U : Subgroup G))
        (n : ℤ)
        ≫ (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (U : Subgroup G))
              (tateLayerRelabelIso M H (U := (U : Subgroup G))) (n : ℤ)).hom
        ≫ (_root_.tateCohomologyFunctor (n : ℤ)).map
            (fixedInclRes (A := M) (H := H) (U := (U : Subgroup G)))
      = (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants M (U : Subgroup G)) n).hom
        ≫ layerRes M H (U : Subgroup G) n
        ≫ (tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants (Rep.res H.subtype M) ((U : Subgroup G).subgroupOf H))
                  n).inv := by
  -- Peel the comparison iso off the Tate composite, degree by degree.
  have : (U : Subgroup G).Normal := U.isNormal'
  have hmain :
      (tateRes (Rep.quotientToInvariants M (U : Subgroup G)) (corLayerSubgroup H (U : Subgroup G))
          (n : ℤ)
          ≫ (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (U : Subgroup G))
                (tateLayerRelabelIso M H (U := (U : Subgroup G))) (n : ℤ)).hom
          ≫ (_root_.tateCohomologyFunctor (n : ℤ)).map
              (fixedInclRes (A := M) (H := H) (U := (U : Subgroup G))))
        ≫ (tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants (Rep.res H.subtype M) ((U : Subgroup G).subgroupOf H))
                  n).hom
      = (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants M (U : Subgroup G)) n).hom
          ≫ layerRes M H (U : Subgroup G) n := by
    rw [Category.assoc, Category.assoc,
      tateCohomologyFunctor_map_comp_isoGroupCohomology
        (fixedInclRes (A := M) (H := H) (U := (U : Subgroup G))) n,
      groupCohomology.functor_map,
      reassoc_of% (tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology
        (corLayerEquiv H (U : Subgroup G))
        (tateLayerRelabelIso M H (U := (U : Subgroup G))) n),
      reassoc_of% (tateRes_comp_iso_hom (Rep.quotientToInvariants M (U : Subgroup G))
        (corLayerSubgroup H (U : Subgroup G)) n),
      res_relabel_fixedInclRes_eq_layerRes M H (U : Subgroup G) n]
  -- Cancel the comparison iso at the target.
  conv_rhs => rw [← Category.assoc]
  exact (Iso.eq_comp_inv _).mpr hmain

attribute [local implicit_reducible] Representation.tprod in
omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Res-side bottom-cup coefficient bridge (mirror of `tateCup_bottomBridge_B2`).**

Over the finite group `K = corLayerSubgroup H U ⊆ G ⧸ U` (which `corLayerEquiv H U`
relabels to `H ⧸ (H ∩ U)`), the engine's raw-tensor bottom `tensorCoeff` cup
(identity pairing, coefficients `Res_K (A^U)`, `Res_K (B^U)`) postcomposed with the
induced Tate map on the restricted level-`U` pairing
`(Rep.resFunctor K.subtype).map (tensorCoeff A B U)` coincides with the
`Res_K(tensorCoeff)`-pairing cup, exactly as `tateCup_bottomBridge_B2` does on the
deflation side (`CFT/ProfiniteCup/Basic.lean`).

This is the restriction analogue used after the `agreeRes_all` / `tateCup_res`
engine step (`CFT/Cup/FunctorialTate.lean`), which produces the level-`U`
`tensorCoeff` pairing restricted to `K` as `(Rep.resFunctor K.subtype).map
(tensorCoeff A B U)`, and before the `tateCup_compatiblePair` group-relabel step of
`profiniteLayerCup_layerRes_compat_id` (`profinite-cup-8-2-3-1`).

It is a direct application of `cup:tate`(i) coefficient functoriality
(`tateCup_comp_map`, i.e. `tateCup_isTateCup.functorial` with `fA = fB = 𝟙`),
following the `profiniteLayerCup_eq_map` / `tateCup_tensorCoeff_eq_id_map`
pattern; here the target coefficient map is the res-transport composite
`(Rep.resFunctor K.subtype).map (tensorCoeff A B U)`. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (res-side bottom-cup coeff bridge, B2 mirror)
theorem tateCup_res_bottomBridge
    (H : Subgroup G) (U : OpenNormalSubgroup G)
    [(U : Subgroup G).Normal]
    [Finite ↥(corLayerSubgroup H (U : Subgroup G))]
    (i m : ℤ) :
    tateCup (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
            (Rep.quotientToInvariants A (U : Subgroup G)))
          (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
            (Rep.quotientToInvariants B (U : Subgroup G)))
          (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
              (Rep.quotientToInvariants A (U : Subgroup G))
            ⊗ Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
              (Rep.quotientToInvariants B (U : Subgroup G)))
          (𝟙 _) i m
        ≫ (tateCohomologyFunctor (i + m)).map
            ((Rep.resFunctor (corLayerSubgroup H (U : Subgroup G)).subtype).map
              (tensorCoeff A B (U : Subgroup G)))
      = tateCup (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
            (Rep.quotientToInvariants A (U : Subgroup G)))
          (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
            (Rep.quotientToInvariants B (U : Subgroup G)))
          (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
            (Rep.quotientToInvariants (A ⊗ B : Rep k G) (U : Subgroup G)))
          ((Rep.resFunctor (corLayerSubgroup H (U : Subgroup G)).subtype).map
            (tensorCoeff A B (U : Subgroup G))) i m := by
  rw [tateCup_comp_map, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Res-side coefficient-compatibility for the identity-pairing res–cup square.**
The restriction analogue of the landed inflation helper
`cupCoeff_infTransCoeffIso_tensorCoeff_id` (`CFT/ProfiniteCup/Basic.lean`). With the
group iso `e := corLayerEquiv H U : H/(H∩U) ≃* K` (`K = corLayerSubgroup H U ⊆ G/U`),
the relabel coefficient isos `tateLayerRelabelIso …` (identity on underlying vectors),
and the level-`U` pairing `tensorCoeff A B U`, this is exactly the `hφ` hypothesis of
`groupCohomology.tateCup_compatiblePair` feeding the group-relabel step of the res–cup transport
core `profiniteLayerCup_layerRes_compat_id` (`profinite-cup-8-2-3-1`): cupping the relabel
coefficient isos and applying the `H/(H∩U)`-side (target) pairing
`res_{rqm}(tensorCoeff A B U)` agrees with restricting the `K`-side (source) pairing
`res_{K}(tensorCoeff A B U)` along `e` and applying the target relabel coeff iso
`tateLayerRelabelIso (A⊗B) H`.

As in the inflation twin, both sides are identity-on-vectors on pure tensors, because
`tateLayerRelabelIso` is `LinearEquiv.refl` on vectors, `Rep.res` is the identity on
carriers, and `tensorCoeff` is identity-on-vectors on pure tensors; the equality closes
by `Rep.hom_ext` + `TensorProduct.ext'` and `rfl`. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (res-relabel coeff compat, mirror of infl twin)
theorem cupCoeff_tateLayerRelabelIso_tensorCoeff_id
    (H : Subgroup G) (U : OpenNormalSubgroup G) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    groupCohomology.cupCoeff (corLayerEquiv H (U : Subgroup G)).toMonoidHom
        (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
            (Rep.quotientToInvariants A (U : Subgroup G)))
        (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
            (Rep.quotientToInvariants B (U : Subgroup G)))
        (Rep.res (restrictionQuotientMap H (U : Subgroup G))
            (Rep.quotientToInvariants A (U : Subgroup G)))
        (Rep.res (restrictionQuotientMap H (U : Subgroup G))
            (Rep.quotientToInvariants B (U : Subgroup G)))
        (tateLayerRelabelIso A H).hom
        (tateLayerRelabelIso B H).hom
      ≫ (Rep.resFunctor (restrictionQuotientMap H (U : Subgroup G))).map
          (tensorCoeff A B (U : Subgroup G))
    = (Rep.resFunctor (corLayerEquiv H (U : Subgroup G)).toMonoidHom).map
          ((Rep.resFunctor (corLayerSubgroup H (U : Subgroup G)).subtype).map
             (tensorCoeff A B (U : Subgroup G)))
        ≫ (tateLayerRelabelIso (A ⊗ B : Rep k G) H).hom := by
  have : (U : Subgroup G).Normal := U.isNormal'
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine TensorProduct.ext' fun a b => ?_
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Seam normalization for the res-side H-quotient (technique 1).**

The H-side finite quotient `↥H ⧸ (H ∩ U)` carries two *definitionally equal but
syntactically different* `Group`/`Fintype` instance packages:

* the **`restrictionONS`-derived** one, baked in by `profiniteLayerCup … (restrictionONS H U)`,
  where the quotient group is `QuotientGroup.Quotient.group ↑(restrictionONS H U).toOpenSubgroup`
  and the finite instance is `instFintypeQuotientOpenNormal (restrictionONS H U)`;
* the **`subgroupOf`-derived** one, produced by `layerRes B H (↑U.toOpenSubgroup)` /
  `tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants (Rep.res H.subtype B)
  ((↑U.toOpenSubgroup).subgroupOf H))`,
  where the quotient group is `QuotientGroup.Quotient.group ((↑U.toOpenSubgroup).subgroupOf H)`
  and the finite instance is `instFintypeQuotientSubgroupOf`.

These are propositionally equal because `restrictionONS_toSubgroup` is `rfl` and
`Subgroup.Normal` is a `Prop` (so the two quotient-group instances are defeq and
the two `Fintype`s are a `Subsingleton`), so the whole `groupCohomology` /
`tateCohomology` objects are defeq — but the two forms are *not*
syntactically identical, which blocks the whisker merge
`rw [← MonoidalCategory.whiskerLeft_comp_assoc]` in
`profiniteLayerCup_layerRes_compat_id` (the middle B-factor object
`cod (layerRes B)` is the `subgroupOf`-form while `dom (isoGC …).inv` is the
`restrictionONS`-form). These `rfl` object identities own the defeq once and are
usable as `simp only`/`rw` targets to normalize the `restrictionONS`-form to the
`subgroupOf`-form before the merge. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (res-side H-quotient instance seam)
theorem groupCohomology_restrictionONS_seam (M : Rep k G) (H : Subgroup G)
    (U : OpenNormalSubgroup G) (n : ℕ) :
    groupCohomology
        (Rep.quotientToInvariants (Rep.res H.subtype M)
          ((restrictionONS H U : OpenNormalSubgroup H) : Subgroup H)) n
      = groupCohomology
        (haveI : ((U : Subgroup G).subgroupOf H).Normal := (U.isNormal').subgroupOf H
         Rep.quotientToInvariants (Rep.res H.subtype M) ((U : Subgroup G).subgroupOf H)) n :=
  rfl

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Tate-cohomology form of the res-side H-quotient instance seam
(`groupCohomology_restrictionONS_seam`), for the negative/target degrees where
the cup lands in `tateCohomology` rather than ordinary
`groupCohomology`. Proven by the same `rfl` object congruence. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (res-side H-quotient instance seam)
theorem tateCohomology_restrictionONS_seam (M : Rep k G) (H : Subgroup G)
    [CompactSpace H] (U : OpenNormalSubgroup G) (n : ℤ) :
    tateCohomology
        (Rep.quotientToInvariants (Rep.res H.subtype M)
          ((restrictionONS H U : OpenNormalSubgroup H) : Subgroup H)) n
      = tateCohomology
        (haveI : ((U : Subgroup G).subgroupOf H).Normal := (U.isNormal').subgroupOf H
         Rep.quotientToInvariants (Rep.res H.subtype M) ((U : Subgroup G).subgroupOf H)) n :=
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Rep-level res-side H-quotient instance seam.** Companion of the
object-level seams `groupCohomology_restrictionONS_seam` /
`tateCohomology_restrictionONS_seam`, at the level of the coefficient
representation itself: for any `H`-representation `N`, `Rep.quotientToInvariants N` over the
`restrictionONS`-form quotient equals `Rep.quotientToInvariants N` over the `subgroupOf`-form
quotient (with the `Normal.subgroupOf` proof the `restrictionONS` package uses).

Unlike the object seams (which only rewrite standalone `groupCohomology` /
`tateCohomology` *objects*), this rewrites the `Rep.quotientToInvariants` argument *inside* the
comparison isomorphisms `tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants N …) n`
supplied by `profiniteLayerCup … (restrictionONS H U)`, which carry the
`restrictionONS`-derived `Group` instance on `↥H ⧸ (H∩U)`. Proven by `rfl`
(`restrictionONS_toSubgroup` is `rfl` and `Subgroup.Normal` is a `Prop`).
Stated over a general `N : Rep k ↥H` so it also covers the tensor target
`Rep.res H.subtype A ⊗ Rep.res H.subtype B`.

NOTE (`profinite-cup-8-2-3-1`, not yet a full finish): applying this to the goal
normalizes the cup/`isoGC` reps to `subgroupOf`-form and lets `hBsub2`/`hABsub`
substitute after the whisker merge — but it then desynchronizes the *negative*
factor's codomain `cod(f_A)` (the `eqToHom` target baked into the statement,
which stays `restrictionONS`-form and is unreachable by any current seam), so the
whisker merge `rw [← whiskerLeft_comp_assoc]` no longer fires. See the task
`notes:` for the full three-form tangle and the proposed `cod(f_A)` fix. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (rep-level res-side H-quotient seam)
theorem fixedRep_restrictionONS_rep_seam {H : Subgroup G} (N : Rep k ↥H)
    (U : OpenNormalSubgroup G) :
    Rep.quotientToInvariants N ((restrictionONS H U : OpenNormalSubgroup H) : Subgroup H)
      = (haveI : ((U : Subgroup G).subgroupOf H).Normal := (U.isNormal').subgroupOf H
         Rep.quotientToInvariants N ((U : Subgroup G).subgroupOf H)) :=
  rfl

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Base-object `Normal`-witness seam for the res–cup per-factor `▷` fold**
(`profinite-cup-8-2-3-1`, RUN-106 diagnosis). The residual obstruction of
`profiniteLayerCup_layerRes_compat_id` is a single `▷`-fold across two
syntactically-different spellings of the *same* whisker base
`(tateCohomologyFunctor n).obj (Rep.quotientToInvariants (Rep.res H.subtype M) ((↑U).subgroupOf
H))`:
the engine/`key`-route leg carries the `Subgroup.Normal.subgroupOf (U.isNormal')`
witness, the `hcp`-route leg the inferred priority-100 instance
`Subgroup.normal_subgroupOf`. Both are `((↑U).subgroupOf H).Normal` proofs, hence
proof-irrelevant-defeq, so this object identity is `rfl` **at default
transparency**.

MACHINE-CHECKED (RUN-106): the equality is `rfl`, BUT `simp only`/`rw`/`set`
/`generalize` on the goal's whisker base match ZERO occurrences — the defeq lives
*below* `instances`/`reducible` transparency (only `default`/`semireducible`
resolves it, via proof irrelevance descending into the `Normal` witness), so
every `kabstract`-based tactic is ruled out for the fold. This seam is therefore
NOT usable as a `rw`/`simp` target; its role is to supply the `eqToIso` leg of
the twin's `preIso` (`profiniteLayerCup_deflation_square_id`, Basic.lean ~:1572),
where the object equality is threaded structurally through `cancel_epi` rather
than matched. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (res–cup per-factor base Normal-witness seam)
theorem tateCohomologyFunctor_obj_base_normal_seam {H : Subgroup G} [CompactSpace ↥H]
    (M : Rep k ↥H) (U : OpenNormalSubgroup G) (n : ℤ) :
    (_root_.tateCohomologyFunctor n).obj
        (haveI : ((↑U.toOpenSubgroup : Subgroup G).subgroupOf H).Normal :=
           (U.isNormal').subgroupOf H
         Rep.quotientToInvariants M ((↑U.toOpenSubgroup : Subgroup G).subgroupOf H))
      = (_root_.tateCohomologyFunctor n).obj
          (Rep.quotientToInvariants M ((↑U.toOpenSubgroup : Subgroup G).subgroupOf H)) :=
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Coercion-diamond normalization for the res–cup per-factor `eqToHom` casts**
(`profinite-cup-8-2-3-1-7-1`). An `OpenNormalSubgroup G` reaches `Subgroup G` by
two definitionally-equal-but-syntactically-different coercion routes:

* directly, via `Coe (OpenNormalSubgroup G) (Subgroup G)`
  (`Mathlib/Topology/Algebra/OpenSubgroup.lean:409`, `H ↦ H.toOpenSubgroup.toSubgroup`),
  written `(U : Subgroup G)` — this is the form baked into `fixedInclRes`'s codomain
  (`RestrictionLimit.lean:88`, `(U : Subgroup G).subgroupOf H`); and
* via the intermediate `OpenSubgroup G`, using `OpenSubgroup.hasCoeSubgroup`
  (`OpenSubgroup.lean:64`, `toSubgroup`), written `(↑U.toOpenSubgroup : Subgroup G)`
  — this is the form the level-`(H∩U)` cup input carries
  (`layerRes B H (↑U.toOpenSubgroup)`).

Both routes reduce to `U.toOpenSubgroup.toSubgroup`, so the plain coercion identity is
`rfl`; but the `eqToHom_refl` unifier at instances transparency does not cross the
diamond, so the per-factor casts of `profiniteLayerCup_layerRes_compat_id` do not
clear until the two `subgroupOf` endpoints are presented in one syntactic form.
This `@[simp]` rewrite collapses the `OpenSubgroup`-route form to the direct form
(`fixedInclRes`'s codomain form), after which the per-factor `eqToHom` proof
endpoints coincide and `simp only [eqToHom_refl]` fires. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (res–cup per-factor coercion-diamond seam)
@[simp] theorem openNormalSubgroup_toOpenSubgroup_subgroupOf
    (U : OpenNormalSubgroup G) (H : Subgroup G) :
    ((U.toOpenSubgroup : Subgroup G)).subgroupOf H = (U : Subgroup G).subgroupOf H :=
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Plain (`subgroupOf`-free) form of `openNormalSubgroup_toOpenSubgroup_subgroupOf`:
the two coercion routes `OpenNormalSubgroup G → Subgroup G` agree on the nose. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (res–cup per-factor coercion-diamond seam)
theorem openNormalSubgroup_toOpenSubgroup_coe (U : OpenNormalSubgroup G) :
    (U.toOpenSubgroup : Subgroup G) = (U : Subgroup G) :=
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`restrictionONS`-form tensor-coefficient seam** (companion of
`fixedRep_restrictionONS_rep_seam`, `profinite-cup-8-2-3-1-4`). The identity-pairing
coefficient map `tensorCoeff (Rep.res H.subtype A) (Rep.res H.subtype B) _` produced by
`profiniteLayerCup … (restrictionONS H U)` carries the `restrictionONS`-form H-quotient
subgroup on its (dependent) subgroup argument; this `rfl` seam rewrites it to the
`subgroupOf`-form (with the `restrictionONS`-package `Normal` witness), so that after
`fixedRep_restrictionONS_rep_seam` normalizes the cup's coefficient *objects* the cup's
coefficient *morphism* `tensorCoeff` no longer strands a `subgroupOf`-objects /
`restrictionONS`-coefficient HYBRID (which blocks the tensor merge in
`profiniteLayerCup_layerRes_compat_id`). -/
-- blueprint.tex prop:profinite-cup-compat (iii) (res-side tensorCoeff instance seam)
theorem tensorCoeff_restrictionONS_seam (A B : Rep k G) {H : Subgroup G}
    (U : OpenNormalSubgroup G) :
    tensorCoeff (Rep.res H.subtype A) (Rep.res H.subtype B)
        ((restrictionONS H U : OpenNormalSubgroup H) : Subgroup H)
      = (haveI : ((U : Subgroup G).subgroupOf H).Normal := (U.isNormal').subgroupOf H
         tensorCoeff (Rep.res H.subtype A) (Rep.res H.subtype B)
           ((U : Subgroup G).subgroupOf H)) :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Unit-level `restrictionONS`-form Tate cup seam** (`profinite-cup-8-2-3-1`).
The identity-pairing Tate cup morphism produced by
`profiniteLayerCup … (restrictionONS H U)` is rewritten in one step from its
`restrictionONS`-derived quotient-instance form to the `subgroupOf`-form (inputs,
coefficient map, AND target all rewritten *jointly*). Proven by `rfl`.

Unlike the piecewise `fixedRep_restrictionONS_rep_seam` /
`tensorCoeff_restrictionONS_seam` (which cannot rewrite the cup *target* /
coefficient *codomain* on their own — the target rep sits in a dependent position
shared with the coefficient morphism, so a per-object rewrite yields "motive is not
type correct"), this seam abstracts the WHOLE `tateCup` morphism, whose type
`X i ⟶ Y (i+m)` is fixed, so the rewrite motive is type-correct. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (res-side unit-level Tate cup seam)
theorem tateCup_restrictionONS_seam (A B : Rep k G) {H : Subgroup G} [CompactSpace H]
    (U : OpenNormalSubgroup G) (i m : ℤ) :
    tateCup (Rep.quotientToInvariants (Rep.res H.subtype A)
              ((restrictionONS H U : OpenNormalSubgroup H) : Subgroup H))
            (Rep.quotientToInvariants (Rep.res H.subtype B)
              ((restrictionONS H U : OpenNormalSubgroup H) : Subgroup H))
            (Rep.quotientToInvariants (Rep.res H.subtype A ⊗ Rep.res H.subtype B)
              ((restrictionONS H U : OpenNormalSubgroup H) : Subgroup H))
            (tensorCoeff (Rep.res H.subtype A) (Rep.res H.subtype B)
              ((restrictionONS H U : OpenNormalSubgroup H) : Subgroup H)) i m
      = (haveI : ((U : Subgroup G).subgroupOf H).Normal := (U.isNormal').subgroupOf H
         tateCup (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H))
                 (Rep.quotientToInvariants (Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H))
                 (Rep.quotientToInvariants (Rep.res H.subtype A ⊗ Rep.res H.subtype B)
                   ((U : Subgroup G).subgroupOf H))
                 (tensorCoeff (Rep.res H.subtype A) (Rep.res H.subtype B)
                   ((U : Subgroup G).subgroupOf H)) i m) :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Unit-level `restrictionONS`-form `isoGC` seam** (`profinite-cup-8-2-3-1`).
Companion to `tateCup_restrictionONS_seam`: rewrites the WHOLE comparison
isomorphism `tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants N …) n` (a term of type
`Ĥⁿ ≅ Hⁿ`, hence including BOTH endpoint objects and `.hom`/`.inv`) from its
`restrictionONS`-derived quotient-instance form to the `subgroupOf`-form in one
`rfl` step. Abstracting the whole `Iso` (rather than its endpoint objects
piecewise) makes the rewrite motive type-correct, dodging the "motive is not type
correct" failure that per-object seams hit inside an iso. Stated over a general
`N : Rep k ↥H` so it covers the negative/positive/target factors and the cup
output tail. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (res-side unit-level isoGC seam)
theorem tateCohomologyIsoGroupCohomology_restrictionONS_seam {H : Subgroup G}
    [CompactSpace H] (N : Rep k ↥H) (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] :
    tateCohomologyIsoGroupCohomology
        (Rep.quotientToInvariants N ((restrictionONS H U : OpenNormalSubgroup H) : Subgroup H)) n
      = (haveI : ((U : Subgroup G).subgroupOf H).Normal := (U.isNormal').subgroupOf H
         tateCohomologyIsoGroupCohomology
             (Rep.quotientToInvariants N ((U : Subgroup G).subgroupOf H)) n) :=
  rfl

/-!
### The `subgroupOf`-vs-`restrictionONS` quotient-instance "diamond" is already collapsed

The premise driving `profinite-cup-8-2-3-1-6` was that the `subgroupOf`-form and
`restrictionONS`-form of the `H ∩ U` quotient carry *non-defeq* derived
`Group`/`Fintype`/`Normal` instances, producing an unrewritable `eqToHom` sitting
inside a type. **This is machine-refuted below.** With no pinning `haveI` in scope
(so type-class synthesis picks each side's instances independently), the two forms
are fully definitionally equal — `rfl` closes every object identity, and every
comparison `eqToHom` between them is definitionally the identity morphism.

The unification is already in place at the source: the TC-default
`instFintypeQuotSubgroupOf` (`TateCorestrictionLimit.lean`) is *by construction*
`instFintypeQuotientOpenNormal (restrictionONS H U)`, and the two `Normal`
instances coincide as the single term `U.isNormal'.comap H.subtype`
(`Subgroup.normal_subgroupOf` with the ambient `OpenNormalSubgroup`-derived
`(↑U).Normal := U.isNormal'` unfolds to `U.isNormal'.comap H.subtype`, which is
exactly `(restrictionONS H U).isNormal' = (U.isNormal').subgroupOf H`). Hence
**no source refactor of `layerRes`/`fixedInclRes`/… is required** to "collapse"
the diamond — there is nothing to collapse. Any residual `eqToHom` in
`profiniteLayerCup_layerRes_compat_id` is `eqToHom rfl`-level and is cleared by
`eqToHom_refl`/defeq (`rfl`, `Subsingleton.elim`), not by an instance rewrite;
the genuine remaining work there is the cup-product compatibility engineering, not
any quotient-instance coherence. See `profinite-cup-8-2-3-1-6` `notes:` for the
full refutation record. -/

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Unpinned res-side object seam** (`profinite-cup-8-2-3-1-6`, refutation
artifact). The `restrictionONS`-form and `subgroupOf`-form `groupCohomology`
objects are definitionally equal *with type-class synthesis choosing each side's
quotient `Group`/`Fintype`/`Normal` instances independently* — i.e. without the
`haveI` pin that `groupCohomology_restrictionONS_seam` carries. Machine-checked
`rfl`: the two derived instance packages are already the same terms, so there is
no instance diamond. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (res-side quotient instances are coherent)
theorem groupCohomology_restrictionONS_seam_unpinned (M : Rep k G) (H : Subgroup G)
    (U : OpenNormalSubgroup G) (n : ℕ) :
    groupCohomology
        (Rep.quotientToInvariants (Rep.res H.subtype M)
          ((restrictionONS H U : OpenNormalSubgroup H) : Subgroup H)) n
      = groupCohomology
        (Rep.quotientToInvariants (Rep.res H.subtype M) ((U : Subgroup G).subgroupOf H)) n :=
  rfl

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Unpinned Tate-cohomology res-side object seam** (`profinite-cup-8-2-3-1-6`,
refutation artifact). Tate-degree companion of
`groupCohomology_restrictionONS_seam_unpinned`: with TC choosing each side's
instances (including the finite-quotient `Fintype`) independently, the two forms
are defeq. Machine-checked `rfl`. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (res-side quotient instances are coherent)
theorem tateCohomology_restrictionONS_seam_unpinned (M : Rep k G) (H : Subgroup G)
    [CompactSpace H] (U : OpenNormalSubgroup G) (n : ℤ) :
    tateCohomology
        (Rep.quotientToInvariants (Rep.res H.subtype M)
          ((restrictionONS H U : OpenNormalSubgroup H) : Subgroup H)) n
      = tateCohomology
        (Rep.quotientToInvariants (Rep.res H.subtype M) ((U : Subgroup G).subgroupOf H)) n :=
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **The res-side comparison `eqToHom` is the identity** (`profinite-cup-8-2-3-1-6`,
refutation artifact). Since the two `groupCohomology` objects are defeq
(`groupCohomology_restrictionONS_seam_unpinned`), proof irrelevance makes any
`eqToHom` between them definitionally `𝟙`. This is the exact fact that clears the
supposed "diamond" `eqToHom`s in `profiniteLayerCup_layerRes_compat_id`: they are
`eqToHom rfl`-level and vanish under `eqToHom_refl`/`rfl`, no instance rewrite
needed. Machine-checked `rfl`. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (res-side comparison cast is trivial)
theorem eqToHom_groupCohomology_restrictionONS_seam_eq_id (M : Rep k G) (H : Subgroup G)
    (U : OpenNormalSubgroup G) (n : ℕ)
    (h : groupCohomology
        (Rep.quotientToInvariants (Rep.res H.subtype M)
          ((restrictionONS H U : OpenNormalSubgroup H) : Subgroup H)) n
      = groupCohomology
        (Rep.quotientToInvariants (Rep.res H.subtype M) ((U : Subgroup G).subgroupOf H)) n) :
    eqToHom h = 𝟙 _ :=
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Coefficient-inclusion naturality of `tensorCoeff`** (res-side coefficient
fold for `profinite-cup-8-2-3-1`). The canonical coefficient map `tensorCoeff`
commutes with the finite-layer coefficient inclusion `fixedInclRes`
(`A^U ↪ A^{H∩U}`): cupping the two per-factor inclusions and then applying the
`H/(H∩U)`-level `tensorCoeff` equals applying the `G/U`-level `tensorCoeff`
(restricted along `restrictionQuotientMap H U`) and then the coefficient
inclusion on the tensor `A ⊗ B`.

Both sides are the tensor of the underlying `A^U ↪ A`, `B^U ↪ B` inclusions on
pure tensors (`tensorCoeff`/`fixedInclRes` are inclusion-on-vectors, and
`Rep.res φ` is monoidal by defeq, so `res φ (X ⊗ Y) = res φ X ⊗ res φ Y`), so the
equality closes by `Rep.hom_ext` + `TensorProduct.ext'` and `rfl`.

This is the exact naturality fact that, via source-side cup functoriality
`groupCohomology.tateCup_map_comp` (`CFT/Cup/TransportApi.lean`), pushes the two
per-factor `(tateCohomologyFunctor _).map fixedInclRes` maps of the negative and
positive tensor factors into the LHS cup's coefficient, converting its input reps
from `Rep.quotientToInvariants (Rep.res H.subtype A) (H∩U)` (= `cod fixedInclRes`) to
`Rep.res (restrictionQuotientMap H U) (Rep.quotientToInvariants A U)` (= `dom fixedInclRes`), so
that `groupCohomology.tateCup_compatiblePair` (whose `hφ` is
`cupCoeff_tateLayerRelabelIso_tensorCoeff_id`) can then fire. See the parent task
`notes:` (RUN 14) for the restructure route this feeds. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (res-side tensorCoeff/fixedInclRes naturality)
theorem tensorCoeff_fixedInclRes_naturality (H : Subgroup G)
    (U : OpenNormalSubgroup G) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    MonoidalCategory.tensorHom
        (fixedInclRes (A := A) (H := H) (U := (U : Subgroup G)))
        (fixedInclRes (A := B) (H := H) (U := (U : Subgroup G)))
      ≫ tensorCoeff (Rep.res H.subtype A) (Rep.res H.subtype B)
          ((U : Subgroup G).subgroupOf H)
    = (Rep.resFunctor (restrictionQuotientMap H (U : Subgroup G))).map
          (tensorCoeff A B (U : Subgroup G))
        ≫ fixedInclRes (A := A ⊗ B) (H := H) (U := (U : Subgroup G)) := by
  have : (U : Subgroup G).Normal := U.isNormal'
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine TensorProduct.ext' fun a b => ?_
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Fintype-instance `eqToHom` fold for `tateCohomologyFunctor.map`**
(res-side coefficient fold for `profinite-cup-8-2-3-1`). `tateCohomologyFunctor`
depends on the ambient `Fintype G'` instance (through the norm map); for two
`Subsingleton`-equal instances `ft2 ft1` the functor `.map g` at `ft2` post-composed
with the object-level `eqToHom` cast `ft2 → ft1` equals the domain cast followed by
`.map g` at `ft1`. Proof: `Subsingleton.elim` collapses the two `Fintype`
instances, then the `eqToHom`s are identities. Categorical companion of
`tateCohomologyIsoGroupCohomology_fintype_hom_transport`
(`DeflationCupProjectionGenuineDecoupledBase.lean`) — used to slide the negative /
positive factor's statement `eqToHom` off `(tateCohomologyFunctor _).map fixedInclRes`.

CAVEAT (RUN 20, machine-checked): this fold handles ONLY the `Fintype` difference.
In `profiniteLayerCup_layerRes_compat_id` the statement `eqToHom` additionally
crosses the `subgroupOf` vs `↑(restrictionONS H U).toOpenSubgroup` subgroup-coercion
diamond, so applying this lemma there produces a type-incorrect term (it forces one
coercion form onto the adjacent cup input). The lemma is correct and reusable once
the coercion is normalized to a single form; on its own it does not resolve that
diamond — see the checkpoint comment in `profiniteLayerCup_layerRes_compat_id`. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (Fintype-cast fold on tateCohomologyFunctor.map)
theorem tateCohomologyFunctor_map_fintype_eqToHom {G' : Type u} [Group G']
    (ft1 ft2 : Fintype G') {X Y : Rep k G'} (g : X ⟶ Y) (i : ℤ)
    (hX : (@_root_.tateCohomologyFunctor k G' _ _ ft2 i).obj X
        = (@_root_.tateCohomologyFunctor k G' _ _ ft1 i).obj X)
    (hY : (@_root_.tateCohomologyFunctor k G' _ _ ft2 i).obj Y
        = (@_root_.tateCohomologyFunctor k G' _ _ ft1 i).obj Y) :
    (@_root_.tateCohomologyFunctor k G' _ _ ft2 i).map g ≫ eqToHom hY
      = eqToHom hX ≫ (@_root_.tateCohomologyFunctor k G' _ _ ft1 i).map g := by
  cases Subsingleton.elim ft1 ft2
  simp

-- The statement's named `haveI` instance binder is unused by name; renaming it changes the
-- `port-source` signature (rule 5, textual sigdiff), so the linter is silenced here.
set_option linter.unusedVariables false in
omit [TotallyDisconnectedSpace G] in
/-- **`restrictionONS`-form res-side positive-factor/target bridge**
(`profinite-cup-8-2-3-1-5`). The `restrictionONS`-instance avatar of
`tateComposite_eq_isoGC_layerRes`, pinning the trailing comparison iso
`tateCohomologyIsoGroupCohomology (…)` to the **`restrictionONS`-derived**
quotient-group instance on `↥H ⧸ (H ∩ U)` — `Rep.quotientToInvariants (Rep.res H.subtype M)` over
`((restrictionONS H U : OpenNormalSubgroup H) : Subgroup H)` with the
`restrictionONS`-package `Normal` witness `(restrictionONS H U).isNormal'`
(`= (U.isNormal').subgroupOf H`) and `Fintype`
`instFintypeQuotientOpenNormal (restrictionONS H U)` in scope — exactly the
instance package `profiniteLayerCup … (restrictionONS H U)` bakes into the goal of
the res–cup core `profiniteLayerCup_layerRes_compat_id` (`profinite-cup-8-2-3-1`).

WHY THIS FORM (machine-checked, RUN 10–11 of the parent). The `subgroupOf`-form
bridge `tateComposite_eq_isoGC_layerRes` carries a `subgroupOf`-derived isoGC, so
`rw [reassoc_of% hBsub2]` on the goal's `restrictionONS`-form B-factor fails with a
pattern-not-found, and coercing the whole bridge across the two instances
(`:= tateComposite_eq_isoGC_layerRes …`) explodes at `whnf` even at 1.2M heartbeats.
A *naive* pinned variant does not even elaborate: its LHS `Tate` composite lands in
the `subgroupOf`-form tate object (baked into `fixedInclRes`'s codomain) while the
RHS `isoGC.inv` lands in the `restrictionONS`-form; the elaborator's implicit
`isDefEq` on the whole `tateCohomology`/`tateComplex` object fails as a type
mismatch (the same heavy defeq the coercion explodes on). The fix carries that
heavy object identity as an **explicit** `eqToHom` seam
(`tateCohomology_restrictionONS_seam`, itself a `rfl`): the `subgroupOf`-form `Tate`
composite *post-composed with the seam to the `restrictionONS`-form tate object*
equals `isoGC(M^U).hom ≫ layerRes ≫ isoGC(restrictionONS).inv`. Now both sides land
in the `restrictionONS`-form and the only implicit defeq required is on the
`groupCohomology` side (no `Fintype` data, cheap). The parent derives its
`hBsub2`/`hABsub` from this and `rw`s them syntactically against the goal. -/
-- blueprint.tex profinite-cup:pairing (cor:profinite-cup-pairing, restrictionONS-form res bridge)
theorem tateComposite_eq_isoGC_layerRes_restrictionONS (M : Rep k G) (H : Subgroup G)
    [CompactSpace H] (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n]
    [Finite ↥(corLayerSubgroup H (U : Subgroup G))] :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI iN : ((restrictionONS H U : OpenNormalSubgroup H) : Subgroup H).Normal :=
      (restrictionONS H U).isNormal'
    (tateRes (Rep.quotientToInvariants M (U : Subgroup G)) (corLayerSubgroup H (U : Subgroup G))
        (n : ℤ)
        ≫ (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (U : Subgroup G))
              (tateLayerRelabelIso M H (U := (U : Subgroup G))) (n : ℤ)).hom
        ≫ (_root_.tateCohomologyFunctor (n : ℤ)).map
            (fixedInclRes (A := M) (H := H) (U := (U : Subgroup G))))
        ≫ (eqToHom (tateCohomology_restrictionONS_seam M H U (n : ℤ)).symm :
            tateCohomology
                (Rep.quotientToInvariants (Rep.res H.subtype M) ((U : Subgroup G).subgroupOf H))
                    (n : ℤ)
              ⟶ tateCohomology
                (Rep.quotientToInvariants (Rep.res H.subtype M)
                  ((restrictionONS H U : OpenNormalSubgroup H) : Subgroup H)) (n : ℤ))
      = (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants M (U : Subgroup G)) n).hom
        ≫ layerRes M H (U : Subgroup G) n
        ≫ (tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants (Rep.res H.subtype M)
                ((restrictionONS H U : OpenNormalSubgroup H) : Subgroup H)) n).inv := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have iN : ((restrictionONS H U : OpenNormalSubgroup H) : Subgroup H).Normal :=
    (restrictionONS H U).isNormal'
  rw [tateComposite_eq_isoGC_layerRes M H U n, Category.assoc, Category.assoc]
  refine congrArg _ (congrArg _ ?_)
  -- `(isoGC subgroupOf).inv ≫ eqToHom (seam) = (isoGC restrictionONS).inv`.
  -- Both `isoGC.inv` are defeq (matched `Fintype`, `rfl` subgroup, `Prop` Normal),
  -- the `eqToHom` seam is defeq to `𝟙`; close by `rfl` with explicit expected type.
  rfl

set_option backward.isDefEq.respectTransparency false in
-- The statement's named `haveI` instance binder is unused by name; renaming it changes the
-- `port-source` signature (rule 5, textual sigdiff), so the linter is silenced here.
set_option linter.unusedVariables false in
omit [TotallyDisconnectedSpace G] in
/-- **Res-side coefficient-inclusion fold for the identity-pairing cup**
(`profinite-cup-8-2-3-1`). Folds the two per-factor `fixedInclRes` coefficient
inclusions of the negative/positive tensor slots into the `H/(H∩U)`-level cup:
cupping the two `(tateCohomologyFunctor _).map fixedInclRes` maps and then the
`subgroupOf`-level identity-pairing `tensorCoeff (res A)(res B)` cup equals the
`restrictionQuotientMap`-restricted cup with `resFunctor(rqm).map tensorCoeff`
pairing, post-composed with the target inclusion `fixedInclRes_{A⊗B}`.

This is `tateCup_map_comp` (source functoriality) + `tensorCoeff_fixedInclRes_naturality`
(coefficient naturality) + `tateCup_comp_map` (target functoriality). Stated over
fresh binders so the rewrites are well-typed (no goal-side `eqToHom` instance
diamond); it is the exact bridge that converts the `profiniteLayerCup_layerRes_compat_id`
goal's LHS `H/(H∩U)`-cup coefficient into the `resFunctor(rqm).map tensorCoeff`
form required by `cupCoeff_tateLayerRelabelIso_tensorCoeff_id` / `tateCup_compatiblePair`. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (res-side fixedInclRes coefficient fold)
theorem resCup_fixedInclRes_fold (H : Subgroup G) [CompactSpace H]
    (U : OpenNormalSubgroup G) (i m : ℤ) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI hN2 : ((U : Subgroup G).subgroupOf H).Normal := (U.isNormal').subgroupOf H
    MonoidalCategory.tensorHom
        ((_root_.tateCohomologyFunctor i).map
          (fixedInclRes (A := A) (H := H) (U := (U : Subgroup G))))
        ((_root_.tateCohomologyFunctor m).map
          (fixedInclRes (A := B) (H := H) (U := (U : Subgroup G))))
      ≫ tateCup (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H))
          (Rep.quotientToInvariants (Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H))
          (Rep.quotientToInvariants (Rep.res H.subtype A ⊗ Rep.res H.subtype B)
              ((U : Subgroup G).subgroupOf H))
          (tensorCoeff (Rep.res H.subtype A) (Rep.res H.subtype B)
            ((U : Subgroup G).subgroupOf H)) i m
    = tateCup
        (Rep.res (restrictionQuotientMap H (U : Subgroup G))
        (Rep.quotientToInvariants A (U : Subgroup G)))
          (Rep.res (restrictionQuotientMap H (U : Subgroup G))
              (Rep.quotientToInvariants B (U : Subgroup G)))
          (Rep.res (restrictionQuotientMap H (U : Subgroup G))
            (Rep.quotientToInvariants (A ⊗ B : Rep k G) (U : Subgroup G)))
          ((Rep.resFunctor (restrictionQuotientMap H (U : Subgroup G))).map
            (tensorCoeff A B (U : Subgroup G))) i m
        ≫ (_root_.tateCohomologyFunctor (i + m)).map
            (fixedInclRes (A := (A ⊗ B : Rep k G)) (H := H) (U := (U : Subgroup G))) := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have hN2 : ((U : Subgroup G).subgroupOf H).Normal := (U.isNormal').subgroupOf H
  rw [tateCup_map_comp, tensorCoeff_fixedInclRes_naturality]
  exact (tateCup_comp_map _ _ _ _ _ _ i m).symm

omit [TotallyDisconnectedSpace G] in
/-- **`restrictionONS`-form res-side coefficient-inclusion fold**
(`profinite-cup-8-2-3-1`, RUN 42 no-seam route). Same statement as
`resCup_fixedInclRes_fold` but with the `H`-quotient factors written in the
`restrictionONS`-form `(restrictionONS H U : Subgroup H)` that the
`profiniteLayerCup_layerRes_compat_id` goal carries (from
`profiniteLayerCup … (restrictionONS H U)`), so the fold `rw`s fire against the
goal's cup WITHOUT any `restrictionONS`→`subgroupOf` seam (the seam route was
retired in RUN 41 as it renders the goal instances-transparency-inconsistent).
Proved from the `subgroupOf`-form version by `rfl`-level defeq
(`restrictionONS_toSubgroup`). -/
-- blueprint.tex prop:profinite-cup-compat (iii) (restrictionONS-form fixedInclRes fold)
theorem resCup_fixedInclRes_fold_restrictionONS (H : Subgroup G) [CompactSpace H]
    (U : OpenNormalSubgroup G) (i m : ℤ) :
    MonoidalCategory.tensorHom
        ((_root_.tateCohomologyFunctor i).map
          (fixedInclRes (A := A) (H := H) (U := (U : Subgroup G))))
        ((_root_.tateCohomologyFunctor m).map
          (fixedInclRes (A := B) (H := H) (U := (U : Subgroup G))))
      ≫ tateCup (Rep.quotientToInvariants (Rep.res H.subtype A)
            ((restrictionONS H U : OpenNormalSubgroup H) : Subgroup H))
          (Rep.quotientToInvariants (Rep.res H.subtype B)
            ((restrictionONS H U : OpenNormalSubgroup H) : Subgroup H))
          (Rep.quotientToInvariants (Rep.res H.subtype A ⊗ Rep.res H.subtype B)
            ((restrictionONS H U : OpenNormalSubgroup H) : Subgroup H))
          (tensorCoeff (Rep.res H.subtype A) (Rep.res H.subtype B)
            ((restrictionONS H U : OpenNormalSubgroup H) : Subgroup H)) i m
    = tateCup
        (Rep.res (restrictionQuotientMap H (U : Subgroup G))
        (Rep.quotientToInvariants A (U : Subgroup G)))
          (Rep.res (restrictionQuotientMap H (U : Subgroup G))
              (Rep.quotientToInvariants B (U : Subgroup G)))
          (Rep.res (restrictionQuotientMap H (U : Subgroup G))
            (Rep.quotientToInvariants (A ⊗ B : Rep k G) (U : Subgroup G)))
          ((Rep.resFunctor (restrictionQuotientMap H (U : Subgroup G))).map
            (tensorCoeff A B (U : Subgroup G))) i m
        ≫ (_root_.tateCohomologyFunctor (i + m)).map
            (fixedInclRes (A := (A ⊗ B : Rep k G)) (H := H) (U := (U : Subgroup G))) :=
  resCup_fixedInclRes_fold A B H U i m

/-- **res∘res⁻¹ cancellation iso** (`profinite-cup-8-2-3-1`, `φ'` leg of the
A-factor `fixedInclRes`-commute). For a group iso `e : H₁ ≃* H₂` and a
`k`-representation `M` of `H₁`, pulling `M` back along `e.symm` and then along `e`
recovers `M`, by the identity on underlying vectors. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (res∘res⁻¹ relabel cancellation)
noncomputable def resResSymmIso {H₁ H₂ : Type u} [Group H₁] [Group H₂] (e : H₁ ≃* H₂)
    (M : Rep k H₁) :
    Rep.res e.toMonoidHom (Rep.res e.symm.toMonoidHom M) ≅ M :=
  Rep.mkIso <| Representation.Equiv.mk (LinearEquiv.refl k M.V) <| by
    intro g
    ext x
    change M.ρ (e.symm (e g)) x = M.ρ g x
    rw [MulEquiv.symm_apply_apply]

/-- **K-side coefficient inclusion** `A^U ↪ A^{H∩U}` transported along
`corLayerEquiv.symm` (`profinite-cup-8-2-3-1`, the `g` leg of the A-factor
`fixedInclRes`-commute). Underlying map is the same `Submodule.inclusion
invariants_le_res` as `fixedInclRes`, but as a morphism of `K`-representations
(`K = corLayerSubgroup H U`), landing in `A^{H∩U}` pulled back along `e.symm`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (K-side coefficient inclusion `A^U ↪ A^{H∩U}`)
noncomputable def resLayerCoeffK (H : Subgroup G) (U : OpenNormalSubgroup G) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
        (Rep.quotientToInvariants A (U : Subgroup G)) ⟶
      Rep.res (corLayerEquiv H (U : Subgroup G)).symm.toMonoidHom
        (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H)) := by
  haveI : (U : Subgroup G).Normal := U.isNormal'
  refine Rep.ofHom ⟨Submodule.inclusion invariants_le_res, fun q => ?_⟩
  ext y
  obtain ⟨h, rfl⟩ := (corLayerEquiv H (U : Subgroup G)).surjective q
  refine QuotientGroup.induction_on h (fun h₀ => ?_)
  simp only [LinearMap.comp_apply, MonoidHom.coe_comp, Function.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, Subgroup.coe_subtype,
    corLayerEquiv_coe, restrictionQuotientMap]
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`resResSymmIso` cancels a pulled-back morphism** (API of `resResSymmIso`, the point at which
its consumers rewrite instead of unfolding it): for `f : X ⟶ Res_{e.symm} M`, the composite
`Res_e f ≫ (resResSymmIso e M).hom` has the underlying linear map of `f`. Stated at the morphism
level, because the compatibility squares that consume it live on `(Rep.resFunctor e).obj _`
carriers where the element form does not match. -/
theorem resResSymmIso_resFunctor_map_comp_hom_toLinearMap {H₁ H₂ : Type u} [Group H₁]
    [Group H₂] (e : H₁ ≃* H₂) (M : Rep k H₁) {X : Rep k H₂}
    (f : X ⟶ Rep.res e.symm.toMonoidHom M) :
    ((Rep.resFunctor e.toMonoidHom).map f ≫ (resResSymmIso e M).hom).hom.toLinearMap =
      f.hom.toLinearMap := by
  rw [resResSymmIso]; rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The underlying linear map of `resLayerCoeffK` is the inclusion `A^U ↪ A^{H∩U}` (API of
`resLayerCoeffK`). -/
theorem resLayerCoeffK_hom_toLinearMap (H : Subgroup G) (U : OpenNormalSubgroup G) :
    (resLayerCoeffK A H U).hom.toLinearMap = Submodule.inclusion invariants_le_res := by
  rw [resLayerCoeffK]; rfl

set_option backward.isDefEq.respectTransparency false in
-- The statement's named `haveI` instance binder is unused by name; renaming it changes the
-- `port-source` signature (rule 5, textual sigdiff), so the linter is silenced here.
set_option linter.unusedVariables false in
omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **A-factor `fixedInclRes`-commute** (`profinite-cup-8-2-3-1`). Commutes the
coefficient inclusion `fixedInclRes` leftward across the group-relabel iso
`tateCohomologyIsoOfCompatiblePair (corLayerEquiv H U) (tateLayerRelabelIso A H)`
via coefficient-leg naturality (`tateCohomologyIsoOfCompatiblePair_naturality`),
rewriting the negative-factor tail of `tateLayerRes` so that its relabel iso
becomes `tateCohomologyIsoOfCompatiblePair _ (resResSymmIso ..)` — the shape that
cancels against the `.inv` produced by `tateCup_compatiblePair` in the transport
core. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (A-factor fixedInclRes commute across relabel)
theorem tateLayerRelabel_fixedInclRes_commute (H : Subgroup G) [CompactSpace H]
    (U : OpenNormalSubgroup G)
    [hHfin : Finite (H ⧸ (U : Subgroup G).subgroupOf H)]
    [hKfin : Finite ↑(corLayerSubgroup H (U : Subgroup G))] (i : ℤ) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI hN2 : ((U : Subgroup G).subgroupOf H).Normal := (U.isNormal').subgroupOf H
    (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (U : Subgroup G))
          (tateLayerRelabelIso A H) i).hom
        ≫ (_root_.tateCohomologyFunctor i).map
            (fixedInclRes (A := A) (H := H) (U := (U : Subgroup G)))
      = (_root_.tateCohomologyFunctor i).map (resLayerCoeffK A H U)
          ≫ (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (U : Subgroup G))
              (resResSymmIso (corLayerEquiv H (U : Subgroup G))
                (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H)))
                    i).hom := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have hN2 : ((U : Subgroup G).subgroupOf H).Normal := (U.isNormal').subgroupOf H
  refine (tateCohomologyIsoOfCompatiblePair_naturality (corLayerEquiv H (U : Subgroup G))
    (tateLayerRelabelIso A H)
    (resResSymmIso (corLayerEquiv H (U : Subgroup G))
      (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H)))
    (resLayerCoeffK A H U) fixedInclRes ?_ i).symm
  -- Compatibility square: both legs are the underlying `A^U ↪ A^{H∩U}` inclusion. The
  -- `resResSymmIso` / `resLayerCoeffK` legs rewrite by their API lemmas; the residual `rfl`
  -- unfolds only `tateLayerRelabelIso` (its element API does not match on this carrier).
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  rw [resResSymmIso_resFunctor_map_comp_hom_toLinearMap, resLayerCoeffK_hom_toLinearMap]
  refine LinearMap.ext fun y => ?_
  rfl

set_option backward.isDefEq.respectTransparency false in
-- The statement's named `haveI` instance binder is unused by name; renaming it changes the
-- `port-source` signature (rule 5, textual sigdiff), so the linter is silenced here.
set_option linter.unusedVariables false in
omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Res-side coefficient-compatibility in `resResSymmIso`-form**
(`profinite-cup-8-2-3-1`). Variant of `cupCoeff_tateLayerRelabelIso_tensorCoeff_id`
stated with the `resResSymmIso` coefficient isos (`Res_e (Res_{e.symm} M) ≅ M`)
rather than `tateLayerRelabelIso`. This is the exact `hφ` hypothesis of
`groupCohomology.tateCup_compatiblePair` needed to conjugate the goal's H-side
`subgroupOf`-form cup `tateCup_sub` into the K-cup in
`profiniteLayerCup_layerRes_compat_id`, AFTER the RUN-77 per-factor
`tateLayerRelabel_fixedInclRes_commute` steps have turned each negative/positive
factor's relabel iso into the `resResSymmIso` shape (so the `.inv` legs
`tateCup_compatiblePair` introduces cancel the goal's `isoOCP'` prefixes). As with
the `tateLayerRelabelIso` variant both sides are identity-on-vectors on pure
tensors (`resResSymmIso` is `LinearEquiv.refl`, `Rep.res` is identity on carriers,
`tensorCoeff` is identity-on-vectors on pure tensors), so the equality closes by
`Rep.hom_ext` + `TensorProduct.ext'` and `rfl`. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (res-relabel coeff compat, resResSymmIso form)
theorem cupCoeff_resResSymmIso_tensorCoeff_id
    (H : Subgroup G) (U : OpenNormalSubgroup G) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI hN2 : ((U : Subgroup G).subgroupOf H).Normal := (U.isNormal').subgroupOf H
    groupCohomology.cupCoeff (corLayerEquiv H (U : Subgroup G)).toMonoidHom
        (Rep.res (corLayerEquiv H (U : Subgroup G)).symm.toMonoidHom
          (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H)))
        (Rep.res (corLayerEquiv H (U : Subgroup G)).symm.toMonoidHom
          (Rep.quotientToInvariants (Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H)))
        (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H))
        (Rep.quotientToInvariants (Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H))
        (resResSymmIso (corLayerEquiv H (U : Subgroup G))
          (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H))).hom
        (resResSymmIso (corLayerEquiv H (U : Subgroup G))
          (Rep.quotientToInvariants (Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H))).hom
      ≫ tensorCoeff (Rep.res H.subtype A) (Rep.res H.subtype B)
          ((U : Subgroup G).subgroupOf H)
    = (Rep.resFunctor (corLayerEquiv H (U : Subgroup G)).toMonoidHom).map
          ((Rep.resFunctor (corLayerEquiv H (U : Subgroup G)).symm.toMonoidHom).map
             (tensorCoeff (Rep.res H.subtype A) (Rep.res H.subtype B)
               ((U : Subgroup G).subgroupOf H)))
        ≫ (resResSymmIso (corLayerEquiv H (U : Subgroup G))
            (Rep.quotientToInvariants (Rep.res H.subtype A ⊗ Rep.res H.subtype B)
              ((U : Subgroup G).subgroupOf H))).hom := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have hN2 : ((U : Subgroup G).subgroupOf H).Normal := (U.isNormal').subgroupOf H
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine TensorProduct.ext' fun a b => ?_
  rfl

set_option backward.isDefEq.respectTransparency false in
-- The statement's named `haveI` instance binder is unused by name; renaming it changes the
-- `port-source` signature (rule 5, textual sigdiff), so the linter is silenced here.
set_option linter.unusedVariables false in
omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **K-side coefficient-inclusion naturality square** (`profinite-cup-8-2-3-1`).
The `resResSymmIso`/`resLayerCoeffK` analogue of `tensorCoeff_fixedInclRes_naturality`:
cupping the two per-factor `resLayerCoeffK` coefficient inclusions and then the
`Res_{e.symm}`-level identity pairing `resFunctor(e.symm).map (tensorCoeff (res A)(res B))`
equals the `Res_K`-level identity pairing `resFunctor(K.subtype).map (tensorCoeff A B U)`
post-composed with the target inclusion `resLayerCoeffK (A⊗B)`.  All four legs are the
underlying `A^U ↪ A^{H∩U}` inclusions / identity-on-vectors tensor pairings, so the
square is identity-on-vectors on pure tensors and closes by `Rep.hom_ext` +
`TensorProduct.ext'` + `rfl` (exactly as its `fixedInclRes` twin). Note the two target
reps `Res_{e.symm}(res A ⊗ res B)` (LHS coefficient codomain) and
`Res_{e.symm}(res (A⊗B))` (`resLayerCoeffK (A⊗B)` codomain) are definitionally equal
(`Rep.res` is monoidal on carriers and `ρ`). -/
-- blueprint.tex prop:profinite-cup-compat (iii) (K-side resLayerCoeffK/tensorCoeff naturality)
theorem resLayerCoeffK_tensorCoeff_naturality (H : Subgroup G)
    (U : OpenNormalSubgroup G) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI hN2 : ((U : Subgroup G).subgroupOf H).Normal := (U.isNormal').subgroupOf H
    MonoidalCategory.tensorHom (resLayerCoeffK A H U) (resLayerCoeffK B H U)
      ≫ (Rep.resFunctor (corLayerEquiv H (U : Subgroup G)).symm.toMonoidHom).map
          (tensorCoeff (Rep.res H.subtype A) (Rep.res H.subtype B)
            ((U : Subgroup G).subgroupOf H))
    = (Rep.resFunctor (corLayerSubgroup H (U : Subgroup G)).subtype).map
          (tensorCoeff A B (U : Subgroup G))
        ≫ resLayerCoeffK (A ⊗ B) H U := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have hN2 : ((U : Subgroup G).subgroupOf H).Normal := (U.isNormal').subgroupOf H
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine TensorProduct.ext' fun a b => ?_
  rfl

-- The statement's named `haveI` instance binder is unused by name; renaming it changes the
-- `port-source` signature (rule 5, textual sigdiff), so the linter is silenced here.
set_option linter.unusedVariables false in
set_option backward.isDefEq.respectTransparency.types false in
omit [TotallyDisconnectedSpace G] in
/-- **K-side coefficient-inclusion fold for the identity-pairing cup**
(`profinite-cup-8-2-3-1`).  The `resResSymmIso`/`resLayerCoeffK` analogue of
`resCup_fixedInclRes_fold`: cupping the two per-factor
`(tateCohomologyFunctor _).map (resLayerCoeffK _)` maps and then the `Res_{e.symm}`-level
identity-pairing cup equals the `Res_K`-level identity-pairing cup post-composed with
`(tateCohomologyFunctor _).map (resLayerCoeffK (A⊗B))`.

This is `tateCup_map_comp` (source functoriality) + `resLayerCoeffK_tensorCoeff_naturality`
(coefficient naturality) + `tateCup_comp_map` (target functoriality) — the exact three-line
functorial template of `resCup_fixedInclRes_fold`, but for the `Res_K`/`Res_{e.symm}`
coefficient transport that the `profiniteLayerCup_layerRes_compat_id` goal carries after the
RUN-94 `tateCup_comp_map` coeff fold.  It converts the goal's RHS `Res_K` cup coefficient
into the LHS `Res_{e.symm}` cup coefficient (`tateCup_compatiblePair`/`hcp` shape), factoring
the `resLayerCoeffK (A⊗B)` target inclusion out as a trailing `funct.map`. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (K-side resLayerCoeffK coefficient fold)
theorem resLayerCoeffK_cup_fold (H : Subgroup G) [CompactSpace H]
    (U : OpenNormalSubgroup G) (i m : ℤ) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI hN2 : ((U : Subgroup G).subgroupOf H).Normal := (U.isNormal').subgroupOf H
    MonoidalCategory.tensorHom
        ((_root_.tateCohomologyFunctor i).map (resLayerCoeffK A H U))
        ((_root_.tateCohomologyFunctor m).map (resLayerCoeffK B H U))
      ≫ tateCup
          (Rep.res (corLayerEquiv H (U : Subgroup G)).symm.toMonoidHom
            (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H)))
          (Rep.res (corLayerEquiv H (U : Subgroup G)).symm.toMonoidHom
            (Rep.quotientToInvariants (Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H)))
          (Rep.res (corLayerEquiv H (U : Subgroup G)).symm.toMonoidHom
            (Rep.quotientToInvariants (Rep.res H.subtype A ⊗ Rep.res H.subtype B)
              ((U : Subgroup G).subgroupOf H)))
          ((Rep.resFunctor (corLayerEquiv H (U : Subgroup G)).symm.toMonoidHom).map
            (tensorCoeff (Rep.res H.subtype A) (Rep.res H.subtype B)
              ((U : Subgroup G).subgroupOf H))) i m
    = tateCup
          (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
              (Rep.quotientToInvariants A (U : Subgroup G)))
          (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
              (Rep.quotientToInvariants B (U : Subgroup G)))
          (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
            (Rep.quotientToInvariants (A ⊗ B : Rep k G) (U : Subgroup G)))
          ((Rep.resFunctor (corLayerSubgroup H (U : Subgroup G)).subtype).map
            (tensorCoeff A B (U : Subgroup G))) i m
      ≫ (_root_.tateCohomologyFunctor (i + m)).map (resLayerCoeffK (A ⊗ B) H U) := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have hN2 : ((U : Subgroup G).subgroupOf H).Normal := (U.isNormal').subgroupOf H
  rw [tateCup_map_comp, resLayerCoeffK_tensorCoeff_naturality]
  exact (tateCup_comp_map _ _ _ _ _ _ i m).symm

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Identity-pairing core of the finite-layer res–cup square**
(`profinite-cup-8-2-3-1`). The transport-heavy heart of
`profiniteLayerCup_layerRes_compat`: the special case where the pairing is the
identity `𝟙 (A⊗B)` and the coefficient map is `tensorCoeff` (so the target is the
raw tensor `A⊗B`). The general-`φ` statement follows from this by `cup:tate`(i)
coefficient functoriality (`profiniteLayerCup_eq_id_comp_map`) plus coefficient
naturality of `layerRes`. It carries the
same transport content as the landed inflation twin
`profiniteLayerCup_deflation_square_id` (Basic.lean). -/
-- blueprint.tex prop:profinite-cup-compat (iii) (identity-pairing res-cup core)
-- Length (~165 lines): necessary — each step is one bridge lemma of this file
-- (`tateComposite_eq_isoGC_layerRes*`, `tateLayerRelabel_fixedInclRes_commute`,
-- `resLayerCoeffK_cup_fold`, `cupCoeff_resResSymmIso_tensorCoeff_id`) applied with its object
-- bookkeeping; those are the extracted lemmas, and the purely monoidal endgame is extracted as
-- `resCupId_whiskerChain`. Not circular (the general-`φ` theorem below is derived from this
-- one). The residual length is construction: the `restrictionONS`/`subgroupOf` quotient-instance
-- relabels and the `toNat` degree casts (`hdegB`, `castAB`), which have no further reusable
-- consumer to justify another split.
theorem profiniteLayerCup_layerRes_compat_id
    (H : Subgroup G) [CompactSpace H]
    (i m : ℤ) (hi : i ≤ 0) (hm : 1 ≤ m) (hq : 1 ≤ i + m)
    (U : OpenNormalSubgroup G) :
    MonoidalCategory.tensorHom
          (tateLayerRes A H U i hi ≫ eqToHom rfl)
          (layerRes B H (U : Subgroup G) m.toNat ≫ eqToHom rfl) ≫
        profiniteLayerCup (Rep.res H.subtype A) (Rep.res H.subtype B)
          (Rep.res H.subtype A ⊗ Rep.res H.subtype B) (𝟙 _) i m hm hq (restrictionONS H U)
      = profiniteLayerCup A B (A ⊗ B) (𝟙 (A ⊗ B)) i m hm hq U ≫
          layerRes (A ⊗ B) H (U : Subgroup G) (i + m).toNat := by
  -- Partial route (the transport record — RUN notes, refuted routes — is the comment trail of
  -- `port-source:CFT/ProfiniteCup/ResCupCompat.lean`): reduce both cups to their identity-pairing
  -- `tensorCoeff` form, rewrite the target through the K-level engine `agreeRes_all` and the
  -- Tate composites `hABsub`/`hB`, push both `fixedInclRes` commutes and the compatible-pair
  -- square `hcp` through, and fold the cup coefficients with `resLayerCoeffK_cup_fold`.
  have : (U : Subgroup G).Normal := U.isNormal'
  have : NeZero m.toNat := ⟨by omega⟩
  have : NeZero (i + m).toNat := ⟨by omega⟩
  rw [profiniteLayerCup_eq_map A B (A ⊗ B) (𝟙 (A ⊗ B)) i m hm hq U,
      profiniteLayerCup_eq_map (Rep.res H.subtype A) (Rep.res H.subtype B)
        (Rep.res H.subtype A ⊗ Rep.res H.subtype B) (𝟙 _) i m hm hq (restrictionONS H U)]
  simp only [fixedRepMap_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have hN2 : ((U : Subgroup G).subgroupOf H).Normal := (U.isNormal').subgroupOf H
  have hAB := tateComposite_eq_isoGC_layerRes (A ⊗ B) H U (i + m).toNat
  have hABsub :
      (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants (A ⊗ B) (U : Subgroup G))
          (i + m).toNat).hom
          ≫ layerRes (A ⊗ B) H (U : Subgroup G) (i + m).toNat
        = (tateRes (Rep.quotientToInvariants (A ⊗ B) (U : Subgroup G))
            (corLayerSubgroup H (U : Subgroup G))
              ((i + m).toNat : ℤ)
            ≫ (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (U : Subgroup G))
                  (tateLayerRelabelIso (A ⊗ B) H) ((i + m).toNat : ℤ)).hom
            ≫ (_root_.tateCohomologyFunctor ((i + m).toNat : ℤ)).map fixedInclRes)
          ≫ (tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants (Rep.res H.subtype (A ⊗ B)) ((U : Subgroup G).subgroupOf H))
              (i + m).toNat).hom :=
    (Iso.comp_inv_eq _).mp (by rw [Category.assoc]; exact hAB.symm)
  have hcAB := tateLayerRelabel_fixedInclRes_commute (A ⊗ B) H U ((i + m).toNat : ℤ)
  have hB := tateComposite_eq_isoGC_layerRes_restrictionONS B H U m.toNat
  have hEng := agreeRes_all (k := k) (corLayerSubgroup H (U : Subgroup G)) i m
    (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants B (U : Subgroup G))
    (Rep.quotientToInvariants (A ⊗ B : Rep k G) (U : Subgroup G)) (tensorCoeff A B (U : Subgroup G))
  have hbb := tateCup_res_bottomBridge A B H U i m
  simp only [Category.assoc]
  have hBsub2 := (Iso.eq_inv_comp _).mpr hB.symm
  have hLayerB := (Iso.comp_inv_eq _).mp hBsub2
  unfold tateLayerRes
  rw [hLayerB]
  simp only [tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.assoc, eqToHom_refl]
  rw [Iso.hom_inv_id_assoc]
  simp only [fixedRep_restrictionONS_rep_seam, tensorCoeff_restrictionONS_seam]
  have hdeg : (i + m) = ((i + m).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have key := congrArg
    (fun f : (tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) i ⊗
            tateCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m) ⟶
          tateCohomology
            (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
              (Rep.quotientToInvariants (A ⊗ B : Rep k G) (U : Subgroup G))) (i + m) =>
      f ≫ eqToHom (by rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ i + m by omega)]) ≫
        (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (U : Subgroup G))
          (tateLayerRelabelIso (A ⊗ B) H) ((i + m).toNat : ℤ)).hom ≫
        (_root_.tateCohomologyFunctor ((i + m).toNat : ℤ)).map fixedInclRes ≫
        (tateCohomologyIsoGroupCohomology
          (Rep.quotientToInvariants (Rep.res H.subtype (A ⊗ B)) ((U : Subgroup G).subgroupOf H))
          (i + m).toNat).hom)
    hEng
  simp only [Category.assoc] at key
  rw [reassoc_of%
      (eqToHom_naturality
      (fun n => tateRes (Rep.quotientToInvariants (A ⊗ B : Rep k G) (U : Subgroup G))
        (corLayerSubgroup H (U : Subgroup G)) n) hdeg)] at key
  simp only [Category.assoc] at key hABsub
  rw [← hABsub] at key
  rw [key]
  have hcA := tateLayerRelabel_fixedInclRes_commute A H U i
  rw [reassoc_of% hcA]
  have hcB := tateLayerRelabel_fixedInclRes_commute
    B H U (m.toNat : ℤ)
  rw [reassoc_of% hcB]
  have hcp := groupCohomology.tateCup_compatiblePair (corLayerEquiv H (U : Subgroup G))
    (Rep.res (corLayerEquiv H (U : Subgroup G)).symm.toMonoidHom
      (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H)))
    (Rep.res (corLayerEquiv H (U : Subgroup G)).symm.toMonoidHom
      (Rep.quotientToInvariants (Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H)))
    (Rep.res (corLayerEquiv H (U : Subgroup G)).symm.toMonoidHom
      (Rep.quotientToInvariants (Rep.res H.subtype A ⊗ Rep.res H.subtype B)
          ((U : Subgroup G).subgroupOf H)))
    (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H))
    (Rep.quotientToInvariants (Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H))
    (Rep.quotientToInvariants (Rep.res H.subtype A ⊗ Rep.res H.subtype B)
        ((U : Subgroup G).subgroupOf H))
    (resResSymmIso (corLayerEquiv H (U : Subgroup G))
      (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H)))
    (resResSymmIso (corLayerEquiv H (U : Subgroup G))
      (Rep.quotientToInvariants (Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H)))
    (resResSymmIso (corLayerEquiv H (U : Subgroup G))
      (Rep.quotientToInvariants (Rep.res H.subtype A ⊗ Rep.res H.subtype B)
          ((U : Subgroup G).subgroupOf H)))
    ((Rep.resFunctor (corLayerEquiv H (U : Subgroup G)).symm.toMonoidHom).map
      (tensorCoeff (Rep.res H.subtype A) (Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H)))
    (tensorCoeff (Rep.res H.subtype A) (Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H))
    (cupCoeff_resResSymmIso_tensorCoeff_id A B H U) i m
  rw [hcp]
  simp only [Category.assoc]
  simp only [Category.assoc, MonoidalCategory.tensorHom_def,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight]
  slice_rhs 8 9 => rw [hcAB]
  simp only [MonoidalCategory.id_whiskerRight, Category.id_comp]
  simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  slice_rhs 5 6 => rw
      [← groupCohomology.tateCohomologyFunctor_map_eqToHom (resLayerCoeffK (A ⊗ B) H U) hdeg]
  simp only [Category.assoc]
  slice_rhs 4 5 => rw [groupCohomology.tateCup_comp_map]
  slice_rhs 4 4 => rw [← groupCohomology.tateCup_comp_map]
  slice_rhs 4 5 => rw [← resLayerCoeffK_cup_fold A B H U i m]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight]
  simp only [← MonoidalCategory.comp_whiskerRight_assoc]
  dsimp only [tateCohomology, tateCohomologyFunctor]
  simp only [
    ← MonoidalCategory.whisker_exchange_assoc]
  nth_rewrite 2 [MonoidalCategory.whisker_exchange_assoc]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  -- Endgame: normalise the `restrictionONS` spelling, push every `▷` to the front so the
  -- `A`-factor relabel `oA.hom ▷ _ … oA.inv ▷ _` cancels, then close by the monoidal
  -- bookkeeping lemma `resCupId_whiskerChain` with the two degree-cast identities.
  simp only [restrictionONS_toSubgroup]
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whisker_exchange_assoc,
    Category.assoc, MonoidalCategory.hom_inv_whiskerRight_assoc]
  -- The `B`-factor chain: degree cast `m.toNat ↔ m` slid past `tateRes`, the coefficient map
  -- and the relabel `oB` (whose `hom`/`inv` then cancel).
  have hdegB : ∀ d d' : ℤ, (h : d = d') →
      tateRes (Rep.quotientToInvariants B (U : Subgroup G)) (corLayerSubgroup H (U : Subgroup G)) d
        ≫ (_root_.tateCohomologyFunctor d).map (resLayerCoeffK B H U)
        ≫ (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (U : Subgroup G))
            (resResSymmIso (corLayerEquiv H (U : Subgroup G))
              (Rep.quotientToInvariants (Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H)))
                d).hom
        ≫ eqToHom (show tateCohomology
              (Rep.quotientToInvariants (Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H)) d
            = tateCohomology
              (Rep.quotientToInvariants (Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H)) d'
            by rw [h])
        ≫ (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (U : Subgroup G))
            (resResSymmIso (corLayerEquiv H (U : Subgroup G))
              (Rep.quotientToInvariants (Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H)))
                d').inv
      = eqToHom (show tateCohomology (Rep.quotientToInvariants B (U : Subgroup G)) d
            = tateCohomology (Rep.quotientToInvariants B (U : Subgroup G)) d' by rw [h])
        ≫ tateRes (Rep.quotientToInvariants B (U : Subgroup G))
            (corLayerSubgroup H (U : Subgroup G)) d'
        ≫ (_root_.tateCohomologyFunctor d').map (resLayerCoeffK B H U) := by
    intro d d' h
    subst h
    simp
  -- The target chain: degree cast `i + m ↔ (i + m).toNat` slid past the target relabel.
  have castAB := tateCohomologyIsoOfCompatiblePair_eqToHom_cast
      (corLayerEquiv H (U : Subgroup G))
      (resResSymmIso (corLayerEquiv H (U : Subgroup G))
        (Rep.quotientToInvariants (Rep.res H.subtype A ⊗ Rep.res H.subtype B)
          ((U : Subgroup G).subgroupOf H)))
      (show i + m = ((i + m).toNat : ℤ) from (Int.toNat_of_nonneg (by omega)).symm)
  refine resCupId_whiskerChain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
  · exact hdegB _ _ (Int.toNat_of_nonneg (by omega))
  · exact (reassoc_of% castAB) _

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Finite-layer res–cup compatibility for `profiniteLayerCup`**
(`profinite-cup-8-2-3`, finite-layer input to `prop:profinite-cup-compat` (iii)).

For a pairing `φ : A ⊗ B ⟶ C`, an OPEN subgroup `H ≤ G`, degrees `i ≤ 0`,
`m ≥ 1`, `i + m ≥ 1` and each open normal `U ⊴ G`, the per-layer restrictions
intertwine the level-`U` cup over `G/U` with the restricted level-`(H∩U)` cup
over `H/(H∩U)`. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (finite-layer res is a cup homomorphism)
-- Length (~45 lines): coefficient functoriality (`profiniteLayerCup_eq_id_comp_map`) on both
-- sides plus `layerRes` naturality around the identity-pairing core; necessary, no extraction
-- beyond the core, not circular.
theorem profiniteLayerCup_layerRes_compat (C : Rep k G) (φ : A ⊗ B ⟶ C)
    (H : Subgroup G) [CompactSpace H]
    (i m : ℤ) (hi : i ≤ 0) (hm : 1 ≤ m) (hq : 1 ≤ i + m)
    (U : OpenNormalSubgroup G) :
    MonoidalCategory.tensorHom
          (tateLayerRes A H U i hi ≫ eqToHom rfl)
          (layerRes B H (U : Subgroup G) m.toNat ≫ eqToHom rfl) ≫
        profiniteLayerCup (Rep.res H.subtype A) (Rep.res H.subtype B)
          (Rep.res H.subtype C) (resCupPairing A B H C φ) i m hm hq (restrictionONS H U)
      = profiniteLayerCup A B C φ i m hm hq U ≫
          layerRes C H (U : Subgroup G) (i + m).toNat ≫
          eqToHom rfl := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : NeZero m.toNat := ⟨by omega⟩
  have : NeZero (i + m).toNat := ⟨by omega⟩
  -- REDUCTION (`cup:tate`(i) coefficient functoriality). Split both finite-layer
  -- cups into their identity-pairing cores via `profiniteLayerCup_eq_id_comp_map`,
  -- reducing to the transport core `profiniteLayerCup_layerRes_compat_id` plus the
  -- coefficient-naturality square `hcoeff` of `layerRes` (which uses that
  -- `resCupPairing φ` carries the same underlying `k`-linear map as `φ`).
  rw [profiniteLayerCup_eq_id_comp_map A B C φ i m hm hq U,
      profiniteLayerCup_eq_id_comp_map (Rep.res H.subtype A) (Rep.res H.subtype B)
        (Rep.res H.subtype C) (resCupPairing A B H C φ) i m hm hq (restrictionONS H U)]
  -- Coefficient-naturality of `layerRes`: `layerRes` on the raw tensor `A⊗B`
  -- followed by the restricted coefficient map equals the coefficient map at level
  -- `U` followed by `layerRes` on `C`. Both `fixedRepMap`s carry `φ.hom`.
  have hcoeff :
      layerRes (A ⊗ B) H (U : Subgroup G) (i + m).toNat ≫
          groupCohomology.map (MonoidHom.id (H ⧸ (U : Subgroup G).subgroupOf H))
            (fixedRepMap (Rep.res H.subtype A ⊗ Rep.res H.subtype B) (Rep.res H.subtype C)
              (resCupPairing A B H C φ) ((U : Subgroup G).subgroupOf H)) (i + m).toNat
        = groupCohomology.map (MonoidHom.id (G ⧸ (U : Subgroup G)))
            (fixedRepMap (A ⊗ B) C φ (U : Subgroup G)) (i + m).toNat ≫
          layerRes C H (U : Subgroup G) (i + m).toNat := by
    simp only [layerRes]
    rw [← groupCohomology.map_comp (restrictionQuotientMap H (U : Subgroup G))
          (MonoidHom.id (H ⧸ (U : Subgroup G).subgroupOf H)),
        ← groupCohomology.map_comp (MonoidHom.id (G ⧸ (U : Subgroup G)))
          (restrictionQuotientMap H (U : Subgroup G))]
    refine groupCohomology.map_congr (by ext g; rfl) ?_ (i + m).toNat
    ext x; rfl
  -- Assemble: reassociate, apply the identity-pairing core (via `congrArg` to
  -- avoid an `eqToHom` motive blowup), then move the coefficient map across
  -- `layerRes` with `hcoeff`.
  have hcore := profiniteLayerCup_layerRes_compat_id A B H i m hi hm hq U
  have key := congrArg
    (· ≫ groupCohomology.map (MonoidHom.id (H ⧸ (restrictionONS H U : Subgroup H)))
          (fixedRepMap (Rep.res H.subtype A ⊗ Rep.res H.subtype B) (Rep.res H.subtype C)
            (resCupPairing A B H C φ) (restrictionONS H U : Subgroup H)) (i + m).toNat) hcore
  rw [← Category.assoc]
  refine key.trans ?_
  -- `castA` is gone here, so it is now safe to normalise the level index
  -- `restrictionONS H U → (U:Subgroup G).subgroupOf H` (defeq) to match `hcoeff`.
  simp only [Category.assoc, eqToHom_refl, Category.comp_id, restrictionONS_toSubgroup]
  exact congrArg (profiniteLayerCup A B (A ⊗ B) (𝟙 (A ⊗ B)) i m hm hq U ≫ ·) hcoeff

set_option backward.isDefEq.respectTransparency false in
/-- **`prop:profinite-cup-compat` (iii), restriction part** — for an OPEN subgroup
`H ≤ G`, restriction is a homomorphism for the cup product:
`res(x̄ ∪ ȳ) = res x̄ ∪ res ȳ` (`q = i + m ≥ 1`).

Categorically, the profinite restriction `tateProfiniteRes` on both factors,
followed by the restricted pairing `pairingH` (for `(res A, res B, res C,
resCupPairing φ)` over `H`), equals the `G`-pairing followed by the restriction
on the target.

Placed here (rather than beside the clause-(iii) statement bundle in
`Compat.lean`) because the assembly consumes the finite-layer res–cup
compatibility `profiniteLayerCup_layerRes_compat` above — whose home is this file,
and which itself depends on `resCupPairing`/`IsProfiniteCupPairing` from
`Compat.lean`; hosting the theorem here avoids an import cycle. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (res is a cup homomorphism; q = i+m ≥ 1)
-- Length (~50 lines): jointly-epic coprojection descent (`tensor_tateProfiniteι_hom_ext`) of
-- the finite-layer square `profiniteLayerCup_layerRes_compat`; each step is one lemma
-- application; necessary, not circular.
theorem profiniteCup_compat_res (C : Rep k G) (φ : A ⊗ B ⟶ C)
    (H : Subgroup G) [CompactSpace H] (hH : IsOpen (H : Set G))
    (i m : ℤ) (hi : i ≤ 0) (hm : 1 ≤ m) (hq : 1 ≤ i + m)
    (pairing : tateProfinite A i ⊗ tateProfinite B m ⟶ tateProfinite C (i + m))
    (pairingH : tateProfinite (Rep.res H.subtype A) i ⊗ tateProfinite (Rep.res H.subtype B) m ⟶
        tateProfinite (Rep.res H.subtype C) (i + m))
    (hpairing : IsProfiniteCupPairing A B C φ i m hi hm hq pairing)
    (hpairingH : IsProfiniteCupPairing (Rep.res H.subtype A) (Rep.res H.subtype B)
        (Rep.res H.subtype C) (resCupPairing A B H C φ) i m hi hm hq pairingH) :
    MonoidalCategory.tensorHom (tateProfiniteRes A H i)
          (tateProfiniteRes B H m) ≫ pairingH =
        pairing ≫ tateProfiniteRes C H (i + m) := by
  -- `hH` is part of the `port-source` statement but unused by this proof (TechDebt Part II
  -- §21: an unused hypothesis is silenced by a use, not renamed).
  have _ := hH
  -- The positive (`B`) factor's finite-layer coprojections `𝟙 ⊗ tateProfiniteι B m U`
  -- are jointly epic (`tensor_tateProfiniteι_hom_ext`), so it suffices to check the
  -- restriction square after precomposing with each of them (as in clause (ii)).
  refine tensor_tateProfiniteι_hom_ext (A := B) m (by omega) _ _ ?_
  intro U
  -- Finite-layer naturality facts (profinite-cup-8-2-{1,2,3}): the ι/π-res
  -- naturality of `tateProfiniteRes` and the finite-layer res–cup compatibility.
  have hπA := tateProfiniteRes_comp_tateProfiniteπ A H i hi U
  have hιB := tateProfiniteι_comp_tateProfiniteRes B H m (by omega) U
  have hιC := tateProfiniteι_comp_tateProfiniteRes C H (i + m) (by omega) U
  have hcoeff := profiniteLayerCup_layerRes_compat A B C φ H i m hi hm hq U
  -- Pin the normality instance to `U.isNormal'` so the `layerRes …` terms this proof
  -- writes explicitly synthesise the same `Normal` instance as the ones produced by
  -- the finite-layer lemmas (`hιB`/`hιC`/`hcoeff`).
  have : (U : Subgroup G).Normal := U.isNormal'
  -- Right-hand side: apply the level-`U` characterization of `pairing`, then move
  -- the target restriction across the coprojection `tateProfiniteι C` via `hιC`
  -- (positive ι-res naturality applied to the target `C`).
  rw [reassoc_of% (hpairing U), hιC]
  -- Left-hand side: interchange `(𝟙 ⊗ ιB) ≫ (resA ⊗ resB)` to `resA ⊗ (ιB ≫ resB)`,
  -- push `resB` past `ιB` with `hιB`, then split off the coprojection `𝟙 ⊗ ι(res B)`.
  rw [← Category.assoc (MonoidalCategory.tensorHom (𝟙 (tateProfinite A i))
        (tateProfiniteι B m (by omega) U)),
    MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, hιB]
  rw [tensorHom_comp_id_snd]
  rw [Category.assoc]
  rw [hpairingH (restrictionONS H U)]
  -- Combine `(resA ⊗ layerRes B) ≫ (π(res A) ⊗ 𝟙)` into `(resA ≫ π(res A)) ⊗ layerRes B`,
  -- push `resA` past `π(res A)` with `hπA` (π-res naturality), then re-split off the
  -- shared layer-projection prefix `(πA ⊗ 𝟙)` (same tensor-bifunctoriality template as the
  -- proved clause-(ii) `profiniteCup_compat_naturality`). The `𝟙` carries the layer object
  -- in the `restrictionONS H U` spelling while `layerRes B` lands in `U.subgroupOf H`; the
  -- `@[simp]` junction `restrictionONS_toSubgroup` presents it in the codomain's spelling, after
  -- which plain `rw [Category.comp_id]` fires.
  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  simp only [restrictionONS_toSubgroup]
  rw [Category.comp_id]
  rw [hπA, comp_tensorHom_id_fst]
  rw [Category.assoc]
  -- Both sides now share the layer-projection prefix `(πA ⊗ 𝟙)`; peel it and close by
  -- the finite-layer res–cup square `hcoeff` postcomposed with `ι(res C) (H∩U)`. Reshape
  -- `hcoeff` to the natTrans / bare-`layerRes` form in the goal (defeq:
  -- `resNatTrans.app U` unfolds to `tateLayerRes ≫ eqToHom`, `layerRes B = layerRes B ≫
  -- eqToHom rfl`), then finish with `exact` (crossing the residual `restrictionONS H U`
  -- vs `U ∩ H` object defeq inside `tateLayerRes`'s codomain: the declared seam).
  congr 1
  rw [tateProfiniteResNatTrans_app A H i hi U (by congr 1)]
  simp only [eqToHom_refl, Category.comp_id] at hcoeff
  exact (reassoc_of% hcoeff)
    (tateProfiniteι (Rep.res H.subtype C) (i + m) (by omega) (restrictionONS H U))

end ResCupCompat

end ContinuousCohomology

