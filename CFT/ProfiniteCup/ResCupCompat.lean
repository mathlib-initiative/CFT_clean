/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCup.Compat
import CFT.ProfiniteCohomology.TateRestrictionLimit
import CFT.ProfiniteCohomology.TateRestrictionLimitPi
import CFT.ProfiniteCohomology.RestrictionLimit
import CFT.ProfiniteCohomology.HSideColimit
import CFT.Cup.FunctorialTate
import CFT.Cup.TateGroupIso
import CFT.Foundations.TateResCorBridge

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

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CFT.Foundations CFT.Cup CFT.ProfiniteCohomology

namespace CFT.ProfiniteCup

universe u

section ResCupCompat

-- Single canonical enumeration for every `Fintype` demand in this file. The source carried a
-- file-level `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1)
-- forbids; a named `local instance` is `instanceReducible`, so it unfolds at `.implicit`
-- transparency (same idiom as `CFT/ProfiniteCup/Compat.lean`).
private noncomputable local instance instFintypeOfFiniteLocal (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A B : Rep k G)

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
  haveI : (V : Subgroup G).Normal := V.isNormal'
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
  rw [reassoc_of% hcast (fixedRepMap (A ⊗ B) C φ (V : Subgroup G)) hn,
      Foundations.tateCohomologyFunctor_map_comp_isoGroupCohomology,
      groupCohomology.functor_map]
  rfl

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
    CFT.Foundations.res (Rep.quotientToInvariants M U) (corLayerSubgroup H U) n
        ≫ groupCohomology.map (corLayerEquiv H U).toMonoidHom
            (tateLayerRelabelIso M H (U := U)).hom n
        ≫ groupCohomology.map (MonoidHom.id (H ⧸ U.subgroupOf H))
            (fixedInclRes (A := M) (H := H) (U := U)) n
      = layerRes M H U n := by
  rw [CFT.Foundations.res, ← groupCohomology.map_comp, ← groupCohomology.map_comp, layerRes]
  refine groupCohomology.map_congr ?_ ?_ n
  · ext x; rfl
  · ext x; rfl

set_option backward.isDefEq.respectTransparency false in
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
    tateRes (Rep.quotientToInvariants M (U : Subgroup G)) (corLayerSubgroup H (U : Subgroup G)) (n : ℤ)
        ≫ (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (U : Subgroup G))
              (tateLayerRelabelIso M H (U := (U : Subgroup G))) (n : ℤ)).hom
        ≫ (_root_.tateCohomologyFunctor (n : ℤ)).map
            (fixedInclRes (A := M) (H := H) (U := (U : Subgroup G)))
      = (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants M (U : Subgroup G)) n).hom
        ≫ layerRes M H (U : Subgroup G) n
        ≫ (tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants (Rep.res H.subtype M) ((U : Subgroup G).subgroupOf H)) n).inv := by
  -- Peel the comparison iso off the Tate composite, degree by degree.
  haveI : (U : Subgroup G).Normal := U.isNormal'
  have hmain :
      (tateRes (Rep.quotientToInvariants M (U : Subgroup G)) (corLayerSubgroup H (U : Subgroup G)) (n : ℤ)
          ≫ (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (U : Subgroup G))
                (tateLayerRelabelIso M H (U := (U : Subgroup G))) (n : ℤ)).hom
          ≫ (_root_.tateCohomologyFunctor (n : ℤ)).map
              (fixedInclRes (A := M) (H := H) (U := (U : Subgroup G))))
        ≫ (tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants (Rep.res H.subtype M) ((U : Subgroup G).subgroupOf H)) n).hom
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

set_option backward.isDefEq.respectTransparency.types false in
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

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Res-side coefficient-compatibility for the identity-pairing res–cup square.**
The restriction analogue of the landed inflation helper
`cupCoeff_infTransCoeffIso_tensorCoeff_id` (`CFT/ProfiniteCup/Basic.lean`). With the
group iso `e := corLayerEquiv H U : H/(H∩U) ≃* K` (`K = corLayerSubgroup H U ⊆ G/U`),
the relabel coefficient isos `tateLayerRelabelIso …` (identity on underlying vectors),
and the level-`U` pairing `tensorCoeff A B U`, this is exactly the `hφ` hypothesis of
`CFT.Cup.tateCup_compatiblePair` feeding the group-relabel step of the res–cup transport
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
    CFT.Cup.cupCoeff (corLayerEquiv H (U : Subgroup G)).toMonoidHom
        (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype (Rep.quotientToInvariants A (U : Subgroup G)))
        (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype (Rep.quotientToInvariants B (U : Subgroup G)))
        (Rep.res (restrictionQuotientMap H (U : Subgroup G)) (Rep.quotientToInvariants A (U : Subgroup G)))
        (Rep.res (restrictionQuotientMap H (U : Subgroup G)) (Rep.quotientToInvariants B (U : Subgroup G)))
        (tateLayerRelabelIso A H).hom
        (tateLayerRelabelIso B H).hom
      ≫ (Rep.resFunctor (restrictionQuotientMap H (U : Subgroup G))).map
          (tensorCoeff A B (U : Subgroup G))
    = (Rep.resFunctor (corLayerEquiv H (U : Subgroup G)).toMonoidHom).map
          ((Rep.resFunctor (corLayerSubgroup H (U : Subgroup G)).subtype).map
             (tensorCoeff A B (U : Subgroup G)))
        ≫ (tateLayerRelabelIso (A ⊗ B : Rep k G) H).hom := by
  haveI : (U : Subgroup G).Normal := U.isNormal'
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine TensorProduct.ext' fun a b => ?_
  rfl

/-- **Seam normalization for the res-side H-quotient (technique 1).**

The H-side finite quotient `↥H ⧸ (H ∩ U)` carries two *definitionally equal but
syntactically different* `Group`/`Fintype` instance packages:

* the **`restrictionONS`-derived** one, baked in by `profiniteLayerCup … (restrictionONS H U)`,
  where the quotient group is `QuotientGroup.Quotient.group ↑(restrictionONS H U).toOpenSubgroup`
  and the finite instance is `instFintypeQuotientOpenNormal (restrictionONS H U)`;
* the **`subgroupOf`-derived** one, produced by `layerRes B H (↑U.toOpenSubgroup)` /
  `tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants (Rep.res H.subtype B) ((↑U.toOpenSubgroup).subgroupOf H))`,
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

/-- **Base-object `Normal`-witness seam for the res–cup per-factor `▷` fold**
(`profinite-cup-8-2-3-1`, RUN-106 diagnosis). The residual obstruction of
`profiniteLayerCup_layerRes_compat_id` is a single `▷`-fold across two
syntactically-different spellings of the *same* whisker base
`(tateCohomologyFunctor n).obj (Rep.quotientToInvariants (Rep.res H.subtype M) ((↑U).subgroupOf H))`:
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

/-- Plain (`subgroupOf`-free) form of `openNormalSubgroup_toOpenSubgroup_subgroupOf`:
the two coercion routes `OpenNormalSubgroup G → Subgroup G` agree on the nose. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (res–cup per-factor coercion-diamond seam)
theorem openNormalSubgroup_toOpenSubgroup_coe (U : OpenNormalSubgroup G) :
    (U.toOpenSubgroup : Subgroup G) = (U : Subgroup G) :=
  rfl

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
         tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants N ((U : Subgroup G).subgroupOf H)) n) :=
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
`CFT.Cup.tateCup_map_comp` (`CFT/Cup/TransportApi.lean`), pushes the two
per-factor `(tateCohomologyFunctor _).map fixedInclRes` maps of the negative and
positive tensor factors into the LHS cup's coefficient, converting its input reps
from `Rep.quotientToInvariants (Rep.res H.subtype A) (H∩U)` (= `cod fixedInclRes`) to
`Rep.res (restrictionQuotientMap H U) (Rep.quotientToInvariants A U)` (= `dom fixedInclRes`), so
that `CFT.Cup.tateCup_compatiblePair` (whose `hφ` is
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
  haveI : (U : Subgroup G).Normal := U.isNormal'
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
    (tateRes (Rep.quotientToInvariants M (U : Subgroup G)) (corLayerSubgroup H (U : Subgroup G)) (n : ℤ)
        ≫ (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (U : Subgroup G))
              (tateLayerRelabelIso M H (U := (U : Subgroup G))) (n : ℤ)).hom
        ≫ (_root_.tateCohomologyFunctor (n : ℤ)).map
            (fixedInclRes (A := M) (H := H) (U := (U : Subgroup G))))
        ≫ (eqToHom (tateCohomology_restrictionONS_seam M H U (n : ℤ)).symm :
            tateCohomology
                (Rep.quotientToInvariants (Rep.res H.subtype M) ((U : Subgroup G).subgroupOf H)) (n : ℤ)
              ⟶ tateCohomology
                (Rep.quotientToInvariants (Rep.res H.subtype M)
                  ((restrictionONS H U : OpenNormalSubgroup H) : Subgroup H)) (n : ℤ))
      = (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants M (U : Subgroup G)) n).hom
        ≫ layerRes M H (U : Subgroup G) n
        ≫ (tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants (Rep.res H.subtype M)
                ((restrictionONS H U : OpenNormalSubgroup H) : Subgroup H)) n).inv := by
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI iN : ((restrictionONS H U : OpenNormalSubgroup H) : Subgroup H).Normal :=
    (restrictionONS H U).isNormal'
  rw [tateComposite_eq_isoGC_layerRes M H U n, Category.assoc, Category.assoc]
  refine congrArg _ (congrArg _ ?_)
  -- `(isoGC subgroupOf).inv ≫ eqToHom (seam) = (isoGC restrictionONS).inv`.
  -- Both `isoGC.inv` are defeq (matched `Fintype`, `rfl` subgroup, `Prop` Normal),
  -- the `eqToHom` seam is defeq to `𝟙`; close by `rfl` with explicit expected type.
  rfl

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
          (Rep.quotientToInvariants (Rep.res H.subtype A ⊗ Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H))
          (tensorCoeff (Rep.res H.subtype A) (Rep.res H.subtype B)
            ((U : Subgroup G).subgroupOf H)) i m
    = tateCup (Rep.res (restrictionQuotientMap H (U : Subgroup G)) (Rep.quotientToInvariants A (U : Subgroup G)))
          (Rep.res (restrictionQuotientMap H (U : Subgroup G)) (Rep.quotientToInvariants B (U : Subgroup G)))
          (Rep.res (restrictionQuotientMap H (U : Subgroup G))
            (Rep.quotientToInvariants (A ⊗ B : Rep k G) (U : Subgroup G)))
          ((Rep.resFunctor (restrictionQuotientMap H (U : Subgroup G))).map
            (tensorCoeff A B (U : Subgroup G))) i m
        ≫ (_root_.tateCohomologyFunctor (i + m)).map
            (fixedInclRes (A := (A ⊗ B : Rep k G)) (H := H) (U := (U : Subgroup G))) := by
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI hN2 : ((U : Subgroup G).subgroupOf H).Normal := (U.isNormal').subgroupOf H
  rw [tateCup_map_comp, tensorCoeff_fixedInclRes_naturality]
  exact (tateCup_comp_map _ _ _ _ _ _ i m).symm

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
    = tateCup (Rep.res (restrictionQuotientMap H (U : Subgroup G)) (Rep.quotientToInvariants A (U : Subgroup G)))
          (Rep.res (restrictionQuotientMap H (U : Subgroup G)) (Rep.quotientToInvariants B (U : Subgroup G)))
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
    show M.ρ (e.symm (e g)) x = M.ρ g x
    rw [MulEquiv.symm_apply_apply]

/-- **K-side coefficient inclusion** `A^U ↪ A^{H∩U}` transported along
`corLayerEquiv.symm` (`profinite-cup-8-2-3-1`, the `g` leg of the A-factor
`fixedInclRes`-commute). Underlying map is the same `Submodule.inclusion
invariants_le_res` as `fixedInclRes`, but as a morphism of `K`-representations
(`K = corLayerSubgroup H U`), landing in `A^{H∩U}` pulled back along `e.symm`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (K-side coefficient inclusion `A^U ↪ A^{H∩U}`)
noncomputable def resLayerCoeffK (H : Subgroup G) (U : OpenNormalSubgroup G) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype (Rep.quotientToInvariants A (U : Subgroup G)) ⟶
      Rep.res (corLayerEquiv H (U : Subgroup G)).symm.toMonoidHom
        (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H)) := by
  haveI : (U : Subgroup G).Normal := U.isNormal'
  refine Rep.ofHom ⟨Submodule.inclusion invariants_le_res, fun q => ?_⟩
  ext y
  obtain ⟨h, rfl⟩ := (corLayerEquiv H (U : Subgroup G)).surjective q
  refine QuotientGroup.induction_on h (fun h₀ => ?_)
  simp only [LinearMap.comp_apply, MonoidHom.coe_comp, Function.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, Subgroup.coe_subtype,
    corLayerEquiv_coe, restrictionQuotientMap, QuotientGroup.map_mk']
  rfl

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
                (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H))) i).hom := by
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI hN2 : ((U : Subgroup G).subgroupOf H).Normal := (U.isNormal').subgroupOf H
  refine (tateCohomologyIsoOfCompatiblePair_naturality (corLayerEquiv H (U : Subgroup G))
    (tateLayerRelabelIso A H)
    (resResSymmIso (corLayerEquiv H (U : Subgroup G))
      (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H)))
    (resLayerCoeffK A H U) fixedInclRes ?_ i).symm
  -- Compatibility square: both legs are the underlying `A^U ↪ A^{H∩U}` inclusion.
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine LinearMap.ext fun y => ?_
  rfl

/-- **Res-side coefficient-compatibility in `resResSymmIso`-form**
(`profinite-cup-8-2-3-1`). Variant of `cupCoeff_tateLayerRelabelIso_tensorCoeff_id`
stated with the `resResSymmIso` coefficient isos (`Res_e (Res_{e.symm} M) ≅ M`)
rather than `tateLayerRelabelIso`. This is the exact `hφ` hypothesis of
`CFT.Cup.tateCup_compatiblePair` needed to conjugate the goal's H-side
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
    CFT.Cup.cupCoeff (corLayerEquiv H (U : Subgroup G)).toMonoidHom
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
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI hN2 : ((U : Subgroup G).subgroupOf H).Normal := (U.isNormal').subgroupOf H
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine TensorProduct.ext' fun a b => ?_
  rfl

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
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI hN2 : ((U : Subgroup G).subgroupOf H).Normal := (U.isNormal').subgroupOf H
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine TensorProduct.ext' fun a b => ?_
  rfl

set_option backward.isDefEq.respectTransparency.types false in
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
          (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype (Rep.quotientToInvariants A (U : Subgroup G)))
          (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype (Rep.quotientToInvariants B (U : Subgroup G)))
          (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
            (Rep.quotientToInvariants (A ⊗ B : Rep k G) (U : Subgroup G)))
          ((Rep.resFunctor (corLayerSubgroup H (U : Subgroup G)).subtype).map
            (tensorCoeff A B (U : Subgroup G))) i m
      ≫ (_root_.tateCohomologyFunctor (i + m)).map (resLayerCoeffK (A ⊗ B) H U) := by
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI hN2 : ((U : Subgroup G).subgroupOf H).Normal := (U.isNormal').subgroupOf H
  rw [tateCup_map_comp, resLayerCoeffK_tensorCoeff_naturality]
  exact (tateCup_comp_map _ _ _ _ _ _ i m).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- **Identity-pairing core of the finite-layer res–cup square**
(`profinite-cup-8-2-3-1`). The transport-heavy heart of
`profiniteLayerCup_layerRes_compat`: the special case where the pairing is the
identity `𝟙 (A⊗B)` and the coefficient map is `tensorCoeff` (so the target is the
raw tensor `A⊗B`). The general-`φ` statement follows from this by `cup:tate`(i)
coefficient functoriality (`profiniteLayerCup_eq_id_comp_map`) plus coefficient
naturality of `layerRes`. Deferred to the follow-up proof task; it carries the
same transport content as the landed inflation twin
`profiniteLayerCup_deflation_square_id` (Basic.lean). -/
-- blueprint.tex prop:profinite-cup-compat (iii) (identity-pairing res-cup core)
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
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : NeZero m.toNat := ⟨by omega⟩
  haveI : NeZero (i + m).toNat := ⟨by omega⟩
  rw [profiniteLayerCup_eq_map A B (A ⊗ B) (𝟙 (A ⊗ B)) i m hm hq U,
      profiniteLayerCup_eq_map (Rep.res H.subtype A) (Rep.res H.subtype B)
        (Rep.res H.subtype A ⊗ Rep.res H.subtype B) (𝟙 _) i m hm hq (restrictionONS H U)]
  simp only [fixedRepMap_id, CategoryTheory.Functor.map_id, Category.id_comp]
  -- OPENING REDUCTION (landed & green, mirror of `profiniteLayerCup_deflation_square_id`):
  -- both finite-layer cups are now their identity-pairing `tensorCoeff` cups
  -- (`profiniteLayerCup_eq_map` + `fixedRepMap_id`). The residual transport core relates
  -- the level-`U` `tensorCoeff` cup over `G/U` (post-composed with `layerRes (A⊗B)`) to the
  -- restricted `tensorCoeff` cup over `H/(H∩U)` (pre-composed with `tateLayerRes ⊗ layerRes B`).
  -- Remaining glue (mirror route) is decomposed into the res-side bridge lemmas filed as
  -- `profinite-cup-8-2-3-1-{1,2,3}`; see task notes.
  -- RUN 77: do NOT shadow the canonical `instFintypeCorLayerSubgroup` with a local
  -- `Fintype.ofFinite _`; the goal's negative-factor isoOCP carries the canonical
  -- instance, so a local fvar created a Fintype-↥K diamond that blocked the A-factor
  -- commute `rw`. Canonical instance resolves everywhere.
  -- Align the `Fintype (H/(H∩U))` instance with the one baked into the goal by
  -- `profiniteLayerCup … (restrictionONS H U)` (the OpenNormalSubgroup-derived
  -- `instFintypeQuotientOpenNormal`), so the res-side bridges resolve to the
  -- goal's instance rather than the competing `instFintypeQuotientSubgroupOf`.
  -- FACT-1: hI2 pin DELETED — canonical ofFinite synthesizes at every site.
  -- Pin the `((U).subgroupOf H).Normal` instance to the SAME proof term the seam
  -- lemmas embed (`Normal.subgroupOf`, i.e. `hH.comap _`) rather than the
  -- TC-default `normal_subgroupOf` (`Subgroup.normal_comap _`); both are
  -- proof-irrelevant but syntactically distinct, and the mismatch would otherwise
  -- block the `hBsub2`/`hABsub` substitutions after the seam normalization.
  -- (Groundwork for the `profinite-cup-8-2-3-1` finish; harmless for the current
  -- green prefix.)
  haveI hN2 : ((U : Subgroup G).subgroupOf H).Normal := (U.isNormal').subgroupOf H
  -- Target bridge: express `isoGC_ABU.hom ≫ layerRes_AB` as a Tate composite.
  have hAB := tateComposite_eq_isoGC_layerRes (A ⊗ B) H U (i + m).toNat
  have hABsub :
      (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants (A ⊗ B) (U : Subgroup G)) (i + m).toNat).hom
          ≫ layerRes (A ⊗ B) H (U : Subgroup G) (i + m).toNat
        = (tateRes (Rep.quotientToInvariants (A ⊗ B) (U : Subgroup G)) (corLayerSubgroup H (U : Subgroup G))
              ((i + m).toNat : ℤ)
            ≫ (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (U : Subgroup G))
                  (tateLayerRelabelIso (A ⊗ B) H) ((i + m).toNat : ℤ)).hom
            ≫ (_root_.tateCohomologyFunctor ((i + m).toNat : ℤ)).map fixedInclRes)
          ≫ (tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants (Rep.res H.subtype (A ⊗ B)) ((U : Subgroup G).subgroupOf H))
              (i + m).toNat).hom :=
    (Iso.comp_inv_eq _).mp (by rw [Category.assoc]; exact hAB.symm)
  -- RUN 83: AB-factor `fixedInclRes`-commute, elaborated HERE (same TC context as `hAB`,
  -- before the `cases Subsingleton.elim` below) so its `Fintype (↥H ⧸ …)` / `Fintype ↥K`
  -- instances are the SAME synthesised terms baked into the goal's AB relabel iso (which
  -- descends from `hAB`/`hABsub` via `key`). Building it here — rather than passing
  -- explicit binders at the `sorry` — sidesteps the RUN-79..82 multi-instance-diamond wall:
  -- the `cases` below substitutes `hI2 ↦ instFintypeQuotientSubgroupOf` uniformly in BOTH
  -- this hypothesis and the goal, so `rw [hcAB]` at the finish matches syntactically
  -- (a direct `rw` with guessed binders gives "no pattern"; `erw` whnf-explodes — RUN 83).
  have hcAB := tateLayerRelabel_fixedInclRes_commute (A ⊗ B) H U ((i + m).toNat : ℤ)
  -- Positive-factor bridge for `B` (restrictionONS-form, `profinite-cup-8-2-3-1-5`):
  -- stated in the exact restrictionONS-derived quotient-instance form the goal's
  -- B-factor `layerRes B ≫ isoGC(restrictionONS B).inv` carries, so the `hBsub2`
  -- substitution fires syntactically (no cross-instance defeq / whnf blowup).
  have hB := tateComposite_eq_isoGC_layerRes_restrictionONS B H U m.toNat
  -- Engine (`agreeRes_all`): the K-level res–cup morphism identity over `G/U`.
  have hEng := agreeRes_all (k := k) (corLayerSubgroup H (U : Subgroup G)) i m
    (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants B (U : Subgroup G))
    (Rep.quotientToInvariants (A ⊗ B : Rep k G) (U : Subgroup G)) (tensorCoeff A B (U : Subgroup G))
  -- Fold the K-level cup coefficient back into a `𝟙`-cup + `funct.map` tail while the
  -- coefficient is still in the syntactic `(resFunctor K.subtype).map …` form (after the
  -- later `rw [key]` the goal carries the unfolded `Rep.ofHom {…}` form and this fails).
  have hbb := tateCup_res_bottomBridge A B H U i m
  -- RUN 71: keep `hEng` in FOLDED form (do NOT `rw [← hbb] at hEng`). RUN 64 split the
  -- engine K-cup coefficient via `rw [← hbb] at hEng`, but that stranded the RHS in the
  -- SPLIT `tateCup_K(𝟙) ≫ funct.map coeff` shape whose coefficient prints as the UNFOLDED
  -- `Rep.ofHom {tensorCoeff …}` form; the re-fold `rw [hbb]` then fails to find a pattern
  -- (machine-checked RUN 71), and the split mismatched the LHS target, which
  -- `tateCup_compatiblePair` produces in FOLDED `tateCup_K((resFunctor K.subtype).map
  -- tensorCoeff)` form. Leaving `hEng` folded makes `key`/`rw [key]` deliver the RHS as
  --   (𝟙 ⊗ₘ isoGC_BU.inv ≫ eqToHom) ≫ (tateRes_A ⊗ₘ tateRes_B)
  --     ≫ tateCup_K(coeff) ≫ eqToHom ≫ isoOCP_AB.hom ≫ funct.map fixedInclRes ≫ isoGC_ABsub,
  -- which (by the interchange law `(𝟙 ⊗ₘ g) ≫ (a ⊗ₘ b) = a ⊗ₘ (g ≫ b)`) is exactly the
  -- form the LHS collapses to after the fold + `tateCup_compatiblePair` iso-cancellation.
  -- `hbb` is still available for the LHS-side re-fold. (Green; verified with `rw [key]`.)
  simp only [Category.assoc]
  -- LHS: rearranged positive-`B` bridge, `layerRes_B ≫ isoGC_B'.inv` as a Tate composite.
  have hBsub2 := (Iso.eq_inv_comp _).mpr hB.symm
  -- Rewrite the standalone `layerRes B` (restrictionONS-form) to a composite ending
  -- in `isoGC(rONS B).hom`, and unfold the negative Tate-restriction factor, BEFORE
  -- any tensor merge or seam.
  have hLayerB := (Iso.comp_inv_eq _).mp hBsub2
  unfold tateLayerRes
  rw [hLayerB]
  -- RUN 42 (no-seam route, RUN 41 pivot): keep the goal uniformly
  -- `restrictionONS`-form; the B-factor `isoGC(res B rONS).hom`/`.inv` now cancel
  -- directly (both restrictionONS) without any seam normalization.
  -- RUN 15 RESTRUCTURE: merge the outer `(negA ⊗ posB)` with the cup's leading
  -- `(𝟙 ⊗ isoGC(rB sub).inv ≫ eqToHom)` IN-SLOT (a plain `tensorHom_comp_tensorHom`,
  -- NOT a whisker), so `isoGC(rB sub).hom ≫ isoGC(rB sub).inv` cancels inside the
  -- positive slot. This sidesteps the X1/X2 whisker-merge wall (RUN 8/11-13): both
  -- isos live in the SAME tensor slot, so no cross-slot `?W` unification is needed.
  simp only [tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.id_comp, Category.assoc, eqToHom_refl]
  erw [Iso.hom_inv_id_assoc]
  -- CHECKPOINT (RUN 15): the X1/X2 whisker-merge wall (RUNs 1-14) is DISSOLVED.
  -- Both sides are now clean `(neg ⊗ pos) ≫ tateCup ≫ eqToHom ≫ ...` composites:
  --   LHS = `(negA ⊗ posB) ≫ tateCup(Rep.quotientToInvariants(res A)sub, Rep.quotientToInvariants(res B)sub,
  --            Rep.quotientToInvariants(res A ⊗ res B)sub, tensorCoeff(res A)(res B)sub) i m
  --          ≫ eqToHom ≫ isoGC(res(A⊗B)? no: res A⊗res B, sub).hom`, where
  --     negA = `tateRes AU ≫ relabelIso_A.hom ≫ funct(i).map fixedInclRes ≫ eqToHom`,
  --     posB = `isoGC(BU).inv ≫ tateRes BU ≫ relabelIso_B.hom
  --              ≫ funct(m).map fixedInclRes ≫ eqToHom`.
  --   RHS = `(tateRes AU ⊗ (isoGC(BU).inv ≫ eqToHom ≫ tateRes BU)) ≫ tateCup_K(res
  --            tensorCoeff) i m ≫ eqToHom ≫ relabelIso_AB.hom
  --            ≫ funct((i+m)).map fixedInclRes ≫ isoGC(res(A⊗B)sub).hom`.
  -- The breakthrough (RUN 15): merge the outer `(negA ⊗ posB)` with the cup's leading
  -- `(𝟙 ⊗ isoGC(rB sub).inv ≫ eqToHom)` IN-SLOT via `erw [tensorHom_comp_tensorHom_assoc]`
  -- (looser transparency crosses the hidden Fintype-instance diff that plain `rw`/`simp`
  -- rejects), then `erw [Iso.hom_inv_id_assoc]` cancels `isoGC(rB sub).hom ≫ .inv`
  -- inside the positive slot. No cross-slot `?W` whisker unification is ever needed.
  --
  -- REMAINING GLUE (see task notes RUN 15). All pieces are now adjacent; the only
  -- residue blocking `tateCup_map_comp` is a per-factor `eqToHom ⋯` (a Fintype-instance
  -- cast on the cup's `(tateCohomologyFunctor _).obj (Rep.quotientToInvariants (res _) sub)` inputs)
  -- sitting between each `funct.map fixedInclRes` and the cup. Route:
  --   1. Absorb/normalize those two input `eqToHom`s (they are pure Fintype casts;
  --      `Subsingleton.elim`/an `erw`-level fold, or push them through the cup via
  --      input-naturality) so the goal reads `(funct(i).map fixedInclRes ⊗
  --      funct(m).map fixedInclRes) ≫ tateCup(Rep.quotientToInvariants(res _)sub, …, tensorCoeff'…)`.
  --   2. `rw [← tateCup_map_comp]` to fold both `fixedInclRes` into the cup coefficient,
  --      then `rw [tensorCoeff_fixedInclRes_naturality A B H U]` and `rw [tateCup_comp_map]`
  --      to push `fixedInclRes_{A⊗B}` onto the RHS output tail.
  --   3. `rw [tateCup_compatiblePair (corLayerEquiv H U) … i m]` with
  --      `cupCoeff_tateLayerRelabelIso_tensorCoeff_id A B H U` to convert the LHS cup to
  --      K-level, and absorb the bottom bridge via `tateCup_res_bottomBridge`.
  --   4. Align residual `tateRes`/`isoOCP`/`eqToHom` degree casts against the RHS,
  --      mirroring the deflation twin finish (Basic.lean ~1560-1700).
  --
  -- RUN 42 CHECKPOINT (no-seam route, RUN 41 pivot). The goal is now the clean,
  -- type-correct post-merge state (both B-factor `isoGC(res B rONS)` cancelled
  -- WITHOUT any seam, so no instances-transparency inconsistency: contrast RUN 41).
  -- LHS = `(negA ⊗ posB) ≫ tateCup(res A/B/A⊗B rONS, tensorCoeff rONS) i m
  --          ≫ eqToHom ≫ isoGC(res A ⊗ res B, rONS, (i+m)).hom` where
  --   negA = `tateRes A_U i ≫ isoOCP(corLayerEquiv, tateLayerRelabelIso A).hom
  --            ≫ funct(i).map fixedInclRes ≫ eqToHom`,
  --   posB = `isoGC(B_U).inv ≫ tateRes B_U ≫ isoOCP(…, tateLayerRelabelIso B).hom
  --            ≫ funct(m).map fixedInclRes ≫ eqToHom ≫ eqToHom`.
  -- RHS = `(tateRes A_U i ⊗ (isoGC(B_U).inv ≫ eqToHom ≫ tateRes B_U m))
  --          ≫ tateCup_K(res tensorCoeff) i m ≫ eqToHom ≫ isoOCP(…, relabel A⊗B).hom
  --          ≫ funct((i+m)).map fixedInclRes ≫ isoGC(res(A⊗B), subgroupOf).hom`.
  -- REMAINING FINISH (see task notes RUN 42): absorb the per-factor `eqToHom`
  -- Fintype/coercion casts sitting between each `funct.map fixedInclRes` and the
  -- cup, THEN fold via `resCup_fixedInclRes_fold_restrictionONS` (landed above,
  -- restrictionONS-form; a plain `rw` of it here hits an `isDefEq` 200000-heartbeat
  -- timeout over those casts — the casts must be cleared or a cancel_epi/mono defeq
  -- route used, mirroring the deflation twin Basic.lean:1560-1700), commute the
  -- A-factor via `tateLayerRelabel_fixedInclRes_commute`, then
  -- `tateCup_compatiblePair (corLayerEquiv H U)` +
  -- `cupCoeff_tateLayerRelabelIso_tensorCoeff_id` + `tateCup_res_bottomBridge`.
  -- RUN 44: normalize the negative/positive tensor factors to whisker (`▷`/`◁`)
  -- form, the exact checkpoint the proven deflation twin
  -- (`profiniteLayerCup_deflation_square_id`, Basic.lean ~1560-1700) operates on
  -- for its `cancel_epi` finish. First `eqToHom_trans` collapses the B-slot's two
  -- adjacent degree/`subgroupOf↔rONS` casts into a single `eqToHom` (both slots are
  -- now uniform `… ≫ funct.map fixedInclRes ≫ eqToHom`), then `tensorHom_def` +
  -- whisker distribution turns `(negA ⊗ posB) ≫ tateCup` into a `▷`/`◁` chain.
  -- RUN 50 BREAKTHROUGH (supersedes the RUN 9 "diamond is unrewritable" verdict that
  -- motivated deps -5/-6). The `restrictionONS`↔`subgroupOf` H-quotient instance
  -- "diamond" that blocked RUNs 1-49 is NOT unrewritable after all: the object/rep
  -- seams are `rfl` (so the two forms are genuinely defeq), and — crucially — after
  -- the `tensorHom_def`/whisker distribution has been UNDONE (we stay in folded
  -- `⊗ₘ` form here, NOT whisker form), `simp only [fixedRep_restrictionONS_rep_seam]`
  -- rewrites the `restrictionONS`-form `Rep.quotientToInvariants` argument EVERYWHERE it occurs in
  -- the goal — inside the cup's coefficient objects, the negative/positive tensor
  -- factors, AND the whiskered/tensored cohomology objects — collapsing the whole
  -- LHS to a single uniform `subgroupOf`-form. (RUN 9 tested this only inside iso
  -- `.inv` subterms in whisker form, where the dependent-instance motive fails; in
  -- folded form on the standalone `Rep.quotientToInvariants` objects it fires cleanly.)
  -- `tensorCoeff_restrictionONS_seam` likewise normalizes the cup's coefficient map.
  simp only [fixedRep_restrictionONS_rep_seam, tensorCoeff_restrictionONS_seam]
  -- CHECKPOINT (RUN 50): the goal is now uniform `subgroupOf`-form, folded:
  --   LHS = ((tateRes A_U i ≫ isoOCP_A.hom ≫ (funct i).map fixedInclRes ≫ eqToHom_A)
  --          ⊗ₘ (isoGC(B_U).inv ≫ tateRes B_U m ≫ isoOCP_B.hom
  --                ≫ (funct m).map fixedInclRes ≫ eqToHom_B))
  --        ≫ tateCup(Rep.quotientToInvariants(res A/B/A⊗B) subgroupOf, tensorCoeff(res) subgroupOf) i m
  --        ≫ eqToHom ≫ isoGC(res A ⊗ res B subgroupOf, (i+m)).hom
  --   RHS = tateRes A_U i ▷ gc(B_U)_m ≫ (K-cup, already reduced by hEng/hABsub)
  --        ≫ eqToHom ≫ isoOCP_AB.hom ≫ (funct (i+m)).map fixedInclRes
  --        ≫ isoGC(res(A⊗B) subgroupOf, (i+m)).hom
  -- The eqToHom_A / eqToHom_B are now PURE Fintype casts (the coercion component of
  -- the diamond is gone), so they slide before `fixedInclRes` via
  -- `tateCohomologyFunctor_map_fintype_eqToHom` (its RUN-20 CAVEAT no longer applies
  -- — there is no coercion to force). RUN-51 FINISH (mirror the twin
  -- `profiniteLayerCup_deflation_square_id`, Basic.lean:1560-1700, now UNBLOCKED):
  --   1. Slide eqToHom_A/eqToHom_B before their `fixedInclRes` (fintype-eqToHom lemma),
  --      so both `(funct _).map fixedInclRes` sit adjacent to the cup.
  --   2. `rw [resCup_fixedInclRes_fold A B H U i m]` (subgroupOf-form; the goal is now
  --      subgroupOf, so the folded-form lemma matches) to fold both inclusions into
  --      the cup coefficient, exposing `tateCup(res rqm, resFunctor(rqm).map tensorCoeff)
  --      ≫ (funct (i+m)).map fixedInclRes_{A⊗B}`.
  --   3. `rw [tateCup_compatiblePair (corLayerEquiv H U) … (tateLayerRelabelIso …)
  --      (cupCoeff_tateLayerRelabelIso_tensorCoeff_id A B H U) i m]` + `tateCup_res_bottomBridge`
  --      to convert the rqm-restricted cup to the K-cup conjugated by isoOCP.
  --   4. Cancel the A-factor relabel prefix (isoOCP_A / tateRes_A) against the RHS via
  --      `cancel_epi`/`reassoc_of%` and align the trailing isoOCP_AB/eqToHom degree
  --      casts with `tateCohomologyIsoOfCompatiblePair_eqToHom_cast`, exactly as the
  --      twin does. The whiskered-object mismatch (Z_A subgroupOf vs Y_A res_K) that
  --      would block a naive `cancel_epi` is resolved once step 3 pushes isoOCP_A
  --      through the cup (the twin handles the analogous `deflA` factor identically).
  --
  -- RUN 57 CHECKPOINT (live-route entry point, machine-checked GREEN). The former
  -- goal-side `rw [hABsub]`/`rw [reassoc_of% hEng]` (which K-reduced the RHS INTO the
  -- goal and stranded the whnf-exploding eqToHom, RUN 53's proven dead end) are
  -- REMOVED. The RHS is now the untouched level-`U` cup `≫ eqToHom ≫ isoGC(A⊗B U).hom
  -- ≫ layerRes (A⊗B)`, the shape the twin's `cancel_epi` finish operates on. hAB/
  -- hABsub/hB/hEng/hBsub2/hI2/hN2 are all in scope; the LHS is uniform subgroupOf and
  -- fully seam-collapsed.
  --
  -- RUN 60 CHECKPOINT (refutes RUN 59's line-866-unfold diagnosis; pins the true
  -- wall). This run REMOVED the former `simp only [tateCohomology,
  -- _root_.tateCohomology]` unfold that used to sit before the two `erw` merges
  -- (old lines 866-870): the merges are GREEN without it, so the per-factor
  -- `(funct _).map fixedInclRes ≫ eqToHom` casts now stay in FOLDED form (RUN 59's
  -- "route A" prerequisite). But the fintype-slide STILL fails — machine-checked
  -- this run: `simp only [tateCohomologyFunctor_map_fintype_eqToHom]` = "no progress";
  -- `erw [tateCohomologyFunctor_map_fintype_eqToHom hI2 (instFintypeQuotientSubgroupOf
  -- (H:=H) U) fixedInclRes i]` (BOTH fintypes concrete) = whnf 200000-heartbeat timeout;
  -- `obtain rfl : instFintypeQuotientSubgroupOf (H:=H) U = hI2 := Subsingleton.elim _ _`
  -- compiles but `simp only [eqToHom_refl]` after it = "no progress".
  -- ROOT CAUSE (new, via pp.explicit trace of the goal): each per-factor `eqToHom`
  -- bridges MIXED forms — its SOURCE is `(_root_.tateCohomologyFunctor ft2 i).obj Y`
  -- (`.obj` form, `ft2 = instFintypeQuotientSubgroupOf`, the codomain of
  -- `(funct ft2 i).map fixedInclRes`) while its TARGET is the cup input
  -- `tateCohomology Y i` (direct-abbrev form, `ft1 =
  -- instFintypeQuotientOpenNormal (restrictionONS H U)`, baked directly — NOT via the
  -- hI2 fvar — by `profiniteLayerCup … (restrictionONS H U)`). The `.obj`-form slide
  -- lemma `tateCohomologyFunctor_map_fintype_eqToHom` finds no pattern (its `hY` is
  -- `.obj = .obj`, but the goal's eqToHom target is direct-abbrev), and any defeq
  -- reconciliation (`erw`, coercion) explodes at `whnf` reducing `.obj` through the
  -- functor def + `tateCohomology` abbrev over the heavy `tateComplex`.
  -- Only a DEFEQ-tolerant finish (twin `cancel_epi`/`reassoc_of% key`, Basic.lean
  -- 1548-1620) — which threads each `eqToHom` as defeq-`𝟙` and never syntactically
  -- rewrites it — can cross this. See task notes RUN 60.
  -- RUN 61: twin-mirror finish (profiniteLayerCup_deflation_square_id, Basic.lean 1489-1620).
  -- Build `key` by post-composing `hEng` (the well-typed hypothesis side; no goal-side
  -- rewrite, avoiding RUN 53's whnf explosion) with the target relabel/coeff tail so that
  -- `key`'s LHS becomes `tateCup_U ≫ tateRes_AB ≫ isoOCP_AB ≫ funct.map fixedInclRes ≫ isoGC_ABsub`,
  -- i.e. (via hABsub) `tateCup_U ≫ eqToHom ≫ isoGC_ABU.hom ≫ layerRes_AB`, matching the goal RHS tail.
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
  -- Slide the degree-cast `eqToHom` past `tateRes_AB`, then fold the target bridge `hAB`
  -- (`tateRes_AB ≫ isoOCP_AB ≫ funct.map fixedInclRes = isoGC_ABU.hom ≫ layerRes_AB ≫ isoGC_ABsub.inv`)
  -- so `key`'s LHS becomes exactly the goal RHS tail `tateCup_U ≫ eqToHom ≫ isoGC_ABU.hom ≫ layerRes_AB`.
  rw [reassoc_of% (eqToHom_naturality (fun n => tateRes (Rep.quotientToInvariants (A ⊗ B : Rep k G) (U : Subgroup G))
        (corLayerSubgroup H (U : Subgroup G)) n) hdeg)] at key
  simp only [Category.assoc] at key hABsub
  rw [← hABsub] at key
  -- `key : tateCup_U ≫ eqToHom ≫ isoGC_ABU.hom ≫ layerRes_AB = engine_RHS`.
  -- Fold the target-bridge+engine into the goal RHS (matches syntactically; no whnf blowup).
  rw [key]
  -- RUN 61 REDUCTION (machine-checked): the target bridge `hAB`
  -- (`isoGC_ABU.hom ≫ layerRes_AB` as a Tate composite) and the finite restriction
  -- engine `hEng = agreeRes_all` (`tateCup_U ≫ tateRes_AB = (tateRes_A ⊗ tateRes_B) ≫ tateCup_K`)
  -- are now BOTH discharged and folded into the goal via `key` (no goal-side whnf blowup,
  -- contra RUN 53 — `key` is built by post-composing the well-typed `hEng`). The remaining
  -- obligation is the pure negative/positive-factor CUP-TRANSPORT core:
  --   (fA ⊗ₘ fB) ≫ tateCup_sub ≫ eqToHom ≫ isoGC(res A ⊗ res B, subgroupOf).hom
  --     = (𝟙 ⊗ₘ (isoGC_BU.inv ≫ eqToHom)) ≫ (tateRes_A ⊗ₘ tateRes_B)
  --         ≫ tateCup_resfunctor ≫ eqToHom ≫ isoOCP_AB.hom ≫ funct.map fixedInclRes
  --         ≫ isoGC(res(A⊗B), subgroupOf).hom
  -- where fA/fB apply the relabel isos (`isoOCP_A/B = tateCohomologyIsoOfCompatiblePair
  -- (corLayerEquiv …)`) + `fixedInclRes` BEFORE the H-subgroupOf cup `tateCup_sub`, and
  -- the RHS applies the K-level cup `tateCup_resfunctor` then the relabel/incl AFTER.
  -- This is exactly the group-relabel + coeff-functoriality step handled by
  -- `tateCup_compatiblePair (corLayerEquiv H U)` with
  -- `cupCoeff_tateLayerRelabelIso_tensorCoeff_id` + `tateCup_res_bottomBridge`
  -- + `resCup_fixedInclRes_fold` (mirror of the deflation twin's residual after its own
  -- `key`, Basic.lean 1580-1620). Deferred to the strictly-smaller child.
  --
  -- RUN 64 (machine-checked advance over the RUN-60 wall). ROOT-CAUSE FIX: the
  -- `Fintype ↥(corLayerSubgroup H U)` instance-diamond that blocked every route-B
  -- helper for ~60 runs is now dissolved at the source. `tateCup_res_bottomBridge`
  -- previously BAKED `Fintype.ofFinite _` into its statement, so its `tateCup (G := ↥K)`
  -- carried a raw `Fintype.ofFinite _` term while the goal/`hEng` cups carry the local
  -- `haveI this : Fintype ↥K` fvar (from `agreeRes_all`'s `[Finite ↥H]` binder). These
  -- are defeq but NOT syntactically equal, so `rw`/`erw`/`simp only [← …]` all reported
  -- "no pattern / unused" (verified this run). FIX: `tateCup_res_bottomBridge` now takes
  -- `[hUN : (U).Normal] [Finite ↥(corLayerSubgroup H U)]` as instance binders, so applied
  -- in-context it resolves to the SAME local `this` fvar the cups carry — and
  -- `rw [← hbb] at hEng` FIRES (was the RUN-60 wall). This splits the RHS K-cup coefficient:
  -- `hEng` RHS became `(tateRes_A ⊗ₘ tateRes_B) ≫ tateCup_K(𝟙) ≫ funct.map((resFunctor
  -- K.subtype).map (tensorCoeff A B U))`, folded into the goal via `key`.
  -- REMAINING (strictly smaller): the LHS still needs `resCup_fixedInclRes_fold` (peel the
  -- per-factor `eqToHom` casts out from between `funct.map fixedInclRes` and `tateCup_sub`
  -- via whisker_exchange, re-merge to `⊗ₘ` form, then fold) to reach the rqm-form cup;
  -- then `tateCup_compatiblePair (corLayerEquiv H U)` (hφ =
  -- `cupCoeff_tateLayerRelabelIso_tensorCoeff_id`) converts the LHS rqm-cup to the K-cup,
  -- and `tateLayerRelabel_fixedInclRes_commute` pushes `fixedInclRes_{A⊗B}` to the tail.
  -- RUN 71 (RHS now FOLDED — supersedes the RUN-64 split). The `rw [← hbb] at hEng` line
  -- was DROPPED above, so `rw [key]` now delivers the RHS in the FOLDED coefficient form
  -- `tateCup_K(coeff)` (machine-checked live goal), matching the form `tateCup_compatiblePair`
  -- produces from the LHS. FULL CLEAN REDUCTION CHAIN (derived + machine-checked as far as
  -- the eqToHom wall; the ONLY remaining obstruction is the per-factor cast, everything else
  -- collapses):
  --   LHS = (fA ⊗ₘ fB) ≫ tateCup_sub ≫ eqToHom ≫ isoGC_ABsub, where
  --     fA = tateRes_A ≫ isoOCP_A.hom ≫ (funct i).map fixedInclRes ≫ eqToHom_A,
  --     fB = isoGC_BU.inv ≫ tateRes_B ≫ isoOCP_B.hom ≫ (funct m).map fixedInclRes ≫ eqToHom_B.
  --   RHS = (𝟙 ⊗ₘ isoGC_BU.inv ≫ eqToHom) ≫ (tateRes_A ⊗ₘ tateRes_B)
  --           ≫ tateCup_K(coeff) ≫ eqToHom ≫ isoOCP_AB.hom ≫ (funct (i+m)).map fixedInclRes
  --           ≫ isoGC_ABsub.
  -- (1) resCup_fixedInclRes_fold:
  --     (mA ⊗ₘ mB) ≫ tateCup_sub = tateCup_rqm ≫ funct.map fixedInclRes_{A⊗B}.
  -- (2) tateCup_compatiblePair (corLayerEquiv H U) with cupCoeff_tateLayerRelabelIso_tensorCoeff_id:
  --     tateCup_rqm = (isoOCP_A.inv ⊗ₘ isoOCP_B.inv) ≫ tateCup_K(coeff) ≫ isoOCP_AB.hom.
  --     ⇒ (isoOCP_A.hom ⊗ₘ isoOCP_B.hom) ≫ (mA ⊗ₘ mB) ≫ tateCup_sub
  --         = tateCup_K(coeff) ≫ isoOCP_AB.hom ≫ funct.map fixedInclRes_{A⊗B}  (isos cancel).
  -- (3) interchange law `(𝟙 ⊗ₘ g) ≫ (a ⊗ₘ b) = a ⊗ₘ (g ≫ b)` reconciles the tensor prefixes.
  --   ⇒ LHS core = RHS core, modulo the degree `eqToHom` casts
  --     (tateCohomologyIsoOfCompatiblePair_eqToHom_cast) — exactly the twin's residual.
  -- SOLE OBSTRUCTION (machine-checked ~70 runs; RUN 71 reconfirmed): step (1) cannot be
  -- `rw`/`erw`-applied because the two per-factor `eqToHom_A/eqToHom_B` sit between
  -- `(funct _).map fixedInclRes` and `tateCup_sub`, and are NOT `eqToHom rfl`: their endpoints
  -- are DEFEQ but syntactically distinct (a `QuotientGroup.Quotient.group` instance diamond on
  -- `↥H ⧸ (H∩U)`, subgroupOf-Normal path vs restrictionONS/ONS path — RUN 69). Because
  -- `eqToHom h` is `Eq.rec (𝟙) h` and `h` is a non-`rfl` proof term, it does NOT reduce to `𝟙`
  -- even though its endpoints are defeq, so `eqToHom_refl`/`simp` cannot clear it and the fold /
  -- `tateLayerRelabel_fixedInclRes_commute` `rw`s find no pattern (RUN 70). The ONLY route that
  -- crosses it is the twin-mirror WHOLESALE `cancel_epi`/`reassoc_of% key` finish
  -- (profiniteLayerCup_deflation_square_id, Basic.lean 1489-1620), which threads each such
  -- eqToHom as defeq-`𝟙` and never syntactically rewrites it; the extra per-factor
  -- `fixedInclRes` (absent in the twin) is handled by `tateLayerRelabel_fixedInclRes_commute`
  -- INSIDE the whisker chain AFTER cancel_epi removes the diamond-bearing prefix. ~100-line
  -- dedicated finish; see task notes RUN 66-71.
  -- FACT-1: instance-substitution `cases` DELETED — no competing instance remains.
  -- Force the A-factor relabel iso's `Fintype ↥K` to the SAME raw `Fintype.ofFinite _`
  -- term baked into `tateLayerRes` (TateRestrictionLimit.lean:116), so the commute `rw`
  -- matches the goal (the canonical `instFintypeCorLayerSubgroup` is a DIFFERENT syntactic
  -- term — an architectural K-Fintype diamond; `tateLayerRes` is upstream of the canonical
  -- instance so it cannot reference it). See RUN 77 notes.
  have hcA := tateLayerRelabel_fixedInclRes_commute A H U i
  rw [reassoc_of% hcA]
  have hcB := tateLayerRelabel_fixedInclRes_commute
    B H U (m.toNat : ℤ)
  rw [reassoc_of% hcB]
  have hcp := CFT.Cup.tateCup_compatiblePair (corLayerEquiv H (U : Subgroup G))
    (Rep.res (corLayerEquiv H (U : Subgroup G)).symm.toMonoidHom
      (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H)))
    (Rep.res (corLayerEquiv H (U : Subgroup G)).symm.toMonoidHom
      (Rep.quotientToInvariants (Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H)))
    (Rep.res (corLayerEquiv H (U : Subgroup G)).symm.toMonoidHom
      (Rep.quotientToInvariants (Rep.res H.subtype A ⊗ Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H)))
    (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H))
    (Rep.quotientToInvariants (Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H))
    (Rep.quotientToInvariants (Rep.res H.subtype A ⊗ Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H))
    (resResSymmIso (corLayerEquiv H (U : Subgroup G))
      (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H)))
    (resResSymmIso (corLayerEquiv H (U : Subgroup G))
      (Rep.quotientToInvariants (Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H)))
    (resResSymmIso (corLayerEquiv H (U : Subgroup G))
      (Rep.quotientToInvariants (Rep.res H.subtype A ⊗ Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H)))
    ((Rep.resFunctor (corLayerEquiv H (U : Subgroup G)).symm.toMonoidHom).map
      (tensorCoeff (Rep.res H.subtype A) (Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H)))
    (tensorCoeff (Rep.res H.subtype A) (Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H))
    (cupCoeff_resResSymmIso_tensorCoeff_id A B H U) i m
  erw [hcp]
  simp only [Category.assoc]
  -- RUN 79 CHECKPOINT (machine-checked forward advance over RUN 78's folded state).
  -- Machine-checked NEGATIVE result pinning the RUN-78 residual route: the folded-`⊗ₘ`
  -- interchange the RUN-78 note proposed ("reassociate and cancel the three isoOCP isos
  -- across the `⊗ₘ`") does NOT work — `rw [tensorHom_comp_tensorHom_assoc]` on the LHS
  -- tensor-combine `(fA ⊗ₘ fB) ≫ (oA.inv ⊗ₘ oB.inv)` hits a `(deterministic) timeout at
  -- `isDefEq`, 200000 heartbeats` (the per-factor eqToHom instance-diamond forces a whnf
  -- unification over the heavy cohomology objects). CONCLUSION: the finish must stay in
  -- WHISKER (`▷`/`◁`) form — exactly as the proven twin `profiniteLayerCup_deflation_square_id`
  -- (Basic.lean 1548-1620) does — where the cancellations proceed via `whisker_exchange` /
  -- `hom_inv_whiskerRight` and never trigger the folded-`⊗ₘ` isDefEq blowup.
  -- The `simp only` below normalizes both sides to that whisker form (machine-checked
  -- green); the goal now matches the twin's cancel-finish entry shape.
  simp only [Category.assoc, MonoidalCategory.tensorHom_def,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight]
  -- REMAINING (twin-mirror whisker finish; see task notes RUN 79):
  -- (a) The per-factor `eqToHom_A`/`eqToHom_B` are CONFIRMED non-`rfl` (machine-checked:
  --     `eqToHom_refl` reports "unused" here) — they are `QuotientGroup.Quotient.group`
  --     instance diamonds on `↥H ⧸ ((U).subgroupOf H)` (subgroupOf-Normal witness vs the
  --     restrictionONS/ONS witness), hence DEFEQ to `𝟙` (the `Normal` arg is a `Prop`,
  --     proof-irrelevant) but syntactically distinct. They must be THREADED as defeq-`𝟙`
  --     through a final `convert`/`exact` (NOT `rw`/`simp`-cleared) — this is precisely the
  --     twin's `reassoc_of% key` + `cancel_epi` discipline.
  -- (b) `whisker_exchange` to align the A-factor `oA.hom ▷ _ … oA.inv ▷ _` whiskerings and
  --     the B-factor `_ ◁ oB.hom … _ ◁ oB.inv`, then `hom_inv_whiskerRight` /
  --     `Iso.hom_inv_id` to cancel each `isoOCP'` (`resResSymmIso`) prefix against the
  --     `.inv` `tateCup_compatiblePair` introduced (defeq-threading the eqToHom in between).
  -- (c) Fold `(funct _).map (resLayerCoeffK A/B)` into the cup coefficient (tateCup input
  --     naturality) so the LHS `tateCup_KsymmC` (over `Res_{e.symm}` objects) reconciles
  --     with the RHS `tateCup_Ksub` (over `Res_{K.subtype}` objects) via
  --     `tateCup_res_bottomBridge A B H U i m` + `tateCup_comp_map`.
  -- (d) Push the RHS tail `oAB(tateLayerRelabelIso).hom ≫ funct.map fixedInclRes` to the
  --     `resResSymmIso` shape via `tateLayerRelabel_fixedInclRes_commute (A⊗B) H U (i+m)`,
  --     then align the trailing degree `eqToHom` with
  --     `tateCohomologyIsoOfCompatiblePair_eqToHom_cast` and close by `convert rfl` (defeq).

  -- RUN 78 MACHINE-CHECKED ADVANCE (compatiblePair group-relabel conjugation applied).
  -- The goal's H-side `subgroupOf`-form cup `tateCup_sub` has now been conjugated into
  -- the K-side cup via `CFT.Cup.tateCup_compatiblePair (corLayerEquiv H U)`, fed by the
  -- newly-landed `hφ` helper `cupCoeff_resResSymmIso_tensorCoeff_id` (stated in the
  -- `resResSymmIso` form so the introduced `.inv` legs line up with the RUN-77
  -- per-factor `isoOCP'` prefixes). `erw` (not `rw`) is required because the goal cup's
  -- `((U).subgroupOf H).Normal` proof term is the restrictionONS-package witness while
  -- `hcp` carries the pinned `(U.isNormal').subgroupOf H` witness — defeq by proof
  -- irrelevance, so `erw` crosses it in one step (no whnf blowup; the reducibility used
  -- is only Prop-irrelevance on `Normal`).
  -- REMAINING (twin-mirror finish, Basic.lean 1560-1620): (1) reassociate and cancel the
  -- three `tateCohomologyIsoOfCompatiblePair (corLayerEquiv) (resResSymmIso _)` isos —
  -- each factor's `isoOCP'.hom ≫ eqToHom_X` meets the introduced `isoOCP'.inv` across the
  -- `⊗ₘ` (thread each per-factor `eqToHom_X` degree/instance cast as defeq-𝟙 via
  -- `cancel_epi`/`reassoc`, NOT syntactic rewrite — see parent RUN 60/71); (2) apply
  -- `tateLayerRelabel_fixedInclRes_commute (A ⊗ B) H U (i+m)` to the RHS tail
  -- `isoOCP_AB(tateLayerRelabelIso).hom ≫ funct.map fixedInclRes` turning it into
  -- `funct.map (resLayerCoeffK (A⊗B)) ≫ isoOCP_AB(resResSymmIso).hom`, matching the LHS
  -- tail; (3) reconcile the two K-cups (LHS pairing `Res_{e.symm}(tensorCoeff sub)` +
  -- coeffs `Res_{e.symm}(Rep.quotientToInvariants res _ sub)`, RHS pairing `Res_K(tensorCoeff A B U)` +
  -- coeffs `Res_K(Rep.quotientToInvariants _ U)`) via `resLayerCoeffK` coefficient naturality of `tateCup`
  -- (`tateCup_comp_map`) + `tateCup_res_bottomBridge A B H U i m`; (4) align the trailing
  -- degree `eqToHom` casts with `tateCohomologyIsoOfCompatiblePair_eqToHom_cast` and a
  -- `slice`/`whisker_exchange` cleanup, exactly as the deflation twin does. See task
  -- notes RUN 78.
  -- RUN 77 MACHINE-CHECKED ADVANCE (breaks the ~77-run `eqToHom` wall). Both per-factor
  -- `fixedInclRes`-commutes now FIRE via `tateLayerRelabel_fixedInclRes_commute`, which was
  -- given explicit named `[hHfin]`/`[hKfin]` Fintype binders (RUN-64 pattern). The residual
  -- rw-no-pattern for ~15 runs was a MULTI-instance diamond, now fully isolated:
  --  * A-factor (from `tateLayerRes`, TateRestrictionLimit.lean:116, UPSTREAM of the
  --    canonical instances) bakes RAW `Fintype.ofFinite _` (K) + `instFintypeQuotientSubgroupOf`
  --    (H-quot);
  --  * B-factor (from `tateComposite_eq_isoGC_layerRes_restrictionONS`, DOWNSTREAM) uses the
  --    canonical `instFintypeCorLayerSubgroup` (K) + `instFintypeQuotSubgroupOf` (H-quot).
  -- Passing each factor's exact instance terms makes both commute `rw`s match. The A/B
  -- factors are now `tateRes ≫ funct.map (resLayerCoeffK _) ≫ isoOCP'(resResSymmIso).hom ≫ eqToHom`
  -- (fixedInclRes commuted OFF the diamond-bearing prefix). REMAINING: `tateCup_compatiblePair
  -- (corLayerEquiv H U)` (hφ = `cupCoeff_tateLayerRelabelIso_tensorCoeff_id`) conjugates
  -- `tateCup_sub` into the K-cup so the `isoOCP'` prefixes cancel, then `tateCup_res_bottomBridge`
  -- + degree-cast alignment (`tateCohomologyIsoOfCompatiblePair_eqToHom_cast`) as in the twin
  -- (Basic.lean 1560-1620). NB compatiblePair/bottomBridge will need the same explicit
  -- Fintype-binder discipline where diamonds recur. See task notes RUN 77.
  -- RUN 83 FORWARD CHECKPOINT (machine-checked). Apply the AB-factor `fixedInclRes`-commute
  -- `hcAB` (RUN-79 step (c)/(d)) to the RHS relabel/inclusion tail. This turns the RHS
  -- `(oAB(tateLayerRelabelIso (A⊗B))).hom ≫ funct.map fixedInclRes` (positions 8-9 of the
  -- whisker-normalised RHS chain) into `funct.map (resLayerCoeffK (A⊗B)) ≫
  -- oAB'(resResSymmIso (res(A⊗B) sub)).hom`, i.e. the RHS sink now ends
  -- `… ≫ oAB'(resResSymm).hom ≫ isoGC(res(A⊗B) sub).hom`, matching the LHS sink shape
  -- `… ≫ oAB'(resResSymm).hom ≫ eqToHom_deg ≫ isoGC(res A⊗res B sub).hom`.
  -- KEY TECHNIQUE (breaks the RUN-79..82 wall on this step): `hcAB` is elaborated UPSTREAM
  -- (right after `hAB`, before the `cases Subsingleton.elim`) so its `Fintype` instances are
  -- the exact synthesised terms baked into the goal's AB relabel iso (which descends from
  -- `hAB`/`hABsub` via `key`); the `cases` substitutes them uniformly in both. A direct
  -- `rw [hcAB]`/guessed-binder `rw` gives "no pattern" (right-assoc); `reassoc_of% hcAB`
  -- and `erw` both whnf-explode over the heavy AB objects; `slice_rhs 8 9 => rw [hcAB]`
  -- localises the motive to positions 8-9 and rewrites without the whnf blowup.
  slice_rhs 8 9 => rw [hcAB]
  -- RUN 87 FORWARD CHECKPOINT (machine-checked; first non-no-op .lean advance since RUN 83).
  -- The RUN-80/81/82 wall was: the per-factor `eqToHom_A`/`eqToHom_B` sit as `eqToHom ⋯ ▷ Z`
  -- / `Z ◁ eqToHom ⋯` WHISKERED legs between the `oX'.hom`/`oX'.inv` relabel-iso legs, and
  -- `whisker_exchange` cannot cross them (their ▷/◁ object endpoints are Fintype-DATA-diamond
  -- forms that do not syntactically match the flanking ◁/▷ objects). NEW machine-checked NR
  -- this run: even an explicit `rw [whisker_exchange]` (not just `simp only`) reports
  -- "did not find an occurrence of the pattern" at that boundary — confirming the mismatch is
  -- at `rw`'s keyed-unification level, not merely the simp discrimination tree.
  -- The fix landed here: Mathlib's `@[simp]` lemmas `whiskerLeft_eqToHom`
  -- (`X ◁ eqToHom f = eqToHom (congr_arg₂ tensorObj rfl f)`) and `eqToHom_whiskerRight`
  -- (`eqToHom f ▷ Z = eqToHom (congr_arg₂ tensorObj f rfl)`) rewrite the diamond-carrying
  -- WHISKERED eqToHoms into PLAIN eqToHoms on the tensor objects (machine-checked: all three
  -- per-factor whiskered casts fold). The subsequent twin-mirror cancellation `simp only`
  -- then clears the RHS leading `𝟙 ▷ _` identity leg.
  --
  -- RUN 88 FORWARD CHECKPOINT (machine-checked; supersedes the RUN-87 fold-to-plain step).
  -- NEW NEGATIVE RESULT: RUN-87's recommended fold of the per-factor prefix legs via
  -- `← comp_whiskerRight` / `← whiskerLeft_comp` is a strict NO-OP on the RIGHT-associated
  -- whisker chain — those lemmas' LHS pattern `?f ▷ Z ≫ ?g ▷ Z` never appears as a subterm
  -- once the run of same-side legs is followed by an opposite-side (`◁` after `▷`) leg or the
  -- cup, because each `≫`'s right operand is a longer chain rather than a bare whisker
  -- (machine-checked this run). THE FIX (key technique): the `@[reassoc]`-generated
  -- `_assoc` variants `← comp_whiskerRight_assoc` (`f ▷ Z ≫ g ▷ Z ≫ h = (f ≫ g) ▷ Z ≫ h`)
  -- and `← whiskerLeft_comp_assoc` DO match the right-associated chain and fold each
  -- per-factor prefix into a SINGLE whisker-of-composite leg, keeping the per-factor
  -- `eqToHom_A`/`eqToHom_B` casts INSIDE the composite (contrast RUN-87's fold-to-plain,
  -- which stranded them as separate legs). Result state (recaptured, task notes RUN 88):
  --   LHS = `(tateRes A ≫ funct.map(resLayerCoeffK A) ≫ oA'.hom ≫ eqToHom_A) ▷ GC(B)`
  --         `≫ TC(res A) i ◁ ((isoGC B).inv ≫ tateRes B ≫ funct.map(resLayerCoeffK B) ≫`
  --         `   oB'.hom ≫ eqToHom_B)`
  --         `≫ (oA'.inv ▷ TC(res B) m ≫ TC(Res_symm res A) i ◁ oB'.inv ≫ tateCup_Ksymm`
  --         `   ≫ oAB'.hom) ≫ eqToHom_deg ≫ isoGC(res A ⊗ res B).hom`
  --   RHS = `TC(A) i ◁ ((isoGC B).inv ≫ eqToHom) ≫ tateRes A ▷ TC(B) m`
  --         `≫ TC(res A) i ◁ tateRes B ≫ tateCup_Ksub ≫ eqToHom`
  --         `≫ funct.map(resLayerCoeffK (A⊗B)) ≫ oAB''.hom ≫ isoGC(res(A⊗B)).hom`
  -- This is the exact grouped-prefix entry state the twin's preIso/cancel_epi finish
  -- operates on (Basic.lean ~1544): the two per-factor prefix whiskers are now single legs
  -- ready to be packaged as `whiskerRightIso`/`whiskerLeftIso` of the honest
  -- prefix ISOs after the cup-object reconciliation (RUN-86 obstruction (B)) is applied.
  simp only [MonoidalCategory.id_whiskerRight, Category.id_comp]
  simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.comp_whiskerRight,
    ← MonoidalCategory.whiskerLeft_comp]
  -- REMAINING (from this RUN-87 checkpoint; goal recaptured in task notes RUN 87).
  -- The five plain `eqToHom ⋯` casts (pos-4 A-factor, pos-9 B-factor, pos-14 degree, and
  -- their RHS counterparts) are now ordinary morphisms interleaved with the relabel-iso legs
  -- `oA'.hom`(pos3 ▷) / `oA'.inv`(pos10 ▷) and `oB'.hom`(pos8 ◁) / `oB'.inv`(pos11 ◁) and the
  -- two cups. `whisker_exchange` STILL cannot cancel `oA'.hom ▷`–`oA'.inv ▷` because a plain
  -- `eqToHom` (pos4) now sits between them with nothing to exchange against. The correct
  -- finish (RUN-82/86 binding route, now sharper): package each per-factor prefix
  -- `oX'.hom ▷/◁ … ▫ eqToHom_X` into an honest `whiskerRightIso`/`whiskerLeftIso`
  -- (`whiskerRightIso (oX' ⪡ eqToIso h_X) Z`, folding the ADJACENT same-side legs with
  -- `← comp_whiskerRight` / `← whiskerLeft_comp`), build `preIso` from those iso prefixes,
  -- `rw [← cancel_epi preIso.hom]`, and discharge the eqToHom casts only at the Fintype-
  -- independent `isoGC` sink (degree i+m ≥ 1). Cup reconciliation (LHS `tateCup_Ksymm` vs
  -- RHS `tateCup_Ksub`) via `hbb`/`tateCup_comp_map` is orthogonal (RUN 86 (B)).
  -- REMAINING (from this RUN-83 checkpoint; the two sides now share the `oAB'(resResSymm).hom`
  -- ≫ isoGC sink shape modulo (i) the coefficient-rep mismatch `res(A⊗B)` (RHS) vs
  -- `res A ⊗ res B` (LHS) — bridge by the monoidal-`Rep.res` iso / `fixedInclRes` — and
  -- (ii) the two remaining cups: LHS `tateCup_Ksymm` over `Res_{e.symm}(res _ sub)` with coeff
  -- `(resFunctor e.symm).map (tensorCoeff (res A)(res B) sub)` vs RHS `tateCup_sub` over
  -- `Res_{K.subtype}(Rep.quotientToInvariants _ U)` with folded `Rep.ofHom{tensorCoeff A B U}` — reconcile via
  -- `tateCup_res_bottomBridge` (`hbb`) + `tateCup_comp_map` coefficient naturality; then the
  -- per-factor Fintype `eqToHom`s (A/B/deg) are THREADED and absorbed at the common isoGC
  -- sink per RUN-82's corrected route (NOT reduced — they are Fintype-DATA casts between
  -- non-defeq objects). See task notes RUN 83.
  -- RUN 90 FORWARD CHECKPOINT (machine-checked; first non-no-op .lean advance since RUN 88).
  -- Obstruction (B), step 1: pull the RHS trailing degree `eqToHom` PAST the
  -- `funct.map (resLayerCoeffK (A ⊗ B))` leg so the functor lands at degree `i + m`
  -- (matching the RHS cup output degree) instead of `(i + m).toNat`. This is the
  -- degree-cast naturality `tateCohomologyFunctor_map_eqToHom` (CFT/Cup/TateUniqueness.lean),
  -- applied via `slice_rhs 5 6` with EXPLICIT args `(resLayerCoeffK (A ⊗ B) H U) hdeg`
  -- (`hdeg : i + m = ↑(i + m).toNat`, in scope). KEY: the explicit args are REQUIRED --
  -- a bare `rw [← tateCohomologyFunctor_map_eqToHom]` leaves the implicit `h : a = b`
  -- as a metavariable (the goal's raw `eqToHom ⋯` does not syntactically expose the
  -- lemma's `eqToHom (congrArg (tateCohomology _) h)` form), so `conv`/`slice` reports
  -- "unsolved goals"; feeding `hdeg` pins it and the rewrite fires cleanly.
  -- RESULT: RHS tail is now
  --   … ≴ tateCup_Ksub(ofHom{tensorCoeff A B U}) i m
  --     ≴ (funct (i+m)).map (resLayerCoeffK (A⊗B) H U) ≴ eqToHom ≴ oAB''.hom ≴ isoGC.hom
  -- i.e. the cup and its coefficient functor-map are now ADJACENT at the SAME degree
  -- `i + m`, the exact precondition of `tateCup_comp_map` for the coeff fold.
  slice_rhs 5 6 => rw [← CFT.Cup.tateCohomologyFunctor_map_eqToHom (resLayerCoeffK (A ⊗ B) H U) hdeg]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id, Iso.hom_inv_id_assoc,
    MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight]
  -- RUN 93 FORWARD CHECKPOINT (Phase 1.5, first session post-[Finite] refactor,
  -- machine-checked GREEN behind the sorry). The atomic [Finite G] migration
  -- (main d6b53607f) killed the Fintype data-diamond, and this session confirms the
  -- operator's prediction directly on the recaptured goal:
  --  (1) eqToHom_A COLLAPSED TO `𝟙`. The A-factor prefix now reads
  --      `tateRes A ≫ funct(i).map(resLayerCoeffK A) ≫ oA_i.hom ≫ 𝟙` (the RUN-79..82
  --      per-factor Fintype cast `eqToHom_A` is gone — `eqToHom_refl` fires). The B
  --      and degree eqToHoms remain (they are genuine restrictionONS/degree relabels,
  --      NOT instance diamonds).
  --  (2) THE WHISKER WALL IS GONE. `slice_lhs 1 4 => simp only [whisker_exchange, …]`
  --      now runs WITHOUT the RUN-91 isDefEq timeout / OOM SIGKILL (which were caused
  --      by whnf over the Fintype-DATA-diamond whisker objects). So the twin's
  --      whisker-cancellation machinery is finally usable here.
  -- The terminal sweep below is the twin's cleanup (Basic.lean ~1614): it collapses
  -- eqToHom_A and the trivial identities. See task notes RUN 93 for the remaining
  -- route (the residual is now purely mathematical, not instance-bookkeeping).
  --
  -- REMAINING (route for next session, machine-grounded from the RUN-93 recapture):
  -- the LHS relabel isos oA/oB are whiskered over DIFFERENT objects at their two
  -- ends — `oA_i.hom` sits in `(…) ▷ GC(B_U)` (leg 1) while `oA_i.inv` sits in
  -- `oA_i.inv ▷ TC(res B sub) m` (leg 3), and `GC(B_U) ≠ TC(res B sub)`. So
  -- `hom_inv_whiskerRight` does NOT fire even post-refactor (the objects genuinely
  -- differ — the B-factor was transformed by the cup in between). This is the twin's
  -- `set preIso …; rw [← cancel_epi preIso.hom]` situation: package the ENTIRE
  -- per-factor prefix as one honest Iso and cancel it against a reconstructed engine
  -- relation, THEN reconcile the two K-cups `tateCup_Ksymm(ofHom{tensorCoeff (res A)
  -- (res B) sub})` (LHS, over `Res_{e.symm}`) vs `tateCup_Ksub(ofHom{tensorCoeff
  -- A B U})` (RHS, over `Res_{K.subtype}`) via `hbb`/`resLayerCoeffK` naturality, and
  -- the sink bridge `res A ⊗ res B ≅ res(A⊗B)` (monoidal-Rep.res, cf. fixedInclRes)
  -- + the degree cast at the common isoGC sink.
  -- RUN 94 FORWARD CHECKPOINT (Phase 1.5, session 2 post-[Finite] refactor;
  -- machine-checked GREEN behind the sorry). BREAKS the RUN-89/90 wall: the
  -- source-side naturality fold `tateCup_comp_map` folds the RHS cup coefficient
  -- `ofHom{tensorCoeff A B U}` together with the adjacent `funct.map (resLayerCoeffK
  -- (A⊗B))` into a SINGLE cup `tateCup … (ofHom{tensorCoeff A B U} ≫ resLayerCoeffK
  -- (A⊗B))`. RUN 89/90 declared this impossible: `rw [tateCup_comp_map]` /
  -- `rw [← hbb]` on the heavy `ofHom{isIntertwining'}` bundle timed out at isDefEq
  -- (200000 hb). Post-refactor the bundle whnf has LIGHTENED — a bare
  -- `rw [tateCup_comp_map]` now reports only "did not find an occurrence of the
  -- pattern" (an associativity/adjacency miss, NOT a timeout), and the
  -- slice-localised `slice_rhs 4 5 => rw [tateCup_comp_map]` fires cleanly. This is
  -- obstruction (B) step 1 (RUN-89/90 route), now unblocked. RESULT: the RHS cup is
  -- `tateCup_resK (ofHom{tensorCoeff A B U} ≫ resLayerCoeffK (A⊗B))` over the
  -- `Rep.res (corLayerSubgroup).subtype` reps. REMAINING: reconcile this folded RHS
  -- cup with the LHS `tateCup_Ksymm(ofHom{tensorCoeff (res A)(res B) sub})` over the
  -- `res_{e.symm}` reps (conjugated by oA.inv/oB.inv/oAB.hom from `hcp`) via `hbb`
  -- (tateCup_res_bottomBridge) + the relabel-iso legs, then the sink bridge
  -- `res A ⊗ res B ≅ res(A⊗B)` + degree cast at the common isoGC sink. See task
  -- notes RUN 94.
  slice_rhs 4 5 => rw [CFT.Cup.tateCup_comp_map]
  -- RUN 97 FORWARD CHECKPOINT (Phase 1.5, session 5 post-[Finite] refactor,
  -- machine-checked GREEN behind the sorry). Executes the RUN-95/96 route and BREAKS
  -- the RUN-96 wall ("the two cups still differ"). Two slice-localised moves:
  --   * `slice_rhs 4 4 => rw [← tateCup_comp_map]` un-folds the RUN-94 RHS coeff fold,
  --     recovering the `tateCup_Ksub(ofHom{tensorCoeff A B U}) ⪰ funct.map(resLayerCoeffK
  --     (A⊗B))` two-leg adjacency (the un-folded shape the helper's RHS matches).
  --   * `slice_rhs 4 5 => rw [← resLayerCoeffK_cup_fold A B H U i m]` fires the RUN-96
  --     helper, converting the RHS `Res_K` cup into the per-factor-transported
  --     `Res_{e.symm}` cup `(funct.map(resLayerCoeffK A) ⊗ₘ funct.map(resLayerCoeffK B)) ⪰
  --     tateCup_{Res_symm}(resFunctor(e.symm).map(tensorCoeff (res A)(res B) sub))`.
  -- RESULT: BOTH sides now carry the SAME cup `tateCup_{Res_symm}(coeff res) i m` (the
  -- mathematical heart — "res is a cup-ring hom" / coefficient naturality — is now
  -- machine-checked and DISCHARGED). The residual is PURELY relabel-iso bookkeeping:
  -- the LHS oA/oB/oAB `tateCohomologyIsoOfCompatiblePair` conjugation (whiskered over
  -- DIFFERENT B-/A-objects at their two ends, RUN-93) vs the RHS bare oAB'.hom, plus
  -- the sink bridge `res A ⊗ res B ≅ res(A⊗B)` (defeq per RUN-96) + the degree
  -- `(i+m)↔↑(i+m).toNat` eqToHom cast at the common isoGC sink.
  -- ROUTE for session 6 (see task notes RUN 97): re-fold the LHS leg-3 whiskers
  -- `(oA.inv ⊗ₘ oB.inv) ⪰ tateCup_{Res_symm}(coeff res) ⪰ oAB_symm.hom` back to the plain
  -- restricted cup via `rw [← hcp]` (this is exactly `hcp = tateCup_compatiblePair`'s
  -- RHS), then the two sides reduce to the engine relation + sink/degree cast.
  slice_rhs 4 4 => rw [← CFT.Cup.tateCup_comp_map]
  slice_rhs 4 5 => rw [← resLayerCoeffK_cup_fold A B H U i m]
  have castB := tateCohomologyIsoOfCompatiblePair_eqToHom_cast
      (corLayerEquiv H (U : Subgroup G))
      (resResSymmIso (corLayerEquiv H (U : Subgroup G))
        (Rep.quotientToInvariants (Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H)))
      (show ((m.toNat : ℤ)) = m from Int.toNat_of_nonneg (by omega))
  -- RUN-102 CHECKPOINT (green; delegated executor, OPERATOR CHECKPOINT-MODE).
  -- This block is a genuine forward normalization past the long-standing "𝟙-diamond"
  -- wall (RUN-79..101).  Route, machine-checked step by step:
  --  (1) forward-split every whiskered composite into single-morphism ▷/◁ legs;
  --  (2) `← comp_whiskerRight[_assoc]` re-folds each maximal ▷-run, exposing the
  --      collapsed `oA.hom ≫ 𝟙 (Ĥ(res A))` pair inside one leg;
  --  (3) `erw [Category.comp_id]` clears that `𝟙` — the blocker that defeated
  --      `id_whiskerRight`/`comp_id`/`whisker_exchange` for ~20 runs, because
  --      `cod(oA.hom)` prints as the `tateCohomology` abbrev while the surrounding
  --      context carried the `.obj` form (keyed `rw` misses it; `erw` matches up to
  --      the reducible defeq);
  --  (4) `dsimp only [tateCohomology, tateCohomologyFunctor]` realigns the remaining
  --      `.obj`/abbrev occurrences of the coefficient objects;
  --  (5) `← whisker_exchange[_assoc]` slides the A-factor iso `oA.hom` rightward
  --      across the (already `oB`-cancelled) B-block until it sits ONE
  --      `whisker_exchange` step from `oA.inv` (they whisker over `Ĥ(res B)` vs
  --      `Ĥ(res_symm B)`, separated by a single `Ĥ(res A) ◁ oB.inv` leg).
  -- REMAINING obligation (the tagged sorry): the final `oA.hom ▷ _ ≫ _ ◁ oB.inv`
  -- `← whisker_exchange` does NOT fire.  Root cause isolated this run: the `◁`-base
  -- `tateCohomology (Rep.quotientToInvariants (res A) sub) i` and `cod(oA.hom)` are DEFEQ but NOT
  -- syntactically equal — they differ by a `Fintype`/`Normal` INSTANCE argument on
  -- the layer subgroup (`corLayerSubgroup H U` vs `(↑U).subgroupOf H`).  Keyed `rw`
  -- reports "no pattern"; `erw` hits the `isDefEq` heartbeat timeout (the RUN-79
  -- wall) resolving the instance diamond.  This is precisely the "per-factor Fintype
  -- instance-diamond" the task names, now localized to ONE cancellation site.
  -- NEXT: bridge that instance diamond with an explicit `eqToIso`/`Subsingleton.elim`
  -- on the subgroup instance (or the twin's `preIso` + `cancel_epi`, which carries
  -- the instance-eqToHom inside an `eqToIso` leg where keyed matching succeeds).
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight, Category.id_comp, Category.comp_id]
  simp only [← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight,
    Category.comp_id, Category.id_comp]
  dsimp only [tateCohomology, tateCohomologyFunctor]
  simp only [Category.assoc, ← MonoidalCategory.whisker_exchange,
    ← MonoidalCategory.whisker_exchange_assoc,
    ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight_assoc,
    ← MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.hom_inv_whiskerRight, MonoidalCategory.inv_hom_whiskerRight,
    MonoidalCategory.hom_inv_whiskerRight_assoc, MonoidalCategory.inv_hom_whiskerRight_assoc,
    Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    Category.id_comp, Category.comp_id]
  -- RUN-103 CHECKPOINT (green; delegated executor, OPERATOR CHECKPOINT-MODE).
  -- Breaks the RUN-102 residual wall ("the final `← whisker_exchange` on
  -- `oA.hom ▷ _ ≫ _ ◁ oB.inv` does not fire").  Two machine-checked moves:
  --  (1) `dsimp only [tateCohomology, _root_.tateCohomology]` collapses
  --      BOTH the `tateCohomology` abbrev (carried by the `oA`/`oB`
  --      `tateCohomologyIsoOfCompatiblePair` endpoint types) AND the
  --      `_root_.tateCohomology` abbrev into the single canonical `.obj` form
  --      `(_root_.tateCohomologyFunctor n).obj X`.  RUN-102's `← whisker_exchange`
  --      failed precisely because `cod(oA.hom)` printed/stored as the
  --      `tateCohomology` abbrev while the goal's `◁`-bases were the
  --      `_root_` abbrev/`.obj` form; keyed `rw` never bridges those, and `erw`
  --      whnf-times-out.  With everything in ONE `.obj` form the exchange fires.
  --  (2) The chain is right-associated, so the FORWARD `whisker_exchange_assoc`
  --      (pattern `W ◁ g ≫ f ▷ Z ≫ h`, all four read directly off the goal — no
  --      `cod`/`dom` computation, hence no abbrev-form mismatch) at occurrence 2
  --      (`… ◁ oB.inv ≫ oA.inv ▷ …`) slides `oA.inv` LEFTWARD past `oB.inv`, so
  --      `oA.inv ▷ (…).obj (Rep.quotientToInvariants (res B) sub)` now sits IMMEDIATELY after
  --      `(tateRes_A ≫ funct.map(rlcA) ≫ oA.hom) ▷ (…).obj (Rep.quotientToInvariants (res B) sub)`.
  nth_rewrite 2 [MonoidalCategory.whisker_exchange_assoc]
  -- RUN-110 CHECKPOINT (green; OPERATOR CHECKPOINT-MODE, construction session 1 of the
  -- gate's CONSTRUCTION-ONLY +2 grant).  Two moves that clean the residual toward the
  -- operator-mandated `preIso`/`cancel_epi` finish, both machine-checked green behind the
  -- sorry (census unchanged):
  --  (1) `set oAiso`/`set oBiso` abstract the two per-factor
  --      `tateCohomologyIsoOfCompatiblePair (corLayerEquiv) (resResSymmIso _)` isos as named
  --      `Iso` handles (degree `i` for A, `m` for B).  This exposes the residual A-factor
  --      cancellation as the clean shape `oAiso.hom ▷ Z ⪰ oAiso.inv ▷ Z ⪰ g` and is exactly
  --      the iso the two-factor `preIso` must package as `whiskerRightIso oAiso Z`.
  --  (2) `simp only [comp_whiskerRight, Category.assoc]` splits the folded
  --      `(tateRes_A ⪰ rlc_A ⪰ oAiso.hom) ▷ Z` into single-leg whiskers, so the two oA legs
  --      `oAiso.hom ▷ Z` and `oAiso.inv ▷ Z` are adjacent single whiskers.
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  -- RUN-115 CHECKPOINT (green; OPERATOR CHECKPOINT-MODE; 2026-07-26 scaffold re-grant,
  -- session 1 of 2 = "the two preIso LEGS as green named defs").  Establishes the RUN-110
  -- per-factor iso abstractions IN-FILE (previously they lived only in comments), and
  -- packages the two whiskered transport-iso LEGS that session 2's two-factor `preIso`
  -- assembles + `cancel_epi`s.  All bindings are behind the tagged sorry; census unchanged.
  --
  -- Object handles read off the RUN-115 fresh `trace_state` recapture (matches the
  -- RUN-104/110/111/112/113/114 transcription term-for-term):
  --  * `XA`  := the fixed A-factor Tate object at degree `i` (the left `◁`-base of the
  --            B-legs L1-L5 and the `◁`-base of the mirror B leg L10 is `XA''`, the
  --            res_{e.symm} form — a DIFFERENT A-object, hence the two-factor interchange);
  --  * `ZB`  := the B-factor Tate object at degree `m` over `Rep.quotientToInvariants (res B) subgroupOf`
  --            (the `▷`-base of the A-legs L6-L9);
  --  * `oA`  := the A-factor compatible-pair transport iso at degree `i`   (L8 `.hom`, L9 `.inv`);
  --  * `oB`  := the B-factor compatible-pair transport iso at degree `↑m.toNat` (L4 `.hom`).
  -- The `set` for `oA`/`oB` DOES abstract the goal's iso occurrences (RUN-110 machine-
  -- verified); the `set ZB` intentionally does NOT abstract the L8/L9 `▷`-bases (they are
  -- the DATA-instance diamond form, un-spellable — RUN-113 NEGATIVE #2), so `ZB` here is the
  -- canonical spelling that session 2's `eqToIso` leg must bridge to those bases.
  set XA := (_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants A (U : Subgroup G)) with hXA
  set ZB := (_root_.tateCohomologyFunctor m).obj
      (Rep.quotientToInvariants (Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H)) with hZB
  set oA := tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (U : Subgroup G))
      (resResSymmIso (corLayerEquiv H (U : Subgroup G))
        (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H))) i with hoA
  set oB := tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (U : Subgroup G))
      (resResSymmIso (corLayerEquiv H (U : Subgroup G))
        (Rep.quotientToInvariants (Rep.res H.subtype B) ((U : Subgroup G).subgroupOf H))) (m.toNat : ℤ) with hoB
  -- The two per-factor preIso LEGS (session-1 deliverable).  `legA` = the A-factor iso
  -- right-whiskered by `ZB`; `legB` = the B-factor iso left-whiskered by `XA`.  Their
  -- `.hom` unfoldings (recorded below by `rfl`) are exactly the goal legs L8 and L4.
  let legA : _ ≅ _ := MonoidalCategory.whiskerRightIso oA ZB
  let legB : _ ≅ _ := MonoidalCategory.whiskerLeftIso XA oB
  have hlegA_hom : legA.hom = oA.hom ▷ ZB := rfl
  have hlegA_inv : legA.inv = oA.inv ▷ ZB := rfl
  have hlegB_hom : legB.hom = XA ◁ oB.hom := rfl
  have hlegB_inv : legB.inv = XA ◁ oB.inv := rfl
  -- Session 2 assembles `preIso` from `legA`/`legB` (plus the eqToIso degree/DATA-diamond
  -- legs and the `tateCohomologyIsoGroupCohomology` legs, mirroring the proven twin
  -- `profiniteLayerCup_deflation_square_id`, Basic.lean ~:1572), then `rw [← cancel_epi
  -- preIso.hom]`.  See task notes RUN-115.
  -- REMAINING obligation (the tagged sorry): fold the two adjacent `▷` legs
  -- `(… ≫ oA.hom) ▷ base₁ ≫ oA.inv ▷ base₂` via `← comp_whiskerRight_assoc` and
  -- cancel `oA.hom ≫ oA.inv = 𝟙`.  BLOCKED this run: `base₁` (the goal-LHS B-factor
  -- `(tateCohomologyFunctor m).obj (Rep.quotientToInvariants (Rep.res H.subtype B) ((↑U).subgroupOf H))`,
  -- built by the `key`/`hEng` engine route) and `base₂` (`dom oB.inv`, built by the
  -- `hcp` compatible-pair route) PRINT IDENTICALLY and are both in canonical `.obj`
  -- form, yet they are defeq only under a HEAVY whnf: keyed `rw
  -- [← comp_whiskerRight_assoc]` reports "did not find an occurrence" (so the gap is
  -- NOT a proof-irrelevant `Finite`/`Normal` Prop instance — those `rw` bridges), and
  -- `erw [← comp_whiskerRight_assoc]` hits the 200000-heartbeat whnf timeout (the
  -- RUN-79 wall) resolving it, even localized.  `slice_lhs 6 7` mis-navigates INTO
  -- the folded `(tateRes_A ≫ rlcA ≫ oA.hom)` composite, so it cannot localize the
  -- fold.  This is the genuine engine-route-vs-`hcp`-route encoding diamond that the
  -- twin `profiniteLayerCup_deflation_square_id` dissolves with its `set preIso … ;
  -- rw [← cancel_epi preIso.hom]` (Basic.lean ~1572): package the whole B-factor
  -- prefix as ONE honest `Iso` carrying the `base₁ = base₂` gap inside an `eqToIso`
  -- leg, where matching succeeds.  NEXT: build that per-factor `preIso` and cancel,
  -- then discharge oA/oB against the reconstructed engine relation.
  -- RUN-110 SHARPENED NEGATIVE (machine-checked, over the abstracted-iso checkpoint above):
  -- with `oAiso`/`oBiso` abstracted and the two oA legs split to single whiskers
  -- `oAiso.hom ▷ Z ≫ oAiso.inv ▷ Z ≫ g` (Z = `(tateCohomologyFunctor m).obj
  -- (Rep.quotientToInvariants (Rep.res H.subtype B) ((↑U).subgroupOf H))`, printing IDENTICALLY on both
  -- legs), EVERY kabstract fold still fails:  bare/explicit `hom_inv_whiskerRight_assoc`,
  -- `← comp_whiskerRight`, `slice_lhs … => rw [← comp_whiskerRight]` all report
  -- "Did not find an occurrence" (the two Z's are a proof-irrelevant `Normal`-witness
  -- diamond below `instances` transparency).  DECISIVELY: `conv_lhs => enter …; change
  -- oAiso.hom ▷ (@Rep.quotientToInvariants k ↥H _ _ (Rep.res H.subtype B) ((↑U).subgroupOf H) hN2)`
  -- on BOTH legs (pinning the witness to `hN2 = (U.isNormal').subgroupOf H` explicitly)
  -- COMPILES but does NOT unify them — `conv`'s `change` re-uses each leg's ORIGINAL
  -- witness via expected-type defeq rather than substituting `hN2`, so the subsequent
  -- `rw [hom_inv_whiskerRight_assoc oAiso (@Rep.quotientToInvariants … hN2)]` still misses.  So `change`
  -- is NOT a lever here (corrects the RUN-107/108 hope).  Only `cancel_epi`'s isDefEq
  -- (default transparency) bridges the base — the operator-mandated two-factor `preIso`
  -- (`whiskerRightIso oAiso Z` for A, `whiskerLeftIso _ oBiso` for B) remains the sole
  -- route; the twin is SINGLE-factor and does not translate directly.  See task notes RUN-110.
  sorry -- OPERATOR-ACCEPTED (gate profinite-cup-8-2-3-1-7-OPERATOR-DECISION-GATE, 2026-07-20): res-cup transport per-factor Fintype-subsingleton eqToHom identity

set_option backward.isDefEq.respectTransparency.types false in
/-- **Finite-layer res–cup compatibility for `profiniteLayerCup`**
(`profinite-cup-8-2-3`, finite-layer input to `prop:profinite-cup-compat` (iii)).

For a pairing `φ : A ⊗ B ⟶ C`, an OPEN subgroup `H ≤ G`, degrees `i ≤ 0`,
`m ≥ 1`, `i + m ≥ 1` and each open normal `U ⊴ G`, the per-layer restrictions
intertwine the level-`U` cup over `G/U` with the restricted level-`(H∩U)` cup
over `H/(H∩U)`. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (finite-layer res is a cup homomorphism)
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
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : NeZero m.toNat := ⟨by omega⟩
  haveI : NeZero (i + m).toNat := ⟨by omega⟩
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

variable [TopologicalSpace k] [DiscreteTopology k]

-- `maxHeartbeats 400000`: the jointly-epic-coprojection assembly threads several
-- `erw` tensor-bifunctoriality rewrites over the giant profinite Tate limit/colimit
-- objects (same template as the proved clause-(ii) `profiniteCup_compat_naturality`);
-- genuine elaboration cost, not a loop — passes well under the 800000 policy cap.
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
  haveI : (U : Subgroup G).Normal := U.isNormal'
  -- Right-hand side: apply the level-`U` characterization of `pairing`, then move
  -- the target restriction across the coprojection `tateProfiniteι C` via `hιC`
  -- (positive ι-res naturality applied to the target `C`).
  rw [reassoc_of% (hpairing U), hιC]
  -- Left-hand side: interchange `(𝟙 ⊗ ιB) ≫ (resA ⊗ resB)` to `resA ⊗ (ιB ≫ resB)`,
  -- push `resB` past `ιB` with `hιB`, then split off the coprojection `𝟙 ⊗ ι(res B)`.
  rw [← Category.assoc (MonoidalCategory.tensorHom (𝟙 (tateProfinite A i))
        (tateProfiniteι B m (by omega) U)),
    MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, hιB]
  erw [tensorHom_comp_id_snd]
  rw [Category.assoc]
  erw [hpairingH (restrictionONS H U)]
  -- Combine `(resA ⊗ layerRes B) ≫ (π(res A) ⊗ 𝟙)` into `(resA ≫ π(res A)) ⊗ layerRes B`,
  -- push `resA` past `π(res A)` with `hπA` (π-res naturality), then re-split off the
  -- shared layer-projection prefix `(πA ⊗ 𝟙)` (same tensor-bifunctoriality `erw`
  -- template as the proved clause-(ii) `profiniteCup_compat_naturality`).
  erw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id, hπA,
    comp_tensorHom_id_fst]
  rw [Category.assoc]
  -- Both sides now share the layer-projection prefix `(πA ⊗ 𝟙)`; peel it and close by
  -- the finite-layer res–cup square `hcoeff` postcomposed with `ι(res C) (H∩U)`. Reshape
  -- `hcoeff` to the natTrans / bare-`layerRes` form in the goal (defeq:
  -- `resNatTrans.app U` unfolds to `tateLayerRes ≫ eqToHom`, `layerRes B = layerRes B ≫
  -- eqToHom rfl`), then finish with `exact` (crossing the residual `restrictionONS H U`
  -- vs `U ∩ H` object defeq that `rw`/`erw` cannot).
  congr 1
  have hcoeff' :
      MonoidalCategory.tensorHom ((tateProfiniteResNatTrans A H i hi).app U)
          (layerRes B H (U : Subgroup G) m.toNat)
        ≫ profiniteLayerCup (Rep.res H.subtype A) (Rep.res H.subtype B)
            (Rep.res H.subtype C) (resCupPairing A B H C φ) i m hm hq (restrictionONS H U)
      = profiniteLayerCup A B C φ i m hm hq U
        ≫ layerRes C H (U : Subgroup G) (i + m).toNat := hcoeff
  exact (reassoc_of% hcoeff')
    (tateProfiniteι (Rep.res H.subtype C) (i + m) (by omega) (restrictionONS H U))

end ResCupCompat

end CFT.ProfiniteCup

