/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Basic

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms


/-!
# Source-inclusion functoriality of `profiniteLayerCup` over the `\UN` layer

This module supplies the **source-side coefficient reconciliation** feeding the
level-compact first-variable δ-Leibniz core `profinite-cup-8-6-1-1-2` (and its
per-cofinal-`V` packaging `profinite-cup-8-6-1-1-2-2`).

The finite-layer profinite cup `profiniteLayerCup X B C φ p m … V` is built on the
*fixed-point* source coefficient `fixedRep X V = X^V`.  The level-compact δ-Leibniz
route, however, lands its source class on the **universal-norm** layer
`\UN_V(X) = layerUniversalNormsRep X V`, the genuinely-exact finite-layer term
supplied by the bridge `unSurjColumnδFlex'_comp_inclusion_eq_tateδ'`
(`ClassFieldTheory.UNSurjectivityColumnFiniteLayerBridge`).  The canonical
`G/V`-inclusion `\UN_V(X) ↪ X^V` (`layerUniversalNormsSubtype`) reconciles the two:
precomposing the fixed-point cup's source leg with this inclusion (mapped through
`tateCohomologyFunctor p`) equals the raw finite-group Tate cup
`groupCohomology.tateCup` on the smaller `\UN` source, with the pairing restricted along
the same inclusion.  This is option (B) of the settled route
(`profinite-cup-8-6-1-1-2-2` notes): keep the fixed-point cups and thread the
coefficient inclusion, rather than re-building the cup over `\UN` layers.

The single content-carrying fact is `IsTateCup`'s coefficient functoriality
(`groupCohomology.tateCup_isTateCup.functorial`, blueprint `cup:tate`(i)), applied with
`fA` = the universal-norm inclusion, `fB = fC = 𝟙`, exactly as in the
identity-pairing split `profiniteLayerCup_eq_map`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TateCohomology groupCohomology ContinuousCohomology
open ClassFieldTheory

namespace ContinuousCohomology

section Profinite

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (X B : Rep k G)

omit [TotallyDisconnectedSpace G] in
/-- **Source-inclusion functoriality of `profiniteLayerCup` over the `\UN` layer.**

For a pairing `φ : X ⊗ B ⟶ C`, degrees `p` (arbitrary), `m ≥ 1`, `p + m ≥ 1`, and
a level `V`, precomposing the fixed-point finite-layer cup
`profiniteLayerCup X B C φ p m … V` (source coefficient `X^V`) in its source
variable with the universal-norm inclusion
`layerUniversalNormsSubtype X V : \UN_V(X) ↪ X^V` (mapped through
`tateCohomologyFunctor p`) equals the raw finite-group Tate cup
`groupCohomology.tateCup` on the smaller universal-norm source `\UN_V(X)`, with the pairing
restricted along the same inclusion, read on the positive `B`- and target-factors
through the comparison isos `tateCohomologyIsoGroupCohomology` (exactly the
bookkeeping wrapping `profiniteLayerCup`).

This is the source-side coefficient reconciliation of the level-compact
first-variable δ-Leibniz core: the level-compact route lands the source class on
`\UN_V(X)` cohomology (the domain of the finite-layer `tateδ` of the exact
universal-norm column, `unSurjColumn_shortExact`), and this lemma bridges that
domain into the fixed-point cup used by `profiniteLayerCup`. -/
-- blueprint.tex prop:profinite-cup-compat (iv) / cf:tate-les-lc(i)
--   (source-side \UN-inclusion coefficient reconciliation; cup:tate(i) functoriality)
theorem profiniteLayerCup_unLayer_source_inclusion (C : Rep k G) (φ : X ⊗ B ⟶ C)
    (p m : ℤ) (hm : 1 ≤ m) (hq : 1 ≤ p + m) (V : OpenNormalSubgroup G)
    [NeZero m.toNat] [NeZero (p + m).toNat] :
    MonoidalCategory.tensorHom
        ((tateCohomologyFunctor p).map (layerUniversalNormsSubtype X V))
        (𝟙 (groupCohomology (Rep.quotientToInvariants B (V : Subgroup G)) m.toNat))
      ≫ profiniteLayerCup X B C φ p m hm hq V =
    MonoidalCategory.tensorHom
        (𝟙 (tateCohomology (layerUniversalNormsRep X V) p))
        ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants B (V : Subgroup G))
            m.toNat).inv ≫
          eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m)])) ≫
      tateCup (layerUniversalNormsRep X V) (Rep.quotientToInvariants B (V : Subgroup G))
          (Rep.quotientToInvariants C (V : Subgroup G))
          (MonoidalCategory.tensorHom (layerUniversalNormsSubtype X V)
              (𝟙 (Rep.quotientToInvariants B (V : Subgroup G))) ≫
            (tensorCoeff X B (V : Subgroup G) ≫ fixedRepMap (X ⊗ B) C φ (V : Subgroup G))) p m ≫
        eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ p + m)]) ≫
          (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (V : Subgroup G))
            (p + m).toNat).hom := by
  have : (V : Subgroup G).Normal := V.isNormal'
  -- Functoriality (cup:tate(i)) 1: move the source inclusion `jX` into the pairing,
  -- turning the `X^V`-cup with coefficient `tensorCoeff` into the `\UN_V(X)`-cup with
  -- coefficient `(jX ⊗ 𝟙) ≫ tensorCoeff`.
  have hF1 := (tateCup_isTateCup (k := k) (G := G ⧸ (V : Subgroup G))).functorial
    (layerUniversalNormsSubtype X V) (𝟙 (Rep.quotientToInvariants B (V : Subgroup G)))
    (𝟙 (Rep.quotientToInvariants (X ⊗ B : Rep k G) (V : Subgroup G)))
    (MonoidalCategory.tensorHom (layerUniversalNormsSubtype X V)
        (𝟙 (Rep.quotientToInvariants B (V : Subgroup G))) ≫ tensorCoeff X B (V : Subgroup G))
    (tensorCoeff X B (V : Subgroup G))
    (by rw [Category.comp_id]) p m
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id] at hF1
  -- Functoriality (cup:tate(i)) 2: fold the target coefficient map `fixedRepMap φ` into
  -- the pairing.
  have hF2 := (tateCup_isTateCup (k := k) (G := G ⧸ (V : Subgroup G))).functorial
    (𝟙 (layerUniversalNormsRep X V)) (𝟙 (Rep.quotientToInvariants B (V : Subgroup G)))
    (fixedRepMap (X ⊗ B) C φ (V : Subgroup G))
    (MonoidalCategory.tensorHom (layerUniversalNormsSubtype X V)
        (𝟙 (Rep.quotientToInvariants B (V : Subgroup G))) ≫ tensorCoeff X B (V : Subgroup G))
    (MonoidalCategory.tensorHom (layerUniversalNormsSubtype X V)
          (𝟙 (Rep.quotientToInvariants B (V : Subgroup G))) ≫
        (tensorCoeff X B (V : Subgroup G) ≫ fixedRepMap (X ⊗ B) C φ (V : Subgroup G)))
    (by rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.assoc]) p m
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    MonoidalCategory.id_tensorHom_id, Category.id_comp] at hF2
  rw [profiniteLayerCup_eq_map X B C φ p m hm hq V]
  -- Front interchange: combine the source-inclusion whisker with the `B`-comparison
  -- whisker into a single `tensorHom`, then re-split (interchange law) so the source
  -- inclusion sits directly before the fixed-point `tateCup`, ready for `hF1`.
  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp,
    MonoidalCategory.tensorHom_def', Category.assoc,
    ← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom]
  rw [reassoc_of% hF1, ← reassoc_of% hF2]

end Profinite

end ContinuousCohomology
