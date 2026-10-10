/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateNonposResidualNTRecon

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.HomLayerCoeffReductionInfNat


/-!
# Module-general ordinary group-cohomology core of the nonpos residual inflation square

This module supplies the **class-module (C-side) mirror** of
`cofinalNonposASideOrdinarySquare` (`NakayamaTateNonposResidualASideLeg.lean`), the
step (3) sub-lemma flagged in the notes of the nonpos residual `hgamma` task
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-2-3-1`.

Where the A-side square is stated for objects of the trivializing subcategory
`(trivializingProperty A).FullSubcategory`, the class-module glue for the residual
`hgamma` needs the **same** ordinary-cohomology square for the class module `C`
with *raw* `OpenNormalSubgroup` data (`V W : OpenNormalSubgroup G`,
`hWV : W ≤ V`, `hfix : IsFixedBy C V`).  Since the coefficient reconciliation isos
`cofinalNonposResACoeffIso`/`cofinalNonposResCCoeffIso` are both the single
underlying `cofinalNonposResCoeffIso`, and the proof of the square uses only the
Noether-III relabel triangle `homLayerCoeffReductionRelabelHom` plus the fact that
the coefficient morphisms are identity on underlying vectors, the square holds
verbatim for an arbitrary module `M : Rep ℤ G`.

## Main result

* `ClassFieldTheory.cofinalNonposResOrdinarySquare` — for any `M : Rep ℤ G`,
  open normal `V W` with `W ≤ V` and `hfix : IsFixedBy M V`, and
  `q̄ = cofinalNonposReducedQuot V W hWV`,
  ```
  map q̄ (𝟙 (res q̄ (M^V)^{N_V})) n
    ≫ map (id) (cofinalNonposResCoeffIso M V W hWV hfix).hom n
    ≫ map (QuotientGroup.quotientQuotientEquivQuotient W W).symm (infTransCoeffIso M W W).hom n
    = map (QuotientGroup.quotientQuotientEquivQuotient V V).symm (infTransCoeffIso M V V).hom n
      ≫ inflationMap hWV n
  ```
  identifying the reduced quotient-of-quotient inflation `map q̄` (residual
  presentation) with the honest finite-layer `inflationMap` (plain-quotient
  presentation) under the two `N_□ = ⊥` Noether-III collapses.

CONSTRAINTS.  `ClassFormations`-local (no `CFT/Duality/` import).  No new axioms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Opposite
open TateCohomology TateCohomology ClassFieldTheory ContinuousCohomology
open ContinuousCohomology (IsFixedBy)

namespace ClassFieldTheory

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Module-general ordinary group-cohomology core of the nonpos residual
inflation square** (step (3) of the residual `hgamma` route).  For any module
`M : Rep ℤ G`, the reduced quotient-of-quotient inflation `map q̄` on the residual
layer `(M^V)^{N_V}`, followed by the coefficient reconciliation
`cofinalNonposResCoeffIso` and the V-side Noether-III relabel, equals the W-side
Noether-III relabel followed by the honest finite-layer inflation `inflationMap`.

This is the exact class-module mirror of `cofinalNonposASideOrdinarySquare` (with
`W.obj ↦ V`, `V.obj ↦ W`, `A ↦ M`, `W.property ↦ hfix`), stated with raw
`OpenNormalSubgroup` data so the residual `hgamma` glue can consume it at the class
module `C`.

Proof: both composites fold, via `groupCohomology.map_comp`, to a single
`groupCohomology.map`; they agree by `groupCohomology.map_congr` — the change-of-group homs
agree (`homLayerCoeffReductionRelabelHom` with `W_U = U = V`, `W_K = K = W`, using
`cofinalNonposReducedQuot V W hWV = q̄`, the Noether-III relabel being
`QuotientGroup.quotientQuotientEquivQuotient U U`) and the two coefficient morphisms are identity on
underlying `M`-vectors. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); cf:nakayama-tate-profinite (i ≤ 0)
-- (module-general ordinary group-cohomology core of the C-side residual inflation square)
theorem cofinalNonposResOrdinarySquare (M : Rep ℤ G)
    (V W : OpenNormalSubgroup G) (hWV : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfix : IsFixedBy M (V : Subgroup G)) (n : ℕ) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map (V).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map (W).isNormal' _ (QuotientGroup.mk'_surjective _)
    groupCohomology.map (cofinalNonposReducedQuot V W hWV)
          (𝟙 (Rep.res (cofinalNonposReducedQuot V W hWV)
            (Rep.quotientToInvariants (Rep.quotientToInvariants M (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))))) n
        ≫ groupCohomology.map (MonoidHom.id _)
            (cofinalNonposResCoeffIso M V W hWV hfix).hom n
        ≫ groupCohomology.map
            (QuotientGroup.quotientQuotientEquivQuotient (W : Subgroup G) (W : Subgroup G)
              (le_refl _)).symm.toMonoidHom
            (infTransCoeffIso M (W : Subgroup G) (W : Subgroup G) (le_refl _)).hom n
      = groupCohomology.map
          (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (V : Subgroup G)
            (le_refl _)).symm.toMonoidHom
          (infTransCoeffIso M (V : Subgroup G) (V : Subgroup G) (le_refl _)).hom n
        ≫ inflationMap (A := M) hWV n := by
  classical
  let : (V : Subgroup G).Normal := V.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  let : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map (V).isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map (W).isNormal' _ (QuotientGroup.mk'_surjective _)
  rw [inflationMap,
    ← Category.assoc, ← groupCohomology.map_comp, ← groupCohomology.map_comp,
    ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ n
  · -- group-hom relabel triangle
    have hrel := homLayerCoeffReductionRelabelHom (G := G) V W V W hWV hWV (le_refl _) (le_refl _)
    -- `q̄ ∘ id ∘ ēW.symm = ēV.symm ∘ (quotient transition)`
    simp only [cofinalNonposReducedQuot, MonoidHom.comp_id]
    exact hrel.symm
  · -- coefficient morphisms agree on underlying `M`-vectors
    simp only [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap, fixedIncl_hom_toLinearMap]
    refine DFunLike.ext _ _ fun x => ?_
    refine Subtype.ext ?_
    simp only [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply,
      Rep.hom_id, Representation.IntertwiningMap.id_apply, Submodule.coe_inclusion]
    exact (infTransCoeffIso_hom_hom_apply_coe M _ _ _ _).trans
      ((cofinalNonposResCoeffIso_hom_apply_coe M V W hWV hfix x).trans
        (infTransCoeffIso_hom_hom_apply_coe M _ _ _ x).symm)

end ClassFieldTheory
