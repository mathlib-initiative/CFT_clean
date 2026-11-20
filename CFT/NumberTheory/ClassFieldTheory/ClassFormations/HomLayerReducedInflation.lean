/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.HomLayerCoeffReduction

public import CFT.RepresentationTheory.Homological.TateCohomology.InflationRestrictionGroupChange

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupIso


/-!
# Reduced-target inflation transition for the Hom-side reduction layer (`i ≥ 2`)

The Hom-side positive-degree reduction layer
`Ĥⁱ(Γ_U/N_U, Hom(A^{W_U}, C^{W_U})^{N_U})`
(`ClassFieldTheory.homLayerCoeffReductionCohomologyIso`) is *not* a functor of
`U` on the nose, because the base quotient `Γ = G ⧸ W` varies with the reduction
group `W`.  This module supplies the missing **reduced-target inflation
transition** across a shrinking pair of reduction groups `W_K ≤ W_U`.

Fix a profinite group `G`, a discrete finitely generated `ℤ`-free `A : Rep ℤ G`,
coefficients `C : Rep ℤ G`, and open normal subgroups `U, K, W_U, W_K` with
`K ≤ U`, `W_K ≤ W_U`, `W_K ≤ K`, and `W_U` acting *trivially* on `A`
(`IsFixedBy A W_U`, hence also on the smaller `W_K`).  Write
`Γ_U = G ⧸ W_U`, `Γ_K = G ⧸ W_K`, `N_U = U.map (mk' W_U)`,
`N_K = K.map (mk' W_K)`.

## Main definitions

* `ClassFieldTheory.homReducedBase` — the base quotient surjection
  `G ⧸ W_K →* G ⧸ W_U` from `W_K ≤ W_U` (thin wrapper over `QuotientGroup.map`).
* `ClassFieldTheory.homReducedCoeffStep` — the ihom-level coefficient
  reduction morphism `Res (base) Hom(A^{W_U},C^{W_U}) ⟶ Hom(A^{W_K},C^{W_K})`
  over `Γ_K`, given by post-composition with the fixed-point inclusion
  `C^{W_U} ↪ C^{W_K}` and pre-composition with the (bijective, by `W_U`-triviality
  of `A`) fixed-point map `A^{W_K} → A^{W_U}`.
* `ClassFieldTheory.homReducedCoeffMap` — the coefficient morphism
  `Res q̄ (Hom(A^{W_U},C^{W_U})^{N_U}) ⟶ Hom(A^{W_K},C^{W_K})^{N_K}` over `Γ_K/N_K`
  (`quotInvariantsChange` on the base surjection composed with the
  ihom-level step, pushed through the `N_K`-invariants functor).
* `ClassFieldTheory.homLayerReducedInflationOrdinary` — the ordinary
  group-cohomology change-of-group inflation
  `Hⁱ(Γ_U/N_U, …) ⟶ Hⁱ(Γ_K/N_K, …)` (`groupCohomology.map q̄ φ`).
* `ClassFieldTheory.homLayerReducedInflation` — the **Tate-level** transition
  `Ĥⁱ(Γ_U/N_U, …) ⟶ Ĥⁱ(Γ_K/N_K, …)` for `i ≥ 2`, the ordinary map transported up
  through the comparison iso `tateCohomologyIsoGroupCohomology` (`i.toNat ≥ 1`).

## Main result

* `ClassFieldTheory.homLayerReducedInflation_eq` — the positive-degree
  compatibility pinning the Tate transition to the ordinary group-cohomology
  inflation, so the square child (`class-formations-8-3-1-1-1-1-4-1-1-2`) can
  reduce cleanly to `TateCohomology.inf_change_of_group` at ordinary level.
-/

@[expose] public section

open CategoryTheory Rep

namespace ClassFieldTheory

open ContinuousCohomology (IsDiscrete IsFixedBy)
open TateCohomology (quotMap quotInvariantsChange tateCohomologyIsoGroupCohomology)
open Representation (invariants)

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Base quotient surjection** `G ⧸ W_K →* G ⧸ W_U` induced by `W_K ≤ W_U`.
Thin wrapper over `QuotientGroup.map` (with the identity group hom); it carries
`mk' W_K` to `mk' W_U` (`homReducedBase_comp_mk'`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — base quotient map G⧸W_K ↠ G⧸W_U
noncomputable abbrev homReducedBase (WU WK : OpenNormalSubgroup G)
    (hWUK : (WK : Subgroup G) ≤ (WU : Subgroup G)) :
    letI : (WU : Subgroup G).Normal := WU.isNormal'
    letI : (WK : Subgroup G).Normal := WK.isNormal'
    G ⧸ (WK : Subgroup G) →* G ⧸ (WU : Subgroup G) :=
  letI : (WU : Subgroup G).Normal := WU.isNormal'
  letI : (WK : Subgroup G).Normal := WK.isNormal'
  QuotientGroup.map (WK : Subgroup G) (WU : Subgroup G) (MonoidHom.id G)
    (le_of_le_of_eq hWUK (Subgroup.comap_id (WU : Subgroup G)).symm)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp] lemma homReducedBase_mk (WU WK : OpenNormalSubgroup G)
    (hWUK : (WK : Subgroup G) ≤ (WU : Subgroup G)) (a : G) :
    letI : (WU : Subgroup G).Normal := WU.isNormal'
    letI : (WK : Subgroup G).Normal := WK.isNormal'
    homReducedBase WU WK hWUK (QuotientGroup.mk a) = QuotientGroup.mk a := rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
lemma homReducedBase_comp_mk' (WU WK : OpenNormalSubgroup G)
    (hWUK : (WK : Subgroup G) ≤ (WU : Subgroup G)) :
    letI : (WU : Subgroup G).Normal := WU.isNormal'
    letI : (WK : Subgroup G).Normal := WK.isNormal'
    (homReducedBase WU WK hWUK).comp (QuotientGroup.mk' (WK : Subgroup G))
      = QuotientGroup.mk' (WU : Subgroup G) := by
  ext a; rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Auxiliary containment `N_K ≤ N_U.comap (base)`: the base surjection carries
`N_K = K.map (mk' W_K)` into `N_U = U.map (mk' W_U)` because `K ≤ U` and
`base ∘ mk' W_K = mk' W_U`. -/
lemma homReduced_N_le (U K WU WK : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G))
    (hWUK : (WK : Subgroup G) ≤ (WU : Subgroup G)) :
    letI : (WU : Subgroup G).Normal := WU.isNormal'
    letI : (WK : Subgroup G).Normal := WK.isNormal'
    ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G))) ≤
      ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G))).comap
        (homReducedBase WU WK hWUK) := by
  let : (WU : Subgroup G).Normal := WU.isNormal'
  let : (WK : Subgroup G).Normal := WK.isNormal'
  rw [Subgroup.map_le_iff_le_comap, Subgroup.comap_comap, homReducedBase_comp_mk']
  exact hUK.trans (Subgroup.le_comap_map _ _)

/-- **Reduced quotient surjection** `q̄ : Γ_K/N_K ↠ Γ_U/N_U`, induced by the base
surjection `G ⧸ W_K ↠ G ⧸ W_U` carrying `N_K` into `N_U`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — reduced quotient surjection q̄
noncomputable abbrev homReducedQuot (U K WU WK : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G))
    (hWUK : (WK : Subgroup G) ≤ (WU : Subgroup G)) :
    letI : (WU : Subgroup G).Normal := WU.isNormal'
    letI : (WK : Subgroup G).Normal := WK.isNormal'
    ((G ⧸ (WK : Subgroup G)) ⧸ ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G)))) →*
      ((G ⧸ (WU : Subgroup G)) ⧸ ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G)))) :=
  letI : (WU : Subgroup G).Normal := WU.isNormal'
  letI : (WK : Subgroup G).Normal := WK.isNormal'
  letI : ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G))).Normal :=
    Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
  quotMap (homReducedBase WU WK hWUK)
    ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G)))
    ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G)))
    (homReduced_N_le U K WU WK hUK hWUK)

/-- **ihom-level coefficient reduction step** `Res (base) Hom(A^{W_U},C^{W_U}) ⟶
Hom(A^{W_K},C^{W_K})` over `Γ_K = G ⧸ W_K`.

Built diamond-free as a composite of pure fixed-point inclusions: the trivial-
action identifications `homFixedRepIso` (`Hom(A,C)^{W} ≅ Hom(A^{W},C^{W})`, valid
since `W_U`—hence `W_K`—acts trivially on `A`) reduce both endpoints to the
fixed points of the *fixed* representation `Hom(A,C)`, where the transition is
exactly the invariant-submodule inclusion `Hom(A,C)^{W_U} ↪ Hom(A,C)^{W_K}`
(`quotInvariantsChange` along the identity of `G`, `W_K ≤ W_U`). -/
-- blueprint.tex tn:nakayama-tate (finite/Hom form) — coefficient shrink at trivial-action layers
-- `@[implicit_reducible]`: a transparent wrapper (a composite of three known maps:
-- `resFunctor.map homFixedRepIso.inv ≫ quotInvariantsChange ≫ homFixedRepIso.hom`).
@[implicit_reducible]
noncomputable def homReducedCoeffStep (A C : Rep ℤ G)
    (WU WK : OpenNormalSubgroup G)
    (hWUK : (WK : Subgroup G) ≤ (WU : Subgroup G))
    (hfixU : IsFixedBy A (WU : Subgroup G)) :
    letI : (WU : Subgroup G).Normal := WU.isNormal'
    letI : (WK : Subgroup G).Normal := WK.isNormal'
    Rep.res (homReducedBase WU WK hWUK)
        ((Rep.ihom (Rep.quotientToInvariants A (WU : Subgroup G))).obj
          (Rep.quotientToInvariants C (WU : Subgroup G))) ⟶
      (Rep.ihom (Rep.quotientToInvariants A (WK : Subgroup G))).obj
        (Rep.quotientToInvariants C (WK : Subgroup G)) :=
  letI : (WU : Subgroup G).Normal := WU.isNormal'
  letI : (WK : Subgroup G).Normal := WK.isNormal'
  (Rep.resFunctor (homReducedBase WU WK hWUK)).map
      (ClassFieldTheory.homFixedRepIso A C WU (fun u a => hfixU a (u : G) u.property)).inv ≫
    quotInvariantsChange (MonoidHom.id G) (WK : Subgroup G) (WU : Subgroup G)
        (le_of_le_of_eq hWUK (Subgroup.comap_id (WU : Subgroup G)).symm)
        ((Rep.ihom A).obj C) ≫
      (ClassFieldTheory.homFixedRepIso A C WK
        (fun u a => hfixU a (u : G) (hWUK u.property))).hom

/-- **Reduced coefficient morphism** `Res q̄ (Hom(A^{W_U},C^{W_U})^{N_U}) ⟶
Hom(A^{W_K},C^{W_K})^{N_K}` over `Γ_K/N_K`.

The group-change inflation `quotInvariantsChange` along the reduced base
surjection `q̄`, followed by the `N_K`-invariants image of the coefficient step
`homReducedCoeffStep` (which shrinks the reduction group from `W_U` to `W_K`).
Morally an `N_U`-fixed hom `f : A^{W_U} → C^{W_U}` is sent to `inclC ∘ f ∘ rA`;
it is the `inf_change_of_group`-style coefficient morphism of the reduced-target
inflation transition. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); tn:nakayama-tate (Hom form)
noncomputable def homReducedCoeffMap (A C : Rep ℤ G) (U K WU WK : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G))
    (hWUK : (WK : Subgroup G) ≤ (WU : Subgroup G))
    (hfixU : IsFixedBy A (WU : Subgroup G)) :
    letI : (WU : Subgroup G).Normal := WU.isNormal'
    letI : (WK : Subgroup G).Normal := WK.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G))).Normal :=
      Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
    Rep.res (homReducedQuot U K WU WK hUK hWUK)
        (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (WU : Subgroup G))).obj
            (Rep.quotientToInvariants C (WU : Subgroup G)))
          ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G)))) ⟶
      Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (WK : Subgroup G))).obj
          (Rep.quotientToInvariants C (WK : Subgroup G)))
        ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G))) :=
  letI : (WU : Subgroup G).Normal := WU.isNormal'
  letI : (WK : Subgroup G).Normal := WK.isNormal'
  letI : ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G))).Normal :=
    Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
  quotInvariantsChange (homReducedBase WU WK hWUK)
      ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G)))
      ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G)))
      (homReduced_N_le U K WU WK hUK hWUK)
      ((Rep.ihom (Rep.quotientToInvariants A (WU : Subgroup G))).obj
          (Rep.quotientToInvariants C (WU : Subgroup G))) ≫
    (Rep.quotientToInvariantsFunctor ℤ
        ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G)))).map
      (homReducedCoeffStep A C WU WK hWUK hfixU)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Underlying-vector action of `homReducedCoeffMap`.**  On the underlying internal-hom
vector, the reduced coefficient morphism is the coefficient step `homReducedCoeffStep` (the
group-change inflation `quotInvariantsChange` and the invariants functor do not change
underlying vectors). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — reduced coefficient morphism on vectors
lemma homReducedCoeffMap_hom_apply_coe (A C : Rep ℤ G) (U K WU WK : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G))
    (hWUK : (WK : Subgroup G) ≤ (WU : Subgroup G))
    (hfixU : IsFixedBy A (WU : Subgroup G))
    (x : (letI : (WU : Subgroup G).Normal := WU.isNormal'
          letI : (WK : Subgroup G).Normal := WK.isNormal'
          letI : ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G))).Normal :=
            Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
          Rep.res (homReducedQuot U K WU WK hUK hWUK)
            (Rep.quotientToInvariants
              ((Rep.ihom (Rep.quotientToInvariants A (WU : Subgroup G))).obj
                (Rep.quotientToInvariants C (WU : Subgroup G)))
              ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G)))))) :
    letI : (WU : Subgroup G).Normal := WU.isNormal'
    letI : (WK : Subgroup G).Normal := WK.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G))).Normal :=
      Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
    (((homReducedCoeffMap A C U K WU WK hUK hWUK hfixU).hom x).val :
        (Rep.ihom (Rep.quotientToInvariants A (WK : Subgroup G))).obj
          (Rep.quotientToInvariants C (WK : Subgroup G)))
      = (homReducedCoeffStep A C WU WK hWUK hfixU).hom x.val :=
  rfl

/-- **Ordinary group-cohomology reduced-target inflation** in degree `n`:
`Hⁿ(Γ_U/N_U, Hom(A^{W_U},C^{W_U})^{N_U}) ⟶ Hⁿ(Γ_K/N_K, Hom(A^{W_K},C^{W_K})^{N_K})`,
the change-of-group map `groupCohomology.map` along the reduced surjection `q̄`
and the reduced coefficient morphism `homReducedCoeffMap`.  This is the ordinary-
level avatar of the Tate transition; the square child reduces its compatibility
to `TateCohomology.inf_change_of_group`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — change-of-group inflation, ordinary level
noncomputable def homLayerReducedInflationOrdinary (A C : Rep ℤ G)
    (U K WU WK : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G))
    (hWUK : (WK : Subgroup G) ≤ (WU : Subgroup G))
    (hfixU : IsFixedBy A (WU : Subgroup G)) (n : ℕ) :
    letI : (WU : Subgroup G).Normal := WU.isNormal'
    letI : (WK : Subgroup G).Normal := WK.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G))).Normal :=
      Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
    groupCohomology
        (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (WU : Subgroup G))).obj
            (Rep.quotientToInvariants C (WU : Subgroup G)))
          ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G)))) n ⟶
      groupCohomology
        (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (WK : Subgroup G))).obj
            (Rep.quotientToInvariants C (WK : Subgroup G)))
          ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G)))) n :=
  letI : (WU : Subgroup G).Normal := WU.isNormal'
  letI : (WK : Subgroup G).Normal := WK.isNormal'
  letI : ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G))).Normal :=
    Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
  groupCohomology.map (homReducedQuot U K WU WK hUK hWUK)
    (homReducedCoeffMap A C U K WU WK hUK hWUK hfixU) n

/-- **Reduced-target inflation transition at Tate level** in `ℤ`-degree `i ≥ 2`:
`Ĥⁱ(Γ_U/N_U, Hom(A^{W_U},C^{W_U})^{N_U}) ⟶ Ĥⁱ(Γ_K/N_K, Hom(A^{W_K},C^{W_K})^{N_K})`.

Since Tate cohomology is not functorial along the non-iso quotient surjection
`q̄`, the map is defined at *ordinary* group-cohomology level
(`homLayerReducedInflationOrdinary`, valid as `i ≥ 2 ⇒ NeZero i.toNat`) and
transported up through the comparison iso `tateCohomologyIsoGroupCohomology`
(`Ĥⁿ ≅ Hⁿ`, `n ≥ 1`) at both endpoints, with the degree relabel
`(i.toNat : ℤ) = i`. -/
-- blueprint.tex cf:nakayama-tate-profinite / tn:nakayama-tate (reduced-target inflation, `i ≥ 2`)
noncomputable def homLayerReducedInflation (A C : Rep ℤ G)
    (U K WU WK : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G))
    (hWUK : (WK : Subgroup G) ≤ (WU : Subgroup G))
    (hfixU : IsFixedBy A (WU : Subgroup G)) (i : ℤ) (hi : 2 ≤ i) :
    letI : (WU : Subgroup G).Normal := WU.isNormal'
    letI : (WK : Subgroup G).Normal := WK.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G))).Normal :=
      Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
    (_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (WU : Subgroup G))).obj
            (Rep.quotientToInvariants C (WU : Subgroup G)))
          ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G)))) ⟶
      (_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (WK : Subgroup G))).obj
            (Rep.quotientToInvariants C (WK : Subgroup G)))
          ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G)))) := by
  classical
  letI : (WU : Subgroup G).Normal := WU.isNormal'
  letI : (WK : Subgroup G).Normal := WK.isNormal'
  letI : ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G))).Normal :=
    Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
  haveI : NeZero i.toNat := ⟨by omega⟩
  have hdeg : ((i.toNat : ℤ)) = i := Int.toNat_of_nonneg (by omega)
  set CU := Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (WU : Subgroup G))).obj
      (Rep.quotientToInvariants C (WU : Subgroup G)))
    ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G))) with hCU
  set CK := Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (WK : Subgroup G))).obj
      (Rep.quotientToInvariants C (WK : Subgroup G)))
    ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G))) with hCK
  exact eqToHom (show (_root_.tateCohomologyFunctor i).obj CU
          = tateCohomology CU (i.toNat : ℤ) by rw [hdeg]) ≫
    (TateCohomology.tateCohomologyIsoGroupCohomology CU i.toNat).hom ≫
    homLayerReducedInflationOrdinary A C U K WU WK hUK hWUK hfixU i.toNat ≫
    (TateCohomology.tateCohomologyIsoGroupCohomology CK i.toNat).inv ≫
    eqToHom (show tateCohomology CK (i.toNat : ℤ)
          = (_root_.tateCohomologyFunctor i).obj CK by rw [hdeg])

omit [TotallyDisconnectedSpace G] in
/-- **Positive-degree compatibility** of the reduced-target inflation transition
with ordinary group-cohomology change-of-group inflation.  The Tate transition
`homLayerReducedInflation` is, after conjugating by the comparison isomorphisms
`tateCohomologyIsoGroupCohomology` and the degree relabel `(i.toNat : ℤ) = i`,
exactly the ordinary `homLayerReducedInflationOrdinary` at degree `i.toNat`.
This is definitional (the Tate transition is *defined* as this conjugate); the
square child `class-formations-8-3-1-1-1-1-4-1-1-2` uses it to cancel the
comparison isos and reduce the reduced-target inflation square to the ordinary
change-of-group square, i.e. to `TateCohomology.inf_change_of_group`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — Tate/ordinary inflation compatibility, `i ≥ 2`
theorem homLayerReducedInflation_eq (A C : Rep ℤ G)
    (U K WU WK : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G))
    (hWUK : (WK : Subgroup G) ≤ (WU : Subgroup G))
    (hfixU : IsFixedBy A (WU : Subgroup G)) (i : ℤ) (hi : 2 ≤ i) :
    letI : (WU : Subgroup G).Normal := WU.isNormal'
    letI : (WK : Subgroup G).Normal := WK.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G))).Normal :=
      Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI : NeZero i.toNat := ⟨by omega⟩
    homLayerReducedInflation A C U K WU WK hUK hWUK hfixU i hi
      = eqToHom (show (_root_.tateCohomologyFunctor i).obj
              (Rep.quotientToInvariants
                ((Rep.ihom (Rep.quotientToInvariants A (WU : Subgroup G))).obj
                  (Rep.quotientToInvariants C (WU : Subgroup G)))
                ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G))))
            = tateCohomology
                (Rep.quotientToInvariants
                ((Rep.ihom (Rep.quotientToInvariants A (WU : Subgroup G))).obj
                    (Rep.quotientToInvariants C (WU : Subgroup G)))
                  ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G))))
                (i.toNat : ℤ) by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i)]) ≫
        (TateCohomology.tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants
              ((Rep.ihom (Rep.quotientToInvariants A (WU : Subgroup G))).obj
                (Rep.quotientToInvariants C (WU : Subgroup G)))
              ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G)))) i.toNat).hom ≫
        homLayerReducedInflationOrdinary A C U K WU WK hUK hWUK hfixU i.toNat ≫
        (TateCohomology.tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants
              ((Rep.ihom (Rep.quotientToInvariants A (WK : Subgroup G))).obj
                (Rep.quotientToInvariants C (WK : Subgroup G)))
              ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G)))) i.toNat).inv ≫
        eqToHom (show tateCohomology
                (Rep.quotientToInvariants
              ((Rep.ihom (Rep.quotientToInvariants A (WK : Subgroup G))).obj
                    (Rep.quotientToInvariants C (WK : Subgroup G)))
                  ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G))))
                (i.toNat : ℤ)
            = (_root_.tateCohomologyFunctor i).obj
              (Rep.quotientToInvariants
              ((Rep.ihom (Rep.quotientToInvariants A (WK : Subgroup G))).obj
                  (Rep.quotientToInvariants C (WK : Subgroup G)))
                ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G))))
              by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i)]) := by
  rfl

end ClassFieldTheory
