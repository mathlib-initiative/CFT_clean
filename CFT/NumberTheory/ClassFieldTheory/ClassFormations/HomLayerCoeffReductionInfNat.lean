/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.HomLayerReducedInflation


/-!
# Coefficient-reduction inflation square for the Hom-side reduction layer (`i ≥ 2`)

This module discharges `class-formations-8-3-1-1-1-1-4-1-1-2`: the **coefficient-
reduction commuting square** for `homLayerCoeffReductionCohomologyIso`.

For a transition `f : U ⟶ K` in `(OpenNormalSubgroup G)ᵒᵖ` (i.e. `K ≤ U`) with
shrinking reduction groups `W_K ≤ W_U` (`W_U` acting trivially on `A`), the two
coefficient-reduction cohomology isos `homLayerCoeffReductionCohomologyIso` at `U`
and `K` intertwine

* the **source Tate inflation** `homLayerSourceInflation`
  `Ĥⁱ(G/U, Hom(A,C)^U) ⟶ Ĥⁱ(G/K, Hom(A,C)^K)` — the `Ĥⁱ`-conjugate of the ordinary
  finite-layer inflation `ContinuousCohomology.inflationMap`, and
* the **reduced-target inflation transition** `homLayerReducedInflation`
  (`class-formations-8-3-1-1-1-1-4-1-1-1`).

## Route

Tate cohomology has no functoriality along the non-iso quotient surjections
involved, so the whole square is reduced to the **ordinary group-cohomology
level** (`i ≥ 2 ⇒ NeZero i.toNat`), where the comparison isomorphism
`tateCohomologyIsoGroupCohomology` (`Ĥⁿ ≅ Hⁿ`, `n ≥ 1`) applies.  There the square
becomes `homLayerCoeffReductionOrdinarySquare`, a square of `groupCohomology.map`
maps proved by `groupCohomology.map_comp` + `groupCohomology.map_congr`: the two
composite change-of-group homs agree (`homLayerCoeffReductionRelabelHom`, the
Noether-III naturality triangle) and the two coefficient morphisms agree on
underlying vectors (identity-on-`Hom`-vectors inclusions).

## Main results

* `ClassFieldTheory.homLayerSourceInflation` — the source Tate inflation.
* `ClassFieldTheory.homLayerCoeffReductionOrdinarySquare` — the ordinary
  group-cohomology square.
* `ClassFieldTheory.homLayerCoeffReductionCohomologyIso_naturality_inf` — the
  Tate-level coefficient-reduction inflation square (the deliverable).
-/

@[expose] public section

open CategoryTheory Rep

namespace ClassFieldTheory

-- Route P (p15-finite-refactor-8-2): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).

open ContinuousCohomology (IsDiscrete IsFixedBy inflationMap fixedIncl)
open TateCohomology
  (quotMap quotInvariantsChange tateCohomologyIsoGroupCohomology
   tateCohomologyIsoOfCompatiblePair tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology)
open Representation (invariants)

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Source Tate inflation** for the un-reduced Hom layer (`i ≥ 2`):
`Ĥⁱ(G/U, Hom(A,C)^U) ⟶ Ĥⁱ(G/K, Hom(A,C)^K)` for `K ≤ U`.

Since Tate cohomology has no functoriality along the non-iso surjection
`G/K ↠ G/U`, this is the ordinary finite-layer inflation
`ContinuousCohomology.inflationMap ((Rep.ihom A).obj C)` at degree `i.toNat`
(valid as `i ≥ 2 ⇒ NeZero i.toNat`), transported up through the comparison iso
`tateCohomologyIsoGroupCohomology` at both endpoints, with the degree relabel
`(i.toNat : ℤ) = i`. -/
-- blueprint.tex profinite-cohom:colim (inflation `Hⁱ(G/U,Hom^U) → Hⁱ(G/K,Hom^K)`), Tate form
noncomputable def homLayerSourceInflation (A C : Rep ℤ G) (U K : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G)) (i : ℤ) (hi : 2 ≤ i) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (K : Subgroup G).Normal := K.isNormal'
    (_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G)) ⟶
      (_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom A).obj C) (K : Subgroup G)) := by
  classical
  letI : (U : Subgroup G).Normal := U.isNormal'
  letI : (K : Subgroup G).Normal := K.isNormal'
  haveI : NeZero i.toNat := ⟨by omega⟩
  have hdeg : ((i.toNat : ℤ)) = i := Int.toNat_of_nonneg (by omega)
  set XU := Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G) with hXU
  set XK := Rep.quotientToInvariants ((Rep.ihom A).obj C) (K : Subgroup G) with hXK
  exact eqToHom (show (_root_.tateCohomologyFunctor i).obj XU
          = tateCohomology XU (i.toNat : ℤ) by rw [hdeg]) ≫
    (TateCohomology.tateCohomologyIsoGroupCohomology XU i.toNat).hom ≫
    inflationMap (A := (Rep.ihom A).obj C) hUK i.toNat ≫
    (TateCohomology.tateCohomologyIsoGroupCohomology XK i.toNat).inv ≫
    eqToHom (show tateCohomology XK (i.toNat : ℤ)
          = (_root_.tateCohomologyFunctor i).obj XK by rw [hdeg])

omit [TotallyDisconnectedSpace G] in
/-- **Positive-degree compatibility** of the source Tate inflation with ordinary
finite-layer inflation (`i ≥ 2`): the Tate map `homLayerSourceInflation` is the
ordinary `inflationMap` conjugated by the comparison isos.  Definitional
(`rfl`). -/
theorem homLayerSourceInflation_eq (A C : Rep ℤ G) (U K : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G)) (i : ℤ) (hi : 2 ≤ i) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (K : Subgroup G).Normal := K.isNormal'
    haveI : NeZero i.toNat := ⟨by omega⟩
    homLayerSourceInflation A C U K hUK i hi
      = eqToHom (show (_root_.tateCohomologyFunctor i).obj
              (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G))
            = tateCohomology
                (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G)) (i.toNat : ℤ) by
            rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i)]) ≫
        (TateCohomology.tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G)) i.toNat).hom ≫
        inflationMap (A := (Rep.ihom A).obj C) hUK i.toNat ≫
        (TateCohomology.tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants ((Rep.ihom A).obj C) (K : Subgroup G)) i.toNat).inv ≫
        eqToHom (show tateCohomology
                (Rep.quotientToInvariants ((Rep.ihom A).obj C) (K : Subgroup G)) (i.toNat : ℤ)
            = (_root_.tateCohomologyFunctor i).obj
                (Rep.quotientToInvariants ((Rep.ihom A).obj C) (K : Subgroup G)) by
            rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i)]) := by
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Underlying `mk x ↦ mk (mk x)` computation of the inverse Noether-III relabel
`(quotientQuotientEquivQuotient N M h).symm`. -/
lemma quotientQuotientEquivQuotient_symm_mk (N M : Subgroup G) [N.Normal] [M.Normal]
    (h : N ≤ M) (x : G) :
    (QuotientGroup.quotientQuotientEquivQuotient N M h).symm (QuotientGroup.mk x)
      = QuotientGroup.mk (QuotientGroup.mk x) := by
  rw [MulEquiv.symm_apply_eq]
  exact (QuotientGroup.quotientQuotientEquivQuotientAux_mk_mk N M h x).symm

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Noether-III naturality triangle for the coefficient-reduction relabels.**
The two composite change-of-group homs `G/K →* (G/W_U)/N_U` agree: the inverse
Noether-III relabel `ē_U` at `U` composed with the honest quotient transition
`G/K ↠ G/U` equals the reduced quotient surjection `q̄` composed with `ē_K`.
This is the group-hom square underlying the coefficient-reduction inflation
square; pure group theory (`QuotientGroup.induction_on`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — Noether-III naturality triangle
lemma homLayerCoeffReductionRelabelHom (U K WU WK : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G))
    (hWUK : (WK : Subgroup G) ≤ (WU : Subgroup G))
    (hWU_le : (WU : Subgroup G) ≤ (U : Subgroup G))
    (hWK_le : (WK : Subgroup G) ≤ (K : Subgroup G)) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (K : Subgroup G).Normal := K.isNormal'
    letI : (WU : Subgroup G).Normal := WU.isNormal'
    letI : (WK : Subgroup G).Normal := WK.isNormal'
    (QuotientGroup.quotientQuotientEquivQuotient (WU : Subgroup G) (U : Subgroup G)
          hWU_le).symm.toMonoidHom.comp
        (QuotientGroup.map (K : Subgroup G) (U : Subgroup G) (MonoidHom.id G)
          (by rw [Subgroup.comap_id]; exact hUK))
      = (homReducedQuot U K WU WK hUK hWUK).comp
          (QuotientGroup.quotientQuotientEquivQuotient (WK : Subgroup G) (K : Subgroup G)
            hWK_le).symm.toMonoidHom := by
  let : (U : Subgroup G).Normal := U.isNormal'
  let : (K : Subgroup G).Normal := K.isNormal'
  let : (WU : Subgroup G).Normal := WU.isNormal'
  let : (WK : Subgroup G).Normal := WK.isNormal'
  let : ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G))).Normal :=
    Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
  refine MonoidHom.ext fun x => ?_
  induction x using QuotientGroup.induction_on with
  | H g =>
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, QuotientGroup.map_mk,
      MonoidHom.id_apply, quotientQuotientEquivQuotient_symm_mk, homReducedQuot,
      quotMap]

/-- **Degree relabel of the compatible-pair Tate iso.**  For `m = m'`, the
compatible-pair Tate isomorphism at degree `m` is the one at `m'` conjugated by
the degree-cast `eqToHom`s.  Bookkeeping for transporting the coefficient-
reduction square between the `ℤ`-degree `i` and its `.toNat` avatar. -/
lemma tateCohomologyIsoOfCompatiblePair_hom_degree_cast {k H₁ H₂ : Type}
    [CommRing k] [Group H₁] [Group H₂] [Finite H₁] [Finite H₂]
    (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) {m m' : ℤ} (h : m = m') :
    (tateCohomologyIsoOfCompatiblePair e φ m).hom
      = eqToHom (by rw [h]) ≫ (tateCohomologyIsoOfCompatiblePair e φ m').hom
          ≫ eqToHom (by rw [h]) := by
  subst h; simp

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Ordinary group-cohomology coefficient-reduction inflation square** (`n ≥ 1`).
The genuine mathematical content of the coefficient-reduction inflation square,
at the ordinary group-cohomology level.  The change-of-group map `ē_U` conjugate
of the un-reduced coefficient-reduction iso, composed with the un-reduced
inflation `inflationMap`, equals the reduced-target ordinary inflation
`homLayerReducedInflationOrdinary` composed with the `ē_K` conjugate.

Proof: both composites fold, via `groupCohomology.map_comp`, to a single
`groupCohomology.map`; they agree by `groupCohomology.map_congr` — the change-of-group homs
agree (`homLayerCoeffReductionRelabelHom`) and the two coefficient morphisms are
identity-on-`Hom`-vectors, hence agree on underlying linear maps. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); tn:nakayama-tate (Hom form) — ordinary square
theorem homLayerCoeffReductionOrdinarySquare (A C : Rep ℤ G)
    (U K WU WK : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G))
    (hWUK : (WK : Subgroup G) ≤ (WU : Subgroup G))
    (hWU_le : (WU : Subgroup G) ≤ (U : Subgroup G))
    (hWK_le : (WK : Subgroup G) ≤ (K : Subgroup G))
    (hfixU : IsFixedBy A (WU : Subgroup G)) (n : ℕ) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (K : Subgroup G).Normal := K.isNormal'
    letI : (WU : Subgroup G).Normal := WU.isNormal'
    letI : (WK : Subgroup G).Normal := WK.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G))).Normal :=
      Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
    groupCohomology.map
          (QuotientGroup.quotientQuotientEquivQuotient (WU : Subgroup G) (U : Subgroup G)
            hWU_le).symm.toMonoidHom
          (homLayerCoeffReductionIso A C U WU hfixU hWU_le).symm.hom n
        ≫ inflationMap (A := (Rep.ihom A).obj C) hUK n
      = homLayerReducedInflationOrdinary A C U K WU WK hUK hWUK hfixU n
        ≫ groupCohomology.map
          (QuotientGroup.quotientQuotientEquivQuotient (WK : Subgroup G) (K : Subgroup G)
            hWK_le).symm.toMonoidHom
          (homLayerCoeffReductionIso A C K WK (hfixU.mono hWUK) hWK_le).symm.hom n := by
  let : (U : Subgroup G).Normal := U.isNormal'
  let : (K : Subgroup G).Normal := K.isNormal'
  let : (WU : Subgroup G).Normal := WU.isNormal'
  let : (WK : Subgroup G).Normal := WK.isNormal'
  let : ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G))).Normal :=
    Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
  rw [inflationMap, homLayerReducedInflationOrdinary,
    ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr
    (homLayerCoeffReductionRelabelHom U K WU WK hUK hWUK hWU_le hWK_le) ?_ n
  rw [Rep.hom_comp_toLinearMap _ (fixedIncl hUK), ContinuousCohomology.fixedIncl_hom_toLinearMap]
  refine @LinearMap.ext ℤ ℤ _ _ _ _ _ _ (Rep.hV2 _) (Rep.hV2 _) _ _ _ fun x => Subtype.ext ?_
  refine LinearMap.ext (R := ℤ) (M := A.V) (M₃ := C.V) fun b => ?_
  simp only [LinearMap.comp_apply, Submodule.coe_inclusion, Rep.hom_comp,
    Representation.IntertwiningMap.toLinearMap_apply, Representation.IntertwiningMap.comp_apply]
  rw [Rep.resMap_hom_apply, Rep.resMap_hom_apply, homLayerCoeffReductionIso_symm_hom_apply_coe,
    homLayerCoeffReductionIso_symm_hom_apply_coe, homReducedCoeffMap_hom_apply_coe,
    homReducedCoeffStep]
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [homFixedRepIso_hom_hom_apply_coe, TateCohomology.quotInvariantsChange_hom_apply,
    Submodule.coe_inclusion, Rep.resMap_hom_apply, homFixedRepIso_inv_hom_apply_coe]

omit [TotallyDisconnectedSpace G] in
/-- **Coefficient-reduction inflation square at Tate level** (`i ≥ 2`) — the
deliverable of `class-formations-8-3-1-1-1-1-4-1-1`.

For a transition `f : U ⟶ K` (`K ≤ U`) with shrinking reduction groups
`W_K ≤ W_U` (`W_U` fixing `A`), the two coefficient-reduction cohomology isos
`homLayerCoeffReductionCohomologyIso` at `U` and `K` intertwine the **source Tate
inflation** `homLayerSourceInflation` (un-reduced Hom layer) with the
**reduced-target inflation transition** `homLayerReducedInflation`.

Proof: reduce to the ordinary group-cohomology square
`homLayerCoeffReductionOrdinarySquare` via the comparison iso
`tateCohomologyIsoGroupCohomology` (`i.toNat ≥ 1`), pinning both Tate maps and
both relabel isos to their ordinary avatars (`homLayerSourceInflation_eq`,
`homLayerReducedInflation_eq`,
`tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology`), with degree
relabels `(i.toNat : ℤ) = i` handled by `eqToHom` cancellation. -/
-- blueprint.tex tn:nakayama-tate (Hom form) / foundations:inf-res (Prop. 1.29)
-- (coefficient-reduction Tate inflation square, `i ≥ 2`)
theorem homLayerCoeffReductionCohomologyIso_naturality_inf (A C : Rep ℤ G)
    [Module.Free ℤ A] [Module.Finite ℤ A]
    (U K WU WK : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G))
    (hWUK : (WK : Subgroup G) ≤ (WU : Subgroup G))
    (hWU_le : (WU : Subgroup G) ≤ (U : Subgroup G))
    (hWK_le : (WK : Subgroup G) ≤ (K : Subgroup G))
    (hfixU : IsFixedBy A (WU : Subgroup G)) (i : ℤ) (hi : 2 ≤ i) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (K : Subgroup G).Normal := K.isNormal'
    letI : (WU : Subgroup G).Normal := WU.isNormal'
    letI : (WK : Subgroup G).Normal := WK.isNormal'
    homLayerSourceInflation A C U K hUK i hi
        ≫ (homLayerCoeffReductionCohomologyIso A C K WK (hfixU.mono hWUK) hWK_le i).hom
      = (homLayerCoeffReductionCohomologyIso A C U WU hfixU hWU_le i).hom
        ≫ homLayerReducedInflation A C U K WU WK hUK hWUK hfixU i hi := by
  -- Length (~42 lines): necessary — six `Normal` instances must be pinned, then the
  -- ordinary square (`homLayerCoeffReductionOrdinarySquare`, already extracted) is
  -- transported through the four comparison isos with `eqToHom` degree casts. No further
  -- general lemma; direct, not circular.
  classical
  let : (U : Subgroup G).Normal := U.isNormal'
  let : (K : Subgroup G).Normal := K.isNormal'
  let : (WU : Subgroup G).Normal := WU.isNormal'
  let : (WK : Subgroup G).Normal := WK.isNormal'
  let : ((U : Subgroup G).map (QuotientGroup.mk' (WU : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((K : Subgroup G).map (QuotientGroup.mk' (WK : Subgroup G))).Normal :=
    Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
  have : NeZero i.toNat := ⟨by omega⟩
  have hdeg : ((i.toNat : ℤ)) = i := Int.toNat_of_nonneg (by omega)
  -- Abbreviations for the two Noether-III relabels and coefficient-reduction isos.
  set ēU := (QuotientGroup.quotientQuotientEquivQuotient (WU : Subgroup G) (U : Subgroup G)
    hWU_le).symm with hēU
  set ēK := (QuotientGroup.quotientQuotientEquivQuotient (WK : Subgroup G) (K : Subgroup G)
    hWK_le).symm with hēK
  set φU := (homLayerCoeffReductionIso A C U WU hfixU hWU_le).symm with hφU
  set φK := (homLayerCoeffReductionIso A C K WK (hfixU.mono hWUK) hWK_le).symm with hφK
  -- Ordinary avatars of the two compatible-pair isos (degree `i.toNat`).
  have hcompU := (Iso.eq_comp_inv _).mpr
    (tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology ēU φU i.toNat)
  have hcompK := (Iso.eq_comp_inv _).mpr
    (tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology ēK φK i.toNat)
  -- Reduce the goal to `isoU.inv ≫ src = redInf ≫ isoK.inv` (`.hom` of the compatible pairs).
  have hkey :
      (homLayerCoeffReductionCohomologyIso A C U WU hfixU hWU_le i).inv
            ≫ homLayerSourceInflation A C U K hUK i hi
        = homLayerReducedInflation A C U K WU WK hUK hWUK hfixU i hi
            ≫ (homLayerCoeffReductionCohomologyIso A C K WK (hfixU.mono hWUK) hWK_le i).inv := by
    simp only [homLayerCoeffReductionCohomologyIso, Iso.symm_inv, ← hφU, ← hφK]
    rw [homLayerSourceInflation_eq, homLayerReducedInflation_eq,
      tateCohomologyIsoOfCompatiblePair_hom_degree_cast ēU φU hdeg.symm,
      tateCohomologyIsoOfCompatiblePair_hom_degree_cast ēK φK hdeg.symm,
      hcompU, hcompK]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Iso.inv_hom_id_assoc]
    rw [reassoc_of% homLayerCoeffReductionOrdinarySquare A C U K WU WK hUK hWUK hWU_le
      hWK_le hfixU i.toNat]
  -- Derive the `.hom` form of the deliverable from `hkey`.
  have hsrc := (Iso.inv_comp_eq _).mp hkey
  rw [hsrc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end ClassFieldTheory
