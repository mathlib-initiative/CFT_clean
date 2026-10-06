/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.CofinalLayerHomTNPos
import CFT.ClassFormations.CofinalLayerHomTNPosResidualCoeffTransport

/-!
# Coefficient clause of the cofinal Hom-side positive-degree naturality square (`-3-2-2`)

This module assembles the **coefficient clause** of the per-transition naturality
square of the cofinal relative Nakayama–Tate factor
(`cofinalHomSidePosLayerRelativeNTEquiv_naturality`,
`CofinalLayerHomTNPosRelativeNTNatural.lean`).  For a transition `f : U ⟶ K` in
`(OpenNormalSubgroup G)ᵒᵖ` (so `K.unop ≤ U.unop`) trivializing only `A`
(`hAU : IsFixedBy A U.unop`) — the class module `C` is NOT trivialized (route 2) —
it proves

```
eL_K (cofinalHomSidePosLayerReducedHomTransition A fm i hi f hAU x)
  = Ttate (finiteHeartHomInflationMul (C^U)^{N_U} q̄ (A^U)^{N_U} i hi (eL_U x))
```

where

* `eL_• = cofinalLayerCoeffEquiv N_• (Rep.quotientToInvariants A •.unop)
  (Rep.quotientToInvariants C •.unop) htriv i`
  is the `homFixedRepIso`-transported coefficient equiv exposed by `-3-1`
  (`CofinalLayerNakayamaTatePontryagin.lean`);
* `q̄ = homReducedQuot U.unop K.unop U.unop K.unop … : Q_K ↠ Q_U` is the reduced
  quotient surjection (`HomLayerReducedInflation.lean`);
* `finiteHeartHomInflationMul` is the abstract Tate Hom inflation
  (`FiniteNakayamaTatePontryaginNat.lean`); and
* `Ttate = coeffTransportTateMor` is the Tate-level coefficient transport
  **morphism** from `-3-2-1` (`CofinalLayerHomTNPosResidualCoeffTransport.lean`)
  — **required**, the two sides live in different coefficient objects over `Q_K`
  without it.  Route 2: the C-side reconciliation is only the honest forward
  morphism `residualCoeffReconMorphismC` (needs `K ≤ U` only), so `Ttate`
  degrades from an iso to a morphism and the clause carries only `hAU`.

## Route

Both sides reduce to `groupCohomology.map q̄ (—) i.toNat` at ordinary level (LHS via
`cofinalHomSidePosLayerReducedHomTransition_eq` + `homLayerReducedInflation_eq`;
RHS via the `tateSurjInflation` shape of `finiteHeartHomInflationMul`), with
coefficient morphisms `homReducedCoeffMap` (LHS) and `resIhomIso` (RHS).  The
single `Rep ℤ Q_K`-morphism identity relating them is `homReducedCoeffMap_eq`
(`-3-2-1`, DELIVERABLE 2); naturality/bifunctoriality of `groupCohomology.map` in
the coefficient argument reduces the whole clause to it, threading `T` and the two
`homFixedRepIso` identifications (which cancel against `eL`).

`ClassFormations`-local (no `CFT/Duality/` import).  No new axioms.
-/

open CategoryTheory Rep Opposite CFT.ProfiniteCohomology

namespace CFT.ClassFormations

open CFT.ProfiniteCohomology (IsFixedBy)

/-- Mathlib's `tateCohomology` needs `Fintype`; the binders here are `[Finite _]`. Replaces
port-source's file-level `Fintype.ofFinite` local instance (rule 1). -/
private noncomputable local instance instFintypeOfFiniteResidualCoeffClause
    (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] {C : Rep ℤ G}

omit [CompactSpace G] [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Module.Free ℤ A] in
/-- **Ordinary-level coefficient square** underlying the Tate coefficient clause
`-3-2-2`.  At ordinary group cohomology (degree `n`), the reduced-target inflation
`homLayerReducedInflationOrdinary` (`= groupCohomology.map q̄ homReducedCoeffMap n`)
post-composed with the `N_K`-level `homFixedRepIso` change-of-coefficient equals
the `N_U`-level `homFixedRepIso` followed by the identity-coefficient inflation
`groupCohomology.map q̄ (𝟙 …) n` and the `resIhomIso`/`coeffTransportIso`
coefficient reconciliations.  This is the ordinary avatar of the Tate square; the
Tate clause reduces to it by cancelling the `tateCohomologyIsoGroupCohomology`
comparison isos.  Proof: fuse every factor into a single `groupCohomology.map q̄`
via `groupCohomology.map_comp`, then `map_hom_congr` reduces the whole square to
the `Rep ℤ Q_K`-morphism identity `homReducedCoeffMap_eq` (the two `homFixedRepIso`
conjugations cancel `d⁻¹ ≫ d`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); tn:nakayama-tate (Hom form)
-- (ordinary-level coefficient square of the cofinal Hom-side positive-degree clause)
theorem cofinalHomSidePosLayerReducedHomTransition_coeffClause_ordinary
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (hAU : IsFixedBy A (U.unop : Subgroup G)) (n : ℕ) :
    letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
    letI : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
    letI : ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))).Normal :=
      Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G))).Normal :=
      Subgroup.Normal.map (K.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    homLayerReducedInflationOrdinary A C U.unop K.unop U.unop K.unop
          (leOfHom f.unop) (leOfHom f.unop) hAU n
        ≫ groupCohomology.map (MonoidHom.id _)
            (homFixedRepIso (Rep.quotientToInvariants A (K.unop : Subgroup G))
              (Rep.quotientToInvariants C (K.unop : Subgroup G))
              (homReducedN K.unop) (homReducedN_triv A K.unop (hAU.mono (leOfHom f.unop)))).hom n
      = groupCohomology.map (MonoidHom.id _)
            (homFixedRepIso (Rep.quotientToInvariants A (U.unop : Subgroup G))
              (Rep.quotientToInvariants C (U.unop : Subgroup G))
              (homReducedN U.unop) (homReducedN_triv A U.unop hAU)).hom n
        ≫ groupCohomology.map
            (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop))
            (𝟙 (Rep.res (homReducedQuot U.unop K.unop U.unop K.unop
                (leOfHom f.unop) (leOfHom f.unop))
              ((Rep.ihom
                  (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
                  ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))).obj
                (Rep.quotientToInvariants (Rep.quotientToInvariants C (U.unop : Subgroup G))
                  ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))))) n
        ≫ groupCohomology.map (MonoidHom.id _)
            (resIhomIso (homReducedQuot U.unop K.unop U.unop K.unop
                (leOfHom f.unop) (leOfHom f.unop))
              (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
                ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (U.unop : Subgroup G))
                ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))).hom n
        ≫ groupCohomology.map (MonoidHom.id _)
            (coeffTransportMor A C U.unop K.unop (leOfHom f.unop) hAU) n := by
  let : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
  let : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
  let : ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))).Normal :=
    Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G))).Normal :=
    Subgroup.Normal.map (K.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
  rw [homLayerReducedInflationOrdinary]
  rw [← groupCohomology.map_comp, ← groupCohomology.map_comp, ← groupCohomology.map_comp,
    ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ n
  · simp only [MonoidHom.comp_id, MonoidHom.id_comp]
  · rw [homReducedCoeffMap_eq_mor]
    have hinv : ∀ {X Y : Rep ℤ ((G ⧸ (K.unop : Subgroup G)) ⧸
        ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G))))} (e : X ≅ Y),
        e.hom.hom.toLinearMap ∘ₗ e.inv.hom.toLinearMap = LinearMap.id := fun e => by
      rw [← Representation.IntertwiningMap.comp_toLinearMap, ← Rep.hom_comp, Iso.inv_hom_id,
        Rep.hom_id, Representation.IntertwiningMap.toLinearMap_id]
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
      Rep.resMap_hom_toLinearMap, Rep.hom_id, Representation.IntertwiningMap.toLinearMap_id,
      LinearMap.comp_id]
    rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hinv,
      LinearMap.id_comp]

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Module.Free ℤ A] in
/-- **Tate-level coefficient square** underlying the coefficient clause `-3-2-2`.
The morphism-level identity, in `ModuleCat ℤ` at Tate degree `i` (`i ≥ 2`), that the
element-level clause `cofinalHomSidePosLayerReducedHomTransition_coeffClause`
consumes after stripping the `Multiplicative`/`AddEquiv.toMultiplicative` wrappers:
the reduced Hom-side inflation transition `homLayerReducedInflation` post-composed
with the `N_K`-level `homFixedRepIso` equals the `N_U`-level `homFixedRepIso`
followed by the abstract Tate Hom inflation `finiteHeartHomInflation` and the
`resIhomIso`/`coeffTransportIso` coefficient reconciliations (all as
`(tateCohomologyFunctor i).map`).

Reduction route (for the proof task): both `homLayerReducedInflation` (via
`homLayerReducedInflation_eq`) and `finiteHeartHomInflation` (= `tateSurjInflation`,
definitionally) are `eqToHom ≫ tateIso.hom ≫ groupCohomology.map q̄ (–) i.toNat ≫
tateIso.inv ≫ eqToHom` conjugates; each `(tateCohomologyFunctor i).map φ` factor
conjugates to `groupCohomology.map (𝟙) φ i.toNat` via
`CFT.Foundations.tateCohomologyFunctor_map_comp_isoGroupCohomology` (at degree
`i.toNat`, bridged to degree `i` by the `Int.toNat_of_nonneg` relabel and
`eqToHom` degree transport, cf. `CFT.Cup.tateCohomologyFunctor_map_eqToHom`).
After `simp` cancels the comparison isos (`tateIso.inv ≫ tateIso.hom = 𝟙`) and the
`eqToHom` degree relabels, both sides share the outer
`eqToHom ≫ tateIso_{M_U}.hom ≫ (–) ≫ tateIso_{IHK}.inv ≫ eqToHom` conjugation and the
inner ordinary identity is exactly
`cofinalHomSidePosLayerReducedHomTransition_coeffClause_ordinary` (already proved
in this module). -/
-- blueprint.tex cf:nakayama-tate-profinite (Tate coefficient square of the cofinal Hom-side
--   positive-degree clause, `i ≥ 2`); tn:nakayama-tate (Hom form)
theorem cofinalHomSidePosLayerReducedHomTransition_tateSquare
    (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (hAU : IsFixedBy A (U.unop : Subgroup G)) :
    letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
    letI : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
    letI : ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))).Normal :=
      Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G))).Normal :=
      Subgroup.Normal.map (K.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI : Finite (G ⧸ (U.unop : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen _ (U.unop).isOpen
    haveI : Finite (G ⧸ (K.unop : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen _ (K.unop).isOpen
    letI : Fintype (G ⧸ (U.unop : Subgroup G)) := Fintype.ofFinite _
    letI : Fintype (G ⧸ (K.unop : Subgroup G)) := Fintype.ofFinite _
    letI : DecidableEq (G ⧸ (U.unop : Subgroup G)) := Classical.decEq _
    letI : DecidableEq (G ⧸ (K.unop : Subgroup G)) := Classical.decEq _
    haveI : Finite ((G ⧸ (U.unop : Subgroup G)) ⧸
        ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
      Finite.of_surjective _ (QuotientGroup.mk'_surjective _)
    haveI : Finite ((G ⧸ (K.unop : Subgroup G)) ⧸
        ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))) :=
      Finite.of_surjective _ (QuotientGroup.mk'_surjective _)
    -- Name the residual double-quotient `Fintype`/`DecidableEq` instances in the raw
    -- `Subgroup.map` form (used by `homLayerReducedInflation`/`finiteHeartHomInflation`).
    -- With `homReducedN` locally reducible (`attribute [local reducible]` above), the
    -- `homFixedRepIso` layer's `homReducedN`-form quotient unfolds to this same form and
    -- instance search returns exactly these terms, so the comparison-iso junctions of
    -- the Tate square cancel syntactically (`Iso.inv_hom_id`).  Without the shared
    -- instances the `homReducedN`-form `Fintype`/`DecidableEq` would resolve to a
    -- *distinct* (though defeq) derived instance and the junctions would not cancel.
    letI : Fintype ((G ⧸ (U.unop : Subgroup G)) ⧸
        ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
      Fintype.ofFinite _
    letI : Fintype ((G ⧸ (K.unop : Subgroup G)) ⧸
        ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))) :=
      Fintype.ofFinite _
    letI : DecidableEq ((G ⧸ (U.unop : Subgroup G)) ⧸
        ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
      Classical.decEq _
    letI : DecidableEq ((G ⧸ (K.unop : Subgroup G)) ⧸
        ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))) :=
      Classical.decEq _
    homLayerReducedInflation A C U.unop K.unop U.unop K.unop
          (leOfHom f.unop) (leOfHom f.unop) hAU i hi
        ≫ (_root_.tateCohomologyFunctor i).map
            (homFixedRepIso (Rep.quotientToInvariants A (K.unop : Subgroup G))
              (Rep.quotientToInvariants C (K.unop : Subgroup G))
              (homReducedN K.unop) (homReducedN_triv A K.unop (hAU.mono (leOfHom f.unop)))).hom
      = (_root_.tateCohomologyFunctor i).map
            (homFixedRepIso (Rep.quotientToInvariants A (U.unop : Subgroup G))
              (Rep.quotientToInvariants C (U.unop : Subgroup G))
              (homReducedN U.unop) (homReducedN_triv A U.unop hAU)).hom
        ≫ finiteHeartHomInflation
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (U.unop : Subgroup G))
              ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))
            (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop))
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
              ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))
            i hi
        ≫ (_root_.tateCohomologyFunctor i).map
            (resIhomIso (homReducedQuot U.unop K.unop U.unop K.unop
                (leOfHom f.unop) (leOfHom f.unop))
              (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
                ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (U.unop : Subgroup G))
                ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))).hom
        ≫ (_root_.tateCohomologyFunctor i).map
            (coeffTransportMor A C U.unop K.unop (leOfHom f.unop) hAU) := by
  let : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
  let : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
  let : ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))).Normal :=
    Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G))).Normal :=
    Subgroup.Normal.map (K.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
  have : Finite (G ⧸ (U.unop : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen _ (U.unop).isOpen
  have : Finite (G ⧸ (K.unop : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen _ (K.unop).isOpen
  let : Fintype (G ⧸ (U.unop : Subgroup G)) := Fintype.ofFinite _
  let : Fintype (G ⧸ (K.unop : Subgroup G)) := Fintype.ofFinite _
  let : DecidableEq (G ⧸ (U.unop : Subgroup G)) := Classical.decEq _
  let : DecidableEq (G ⧸ (K.unop : Subgroup G)) := Classical.decEq _
  have : Finite ((G ⧸ (U.unop : Subgroup G)) ⧸
      ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
    Finite.of_surjective _ (QuotientGroup.mk'_surjective _)
  have : Finite ((G ⧸ (K.unop : Subgroup G)) ⧸
      ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))) :=
    Finite.of_surjective _ (QuotientGroup.mk'_surjective _)
  -- Name the residual double-quotient `Fintype`/`DecidableEq` instances (in the raw
  -- `Subgroup.map` form).  With `homReducedN` locally reducible (see the
  -- `attribute [local reducible]` above the theorem) instance search for the
  -- `homReducedN`-form quotient unfolds to this same `Subgroup.map` form and returns
  -- exactly these terms, so the `tateCohomologyIsoGroupCohomology` comparison-iso
  -- junctions in the Tate square cancel syntactically.
  let : Fintype ((G ⧸ (U.unop : Subgroup G)) ⧸
      ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
    Fintype.ofFinite _
  let : Fintype ((G ⧸ (K.unop : Subgroup G)) ⧸
      ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))) :=
    Fintype.ofFinite _
  let : DecidableEq ((G ⧸ (U.unop : Subgroup G)) ⧸
      ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
    Classical.decEq _
  let : DecidableEq ((G ⧸ (K.unop : Subgroup G)) ⧸
      ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))) :=
    Classical.decEq _
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) :=
    ⟨i.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have : NeZero n := ⟨by omega⟩
  have hconv : ∀ {Q : Type} [Group Q] [Finite Q] [DecidableEq Q]
      {X Y : Rep ℤ Q} (φ : X ⟶ Y),
      (_root_.tateCohomologyFunctor (n : ℤ)).map φ
        = (CFT.Foundations.tateCohomologyIsoGroupCohomology X n).hom
          ≫ groupCohomology.map (MonoidHom.id Q) φ n
          ≫ (CFT.Foundations.tateCohomologyIsoGroupCohomology Y n).inv := by
    intro Q _ _ _ X Y φ
    have hnat := CFT.Foundations.tateCohomologyFunctor_map_comp_isoGroupCohomology
      (k := ℤ) (G := Q) φ n
    rw [groupCohomology.functor_map] at hnat
    rw [← Category.assoc]
    exact (CategoryTheory.Iso.eq_comp_inv _).mpr hnat
  have hord := cofinalHomSidePosLayerReducedHomTransition_coeffClause_ordinary
    (A := A) (C := C) (f := f) (hAU := hAU) (n := n)
  simp only [homReducedN] at hord
  rw [homLayerReducedInflation_eq, hconv, hconv, hconv, hconv]
  -- Unfold `homReducedN` to the raw `Subgroup.map` form (matching
  -- `homLayerReducedInflation`), then cancel the internal comparison isos
  -- (`tateIso.inv ≫ tateIso.hom = 𝟙`) and the degree-relabel `eqToHom`s.
  simp only [homReducedN, finiteHeartHomInflation, tateSurjInflation, Int.toNat_natCast,
    Category.assoc, Iso.inv_hom_id_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id]
  -- The residual comparison-iso junctions `isoGC(X).inv ≫ isoGC(X).hom` now cancel
  -- during the `simp only […, Iso.inv_hom_id_assoc, …]` above: with `homReducedN`
  -- locally reducible the two `isoGC` factors of each junction (one from the
  -- `homFixedRepIso`/`homReducedN` side, one from `finiteHeartHomInflation`'s raw
  -- `Subgroup.map` side) carry the *same* `Fintype`/`DecidableEq` terms, so
  -- `Iso.inv_hom_id` fires and `reassoc_of% hord` closes the ordinary square.
  rw [reassoc_of% hord]

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Module.Free ℤ A] in
/-- **Coefficient clause `-3-2-2`.**  The `homFixedRepIso`-transported coefficient
equiv `eL` intertwines the reduced Hom-side inflation transition
`cofinalHomSidePosLayerReducedHomTransition` (over `q̄` mod `T`) with the abstract
Tate Hom inflation `finiteHeartHomInflationMul`, after transporting the abstract
side through the Tate-level coefficient transport morphism
`Ttate = coeffTransportTateMor` (route 2: carries only `hAU`, no `hfixC`).

The `T`/`Ttate` factor is REQUIRED: the two sides land in different coefficient
objects over `Q_K` (`Hom((A^K)^{N_K},(C^K)^{N_K})` vs.
`Hom(res q̄ (A^U)^{N_U}, res q̄ (C^U)^{N_U})`); see `-3-2` / `-3-2-1`. -/
-- blueprint.tex cf:nakayama-tate-profinite (coefficient clause of the cofinal Hom-side
--   positive-degree naturality square, `i ≥ 2`); tn:nakayama-tate (Hom form)
theorem cofinalHomSidePosLayerReducedHomTransition_coeffClause
    (fm : FormationModule C) (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (hAU : IsFixedBy A (U.unop : Subgroup G))
    (x : Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (U.unop : Subgroup G))).obj
            (Rep.quotientToInvariants C (U.unop : Subgroup G)))
          ((U.unop : Subgroup G).map
            (QuotientGroup.mk' (U.unop : Subgroup G)))))) :
    letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
    letI : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
    haveI : Finite (G ⧸ (U.unop : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen _ (U.unop).isOpen
    haveI : Finite (G ⧸ (K.unop : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen _ (K.unop).isOpen
    letI : Fintype (G ⧸ (U.unop : Subgroup G)) := Fintype.ofFinite _
    letI : Fintype (G ⧸ (K.unop : Subgroup G)) := Fintype.ofFinite _
    letI : DecidableEq (G ⧸ (U.unop : Subgroup G)) := Classical.decEq _
    letI : DecidableEq (G ⧸ (K.unop : Subgroup G)) := Classical.decEq _
    letI : ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))).Normal :=
      Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G))).Normal :=
      Subgroup.Normal.map (K.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI : Finite ((G ⧸ (U.unop : Subgroup G)) ⧸
        ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
      Finite.of_surjective _ (QuotientGroup.mk'_surjective _)
    haveI : Finite ((G ⧸ (K.unop : Subgroup G)) ⧸
        ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))) :=
      Finite.of_surjective _ (QuotientGroup.mk'_surjective _)
    letI : Fintype ((G ⧸ (U.unop : Subgroup G)) ⧸
        ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
      Fintype.ofFinite _
    letI : Fintype ((G ⧸ (K.unop : Subgroup G)) ⧸
        ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))) :=
      Fintype.ofFinite _
    letI : DecidableEq ((G ⧸ (U.unop : Subgroup G)) ⧸
        ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
      Classical.decEq _
    letI : DecidableEq ((G ⧸ (K.unop : Subgroup G)) ⧸
        ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))) :=
      Classical.decEq _
    cofinalLayerCoeffEquiv
        ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))
        (Rep.quotientToInvariants A (K.unop : Subgroup G))
        (Rep.quotientToInvariants C (K.unop : Subgroup G))
        (homReducedN_triv A K.unop (hAU.mono (leOfHom f.unop))) i
        (cofinalHomSidePosLayerReducedHomTransition A fm i hi f hAU x)
      = Multiplicative.ofAdd
          ((coeffTransportTateMor A C U.unop K.unop (leOfHom f.unop) hAU i).hom
            (Multiplicative.toAdd
              (finiteHeartHomInflationMul
                  (Rep.quotientToInvariants (Rep.quotientToInvariants C (U.unop : Subgroup G))
                  ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))
                (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop))
                (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
                  ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))
                i hi
              (cofinalLayerCoeffEquiv
                ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))
                (Rep.quotientToInvariants A (U.unop : Subgroup G))
                (Rep.quotientToInvariants C (U.unop : Subgroup G))
                (homReducedN_triv A U.unop hAU) i x)))) := by
  classical
  let : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
  let : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
  let : ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))).Normal :=
    Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G))).Normal :=
    Subgroup.Normal.map (K.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
  have : Finite (G ⧸ (U.unop : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen _ (U.unop).isOpen
  have : Finite (G ⧸ (K.unop : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen _ (K.unop).isOpen
  let : Fintype (G ⧸ (U.unop : Subgroup G)) := Fintype.ofFinite _
  let : Fintype (G ⧸ (K.unop : Subgroup G)) := Fintype.ofFinite _
  let : DecidableEq (G ⧸ (U.unop : Subgroup G)) := Classical.decEq _
  let : DecidableEq (G ⧸ (K.unop : Subgroup G)) := Classical.decEq _
  have : Finite ((G ⧸ (U.unop : Subgroup G)) ⧸
      ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
    Finite.of_surjective _ (QuotientGroup.mk'_surjective _)
  have : Finite ((G ⧸ (K.unop : Subgroup G)) ⧸
      ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))) :=
    Finite.of_surjective _ (QuotientGroup.mk'_surjective _)
  let : Fintype ((G ⧸ (U.unop : Subgroup G)) ⧸
      ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
    Fintype.ofFinite _
  let : Fintype ((G ⧸ (K.unop : Subgroup G)) ⧸
      ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))) :=
    Fintype.ofFinite _
  let : DecidableEq ((G ⧸ (U.unop : Subgroup G)) ⧸
      ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
    Classical.decEq _
  let : DecidableEq ((G ⧸ (K.unop : Subgroup G)) ⧸
      ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))) :=
    Classical.decEq _
  -- Morphism-level Tate square (proof deferred to probe assembly).
  have hsq :
      homLayerReducedInflation A C U.unop K.unop U.unop K.unop
            (leOfHom f.unop) (leOfHom f.unop) hAU i hi
          ≫ (_root_.tateCohomologyFunctor i).map
              (homFixedRepIso (Rep.quotientToInvariants A (K.unop : Subgroup G))
                (Rep.quotientToInvariants C (K.unop : Subgroup G))
                (homReducedN K.unop) (homReducedN_triv A K.unop (hAU.mono (leOfHom f.unop)))).hom
        = (_root_.tateCohomologyFunctor i).map
              (homFixedRepIso (Rep.quotientToInvariants A (U.unop : Subgroup G))
                (Rep.quotientToInvariants C (U.unop : Subgroup G))
                (homReducedN U.unop) (homReducedN_triv A U.unop hAU)).hom
          ≫ finiteHeartHomInflation
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (U.unop : Subgroup G))
                ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))
              (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop))
              (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
                ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))
              i hi
          ≫ (_root_.tateCohomologyFunctor i).map
              (resIhomIso (homReducedQuot U.unop K.unop U.unop K.unop
                  (leOfHom f.unop) (leOfHom f.unop))
                (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
                  ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))
                (Rep.quotientToInvariants (Rep.quotientToInvariants C (U.unop : Subgroup G))
                  ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))).hom
          ≫ (_root_.tateCohomologyFunctor i).map
              (coeffTransportMor A C U.unop K.unop (leOfHom f.unop) hAU) :=
    cofinalHomSidePosLayerReducedHomTransition_tateSquare A i hi f hAU
  have happ := congrArg
    (fun m => (ModuleCat.Hom.hom m) (Multiplicative.toAdd x)) hsq
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  exact congrArg Multiplicative.ofAdd happ

end CFT.ClassFormations
