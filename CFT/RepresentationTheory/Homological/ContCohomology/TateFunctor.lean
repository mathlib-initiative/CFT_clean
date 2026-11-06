/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Tate


/-!
# Part 7: coefficient-module functoriality of `tateProfinite`

For a profinite group `G`, the profinite Tate object
`ContinuousCohomology.tateProfinite` (blueprint
`\label{profinite-cohom:tate-profinite}`) is functorial in the discrete
`G`-module of coefficients. This module builds, for a morphism of discrete
`G`-modules `f : A ⟶ B` (`Rep k G`), the induced maps

  `tateProfiniteMap A B f i : tateProfinite A i ⟶ tateProfinite B i`

for both branches of the definition:

* for `i ≤ 0`, `tateProfinite A i` is the cofiltered **limit** of the deflation
  inverse system `tateProfiniteDiagram A i`; the coefficient map is the map of
  limits `limMap` induced by the natural transformation
  `tateProfiniteDiagramNatTrans A B f i` whose `U`-component is
  `(tateCohomologyFunctor i).map (layer map of f at U)`, the finite-layer Tate
  functoriality (`tateCohomologyFunctor`) applied to the induced
  `G/U`-map `A^U ⟶ B^U` (`Rep.quotientToInvariantsFunctor`);

* for `i > 0`, `tateProfinite A i` is the filtered **colimit** of the inflation
  direct system `finiteLayerSystem A i.toNat`; the coefficient map is `colimMap`
  induced by `finiteLayerSystemNatTrans A B f i.toNat`, whose `U`-component is
  `(groupCohomology.functor k (G/U) n).map (layer map of f at U)`.

The **naturality** of the layer maps under the transition maps of each system
(deflation for `i ≤ 0`, inflation for `i > 0`) — i.e. that the `U`-components
really assemble into a natural transformation / cone morphism — is deferred to
follow-up proof tasks (`profinite-cohom-4-1-2-1`, `profinite-cohom-4-1-2-2`).
The **definition** of `tateProfiniteMap` and the **functor laws** (`map_id`,
`map_comp`) are proved here in full.

## Main definitions

* `ContinuousCohomology.fixedRepMap A B f U` — the induced `G/U`-map on fixed
  points `A^U ⟶ B^U`, `(Rep.quotientToInvariantsFunctor U).map f`.
* `ContinuousCohomology.tateProfiniteDiagramNatTrans A B f i hi` — the natural
  transformation of deflation inverse systems (`i ≤ 0`).
* `ContinuousCohomology.finiteLayerSystemNatTrans A B f n` — the natural
  transformation of inflation direct systems (`i > 0`).
* `ContinuousCohomology.tateProfiniteMap A B f i` — the induced map
  `Ĥⁱ(G, A) ⟶ Ĥⁱ(G, B)`.

## Main results

* `tateProfiniteMap_id`, `tateProfiniteMap_comp` — the functor laws.
* `tateProfiniteMap_comp_π` — compatibility with the limit projections `i ≤ 0`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep TateCohomology

namespace ContinuousCohomology

universe u

/-- `limMap` respects composition. (Mathlib provides `limMap_π` but not a named
composition lemma; proved here via `limit.hom_ext`.) -/
private theorem limMap_comp' {J C : Type*} [Category J] [Category C]
    {F G H : J ⥤ C} [HasLimit F] [HasLimit G] [HasLimit H] (α : F ⟶ G) (β : G ⟶ H) :
    limMap (α ≫ β) = limMap α ≫ limMap β := by
  refine limit.hom_ext (fun j => ?_)
  simp

/-- `colimMap` respects composition. -/
private theorem colimMap_comp' {J C : Type*} [Category J] [Category C]
    {F G H : J ⥤ C} [HasColimit F] [HasColimit G] [HasColimit H] (α : F ⟶ G) (β : G ⟶ H) :
    colimMap (α ≫ β) = colimMap α ≫ colimMap β := by
  refine colimit.hom_ext (fun j => ?_)
  simp

/-- `limMap` of the identity is the identity. -/
private theorem limMap_id' {J C : Type*} [Category J] [Category C]
    {F : J ⥤ C} [HasLimit F] : limMap (𝟙 F) = 𝟙 (limit F) := by
  refine limit.hom_ext (fun j => ?_)
  simp

/-- `colimMap` of the identity is the identity. -/
private theorem colimMap_id' {J C : Type*} [Category J] [Category C]
    {F : J ⥤ C} [HasColimit F] : colimMap (𝟙 F) = 𝟙 (colimit F) := by
  refine colimit.hom_ext (fun j => ?_)
  simp

section ProfiniteTateFunctor

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The **layer coefficient map** at an open normal subgroup `U`: the induced map
on `U`-fixed points `A^U ⟶ B^U` of a morphism of discrete `G`-modules
`f : A ⟶ B`, viewed as a morphism of `G/U`-representations. This is the
coefficient functoriality `Rep.quotientToInvariantsFunctor` of `A^U = Rep.quotientToInvariants`. -/
-- blueprint.tex profinite-cohom:tate-profinite (coefficient functoriality on the layers)
@[implicit_reducible]
noncomputable def fixedRepMap (A B : Rep k G) (f : A ⟶ B) (U : Subgroup G) [U.Normal] :
    Rep.quotientToInvariants A U ⟶ Rep.quotientToInvariants B U :=
  (Rep.quotientToInvariantsFunctor (k := k) U).map f

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- On underlying elements, `fixedRepMap` is `f.hom` restricted to the `U`-fixed points (for an
arbitrary normal subgroup `U`; `ClassFieldTheory.fixedRepMap_val` is the open-normal form). -/
theorem fixedRepMap_hom_apply_coe (A B : Rep k G) (f : A ⟶ B) (U : Subgroup G) [U.Normal]
    (y : Rep.quotientToInvariants A U) :
    ((fixedRepMap A B f U).hom y).1 = f.hom y.1 :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
@[simp]
theorem fixedRepMap_id (A : Rep k G) (U : Subgroup G) [U.Normal] :
    fixedRepMap A A (𝟙 A) U = 𝟙 _ := by
  rw [fixedRepMap, CategoryTheory.Functor.map_id]; rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
theorem fixedRepMap_comp (A B C : Rep k G) (f : A ⟶ B) (g : B ⟶ C)
    (U : Subgroup G) [U.Normal] :
    fixedRepMap A C (f ≫ g) U = fixedRepMap A B f U ≫ fixedRepMap B C g U := by
  simp only [fixedRepMap]
  exact (Rep.quotientToInvariantsFunctor (k := k) U).map_comp f g

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- The layer coefficient map induced by the zero morphism is zero. -/
-- blueprint.tex profinite-cohom:tate-profinite (coefficient functoriality: `A^U(0) = 0`)
@[simp]
theorem fixedRepMap_zero (A B : Rep k G) (U : Subgroup G) [U.Normal] :
    fixedRepMap A B (0 : A ⟶ B) U = 0 := by
  rw [fixedRepMap]
  exact Functor.map_zero _ _ _

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Coefficient naturality of the third-isomorphism identification.** The
coefficient Rep-isomorphism `infTransCoeffIso` (the identity on underlying
vectors, `\label{foundations:inf}`) is natural in the coefficient module: the
double-fixed layer map `(A^V)^{U/V} ⟶ (B^V)^{U/V}` induced by `f`, transported
through `infTransCoeffIso`, agrees with the single-fixed layer map `A^U ⟶ B^U`. -/
-- blueprint.tex profinite-cohom:tate-profinite (coefficient naturality, 3rd-iso identification)
theorem infTransCoeffIso_hom_naturality (A B : Rep k G) (f : A ⟶ B)
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    (Rep.resFunctor
        (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G)
          hVU).symm.toMonoidHom).map
        (fixedRepMap (Rep.quotientToInvariants A (V : Subgroup G))
          (Rep.quotientToInvariants B (V : Subgroup G))
          (fixedRepMap A B f (V : Subgroup G)) (quotOfQuot (V : Subgroup G) (U : Subgroup G)))
      ≫ (infTransCoeffIso B (V : Subgroup G) (U : Subgroup G) hVU).hom
      = (infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU).hom
        ≫ fixedRepMap A B f (U : Subgroup G) := by
  apply Rep.hom_ext
  ext x
  simp only [fixedRepMap, infTransCoeffIso, Rep.mkIso_hom,
    Rep.quotientToInvariantsFunctor, infTransCoeffLinearEquiv]
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **The naturality square of the third-isomorphism Tate transport in the
coefficient module.** For `V ≤ U` open normal in `G`, `i : ℤ`, and `f : A ⟶ B`,
the compatible-pair Tate isomorphism `ι = tateCohomologyIsoOfCompatiblePair …`
used inside `tateProfiniteTransition` (blueprint
`\label{profinite-cohom:tate-profinite}`) is natural in the coefficient: the
double-fixed layer Tate map commutes with the single-fixed layer Tate map
through `ι`. Consumed by `profinite-cohom-4-1-2-1`. -/
-- blueprint.tex profinite-cohom:tate-profinite (coefficient naturality of the 3rd-iso transport)
theorem tateCohomologyIsoOfCompatiblePair_infTransCoeff_naturality (A B : Rep k G)
    (f : A ⟶ B) {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (i : ℤ) :
    (_root_.tateCohomologyFunctor i).map
        (fixedRepMap (Rep.quotientToInvariants A (V : Subgroup G))
          (Rep.quotientToInvariants B (V : Subgroup G))
          (fixedRepMap A B f (V : Subgroup G)) (quotOfQuot (V : Subgroup G) (U : Subgroup G)))
      ≫ (tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G) hVU).symm
            (infTransCoeffIso B (V : Subgroup G) (U : Subgroup G) hVU) i).hom
      = (tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G) hVU).symm
            (infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU) i).hom
        ≫ (_root_.tateCohomologyFunctor i).map (fixedRepMap A B f (U : Subgroup G)) :=
  tateCohomologyIsoOfCompatiblePair_naturality
    (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G) hVU).symm
    (infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU)
    (infTransCoeffIso B (V : Subgroup G) (U : Subgroup G) hVU)
    (fixedRepMap (Rep.quotientToInvariants A (V : Subgroup G))
      (Rep.quotientToInvariants B (V : Subgroup G))
      (fixedRepMap A B f (V : Subgroup G)) (quotOfQuot (V : Subgroup G) (U : Subgroup G)))
    (fixedRepMap A B f (U : Subgroup G))
    (infTransCoeffIso_hom_naturality A B f hVU) i

/-- The **natural transformation of deflation inverse systems** induced on the
`i ≤ 0` diagrams by a coefficient morphism `f : A ⟶ B`. Its `U`-component is the
finite-layer Tate functoriality `(tateCohomologyFunctor i).map (fixedRepMap …)`.

Naturality (commutation with the deflation transitions `tateProfiniteTransition`)
is deferred to `profinite-cohom-4-1-2-1`. -/
-- blueprint.tex profinite-cohom:tate-profinite (functoriality of the deflation limit)
-- Length of `naturality` (rule 6): necessary — two named squares (deflation naturality,
-- `deflation_naturality`; transport naturality,
-- `tateCohomologyIsoOfCompatiblePair_infTransCoeff_naturality`) pasted along the unfolding
-- `tateProfiniteTransition_eq`; both squares are already extracted lemmas, and most of the
-- remaining lines are the statement of the first one. No circularity.
@[implicit_reducible]
noncomputable def tateProfiniteDiagramNatTrans (A B : Rep k G) (f : A ⟶ B)
    (i : ℤ) (hi : i ≤ 0) :
    tateProfiniteDiagram A i hi ⟶ tateProfiniteDiagram B i hi where
  app U := (_root_.tateCohomologyFunctor i).map (fixedRepMap A B f (U : Subgroup G))
  naturality := by
    intro V U φ
    -- `φ : V ⟶ U` in the inclusion poset gives `V ≤ U`.
    have hVU : (V : Subgroup G) ≤ (U : Subgroup G) := fun _ hx => (leOfHom φ) hx
    -- The naturality square, with both transitions unfolded to `deflation ≫ (3rd-iso).hom`.
    change tateProfiniteTransition A hVU i hi
        ≫ (_root_.tateCohomologyFunctor i).map (fixedRepMap A B f (U : Subgroup G))
      = (_root_.tateCohomologyFunctor i).map (fixedRepMap A B f (V : Subgroup G))
        ≫ tateProfiniteTransition B hVU i hi
    -- (1) `deflation` is natural in the coefficient module (profinite-cohom-4-1-2-1-1);
    -- the middle map is the double-fixed layer map (defeq to the functor image).
    have l1 : deflation (Rep.quotientToInvariants A (V : Subgroup G))
            (quotOfQuot (V : Subgroup G) (U : Subgroup G)) i hi
          ≫ (_root_.tateCohomologyFunctor i).map
              (fixedRepMap (Rep.quotientToInvariants A (V : Subgroup G))
                (Rep.quotientToInvariants B (V : Subgroup G))
                (fixedRepMap A B f (V : Subgroup G))
                (quotOfQuot (V : Subgroup G) (U : Subgroup G)))
        = (_root_.tateCohomologyFunctor i).map (fixedRepMap A B f (V : Subgroup G))
          ≫ deflation (Rep.quotientToInvariants B (V : Subgroup G))
              (quotOfQuot (V : Subgroup G) (U : Subgroup G)) i hi :=
      deflation_naturality (fixedRepMap A B f (V : Subgroup G))
        (quotOfQuot (V : Subgroup G) (U : Subgroup G)) i hi
    -- (2) the third-isomorphism transport is natural in the coefficient
    -- (profinite-cohom-4-1-2-1-2).
    have l2 := tateCohomologyIsoOfCompatiblePair_infTransCoeff_naturality A B f hVU i
    -- Compose the deflation square then the iso square.
    rw [tateProfiniteTransition_eq, tateProfiniteTransition_eq, Category.assoc, ← l2,
      ← Category.assoc, l1, Category.assoc]

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem tateProfiniteDiagramNatTrans_app (A B : Rep k G) (f : A ⟶ B)
    (i : ℤ) (hi : i ≤ 0) (U : OpenNormalSubgroup G) :
    (tateProfiniteDiagramNatTrans A B f i hi).app U
      = (_root_.tateCohomologyFunctor i).map (fixedRepMap A B f (U : Subgroup G)) := rfl

/-- The **natural transformation of inflation direct systems** induced on the
`i > 0` diagrams (`finiteLayerSystem`) by a coefficient morphism `f : A ⟶ B`.
Its `U`-component is `(groupCohomology.functor k (G/U) n).map (fixedRepMap …)`.

Naturality (commutation with the inflation transitions `inflationMap`) is
deferred to `profinite-cohom-4-1-2-2`. -/
-- blueprint.tex profinite-cohom:tate-profinite (functoriality of the inflation colimit)
@[implicit_reducible]
noncomputable def finiteLayerSystemNatTrans (A B : Rep k G) (f : A ⟶ B) (n : ℕ) :
    finiteLayerSystem A n ⟶ finiteLayerSystem B n where
  app U := (groupCohomology.functor k (G ⧸ (U.unop : Subgroup G)) n).map
    (fixedRepMap A B f (U.unop : Subgroup G))
  naturality := by
    intro V U φ
    -- `F.map φ` is the finite-layer inflation and each `app` is `groupCohomology.map`
    -- of the coefficient map `fixedRepMap`; unfold both to `groupCohomology.map`.
    dsimp only [finiteLayerSystem, groupCohomology.functor, inflationMap]
    -- Combine each composite of `groupCohomology.map`s into a single one and compare
    -- the underlying group hom / coefficient morphism (inflation is natural in the
    -- coefficients: `fixedIncl` commutes with `fixedRepMap`).
    rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
    refine groupCohomology.map_congr ?_ ?_ n
    · ext g; rfl
    · ext x; rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem finiteLayerSystemNatTrans_app (A B : Rep k G) (f : A ⟶ B) (n : ℕ)
    (U : (OpenNormalSubgroup G)ᵒᵖ) :
    (finiteLayerSystemNatTrans A B f n).app U
      = (groupCohomology.functor k (G ⧸ (U.unop : Subgroup G)) n).map
          (fixedRepMap A B f (U.unop : Subgroup G)) := rfl

/-- **Coefficient functoriality of the profinite Tate object**
(`\label{profinite-cohom:tate-profinite}`): the map `Ĥⁱ(G, A) ⟶ Ĥⁱ(G, B)`
induced by a morphism of discrete `G`-modules `f : A ⟶ B`.

* `i ≤ 0`: the map of limits `limMap` of the deflation-system natural
  transformation `tateProfiniteDiagramNatTrans`;
* `i > 0`: the map of colimits `colimMap` of the inflation-system natural
  transformation `finiteLayerSystemNatTrans`. -/
-- blueprint.tex profinite-cohom:tate-profinite (induced map `Ĥⁱ(G,f)`)
noncomputable def tateProfiniteMap (A B : Rep k G) (f : A ⟶ B) (i : ℤ) :
    tateProfinite A i ⟶ tateProfinite B i :=
  if hi : i ≤ 0 then
    eqToHom (tateProfinite_of_nonpos A i hi)
      ≫ limMap (tateProfiniteDiagramNatTrans A B f i hi)
      ≫ eqToHom (tateProfinite_of_nonpos B i hi).symm
  else
    eqToHom (tateProfinite_of_pos A i hi)
      ≫ colimMap (finiteLayerSystemNatTrans A B f i.toNat)
      ≫ eqToHom (tateProfinite_of_pos B i hi).symm

omit [TotallyDisconnectedSpace G] in
theorem tateProfiniteMap_of_nonpos (A B : Rep k G) (f : A ⟶ B) (i : ℤ) (hi : i ≤ 0) :
    tateProfiniteMap A B f i
      = eqToHom (tateProfinite_of_nonpos A i hi)
        ≫ limMap (tateProfiniteDiagramNatTrans A B f i hi)
        ≫ eqToHom (tateProfinite_of_nonpos B i hi).symm := by
  rw [tateProfiniteMap.eq_1]
  simp only [hi, ↓reduceDIte]

omit [TotallyDisconnectedSpace G] in
theorem tateProfiniteMap_of_pos (A B : Rep k G) (f : A ⟶ B) (i : ℤ) (hi : ¬ i ≤ 0) :
    tateProfiniteMap A B f i
      = eqToHom (tateProfinite_of_pos A i hi)
        ≫ colimMap (finiteLayerSystemNatTrans A B f i.toNat)
        ≫ eqToHom (tateProfinite_of_pos B i hi).symm := by
  rw [tateProfiniteMap.eq_1]
  simp only [hi, ↓reduceDIte]

omit [TotallyDisconnectedSpace G] in
/-- **Functor law (identity).** The map induced by the identity coefficient
morphism is the identity. -/
-- blueprint.tex profinite-cohom:tate-profinite (functoriality: `Ĥⁱ(G, 𝟙) = 𝟙`)
@[simp]
theorem tateProfiniteMap_id (A : Rep k G) (i : ℤ) :
    tateProfiniteMap A A (𝟙 A) i = 𝟙 _ := by
  by_cases hi : i ≤ 0
  · rw [tateProfiniteMap_of_nonpos A A (𝟙 A) i hi]
    have hnt : tateProfiniteDiagramNatTrans A A (𝟙 A) i hi
        = 𝟙 (tateProfiniteDiagram A i hi) := by
      apply NatTrans.ext; funext U
      simp only [tateProfiniteDiagramNatTrans_app, NatTrans.id_app, fixedRepMap_id]
      exact CategoryTheory.Functor.map_id _ _
    rw [hnt, limMap_id']
    simp
  · rw [tateProfiniteMap_of_pos A A (𝟙 A) i hi]
    have hnt : finiteLayerSystemNatTrans A A (𝟙 A) i.toNat
        = 𝟙 (finiteLayerSystem A i.toNat) := by
      apply NatTrans.ext; funext U
      simp only [finiteLayerSystemNatTrans_app, NatTrans.id_app, fixedRepMap_id]
      exact CategoryTheory.Functor.map_id _ _
    rw [hnt, colimMap_id']
    simp

omit [TotallyDisconnectedSpace G] in
/-- **Functor law (composition).** The map induced by a composite is the
composite of the induced maps. -/
-- blueprint.tex profinite-cohom:tate-profinite (functoriality: `Ĥⁱ(G, f ≫ g) = … ≫ …`)
theorem tateProfiniteMap_comp (A B C : Rep k G) (f : A ⟶ B) (g : B ⟶ C) (i : ℤ) :
    tateProfiniteMap A C (f ≫ g) i
      = tateProfiniteMap A B f i ≫ tateProfiniteMap B C g i := by
  by_cases hi : i ≤ 0
  · rw [tateProfiniteMap_of_nonpos A C (f ≫ g) i hi,
      tateProfiniteMap_of_nonpos A B f i hi, tateProfiniteMap_of_nonpos B C g i hi]
    have hnt : tateProfiniteDiagramNatTrans A C (f ≫ g) i hi
        = tateProfiniteDiagramNatTrans A B f i hi
          ≫ tateProfiniteDiagramNatTrans B C g i hi := by
      apply NatTrans.ext; funext U
      simp only [tateProfiniteDiagramNatTrans_app, NatTrans.comp_app,
        fixedRepMap_comp, Functor.map_comp]
    rw [hnt, limMap_comp']
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · rw [tateProfiniteMap_of_pos A C (f ≫ g) i hi,
      tateProfiniteMap_of_pos A B f i hi, tateProfiniteMap_of_pos B C g i hi]
    have hnt : finiteLayerSystemNatTrans A C (f ≫ g) i.toNat
        = finiteLayerSystemNatTrans A B f i.toNat
          ≫ finiteLayerSystemNatTrans B C g i.toNat := by
      apply NatTrans.ext; funext U
      -- Mathlib v4.36: the `simp only` now closes the goal; the former terminal `rfl` is redundant.
      simp only [finiteLayerSystemNatTrans_app, NatTrans.comp_app,
        fixedRepMap_comp, Functor.map_comp]
    rw [hnt, colimMap_comp']
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

omit [TotallyDisconnectedSpace G] in
/-- **The map induced by the zero coefficient morphism is zero** (`i ≤ 0`). Used for
the composite-zero obligation of the integral Tate LES (`profinite-cohom:tate-les`),
combined with `tateProfiniteMap_comp` and the short complex's own `S.zero`. -/
-- blueprint.tex profinite-cohom:tate-profinite (functoriality: `Ĥⁱ(G, 0) = 0`)
@[simp]
theorem tateProfiniteMap_zero (A B : Rep k G) (i : ℤ) (hi : i ≤ 0) :
    tateProfiniteMap A B (0 : A ⟶ B) i = 0 := by
  rw [tateProfiniteMap_of_nonpos A B 0 i hi]
  have hnt : tateProfiniteDiagramNatTrans A B (0 : A ⟶ B) i hi = 0 := by
    apply NatTrans.ext; funext U
    have : (_root_.tateCohomologyFunctor (R := k)
        (G := G ⧸ (U : Subgroup G)) i).Additive := by
      unfold _root_.tateCohomologyFunctor
      infer_instance
    rw [tateProfiniteDiagramNatTrans_app, fixedRepMap_zero, Limits.zero_app]
    exact Functor.map_zero _ _ _
  have hlim : limMap (tateProfiniteDiagramNatTrans A B (0 : A ⟶ B) i hi) = 0 := by
    rw [hnt]
    apply limit.hom_ext
    intro U
    simp only [limMap_π, Limits.zero_app, Limits.comp_zero, Limits.zero_comp]
  rw [hlim]
  simp

omit [TotallyDisconnectedSpace G] in
/-- **The map induced by the zero coefficient morphism is zero for every `i : ℤ`.**
Generalises `tateProfiniteMap_zero` (which is restricted to `i ≤ 0`) to the whole
integer line, handling the `i > 0` (colimit / inflation-system) branch via
`finiteLayerSystemNatTrans` and the fact that `groupCohomology.functor` preserves
zero morphisms. Used for the composite-zero obligation of the unbounded integral
Tate LES middle spot (`profinite-cohom:tate-les`). -/
-- blueprint.tex profinite-cohom:tate-profinite (functoriality: `Ĥⁱ(G, 0) = 0`, all `i`)
@[simp]
theorem tateProfiniteMap_zero_all (A B : Rep k G) (i : ℤ) :
    tateProfiniteMap A B (0 : A ⟶ B) i = 0 := by
  by_cases hi : i ≤ 0
  · exact tateProfiniteMap_zero A B i hi
  · rw [tateProfiniteMap_of_pos A B 0 i hi]
    have hnt : finiteLayerSystemNatTrans A B (0 : A ⟶ B) i.toNat = 0 := by
      apply NatTrans.ext; funext U
      -- Mathlib v4.36: the `rw` chain now closes the goal; the former terminal `rfl` is redundant.
      rw [finiteLayerSystemNatTrans_app, fixedRepMap_zero, Functor.map_zero,
        Limits.zero_app]
    have hcol : colimMap (finiteLayerSystemNatTrans A B (0 : A ⟶ B) i.toNat) = 0 := by
      rw [hnt]
      apply colimit.hom_ext
      intro U
      simp only [ι_colimMap, Limits.zero_app, Limits.comp_zero, Limits.zero_comp]
    rw [hcol]
    simp

-- BUMP (A.1, translation 5): the `eqToHom (tateProfinite_of_nonpos …)` seams between the `def`
-- `tateProfinite` and its `limit` unfolding block `simp only [eqToHom_trans_assoc, …]` at
-- `implicit` transparency.
omit [TotallyDisconnectedSpace G] in
/-- **Compatibility with the limit projections** (`i ≤ 0`): projecting the target
to the layer `Ĥⁱ(G/U, B^U)` after applying the induced map equals applying the
layer map after projecting the source. -/
-- blueprint.tex profinite-cohom:tate-profinite (`tateProfiniteMap` compatible with the `π`)
theorem tateProfiniteMap_comp_π (A B : Rep k G) (f : A ⟶ B) (i : ℤ) (hi : i ≤ 0)
    (U : OpenNormalSubgroup G) :
    tateProfiniteMap A B f i ≫ tateProfiniteπ B i hi U
      = tateProfiniteπ A i hi U
        ≫ (_root_.tateCohomologyFunctor i).map
          (fixedRepMap A B f (U : Subgroup G)) := by
  rw [tateProfiniteMap_of_nonpos A B f i hi, tateProfiniteπ, tateProfiniteπ]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact congrArg (fun m => eqToHom (tateProfinite_of_nonpos A i hi) ≫ m)
    (limMap_π (tateProfiniteDiagramNatTrans A B f i hi) U)

end ProfiniteTateFunctor

end ContinuousCohomology
