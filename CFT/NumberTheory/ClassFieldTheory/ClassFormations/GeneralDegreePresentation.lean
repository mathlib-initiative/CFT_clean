/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedDeflationTransition

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityProduct


/-!
# General-degree (`i ≤ -2`) presentation of the profinite Tate `U`-leg

This module supplies the *shared presentation object* through which the two
naturality squares of the general-degree flexibility bridge
(`\label{cf:flexibility}`, blueprint.tex ~7360–7378, degrees `i ≤ -2`)
transport: the transition square
(`class-formations-5-2-1-1-1-2-1-2`) and the inclusion square
(`class-formations-5-2-1-1-1-2-1-3`).

For `i ≤ -2`, i.e. `i = -(n+1)` with `n ≥ 1`, the whole-layer Tate group
`Θⁱ(G/U, A^U) = (tateCohomologyFunctor i).obj (Rep.quotientToInvariants A U.toSubgroup)` has **no**
simpler module carrier than group *homology*: the modified-homology identification
`Ĥₙ ≅ Θ^{-(n+1)}` (`tateNegIsoHomology`, reuse of `TateCohomology.isoGroupHomology`)
exhibits it as `Hₙ(G/U, A^U) = homology (Rep.quotientToInvariants A U.toSubgroup) n`.  This is the
honest general-degree analogue of the degree-`0`/`-1` presentation isos
`tateZero_iso_quot` / `tateNegOne_iso_quot` (which *do* land in a norm-image
subquotient because those degrees are computed on the un-shifted complex).

## What this provides

* `tateNegLayerPresentation` — the presentation iso
  `Θⁱ(G/U, A^U) ≅ homology (Rep.quotientToInvariants A U.toSubgroup) n`, defeq to
  `tateNegIsoHomology`, packaged in the layer `(U, i, n)` signature the siblings
  reference (this is "the presentation identification supplied by
  `class-formations-5-2-1-1-1-2-1-1`").
* `tateNegLayerPresentation_hom` / `_inv` — its compatibility with
  `tateNegIsoHomology` (definitional).
* `tateNegIsoHomology_hom_naturality` — the reusable **coefficient-naturality
  conjugation** over an arbitrary finite group `H`: any `f : B ⟶ C` of
  `Rep k H` satisfies
  `(tateCohomologyFunctor i).map f ≫ (tateNegIsoHomology C …).hom`
  `= (tateNegIsoHomology B …).hom ≫ groupHomology.map (𝟙 H) f n`,
  i.e. under the presentation the layer map `Θⁱ.map f` *is* the homology
  functoriality `Hₙ.map f`.  This is exactly the descent both siblings run their
  squares through (compare the inline `natI`/`natS` in
  `RestrictedDeflationTransition.lean`).
* `tateNegLayerPresentation_inclusion_conj` — the inclusion instantiation
  (`f = F.inclusion U : A(U) = F.residualRep U ⊆ Rep.quotientToInvariants A U.toSubgroup`),
  exposing the carrier `homology` in the form on which the subrepresentation
  inclusion acts (the object `class-formations-5-2-1-1-1-2-1-3` transports
  through).

The transition-side action (`tateProfiniteTransition ↝ layerNormTransition`,
`class-formations-5-2-1-1-1-2-1-2`) is a *cross-group* deflation, so it is
transported through this same presentation by conjugating the existing layer
deflation `restrictedDeflationTateNegLayer` (which is defined precisely as a
`tateNegIsoHomology`-conjugation of `restrictedDeflationHomologyLE`); that square
is the sibling's own deliverable and consumes the presentation object supplied
here.

## Reuse

`tateNegIsoHomology` (`CFT/ProfiniteCohomology/Homology.lean`),
`TateCohomology.isoGroupHomology`, `groupHomology.map`, `fixedRep`,
`FlexibleFamily.inclusion` / `FlexibleFamily.residualRep`.  No new Tate object is
introduced.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

/-- `Fintype` from `Finite`, local to this module: the presentation isos and finite sums
need an enumeration of the finite (quotient) groups the statements carry as `[Finite _]`. -/
noncomputable local instance instFintypeOfFiniteGeneralDegreePresentation (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

section GeneralDegreePresentation

variable {k H : Type u} [CommRing k] [Group H] [Finite H]

/-- **Coefficient-naturality of the modified-homology identification**
(`\label{cf:flexibility}`, general-degree presentation, `i ≤ -2`).  Over a finite
group `H`, for any morphism `f : B ⟶ C` of `Rep k H` and `i = -(n+1)`, `n ≥ 1`,
the whole-layer Tate map `Θⁱ.map f` corresponds, under the presentation iso
`tateNegIsoHomology`, to the homology functoriality `Hₙ.map f`
(`groupHomology.map (𝟙 H) f n`):

  `Θⁱ.map f ≫ (tateNegIsoHomology C …).hom`
  `  = (tateNegIsoHomology B …).hom ≫ groupHomology.map (𝟙 H) f n`.

This is the naturality of the natural iso `TateCohomology.isoGroupHomology`.
Thin re-export of the single-source-of-truth lemma
`ContinuousCohomology.tateNegIsoHomology_naturality` (`Homology.lean`, stated
next to `tateNegIsoHomology`) so the flexibility squares need not re-derive it
inline. -/
-- blueprint.tex cf:flexibility (general-degree presentation identification, i ≤ -2)
theorem tateNegIsoHomology_hom_naturality {B C : Rep k H} (f : B ⟶ C)
    (i : ℤ) (n : ℕ) (hmn : i = -((n : ℤ) + 1)) [NeZero n] :
    (tateCohomologyFunctor i).map f
        ≫ (tateNegIsoHomology C i n hmn).hom
      = (tateNegIsoHomology B i n hmn).hom
        ≫ groupHomology.map (MonoidHom.id H) f n :=
  ContinuousCohomology.tateNegIsoHomology_naturality f i n hmn

/-- Inverse form of `tateNegIsoHomology_hom_naturality`: pushing `Θⁱ.map f` the
other way across the presentation isos. -/
-- blueprint.tex cf:flexibility (general-degree presentation identification, i ≤ -2)
theorem tateNegIsoHomology_inv_naturality {B C : Rep k H} (f : B ⟶ C)
    (i : ℤ) (n : ℕ) (hmn : i = -((n : ℤ) + 1)) [NeZero n] :
    (tateNegIsoHomology B i n hmn).inv
        ≫ (tateCohomologyFunctor i).map f
      = groupHomology.map (MonoidHom.id H) f n
        ≫ (tateNegIsoHomology C i n hmn).inv := by
  rw [← cancel_epi (tateNegIsoHomology B i n hmn).hom,
    ← cancel_mono (tateNegIsoHomology C i n hmn).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
  exact tateNegIsoHomology_hom_naturality f i n hmn

/-- **Homology-carrier continuity from Tate-layer continuity.**  If the homology carriers
`Hₙ(H, B)`, `Hₙ(H, C)` carry the topologies induced from Tate-layer topologies `tB`, `tC`
along maps `eB`, `eC` that are pointwise the presentation inverses
`(tateNegIsoHomology _ i n hmn).inv`, and `Θⁱ.map f` is continuous for `tB`, `tC`, then
`Hₙ.map f = groupHomology.map (𝟙 H) f n` is continuous for the carrier topologies.  The
transport square is `tateNegIsoHomology_inv_naturality`; the pointwise hypotheses let the
carrier topologies be stated along any presentation `AddEquiv` whose `symm` has an
`_symm_apply` lemma. -/
-- blueprint.tex cf:flexibility (general-degree presentation identification, i ≤ -2)
theorem groupHomology_map_continuous_of_tateLayer {B C : Rep k H} (f : B ⟶ C)
    (i : ℤ) (n : ℕ) (hmn : i = -((n : ℤ) + 1)) [NeZero n]
    {tB : TopologicalSpace ((tateCohomologyFunctor i).obj B)}
    {tC : TopologicalSpace ((tateCohomologyFunctor i).obj C)}
    {eB : groupHomology B n → (tateCohomologyFunctor i).obj B}
    {eC : groupHomology C n → (tateCohomologyFunctor i).obj C}
    (heB : ∀ x, eB x = (tateNegIsoHomology B i n hmn).inv.hom x)
    (heC : ∀ x, eC x = (tateNegIsoHomology C i n hmn).inv.hom x)
    (hf : @Continuous _ _ tB tC ⇑((tateCohomologyFunctor i).map f).hom) :
    @Continuous _ _ (TopologicalSpace.induced eB tB) (TopologicalSpace.induced eC tC)
      ⇑(groupHomology.map (MonoidHom.id H) f n).hom := by
  let _ := tB
  let _ := tC
  let _ : TopologicalSpace (groupHomology B n) := TopologicalSpace.induced eB tB
  refine continuous_induced_rng.2 ((hf.comp continuous_induced_dom).congr fun x => ?_)
  simp only [Function.comp_apply, heB, heC]
  exact congrArg (fun m => m.hom x) (tateNegIsoHomology_inv_naturality f i n hmn)

end GeneralDegreePresentation

section Layer

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-- **The general-degree (`i ≤ -2`) presentation iso of the profinite Tate
`U`-leg** (`\label{cf:flexibility}`, blueprint.tex ~7360–7378).  For
`i = -(n+1)`, `n ≥ 1`, and `U : OpenNormalSubgroup G`, the whole-layer Tate group
`Θⁱ(G/U, A^U) = (tateCohomologyFunctor i).obj (Rep.quotientToInvariants A U.toSubgroup)` is
identified with its group-homology carrier `Hₙ(G/U, A^U)` via the modified-homology
identification `tateNegIsoHomology`.  This is the shared presentation object the
transition- and inclusion-naturality squares transport through. -/
-- blueprint.tex cf:flexibility (general-degree presentation identification, i ≤ -2)
@[implicit_reducible]
noncomputable def tateNegLayerPresentation (U : OpenNormalSubgroup G) (i : ℤ) (n : ℕ)
    (hmn : i = -((n : ℤ) + 1)) [NeZero n] :
    (tateCohomologyFunctor i).obj (Rep.quotientToInvariants A U.toSubgroup) ≅
      groupHomology (Rep.quotientToInvariants A U.toSubgroup) n :=
  tateNegIsoHomology (Rep.quotientToInvariants A U.toSubgroup) i n hmn

/-- The presentation iso is, on the nose, the `tateNegIsoHomology` factor
(compatibility with `tateNegIsoHomology`). -/
-- blueprint.tex cf:flexibility (general-degree presentation identification, i ≤ -2)
@[simp] theorem tateNegLayerPresentation_hom (U : OpenNormalSubgroup G) (i : ℤ) (n : ℕ)
    (hmn : i = -((n : ℤ) + 1)) [NeZero n] :
    (tateNegLayerPresentation (A := A) U i n hmn).hom
      = (tateNegIsoHomology (Rep.quotientToInvariants A U.toSubgroup) i n hmn).hom :=
  rfl

@[simp] theorem tateNegLayerPresentation_inv (U : OpenNormalSubgroup G) (i : ℤ) (n : ℕ)
    (hmn : i = -((n : ℤ) + 1)) [NeZero n] :
    (tateNegLayerPresentation (A := A) U i n hmn).inv
      = (tateNegIsoHomology (Rep.quotientToInvariants A U.toSubgroup) i n hmn).inv :=
  rfl

/-- **Inclusion action on the presentation carrier** (`\label{cf:flexibility}`,
inclusion square, `i ≤ -2`).  Instantiating `tateNegIsoHomology_hom_naturality` at
the layerwise inclusion `A(U) = F.residualRep U ⊆ Rep.quotientToInvariants A U.toSubgroup`
(`F.inclusion U`): under the presentation isos for `F.residualRep U` and
`Rep.quotientToInvariants A U.toSubgroup`, the categorical map `Θⁱ.map (F.inclusion U)` corresponds
to the homology functoriality `Hₙ.map (F.inclusion U)`.  This exposes the carrier
`homology` in the form on which the subrepresentation inclusion acts, the object
the inclusion-naturality task `class-formations-5-2-1-1-1-2-1-3` transports
through. -/
-- blueprint.tex cf:flexibility (general-degree presentation identification, i ≤ -2)
theorem tateNegLayerPresentation_inclusion_conj (F : FlexibleFamily A)
    (U : OpenNormalSubgroup G) (i : ℤ) (n : ℕ) (hmn : i = -((n : ℤ) + 1)) [NeZero n] :
    (tateCohomologyFunctor i).map (F.inclusion U)
        ≫ (tateNegLayerPresentation (A := A) U i n hmn).hom
      = (tateNegIsoHomology (F.residualRep U) i n hmn).hom
        ≫ groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup)) (F.inclusion U) n := by
  simpa [tateNegLayerPresentation_hom] using
    tateNegIsoHomology_hom_naturality (F.inclusion U) i n hmn

end Layer

section Transition

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {A : Rep k G}

/-- **The homology-carrier transition map induced by `layerNormTransition`**
(`\label{cf:flexibility}`, general-degree transition square, `i ≤ -2`).  For
`V ≤ U` open normal in `G` and `n ≥ 1`, this is the map on the presentation
carriers `Hₙ(G/V, A^V) ⟶ Hₙ(G/U, A^U)` induced by the module-level
norm-transition `layerNormTransition (A := A) hVU` (which acts, on underlying
`A^V`-vectors, as the layer norm `N_{U/V}`).  Concretely it is the whole-layer
deflation on group homology `deflationHomology (A^V) (U/V)` — whose effect on
homology carriers is exactly the norm `N_{U/V}` — followed by the
third-isomorphism transport `(G/V)/(U/V) ≅ G/U` on homology.  This is the
general-degree analogue, at whole-layer coefficients, of
`restrictedDeflationTateNegLayer`'s homology core
`restrictedDeflationHomologyLE`, and it is the object that
`tateProfiniteTransition` corresponds to under the presentation
`tateNegLayerPresentation`. -/
-- blueprint.tex cf:flexibility (general-degree transition naturality square, i ≤ -2)
noncomputable def layerNormTransitionHomology {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) [NeZero n] :
    groupHomology (Rep.quotientToInvariants A V.toSubgroup) n ⟶
      groupHomology (Rep.quotientToInvariants A U.toSubgroup) n :=
  ContinuousCohomology.deflationHomology (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup) n
    ≫ groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
        hVU).symm.symm.toMonoidHom
        (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
            hVU).symm
            (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
                (quotOfQuot V.toSubgroup U.toSubgroup))
          ≫ (Rep.resFunctor (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
              hVU).symm.symm.toMonoidHom).map
              (infTransCoeffIso A V.toSubgroup U.toSubgroup hVU).hom) n

omit [TotallyDisconnectedSpace G] in
/-- **The general-degree (`i ≤ -2`) TRANSITION naturality square**
(`\label{cf:flexibility}`, blueprint.tex ~7360–7378).  Under the presentation
identification `tateNegLayerPresentation` (defeq `tateNegIsoHomology`), the
categorical profinite Tate transition map `tateProfiniteTransition A hVU i`
corresponds to the map `layerNormTransitionHomology hVU n` induced on the
presentation carriers by the module-level norm-transition `layerNormTransition`:

  `tateProfiniteTransition A hVU i _ ≫ (tateNegLayerPresentation U i n hmn).hom`
  `  = (tateNegLayerPresentation V i n hmn).hom ≫ layerNormTransitionHomology hVU n`.

Proof: unfold `tateProfiniteTransition` to `deflation ≫ transport`, replace the
deflation by its homology-duality form `deflationTateNeg`
(`deflation_apply_neg`/`deflationTateNeg_eq`), descend the compatible-pair
transport across `tateNegIsoHomology` with
`tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology`, and cancel the
`tateNegIsoHomology` inv–hom pair.  Mirror of the degree-`≤ -2` transport descent
in `restrictedDeflationTateNeg_comp` (`RestrictedDeflationNeg.lean`). -/
-- blueprint.tex cf:flexibility (general-degree transition naturality square, i ≤ -2)
theorem tateNegLayerPresentation_transition_conj {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (i : ℤ) (hi : i ≤ 0) (n : ℕ)
    (hmn : i = -((n : ℤ) + 1)) [NeZero n] :
    ContinuousCohomology.tateProfiniteTransition A hVU i hi
        ≫ (tateNegLayerPresentation (A := A) U i n hmn).hom
      = (tateNegLayerPresentation (A := A) V i n hmn).hom
        ≫ layerNormTransitionHomology (A := A) hVU n := by
  -- Unfold `tateProfiniteTransition` to `deflation ≫ transport`.
  have hprof : ContinuousCohomology.tateProfiniteTransition A hVU i hi
      = ContinuousCohomology.deflation (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup) i hi
          ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair
              (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup hVU).symm
              (infTransCoeffIso A V.toSubgroup U.toSubgroup hVU) i).hom := rfl
  -- Descend the compatible-pair transport across `tateNegIsoHomology`.
  have hd :
      (TateCohomology.tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup hVU).symm
            (infTransCoeffIso A V.toSubgroup U.toSubgroup hVU) i).hom
        ≫ (tateNegIsoHomology (Rep.quotientToInvariants A U.toSubgroup) i n hmn).hom
      = (tateNegIsoHomology (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
              (quotOfQuot V.toSubgroup U.toSubgroup)) i n hmn).hom
        ≫ groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
            hVU).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                hVU).symm
                (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
                    (quotOfQuot V.toSubgroup U.toSubgroup))
              ≫ (Rep.resFunctor (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup
                  U.toSubgroup
                    hVU).symm.symm.toMonoidHom).map
                  (infTransCoeffIso A V.toSubgroup U.toSubgroup hVU).hom) n :=
    TateCohomology.tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup hVU).symm
      (infTransCoeffIso A V.toSubgroup U.toSubgroup hVU) i n hmn
  rw [hprof, tateNegLayerPresentation_hom, tateNegLayerPresentation_hom,
    ContinuousCohomology.deflation_apply_neg (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup) i hi n hmn,
    ContinuousCohomology.deflationTateNeg_eq, layerNormTransitionHomology,
    Category.assoc, Category.assoc, Category.assoc]
  rw [hd]
  simp only [Iso.inv_hom_id_assoc]

omit [TotallyDisconnectedSpace G] in
/-- **Transition-image transport** (`\label{cf:flexibility}`, general-degree,
`i ≤ -2`): the intended consequence of the transition square.  Under the
presentation iso, the range of the categorical transition
`tateProfiniteTransition A hVU i` transports to the range of the induced
homology-carrier map `layerNormTransitionHomology hVU n` (the map induced by
`layerNormTransition`).  Because the presentation isos are linear isomorphisms,
taking `LinearMap.range` on each side of the naturality square and using that the
`V`-presentation is surjective yields the range identity, hence the
intersection over all `V ⊆ U` transports factor-by-factor. -/
-- blueprint.tex cf:flexibility (general-degree transition naturality square, i ≤ -2)
theorem tateProfiniteTransition_range_map_presentation {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (i : ℤ) (hi : i ≤ 0) (n : ℕ)
    (hmn : i = -((n : ℤ) + 1)) [NeZero n] :
    Submodule.map (tateNegLayerPresentation (A := A) U i n hmn).hom.hom
        (LinearMap.range (ContinuousCohomology.tateProfiniteTransition A hVU i hi).hom)
      = LinearMap.range (layerNormTransitionHomology (A := A) hVU n).hom := by
  -- Surjectivity of the `V`-presentation iso (it has a two-sided inverse).
  have hsurj : Function.Surjective (tateNegLayerPresentation (A := A) V i n hmn).hom.hom := by
    intro y
    refine ⟨(tateNegLayerPresentation (A := A) V i n hmn).inv.hom y, ?_⟩
    have h := congrArg
      (fun (m : groupHomology (Rep.quotientToInvariants A V.toSubgroup) n ⟶
          groupHomology (Rep.quotientToInvariants A V.toSubgroup) n) => m.hom y)
      (tateNegLayerPresentation (A := A) V i n hmn).inv_hom_id
    simpa only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
      LinearMap.id_apply] using h
  -- Transport `range` through the naturality square.
  have key := congrArg ModuleCat.Hom.hom
    (tateNegLayerPresentation_transition_conj (A := A) hVU i hi n hmn)
  simp only [ModuleCat.hom_comp] at key
  rw [← LinearMap.range_comp, key, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]

end Transition

end ClassFieldTheory
