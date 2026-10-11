/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- NB: import lowered from `GeneralDegreeUniversalNormCarrier` to its
-- prerequisites so this factorisation module sits BELOW
-- `GeneralDegreeHomologyDescent` (which consumes it); importing the carrier
-- module would create a build cycle Descent → NormImageFactor → Carrier → Descent.
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.GeneralDegreePresentation

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms


/-!
# General-degree (`n ≥ 1`) per-`V` factorisation through the norm-image submodule

This module provides the **per-`V` factorisation lemma** consumed by the
homology-coefficient descent proof
(`class-formations-5-2-1-1-1-2-2-1-1-2-1-2`, module
`GeneralDegreeHomologyDescent.lean`).

Mathematical content (`\label{cf:flexibility}` homology-carrier norm-image core,
`i ≤ -2`).  For `V ≤ U` open normal in `G` the norm morphism
`N_{U/V} : A^V → A^U` factors as the surjection `A^V ↠ N_{U/V} A^V` followed by
the subrepresentation inclusion `incl_V : N_{U/V} A^V ↪ A^U`, where
`N_{U/V} A^V = LinearMap.range (layerNormTransition hVU)`.  Transported to the
degree-`n` homology carrier this gives

  `range (layerNormTransitionHomology hVU n).hom`
    `⊆ range (groupHomology.map (𝟙 (G ⧸ U)) incl_V n).hom`.

Here `incl_V = layerNormImageSubtype hVU` is the inclusion of the norm-image
coefficient subrepresentation `layerNormImageRep hVU`, exhibited (exactly as
`layerUniversalNormsRep` / `layerUniversalNormsSubtype`) via the `G/U`-invariance
of `LinearMap.range (layerNormTransition hVU)` (`layerNormImage_le_comap`,
which is the range-analogue of `layerUniversalNorms_invt`, using the
equivariance `layerNormTransition_ρ`).

## Reuse

`layerNormTransition`, `layerNormTransition_ρ`, `layerNormTransitionHomology`,
`layerUniversalNormsRep` / `layerUniversalNormsSubtype` (pattern),
`Rep.subrepresentation`, `Rep.subtype`, `groupHomology.map`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-- **`G/U`-invariance of the finite norm image `N_{U/V} A^V`.** For `V ≤ U` the
submodule `LinearMap.range (layerNormTransition hVU) ⊆ A^U` is stable under the
residual `G/U`-action: this is the `≤ comap` witness needed to exhibit it as a
subrepresentation.  Range-analogue of `layerUniversalNorms_le_comap` /
`layerUniversalNorms_invt`, using the equivariance `layerNormTransition_ρ`
(`ρ_{G/U}(g)(N_{U/V} a) = N_{U/V}(ρ_{G/V}(g) a)`). -/
-- blueprint.tex cf:flexibility (`N_{U/V} A^V` is a `G/U`-submodule of `A^U`)
theorem layerNormImage_le_comap {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (g : G ⧸ U.toSubgroup) :
    LinearMap.range (layerNormTransition (A := A) hVU) ≤
      (LinearMap.range (layerNormTransition (A := A) hVU)).comap
        ((Rep.quotientToInvariants A U.toSubgroup).ρ g) := by
  rintro _ ⟨a, rfl⟩
  obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective g
  exact ⟨(Rep.quotientToInvariants A V.toSubgroup).ρ (QuotientGroup.mk g') a,
    layerNormTransition_ρ hVU g' a⟩

/-- The **finite norm image** `N_{U/V} A^V = LinearMap.range (layerNormTransition
hVU)` packaged as a `G ⧸ U`-representation, restricting the `G/U`-action on `A^U`.
Mirror of `layerUniversalNormsRep`. -/
-- blueprint.tex cf:flexibility (`N_{U/V} A^V` as a `G/U`-module)
@[implicit_reducible]
noncomputable def layerNormImageRep {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    Rep k (G ⧸ U.toSubgroup) :=
  Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup)
    (LinearMap.range (layerNormTransition (A := A) hVU))
    (layerNormImage_le_comap hVU)

/-- The **subrepresentation inclusion** `incl_V : N_{U/V} A^V ↪ A^U` as a morphism
of `G ⧸ U`-representations.  Mirror of `layerUniversalNormsSubtype`. -/
-- blueprint.tex cf:flexibility (`N_{U/V} A^V ↪ A^U` as `G/U`-modules)
@[implicit_reducible]
noncomputable def layerNormImageSubtype {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    layerNormImageRep (A := A) hVU ⟶ Rep.quotientToInvariants A U.toSubgroup :=
  Rep.subtype (Rep.quotientToInvariants A U.toSubgroup)
    (LinearMap.range (layerNormTransition (A := A) hVU))
    (layerNormImage_le_comap hVU)

-- Long proof (≈57 lines). Necessary? The witness is one line (corestrict `M` to the norm image);
-- the length is the restated composite `M` (spelled out by `set`, since `resSymmResHom`/
-- `infTransCoeffIso` have no folded name) and the value computation `hval`. General lemma? A
-- "corestriction of a `Rep` morphism through `Rep.subtype`" constructor would absorb the
-- intertwining bullet; it has one consumer here, so it is not extracted. Strategy: direct.
/-- **Coefficient-level factorisation of the norm-transport through the norm-image
inclusion** (`\label{cf:flexibility}`, coefficient core).  This is the purely
Rep/module-level content underlying
`range_layerNormTransitionHomology_le_normImage`: the composite coefficient
morphism

  `coeffNorm (A^V) (U/V) ≫ (res-transport ψ)`  (from `(A^V)_{U/V}` to `res φ A^U`)

has image inside the norm submodule `LinearMap.range (layerNormTransition hVU)`,
so it factors through the subrepresentation inclusion
`incl_V = layerNormImageSubtype hVU` via some coefficient morphism `Φ`.  Here
`φ = QuotientGroup.quotientQuotientEquivQuotient V U hVU` (as a monoid hom, `.symm.symm`) is the
third-iso
change-of-group and `ψ = resSymmResHom ⋯ ≫ (resFunctor φ).map infTransCoeffIso`
is the coefficient transport appearing in `layerNormTransitionHomology`.

This obligation is strictly *smaller* than the homology range containment: it is
an equality of underlying linear maps of `Rep`-morphisms, with **no** group
homology.  The homology functoriality/range glue in
`range_layerNormTransitionHomology_le_normImage` consumes it via
`groupHomology.map_comp` + `groupHomology.map_congr`. -/
-- blueprint.tex cf:flexibility (coefficient-level norm-image factorisation, i ≤ -2)
theorem exists_normImage_coeff_factor [TotallyDisconnectedSpace G]
    {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    ∃ Φ : (Rep.quotientToInvariants A V.toSubgroup).quotientToCoinvariants
              (quotOfQuot V.toSubgroup U.toSubgroup) ⟶
            Rep.res (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                hVU).symm.symm.toMonoidHom
              (layerNormImageRep (A := A) hVU),
      (ContinuousCohomology.coeffNorm (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup)
          ≫ (Rep.resFunctor
                (MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))).map
              (resSymmResHom
                  (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup hVU).symm
                  (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
                      (quotOfQuot V.toSubgroup U.toSubgroup))
                ≫ (Rep.resFunctor
                      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                          hVU).symm.symm.toMonoidHom).map
                    (infTransCoeffIso A V.toSubgroup U.toSubgroup hVU).hom)).hom.toLinearMap
        = (Φ ≫ (Rep.resFunctor
              (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                  hVU).symm.symm.toMonoidHom).map
              (layerNormImageSubtype (A := A) hVU)).hom.toLinearMap := by
  classical
  -- Expose the norm-image subrepresentation as the plain range submodule so that the
  -- module instances of the corestriction below match up definitionally.
  unfold layerNormImageRep layerNormImageSubtype
  -- Abbreviate the composite `Rep`-morphism whose underlying linear map is the LHS.
  set M := ContinuousCohomology.coeffNorm (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup)
      ≫ (Rep.resFunctor
            (MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))).map
          (resSymmResHom
              (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup hVU).symm
              (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
                  (quotOfQuot V.toSubgroup U.toSubgroup))
            ≫ (Rep.resFunctor
                  (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                      hVU).symm.symm.toMonoidHom).map
                (infTransCoeffIso A V.toSubgroup U.toSubgroup hVU).hom) with hMdef
  -- Value of the composite on a coinvariant class `[x]`: it is `N_{U/V} x`.
  have hval : ∀ x : (Rep.quotientToInvariants A V.toSubgroup).V,
      M.hom.toLinearMap (Coinvariants.mk _ x) = layerNormTransition (A := A) hVU x := by
    intro x
    rw [hMdef, Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap, Rep.hom_comp_toLinearMap,
      Rep.resMap_hom_toLinearMap, resSymmResHom_hom_toLinearMap]
    apply Subtype.ext
    -- The coefficient iso is `infTransCoeffLinearEquiv` on `A`-vectors (identity),
    -- and `coeffNorm [x] = normEndo [x]`, matched with `layerNormTransition` by
    -- `normEndo_quotOfQuot_coe`.
    change ((infTransCoeffLinearEquiv A V.toSubgroup U.toSubgroup hVU
          (LinearMap.id
              ((ContinuousCohomology.coeffNorm (Rep.quotientToInvariants A V.toSubgroup)
              (quotOfQuot V.toSubgroup U.toSubgroup)).hom.toLinearMap
              (Coinvariants.mk _ x)))).val : A)
        = ((layerNormTransition (A := A) hVU x).val : A)
    simp only [LinearMap.id_coe, id_eq, infTransCoeffLinearEquiv, LinearEquiv.coe_mk]
    exact normEndo_quotOfQuot_coe hVU x
  -- The composite lands inside the finite norm image `N_{U/V} A^V`.
  have hmem : ∀ z, M.hom.toLinearMap z ∈
      LinearMap.range (layerNormTransition (A := A) hVU) := by
    intro z
    refine Coinvariants.induction_on z (fun x => ?_)
    exact ⟨x, (hval x).symm⟩
  -- The witness `Φ`: corestrict `M` to the norm-image subrepresentation.
  refine ⟨Rep.ofHom ⟨LinearMap.codRestrict _ M.hom.toLinearMap hmem, fun g => ?_⟩, ?_⟩
  · -- Intertwining: follows from `M` and the inclusion `incl_V` both being morphisms.
    refine LinearMap.ext fun z => Subtype.ext ?_
    refine (Rep.hom_comm_apply M g z).trans ?_
    exact (Rep.hom_comm_apply
      (Rep.subtype (Rep.quotientToInvariants A U.toSubgroup)
        (LinearMap.range (layerNormTransition (A := A) hVU))
        (layerNormImage_le_comap hVU))
      ((QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
          hVU).symm.symm.toMonoidHom g)
      (⟨M.hom.toLinearMap z, hmem z⟩ :
        LinearMap.range (layerNormTransition (A := A) hVU))).symm
  · -- Final equality: `incl_V ∘ (corestriction of M) = M` (holds definitionally,
    -- as `W.subtype ∘ codRestrict W M hmem = M`).
    rfl

-- Long proof (≈61 lines). Necessary? The argument is `map_comp` + `map_congr` with the
-- coefficient factorisation; the length is the two restated composites (`tail_eq`, `h1`), which
-- cannot be left implicit: a direct `rw [groupHomology.map_congr …]` on the unfolded goal fails
-- to match because unifying `hΦ` unfolds `≫` into a `Rep.ofHom` literal. General lemma: this
-- theorem *is* the extracted lemma (`range_layerNormTransitionHomology_le_normImage` below is
-- now a three-line corollary of it, removing the former duplicate of this proof).
/-- **Explicit per-`V` factorisation of `layerNormTransitionHomology` through the
norm-image inclusion** (`\label{cf:flexibility}`, homology-carrier norm-image
core, `i ≤ -2`).  Top-level, reusable form of the local `key` factorisation
inside `range_layerNormTransitionHomology_le_normImage`: there is a
norm-image corestriction
`β : Hₙ(G/V, A^V) → Hₙ(G/U, N_{U/V} A^V)` (concretely
`coinflationHomology (A^V) (U/V) n ≫ groupHomology.map φ Φ n` with
`φ = QuotientGroup.quotientQuotientEquivQuotient V U hVU` and `Φ` from
`exists_normImage_coeff_factor`) with

  `layerNormTransitionHomology hVU n`
    `= β ≫ groupHomology.map (𝟙 (G ⧸ U)) (layerNormImageSubtype hVU) n`.

This is the reusable handle downstream tasks need (e.g. the per-`V`
UN-thread-to-tower vanishing) so that the factorisation does not have to be
re-derived from the local `have` inside the range lemma. -/
-- blueprint.tex cf:flexibility (explicit homology-carrier norm-image factorisation, i ≤ -2)
theorem exists_layerNormTransitionHomology_normImage_factor
    [TotallyDisconnectedSpace G] {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) [NeZero n] :
    ∃ β : groupHomology (Rep.quotientToInvariants A V.toSubgroup) n ⟶
            groupHomology (layerNormImageRep (A := A) hVU) n,
      layerNormTransitionHomology (A := A) hVU n
        = β ≫ groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
              (layerNormImageSubtype (A := A) hVU) n := by
  obtain ⟨Φ, hΦ⟩ := exists_normImage_coeff_factor (A := A) hVU
  refine ⟨ContinuousCohomology.coinflationHomology (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup) n
          ≫ groupHomology.map
              (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                  hVU).symm.symm.toMonoidHom
              Φ n, ?_⟩
  have tail_eq :
      groupHomology.map
            (MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))
            (ContinuousCohomology.coeffNorm (Rep.quotientToInvariants A V.toSubgroup)
              (quotOfQuot V.toSubgroup U.toSubgroup)) n
          ≫ groupHomology.map
              (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                  hVU).symm.symm.toMonoidHom
              (resSymmResHom
                  (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup hVU).symm
                  (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
                      (quotOfQuot V.toSubgroup U.toSubgroup))
                ≫ (Rep.resFunctor
                      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                          hVU).symm.symm.toMonoidHom).map
                    (infTransCoeffIso A V.toSubgroup U.toSubgroup hVU).hom) n
        = groupHomology.map
            (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                hVU).symm.symm.toMonoidHom Φ n
          ≫ groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
              (layerNormImageSubtype (A := A) hVU) n := by
    rw [← groupHomology.map_comp, ← groupHomology.map_comp]
    have hf :
        (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
            hVU).symm.symm.toMonoidHom.comp
            (MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))
          = (MonoidHom.id (G ⧸ U.toSubgroup)).comp
              (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                  hVU).symm.symm.toMonoidHom := by
      rw [MonoidHom.comp_id, MonoidHom.id_comp]
    exact groupHomology.map_congr hf hΦ n
  have h1 : layerNormTransitionHomology (A := A) hVU n
      = ContinuousCohomology.coinflationHomology (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup) n
          ≫ (groupHomology.map
                (MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))
                (ContinuousCohomology.coeffNorm (Rep.quotientToInvariants A V.toSubgroup)
                  (quotOfQuot V.toSubgroup U.toSubgroup)) n
              ≫ groupHomology.map
                  (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                      hVU).symm.symm.toMonoidHom
                  (resSymmResHom
                      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                          hVU).symm
                      (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
                        (quotOfQuot V.toSubgroup U.toSubgroup))
                    ≫ (Rep.resFunctor
                          (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                              hVU).symm.symm.toMonoidHom).map
                        (infTransCoeffIso A V.toSubgroup U.toSubgroup hVU).hom) n) := by
    rw [layerNormTransitionHomology, ContinuousCohomology.deflationHomology_eq,
      groupHomology.functor_map]
    exact Category.assoc _ _ _
  rw [h1, tail_eq, ← Category.assoc]

/-- **Per-`V` factorisation of `layerNormTransitionHomology` through the
norm-image coefficient submodule** (`\label{cf:flexibility}` homology-carrier
norm-image core, `i ≤ -2`).

For `V ≤ U` open normal and `n ≥ 1`, the range of the homology-transition map
`layerNormTransitionHomology hVU n` on the carrier `Hₙ(G/U, A^U)` is contained in
the range of the group-homology functoriality
`groupHomology.map (𝟙 (G ⧸ U)) incl_V n` induced by the inclusion
`incl_V : N_{U/V} A^V ↪ A^U` of the finite norm-image subrepresentation.

Proof (this task): unfold `layerNormTransitionHomology` to
`deflationHomology (A^V) (U/V) n ≫ (third-iso transport)`
(`GeneralDegreePresentation.lean:192`) and
`deflationHomology = coinflationHomology ≫ Hₙ.map (coeffNorm)`
(`Deflation.lean:403`); fold the coefficient-norm functoriality and the
transport with `groupHomology.map_comp`, and use the coefficient factorisation
`exists_normImage_coeff_factor` (routed through `groupHomology.map_congr`) to
re-express the tail as `map φ Φ n ≫ map (𝟙) incl_V n`.  Dropping the leading
`coinflationHomology` and `map φ Φ` factors via `range (g ∘ f) ⊆ range g`. -/
-- blueprint.tex cf:flexibility (homology-carrier norm-image core, i ≤ -2)
theorem range_layerNormTransitionHomology_le_normImage
    [TotallyDisconnectedSpace G] {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) [NeZero n] :
    LinearMap.range (layerNormTransitionHomology (A := A) hVU n).hom ≤
      LinearMap.range
        ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
            (layerNormImageSubtype (A := A) hVU) n :
            groupHomology (layerNormImageRep (A := A) hVU) n ⟶
            groupHomology (Rep.quotientToInvariants A U.toSubgroup) n)).hom := by
  obtain ⟨β, hβ⟩ := exists_layerNormTransitionHomology_normImage_factor (A := A) hVU n
  rw [hβ, ModuleCat.hom_comp]
  exact LinearMap.range_comp_le_range _ _

end ClassFieldTheory
