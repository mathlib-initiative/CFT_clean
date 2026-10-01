/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.RestrictedDeflation
import CFT.ClassFormations.RestrictedDeflationNeg
import CFT.ClassFormations.LevelCompact
import CFT.ClassFormations.ThreadNormImage
import CFT.Foundations.TateGroupIsoNegOne
import CFT.Foundations.TateNegModel

/-!
# Part 9: the combined restricted (modified) deflation transition (`i ≤ -1`)

This module assembles the two degree clauses of the restricted (modified)
deflation transition of the flexibility lemma (`\label{cf:flexibility}`,
blueprint.tex ~7358–7405) / `\label{profinite-cohom:deflation}` clause (i) into a
single family indexed by `i ≤ -1`, and states its identity/composition
compatibility laws.

For `A : Rep k G` (level-compact), `V ≤ U` open normal, invariant submodules
`S_V ⊆ A^V`, `S_U ⊆ A^U` with the norm-transition compatibility
`Norm_{U/V}(S_V) ⊆ S_U` (`(S_V).map (layerNormTransition h) ≤ S_U`), the
restricted deflation transition is

  `restrictedDeflationTransition … i (hi : i ≤ -1) :
      Θⁱ(G/V, S_V) ⟶ Θⁱ(G/U, S_U)`

defined by the same `i ≤ -1` case split used for `deflation` /
`tateProfiniteTransition`:
* `i = -1`  → `restrictedDeflationTateNegOne` (clause (iii), `RestrictedDeflation.lean`,
  produced by `class-formations-2-1-2-1-1-1`);
* `i ≤ -2`  → `restrictedDeflationTateNeg` (clause (i), `RestrictedDeflationNeg.lean`,
  produced by `class-formations-2-1-2-1-1-2-2-3`).

## Main definitions / theorems

* `restrictedDeflationTransition` — the combined `i ≤ -1` morphism.
* `restrictedDeflationTransition_negOne` / `restrictedDeflationTransition_neg` —
  its evaluation at the two degree clauses.
* `restrictedDeflationTransition_self` — the identity/`map_id` law
  (proof deferred to `class-formations-2-1-2-1-1-3-1`).
* `restrictedDeflationTransition_comp` — the composition/`map_comp` law
  (proof deferred to `class-formations-2-1-2-1-1-3-2`).

These are phrased so `class-formations-2-1-2-1` can instantiate
`FlexibleFamily.transition`'s `map_id`/`map_comp`.

## Reuse

Consumes `restrictedDeflationTateNegOne` and `restrictedDeflationTateNeg`; mirrors
the `i ≤ 0` assembly of `CFT.ProfiniteCohomology.deflation` /
`tateProfiniteTransition` (`deflation`/`tateProfiniteTransition_self`/
`tateProfiniteTransition_comp`).
-/

open CategoryTheory CategoryTheory.Limits Representation CFT.ProfiniteCohomology CFT.Foundations

namespace CFT.ClassFormations

/-- `Fintype` from `Finite`, module-local: Mathlib's Tate API binds `[Fintype _]`, while this
module binds `[Finite _]` (`port-source`'s signatures; replaces its file-level
`attribute [local instance] Fintype.ofFinite`, PORT_STANDARD.md rule 1). -/
private noncomputable local instance instFintypeOfFiniteRestrictedDeflationTransition (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

section RestrictedDeflTransition

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}
  {V U : OpenNormalSubgroup G} (h : V ≤ U)
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]
  (SV : Submodule k (Rep.quotientToInvariants A V.toSubgroup)) (SU : Submodule k
    (Rep.quotientToInvariants A U.toSubgroup))
  (hV : ∀ g, SV ≤ SV.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
  (hcompat : SV.map (layerNormTransition (A := A) h) ≤ SU)

/-- **The combined restricted (modified) deflation transition** in degrees
`i ≤ -1` (`\label{cf:flexibility}` / `\label{profinite-cohom:deflation}` clause (i)):

  `Θⁱ(G/V, S_V) ⟶ Θⁱ(G/U, S_U)`,   `i ≤ -1`.

Assembled from the two degree clauses by the same `i ≤ -1` case split used for
`deflation`/`tateProfiniteTransition`:
* `i = -1`  → `restrictedDeflationTateNegOne`;
* `i ≤ -2`  → `restrictedDeflationTateNeg` (with `n = (-i-1).toNat ≥ 1`). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (combined restricted deflation transition, i ≤ -1)
noncomputable def restrictedDeflationTransition (i : ℤ) (hi : i ≤ -1) :
    (tateCohomologyFunctor i).obj
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV) ⟶
      (tateCohomologyFunctor i).obj
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU) := by
  by_cases h1 : i = -1
  · exact h1 ▸ restrictedDeflationTateNegOne h SV SU hV hU hcompat
  · have hi2 : i ≤ -2 := by omega
    exact restrictedDeflationTateNeg h SV SU hV hU hcompat i hi2

/-- Evaluation of the combined restricted deflation transition at degree `-1`:
it is `restrictedDeflationTateNegOne`. -/
-- blueprint.tex cf:flexibility (combined restricted deflation transition at i = -1)
theorem restrictedDeflationTransition_negOne (hi : (-1 : ℤ) ≤ -1) :
    restrictedDeflationTransition h SV SU hV hU hcompat (-1) hi
      = restrictedDeflationTateNegOne h SV SU hV hU hcompat := by
  rw [restrictedDeflationTransition, dite_eq_left rfl]

/-- Evaluation of the combined restricted deflation transition at degree
`i ≤ -2`: it is `restrictedDeflationTateNeg`. -/
-- blueprint.tex cf:flexibility (combined restricted deflation transition at i ≤ -2)
theorem restrictedDeflationTransition_neg (i : ℤ) (hi : i ≤ -1) (hi2 : i ≤ -2) :
    restrictedDeflationTransition h SV SU hV hU hcompat i hi
      = restrictedDeflationTateNeg h SV SU hV hU hcompat i hi2 := by
  rw [restrictedDeflationTransition, dite_eq_right (show ¬ i = -1 by omega)]

/-- **Restricted degree `-1 / 0` H₀ bridge** for the `n = -2` boundary clause of
`restrictedTateδ_comp_deflationTransition`.

This is the restricted (submodule) analogue of the whole-layer `stepA` inside
`CFT.ProfiniteCohomology.tateδ_comp_deflation_negTwo`
(`CFT/ProfiniteCohomology/Deflation.lean`), built on the whole-layer
`modifiedHomologyZeroToHomologyZero_comp_deflationHomology` and
`deflationTateNegOne_conj`.

Whereas the whole-layer deflation stays over the single quotient `G/P`, the
restricted degree-`(-1)` deflation `restrictedDeflationTateNegOne`
(`Θ⁻¹(G/V, S_V) ⟶ Θ⁻¹(G/U, S_U)`, over `G/U`) must be reconciled with the
restricted homology deflation `restrictedDeflationHomologyLE … 0` (which lands in
`H₀` of `subrepUD` over the layer quotient `(G/V)/Q`, `Q = U/V`).  The bridge
therefore folds in the restricted third-isomorphism transport at degree-`0`
homology, i.e. the change-of-group map
`groupHomology.map e.symm.toMonoidHom (resSymmResHom e (subrepUD) ≫ …) 0`
for `e = (QuotientGroup.quotientQuotientEquivQuotient V U h).symm : G/U ≃* (G/V)/Q`,
  exactly the map produced by
the Foundations degree-`(-1)` H₀ transport lemma
`CFT.Foundations.tateCohomologyIsoOfCompatiblePair_negOne_comp_modifiedHomologyZeroToHomologyZero`
applied to `restrictedInfTransTateIso`.

Concretely: `restrictedDeflationTateNegOne`, pushed into full degree-`0` group
homology `H₀` of `subrep_U` through `modifiedHomologyZeroToHomologyZero`, equals
`H₀`-inclusion of `subrep_V`, then `restrictedDeflationHomologyLE … 0` into
`H₀(subrepUD)`, then the H₀ transport to `H₀(subrep_U)`.

Consumed only by the `n = -2` assembly `class-formations-2-1-3-1-2-2-1-2-1-3-1-2`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i) (restricted H₀ bridge, deg -1/0)
theorem restrictedDeflationTateNegOne_comp_modifiedHomologyZeroToHomologyZero :
    restrictedDeflationTateNegOne h SV SU hV hU hcompat
        ≫ (modifiedHomologyZeroIsoTateNegOne
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).inv
        ≫ modifiedHomologyZeroToHomologyZero
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)
      = (modifiedHomologyZeroIsoTateNegOne
            (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).inv
        ≫ modifiedHomologyZeroToHomologyZero
            (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)
        ≫ restrictedDeflationHomologyLE h SV SU hV hU hcompat 0
        ≫ groupHomology.map
            (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
              (h : V.toSubgroup ≤ U.toSubgroup)).symm.symm.toMonoidHom
            (resSymmResHom
                (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                  (h : V.toSubgroup ≤ U.toSubgroup)).symm
                (subrepUD h SU hU)
              ≫ (Rep.resFunctor
                (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                    (h : V.toSubgroup ≤ U.toSubgroup)).symm.symm.toMonoidHom).map
                  (restrictedInfTransCoeffIso h SU hU).hom) 0 := by
  -- The relabeling `e := (QuotientGroup.quotientQuotientEquivQuotient V U h).symm` and the
  -- restricted third-iso
  -- coefficient iso `φ := restrictedInfTransCoeffIso h SU hU` are written inline
  -- (using `set` here fails to fold the occurrences inside the transport `T`).
  -- The underlying norm-kernel identity
  -- `rCNK = compatibleNormKerMap e φ ∘ restrictedCoeffNormLEKer`:
  -- both send `c` to `layerNormTransition h c` on underlying `A`-vectors.
  have hlin : restrictedCoeffNormKer h SV SU hV hU hcompat
      = (compatibleNormKerMap
        (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm
            (restrictedInfTransCoeffIso h SU hU)).comp
          (restrictedCoeffNormLEKer h SV SU hV hU hcompat) := by
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    rw [LinearMap.comp_apply, restrictedCoeffNormKer_coe, compatibleNormKerMap_coe]
    -- `φ.hom.hom` is `restrictedInfTransCoeffLinearEquiv` on underlying vectors (defeq).
    rw [show ((restrictedInfTransCoeffIso h SU hU).hom.hom
            (restrictedCoeffNormLEKer h SV SU hV hU hcompat c :
              (subrepUD h SU hU).V) : ↥SU)
          = restrictedInfTransCoeffLinearEquiv h SU
              (restrictedCoeffNormLEKer h SV SU hV hU hcompat c :
                (subrepUD h SU hU).V) from rfl]
    apply Subtype.ext
    rw [restrictedNormTransition_coe, restrictedInfTransCoeffLinearEquiv_coe]
    apply Subtype.ext
    -- `infTransCoeffLinearEquiv` is the identity on underlying `A`-vectors.
    have hitc : ∀ y : (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup)).V,
        ((infTransCoeffLinearEquiv A V.toSubgroup U.toSubgroup (toSubgroup_le h) y
            : (Rep.quotientToInvariants A U.toSubgroup).V) : A)
          = ((y : (Rep.quotientToInvariants A V.toSubgroup).V) : A) := fun _ => rfl
    rw [hitc, restrictedCoeffNormLEKer_coe, restrictedCoeffNormLEVal_coe]
    -- both A-values are `layerNormTransition h c` (via `normEndo_quotOfQuot_coe`).
    exact (normEndo_quotOfQuot_coe h _).symm
  -- Unfold `restrictedDeflationTateNegOne` and cancel the `mhzU` hom/inv pair.
  have hdef : restrictedDeflationTateNegOne h SV SU hV hU hcompat
      = (modifiedHomologyZeroIsoTateNegOne
          (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).inv
        ≫ ModuleCat.ofHom (Submodule.mapQ _ _
            (restrictedCoeffNormKer h SV SU hV hU hcompat)
            (restrictedCoeffNormKer_augmentation_le h SV SU hV hU hcompat))
        ≫ (modifiedHomologyZeroIsoTateNegOne
          (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).hom := rfl
  have hcancel :
      (modifiedHomologyZeroIsoTateNegOne
          (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).hom
        ≫ (modifiedHomologyZeroIsoTateNegOne
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).inv
        ≫ modifiedHomologyZeroToHomologyZero
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)
      = modifiedHomologyZeroToHomologyZero
          (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU) :=
    Iso.hom_inv_id_assoc _ _
  rw [hdef]
  simp only [Category.assoc]
  erw [hcancel]
  -- Reduce to the coefficient-level identity by cancelling the leading `mhzV.inv`.
  rw [Iso.cancel_iso_inv_left]
  -- Restate the transport `T` in `(resFunctor _).map _` form (defeq to the `ofHom` form
  -- the statement elaborated to) so the Foundations transport lemma's RHS matches.
  change ModuleCat.ofHom (Submodule.mapQ _ _
        (restrictedCoeffNormKer h SV SU hV hU hcompat)
        (restrictedCoeffNormKer_augmentation_le h SV SU hV hU hcompat))
      ≫ modifiedHomologyZeroToHomologyZero
          (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)
    = modifiedHomologyZeroToHomologyZero
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)
      ≫ restrictedDeflationHomologyLE h SV SU hV hU hcompat 0
      ≫ groupHomology.map
          (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
            h).symm.symm.toMonoidHom
          (resSymmResHom
            (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm
              (subrepUD h SU hU)
            ≫ (Rep.resFunctor
              (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                h).symm.symm.toMonoidHom).map
                (restrictedInfTransCoeffIso h SU hU).hom) 0
  -- `ofHom(mapQ rCNK) ≫ m2hU = m2hV ≫ rDHLE0 ≫ T`.
  -- Fuse the coefficient `mapQ`s using `hlin` (`rCNK = compat ∘ rCNKer`).
  have hmapQeq : ModuleCat.ofHom (Submodule.mapQ _ _
        (restrictedCoeffNormKer h SV SU hV hU hcompat)
        (restrictedCoeffNormKer_augmentation_le h SV SU hV hU hcompat))
      = ModuleCat.ofHom (Submodule.mapQ _ _
          (restrictedCoeffNormLEKer h SV SU hV hU hcompat)
          (restrictedCoeffNormLEKer_augmentation_le h SV SU hV hU hcompat))
        ≫ ModuleCat.ofHom (Submodule.mapQ _ _
          (compatibleNormKerMap
            (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm
            (restrictedInfTransCoeffIso h SU hU))
          (compatibleNormKerMap_augmentation_le
            (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm
            (restrictedInfTransCoeffIso h SU hU))) := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_ofHom, ModuleCat.hom_comp]
    rw [← Submodule.mapQ_comp]
    congr 1
  -- Transform the LHS to the RHS with `reassoc`-flattened rewrites (plain `Category.assoc`
  -- does not fire on these `ModuleCat` composites; `reassoc_of%` flattens at elaboration).
  rw [reassoc_of% hmapQeq]
  erw [← reassoc_of% tateCohomologyIsoOfCompatiblePair_negOne_conj
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm
        (restrictedInfTransCoeffIso h SU hU)]
  erw [tateCohomologyIsoOfCompatiblePair_negOne_comp_modifiedHomologyZeroToHomologyZero
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm
        (restrictedInfTransCoeffIso h SU hU)]
  erw [reassoc_of% modifiedHomologyZeroToHomologyZero_comp_restrictedDeflationHomologyLE
      h SV SU hV hU hcompat]

end RestrictedDeflTransition

section CladeSelf

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-- **Trivial-layer norm transition is the identity.**  For the trivial layer
`V = U` (`h = le_refl U`) the deck group `U/(U ∩ U) = U/U` is trivial
(`Subgroup.subgroupOf_self`), so the norm transition `N_{U/U}` — a sum over that
one-element deck group — is the identity on `A^U`. -/
-- blueprint.tex cf:universal-norms (`N_{U/U} = 𝟙` on the trivial layer)
theorem layerNormTransition_self {U : OpenNormalSubgroup G}
    (a : Rep.quotientToInvariants A U.toSubgroup) :
    layerNormTransition (A := A) (le_refl U) a = a := by
  have hss : Subsingleton (U.toSubgroup ⧸ U.toSubgroup.subgroupOf U.toSubgroup) :=
    Subgroup.subgroupOf_self U.toSubgroup ▸ QuotientGroup.subsingleton_quotient_top
  have : Unique (U.toSubgroup ⧸ U.toSubgroup.subgroupOf U.toSubgroup) :=
    uniqueOfSubsingleton 1
  apply Subtype.ext
  rw [layerNormTransition_coe]
  have hnorm : (Representation.norm (resQuotRep A U U)) a = a := by
    rw [Representation.norm, LinearMap.sum_apply,
      Finset.sum_eq_single (1 : U.toSubgroup ⧸ U.toSubgroup.subgroupOf U.toSubgroup)]
    · rw [map_one]; rfl
    · intro b _ hb
      exact absurd (Subsingleton.elim b 1) hb
    · intro h
      exact absurd (Finset.mem_univ 1) h
  rw [hnorm]

/-- **Degree `-1` clause of the trivial-layer identity.**  For the trivial layer
`V = U`, `S_V = S_U`, the restricted deflation `restrictedDeflationTateNegOne` is
the identity on `Θ⁻¹(G/U, S_U)`: the middle coefficient map
`restrictedCoeffNormKer` is `N_{U/U} = 𝟙` (`layerNormTransition_self`), so the
induced `mapQ` is the identity and the presentation `inv ≫ hom` collapses. -/
-- blueprint.tex cf:flexibility (restricted deflation, degree -1, identity/map_id law)
theorem restrictedDeflationTateNegOne_self {U : OpenNormalSubgroup G}
    (SU : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
    (hcompat : SU.map (layerNormTransition (A := A) (le_refl U)) ≤ SU) :
    restrictedDeflationTateNegOne (le_refl U) SU SU hU hU hcompat
      = 𝟙 ((tateCohomologyFunctor (-1)).obj
          (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)) := by
  have hmapq : ∀ w, (Submodule.mapQ _ _
        (restrictedCoeffNormKer (le_refl U) SU SU hU hU hcompat)
        (restrictedCoeffNormKer_augmentation_le (le_refl U) SU SU hU hU hcompat)) w = w := by
    intro w
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rw [Submodule.mapQ_apply]
    congr 1
    apply Subtype.ext
    rw [restrictedCoeffNormKer_coe]
    apply Subtype.ext
    rw [restrictedNormTransition_coe]
    exact layerNormTransition_self _
  have hlin : (Submodule.mapQ _ _
        (restrictedCoeffNormKer (le_refl U) SU SU hU hU hcompat)
        (restrictedCoeffNormKer_augmentation_le (le_refl U) SU SU hU hU hcompat))
      = LinearMap.id := by
    apply LinearMap.ext
    intro w
    rw [LinearMap.id_apply]
    exact hmapq w
  have step :
      (modifiedHomologyZeroIsoTateNegOne
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).inv
          ≫ ModuleCat.ofHom (Submodule.mapQ _ _
            (restrictedCoeffNormKer (le_refl U) SU SU hU hU hcompat)
            (restrictedCoeffNormKer_augmentation_le (le_refl U) SU SU hU hU hcompat))
          ≫ (modifiedHomologyZeroIsoTateNegOne
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).hom
        = (modifiedHomologyZeroIsoTateNegOne
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).inv
          ≫ (modifiedHomologyZeroIsoTateNegOne
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).hom := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    congr 1
    exact hmapq _
  rw [restrictedDeflationTateNegOne, step, Iso.inv_hom_id]

-- blueprint.tex cf:flexibility (restricted deflation, degrees ≤ -2, homology core)
set_option backward.isDefEq.respectTransparency false in
/-- **Homology core of the degree `≤ -2` trivial-layer identity.**  The restricted
analogue of `deflationHomology_quotOfQuot_self_transport`: over the trivial layer
`V = U`, `S_V = S_U`, the restricted homology deflation `restrictedDeflationHomologyLE`
composed with the third-isomorphism transport `groupHomology.map` factor is the
identity on `Hₙ(G/U, S_U)`.

Proof: fold the coinflation, the restricted coefficient-norm functoriality map and
the transport `groupHomology.map` into a single `groupHomology.map` via `map_comp`;
the composite group hom `e ∘ mk'(U/U)` is the identity (`infTransEquiv_self_comp_mk'`)
and the composite coefficient map is the identity on underlying vectors of `A^U`
(the restricted coefficient norm over the trivial layer `quotOfQuot U U = ⊥` is
`N_{U/U} = 𝟙` by `normEndo_quotOfQuot_self` and the third-iso coefficient
identification `infTransCoeffLinearEquiv` is the identity on `A`-vectors), so
`groupHomology.map_congr` + `groupHomology.map_id` collapse it to `𝟙`. -/
theorem restrictedDeflationHomologyLE_self_transport {U : OpenNormalSubgroup G}
    [Finite ↥(quotOfQuot U.toSubgroup U.toSubgroup)]
    (SU : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
    (hcompat : SU.map (layerNormTransition (A := A) (le_refl U)) ≤ SU)
    (n : ℕ) :
    restrictedDeflationHomologyLE (le_refl U) SU SU hU hU hcompat n
      ≫ groupHomology.map
          (QuotientGroup.quotientQuotientEquivQuotient U.toSubgroup U.toSubgroup
            (le_refl U.toSubgroup)).symm.symm.toMonoidHom
          (resSymmResHom
              (QuotientGroup.quotientQuotientEquivQuotient U.toSubgroup U.toSubgroup
                (le_refl U.toSubgroup)).symm
              (subrepUD (le_refl U) SU hU)
            ≫ (Rep.resFunctor
                (QuotientGroup.quotientQuotientEquivQuotient U.toSubgroup U.toSubgroup
                  (le_refl U.toSubgroup)).symm.symm.toMonoidHom).map
                (restrictedInfTransCoeffIso (le_refl U) SU hU).hom) n
      = 𝟙 (groupHomology (Rep.subrepresentation
        (Rep.quotientToInvariants A U.toSubgroup) SU hU) n) := by
  simp only [MulEquiv.symm_symm]
  rw [restrictedDeflationHomologyLE, coinflationHomology_eq, groupHomology.functor_map]
  rw [← groupHomology.map_comp, ← groupHomology.map_comp]
  refine (groupHomology.map_congr
      (A := Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)
      (B := Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)
      (g := MonoidHom.id (G ⧸ U.toSubgroup))
      (ψ := 𝟙 (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU))
      ?hf ?hφ n).trans
    (groupHomology.map_id
      (A := Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU) n)
  case hf =>
    rw [MonoidHom.id_comp]
    exact infTransEquiv_self_comp_mk' U.toSubgroup
  case hφ =>
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    -- Underlying-vector chase through the subrepresentation layers: the
    -- coefficient norm over the trivial layer `quotOfQuot U U = ⊥` is the
    -- identity, and the third-iso coefficient identification is the identity on
    -- `A`-vectors.
    change ((restrictedInfTransCoeffLinearEquiv (le_refl U) SU
          ((restrictedCoeffNormLE (le_refl U) SU SU hU hU hcompat).hom
            (Coinvariants.mk _ x)) : ↥SU) : (Rep.quotientToInvariants A U.toSubgroup).V)
        = (x : (Rep.quotientToInvariants A U.toSubgroup).V)
    rw [restrictedInfTransCoeffLinearEquiv_coe]
    have hnorm := restrictedCoeffNormLE_coe (le_refl U) SU SU hU hU hcompat
      (x : (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU).V)
    apply Subtype.ext
    calc (infTransCoeffLinearEquiv A U.toSubgroup U.toSubgroup
            (le_refl U.toSubgroup)
            ((restrictedCoeffNormLE (le_refl U) SU SU hU hU hcompat).hom
              (Coinvariants.mk _ x)).1).1
        = (((restrictedCoeffNormLE (le_refl U) SU SU hU hU hcompat).hom
            (Coinvariants.mk _ x)).1 : (Rep.quotientToInvariants A U.toSubgroup).V).1 := rfl
      _ = (normEndo (Rep.quotientToInvariants A U.toSubgroup) (quotOfQuot U.toSubgroup U.toSubgroup)
            (x : (Rep.quotientToInvariants A U.toSubgroup).V)).1 := by rw [hnorm]
      _ = (x : (Rep.quotientToInvariants A U.toSubgroup).V).1 := by rw [normEndo_quotOfQuot_self]

/-- **Degree `≤ -2` clause of the trivial-layer identity.**  For the trivial
layer `V = U`, `S_V = S_U`, the restricted deflation `restrictedDeflationTateNeg`
is the identity on `Θⁱ(G/U, S_U)` for `i ≤ -2`.  Mirrors
`tateProfiniteTransition_self_neg` (coinflation + homology-duality bridge on the
trivial layer `quotOfQuot U U = ⊥`), threaded through the subrepresentations. -/
-- blueprint.tex cf:flexibility (restricted deflation, degrees ≤ -2, identity/map_id law)
theorem restrictedDeflationTateNeg_self {U : OpenNormalSubgroup G}
    [Finite ↥(quotOfQuot U.toSubgroup U.toSubgroup)]
    (SU : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
    (hcompat : SU.map (layerNormTransition (A := A) (le_refl U)) ≤ SU)
    (i : ℤ) (hi2 : i ≤ -2) :
    restrictedDeflationTateNeg (le_refl U) SU SU hU hU hcompat i hi2
      = 𝟙 ((tateCohomologyFunctor i).obj
          (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)) := by
  -- Degree data: `i = -(n+1)` with `n = (-i-1).toNat ≥ 1`.
  have hcast : ((-i - 1).toNat : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
  have hmn : i = -(((-i - 1).toNat : ℕ) + 1) := by push_cast [hcast]; omega
  have : NeZero ((-i - 1).toNat) := ⟨by omega⟩
  -- Expand the deflation as (layer deflation on Tate) ≫ (third-iso transport).
  rw [restrictedDeflationTateNeg, restrictedDeflationTateNegLayer, restrictedInfTransTateIso]
  -- Post-compose with the (iso, hence mono) source homology comparison so the
  -- transport iso sits next to a `tateNegIsoHomology.hom` and can be descended.
  rw [← cancel_mono (tateNegIsoHomology
      (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU) i
        ((-i - 1).toNat) hmn).hom]
  simp only [Category.assoc, Category.id_comp]
  -- Homology-duality bridge: the compatible-pair transport descends to the
  -- change-of-group `groupHomology.map` transport (`tateNegIsoHomology` is defeq
  -- to `tateCohomologyIsoGroupHomology`).
  have hbridge :
      (CFT.Foundations.tateCohomologyIsoOfCompatiblePair
          (QuotientGroup.quotientQuotientEquivQuotient U.toSubgroup U.toSubgroup
            (le_refl U.toSubgroup)).symm
          (restrictedInfTransCoeffIso (le_refl U) SU hU) i).hom
        ≫ (tateNegIsoHomology
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU) i
              ((-i - 1).toNat) hmn).hom
      = (tateNegIsoHomology (subrepUD (le_refl U) SU hU) i ((-i - 1).toNat) hmn).hom
        ≫ groupHomology.map
            (QuotientGroup.quotientQuotientEquivQuotient U.toSubgroup U.toSubgroup
              (le_refl U.toSubgroup)).symm.symm.toMonoidHom
            (resSymmResHom
                (QuotientGroup.quotientQuotientEquivQuotient U.toSubgroup U.toSubgroup
                  (le_refl U.toSubgroup)).symm
                (subrepUD (le_refl U) SU hU)
              ≫ (Rep.resFunctor
                  (QuotientGroup.quotientQuotientEquivQuotient U.toSubgroup U.toSubgroup
                    (le_refl U.toSubgroup)).symm.symm.toMonoidHom).map
                  (restrictedInfTransCoeffIso (le_refl U) SU hU).hom) ((-i - 1).toNat) :=
    CFT.Foundations.tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology
      (QuotientGroup.quotientQuotientEquivQuotient U.toSubgroup U.toSubgroup
        (le_refl U.toSubgroup)).symm
      (restrictedInfTransCoeffIso (le_refl U) SU hU) i ((-i - 1).toNat) hmn
  rw [hbridge]
  -- Cancel the `tateNegIsoHomology` inverse–hom pair on the trivial-layer object.
  simp only [Iso.inv_hom_id_assoc]
  -- Collapse `restrictedDeflationHomologyLE ≫ transport` to `𝟙`.
  rw [restrictedDeflationHomologyLE_self_transport SU hU hcompat ((-i - 1).toNat),
    Category.comp_id]

end CladeSelf

section Laws

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-- **Identity/`map_id` law** of the restricted deflation transition
(`\label{cf:flexibility}`, identity case): for the *trivial* layer `V = U` with
`S_V = S_U` and the refl compatibility, the restricted deflation transition is the
identity on `Θⁱ(G/U, S_U)`.  This is the form `class-formations-2-1-2-1` feeds to
`FlexibleFamily.transition`'s `map_id`.

Proof deferred to `class-formations-2-1-2-1-1-3-1`, mirroring
`tateProfiniteTransition_self` (case split on `i = -1` / `i ≤ -2` through the two
degree clauses). -/
-- blueprint.tex cf:flexibility (restricted deflation transition, identity/map_id law)
theorem restrictedDeflationTransition_self {U : OpenNormalSubgroup G}
    [Finite ↥(quotOfQuot U.toSubgroup U.toSubgroup)]
    (SU : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
    (hcompat : SU.map (layerNormTransition (A := A) (le_refl U)) ≤ SU)
    (i : ℤ) (hi : i ≤ -1) :
    restrictedDeflationTransition (le_refl U) SU SU hU hU hcompat i hi
      = 𝟙 ((tateCohomologyFunctor i).obj
          (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)) := by
  by_cases h1 : i = -1
  · subst h1
    rw [restrictedDeflationTransition_negOne]
    exact restrictedDeflationTateNegOne_self SU hU hcompat
  · have hi2 : i ≤ -2 := by omega
    rw [restrictedDeflationTransition_neg (le_refl U) SU SU hU hU hcompat i hi hi2]
    exact restrictedDeflationTateNeg_self SU hU hcompat i hi2

/-- **Composition/`map_comp` law** of the restricted deflation transition
(`\label{cf:flexibility}`, composition case): for `V ≤ U ≤ W` open normal with a
compatible triple `S_V, S_U, S_W` (`Norm_{U/V}(S_V) ⊆ S_U`,
`Norm_{W/U}(S_U) ⊆ S_W`, and the composite `Norm_{W/V}(S_V) ⊆ S_W`), deflating
`G/V → G/U → G/W` equals the one-step deflation `G/V → G/W`.  This is the form
`class-formations-2-1-2-1` feeds to `FlexibleFamily.transition`'s `map_comp`.

Proof deferred to `class-formations-2-1-2-1-1-3-2`, mirroring
`tateProfiniteTransition_comp` (case split on `i = -1` / `i ≤ -2` through the two
degree clauses). -/
-- blueprint.tex cf:flexibility (restricted deflation transition, composition/map_comp law)
theorem restrictedDeflationTransition_comp {V U W : OpenNormalSubgroup G}
    (hVU : V ≤ U) (hUW : U ≤ W)
    [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]
    [Finite ↥(quotOfQuot U.toSubgroup W.toSubgroup)]
    [Finite ↥(quotOfQuot V.toSubgroup W.toSubgroup)]
    (SV : Submodule k (Rep.quotientToInvariants A V.toSubgroup))
    (SU : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (SW : Submodule k (Rep.quotientToInvariants A W.toSubgroup))
    (hV : ∀ g, SV ≤ SV.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g))
    (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
    (hW : ∀ g, SW ≤ SW.comap ((Rep.quotientToInvariants A W.toSubgroup).ρ g))
    (hcompatVU : SV.map (layerNormTransition (A := A) hVU) ≤ SU)
    (hcompatUW : SU.map (layerNormTransition (A := A) hUW) ≤ SW)
    (hcompatVW : SV.map (layerNormTransition (A := A) (hVU.trans hUW)) ≤ SW)
    (i : ℤ) (hi : i ≤ -1) :
    restrictedDeflationTransition hVU SV SU hV hU hcompatVU i hi
        ≫ restrictedDeflationTransition hUW SU SW hU hW hcompatUW i hi
      = restrictedDeflationTransition (hVU.trans hUW) SV SW hV hW hcompatVW i hi := by
  by_cases h1 : i = -1
  · subst h1
    rw [restrictedDeflationTransition_negOne hVU SV SU hV hU hcompatVU hi,
      restrictedDeflationTransition_negOne hUW SU SW hU hW hcompatUW hi,
      restrictedDeflationTransition_negOne (hVU.trans hUW) SV SW hV hW hcompatVW hi]
    exact restrictedDeflationTateNegOne_comp hVU hUW SV SU SW hV hU hW
      hcompatVU hcompatUW hcompatVW
  · have hi2 : i ≤ -2 := by omega
    rw [restrictedDeflationTransition_neg hVU SV SU hV hU hcompatVU i hi hi2,
      restrictedDeflationTransition_neg hUW SU SW hU hW hcompatUW i hi hi2,
      restrictedDeflationTransition_neg (hVU.trans hUW) SV SW hV hW hcompatVW i hi hi2]
    exact restrictedDeflationTateNeg_comp hVU hUW SV SU SW hV hU hW
      hcompatVU hcompatUW hcompatVW i hi2

end Laws

section FlexibleTransition

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

namespace FlexibleFamily

/-- **The modified-deflation transition map on the residual system** of the
flexibility lemma (`\label{cf:flexibility}`, blueprint.tex ~7358–7395): for a
`FlexibleFamily A` and `V ≤ U` open normal, the "evident modification of
deflation" `Θⁱ(G/V, A(V)) ⟶ Θⁱ(G/U, A(U))` in degrees `i ≤ -1`.

This is the honest instantiation of the generic restricted (modified) deflation
transition `restrictedDeflationTransition` at the residual submodules
`S_V := F.sub V`, `S_U := F.sub U`, with the norm-transition compatibility
`Norm_{U/V}(A(V)) ⊆ A(U)` supplied by `F.transition_le h`.  The residual
representation `F.residualRep U` is definitionally
`Rep.subrepresentation (Rep.quotientToInvariants A U) (F.sub U) (F.sub_le_comap U)`, so the source
and target objects coincide. -/
-- blueprint.tex cf:flexibility (modified-deflation transition on residualReps, i ≤ -1)
noncomputable def transition (F : FlexibleFamily A)
    {V U : OpenNormalSubgroup G} (h : V ≤ U) (i : ℤ) (hi : i ≤ -1) :
    (tateCohomologyFunctor i).obj (F.residualRep V) ⟶
      (tateCohomologyFunctor i).obj (F.residualRep U) :=
  restrictedDeflationTransition h (F.sub V) (F.sub U)
    (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h) i hi

attribute [implicit_reducible] transition

/-- **Identity/`map_id` law** for the modified-deflation transition
(`\label{cf:flexibility}`): the transition along `V ≤ V` is the identity.
Used by `class-formations-2-1-2-2` to assemble `flexibilityDiagram`'s `map_id`. -/
-- blueprint.tex cf:flexibility (modified-deflation transition, identity/map_id)
theorem transition_self (F : FlexibleFamily A) {U : OpenNormalSubgroup G}
    (i : ℤ) (hi : i ≤ -1) :
    F.transition (le_refl U) i hi
      = 𝟙 ((tateCohomologyFunctor i).obj (F.residualRep U)) :=
  restrictedDeflationTransition_self (A := A) (F.sub U) (F.sub_le_comap U)
    (F.transition_le (le_refl U)) i hi

/-- **Composition/`map_comp` law** for the modified-deflation transition
(`\label{cf:flexibility}`): deflating `G/V → G/U → G/W` equals the one-step
deflation `G/V → G/W`.  Used by `class-formations-2-1-2-2` to assemble
`flexibilityDiagram`'s `map_comp`. -/
-- blueprint.tex cf:flexibility (modified-deflation transition, composition/map_comp)
theorem transition_comp (F : FlexibleFamily A)
    {V U W : OpenNormalSubgroup G} (h₁ : V ≤ U) (h₂ : U ≤ W)
    (i : ℤ) (hi : i ≤ -1) :
    F.transition h₁ i hi ≫ F.transition h₂ i hi
      = F.transition (h₁.trans h₂) i hi :=
  restrictedDeflationTransition_comp (A := A) h₁ h₂
    (F.sub V) (F.sub U) (F.sub W)
    (F.sub_le_comap V) (F.sub_le_comap U) (F.sub_le_comap W)
    (F.transition_le h₁) (F.transition_le h₂) (F.transition_le (h₁.trans h₂)) i hi

/-- **The flexibility inverse system** of `\label{cf:flexibility}` (blueprint.tex
~7358–7368): for a `FlexibleFamily A` and `i ≤ -1`, the functor
`U ↦ Θⁱ(G/U, A(U))` on `OpenNormalSubgroup G`, with transition maps the
modified-deflation transition `F.transition`.  Functoriality is the identity /
composition laws `transition_self` / `transition_comp`.  Mirrors
`CFT.ProfiniteCohomology.tateProfiniteDiagram`. -/
-- blueprint.tex cf:flexibility (the modified-deflation inverse system over `U`, i ≤ -1)
noncomputable def flexibilityDiagram (F : FlexibleFamily A) (i : ℤ) (hi : i ≤ -1) :
    OpenNormalSubgroup G ⥤ ModuleCat.{u} k where
  obj U := (tateCohomologyFunctor i).obj (F.residualRep U)
  map {_V _U} f := F.transition (leOfHom f) i hi
  map_id _ := F.transition_self i hi
  map_comp _ _ := (F.transition_comp _ _ i hi).symm

/-- **The flexibility limit** of `\label{cf:flexibility}`: the cofiltered limit
`lim_{U, def} Θⁱ(G/U, A(U))` of the modified-deflation inverse system, for
`i ≤ -1`.  Mirrors `CFT.ProfiniteCohomology.tateProfinite` (the `i ≤ 0` branch). -/
-- blueprint.tex cf:flexibility (the flexibility limit, i ≤ -1)
noncomputable def flexibilityLimit (F : FlexibleFamily A) (i : ℤ) (hi : i ≤ -1) :
    ModuleCat.{u} k :=
  limit (F.flexibilityDiagram i hi)

/-- **Projection of the flexibility limit** onto the layer `Θⁱ(G/U, A(U))`
(`\label{cf:flexibility}`, `i ≤ -1`): the leg of the limit cone.  Mirrors
`CFT.ProfiniteCohomology.tateProfiniteπ`. -/
-- blueprint.tex cf:flexibility (limit projection `Θⁱ(G,A(·)) → Θⁱ(G/U,A(U))`)
noncomputable def flexibilityLimitπ (F : FlexibleFamily A) (i : ℤ) (hi : i ≤ -1)
    (U : OpenNormalSubgroup G) :
    F.flexibilityLimit i hi ⟶
      (tateCohomologyFunctor i).obj (F.residualRep U) :=
  limit.π (F.flexibilityDiagram i hi) U

/-- Compatibility of the flexibility-limit projections with the modified-deflation
transitions: for `V ≤ U`, projecting to the `V`-layer and then deflating to the
`U`-layer equals projecting directly to the `U`-layer.  This is the cone condition
of the limit (`limit.w`). -/
-- blueprint.tex cf:flexibility (limit cone compatibility)
theorem flexibilityLimitπ_comp_transition (F : FlexibleFamily A) (i : ℤ) (hi : i ≤ -1)
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    F.flexibilityLimitπ i hi V ≫ F.transition h i hi
      = F.flexibilityLimitπ i hi U :=
  limit.w (F.flexibilityDiagram i hi) (homOfLE h)

variable [TotallyDisconnectedSpace G]

/-!
## The flexibility comparison morphism `flexibilityLimit → tateProfinite` (`i ≤ -1`)

The layerwise inclusion `A(U) ⊆ A^U` (the subrepresentation `subtype` map)
induces a comparison between the flexibility limit `varprojlim_U Θⁱ(G/U, A(U))`
and the profinite Tate limit `Θⁱ(G, A) = varprojlim_U Θⁱ(G/U, A^U)`.  This is the
map the flexibility lemma proves to be an isomorphism (blueprint
`\label{cf:flexibility}`, blueprint.tex ~7353).
-/

/-- **The layerwise inclusion** `A(U) ⊆ A^U` as a morphism of `G/U`-representations
`F.residualRep U ⟶ Rep.quotientToInvariants A U.toSubgroup`: the subrepresentation `subtype` of
`Rep.subrepresentation (Rep.quotientToInvariants A U) (F.sub U) (F.sub_le_comap U)`
(`= F.residualRep U`, definitionally). -/
-- blueprint.tex cf:flexibility (comparison map A(U) ⊆ A^U on the Tate limits)
noncomputable def inclusion (F : FlexibleFamily A) (U : OpenNormalSubgroup G) :
    F.residualRep U ⟶ Rep.quotientToInvariants A U.toSubgroup :=
  Rep.subtype (Rep.quotientToInvariants A U.toSubgroup) (F.sub U) (F.sub_le_comap U)

attribute [implicit_reducible] inclusion

omit [TotallyDisconnectedSpace G] in
/-- **Concrete per-layer kernel characterization of the layerwise inclusion on
Tate cohomology in degrees `i ≤ -2`** (blueprint.tex `cf:flexibility`,
varprojlim exactness on compact groups, `i ≤ -2`).

Working at Tate degree `i = Int.negSucc n = -(n+1) ≤ -2` (`n ≥ 1`), each layer
`Θⁱ(G/U, -)` is described by the complete-resolution value-function model of
`CFT.Foundations` (`foundations:tate-def`): a class is
`tateNegClass (F.residualRep U) n x hx` for an `A(U) = F.residualRep U`-valued
cocycle `x` over the residual group `G ⧸ U.toSubgroup`.  The class of `x` lies in
the kernel of `(tateCohomologyFunctor i).map (F.inclusion U)` iff the image
cochain `mapValueFun (F.inclusion U) x` (an `A^U = Rep.quotientToInvariants A U`-valued cocycle)
is an `A^U`-coboundary — i.e. the kernel is exactly
`{A(U)-cocycles that become A^U-coboundaries} / (A(U)-coboundaries)`, phrased
against the existing cocycle/coboundary model, with no proxy.

Proof: coefficient naturality of the Tate class builder
(`tateNegClass_map`) rewrites the functorial image as the class of the
transported cocycle in `A^U`; then `tateNegClass_eq_zero_iff` reduces vanishing
to vanishing of the homology projection on the reduce-cycle, and
`reduceCycle_π_eq_zero_iff` identifies that with the complete-resolution
coboundary condition. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
theorem inclusion_tateNegClass_map_eq_zero_iff (F : FlexibleFamily A)
    (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] [DecidableEq (G ⧸ U.toSubgroup)]
    (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun (F.residualRep U) (Fin (n + 1) → (G ⧸ U.toSubgroup)))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle (F.residualRep U) n x) :
    (tateCohomologyFunctor (Int.negSucc n)).map (F.inclusion U)
          (CFT.Foundations.tateNegClass (F.residualRep U) n x hx) = 0
      ↔ CFT.Foundations.IsCompleteResolutionCoboundary (Rep.quotientToInvariants A U.toSubgroup) n
          (Rep.mapValueFun (F.inclusion U) x) := by
  rw [CFT.Foundations.tateNegClass_map (F.inclusion U) n x hx,
    CFT.Foundations.tateNegClass_eq_zero_iff,
    CFT.Foundations.reduceCycle_π_eq_zero_iff]

/-- Solve a conjugation equation `eX.hom ≫ f ≫ eY.inv = m` for `f`. -/
private lemma expand_conj {C : Type*} [CategoryTheory.Category C]
    {X₀ X Y₀ Y : C} (eX : X₀ ≅ X) (eY : Y₀ ≅ Y) (f : X ⟶ Y) (m : X₀ ⟶ Y₀)
    (H : eX.hom ≫ f ≫ eY.inv = m) : f = eX.inv ≫ m ≫ eY.hom := by
  rw [← H]; simp

/-- Cancel outer isomorphisms from a conjugated equation. -/
private lemma cancel_conj {C : Type*} [CategoryTheory.Category C]
    {X₀ X Y₀ Y : C} (eX : X₀ ≅ X) (eY : Y₀ ≅ Y) {f g : X ⟶ Y}
    (H : eX.hom ≫ f ≫ eY.inv = eX.hom ≫ g ≫ eY.inv) : f = g := by
  have h2 := (CategoryTheory.cancel_epi eX.hom).1 H
  exact (CategoryTheory.cancel_mono eY.inv).1 h2

omit [TotallyDisconnectedSpace G] in
/-- **Naturality of the layerwise inclusion vs. the two deflation transitions**
(`\label{cf:flexibility}`): for `V ≤ U` open normal and `i ≤ -1`, applying
`Θⁱ = tateCohomologyFunctor i` to the inclusions makes the square

  `Θⁱ(G/V,A(V)) --incl--> Θⁱ(G/V,A^V)`
  `      |transition            |tateProfiniteTransition`
  `Θⁱ(G/U,A(U)) --incl--> Θⁱ(G/U,A^U)`

commute.  This holds because the modified deflation `F.transition`
(`restrictedDeflationTransition`) is the honest corestriction of the deflation
underlying `tateProfiniteTransition` to the subrepresentations `A(·) ⊆ A^·`.

This is proved by the same `i = -1` / `i ≤ -2` case split used to *define*
`F.transition` (`restrictedDeflationTransition`) and matching the two clauses of
`tateProfiniteTransition`, reducing to the two clause lemmas
`inclusion_naturality_negOne` / `inclusion_naturality_neg`. -/
-- blueprint.tex cf:flexibility (naturality of the A(U) ⊆ A^U comparison, degree -1)
theorem inclusion_naturality_negOne (F : FlexibleFamily A) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) :
    (tateCohomologyFunctor (-1)).map (F.inclusion V)
        ≫ tateProfiniteTransition A
            (show (V : Subgroup G) ≤ (U : Subgroup G) from h) (-1) (by norm_num)
      = F.transition h (-1) (by norm_num)
          ≫ (tateCohomologyFunctor (-1)).map (F.inclusion U) := by
  classical
  -- Abbreviations for the five modified-homology presentation isos.
  set eRV := modifiedHomologyZeroIsoTateNegOne (F.residualRep V) with heRV
  set eRU := modifiedHomologyZeroIsoTateNegOne (F.residualRep U) with heRU
  set eFV := modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A V.toSubgroup) with heFV
  set eFVP := modifiedHomologyZeroIsoTateNegOne
      (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup)) with heFVP
  set eFU := modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A U.toSubgroup) with heFU
  -- The compatible pair `(e, φ)` underlying the third-isomorphism transport.
  set e := (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm with hedef
  set φ := infTransCoeffIso A V.toSubgroup U.toSubgroup h with hφdef
  -- `tateProfiniteTransition` unfolds to `deflation ≫ transport`.
  have hprof : tateProfiniteTransition A
        (show (V : Subgroup G) ≤ (U : Subgroup G) from h) (-1) (by norm_num)
      = deflation (Rep.quotientToInvariants A V.toSubgroup) (quotOfQuot V.toSubgroup U.toSubgroup)
        (-1)
            (by norm_num)
          ≫ (tateCohomologyIsoOfCompatiblePair e φ (-1)).hom := rfl
  -- `F.transition` at `-1` reduces to `restrictedDeflationTateNegOne`.
  have htrans : F.transition h (-1) (by norm_num)
      = restrictedDeflationTateNegOne h (F.sub V) (F.sub U)
          (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h) :=
    restrictedDeflationTransition_negOne h (F.sub V) (F.sub U)
      (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h) (by norm_num)
  -- Conjugated (sandwiched) forms of the five constituent morphisms.
  have hXV : (tateCohomologyFunctor (-1)).map (F.inclusion V)
      = eRV.inv ≫ ModuleCat.ofHom (Submodule.mapQ _ _
          (coeffMapNormKer (F.inclusion V)) (coeffMapNormKer_augmentation_le (F.inclusion V)))
          ≫ eFV.hom :=
    expand_conj eRV eFV _ _ (tateNegOne_coeffMap_conj (F.inclusion V))
  have hXU : (tateCohomologyFunctor (-1)).map (F.inclusion U)
      = eRU.inv ≫ ModuleCat.ofHom (Submodule.mapQ _ _
          (coeffMapNormKer (F.inclusion U)) (coeffMapNormKer_augmentation_le (F.inclusion U)))
          ≫ eFU.hom :=
    expand_conj eRU eFU _ _ (tateNegOne_coeffMap_conj (F.inclusion U))
  have hD : deflationTateNegOne (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup)
      = eFV.inv ≫ ModuleCat.ofHom (Submodule.mapQ _ _
          (coeffNormNormKer (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup))
          (coeffNormNormKer_augmentation_le (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup))) ≫ eFVP.hom :=
    expand_conj eFV eFVP _ _ (deflationTateNegOne_conj (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup))
  have hT : (tateCohomologyIsoOfCompatiblePair e φ (-1)).hom
      = eFVP.inv ≫ ModuleCat.ofHom (Submodule.mapQ _ _
          (compatibleNormKerMap e φ) (compatibleNormKerMap_augmentation_le e φ)) ≫ eFU.hom :=
    expand_conj eFVP eFU _ _ (tateCohomologyIsoOfCompatiblePair_negOne_conj e φ)
  have hR : restrictedDeflationTateNegOne h (F.sub V) (F.sub U)
        (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h)
      = eRV.inv ≫ ModuleCat.ofHom (Submodule.mapQ _ _
          (restrictedCoeffNormKer h (F.sub V) (F.sub U)
            (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h))
          (restrictedCoeffNormKer_augmentation_le h (F.sub V) (F.sub U)
            (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h))) ≫ eRU.hom := rfl
  -- Cancel the outer presentation isos and telescope.
  refine cancel_conj eRV eFU ?_
  rw [hprof, deflation_apply_negOne, htrans, hXV, hXU, hD, hT, hR]
  simp only [Category.assoc]
  erw [Iso.hom_inv_id_assoc eRV, Iso.hom_inv_id_assoc eFV, Iso.hom_inv_id_assoc eFVP,
    Iso.hom_inv_id_assoc eRV, Iso.hom_inv_id_assoc eRU]
  erw [Iso.hom_inv_id eFU]
  erw [Category.comp_id, Category.comp_id]
  -- Reduced to equality of the composite norm-kernel `Submodule.mapQ`s, checked
  -- elementwise on the norm-kernel representatives.
  -- Normalise `fixedRep`/`modifiedHomologyZero` so the `Submodule.mapQ` composites
  -- become syntactically type-correct, then merge them into single `ofHom`s.
  dsimp only [modifiedHomologyZero]
  simp only [← ModuleCat.ofHom_comp]
  apply ModuleCat.hom_ext
  simp only [ModuleCat.hom_ofHom]
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  -- LHS: `φ.hom (N_{U/V} on quotient group) x`; RHS: `layerNormTransition h x`.
  -- The coefficient iso `φ` preserves underlying `A`-values (`infTransCoeffLinearEquiv`),
  -- and `normEndo_quotOfQuot_coe` matches the group-quotient norm with `layerNormTransition`.
  change ((normEndo (Rep.quotientToInvariants A V.toSubgroup) (quotOfQuot V.toSubgroup U.toSubgroup)
        (((F.inclusion V).hom (x : F.residualRep V)) : Rep.quotientToInvariants A V.toSubgroup) :
      Rep.quotientToInvariants A V.toSubgroup) : A)
    = ((layerNormTransition (A := A) h
        (((F.inclusion V).hom
          (x : F.residualRep V)) : Rep.quotientToInvariants A V.toSubgroup)) : A)
  exact normEndo_quotOfQuot_coe h _

omit [TotallyDisconnectedSpace G] in
/-- **Homology-level layer naturality** for the degree `≤ -2` inclusion square.
The substantive content behind `inclusion_deflationLayer_naturality_neg`: over the
layer `G/V` and its quotient `(G/V)/Q` (`Q = U/V`), the change-of-group map on
homology of the inclusion `A(V) ⊆ A^V` commutes with the *unrestricted* layer
deflation on homology `deflationHomology (Rep.quotientToInvariants A V) Q` on one side and the
*restricted* layer deflation `restrictedDeflationHomologyLE` followed by the
layer subrepresentation inclusion `subrepUD ⊆ (A^V)^Q` on the other.

Both composites fold (`groupHomology.map_comp`) into a single `groupHomology.map`
along `mk' Q` (`infTransEquiv`-free, both group homs collapse via
`MonoidHom.id_comp`/`comp_id`); the two coefficient morphisms agree on underlying
vectors because both send a coinvariant class `⟦x⟧` to the coefficient norm
`normEndo (Rep.quotientToInvariants A V) Q x` (`coeffNorm_hom_apply_mk` on the unrestricted side,
`restrictedCoeffNormLE_coe` on the restricted side), so
`groupHomology.map_congr` closes the square. -/
-- blueprint.tex cf:flexibility (layer deflation naturality vs A(V) ⊆ A^V on homology, i ≤ -2)
private theorem inclusion_deflationHomology_naturality_neg (F : FlexibleFamily A)
    {V U : OpenNormalSubgroup G} (h : V ≤ U)
    [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] (n : ℕ) :
    groupHomology.map (MonoidHom.id (G ⧸ V.toSubgroup)) (F.inclusion V) n
        ≫ deflationHomology (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup) n
      = restrictedDeflationHomologyLE h (F.sub V) (F.sub U)
            (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h) n
        ≫ groupHomology.map
            (MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))
            (Rep.subtype (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
                (quotOfQuot V.toSubgroup U.toSubgroup))
              (SUdown h (F.sub U)) (SUdown_invariant h (F.sub U) (F.sub_le_comap U))) n := by
  rw [deflationHomology_as_map,
      restrictedDeflationHomologyLE_as_map h (F.sub V) (F.sub U)
        (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h)]
  rw [← groupHomology.map_comp, ← groupHomology.map_comp]
  refine groupHomology.map_congr ?hf ?hφ n
  case hf =>
    simp only [MonoidHom.id_comp, MonoidHom.comp_id]
  case hφ =>
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    -- Both composite coefficient maps send `x` to `normEndo (Rep.quotientToInvariants A V) Q x`
    -- on underlying vectors (`coeffNorm_hom_apply_mk` / `restrictedCoeffNormLE_coe`).
    change (((coeffNorm (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup)).hom.toLinearMap
          (Coinvariants.mk _ ((F.inclusion V).hom x))
          : (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
              (quotOfQuot V.toSubgroup U.toSubgroup)).V) : Rep.quotientToInvariants A V.toSubgroup)
      = ((((restrictedCoeffNormLE h (F.sub V) (F.sub U)
            (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h)).hom
            (Coinvariants.mk _ x)).val
          : (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
              (quotOfQuot V.toSubgroup U.toSubgroup)).V) : Rep.quotientToInvariants A V.toSubgroup)
    rw [coeffNorm_hom_apply_mk, restrictedCoeffNormLE_coe]
    rfl

omit [TotallyDisconnectedSpace G] in
/-- **Layer half of the degree `i ≤ -2` inclusion comparison square**
(`\label{cf:flexibility}`).  For a `FlexibleFamily A`, `V ≤ U` open normal and
`i = -(n+1) ≤ -2`, the sub-square that lives over `(G/V)/Q` *before* the
third-isomorphism transport: applying `Θⁱ` to the inclusion `A(V) ⊆ A^V` and
composing with the unrestricted layer deflation `deflation (Rep.quotientToInvariants A V) Q i`
equals the restricted layer deflation `restrictedDeflationTateNegLayer` followed
by `Θⁱ` of the layer subrepresentation inclusion `subrepUD ⊆ (A^V)^Q`.

Proof: unfold `deflation` (`deflation_apply_neg`) to `deflationTateNeg` and
`restrictedDeflationTateNegLayer` to their `tateNegIsoHomology` conjugations, push
the two `Θⁱ.map (subtype)` factors across the `tateNegIsoHomology` isos by
coefficient naturality of `TateCohomology.isoGroupHomology` (over the same group),
then cancel the outer iso conjugation via `cancel_conj` and close with the
homology-level layer naturality `inclusion_deflationHomology_naturality_neg`. -/
-- blueprint.tex cf:flexibility (layer deflation naturality vs A(V) ⊆ A^V, i ≤ -2)
theorem inclusion_deflationLayer_naturality_neg (F : FlexibleFamily A)
    {V U : OpenNormalSubgroup G} (h : V ≤ U)
    [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]
    (i : ℤ) (n : ℕ) (hmn : i = -(n + 1)) [NeZero n] :
    (tateCohomologyFunctor i).map (F.inclusion V)
        ≫ deflation (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup) i (by omega)
      = restrictedDeflationTateNegLayer h (F.sub V) (F.sub U)
            (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h) i n hmn
        ≫ (tateCohomologyFunctor i).map
            (Rep.subtype (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
                (quotOfQuot V.toSubgroup U.toSubgroup))
              (SUdown h (F.sub U)) (SUdown_invariant h (F.sub U) (F.sub_le_comap U))) := by
  have hi : i ≤ 0 := by omega
  rw [deflation_apply_neg (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup) i hi n hmn,
      deflationTateNeg_eq, restrictedDeflationTateNegLayer]
  -- Coefficient naturality of `tateNegIsoHomology` over `G/V` for the inclusion.
  have natI : (tateCohomologyFunctor i).map (F.inclusion V)
        ≫ (tateNegIsoHomology (Rep.quotientToInvariants A V.toSubgroup) i n hmn).hom
      = (tateNegIsoHomology (F.residualRep V) i n hmn).hom
        ≫ groupHomology.map (MonoidHom.id (G ⧸ V.toSubgroup)) (F.inclusion V) n := by
    have hnat := (TateCohomology.isoGroupHomology (R := k)
      (G := G ⧸ V.toSubgroup) i n hmn).hom.naturality (F.inclusion V)
    simp only [groupHomology.functor_map] at hnat
    first
      | exact hnat.symm
      | exact hnat
  -- Coefficient naturality of `tateNegIsoHomology` over `(G/V)/Q` for the
  -- layer subrepresentation inclusion `subrepUD ⊆ (A^V)^Q`.
  have natS : (tateNegIsoHomology (subrepUD h (F.sub U) (F.sub_le_comap U)) i n hmn).inv
        ≫ (tateCohomologyFunctor i).map
            (Rep.subtype (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
                (quotOfQuot V.toSubgroup U.toSubgroup))
              (SUdown h (F.sub U)) (SUdown_invariant h (F.sub U) (F.sub_le_comap U)))
      = groupHomology.map
            (MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))
            (Rep.subtype (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
                (quotOfQuot V.toSubgroup U.toSubgroup))
              (SUdown h (F.sub U)) (SUdown_invariant h (F.sub U) (F.sub_le_comap U))) n
        ≫ (tateNegIsoHomology (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
              (quotOfQuot V.toSubgroup U.toSubgroup)) i n hmn).inv := by
    have hnat := (TateCohomology.isoGroupHomology (R := k)
      (G := (G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup) i n hmn).inv.naturality
      (Rep.subtype (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup))
        (SUdown h (F.sub U)) (SUdown_invariant h (F.sub U) (F.sub_le_comap U)))
    simp only [groupHomology.functor_map] at hnat
    first
      | exact hnat
      | exact hnat.symm
  -- Push the two `Θⁱ.map (subtype)` factors across the presentation isos
  -- (`natI`, `natS`), then close with the homology-level layer naturality.
  simp only [Category.assoc]
  rw [reassoc_of% natI, natS,
      reassoc_of% (inclusion_deflationHomology_naturality_neg F h n)]
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Transport half of the degree `i ≤ -2` comparison square**
(`\label{cf:flexibility}`): naturality of the third-isomorphism transport iso
`tateCohomologyIsoOfCompatiblePair e (·)` (group relabeling
`e = (QuotientGroup.quotientQuotientEquivQuotient V U h).symm`) in its coefficient argument,
  with respect to the
subrepresentation inclusion `subrepUD ⊆ (A^V)^{U/V}` on the source and
`A(U) ⊆ A^U` on the target.

This is a direct instance of the coefficient-module naturality
`Foundations.tateCohomologyIsoOfCompatiblePair_naturality`: the compatibility
square of `Rep` morphisms
`(res e).map subtype ≫ infTransCoeffIso.hom = restrictedInfTransCoeffIso.hom ≫ (A(U) ⊆ A^U)`
holds because both coefficient isos are the identity on underlying `A`-vectors
(`restrictedInfTransCoeffLinearEquiv_coe` / `infTransCoeffLinearEquiv`) and both
vertical maps are subtype inclusions.  Consumed by `class-formations-5-1-1-2-3`
(assembly) as the right square of the `i ≤ -2` comparison rectangle. -/
-- blueprint.tex cf:flexibility (transport-iso naturality vs A ⊆ A^U, i ≤ -2)
theorem inclusion_transport_naturality_neg (F : FlexibleFamily A)
    {V U : OpenNormalSubgroup G} (h : V ≤ U)
    [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] (i : ℤ) :
    (tateCohomologyFunctor i).map
        (Rep.subtype (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup))
          (SUdown h (F.sub U)) (SUdown_invariant h (F.sub U) (F.sub_le_comap U)))
      ≫ (CFT.Foundations.tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm
            (infTransCoeffIso A V.toSubgroup U.toSubgroup h) i).hom
      = (restrictedInfTransTateIso h (F.sub U) (F.sub_le_comap U) i).hom
        ≫ (tateCohomologyFunctor i).map (F.inclusion U) := by
  -- The compatibility square of `Rep k (G/U)` morphisms underlying the naturality.
  have hcomp :
      (Rep.resFunctor
        (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
          h).symm.toMonoidHom).map
          (Rep.subtype (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
              (quotOfQuot V.toSubgroup U.toSubgroup))
            (SUdown h (F.sub U)) (SUdown_invariant h (F.sub U) (F.sub_le_comap U)))
        ≫ (infTransCoeffIso A V.toSubgroup U.toSubgroup h).hom
      = (restrictedInfTransCoeffIso h (F.sub U) (F.sub_le_comap U)).hom
        ≫ F.inclusion U := by
    ext v
    -- Both routes send `v` to `infTransCoeffLinearEquiv (v.val)` in `A^U`
    -- (as underlying `A`-vectors, via `restrictedInfTransCoeffLinearEquiv_coe`).
    exact (congrArg (Subtype.val)
      (restrictedInfTransCoeffLinearEquiv_coe h (F.sub U) v)).symm
  -- Feed the square through coefficient-module naturality of the transport iso.
  rw [restrictedInfTransTateIso]
  exact CFT.Foundations.tateCohomologyIsoOfCompatiblePair_naturality
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm
    (restrictedInfTransCoeffIso h (F.sub U) (F.sub_le_comap U))
    (infTransCoeffIso A V.toSubgroup U.toSubgroup h)
    (Rep.subtype (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup))
      (SUdown h (F.sub U)) (SUdown_invariant h (F.sub U) (F.sub_le_comap U)))
    (F.inclusion U) hcomp i

omit [TotallyDisconnectedSpace G] in
/-- **Naturality of the layerwise inclusion vs. the two deflation transitions,
degree `i ≤ -2` clause** (`\label{cf:flexibility}`): the `i ≤ -2` clause of the
comparison square, matching `restrictedDeflationTransition_neg` /
`restrictedDeflationTateNeg` and the `i ≤ -2` clause of `tateProfiniteTransition`.

Proof deferred to `class-formations-5-1-1-2` (naturality of the negative-degree
homology presentation `tateNegIsoHomology` w.r.t. the subrepresentation
inclusion). -/
-- blueprint.tex cf:flexibility (naturality of the A(U) ⊆ A^U comparison, degree ≤ -2)
theorem inclusion_naturality_neg (F : FlexibleFamily A) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) (i : ℤ) (hi2 : i ≤ -2) :
    (tateCohomologyFunctor i).map (F.inclusion V)
        ≫ tateProfiniteTransition A
            (show (V : Subgroup G) ≤ (U : Subgroup G) from h) i (by omega)
      = F.transition h i (by omega)
          ≫ (tateCohomologyFunctor i).map (F.inclusion U) := by
  -- blueprint.tex cf:flexibility (naturality of the A(U) ⊆ A^U comparison, degree ≤ -2)
  -- `n = (-i-1).toNat`, `hmn : i = -(n+1)`, `[NeZero n]` matching
  -- `restrictedDeflationTateNeg`.
  have hcast : ((-i - 1).toNat : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
  have hmn : i = -(((-i - 1).toNat : ℕ) + 1) := by push_cast [hcast]; omega
  have : NeZero ((-i - 1).toNat) := ⟨by omega⟩
  -- Unfold `tateProfiniteTransition` to `deflation ≫ transport` (spelled to match
  -- the transport bridge `inclusion_transport_naturality_neg`).
  have hprof : tateProfiniteTransition A
        (show (V : Subgroup G) ≤ (U : Subgroup G) from h) i (by omega)
      = deflation (Rep.quotientToInvariants A V.toSubgroup) (quotOfQuot V.toSubgroup U.toSubgroup) i
        (by omega)
          ≫ (CFT.Foundations.tateCohomologyIsoOfCompatiblePair
              (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm
              (infTransCoeffIso A V.toSubgroup U.toSubgroup h) i).hom := rfl
  -- Definitional unfolding of `restrictedDeflationTateNeg` into the two-step
  -- `layer ≫ transport` composite (both sides `subrepresentation`-typed).
  have hnegdef : restrictedDeflationTateNeg h (F.sub V) (F.sub U)
          (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h) i (by omega)
      = restrictedDeflationTateNegLayer h (F.sub V) (F.sub U)
            (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h) i ((-i - 1).toNat) hmn
        ≫ (restrictedInfTransTateIso h (F.sub U) (F.sub_le_comap U) i).hom := rfl
  -- Unfold `tateProfiniteTransition`, then restate `F.transition` as the generic
  -- `restrictedDeflationTransition` (definitionally), keeping every object in the
  -- expanded `subrepresentation` form so no `residualRep`-folding survives into
  -- the `≫`-typechecks.
  rw [hprof]
  change (tateCohomologyFunctor i).map (F.inclusion V)
        ≫ (deflation (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup) i (by omega)
          ≫ (CFT.Foundations.tateCohomologyIsoOfCompatiblePair
              (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm
              (infTransCoeffIso A V.toSubgroup U.toSubgroup h) i).hom)
      = restrictedDeflationTransition h (F.sub V) (F.sub U)
            (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h) i (by omega)
          ≫ (tateCohomologyFunctor i).map (F.inclusion U)
  rw [restrictedDeflationTransition_neg h (F.sub V) (F.sub U)
      (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h) i (by omega) (by omega), hnegdef]
  -- Paste the layer square (left) and the transport square (right).  The
  -- `map(subtype) ≫ transport` junction unifies `(tateCohomologyFunctor).obj` with
  -- the bare `tateCohomology` only at default transparency, so the two
  -- reassociations are done in term mode (`Category.assoc _ _ _`) and the
  -- transport square is pasted via `congrArg` rather than `rw`.
  rw [reassoc_of% (inclusion_deflationLayer_naturality_neg F h i ((-i - 1).toNat) hmn)]
  calc (restrictedDeflationTateNegLayer h (F.sub V) (F.sub U)
            (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h) i ((-i - 1).toNat) hmn
          ≫ (tateCohomologyFunctor i).map
              (Rep.subtype (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
                  (quotOfQuot V.toSubgroup U.toSubgroup))
                (SUdown h (F.sub U)) (SUdown_invariant h (F.sub U) (F.sub_le_comap U))))
          ≫ (CFT.Foundations.tateCohomologyIsoOfCompatiblePair
              (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm
              (infTransCoeffIso A V.toSubgroup U.toSubgroup h) i).hom
        = restrictedDeflationTateNegLayer h (F.sub V) (F.sub U)
            (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h) i ((-i - 1).toNat) hmn
          ≫ ((tateCohomologyFunctor i).map
              (Rep.subtype (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
                  (quotOfQuot V.toSubgroup U.toSubgroup))
                (SUdown h (F.sub U)) (SUdown_invariant h (F.sub U) (F.sub_le_comap U)))
            ≫ (CFT.Foundations.tateCohomologyIsoOfCompatiblePair
                (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm
                (infTransCoeffIso A V.toSubgroup U.toSubgroup h) i).hom) :=
          Category.assoc _ _ _
    _ = restrictedDeflationTateNegLayer h (F.sub V) (F.sub U)
            (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h) i ((-i - 1).toNat) hmn
          ≫ ((restrictedInfTransTateIso h (F.sub U) (F.sub_le_comap U) i).hom
            ≫ (tateCohomologyFunctor i).map (F.inclusion U)) :=
          congrArg (fun m => restrictedDeflationTateNegLayer h (F.sub V) (F.sub U)
              (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h) i ((-i - 1).toNat) hmn ≫ m)
            (inclusion_transport_naturality_neg F h i)
    _ = (restrictedDeflationTateNegLayer h (F.sub V) (F.sub U)
            (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h) i ((-i - 1).toNat) hmn
          ≫ (restrictedInfTransTateIso h (F.sub U) (F.sub_le_comap U) i).hom)
          ≫ (tateCohomologyFunctor i).map (F.inclusion U) :=
          (Category.assoc _ _ _).symm

omit [TotallyDisconnectedSpace G] in
/-- **Naturality of the layerwise inclusion vs. the two deflation transitions**
(`\label{cf:flexibility}`), assembled from the two degree clauses
`inclusion_naturality_negOne` (`i = -1`) and `inclusion_naturality_neg`
(`i ≤ -2`) by the same `i ≤ -1` case split used to define `F.transition`. -/
-- blueprint.tex cf:flexibility (naturality of the A(U) ⊆ A^U comparison)
theorem inclusion_naturality (F : FlexibleFamily A) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) (i : ℤ) (hi : i ≤ -1) :
    (tateCohomologyFunctor i).map (F.inclusion V)
        ≫ tateProfiniteTransition A
            (show (V : Subgroup G) ≤ (U : Subgroup G) from h) i (by omega)
      = F.transition h i hi
          ≫ (tateCohomologyFunctor i).map (F.inclusion U) := by
  by_cases h1 : i = -1
  · subst h1
    exact F.inclusion_naturality_negOne h
  · exact F.inclusion_naturality_neg h i (by omega)

/-- **The comparison cone** over the profinite Tate inverse system with vertex the
flexibility limit: its `U`-leg is the flexibility projection composed with the
layerwise inclusion `A(U) ⊆ A^U`.  The cone condition is
`flexibilityLimitπ_comp_transition` fed through `inclusion_naturality`. -/
-- blueprint.tex cf:flexibility (comparison cone A(·) ⊆ A^·)
noncomputable def flexibilityComparisonCone (F : FlexibleFamily A) (i : ℤ) (hi : i ≤ -1) :
    Cone (tateProfiniteDiagram A i (by omega : i ≤ 0)) where
  pt := F.flexibilityLimit i hi
  π :=
    { app := fun U =>
        F.flexibilityLimitπ i hi U
          ≫ (tateCohomologyFunctor i).map (F.inclusion U)
      naturality := fun {V U} f => by
        have h : V ≤ U := leOfHom f
        change (𝟙 (F.flexibilityLimit i hi)) ≫
            (F.flexibilityLimitπ i hi U
              ≫ (tateCohomologyFunctor i).map (F.inclusion U))
          = (F.flexibilityLimitπ i hi V
              ≫ (tateCohomologyFunctor i).map (F.inclusion V))
            ≫ tateProfiniteTransition A
                (show (V : Subgroup G) ≤ (U : Subgroup G) from h) i (by omega)
        rw [Category.id_comp, Category.assoc, F.inclusion_naturality h i hi,
          ← Category.assoc, F.flexibilityLimitπ_comp_transition i hi h] }

attribute [implicit_reducible] flexibilityComparisonCone

/-- **The flexibility comparison morphism** `\label{cf:flexibility}`: the map
`flexibilityLimit i hi ⟶ tateProfinite A i` (`i ≤ -1`) induced on the Tate limits
by the layerwise inclusion `A(U) ⊆ A^U`, via `limit.lift` into
`tateProfinite A i = limit (tateProfiniteDiagram A i)` (`tateProfinite_of_nonpos`). -/
-- blueprint.tex cf:flexibility (comparison map A(U) ⊆ A^U on the Tate limits)
noncomputable def flexibilityComparison (F : FlexibleFamily A) (i : ℤ) (hi : i ≤ -1) :
    F.flexibilityLimit i hi ⟶ tateProfinite A i :=
  limit.lift (tateProfiniteDiagram A i (by omega)) (F.flexibilityComparisonCone i hi)
    ≫ eqToHom (tateProfinite_of_nonpos A i (by omega)).symm

attribute [implicit_reducible] flexibilityComparison

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Cone-leg identity** for the flexibility comparison
(`\label{cf:flexibility}`): projecting the flexibility limit to the `U`-layer and
including `A(U) ⊆ A^U` equals applying the comparison and then projecting the Tate
limit.  Consumed by the flexibility iso proofs. -/
-- blueprint.tex cf:flexibility (comparison cone-leg identity)
theorem flexibilityLimitπ_comp_inclusion (F : FlexibleFamily A) (i : ℤ) (hi : i ≤ -1)
    (U : OpenNormalSubgroup G) :
    F.flexibilityLimitπ i hi U
        ≫ (tateCohomologyFunctor i).map (F.inclusion U)
      = F.flexibilityComparison i hi ≫ tateProfiniteπ A i (by omega) U := by
  simp only [flexibilityComparison, tateProfiniteπ]
  rw [Category.assoc,
    ← Category.assoc (eqToHom (tateProfinite_of_nonpos A i (by omega)).symm),
    eqToHom_trans, eqToHom_refl, Category.id_comp]
  exact (limit.lift_π (F.flexibilityComparisonCone i hi) U).symm

/- **Flexibility comparison is an isomorphism in degree `i = -1`**
(`\label{cf:flexibility}`, blueprint.tex ~7378–7415).  In degree `-1`,
`Θ⁻¹(G,A) = n_G A / I_G A` with `n_G A = varprojlim_U (normKer over A^U)` and
`I_G A = varprojlim_U (augSub over A^U)`.  The comparison from the `A(U)`-limit
is an isomorphism because (a) any inverse-limit norm-kernel thread already lands
in `N_U A ⊆ A(U)`, and (b) the augmentation `A(U)`-limit surjects onto the
`A^U`-limit by the nonempty-compact cofiltered-limit product-space argument.

Proof deferred to `class-formations-5-3-3` (assembly of the two halves
`class-formations-5-3-1` (norm-kernel identification) and
`class-formations-5-3-2` (augmentation surjectivity)).

The `IsLevelCompact A` hypothesis was ADDED (run of `class-formations-5-3-3`) to
restore faithfulness to the blueprint: the flexibility lemma (`cf:flexibility`,
blueprint.tex ~7353) explicitly assumes `A` is level-compact, and the
augmentation (denominator) half of the `i = -1` argument
(`FlexibilityAugSurj.augLimit_le_augLimitSub`, `class-formations-5-3-2`) is the
compact cofiltered-limit product-space argument, impossible without
level-compactness.  The original scaffold omitted `hlc`, matching neither the
blueprint nor the sibling `flexibilityComparison_isIso_le_negTwo` (which carries
`hlc`); the sole consumer `CFT.ClassFormations.flexibility` already has `hlc` in
scope, so this is transparent downstream. -/
-- blueprint.tex cf:flexibility (norm kernels + augmentation, i = -1)
-- blueprint.tex cf:flexibility (level-compact hypothesis, i = -1)
-- The proof of `flexibilityComparison_isIso_negOne` (task
-- `class-formations-5-3-3-2`) lives in
-- `CFT.ClassFormations.FlexibilityNegOneCompatSquare` (as
-- `FlexibleFamily.flexibilityComparison_isIso_negOne`, same statement and
-- hypotheses): it consumes the degree-`(-1)` presentation bridge
-- (`flexibilityComparison_negOne_compatSquare`), which is defined downstream of
-- this file because it depends on `flexibilityComparison` itself.  It cannot be
-- stated here without an import cycle.  Its sole consumer, `TateLES`, imports
-- that module directly.

/- **Surjectivity (epi) of the flexibility comparison for `i ≤ -2`**
(`\label{cf:flexibility}`, blueprint.tex ~7360–7378): the genuine
`varprojlim`-exactness content.  Like the degree-`(-1)` iso
(`flexibilityComparison_isIso_negOne`, relocated to
`FlexibilityNegOneCompatSquare`), the *proof* cannot live here: it consumes the
compact fibre-Kőnig section extractor `flexEpiFibreSectionsFree`
(`FlexibilityEpiFibreSystem`), which is defined far downstream of this file
(through `FlexibilityLayerCompact` / `FlexibilityNormImage`), so referencing it
here would create an import cycle.  The theorem
`FlexibleFamily.flexibilityComparison_epi_le_negTwo` (same statement, same
hypotheses) is therefore declared in `FlexibilityEpiFibreSystem`, together with
its consumers `exists_flexibilityComparison_section` and
`flexibilityComparison_isIso_le_negTwo` (relocated from `FlexibilityNormImage`);
the sole downstream user `TateLES` imports that module directly. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)

end FlexibleFamily

end FlexibleTransition

/-!
## The general δ-vs-`restrictedDeflationTransition` naturality square

This section states the reusable analogue of
`CFT.ProfiniteCohomology.TateδDeflationSquare` /
`CFT.ProfiniteCohomology.tateδ_comp_deflation`
(`CFT/ProfiniteCohomology/Deflation.lean` ~5203 / ~5460) for the *restricted*
(modified) deflation transition `restrictedDeflationTransition`: the finite-layer
Tate connecting map `TateCohomology.δ` commutes with
`restrictedDeflationTransition` on both boundary terms of a short-exact sequence
of *compatible restricted (submodule) layers*, degree-generic in `n, n+1 ≤ -1`.

Unlike the whole-layer version — where the change-of-group `deflation` is a
genuine natural transformation, so no extra compatibility hypothesis is needed —
here the source SES lives over `G/V` and the target SES over `G/U`, and the two
are independent data unless we record that they form a *morphism of short exact
sequences over the quotient map* `G/V → G/U`.  We package that data in
`CompatibleRestrictedSES`: three invariant submodules on each layer with the
exact `hcompat` hypotheses `restrictedDeflationTransition` requires, the two short
exact sequences of the corresponding `Rep.subrepresentation`s, and the two
naturality squares saying the SES maps commute with the restricted norm
transitions `restrictedNormTransition` (the module-level legs behind
`restrictedDeflationTransition`).

The clause proofs (`n = -2`, `n ≤ -3`) are deferred to the children of
`class-formations-2-1-3-1-2-2-1-2-1-3-1`.
-/

section RestrictedTateδSquare

open CategoryTheory Representation

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-- **A compatible short exact sequence of restricted (submodule) layers** for
`V ≤ U` open normal.  This is the faithful data of a *morphism of short exact
sequences over the quotient map* `G/V → G/U`, threaded through invariant
submodules of the fixed layers, packaged so that `restrictedDeflationTransition`
applies verbatim on each of the three positions.

For each position `m ∈ {1,2,3}` it records an invariant submodule `SV m ⊆ A^V`
and `SU m ⊆ A^U` with the norm-transition compatibility
`(SV m).map (layerNormTransition h) ≤ SU m` — exactly the hypotheses
`restrictedDeflationTransition` takes, with no strengthening.  The two short exact
sequences `T_V`, `T_U` are built from the corresponding
`Rep.subrepresentation`s, and the two naturality squares (`natf`, `natg`) say the
SES maps commute with the restricted norm transitions `restrictedNormTransition`,
i.e. the SES maps and the vertical deflation legs form a morphism of short
complexes over the quotient group map. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (compatible SES of restricted layers; morphism of SES over G/V → G/U)
structure CompatibleRestrictedSES {V U : OpenNormalSubgroup G} (h : V ≤ U)
    [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] where
  /-- The invariant submodule of `A^V` at position `m`. -/
  SV₁ : Submodule k (Rep.quotientToInvariants A V.toSubgroup)
  SV₂ : Submodule k (Rep.quotientToInvariants A V.toSubgroup)
  SV₃ : Submodule k (Rep.quotientToInvariants A V.toSubgroup)
  /-- The invariant submodule of `A^U` at position `m`. -/
  SU₁ : Submodule k (Rep.quotientToInvariants A U.toSubgroup)
  SU₂ : Submodule k (Rep.quotientToInvariants A U.toSubgroup)
  SU₃ : Submodule k (Rep.quotientToInvariants A U.toSubgroup)
  hV₁ : ∀ g, SV₁ ≤ SV₁.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g)
  hV₂ : ∀ g, SV₂ ≤ SV₂.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g)
  hV₃ : ∀ g, SV₃ ≤ SV₃.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g)
  hU₁ : ∀ g, SU₁ ≤ SU₁.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g)
  hU₂ : ∀ g, SU₂ ≤ SU₂.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g)
  hU₃ : ∀ g, SU₃ ≤ SU₃.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g)
  hcompat₁ : SV₁.map (layerNormTransition (A := A) h) ≤ SU₁
  hcompat₂ : SV₂.map (layerNormTransition (A := A) h) ≤ SU₂
  hcompat₃ : SV₃.map (layerNormTransition (A := A) h) ≤ SU₃
  /-- The `G/V`-layer SES maps between the restricted subrepresentations. -/
  fV : Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV₁ hV₁ ⟶
    Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV₂ hV₂
  gV : Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV₂ hV₂ ⟶
    Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV₃ hV₃
  zeroV : fV ≫ gV = 0
  shortExactV : (ShortComplex.mk fV gV zeroV).ShortExact
  /-- **Short-exactness of the source SES after `Q`-invariants**
  (`Q := quotOfQuot V U = U/V`).  This is *genuine data*, not derivable from
  `shortExactV`: `Rep.quotientToInvariantsFunctor Q` is only LEFT exact over a
  general `CommRing`, so mono/exactness of the `Q`-invariants sequence are formal
  but right-exactness (surjectivity of `(gV)^Q`) is an `H¹(Q, subrep_V₁)`-type
  obstruction.  In the intended class-formation application the source layers are
  cohomologically trivial for the finite subquotient `Q` (the class-formation
  axioms force `H¹(Q, ·) = 0`), so the `Q`-invariants sequence *is* short exact;
  we record that as an explicit datum here — exactly as `shortExactV` records the
  short-exactness of the un-`Q`-invarianted sequence — rather than deriving it,
  and rather than strengthening any downstream statement silently. -/
  shortExactVQ : ((ShortComplex.mk fV gV zeroV).map
      (Rep.quotientToInvariantsFunctor (k := k)
        (quotOfQuot V.toSubgroup U.toSubgroup))).ShortExact
  /-- The `G/U`-layer SES maps between the restricted subrepresentations. -/
  fU : Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU₁ hU₁ ⟶
    Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU₂ hU₂
  gU : Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU₂ hU₂ ⟶
    Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU₃ hU₃
  zeroU : fU ≫ gU = 0
  shortExactU : (ShortComplex.mk fU gU zeroU).ShortExact
  /-- Naturality of `fV`/`fU` w.r.t. the restricted norm transitions on positions
  1 and 2: the morphism of SES commutes with the vertical deflation legs. -/
  natf : (restrictedNormTransition h SV₂ SU₂ hV₂ hU₂ hcompat₂).comp fV.hom.toLinearMap
    = fU.hom.toLinearMap.comp (restrictedNormTransition h SV₁ SU₁ hV₁ hU₁ hcompat₁)
  /-- Naturality of `gV`/`gU` w.r.t. the restricted norm transitions on positions
  2 and 3. -/
  natg : (restrictedNormTransition h SV₃ SU₃ hV₃ hU₃ hcompat₃).comp gV.hom.toLinearMap
    = gU.hom.toLinearMap.comp (restrictedNormTransition h SV₂ SU₂ hV₂ hU₂ hcompat₂)

variable {V U : OpenNormalSubgroup G} (h : V ≤ U)
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]

/-- **The restricted-δ deflation naturality square** (analogue of
`CFT.ProfiniteCohomology.TateδDeflationSquare`): the shared LHS = RHS equation
asserting that the Tate connecting map `TateCohomology.δ` commutes with the
restricted (modified) deflation transition `restrictedDeflationTransition` on both
the sub-object (position 1, at degree `n+1`) and the quotient (position 3, at
degree `n`) of the compatible SES `D`, degree-generic in `n, n+1 ≤ -1`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (δ commutes with restrictedDeflationTransition; n, n+1 ≤ -1)
def RestrictedTateδDeflationSquare (D : CompatibleRestrictedSES (A := A) h)
    (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1) : Prop :=
  TateCohomology.δ D.shortExactV n
      ≫ restrictedDeflationTransition h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ (n + 1) hn1
    = restrictedDeflationTransition h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ n hn
      ≫ TateCohomology.δ D.shortExactU n

attribute [implicit_reducible] RestrictedTateδDeflationSquare

/-! The general law `restrictedTateδ_comp_deflationTransition` is stated and
proved *after* the `CompatibleRestrictedSES` namespace below.  Its `n ≤ -3`
clause consumes the homology core `δ_comp_restrictedDeflationHomologyLE` and the
transport δ-naturality `restrictedInfTransTateIso_δ_naturality` defined there;
its `n = -2` boundary clause consumes `restrictedTateδ_deflationCore_negTwo`. -/

/-! ### The intermediate `subrepUD` short exact sequence over `(G/V)/Q`

For the `n ≤ -3` assembly of `RestrictedTateδDeflationSquare` we transport
`TateCohomology.δ` across the restricted third-isomorphism transport iso
`restrictedInfTransTateIso` via
`CFT.Foundations.tateCohomologyIsoOfCompatiblePair_δ_naturality`.  That lemma
consumes, for the compatible pair `e := (QuotientGroup.quotientQuotientEquivQuotient V U h).symm :
G/U ≃* (G/V)/Q`
and the coefficient isos `φ_m := restrictedInfTransCoeffIso h D.SU_m D.hU_m`, an
intermediate short exact sequence `S₂` over `(G/V)/Q` whose objects are the
`subrepUD h D.SU_m D.hU_m`, intertwined with `D.shortExactU` over `G/U`.

We build `S₂` by transporting `D.fU`/`D.gU` backwards through the coefficient
isos: `S₂.f := liftHomOfSurj e.toMonoidHom (…) (φ₁ ≫ D.fU ≫ φ₂⁻¹)` etc., so that
`res e` of it is `φ₁ ≫ D.fU ≫ φ₂⁻¹` *by construction* (`Rep.liftHomOfSurj`,
`Rep.full_res` for the surjection `e`).  Short-exactness is transported from
`D.shortExactU` along the `ShortComplex` iso induced by the `φ_m`, using that
`Rep.resFunctor e` is faithful and exact. -/

namespace CompatibleRestrictedSES

variable {V U : OpenNormalSubgroup G} {h : V ≤ U}
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]

/-- The transported sub-object map `subrepUD₁ ⟶ subrepUD₂` over `(G/V)/Q`,
obtained from `D.fU` by conjugating with the restricted third-isomorphism
coefficient isos and lifting through the surjection
`e = (QuotientGroup.quotientQuotientEquivQuotient V U h).symm` (`Rep.liftHomOfSurj`),
  so that `res e` of it is
`φ₁ ≫ D.fU ≫ φ₂⁻¹` by construction. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (SES over (G/V)/Q intertwined with shortExactU)
noncomputable def subrepUDf (D : CompatibleRestrictedSES (A := A) h) :
    subrepUD h D.SU₁ D.hU₁ ⟶ subrepUD h D.SU₂ D.hU₂ :=
  Rep.liftHomOfSurj
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm.toMonoidHom
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm.surjective
    ((restrictedInfTransCoeffIso h D.SU₁ D.hU₁).hom ≫ D.fU
      ≫ (restrictedInfTransCoeffIso h D.SU₂ D.hU₂).inv)

attribute [implicit_reducible] subrepUDf

/-- The transported quotient map `subrepUD₂ ⟶ subrepUD₃` over `(G/V)/Q`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
noncomputable def subrepUDg (D : CompatibleRestrictedSES (A := A) h) :
    subrepUD h D.SU₂ D.hU₂ ⟶ subrepUD h D.SU₃ D.hU₃ :=
  Rep.liftHomOfSurj
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm.toMonoidHom
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm.surjective
    ((restrictedInfTransCoeffIso h D.SU₂ D.hU₂).hom ≫ D.gU
      ≫ (restrictedInfTransCoeffIso h D.SU₃ D.hU₃).inv)

attribute [implicit_reducible] subrepUDg

set_option backward.isDefEq.respectTransparency.types false in
/-- `res e` of the transported map `subrepUDf` is `φ₁ ≫ D.fU ≫ φ₂⁻¹` (the lift is
recovered by `res e`, since `e` is surjective; `Rep.liftHomOfSurj_toLinearMap`). -/
lemma subrepUDf_resFunctor_map (D : CompatibleRestrictedSES (A := A) h) :
    (Rep.resFunctor
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
        h).symm.toMonoidHom).map
        D.subrepUDf
      = (restrictedInfTransCoeffIso h D.SU₁ D.hU₁).hom ≫ D.fU
        ≫ (restrictedInfTransCoeffIso h D.SU₂ D.hU₂).inv := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  rw [Rep.resMap_hom_toLinearMap]
  simp only [subrepUDf, Rep.liftHomOfSurj_toLinearMap]

set_option backward.isDefEq.respectTransparency.types false in
/-- `res e` of the transported map `subrepUDg` is `φ₂ ≫ D.gU ≫ φ₃⁻¹`. -/
lemma subrepUDg_resFunctor_map (D : CompatibleRestrictedSES (A := A) h) :
    (Rep.resFunctor
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
        h).symm.toMonoidHom).map
        D.subrepUDg
      = (restrictedInfTransCoeffIso h D.SU₂ D.hU₂).hom ≫ D.gU
        ≫ (restrictedInfTransCoeffIso h D.SU₃ D.hU₃).inv := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  rw [Rep.resMap_hom_toLinearMap]
  simp only [subrepUDg, Rep.liftHomOfSurj_toLinearMap]

/-- **Intertwining of `subrepUDf` with `D.fU`** (`h₁₂` for
`tateCohomologyIsoOfCompatiblePair_δ_naturality`): the transported map, restricted
along `e = (QuotientGroup.quotientQuotientEquivQuotient V U h).symm`,
  commutes with the coefficient isos and
`D.fU`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
theorem restrictedInfTransCoeffIso_intertwines_fU (D : CompatibleRestrictedSES (A := A) h) :
    (Rep.resFunctor
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
        h).symm.toMonoidHom).map
          D.subrepUDf
        ≫ (restrictedInfTransCoeffIso h D.SU₂ D.hU₂).hom
      = (restrictedInfTransCoeffIso h D.SU₁ D.hU₁).hom ≫ D.fU := by
  rw [D.subrepUDf_resFunctor_map, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- **Intertwining of `subrepUDg` with `D.gU`** (`h₂₃` for
`tateCohomologyIsoOfCompatiblePair_δ_naturality`). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
theorem restrictedInfTransCoeffIso_intertwines_gU (D : CompatibleRestrictedSES (A := A) h) :
    (Rep.resFunctor
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
        h).symm.toMonoidHom).map
          D.subrepUDg
        ≫ (restrictedInfTransCoeffIso h D.SU₃ D.hU₃).hom
      = (restrictedInfTransCoeffIso h D.SU₂ D.hU₂).hom ≫ D.gU := by
  rw [D.subrepUDg_resFunctor_map, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The transported maps form a complex: `subrepUDf ≫ subrepUDg = 0` (transported
from `D.zeroU` through the faithful, additive functor `res e`). -/
lemma subrepUDf_comp_subrepUDg (D : CompatibleRestrictedSES (A := A) h) :
    D.subrepUDf ≫ D.subrepUDg = 0 := by
  apply (Rep.resFunctor
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
      h).symm.toMonoidHom).map_injective
  rw [Functor.map_comp, Functor.map_zero, D.subrepUDf_resFunctor_map,
    D.subrepUDg_resFunctor_map]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  slice_lhs 2 3 => rw [D.zeroU]
  rw [Limits.zero_comp, Limits.comp_zero]

/-- **The intermediate `subrepUD` short complex over `(G/V)/Q`** whose objects are
`subrepUD h D.SU_m D.hU_m` and whose maps are the coeff-iso transports of
`D.fU`/`D.gU`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
noncomputable def subrepUDShortComplex (D : CompatibleRestrictedSES (A := A) h) :
    ShortComplex (Rep k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)) :=
  ShortComplex.mk D.subrepUDf D.subrepUDg D.subrepUDf_comp_subrepUDg

attribute [implicit_reducible] subrepUDShortComplex

/-- **The intermediate `subrepUD` sequence over `(G/V)/Q` is short exact.**
Transported from `D.shortExactU` along the `ShortComplex` iso induced by the
coefficient isos `φ_m`, using that `Rep.resFunctor e` is faithful and exact (it is
both a left and a right adjoint), hence preserves and reflects short exactness. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
theorem subrepUDShortComplex_shortExact (D : CompatibleRestrictedSES (A := A) h) :
    (D.subrepUDShortComplex).ShortExact := by
  set F := Rep.resFunctor (k := k)
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm.toMonoidHom
    with hF
  have Θ : (D.subrepUDShortComplex).map F ≅ ShortComplex.mk D.fU D.gU D.zeroU :=
    ShortComplex.isoMk
      (restrictedInfTransCoeffIso h D.SU₁ D.hU₁)
      (restrictedInfTransCoeffIso h D.SU₂ D.hU₂)
      (restrictedInfTransCoeffIso h D.SU₃ D.hU₃)
      (by
        change (restrictedInfTransCoeffIso h D.SU₁ D.hU₁).hom ≫ D.fU
          = F.map D.subrepUDf ≫ (restrictedInfTransCoeffIso h D.SU₂ D.hU₂).hom
        exact (D.restrictedInfTransCoeffIso_intertwines_fU).symm)
      (by
        change (restrictedInfTransCoeffIso h D.SU₂ D.hU₂).hom ≫ D.gU
          = F.map D.subrepUDg ≫ (restrictedInfTransCoeffIso h D.SU₃ D.hU₃).hom
        exact (D.restrictedInfTransCoeffIso_intertwines_gU).symm)
  have hmapSE : ((D.subrepUDShortComplex).map F).ShortExact :=
    (ShortComplex.shortExact_iff_of_iso Θ).mpr D.shortExactU
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · exact (D.subrepUDShortComplex.exact_map_iff_of_faithful F).mp hmapSE.exact
  · have hmf : Mono (F.map (D.subrepUDShortComplex).f) := hmapSE.mono_f
    exact F.mono_of_mono_map hmf
  · have hef : Epi (F.map (D.subrepUDShortComplex).g) := hmapSE.epi_g
    exact F.epi_of_epi_map hef

/-! ### The δ-naturality core on restricted homology

The homology-level heart of the `n ≤ -3` assembly: the group-homology connecting
map `groupHomology.δ` commutes with the restricted layer deflation on homology
`restrictedDeflationHomologyLE`, from the `subrep_V` SES over `G/V` to the
`subrepUD` SES over `(G/V)/Q`.  This is the restricted (submodule) analogue of
`CFT.ProfiniteCohomology.groupHomology_δ_comp_deflationHomology`.

The route mirrors that lemma: fold each `restrictedDeflationHomologyLE` into a
single `groupHomology.map` along `f = (id).comp (mk' Q)` with coefficient family
`toCoinvariantsMkQ ≫ (resFunctor (mk' Q)).map restrictedCoeffNormLE`
(`restrictedDeflationHomologyLE_as_map`), then apply the `(φ, f)`-naturality of
the group-homology connecting map `groupHomology_map_δ_naturality`.  The two
coefficient-naturality inputs come from the bridge lemma
`restrictedDeflCoeffFamily_naturality` below, which translates `natf`/`natg`
(stated on `restrictedNormTransition`) into the `restrictedCoeffNormLE`-coefficient
naturality that `groupHomology_map_δ_naturality` consumes. -/

-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (bridge: natf/natg ⟹ naturality of the deflation coefficient family)
/-- **Bridge lemma: naturality of the restricted deflation coefficient family.**
For two positions `a, b` of restricted layers, given the SES maps `fV`
(over `G/V`), `fU` (over `G/U`) and the transported map `fUD` (over `(G/V)/Q`,
satisfying `res e (fUD) = φₐ ≫ fU ≫ φ_b⁻¹`), together with the norm-transition
naturality `hnat` (the `natf`/`natg` datum of `CompatibleRestrictedSES`), the
coefficient family `toCoinvariantsMkQ ≫ (resFunctor (mk' Q)).map restrictedCoeffNormLE`
commutes with `fV`, `fUD` along `f = (id).comp (mk' Q)`.

This is the exact `hf`/`hg` hypothesis that `groupHomology_map_δ_naturality`
consumes.  On underlying `A`-vectors both sides evaluate to
`N_{U/V}(fV x) = layerNormTransition h (fV x)`, using `natf`/`natg` to move the
norm through the SES map. -/
private lemma restrictedDeflCoeffFamily_naturality
    (SVa SVb : Submodule k (Rep.quotientToInvariants A V.toSubgroup))
    (SUa SUb : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hVa : ∀ g, SVa ≤ SVa.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g))
    (hVb : ∀ g, SVb ≤ SVb.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g))
    (hUa : ∀ g, SUa ≤ SUa.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
    (hUb : ∀ g, SUb ≤ SUb.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
    (hca : SVa.map (layerNormTransition (A := A) h) ≤ SUa)
    (hcb : SVb.map (layerNormTransition (A := A) h) ≤ SUb)
    (fV : Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SVa hVa ⟶
      Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SVb hVb)
    (fU : Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SUa hUa ⟶
      Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SUb hUb)
    (fUD : subrepUD h SUa hUa ⟶ subrepUD h SUb hUb)
    (hnat : (restrictedNormTransition h SVb SUb hVb hUb hcb).comp fV.hom.toLinearMap
      = fU.hom.toLinearMap.comp (restrictedNormTransition h SVa SUa hVa hUa hca))
    (hfUD : (Rep.resFunctor
          (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
            h).symm.toMonoidHom).map fUD
        = (restrictedInfTransCoeffIso h SUa hUa).hom ≫ fU
          ≫ (restrictedInfTransCoeffIso h SUb hUb).inv) :
    fV ≫ (Rep.toCoinvariantsMkQ
            (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SVb hVb)
            (quotOfQuot V.toSubgroup U.toSubgroup)
          ≫ (Rep.resFunctor
              (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))).map
              (restrictedCoeffNormLE h SVb SUb hVb hUb hcb))
      = (Rep.toCoinvariantsMkQ
            (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SVa hVa)
            (quotOfQuot V.toSubgroup U.toSubgroup)
          ≫ (Rep.resFunctor
              (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))).map
              (restrictedCoeffNormLE h SVa SUa hVa hUa hca))
        ≫ (Rep.resFunctor
            ((MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).comp
              (QuotientGroup.mk'
                (quotOfQuot V.toSubgroup U.toSubgroup)))).map fUD := by
  apply Rep.hom_ext
  ext x
  -- Rewrite both composites into clean `FunLike` form (defeq).
  change (restrictedCoeffNormLE h SVb SUb hVb hUb hcb).hom
        (Coinvariants.mk _ (fV.hom x))
      = fUD.hom ((restrictedCoeffNormLE h SVa SUa hVa hUa hca).hom
          (Coinvariants.mk _ x))
  -- Abbreviate the a-side deflation-norm image.
  set wa := (restrictedCoeffNormLE h SVa SUa hVa hUa hca).hom (Coinvariants.mk _ x)
    with hwa
  -- Rewrite `fUD` through its `res e` description `φₐ ≫ fU ≫ φ_b⁻¹`.
  have hUDlin : fUD.hom.toLinearMap
      = ((restrictedInfTransCoeffIso h SUa hUa).hom ≫ fU
          ≫ (restrictedInfTransCoeffIso h SUb hUb).inv).hom.toLinearMap := by
    have hc := congrArg (fun m => m.hom.toLinearMap) hfUD
    rwa [Rep.resMap_hom_toLinearMap] at hc
  have hUDx : fUD.hom wa
      = (restrictedInfTransCoeffIso h SUb hUb).inv.hom
          (fU.hom ((restrictedInfTransCoeffIso h SUa hUa).hom.hom wa)) := by
    have h2 := LinearMap.congr_fun hUDlin wa
    simp only [Rep.hom_comp_toLinearMap, LinearMap.comp_apply,
      Representation.IntertwiningMap.toLinearMap_apply] at h2
    exact h2
  rw [hUDx]
  -- The a-side norm image, seen through `φₐ`, is the restricted norm transition.
  have hφa : (restrictedInfTransCoeffIso h SUa hUa).hom.hom wa
      = restrictedNormTransition h SVa SUa hVa hUa hca x := by
    apply Subtype.ext
    apply Subtype.ext
    simp only [restrictedInfTransCoeffIso]
    change ((wa.val : Rep.quotientToInvariants A V.toSubgroup) : A)
      = ((layerNormTransition (A := A) h (x : Rep.quotientToInvariants A V.toSubgroup)
            : Rep.quotientToInvariants A U.toSubgroup) : A)
    have hwv : ((wa.val : Rep.quotientToInvariants A V.toSubgroup) : A)
        = ((normEndo (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup)
            (x : Rep.quotientToInvariants A V.toSubgroup) : Rep.quotientToInvariants A V.toSubgroup)
              : A) := by
      rw [hwa]
      exact congrArg (fun t : (Rep.quotientToInvariants A V.toSubgroup).V => (t : A))
        (restrictedCoeffNormLE_coe h SVa SUa hVa hUa hca x)
    rw [hwv, normEndo_quotOfQuot_coe]
  rw [hφa]
  -- Apply `hnat` to move the norm transition through `fU` / `fV`.
  have hnatx := LinearMap.congr_fun hnat x
  simp only [LinearMap.comp_apply,
    Representation.IntertwiningMap.toLinearMap_apply] at hnatx
  rw [← hnatx]
  -- Both sides are now the b-side norm image; compare on `A`-vectors.
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  -- The b-side value (LHS) is `N_{U/V}(fV x)` on `A`-vectors.
  have hLA : ((((restrictedCoeffNormLE h SVb SUb hVb hUb hcb).hom
            (Coinvariants.mk _ (fV.hom x))).val : Rep.quotientToInvariants A V.toSubgroup) : A)
      = ((layerNormTransition (A := A) h (fV.hom x : Rep.quotientToInvariants A V.toSubgroup)
            : Rep.quotientToInvariants A U.toSubgroup) : A) := by
    have h1 := congrArg (fun t : (Rep.quotientToInvariants A V.toSubgroup).V => (t : A))
      (restrictedCoeffNormLE_coe h SVb SUb hVb hUb hcb (fV.hom x))
    rw [h1, normEndo_quotOfQuot_coe]
  -- The `φ_b⁻¹` side value equals the restricted norm transition of `fV x` on
  -- `A`-vectors (since `φ_b⁻¹` is the identity on `A`-vectors).
  have hRA : ((((restrictedInfTransCoeffIso h SUb hUb).inv.hom
            (restrictedNormTransition h SVb SUb hVb hUb hcb (fV.hom x))).val
              : Rep.quotientToInvariants A V.toSubgroup) : A)
      = ((layerNormTransition (A := A) h (fV.hom x : Rep.quotientToInvariants A V.toSubgroup)
            : Rep.quotientToInvariants A U.toSubgroup) : A) := by
    -- `φ_b.hom` preserves the underlying `A`-vector (its linear map is
    -- `restrictedInfTransCoeffLinearEquiv`, identity on `A`-vectors).
    have hpres : ∀ w : (subrepUD h SUb hUb).V,
        (((restrictedInfTransCoeffIso h SUb hUb).hom.hom w : Rep.quotientToInvariants A
          U.toSubgroup) : A)
          = ((w.val : Rep.quotientToInvariants A V.toSubgroup) : A) := by
      intro w
      simp only [restrictedInfTransCoeffIso]
      rfl
    -- round trip `φ_b.hom (φ_b.inv z) = z`
    have hround : (restrictedInfTransCoeffIso h SUb hUb).hom.hom
          ((restrictedInfTransCoeffIso h SUb hUb).inv.hom
            (restrictedNormTransition h SVb SUb hVb hUb hcb (fV.hom x)))
        = restrictedNormTransition h SVb SUb hVb hUb hcb (fV.hom x) := by
      have h4 := congrArg (fun m => m
        (restrictedNormTransition h SVb SUb hVb hUb hcb (fV.hom x)))
        (restrictedInfTransCoeffIso h SUb hUb).inv_hom_id
      simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h4
    rw [← hpres ((restrictedInfTransCoeffIso h SUb hUb).inv.hom
      (restrictedNormTransition h SVb SUb hVb hUb hcb (fV.hom x))), hround,
      restrictedNormTransition_coe]
  rw [hLA, hRA]

/-! #### The deflation coefficient morphisms and δ-commutation

The change-of-group coefficient morphism landing `restrictedDeflationHomologyLE`
into the intermediate `subrepUD`-SES over `(G/V)/Q`, at each of the three
positions.  This is exactly the coefficient morphism folded into
`restrictedDeflationHomologyLE_as_map`
(`toCoinvariantsMkQ subrep_V Q ≫ (resFunctor (mk' Q)).map (restrictedCoeffNormLE …)`),
named here so the naturality squares and the δ-commutation lemma can reference it. -/

/-- Position-1 deflation coefficient morphism `subrep_V₁ ⟶ res (mk' Q) (subrepUD₁)`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
noncomputable def coeff₁ (D : CompatibleRestrictedSES (A := A) h) :
    Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₁ D.hV₁ ⟶
      Rep.res (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))
        (subrepUD h D.SU₁ D.hU₁) :=
  Rep.toCoinvariantsMkQ (Rep.subrepresentation
    (Rep.quotientToInvariants A V.toSubgroup) D.SV₁ D.hV₁)
      (quotOfQuot V.toSubgroup U.toSubgroup)
    ≫ (Rep.resFunctor (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))).map
        (restrictedCoeffNormLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁)

attribute [implicit_reducible] coeff₁

/-- Position-2 deflation coefficient morphism `subrep_V₂ ⟶ res (mk' Q) (subrepUD₂)`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
noncomputable def coeff₂ (D : CompatibleRestrictedSES (A := A) h) :
    Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₂ D.hV₂ ⟶
      Rep.res (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))
        (subrepUD h D.SU₂ D.hU₂) :=
  Rep.toCoinvariantsMkQ (Rep.subrepresentation
    (Rep.quotientToInvariants A V.toSubgroup) D.SV₂ D.hV₂)
      (quotOfQuot V.toSubgroup U.toSubgroup)
    ≫ (Rep.resFunctor (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))).map
        (restrictedCoeffNormLE h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂)

attribute [implicit_reducible] coeff₂

/-- Position-3 deflation coefficient morphism `subrep_V₃ ⟶ res (mk' Q) (subrepUD₃)`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
noncomputable def coeff₃ (D : CompatibleRestrictedSES (A := A) h) :
    Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃ ⟶
      Rep.res (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))
        (subrepUD h D.SU₃ D.hU₃) :=
  Rep.toCoinvariantsMkQ (Rep.subrepresentation
    (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃)
      (quotOfQuot V.toSubgroup U.toSubgroup)
    ≫ (Rep.resFunctor (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))).map
        (restrictedCoeffNormLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃)

attribute [implicit_reducible] coeff₃

/-- **Coefficient-naturality square `hf`** for `groupHomology_map_δ_naturality`:
the position-1/2 deflation coefficient morphisms commute with `D.fV` and the
transported `subrepUDf`, over the group homomorphism `(id).comp (mk' Q)`.  This
is the group-map version of `D.natf` (the module-level `restrictedNormTransition`
square), bridged to `restrictedCoeffNormLE`/`toCoinvariantsMkQ` via the `_coe`
lemmas. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
theorem coeff_naturality_f (D : CompatibleRestrictedSES (A := A) h) :
    D.fV ≫ D.coeff₂
      = D.coeff₁ ≫ (Rep.resFunctor
          ((MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).comp
            (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup)))).map D.subrepUDf := by
  unfold coeff₁ coeff₂
  exact restrictedDeflCoeffFamily_naturality D.SV₁ D.SV₂ D.SU₁ D.SU₂ D.hV₁ D.hV₂
    D.hU₁ D.hU₂ D.hcompat₁ D.hcompat₂ D.fV D.fU D.subrepUDf D.natf
    D.subrepUDf_resFunctor_map

/-- **Coefficient-naturality square `hg`** for `groupHomology_map_δ_naturality`:
the position-2/3 deflation coefficient morphisms commute with `D.gV` and the
transported `subrepUDg`.  The group-map version of `D.natg`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
theorem coeff_naturality_g (D : CompatibleRestrictedSES (A := A) h) :
    D.gV ≫ D.coeff₃
      = D.coeff₂ ≫ (Rep.resFunctor
          ((MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).comp
            (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup)))).map D.subrepUDg := by
  unfold coeff₂ coeff₃
  exact restrictedDeflCoeffFamily_naturality D.SV₂ D.SV₃ D.SU₂ D.SU₃ D.hV₂ D.hV₃
    D.hU₂ D.hU₃ D.hcompat₂ D.hcompat₃ D.gV D.gU D.subrepUDg D.natg
    D.subrepUDg_resFunctor_map

/-- **δ commutes with `restrictedDeflationHomologyLE`** over the intermediate
`subrepUD`-SES (the group-theoretic half of the restricted homology core,
`profinite-cohom:deflation` (i)).  For `n ≥ 1`, the group-homology connecting map
commutes with `restrictedDeflationHomologyLE`, where the target SES is the
intermediate `subrepUDShortComplex` over `(G/V)/Q`.

Route: rewrite both legs with `restrictedDeflationHomologyLE_as_map` (folding
coinflation and the restricted coefficient norm into a single change-of-group
`groupHomology.map` along `(id).comp (mk' Q)`), then apply the `(φ, f)`-naturality
of the group-homology connecting map (`groupHomology_map_δ_naturality`) with the
coefficient-naturality inputs `coeff_naturality_f`/`coeff_naturality_g`.  Mirror
of `CFT.ProfiniteCohomology.groupHomology_δ_comp_deflationHomology`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (δ commutes with restrictedDeflationHomologyLE; homology core)
theorem δ_comp_restrictedDeflationHomologyLE (D : CompatibleRestrictedSES (A := A) h)
    (n : ℕ) (hn : 1 ≤ n) :
    groupHomology.δ D.shortExactV n (n - 1) (by omega)
        ≫ restrictedDeflationHomologyLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ (n - 1)
      = restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ n
        ≫ groupHomology.δ D.subrepUDShortComplex_shortExact n (n - 1) (by omega) := by
  rw [restrictedDeflationHomologyLE_as_map, restrictedDeflationHomologyLE_as_map]
  exact groupHomology_map_δ_naturality
    ((MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).comp
      (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup)))
    D.shortExactV D.subrepUDShortComplex_shortExact
    D.coeff₁ D.coeff₂ D.coeff₃
    D.coeff_naturality_f D.coeff_naturality_g n (n - 1) (by omega)

/-- **δ-naturality of the restricted transport iso** (`\label{cf:flexibility}`,
`profinite-cohom:deflation` (i)): the Tate connecting map
`TateCohomology.δ` commutes with the restricted third-isomorphism transport
iso `restrictedInfTransTateIso`, identifying the `(G/V)/Q` picture (the
intermediate `subrepUD` SES `D.subrepUDShortComplex` and its `TateCohomology.δ`) with the
`G/U` picture (`D.shortExactU` and its `TateCohomology.δ`):

  `(restrictedInfTransTateIso … SU₃ i).hom ≫ TateCohomology.δ D.shortExactU i`
    `= TateCohomology.δ D.subrepUDShortComplex_shortExact i ≫ (restrictedInfTransTateIso … SU₁
      (i+1)).hom`.

This is the δ/homology-level analogue of the degree-generic transport naturality
`inclusion_transport_naturality_neg` (which handles the *coefficient-map* leg via
`tateCohomologyIsoOfCompatiblePair_naturality`).  Since `restrictedInfTransTateIso`
is definitionally `tateCohomologyIsoOfCompatiblePair` for the compatible pair
`e = (QuotientGroup.quotientQuotientEquivQuotient V U h).symm : G/U ≃*
  (G/V)/Q` and the coefficient isos
`restrictedInfTransCoeffIso h D.SU_m D.hU_m`, this is a direct instance of the
foundations δ-engine `CFT.Foundations.tateCohomologyIsoOfCompatiblePair_δ_naturality`,
with `S₁ = D.shortExactU` over `G/U`, `S₂ = D.subrepUDShortComplex` over `(G/V)/Q`,
and the two coefficient squares supplied by
`restrictedInfTransCoeffIso_intertwines_fU`/`_gU`.  Consumed by the assembly child
`class-formations-2-1-3-1-2-2-1-2-1-3-1-2-1-3`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (δ commutes with restrictedInfTransTateIso: (G/V)/Q ⇝ G/U)
theorem restrictedInfTransTateIso_δ_naturality (D : CompatibleRestrictedSES (A := A) h)
    (i : ℤ) :
    (restrictedInfTransTateIso h D.SU₃ D.hU₃ i).hom
        ≫ TateCohomology.δ D.shortExactU i
      = TateCohomology.δ D.subrepUDShortComplex_shortExact i
        ≫ (restrictedInfTransTateIso h D.SU₁ D.hU₁ (i + 1)).hom :=
  CFT.Foundations.tateCohomologyIsoOfCompatiblePair_δ_naturality
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm
    D.shortExactU D.subrepUDShortComplex_shortExact
    (restrictedInfTransCoeffIso h D.SU₁ D.hU₁)
    (restrictedInfTransCoeffIso h D.SU₂ D.hU₂)
    (restrictedInfTransCoeffIso h D.SU₃ D.hU₃)
    D.restrictedInfTransCoeffIso_intertwines_fU
    D.restrictedInfTransCoeffIso_intertwines_gU
    i

/-- **The restricted homology core (degrees `≤ -3`)** (`\label{cf:flexibility}` /
`profinite-cohom:deflation` (i)): for a `CompatibleRestrictedSES` `D` and every
`i ≤ -3`, the Tate connecting map `TateCohomology.δ` commutes with the
restricted degree-`(≤ -2)` deflation `restrictedDeflationTateNeg` on the two
boundary terms — the sub-object (position 1, at degree `i+1`) and the quotient
(position 3, at degree `i`).  This is the reusable assembly of the two homology
halves that the `n ≤ -3` clause of `restrictedTateδ_comp_deflationTransition`
reduces to (via `restrictedDeflationTransition_neg`).

Proof (mirror of `CFT.ProfiniteCohomology.tateδ_comp_deflation_neg`): with
`n = (-i-1).toNat ≥ 2`, unfold both deflations to
`restrictedDeflationTateNegLayer ≫ restrictedInfTransTateIso.hom`
(`restrictedDeflationTateNeg_eq_layer` supplying the matching `n`, `n-1`), then
thread `TateCohomology.δ` through the two `tateNegIsoHomology` bridges
(`tateNegIsoHomology_intertwines_δ` over `G/V` and over the intermediate
`subrepUDShortComplex`), the group-theoretic δ half
(`δ_comp_restrictedDeflationHomologyLE`, child `-1`), and the transport-iso δ half
(`restrictedInfTransTateIso_δ_naturality`, child `-2`). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (restricted homology core; δ vs restrictedDeflationTateNeg, degrees ≤ -3)
theorem restrictedTateδ_deflationCore_neg (D : CompatibleRestrictedSES (A := A) h)
    (i : ℤ) (h3 : i ≤ -3) :
    TateCohomology.δ D.shortExactV i
        ≫ restrictedDeflationTateNeg h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ (i + 1) (by omega)
      = restrictedDeflationTateNeg h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ i (by omega)
        ≫ TateCohomology.δ D.shortExactU i := by
  -- Degree bookkeeping.
  set n := (-i - 1).toNat with hn_def
  have hnc : (n : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
  have hn2 : 2 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have : NeZero (n - 1) := ⟨by omega⟩
  have hmn : i = -((n : ℤ) + 1) := by omega
  have hmn' : i + 1 = -(((n - 1 : ℕ) : ℤ) + 1) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; omega
  -- Unfold both deflations with the matching homology degrees `n`, `n-1`.
  rw [restrictedDeflationTateNeg_eq_layer h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ (i + 1)
        (by omega) (n - 1) hmn',
      restrictedDeflationTateNeg_eq_layer h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ i
        (by omega) n hmn]
  simp only [restrictedDeflationTateNegLayer]
  -- The two `tateNegIsoHomology` bridges (over `G/V` and the intermediate SES).
  have HG := tateNegIsoHomology_intertwines_δ D.shortExactV n i hmn hmn'
  have HUD := tateNegIsoHomology_intertwines_δ D.subrepUDShortComplex_shortExact n i hmn hmn'
  -- The group-theoretic δ half (child `-1`) and transport-iso δ half (child `-2`).
  have H33 := D.δ_comp_restrictedDeflationHomologyLE n (by omega)
  have HT := D.restrictedInfTransTateIso_δ_naturality i
  -- Reduce the source `TateCohomology.δ` (over `G/V`) to the group-homology connecting map.
  have eG : TateCohomology.δ D.shortExactV i
      = (tateNegIsoHomology (Rep.subrepresentation
        (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃)
            i n hmn).hom
        ≫ groupHomology.δ D.shortExactV n (n - 1) (by omega)
        ≫ (tateNegIsoHomology (Rep.subrepresentation
          (Rep.quotientToInvariants A V.toSubgroup) D.SV₁ D.hV₁)
            (i + 1) (n - 1) hmn').inv := by
    rw [← HG]
    simp only [Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- Move the intermediate connecting map across its `tateNegIsoHomology` pair
  -- (in the `subrepUDShortComplex` object spelling shared with `TateCohomology.δ`).
  have keyB : groupHomology.δ D.subrepUDShortComplex_shortExact n (n - 1) (by omega)
        ≫ (tateNegIsoHomology (D.subrepUDShortComplex).X₁ (i + 1) (n - 1) hmn').inv
      = (tateNegIsoHomology (D.subrepUDShortComplex).X₃ i n hmn).inv
        ≫ TateCohomology.δ D.subrepUDShortComplex_shortExact i := by
    rw [← HUD, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- Re-spell `keyB` with the layer's `subrepUD` objects (defeq to the
  -- `subrepUDShortComplex` objects), so it lines up with the goal.
  have keyB' : groupHomology.δ D.subrepUDShortComplex_shortExact n (n - 1) (by omega)
        ≫ (tateNegIsoHomology (subrepUD h D.SU₁ D.hU₁) (i + 1) (n - 1) hmn').inv
      = (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) i n hmn).inv
        ≫ TateCohomology.δ D.subrepUDShortComplex_shortExact i := keyB
  -- Reduce the `subrepUDShortComplex.X_m` object projections to `subrepUD h D.SU_m`
  -- so the group-δ half and transport half line up with the layer's `subrepUD`
  -- objects (no defeq-only junctions remain for `Category.assoc`/`rw`).
  dsimp only [subrepUDShortComplex] at H33 keyB' HT
  rw [eG]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  rw [reassoc_of% H33]
  rw [reassoc_of% keyB', ← HT]

set_option maxHeartbeats 800000 in
-- Genuine (non-looping) elaboration cost: the H₀ presentation and transport square
-- are chased across the defeq `subrepUᴅ ≡ Xⱼ` boundary and the folded
-- `res`/`subrepresentation`/coinvariants layers, driving heavy `whnf`/`isDefEq`
-- checks that no seam rewrite in scope owns.  MEASURED (hygiene-heartbeats-12, full
-- `lake build`): times out at `whnf` at 500000, builds green at 600000; retained at
-- the 800000 ceiling for headroom against library drift.  Not a divergent loop
-- (passes at 600000), so a documented budget within the ceiling is legitimate; the
-- transport API (TRANSPORT-API.md) does not package this restricted `subrepUᴅ` seam.
/-- **The restricted homology core, boundary degree `-2`** (`\label{cf:flexibility}`
/ `profinite-cohom:deflation` (i)): for a `CompatibleRestrictedSES` `D` the Tate
connecting map `TateCohomology.δ` at degree `-2` commutes with the restricted
deflations on the two boundary terms, where the source (position 1, degree `-1`)
leg is the coefficient-norm `restrictedDeflationTateNegOne` and the target
(position 3, degree `-2`) leg is the homology-duality `restrictedDeflationTateNeg`
(`n = 1`).  This is the `-2` boundary analogue of `restrictedTateδ_deflationCore_neg`
and the submodule-layer transport of the whole-layer
`CFT.ProfiniteCohomology.tateδ_comp_deflation_negTwo`.

Proof: cancel the mono H₀ presentation `Q` of the shared target `Θ⁻¹(subrep_U₁)`,
then reduce both legs to the shared homology form
`tnV3.hom ≫ restrictedDeflationHomologyLE₃ 1 ≫ groupHomology.δ 1 0 ≫ Tr` using:
* the source H₀ bridge `restrictedDeflationTateNegOne_comp_modifiedHomologyZeroToHomologyZero`
  (child `-2-2`) and the source coefficient bridge
  `tateNegTwo_tateδ_conj_eq_homologyδ` over `D.shortExactV`;
* `δ_comp_restrictedDeflationHomologyLE` (child `-2-1`, degrees `(1,0)`);
* on the target leg, `restrictedInfTransTateIso_δ_naturality`, the target
  coefficient bridge over `D.subrepUDShortComplex`, and the degree-`(-1)` H₀
  transport `tateCohomologyIsoOfCompatiblePair_negOne_comp_modifiedHomologyZeroToHomologyZero`
  identifying the transport iso with the change-of-group `groupHomology.map` `Tr`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (restricted homology core; δ vs restrictedDeflationTateNegOne/Neg, degree -2)
theorem restrictedTateδ_deflationCore_negTwo (D : CompatibleRestrictedSES (A := A) h) :
    TateCohomology.δ D.shortExactV (-2)
        ≫ restrictedDeflationTateNegOne h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁
      = restrictedDeflationTateNeg h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (-2) (by norm_num)
        ≫ TateCohomology.δ D.shortExactU (-2) := by
  -- Source-side H₀ bridge (child -2-2) and the degree-(-1) H₀ transport (Foundations).
  have hHB := restrictedDeflationTateNegOne_comp_modifiedHomologyZeroToHomologyZero
    h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁
  have hF :=
    CFT.Foundations.tateCohomologyIsoOfCompatiblePair_negOne_comp_modifiedHomologyZeroToHomologyZero
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
      (h : V.toSubgroup ≤ U.toSubgroup)).symm
    (restrictedInfTransCoeffIso h D.SU₁ D.hU₁)
  -- The common H₀ mono `Q` and the shared H₀ transport `Tr` (identical in `hHB`/`hF`).
  set Q := (modifiedHomologyZeroIsoTateNegOne
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) D.SU₁ D.hU₁)).inv
      ≫ modifiedHomologyZeroToHomologyZero
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) D.SU₁ D.hU₁) with hQ
  have : Mono Q := by rw [hQ]; infer_instance
  set Tr := groupHomology.map
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
        (h : V.toSubgroup ≤ U.toSubgroup)).symm.symm.toMonoidHom
      (resSymmResHom
          (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
            (h : V.toSubgroup ≤ U.toSubgroup)).symm
          (subrepUD h D.SU₁ D.hU₁)
        ≫ (Rep.resFunctor (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
              (h : V.toSubgroup ≤ U.toSubgroup)).symm.symm.toMonoidHom).map
            (restrictedInfTransCoeffIso h D.SU₁ D.hU₁).hom) 0 with hTr
  -- Source/target coefficient `TateCohomology.δ ↔ δ` bridges
  -- (`tateNegTwo_tateδ_conj_eq_homologyδ`).
  have SB : (tateNegIsoHomology
          (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
            (by norm_num)).inv
        ≫ TateCohomology.δ D.shortExactV (-2)
        ≫ (modifiedHomologyZeroIsoTateNegOne
            (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₁ D.hV₁)).inv
        ≫ modifiedHomologyZeroToHomologyZero
            (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₁ D.hV₁)
      = groupHomology.δ D.shortExactV 1 0 rfl :=
    CFT.ProfiniteCohomology.tateNegTwo_tateδ_conj_eq_homologyδ D.shortExactV
  have SBh := (Iso.inv_comp_eq _).mp SB
  have UB : (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) (-2) 1 (by norm_num)).inv
        ≫ TateCohomology.δ D.subrepUDShortComplex_shortExact (-2)
        ≫ (modifiedHomologyZeroIsoTateNegOne (subrepUD h D.SU₁ D.hU₁)).inv
        ≫ modifiedHomologyZeroToHomologyZero (subrepUD h D.SU₁ D.hU₁)
      = groupHomology.δ D.subrepUDShortComplex_shortExact 1 0 rfl :=
    CFT.ProfiniteCohomology.tateNegTwo_tateδ_conj_eq_homologyδ D.subrepUDShortComplex_shortExact
  -- δ commutes with `restrictedDeflationHomologyLE` (child -2-1), degrees `(1,0)`.
  -- (Main normalised the LE-core to degrees `n, n-1`; specialise at `n = 1`, restating with
  -- the literal `0` in place of the defeq `1 - 1` so simp matching succeeds under the
  -- dependently-typed degree positions.)
  have DH : groupHomology.δ D.shortExactV 1 0 (by norm_num)
        ≫ restrictedDeflationHomologyLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ 0
      = restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ 1
        ≫ groupHomology.δ D.subrepUDShortComplex_shortExact 1 0 (by norm_num) :=
    D.δ_comp_restrictedDeflationHomologyLE 1 le_rfl
  -- Transport-iso δ-naturality (already proven) and the H₀ transport bridge `KT`.
  have HT : (restrictedInfTransTateIso h D.SU₃ D.hU₃ (-2)).hom
        ≫ TateCohomology.δ D.shortExactU (-2)
      = TateCohomology.δ D.subrepUDShortComplex_shortExact (-2)
        ≫ (restrictedInfTransTateIso h D.SU₁ D.hU₁ (-1)).hom :=
    D.restrictedInfTransTateIso_δ_naturality (-2)
  have KT : (restrictedInfTransTateIso h D.SU₁ D.hU₁ (-1)).hom ≫ Q
      = (modifiedHomologyZeroIsoTateNegOne (subrepUD h D.SU₁ D.hU₁)).inv
        ≫ modifiedHomologyZeroToHomologyZero (subrepUD h D.SU₁ D.hU₁) ≫ Tr :=
    (Iso.eq_inv_comp _).mpr hF
  -- Reduce each leg (after cancelling the mono `Q`) to the shared homology form.
  -- Everything below is term-mode: the `tateCohomology`/`tateCohomologyFunctor.obj`
  -- and `subrepUD ≡ (subrepUDShortComplex).Xⱼ` defeqs block `rw`/`simp`'s
  -- motive/type-correctness check (exactly as documented in the whole-layer
  -- `CFT.ProfiniteCohomology.tateδ_comp_deflation_negTwo`), but are transparent to
  -- term elaboration.
  have lhsRed : (TateCohomology.δ D.shortExactV (-2)
        ≫ restrictedDeflationTateNegOne h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁) ≫ Q
      = (tateNegIsoHomology
            (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
              (by norm_num)).hom
        ≫ restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ 1
        ≫ groupHomology.δ D.subrepUDShortComplex_shortExact 1 0 rfl ≫ Tr :=
    (Category.assoc _ _ _).trans
      ((congrArg (TateCohomology.δ D.shortExactV (-2) ≫ ·) hHB).trans
        (((reassoc_of% SBh)
            (restrictedDeflationHomologyLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ 0 ≫ Tr)).trans
          (congrArg
            ((tateNegIsoHomology
                (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
                (by norm_num)).hom ≫ ·)
            ((reassoc_of% DH) Tr))))
  have rhsRed : (restrictedDeflationTateNeg h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (-2) (by norm_num)
        ≫ TateCohomology.δ D.shortExactU (-2)) ≫ Q
      = (tateNegIsoHomology
            (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
              (by norm_num)).hom
        ≫ restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ 1
        ≫ groupHomology.δ D.subrepUDShortComplex_shortExact 1 0 rfl ≫ Tr := by
    have EL2 : restrictedDeflationTateNeg h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (-2) (by norm_num)
        = ((tateNegIsoHomology
              (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
                (by norm_num)).hom
            ≫ restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ 1
            ≫ (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) (-2) 1 (by norm_num)).inv)
          ≫ (restrictedInfTransTateIso h D.SU₃ D.hU₃ (-2)).hom := by
      rw [restrictedDeflationTateNeg_eq_layer h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (-2)
        (by norm_num) 1 (by norm_num)]
      rfl
    -- With the layer pre-unfolded by `EL2` (a cheap defeq on a small term), the
    -- target-leg reduction is term-mode reassociation plus the transport (`HT`),
    -- H₀-transport (`KT`) and coefficient (`UB`) bridges; each object-spelling
    -- junction is crossed a bounded number of times, so no motive/`whnf` blowup.
    have HTK : (restrictedInfTransTateIso h D.SU₃ D.hU₃ (-2)).hom
          ≫ TateCohomology.δ D.shortExactU (-2) ≫ Q
        = TateCohomology.δ D.subrepUDShortComplex_shortExact (-2)
          ≫ (modifiedHomologyZeroIsoTateNegOne (subrepUD h D.SU₁ D.hU₁)).inv
            ≫ modifiedHomologyZeroToHomologyZero (subrepUD h D.SU₁ D.hU₁) ≫ Tr :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Q) HT).trans
          ((Category.assoc _ _ _).trans
            (congrArg (TateCohomology.δ D.subrepUDShortComplex_shortExact (-2) ≫ ·) KT)))
    calc (restrictedDeflationTateNeg h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (-2) (by norm_num)
            ≫ TateCohomology.δ D.shortExactU (-2)) ≫ Q
        = restrictedDeflationTateNeg h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (-2) (by norm_num)
            ≫ TateCohomology.δ D.shortExactU (-2) ≫ Q := Category.assoc _ _ _
      _ = (((tateNegIsoHomology
              (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
                (by norm_num)).hom
            ≫ restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ 1
            ≫ (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) (-2) 1 (by norm_num)).inv) ≫
              (restrictedInfTransTateIso h D.SU₃ D.hU₃ (-2)).hom)
            ≫ TateCohomology.δ D.shortExactU (-2) ≫ Q :=
          congrArg (· ≫ TateCohomology.δ D.shortExactU (-2) ≫ Q) EL2
      _ = ((tateNegIsoHomology
              (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
                (by norm_num)).hom
            ≫ restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ 1
            ≫ (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) (-2) 1 (by norm_num)).inv)
            ≫ (restrictedInfTransTateIso h D.SU₃ D.hU₃ (-2)).hom ≫ TateCohomology.δ D.shortExactU
              (-2) ≫ Q := Category.assoc _ _ _
      _ = ((tateNegIsoHomology
              (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
                (by norm_num)).hom
            ≫ restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ 1
            ≫ (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) (-2) 1 (by norm_num)).inv)
            ≫ TateCohomology.δ D.subrepUDShortComplex_shortExact (-2) ≫
              (modifiedHomologyZeroIsoTateNegOne (subrepUD h D.SU₁ D.hU₁)).inv
                ≫ modifiedHomologyZeroToHomologyZero (subrepUD h D.SU₁ D.hU₁) ≫ Tr :=
          congrArg (((tateNegIsoHomology
              (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
                (by norm_num)).hom
            ≫ restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ 1
            ≫ (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) (-2) 1 (by norm_num)).inv) ≫ ·) HTK
      _ = (tateNegIsoHomology
              (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
                (by norm_num)).hom
            ≫ (restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ 1 ≫
              (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) (-2) 1 (by norm_num)).inv)
              ≫ TateCohomology.δ D.subrepUDShortComplex_shortExact (-2) ≫
                (modifiedHomologyZeroIsoTateNegOne (subrepUD h D.SU₁ D.hU₁)).inv
                  ≫ modifiedHomologyZeroToHomologyZero (subrepUD h D.SU₁ D.hU₁)
                    ≫ Tr := Category.assoc _ _ _
      _ = (tateNegIsoHomology
              (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
                (by norm_num)).hom
            ≫ restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ 1
            ≫ (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) (-2) 1 (by norm_num)).inv
              ≫ TateCohomology.δ D.subrepUDShortComplex_shortExact (-2) ≫
                (modifiedHomologyZeroIsoTateNegOne (subrepUD h D.SU₁ D.hU₁)).inv
                  ≫ modifiedHomologyZeroToHomologyZero (subrepUD h D.SU₁ D.hU₁) ≫ Tr :=
          congrArg ((tateNegIsoHomology
              (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
                (by norm_num)).hom ≫ ·) (Category.assoc _ _ _)
      _ = (tateNegIsoHomology
              (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
                (by norm_num)).hom
            ≫ restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ 1
            ≫ groupHomology.δ D.subrepUDShortComplex_shortExact 1 0 rfl ≫ Tr :=
          congrArg (fun t => (tateNegIsoHomology
              (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
                (by norm_num)).hom
              ≫ restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ 1 ≫ t)
                ((reassoc_of% UB) Tr)
  -- Assemble: cancel the mono `Q` and glue the two reductions.
  rw [← cancel_mono Q]
  exact lhsRed.trans rhsRed.symm

end CompatibleRestrictedSES

-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (δ commutes with restrictedDeflationTransition; assembled, n, n+1 ≤ -1)
-- The `n ≤ -3` clause chases a five-factor homology/transport square through
-- several `reassoc`/`congrArg` steps across the defeq `subrepUD ≡ Xⱼ` boundary.
set_option backward.isDefEq.respectTransparency.types false in
/-- **δ commutes with `restrictedDeflationTransition`** (reusable general law,
analogue of `CFT.ProfiniteCohomology.tateδ_comp_deflation`): for a compatible SES
of restricted layers `D` and every `n, n+1 ≤ -1` (equivalently `n ≤ -2`), the
Tate connecting map commutes with the restricted deflation transitions on the two
boundary terms.  Assembled from the two degree clauses by case split on `n`:

* `n = -2` — the source leg is `restrictedDeflationTransition` at `-2` (the `_neg`
  clause), the target leg at `-1` (the `_negOne` clause), discharged by
  `CompatibleRestrictedSES.restrictedTateδ_deflationCore_negTwo`;
* `n ≤ -3` — both legs are the `_neg` clause (both degrees `≤ -2`). -/
theorem restrictedTateδ_comp_deflationTransition (D : CompatibleRestrictedSES (A := A) h)
    (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1) :
    RestrictedTateδDeflationSquare h D n hn hn1 := by
  by_cases hc : n = -2
  · -- Boundary clause: source leg is `_negOne` at `-1`, target leg is `_neg` at `-2`.
    subst hc
    change TateCohomology.δ D.shortExactV (-2)
          ≫ restrictedDeflationTransition h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ (-1) (by norm_num)
        = restrictedDeflationTransition h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (-2) (by norm_num)
          ≫ TateCohomology.δ D.shortExactU (-2)
    rw [restrictedDeflationTransition_negOne h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ (by norm_num),
        restrictedDeflationTransition_neg h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (-2)
          (by norm_num) (by norm_num)]
    exact D.restrictedTateδ_deflationCore_negTwo
  · -- Generic clause: `n ≤ -3`, both legs are the `_neg` clause (both degrees ≤ -2).
    have hn3 : n ≤ -3 := by omega
    unfold RestrictedTateδDeflationSquare
    -- Degree bookkeeping.  Source leg (position 3) sits at degree `n` and homology
    -- degree `N+1`; target leg (position 1) at degree `n+1` and homology degree `N`.
    obtain ⟨N, hN⟩ : ∃ N, (-n - 1).toNat = N + 1 := ⟨(-n - 1).toNat - 1, by omega⟩
    have hM : (-(n + 1) - 1).toNat = N := by omega
    have : NeZero (N + 1) := ⟨by omega⟩
    have : NeZero N := ⟨by omega⟩
    have : NeZero (N + 1 - 1) := ⟨by omega⟩
    have hmn : n = -(((N + 1 : ℕ) : ℤ) + 1) := by push_cast; omega
    have hmn' : n + 1 = -(((N : ℕ) : ℤ) + 1) := by omega
    -- Expand both deflation legs to `layer ≫ transport`, then to the
    -- `tateNegIsoHomology`-conjugated homology form; normalise the homology
    -- degrees to `N+1` (source) and `N` (target).
    rw [restrictedDeflationTransition_neg h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ (n + 1) hn1
          (by omega),
        restrictedDeflationTransition_neg h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ n hn (by omega),
        restrictedDeflationTateNeg_eq h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ (n + 1) (by omega) N
          hmn',
        restrictedDeflationTateNeg_eq h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ n (by omega) (N + 1)
          hmn]
    simp only [restrictedDeflationTateNegLayer]
    -- The three prerequisites, restated in the `subrepresentation`/`subrepUD`
    -- spelling used by the deflation layers (defeq to the `ShortComplex.Xⱼ`
    -- spelling the lemmas produce) and with homology degrees normalised to `N`.
    have HGV : (tateNegIsoHomology (Rep.subrepresentation
      (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃)
            n (N + 1) hmn).inv
          ≫ TateCohomology.δ D.shortExactV n
          ≫ (tateNegIsoHomology (Rep.subrepresentation
            (Rep.quotientToInvariants A V.toSubgroup) D.SV₁ D.hV₁)
              (n + 1) N hmn').hom
        = groupHomology.δ D.shortExactV (N + 1) N (by omega) :=
      tateNegIsoHomology_intertwines_δ D.shortExactV (N + 1) n hmn hmn'
    have HGVQ : (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) n (N + 1) hmn).inv
          ≫ TateCohomology.δ D.subrepUDShortComplex_shortExact n
          ≫ (tateNegIsoHomology (subrepUD h D.SU₁ D.hU₁) (n + 1) N hmn').hom
        = groupHomology.δ D.subrepUDShortComplex_shortExact (N + 1) N (by omega) :=
      tateNegIsoHomology_intertwines_δ D.subrepUDShortComplex_shortExact (N + 1) n hmn hmn'
    have H33 : groupHomology.δ D.shortExactV (N + 1) N (by omega)
          ≫ restrictedDeflationHomologyLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ N
        = restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (N + 1)
          ≫ groupHomology.δ D.subrepUDShortComplex_shortExact (N + 1) N (by omega) :=
      D.δ_comp_restrictedDeflationHomologyLE (N + 1) (by omega)
    have Htr := D.restrictedInfTransTateIso_δ_naturality n
    -- `eG`: unfold the source `TateCohomology.δ` into the homology connecting map.
    have eG : TateCohomology.δ D.shortExactV n
        = (tateNegIsoHomology (Rep.subrepresentation
          (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃)
              n (N + 1) hmn).hom
          ≫ groupHomology.δ D.shortExactV (N + 1) N (by omega)
          ≫ (tateNegIsoHomology (Rep.subrepresentation
            (Rep.quotientToInvariants A V.toSubgroup) D.SV₁ D.hV₁)
              (n + 1) N hmn').inv := by
      rw [← HGV]
      simp only [Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    -- `keyUD`: move the intermediate homology connecting map across the source
    -- transport iso, exposing the intermediate `TateCohomology.δ` over `(G/V)/Q`.
    have keyUD : groupHomology.δ D.subrepUDShortComplex_shortExact (N + 1) N (by omega)
          ≫ (tateNegIsoHomology (subrepUD h D.SU₁ D.hU₁) (n + 1) N hmn').inv
        = (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) n (N + 1) hmn).inv
          ≫ TateCohomology.δ D.subrepUDShortComplex_shortExact n := by
      -- Move `tnUD1.inv` to the other side via `Iso.comp_inv_eq` (a Prop-level
      -- rewrite, so no motive check crosses the defeq
      -- `subrepUD h D.SUⱼ ≡ D.subrepUDShortComplex.Xⱼ` boundary), then close by
      -- reassociating `HGVQ` term-mode.
      rw [Iso.comp_inv_eq]
      exact HGVQ.symm.trans (Category.assoc _ _ _).symm
    -- Assemble: rewrite the source `TateCohomology.δ`, cancel the `tateNegIsoHomology` pair,
    -- then splice the homology core `H33`, cross the source transport via `keyUD`,
    -- and finally move the intermediate `TateCohomology.δ` to the target via `Htr`.  The last
    -- three steps are done in term mode: `restrictedDeflationHomologyLE` (codomain
    -- `subrepUD h D.SU₃`) composes with `groupHomology.δ` of
    -- `D.subrepUDShortComplex` (codomain `D.subrepUDShortComplex.X₃`) only up to
    -- defeq, which `rw`'s motive rejects at `instances` transparency but term
    -- elaboration accepts.
    rw [eG]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    refine congrArg (fun t =>
        (tateNegIsoHomology (Rep.subrepresentation
          (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃)
            n (N + 1) hmn).hom ≫ t) ?_
    calc groupHomology.δ D.shortExactV (N + 1) N (by omega)
            ≫ restrictedDeflationHomologyLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ N
            ≫ (tateNegIsoHomology (subrepUD h D.SU₁ D.hU₁) (n + 1) N hmn').inv
            ≫ (restrictedInfTransTateIso h D.SU₁ D.hU₁ (n + 1)).hom
        = restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (N + 1)
            ≫ groupHomology.δ D.subrepUDShortComplex_shortExact (N + 1) N (by omega)
            ≫ (tateNegIsoHomology (subrepUD h D.SU₁ D.hU₁) (n + 1) N hmn').inv
            ≫ (restrictedInfTransTateIso h D.SU₁ D.hU₁ (n + 1)).hom :=
          (reassoc_of% H33) _
      _ = restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (N + 1)
            ≫ (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) n (N + 1) hmn).inv
            ≫ TateCohomology.δ D.subrepUDShortComplex_shortExact n
            ≫ (restrictedInfTransTateIso h D.SU₁ D.hU₁ (n + 1)).hom :=
          congrArg (fun t =>
            restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (N + 1) ≫ t)
            ((reassoc_of% keyUD) _)
      _ = restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (N + 1)
            ≫ (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) n (N + 1) hmn).inv
            ≫ (restrictedInfTransTateIso h D.SU₃ D.hU₃ n).hom
            ≫ TateCohomology.δ D.shortExactU n :=
          congrArg (fun t =>
            restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (N + 1)
              ≫ (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) n (N + 1) hmn).inv ≫ t)
            Htr.symm

end RestrictedTateδSquare

section RestrictedDeflTransitionNaturality

/-!
### Naturality of `restrictedDeflationTransition` under an equivariant residual-layer iso

Part (a) of `class-formations-2-1-3-1-2-2-1-2-1-2-1-1`: for `V ≤ U` open normal
and degree `i ≤ -1`, two residual submodule systems `(SV, SU)` of `Rep.quotientToInvariants A ·`
and `(SV', SU')` of `Rep.quotientToInvariants A' ·`, related by equivariant `G/V`- and `G/U`-rep
isos `φV, φU` whose underlying `k`-linear maps intertwine the two
`restrictedNormTransition`s at coefficient level, the naturality square of
`restrictedDeflationTransition` commutes.

The intertwining hypothesis (`hφ`) is the honest way to state naturality: it says
the coefficient isos commute with the (restricted) norm transitions, rather than
baking in an unproven coefficient identity.  This mirrors the already-proved
`FlexibleFamily.inclusion_naturality_negOne` / `..._neg` (same naturality square
for the rep morphism `F.inclusion` in place of a general equivariant iso `φ`).

Statements only; the two degree-case proofs are deferred to the two child proof
tasks. -/

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A A' : Rep k G}
  {V U : OpenNormalSubgroup G} (h : V ≤ U)
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]
  {SV : Submodule k (Rep.quotientToInvariants A V.toSubgroup)} {SU : Submodule k
    (Rep.quotientToInvariants A U.toSubgroup)}
  {SV' : Submodule k (Rep.quotientToInvariants A' V.toSubgroup)} {SU' : Submodule k
    (Rep.quotientToInvariants A' U.toSubgroup)}
  (hV : ∀ g, SV ≤ SV.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
  (hV' : ∀ g, SV' ≤ SV'.comap ((Rep.quotientToInvariants A' V.toSubgroup).ρ g))
  (hU' : ∀ g, SU' ≤ SU'.comap ((Rep.quotientToInvariants A' U.toSubgroup).ρ g))
  (hcompat : SV.map (layerNormTransition (A := A) h) ≤ SU)
  (hcompat' : SV'.map (layerNormTransition (A := A') h) ≤ SU')
  (φV : Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV ≅
      Rep.subrepresentation (Rep.quotientToInvariants A' V.toSubgroup) SV' hV')
  (φU : Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU ≅
      Rep.subrepresentation (Rep.quotientToInvariants A' U.toSubgroup) SU' hU')
  -- The intertwining hypothesis: `φ` commutes with the two restricted norm
  -- transitions at coefficient (subrep-carrier) level.
  (hφ : ∀ x, (φU.hom).hom (restrictedNormTransition h SV SU hV hU hcompat x)
      = restrictedNormTransition h SV' SU' hV' hU' hcompat' ((φV.hom).hom x))

/-! ### The φ-induced middle iso `subrepUD SU ≅ subrepUD SU'`

Prerequisite for the degree `i ≤ -2` case of the naturality square: the layer/
transport factorisation of `restrictedDeflationTateNeg` shares the middle object
`subrepUD h SU hU` / `subrepUD h SU' hU'` (over `(G/V)/Q`), and we need a
φ-induced equivariant iso between them intertwining `restrictedCoeffNormLE` (with
`φV`) and `restrictedInfTransCoeffIso` (with `φU`). -/

/-- The φ-induced iso at the level of the *restricted* layer, before descending
through the surjection `e =
  (QuotientGroup.quotientQuotientEquivQuotient V U h).symm`.  It conjugates `φU` by
the two restricted third-isomorphism coefficient isos `restrictedInfTransCoeffIso`
(over `A`, `A'`), living over `G/U`; `res e` of the descended middle iso is this
composite by construction. -/
private noncomputable def subrepUDResIso :
    (Rep.resFunctor
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
        h).symm.toMonoidHom).obj
        (subrepUD h SU hU) ≅
      (Rep.resFunctor
        (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
          h).symm.toMonoidHom).obj
        (subrepUD h SU' hU') :=
  restrictedInfTransCoeffIso h SU hU ≪≫ φU ≪≫ (restrictedInfTransCoeffIso h SU' hU').symm

attribute [implicit_reducible] subrepUDResIso

/-- **Deliverable 1: the φ-induced middle iso** `subrepUD SU ≅ subrepUD SU'`.
It is the descent through the surjection `e =
  (QuotientGroup.quotientQuotientEquivQuotient V U h).symm` of the
restricted-layer iso `subrepUDResIso` (which conjugates `φU`'s underlying
coefficient map by the two `restrictedInfTransCoeffIso`s), using that
`Rep.resFunctor e` is fully faithful (`Rep.full_res` for the surjection `e`). -/
-- blueprint.tex cf:flexibility (naturality; φ-induced middle iso on subrepUD, i ≤ -2)
noncomputable def subrepUDIso
    (φU : Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU ≅
      Rep.subrepresentation (Rep.quotientToInvariants A' U.toSubgroup) SU' hU') :
    subrepUD h SU hU ≅ subrepUD h SU' hU' :=
  haveI : (Rep.resFunctor
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
        h).symm.toMonoidHom).Full :=
    Rep.full_res (k := k) _
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm.surjective
  (Rep.resFunctor
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
      h).symm.toMonoidHom).preimageIso
    (subrepUDResIso h hU hU' φU)

attribute [implicit_reducible] subrepUDIso

omit [IsTopologicalGroup G] [CompactSpace G] [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- `res e` of the middle iso `subrepUDIso` recovers the restricted-layer iso
`subrepUDResIso` by construction (full + faithful `res e`). -/
lemma resFunctor_map_subrepUDIso_hom :
    (Rep.resFunctor
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
        h).symm.toMonoidHom).map
        (subrepUDIso h hU hU' φU).hom
      = (subrepUDResIso h hU hU' φU).hom := by
  have : (Rep.resFunctor
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
        h).symm.toMonoidHom).Full :=
    Rep.full_res (k := k) _
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm.surjective
  simp only [subrepUDIso, Functor.preimageIso_hom]
  exact (Rep.resFunctor
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
      h).symm.toMonoidHom).map_preimage _

omit [IsTopologicalGroup G] [CompactSpace G] [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- `restrictedInfTransCoeffIso` on underlying vectors is `restrictedInfTransCoeffLinearEquiv`
(the `mkIso` unfolding, kept as a named `rfl` so downstream simp need not unfold the
heavy `restrictedInfTransCoeffIso` definition). -/
lemma restrictedInfTransCoeffIso_hom_hom_apply
    (v : (Rep.res
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm.toMonoidHom
        (subrepUD h SU hU)).V) :
    (restrictedInfTransCoeffIso h SU hU).hom.hom v
      = restrictedInfTransCoeffLinearEquiv h SU v := rfl

omit [IsTopologicalGroup G] [CompactSpace G] [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- **Deliverable 1 (`_coe`): `subrepUDIso` on underlying `A`/`A'`-vectors.**
Applying the target restricted coefficient identification `restrictedInfTransCoeffLinearEquiv`
to `subrepUDIso.hom v` yields `φU` of the source identification of `v`; i.e. on the
underlying `A^U`-vectors `subrepUDIso` acts by `φU`. -/
-- blueprint.tex cf:flexibility (naturality; φ-induced middle iso on underlying vectors)
@[simp]
lemma restrictedInfTransCoeffLinearEquiv_subrepUDIso_hom (v : (subrepUD h SU hU).V) :
    restrictedInfTransCoeffLinearEquiv h SU'
        ((subrepUDIso h hU hU' φU).hom.hom v)
      = (φU.hom).hom (restrictedInfTransCoeffLinearEquiv h SU v) := by
  have hmap : (subrepUDIso h hU hU' φU).hom.hom v
      = (subrepUDResIso h hU hU' φU).hom.hom v := by
    have h1 := resFunctor_map_subrepUDIso_hom h hU hU' φU
    have h2 := congrArg (fun p => p.hom.toLinearMap) h1
    rw [Rep.resMap_hom_toLinearMap] at h2
    exact congrFun (congrArg DFunLike.coe h2) v
  rw [hmap]
  -- `r_A' (i₂.inv.hom w) = w` since `i₂.hom.hom = r_A'` and `i₂.inv ≫ i₂.hom = 𝟙`.
  have hinv : ∀ w, restrictedInfTransCoeffLinearEquiv h SU'
        ((restrictedInfTransCoeffIso h SU' hU').inv.hom w) = w := by
    intro w
    rw [← restrictedInfTransCoeffIso_hom_hom_apply h (SU := SU') hU']
    exact congrArg
      (fun p : Rep.subrepresentation (Rep.quotientToInvariants A' U.toSubgroup) SU' hU' ⟶
          Rep.subrepresentation (Rep.quotientToInvariants A' U.toSubgroup) SU' hU' => p.hom w)
      (Iso.inv_hom_id (restrictedInfTransCoeffIso h SU' hU'))
  -- `subrepUDResIso.hom = i₁.hom ≫ φU.hom ≫ i₂.inv`; peel off and cancel.
  have hcomp : (subrepUDResIso h hU hU' φU).hom.hom v
      = (restrictedInfTransCoeffIso h SU' hU').inv.hom
          ((φU.hom).hom ((restrictedInfTransCoeffIso h SU hU).hom.hom v)) := rfl
  rw [hcomp, restrictedInfTransCoeffIso_hom_hom_apply, hinv]

omit [IsTopologicalGroup G] [CompactSpace G] [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- **Deliverable 3: transport-coefficient intertwining.**  `subrepUDIso` commutes
with the restricted third-isomorphism transport isos `restrictedInfTransCoeffIso`
and `φU`: restricting `subrepUDIso` along `e =
  (QuotientGroup.quotientQuotientEquivQuotient V U h).symm` and then
transporting to `G/U` by `restrictedInfTransCoeffIso (A')` equals transporting
first by `restrictedInfTransCoeffIso (A)` and then applying `φU`.  This is
immediate from the construction (`resFunctor_map_subrepUDIso_hom`): `res e` of
`subrepUDIso` is `i₁ ≫ φU ≫ i₂⁻¹`, so post-composing with `i₂` cancels. -/
-- blueprint.tex cf:flexibility (naturality; φ-induced middle iso transport intertwining)
lemma subrepUDIso_restrictedInfTransCoeffIso :
    (Rep.resFunctor
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
        h).symm.toMonoidHom).map
        (subrepUDIso h hU hU' φU).hom ≫ (restrictedInfTransCoeffIso h SU' hU').hom
      = (restrictedInfTransCoeffIso h SU hU).hom ≫ φU.hom := by
  rw [resFunctor_map_subrepUDIso_hom]
  simp only [subrepUDResIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

omit [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- **Transport square of the `i ≤ -2` naturality (general `i`).**  Coefficient-
module naturality of the compatible-pair Tate iso `restrictedInfTransTateIso`
under the pair `(subrepUDIso, φU)`: transporting the φ-induced middle iso
`subrepUDIso` to `G/U` by the target transport iso equals transporting first and
then applying `φU`.  Direct instance of
`Foundations.tateCohomologyIsoOfCompatiblePair_naturality`, fed the compatibility
square of `Rep k (G/U)` morphisms from Deliverable 3
(`subrepUDIso_restrictedInfTransCoeffIso`), mirroring
`inclusion_transport_naturality_neg`. -/
-- blueprint.tex cf:flexibility (naturality; transport square of restrictedInfTransTateIso, i ≤ -2)
lemma restrictedInfTransTateIso_naturality (i : ℤ) :
    (tateCohomologyFunctor i).map (subrepUDIso h hU hU' φU).hom
        ≫ (restrictedInfTransTateIso h SU' hU' i).hom
      = (restrictedInfTransTateIso h SU hU i).hom
        ≫ (tateCohomologyFunctor i).map φU.hom := by
  rw [restrictedInfTransTateIso, restrictedInfTransTateIso]
  exact CFT.Foundations.tateCohomologyIsoOfCompatiblePair_naturality
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm
    (restrictedInfTransCoeffIso h SU hU)
    (restrictedInfTransCoeffIso h SU' hU')
    (subrepUDIso h hU hU' φU).hom φU.hom
    (subrepUDIso_restrictedInfTransCoeffIso h hU hU' φU) i

/-- On underlying `A^V`-vectors, the target restricted coefficient identification
`restrictedInfTransCoeffLinearEquiv` of the restricted layer coefficient norm
`restrictedCoeffNormLE` on `⟦x⟧` is the restricted norm transition
`restrictedNormTransition` of `x` (mirror of the `private`
`restrictedCoeffNormLE_step`; both reduce to `layerNormTransition` on `A`-vectors
via `normEndo_quotOfQuot_coe`). -/
-- blueprint.tex profinite-cohom:def-comp-def / cf:universal-norms
lemma restrictedInfTransCoeffLinearEquiv_restrictedCoeffNormLE
    (x : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V) :
    restrictedInfTransCoeffLinearEquiv h SU
        ((restrictedCoeffNormLE h SV SU hV hU hcompat).hom (Coinvariants.mk _ x))
      = restrictedNormTransition h SV SU hV hU hcompat x := by
  apply Subtype.ext
  rw [restrictedNormTransition_coe, restrictedInfTransCoeffLinearEquiv_coe]
  apply Subtype.ext
  rw [← normEndo_quotOfQuot_coe h, ← restrictedCoeffNormLE_coe h SV SU hV hU hcompat x]
  rfl

include hφ

/-- **Deliverable 2: layer-coefficient intertwining.**  `subrepUDIso` commutes
with the restricted layer coefficient norm `restrictedCoeffNormLE` via the
coinvariants-functoriality map induced by `φV`.  Both routes send `⟦x⟧` to a
`restrictedNormTransition` image on underlying `A`-vectors; the hypothesis `hφ`
(φU intertwines the restricted norm transitions) closes the coefficient-level
square. -/
-- blueprint.tex cf:flexibility (naturality; φ-induced middle iso layer intertwining)
lemma subrepUDIso_restrictedCoeffNormLE :
    (Rep.quotientToCoinvariantsFunctor k (quotOfQuot V.toSubgroup U.toSubgroup)).map φV.hom
        ≫ restrictedCoeffNormLE h SV' SU' hV' hU' hcompat'
      = restrictedCoeffNormLE h SV SU hV hU hcompat
          ≫ (subrepUDIso h hU hU' φU).hom := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine LinearMap.ext fun c => ?_
  refine Coinvariants.induction_on c fun x => ?_
  -- reduce to underlying `A'`-vectors of `subrepUD (A' SU')` via `r_{A'}` (injective)
  apply (restrictedInfTransCoeffLinearEquiv h SU').injective
  -- restate the two composite applications in clean `⟦·⟧`-form (defeq: the
  -- coinvariants-functoriality map sends `⟦x⟧ ↦ ⟦φV x⟧`).
  change restrictedInfTransCoeffLinearEquiv h SU'
        ((restrictedCoeffNormLE h SV' SU' hV' hU' hcompat').hom
          (Coinvariants.mk _ ((φV.hom).hom x)))
      = restrictedInfTransCoeffLinearEquiv h SU'
        ((subrepUDIso h hU hU' φU).hom.hom
          ((restrictedCoeffNormLE h SV SU hV hU hcompat).hom (Coinvariants.mk _ x)))
  rw [restrictedInfTransCoeffLinearEquiv_restrictedCoeffNormLE,
    restrictedInfTransCoeffLinearEquiv_subrepUDIso_hom,
    restrictedInfTransCoeffLinearEquiv_restrictedCoeffNormLE, hφ]

/-- **Homology-level layer naturality** for the degree `≤ -2` φ-square.
The substantive content behind the layer half of
`restrictedDeflationTransition_naturality_neg`: over `G/V` and its quotient
`(G/V)/Q`, the change-of-group map on homology of `φV` commutes with the two
restricted layer deflations `restrictedDeflationHomologyLE` (over `A`, `A'`) up to
the φ-induced middle iso `subrepUDIso`.

Both composites fold (`restrictedDeflationHomologyLE_as_map`,
`groupHomology.map_comp`) into a single `groupHomology.map` along `mk' Q`; the two
coefficient morphisms agree because both send `⟦x⟧` to a `restrictedCoeffNormLE`
image that is intertwined by DELIVERABLE 2 (`subrepUDIso_restrictedCoeffNormLE`),
so `groupHomology.map_congr` closes the square. -/
-- blueprint.tex cf:flexibility (layer deflation naturality under φ on homology, i ≤ -2)
private theorem restrictedDeflationHomology_naturality_neg (n : ℕ) :
    groupHomology.map (MonoidHom.id (G ⧸ V.toSubgroup)) φV.hom n
        ≫ restrictedDeflationHomologyLE h SV' SU' hV' hU' hcompat' n
      = restrictedDeflationHomologyLE h SV SU hV hU hcompat n
        ≫ groupHomology.map
            (MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))
            (subrepUDIso h hU hU' φU).hom n := by
  rw [restrictedDeflationHomologyLE_as_map h SV' SU' hV' hU' hcompat',
      restrictedDeflationHomologyLE_as_map h SV SU hV hU hcompat]
  rw [← groupHomology.map_comp, ← groupHomology.map_comp]
  refine groupHomology.map_congr ?hf ?hφ n
  case hf =>
    simp only [MonoidHom.id_comp, MonoidHom.comp_id]
  case hφ =>
    refine LinearMap.ext fun x => ?_
    exact congrArg
      (fun m : (Rep.subrepresentation
        (Rep.quotientToInvariants A V.toSubgroup) SV hV).quotientToCoinvariants
            (quotOfQuot V.toSubgroup U.toSubgroup) ⟶ subrepUD h SU' hU' =>
          m.hom (Coinvariants.mk _ x))
      (subrepUDIso_restrictedCoeffNormLE h hV hU hV' hU' hcompat hcompat' φV φU hφ)

/-- **Layer half of the degree `i ≤ -2` naturality square** under the equivariant
residual-layer iso `φ` (`\label{cf:flexibility}`, part (a)).  For `i = -(n+1) ≤ -2`,
the sub-square that lives over `(G/V)/Q` *before* the third-isomorphism transport:
applying `Θⁱ(φV)` and composing with the restricted layer deflation
`restrictedDeflationTateNegLayer (A')` equals `restrictedDeflationTateNegLayer (A)`
followed by `Θⁱ` of the φ-induced middle iso `subrepUDIso`.

Proof: unfold `restrictedDeflationTateNegLayer` to its `tateNegIsoHomology`
conjugation of `restrictedDeflationHomologyLE`, push the two `Θⁱ.map φ` factors
across the presentation isos by coefficient naturality of
`TateCohomology.isoGroupHomology` (over `G/V` and `(G/V)/Q`), then close with the
homology-level layer naturality `restrictedDeflationHomology_naturality_neg`. -/
-- blueprint.tex cf:flexibility (layer deflation naturality under φ, i ≤ -2)
theorem restrictedDeflationTateNegLayer_naturality_neg
    (i : ℤ) (n : ℕ) (hmn : i = -(n + 1)) [NeZero n] :
    (tateCohomologyFunctor i).map φV.hom
        ≫ restrictedDeflationTateNegLayer h SV' SU' hV' hU' hcompat' i n hmn
      = restrictedDeflationTateNegLayer h SV SU hV hU hcompat i n hmn
        ≫ (tateCohomologyFunctor i).map (subrepUDIso h hU hU' φU).hom := by
  rw [restrictedDeflationTateNegLayer, restrictedDeflationTateNegLayer]
  -- Coefficient naturality of `tateNegIsoHomology` over `G/V` for `φV`.
  have natI : (tateCohomologyFunctor i).map φV.hom
        ≫ (tateNegIsoHomology (Rep.subrepresentation
          (Rep.quotientToInvariants A' V.toSubgroup) SV' hV')
            i n hmn).hom
      = (tateNegIsoHomology (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)
            i n hmn).hom
        ≫ groupHomology.map (MonoidHom.id (G ⧸ V.toSubgroup)) φV.hom n := by
    have hnat := (TateCohomology.isoGroupHomology (R := k)
      (G := G ⧸ V.toSubgroup) i n hmn).hom.naturality φV.hom
    simp only [groupHomology.functor_map] at hnat
    first
      | exact hnat.symm
      | exact hnat
  -- Coefficient naturality of `tateNegIsoHomology` over `(G/V)/Q` for `subrepUDIso`.
  have natS : (tateNegIsoHomology (subrepUD h SU hU) i n hmn).inv
        ≫ (tateCohomologyFunctor i).map (subrepUDIso h hU hU' φU).hom
      = groupHomology.map
            (MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))
            (subrepUDIso h hU hU' φU).hom n
        ≫ (tateNegIsoHomology (subrepUD h SU' hU') i n hmn).inv := by
    have hnat := (TateCohomology.isoGroupHomology (R := k)
      (G := (G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup) i n hmn).inv.naturality
      (subrepUDIso h hU hU' φU).hom
    simp only [groupHomology.functor_map] at hnat
    first
      | exact hnat
      | exact hnat.symm
  -- Push the two `Θⁱ.map φ` factors across the presentation isos, then close with
  -- the homology-level layer naturality.
  simp only [Category.assoc]
  rw [reassoc_of% natI, natS,
      reassoc_of% (restrictedDeflationHomology_naturality_neg h hV hU hV' hU'
        hcompat hcompat' φV φU hφ n)]

/-- **Degree `i = -1` clause of the naturality square** for
`restrictedDeflationTransition` under the equivariant residual-layer iso `φ`
(`\label{cf:flexibility}`, part (a)).  Threaded through `restrictedCoeffNormKer`
(the `Submodule.mapQ` behind `restrictedDeflationTateNegOne`), mirroring
`FlexibleFamily.inclusion_naturality_negOne`. -/
-- blueprint.tex cf:flexibility (naturality of restrictedDeflationTransition under φ, degree -1)
theorem restrictedDeflationTransition_naturality_negOne (hi : (-1 : ℤ) ≤ -1) :
    (tateCohomologyFunctor (-1)).map φV.hom
        ≫ restrictedDeflationTransition h SV' SU' hV' hU' hcompat' (-1) hi
      = restrictedDeflationTransition h SV SU hV hU hcompat (-1) hi
          ≫ (tateCohomologyFunctor (-1)).map φU.hom := by
  classical
  -- Abbreviations for the four modified-homology presentation isos.
  set eV := modifiedHomologyZeroIsoTateNegOne
    (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV) with heV
  set eU := modifiedHomologyZeroIsoTateNegOne
    (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU) with heU
  set eV' := modifiedHomologyZeroIsoTateNegOne
    (Rep.subrepresentation (Rep.quotientToInvariants A' V.toSubgroup) SV' hV') with heV'
  set eU' := modifiedHomologyZeroIsoTateNegOne
    (Rep.subrepresentation (Rep.quotientToInvariants A' U.toSubgroup) SU' hU') with heU'
  -- The two transitions at `-1` reduce to `restrictedDeflationTateNegOne`.
  have htransA : restrictedDeflationTransition h SV SU hV hU hcompat (-1) hi
      = restrictedDeflationTateNegOne h SV SU hV hU hcompat :=
    restrictedDeflationTransition_negOne h SV SU hV hU hcompat hi
  have htransA' : restrictedDeflationTransition h SV' SU' hV' hU' hcompat' (-1) hi
      = restrictedDeflationTateNegOne h SV' SU' hV' hU' hcompat' :=
    restrictedDeflationTransition_negOne h SV' SU' hV' hU' hcompat' hi
  -- Conjugated (sandwiched) forms of the four constituent morphisms.
  have hΘV : (tateCohomologyFunctor (-1)).map φV.hom
      = eV.inv ≫ ModuleCat.ofHom (Submodule.mapQ _ _
          (coeffMapNormKer φV.hom) (coeffMapNormKer_augmentation_le φV.hom))
          ≫ eV'.hom :=
    FlexibleFamily.expand_conj eV eV' _ _ (tateNegOne_coeffMap_conj φV.hom)
  have hΘU : (tateCohomologyFunctor (-1)).map φU.hom
      = eU.inv ≫ ModuleCat.ofHom (Submodule.mapQ _ _
          (coeffMapNormKer φU.hom) (coeffMapNormKer_augmentation_le φU.hom))
          ≫ eU'.hom :=
    FlexibleFamily.expand_conj eU eU' _ _ (tateNegOne_coeffMap_conj φU.hom)
  have hRA : restrictedDeflationTateNegOne h SV SU hV hU hcompat
      = eV.inv ≫ ModuleCat.ofHom (Submodule.mapQ _ _
          (restrictedCoeffNormKer h SV SU hV hU hcompat)
          (restrictedCoeffNormKer_augmentation_le h SV SU hV hU hcompat)) ≫ eU.hom := rfl
  have hRA' : restrictedDeflationTateNegOne h SV' SU' hV' hU' hcompat'
      = eV'.inv ≫ ModuleCat.ofHom (Submodule.mapQ _ _
          (restrictedCoeffNormKer h SV' SU' hV' hU' hcompat')
          (restrictedCoeffNormKer_augmentation_le h SV' SU' hV' hU' hcompat')) ≫ eU'.hom := rfl
  -- Cancel the outer presentation isos and telescope.
  refine FlexibleFamily.cancel_conj eV eU' ?_
  rw [htransA, htransA', hΘV, hΘU, hRA, hRA']
  simp only [Category.assoc]
  erw [Iso.hom_inv_id_assoc eV, Iso.hom_inv_id_assoc eV', Iso.hom_inv_id_assoc eV,
    Iso.hom_inv_id_assoc eU]
  erw [Iso.hom_inv_id eU']
  erw [Category.comp_id, Category.comp_id]
  -- Reduced to equality of the composite norm-kernel `Submodule.mapQ`s, checked
  -- elementwise on the norm-kernel representatives.
  dsimp only [modifiedHomologyZero]
  simp only [← ModuleCat.ofHom_comp]
  apply ModuleCat.hom_ext
  simp only [ModuleCat.hom_ofHom]
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
  congr 1
  -- LHS: `restrictedCoeffNormKer A' (coeffMapNormKer φV x)`;
  -- RHS: `coeffMapNormKer φU (restrictedCoeffNormKer A x)`.  Equal by the
  -- intertwining hypothesis `hφ` on norm-kernel representatives.
  apply Subtype.ext
  rw [restrictedCoeffNormKer_coe, coeffMapNormKer_coe, coeffMapNormKer_coe,
    restrictedCoeffNormKer_coe]
  exact (hφ _).symm

/-- **Degrees `i ≤ -2` clause of the naturality square** for
`restrictedDeflationTransition` under the equivariant residual-layer iso `φ`
(`\label{cf:flexibility}`, part (a)).  Threaded through
`restrictedDeflationHomologyLE` (the homology core behind
`restrictedDeflationTateNeg`), mirroring `FlexibleFamily.inclusion_..._neg`. -/
-- blueprint.tex cf:flexibility (naturality of restrictedDeflationTransition under φ, degrees ≤ -2)
theorem restrictedDeflationTransition_naturality_neg (i : ℤ) (hi : i ≤ -1) (hi2 : i ≤ -2) :
    (tateCohomologyFunctor i).map φV.hom
        ≫ restrictedDeflationTransition h SV' SU' hV' hU' hcompat' i hi
      = restrictedDeflationTransition h SV SU hV hU hcompat i hi
          ≫ (tateCohomologyFunctor i).map φU.hom := by
  -- blueprint.tex cf:flexibility (naturality of restrictedDeflationTransition, φ, i ≤ -2)
  -- `n = (-i-1).toNat`, `hmn : i = -(n+1)`, `[NeZero n]` matching
  -- `restrictedDeflationTateNeg`.
  have hcast : ((-i - 1).toNat : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
  have hmn : i = -(((-i - 1).toNat : ℕ) + 1) := by push_cast [hcast]; omega
  have : NeZero ((-i - 1).toNat) := ⟨by omega⟩
  -- Both transitions at `i ≤ -2` reduce to `restrictedDeflationTateNeg`.
  rw [restrictedDeflationTransition_neg h SV SU hV hU hcompat i hi hi2,
      restrictedDeflationTransition_neg h SV' SU' hV' hU' hcompat' i hi hi2]
  -- Definitional unfolding of `restrictedDeflationTateNeg` into the two-step
  -- `layer ≫ transport` composite on both sides.
  have hnegdefA : restrictedDeflationTateNeg h SV SU hV hU hcompat i hi2
      = restrictedDeflationTateNegLayer h SV SU hV hU hcompat i ((-i - 1).toNat) hmn
        ≫ (restrictedInfTransTateIso h SU hU i).hom := rfl
  have hnegdefA' : restrictedDeflationTateNeg h SV' SU' hV' hU' hcompat' i hi2
      = restrictedDeflationTateNegLayer h SV' SU' hV' hU' hcompat' i ((-i - 1).toNat) hmn
        ≫ (restrictedInfTransTateIso h SU' hU' i).hom := rfl
  rw [hnegdefA, hnegdefA']
  -- Paste the layer square (left, child `-3-2`) and the transport square
  -- (right, child `-3-3`).  The `map(subrepUDIso) ≫ transport` junction unifies
  -- `(tateCohomologyFunctor).obj` with the bare `tateCohomology` only at default
  -- transparency, so the transport square is pasted via `congrArg` rather than
  -- `rw` (mirroring `inclusion_naturality_neg`).
  rw [reassoc_of% (restrictedDeflationTateNegLayer_naturality_neg h hV hU hV' hU'
      hcompat hcompat' φV φU hφ i ((-i - 1).toNat) hmn)]
  calc restrictedDeflationTateNegLayer h SV SU hV hU hcompat i ((-i - 1).toNat) hmn
          ≫ (tateCohomologyFunctor i).map (subrepUDIso h hU hU' φU).hom
          ≫ (restrictedInfTransTateIso h SU' hU' i).hom
        = restrictedDeflationTateNegLayer h SV SU hV hU hcompat i ((-i - 1).toNat) hmn
          ≫ ((restrictedInfTransTateIso h SU hU i).hom
            ≫ (tateCohomologyFunctor i).map φU.hom) :=
          congrArg (fun m => restrictedDeflationTateNegLayer h SV SU hV hU hcompat i
              ((-i - 1).toNat) hmn ≫ m)
            (restrictedInfTransTateIso_naturality h hU hU' φU i)
    _ = (restrictedDeflationTateNegLayer h SV SU hV hU hcompat i ((-i - 1).toNat) hmn
          ≫ (restrictedInfTransTateIso h SU hU i).hom)
          ≫ (tateCohomologyFunctor i).map φU.hom :=
          (Category.assoc _ _ _).symm

/-- **Naturality of `restrictedDeflationTransition` under an equivariant
residual-layer iso** (`\label{cf:flexibility}`, part (a)).  For `V ≤ U` open
normal and `i ≤ -1`, given equivariant `G/V`- and `G/U`-rep isos `φV, φU` of the
residual coefficient systems whose underlying `k`-linear maps intertwine the two
`restrictedNormTransition`s (hypothesis `hφ`), the square

  `Θⁱ(G/V, SV) --Θⁱ(φV)--> Θⁱ(G/V, SV')`
  `      |transition               |transition'`
  `Θⁱ(G/U, SU) --Θⁱ(φU)--> Θⁱ(G/U, SU')`

commutes.  Assembled from the two degree clauses by the same `i = -1 / i ≤ -2`
case split used to *define* `restrictedDeflationTransition`. -/
-- blueprint.tex cf:flexibility (naturality of restrictedDeflationTransition under φ, i ≤ -1)
theorem restrictedDeflationTransition_naturality (i : ℤ) (hi : i ≤ -1) :
    (tateCohomologyFunctor i).map φV.hom
        ≫ restrictedDeflationTransition h SV' SU' hV' hU' hcompat' i hi
      = restrictedDeflationTransition h SV SU hV hU hcompat i hi
          ≫ (tateCohomologyFunctor i).map φU.hom := by
  by_cases h1 : i = -1
  · subst h1
    exact restrictedDeflationTransition_naturality_negOne h hV hU hV' hU'
      hcompat hcompat' φV φU hφ hi
  · have hi2 : i ≤ -2 := by omega
    exact restrictedDeflationTransition_naturality_neg h hV hU hV' hU'
      hcompat hcompat' φV φU hφ i hi hi2

end RestrictedDeflTransitionNaturality

section RestrictedDeflTransitionNaturalityHom

/-!
### Naturality of `restrictedDeflationTransition` under an equivariant residual-layer *morphism*

The morphism (non-iso) analogue of `restrictedDeflationTransition_naturality`.
The iso-based version above builds a φ-induced middle iso `subrepUDIso` for the
`i ≤ -2` clause, so it genuinely needs `φ` to be an isomorphism.  Several
coefficient-functoriality consumers — notably the faithful `\UN` modified
deflation `unNormImageRepHom_comm_transition` (`UNFlexibilityLimitCoeffMap.lean`,
task `class-formations-6-1-3-1-1`) — supply only a plain equivariant coefficient
*morphism* `φV, φU` (e.g. the restricted norm image map `N_U(j)`), not an iso, so
we restate the same naturality square for morphisms.

The two ambient reps `A` (source) and `A'` (target) carry the residual submodule
systems `(SV, SU)` and `(SV', SU')`; `φV, φU` are equivariant coefficient
morphisms whose underlying `k`-linear maps intertwine the two
`restrictedNormTransition`s (hypothesis `hφ`).  The degree-`(-1)` clause is proved
verbatim from the iso proof (it never uses the inverse of `φ`); the `i ≤ -2`
clause is deferred to the proof child
`class-formations-6-1-3-1-1-1` (the morphism analogue of
`restrictedDeflationTransition_naturality_neg`, which needs a morphism version of
the φ-induced middle map `subrepUD` and its supporting layer/transport squares).
-/

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A A' : Rep k G}
  {V U : OpenNormalSubgroup G} (h : V ≤ U)
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]
  {SV : Submodule k (Rep.quotientToInvariants A V.toSubgroup)} {SU : Submodule k
    (Rep.quotientToInvariants A U.toSubgroup)}
  {SV' : Submodule k (Rep.quotientToInvariants A' V.toSubgroup)} {SU' : Submodule k
    (Rep.quotientToInvariants A' U.toSubgroup)}
  (hV : ∀ g, SV ≤ SV.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
  (hV' : ∀ g, SV' ≤ SV'.comap ((Rep.quotientToInvariants A' V.toSubgroup).ρ g))
  (hU' : ∀ g, SU' ≤ SU'.comap ((Rep.quotientToInvariants A' U.toSubgroup).ρ g))
  (hcompat : SV.map (layerNormTransition (A := A) h) ≤ SU)
  (hcompat' : SV'.map (layerNormTransition (A := A') h) ≤ SU')
  (φV : Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV ⟶
      Rep.subrepresentation (Rep.quotientToInvariants A' V.toSubgroup) SV' hV')
  (φU : Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU ⟶
      Rep.subrepresentation (Rep.quotientToInvariants A' U.toSubgroup) SU' hU')
  -- The intertwining hypothesis: `φ` commutes with the two restricted norm
  -- transitions at coefficient (subrep-carrier) level.
  (hφ : ∀ x, (φU).hom (restrictedNormTransition h SV SU hV hU hcompat x)
      = restrictedNormTransition h SV' SU' hV' hU' hcompat' ((φV).hom x))

include hφ

/-- **Degree `i = -1` clause of the naturality square** for
`restrictedDeflationTransition` under an equivariant residual-layer *morphism* `φ`
(`\label{cf:flexibility}`).  Verbatim copy of
`restrictedDeflationTransition_naturality_negOne` with `φ` a morphism (the
degree-`(-1)` argument never uses the inverse of `φ`). -/
-- blueprint.tex cf:flexibility (naturality of restrictedDeflationTransition under a φ-morphism,
-- degree -1)
theorem restrictedDeflationTransition_naturality_hom_negOne (hi : (-1 : ℤ) ≤ -1) :
    (tateCohomologyFunctor (-1)).map φV
        ≫ restrictedDeflationTransition h SV' SU' hV' hU' hcompat' (-1) hi
      = restrictedDeflationTransition h SV SU hV hU hcompat (-1) hi
          ≫ (tateCohomologyFunctor (-1)).map φU := by
  classical
  set eV := modifiedHomologyZeroIsoTateNegOne
    (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV) with heV
  set eU := modifiedHomologyZeroIsoTateNegOne
    (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU) with heU
  set eV' := modifiedHomologyZeroIsoTateNegOne
    (Rep.subrepresentation (Rep.quotientToInvariants A' V.toSubgroup) SV' hV') with heV'
  set eU' := modifiedHomologyZeroIsoTateNegOne
    (Rep.subrepresentation (Rep.quotientToInvariants A' U.toSubgroup) SU' hU') with heU'
  have htransA : restrictedDeflationTransition h SV SU hV hU hcompat (-1) hi
      = restrictedDeflationTateNegOne h SV SU hV hU hcompat :=
    restrictedDeflationTransition_negOne h SV SU hV hU hcompat hi
  have htransA' : restrictedDeflationTransition h SV' SU' hV' hU' hcompat' (-1) hi
      = restrictedDeflationTateNegOne h SV' SU' hV' hU' hcompat' :=
    restrictedDeflationTransition_negOne h SV' SU' hV' hU' hcompat' hi
  have hΘV : (tateCohomologyFunctor (-1)).map φV
      = eV.inv ≫ ModuleCat.ofHom (Submodule.mapQ _ _
          (coeffMapNormKer φV) (coeffMapNormKer_augmentation_le φV))
          ≫ eV'.hom :=
    FlexibleFamily.expand_conj eV eV' _ _ (tateNegOne_coeffMap_conj φV)
  have hΘU : (tateCohomologyFunctor (-1)).map φU
      = eU.inv ≫ ModuleCat.ofHom (Submodule.mapQ _ _
          (coeffMapNormKer φU) (coeffMapNormKer_augmentation_le φU))
          ≫ eU'.hom :=
    FlexibleFamily.expand_conj eU eU' _ _ (tateNegOne_coeffMap_conj φU)
  have hRA : restrictedDeflationTateNegOne h SV SU hV hU hcompat
      = eV.inv ≫ ModuleCat.ofHom (Submodule.mapQ _ _
          (restrictedCoeffNormKer h SV SU hV hU hcompat)
          (restrictedCoeffNormKer_augmentation_le h SV SU hV hU hcompat)) ≫ eU.hom := rfl
  have hRA' : restrictedDeflationTateNegOne h SV' SU' hV' hU' hcompat'
      = eV'.inv ≫ ModuleCat.ofHom (Submodule.mapQ _ _
          (restrictedCoeffNormKer h SV' SU' hV' hU' hcompat')
          (restrictedCoeffNormKer_augmentation_le h SV' SU' hV' hU' hcompat')) ≫ eU'.hom := rfl
  refine FlexibleFamily.cancel_conj eV eU' ?_
  rw [htransA, htransA', hΘV, hΘU, hRA, hRA']
  simp only [Category.assoc]
  erw [Iso.hom_inv_id_assoc eV, Iso.hom_inv_id_assoc eV', Iso.hom_inv_id_assoc eV,
    Iso.hom_inv_id_assoc eU]
  erw [Iso.hom_inv_id eU']
  erw [Category.comp_id, Category.comp_id]
  dsimp only [modifiedHomologyZero]
  simp only [← ModuleCat.ofHom_comp]
  apply ModuleCat.hom_ext
  simp only [ModuleCat.hom_ofHom]
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
  congr 1
  apply Subtype.ext
  rw [restrictedCoeffNormKer_coe, coeffMapNormKer_coe, coeffMapNormKer_coe,
    restrictedCoeffNormKer_coe]
  exact (hφ _).symm

/-! ### φ-morphism analogues of the `subrepUDIso` machinery (`i ≤ -2`)

The `i ≤ -2` iso proof builds a φ-induced middle *iso* `subrepUDIso` and pastes a
layer square and a transport square stated through it.  None of those steps use
the inverse of `φ`, so each has a near-verbatim morphism analogue below: the
middle iso becomes the middle *morphism* `subrepUDHom`, built with
`Functor.preimage` (fullness of `res e` needs no iso). -/

omit hφ

/-- Morphism analogue of `subrepUDResIso`: the φ-induced restricted-layer
morphism (before descending through the surjection `e =
  (QuotientGroup.quotientQuotientEquivQuotient V U h).symm`),
conjugating the coefficient morphism `φU` by the two restricted third-isomorphism
coefficient isos `restrictedInfTransCoeffIso`. -/
-- blueprint.tex cf:flexibility (naturality; φ-morphism middle map on restricted layer, i ≤ -2)
private noncomputable def subrepUDResHom :
    (Rep.resFunctor
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
        h).symm.toMonoidHom).obj
        (subrepUD h SU hU) ⟶
      (Rep.resFunctor
        (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
          h).symm.toMonoidHom).obj
        (subrepUD h SU' hU') :=
  (restrictedInfTransCoeffIso h SU hU).hom ≫ φU ≫ (restrictedInfTransCoeffIso h SU' hU').inv

attribute [implicit_reducible] subrepUDResHom

/-- **φ-induced middle morphism** `subrepUD SU ⟶ subrepUD SU'` (morphism analogue
of `subrepUDIso`).  Descent through the surjection `e =
  (QuotientGroup.quotientQuotientEquivQuotient V U h).symm`
of `subrepUDResHom`, using that `Rep.resFunctor e` is full (`Rep.full_res`); no
inverse of `φ` is used, so `Functor.preimage` suffices. -/
-- blueprint.tex cf:flexibility (naturality; φ-morphism middle map on subrepUD, i ≤ -2)
noncomputable def subrepUDHom :
    subrepUD h SU hU ⟶ subrepUD h SU' hU' :=
  haveI : (Rep.resFunctor
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
        h).symm.toMonoidHom).Full :=
    Rep.full_res (k := k) _
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm.surjective
  (Rep.resFunctor
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
      h).symm.toMonoidHom).preimage
    (subrepUDResHom h hU hU' φU)

attribute [implicit_reducible] subrepUDHom

omit [IsTopologicalGroup G] [CompactSpace G] [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- `res e` of the middle morphism `subrepUDHom` recovers `subrepUDResHom` by
construction (`Functor.map_preimage`, full `res e`). -/
lemma resFunctor_map_subrepUDHom :
    (Rep.resFunctor
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
        h).symm.toMonoidHom).map
        (subrepUDHom h hU hU' φU)
      = subrepUDResHom h hU hU' φU := by
  have : (Rep.resFunctor
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
        h).symm.toMonoidHom).Full :=
    Rep.full_res (k := k) _
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm.surjective
  simp only [subrepUDHom]
  exact (Rep.resFunctor
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
      h).symm.toMonoidHom).map_preimage _

omit [IsTopologicalGroup G] [CompactSpace G] [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- Morphism analogue of `restrictedInfTransCoeffLinearEquiv_subrepUDIso_hom`: on
the underlying `A`/`A'`-vectors `subrepUDHom` acts by `φU`. -/
-- blueprint.tex cf:flexibility (naturality; φ-morphism middle map on underlying vectors)
@[simp]
lemma restrictedInfTransCoeffLinearEquiv_subrepUDHom (v : (subrepUD h SU hU).V) :
    restrictedInfTransCoeffLinearEquiv h SU'
        ((subrepUDHom h hU hU' φU).hom v)
      = (φU).hom (restrictedInfTransCoeffLinearEquiv h SU v) := by
  have hmap : (subrepUDHom h hU hU' φU).hom v
      = (subrepUDResHom h hU hU' φU).hom v := by
    have h1 := resFunctor_map_subrepUDHom h hU hU' φU
    have h2 := congrArg (fun p => p.hom.toLinearMap) h1
    rw [Rep.resMap_hom_toLinearMap] at h2
    exact congrFun (congrArg DFunLike.coe h2) v
  rw [hmap]
  have hinv : ∀ w, restrictedInfTransCoeffLinearEquiv h SU'
        ((restrictedInfTransCoeffIso h SU' hU').inv.hom w) = w := by
    intro w
    rw [← restrictedInfTransCoeffIso_hom_hom_apply h (SU := SU') hU']
    exact congrArg
      (fun p : Rep.subrepresentation (Rep.quotientToInvariants A' U.toSubgroup) SU' hU' ⟶
          Rep.subrepresentation (Rep.quotientToInvariants A' U.toSubgroup) SU' hU' => p.hom w)
      (Iso.inv_hom_id (restrictedInfTransCoeffIso h SU' hU'))
  have hcomp : (subrepUDResHom h hU hU' φU).hom v
      = (restrictedInfTransCoeffIso h SU' hU').inv.hom
          ((φU).hom ((restrictedInfTransCoeffIso h SU hU).hom.hom v)) := rfl
  rw [hcomp, restrictedInfTransCoeffIso_hom_hom_apply, hinv]

omit [IsTopologicalGroup G] [CompactSpace G] [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- Morphism analogue of `subrepUDIso_restrictedInfTransCoeffIso` (Deliverable 3
transport-coefficient intertwining). -/
-- blueprint.tex cf:flexibility (naturality; φ-morphism middle map transport intertwining)
lemma subrepUDHom_restrictedInfTransCoeffIso :
    (Rep.resFunctor
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
        h).symm.toMonoidHom).map
        (subrepUDHom h hU hU' φU) ≫ (restrictedInfTransCoeffIso h SU' hU').hom
      = (restrictedInfTransCoeffIso h SU hU).hom ≫ φU := by
  rw [resFunctor_map_subrepUDHom]
  simp only [subrepUDResHom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

omit [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- Morphism analogue of `restrictedInfTransTateIso_naturality` (transport square
of the `i ≤ -2` naturality). -/
-- blueprint.tex cf:flexibility (naturality; transport square of restrictedInfTransTateIso for
-- φ-morphism, i ≤ -2)
lemma restrictedInfTransTateIso_naturality' (i : ℤ) :
    (tateCohomologyFunctor i).map (subrepUDHom h hU hU' φU)
        ≫ (restrictedInfTransTateIso h SU' hU' i).hom
      = (restrictedInfTransTateIso h SU hU i).hom
        ≫ (tateCohomologyFunctor i).map φU := by
  rw [restrictedInfTransTateIso, restrictedInfTransTateIso]
  exact CFT.Foundations.tateCohomologyIsoOfCompatiblePair_naturality
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm
    (restrictedInfTransCoeffIso h SU hU)
    (restrictedInfTransCoeffIso h SU' hU')
    (subrepUDHom h hU hU' φU) φU
    (subrepUDHom_restrictedInfTransCoeffIso h hU hU' φU) i

include hφ

/-- Morphism analogue of `subrepUDIso_restrictedCoeffNormLE` (Deliverable 2
layer-coefficient intertwining, uses `hφ`). -/
-- blueprint.tex cf:flexibility (naturality; φ-morphism middle map layer intertwining)
lemma subrepUDHom_restrictedCoeffNormLE :
    (Rep.quotientToCoinvariantsFunctor k (quotOfQuot V.toSubgroup U.toSubgroup)).map φV
        ≫ restrictedCoeffNormLE h SV' SU' hV' hU' hcompat'
      = restrictedCoeffNormLE h SV SU hV hU hcompat
          ≫ subrepUDHom h hU hU' φU := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine LinearMap.ext fun c => ?_
  refine Coinvariants.induction_on c fun x => ?_
  apply (restrictedInfTransCoeffLinearEquiv h SU').injective
  change restrictedInfTransCoeffLinearEquiv h SU'
        ((restrictedCoeffNormLE h SV' SU' hV' hU' hcompat').hom
          (Coinvariants.mk _ ((φV).hom x)))
      = restrictedInfTransCoeffLinearEquiv h SU'
        ((subrepUDHom h hU hU' φU).hom
          ((restrictedCoeffNormLE h SV SU hV hU hcompat).hom (Coinvariants.mk _ x)))
  rw [restrictedInfTransCoeffLinearEquiv_restrictedCoeffNormLE,
    restrictedInfTransCoeffLinearEquiv_subrepUDHom,
    restrictedInfTransCoeffLinearEquiv_restrictedCoeffNormLE, hφ]

/-- Morphism analogue of `restrictedDeflationHomology_naturality_neg`
(homology-level layer naturality for the `≤ -2` φ-square). -/
-- blueprint.tex cf:flexibility (layer deflation naturality under a φ-morphism on homology, i ≤ -2)
private theorem restrictedDeflationHomology_naturality_neg' (n : ℕ) :
    groupHomology.map (MonoidHom.id (G ⧸ V.toSubgroup)) φV n
        ≫ restrictedDeflationHomologyLE h SV' SU' hV' hU' hcompat' n
      = restrictedDeflationHomologyLE h SV SU hV hU hcompat n
        ≫ groupHomology.map
            (MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))
            (subrepUDHom h hU hU' φU) n := by
  rw [restrictedDeflationHomologyLE_as_map h SV' SU' hV' hU' hcompat',
      restrictedDeflationHomologyLE_as_map h SV SU hV hU hcompat]
  rw [← groupHomology.map_comp, ← groupHomology.map_comp]
  refine groupHomology.map_congr ?hf ?hφ n
  case hf =>
    simp only [MonoidHom.id_comp, MonoidHom.comp_id]
  case hφ =>
    refine LinearMap.ext fun x => ?_
    exact congrArg
      (fun m : (Rep.subrepresentation
        (Rep.quotientToInvariants A V.toSubgroup) SV hV).quotientToCoinvariants
            (quotOfQuot V.toSubgroup U.toSubgroup) ⟶ subrepUD h SU' hU' =>
          m.hom (Coinvariants.mk _ x))
      (subrepUDHom_restrictedCoeffNormLE h hV hU hV' hU' hcompat hcompat' φV φU hφ)

/-- Morphism analogue of `restrictedDeflationTateNegLayer_naturality_neg` (layer
half of the degree `i ≤ -2` naturality square for a φ-morphism). -/
-- blueprint.tex cf:flexibility (layer deflation naturality under a φ-morphism, i ≤ -2)
theorem restrictedDeflationTateNegLayer_naturality_neg'
    (i : ℤ) (n : ℕ) (hmn : i = -(n + 1)) [NeZero n] :
    (tateCohomologyFunctor i).map φV
        ≫ restrictedDeflationTateNegLayer h SV' SU' hV' hU' hcompat' i n hmn
      = restrictedDeflationTateNegLayer h SV SU hV hU hcompat i n hmn
        ≫ (tateCohomologyFunctor i).map (subrepUDHom h hU hU' φU) := by
  rw [restrictedDeflationTateNegLayer, restrictedDeflationTateNegLayer]
  have natI : (tateCohomologyFunctor i).map φV
        ≫ (tateNegIsoHomology (Rep.subrepresentation
          (Rep.quotientToInvariants A' V.toSubgroup) SV' hV')
            i n hmn).hom
      = (tateNegIsoHomology (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)
            i n hmn).hom
        ≫ groupHomology.map (MonoidHom.id (G ⧸ V.toSubgroup)) φV n := by
    have hnat := (TateCohomology.isoGroupHomology (R := k)
      (G := G ⧸ V.toSubgroup) i n hmn).hom.naturality φV
    simp only [groupHomology.functor_map] at hnat
    first
      | exact hnat.symm
      | exact hnat
  have natS : (tateNegIsoHomology (subrepUD h SU hU) i n hmn).inv
        ≫ (tateCohomologyFunctor i).map (subrepUDHom h hU hU' φU)
      = groupHomology.map
            (MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))
            (subrepUDHom h hU hU' φU) n
        ≫ (tateNegIsoHomology (subrepUD h SU' hU') i n hmn).inv := by
    have hnat := (TateCohomology.isoGroupHomology (R := k)
      (G := (G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup) i n hmn).inv.naturality
      (subrepUDHom h hU hU' φU)
    simp only [groupHomology.functor_map] at hnat
    first
      | exact hnat
      | exact hnat.symm
  simp only [Category.assoc]
  rw [reassoc_of% natI, natS,
      reassoc_of% (restrictedDeflationHomology_naturality_neg' h hV hU hV' hU'
        hcompat hcompat' φV φU hφ n)]

/-- **Degrees `i ≤ -2` clause of the naturality square** for
`restrictedDeflationTransition` under an equivariant residual-layer *morphism* `φ`
(`\label{cf:flexibility}`).  The morphism analogue of
`restrictedDeflationTransition_naturality_neg`, built through the φ-morphism middle
map `subrepUDHom` and its layer/transport squares
(`restrictedDeflationTateNegLayer_naturality_neg'`,
`restrictedInfTransTateIso_naturality'`); no inverse of `φ` is used. -/
-- blueprint.tex cf:flexibility (naturality of restrictedDeflationTransition under a φ-morphism, i ≤
-- -2)
theorem restrictedDeflationTransition_naturality_hom_neg (i : ℤ) (hi : i ≤ -1) (hi2 : i ≤ -2) :
    (tateCohomologyFunctor i).map φV
        ≫ restrictedDeflationTransition h SV' SU' hV' hU' hcompat' i hi
      = restrictedDeflationTransition h SV SU hV hU hcompat i hi
          ≫ (tateCohomologyFunctor i).map φU := by
  -- blueprint.tex cf:flexibility (naturality of restrictedDeflationTransition, φ-morphism, i ≤ -2)
  have hcast : ((-i - 1).toNat : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
  have hmn : i = -(((-i - 1).toNat : ℕ) + 1) := by push_cast [hcast]; omega
  have : NeZero ((-i - 1).toNat) := ⟨by omega⟩
  rw [restrictedDeflationTransition_neg h SV SU hV hU hcompat i hi hi2,
      restrictedDeflationTransition_neg h SV' SU' hV' hU' hcompat' i hi hi2]
  have hnegdefA : restrictedDeflationTateNeg h SV SU hV hU hcompat i hi2
      = restrictedDeflationTateNegLayer h SV SU hV hU hcompat i ((-i - 1).toNat) hmn
        ≫ (restrictedInfTransTateIso h SU hU i).hom := rfl
  have hnegdefA' : restrictedDeflationTateNeg h SV' SU' hV' hU' hcompat' i hi2
      = restrictedDeflationTateNegLayer h SV' SU' hV' hU' hcompat' i ((-i - 1).toNat) hmn
        ≫ (restrictedInfTransTateIso h SU' hU' i).hom := rfl
  rw [hnegdefA, hnegdefA']
  rw [reassoc_of% (restrictedDeflationTateNegLayer_naturality_neg' h hV hU hV' hU'
      hcompat hcompat' φV φU hφ i ((-i - 1).toNat) hmn)]
  calc restrictedDeflationTateNegLayer h SV SU hV hU hcompat i ((-i - 1).toNat) hmn
          ≫ (tateCohomologyFunctor i).map (subrepUDHom h hU hU' φU)
          ≫ (restrictedInfTransTateIso h SU' hU' i).hom
        = restrictedDeflationTateNegLayer h SV SU hV hU hcompat i ((-i - 1).toNat) hmn
          ≫ ((restrictedInfTransTateIso h SU hU i).hom
            ≫ (tateCohomologyFunctor i).map φU) :=
          congrArg (fun m => restrictedDeflationTateNegLayer h SV SU hV hU hcompat i
              ((-i - 1).toNat) hmn ≫ m)
            (restrictedInfTransTateIso_naturality' h hU hU' φU i)
    _ = (restrictedDeflationTateNegLayer h SV SU hV hU hcompat i ((-i - 1).toNat) hmn
          ≫ (restrictedInfTransTateIso h SU hU i).hom)
          ≫ (tateCohomologyFunctor i).map φU :=
          (Category.assoc _ _ _).symm

/-- **Naturality of `restrictedDeflationTransition` under an equivariant
residual-layer morphism** (`\label{cf:flexibility}`).  Morphism (non-iso) analogue
of `restrictedDeflationTransition_naturality`.  For `V ≤ U` open normal and
`i ≤ -1`, given equivariant `G/V`- and `G/U`-rep morphisms `φV, φU` of the
residual coefficient systems whose underlying `k`-linear maps intertwine the two
`restrictedNormTransition`s (hypothesis `hφ`), the square

  `Θⁱ(G/V, SV) --Θⁱ(φV)--> Θⁱ(G/V, SV')`
  `      |transition               |transition'`
  `Θⁱ(G/U, SU) --Θⁱ(φU)--> Θⁱ(G/U, SU')`

commutes.  Assembled from the two degree clauses by the same `i = -1 / i ≤ -2`
case split used to *define* `restrictedDeflationTransition`. -/
-- blueprint.tex cf:flexibility (naturality of restrictedDeflationTransition under a φ-morphism, i ≤
-- -1)
theorem restrictedDeflationTransition_naturality_hom (i : ℤ) (hi : i ≤ -1) :
    (tateCohomologyFunctor i).map φV
        ≫ restrictedDeflationTransition h SV' SU' hV' hU' hcompat' i hi
      = restrictedDeflationTransition h SV SU hV hU hcompat i hi
          ≫ (tateCohomologyFunctor i).map φU := by
  by_cases h1 : i = -1
  · subst h1
    exact restrictedDeflationTransition_naturality_hom_negOne h hV hU hV' hU'
      hcompat hcompat' φV φU hφ hi
  · have hi2 : i ≤ -2 := by omega
    exact restrictedDeflationTransition_naturality_hom_neg h hV hU hV' hU'
      hcompat hcompat' φV φU hφ i hi hi2

end RestrictedDeflTransitionNaturalityHom

/-!
### Multi-ambient generalization of the compatible restricted SES machinery

The single-ambient `CompatibleRestrictedSES` above forces all three SES positions
to be invariant submodules of *one* fixed layer `Rep.quotientToInvariants A ·`.  Some compatible
sequences the flexible-family development needs are morphisms of SES whose three
terms are subrepresentations of **three different** ambient reps — most notably
the faithful `\UN`-surjectivity SES
`0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0` (`unSurjColumn_shortExact`), whose
quotient term `\UN_U(A'')` lives over `A''` while its sub and middle terms live
over `A`.

`CompatibleRestrictedSES'` records, per position `m ∈ {1,2,3}`, its own ambient
rep `Aₘ : Rep k G` with invariant submodules `SVₘ ⊆ Rep.quotientToInvariants Aₘ V`,
`SUₘ ⊆ Rep.quotientToInvariants Aₘ U`, the per-position norm-transition compatibility
`(SVₘ).map (layerNormTransition (A := Aₘ) h) ≤ SUₘ` (unchanged, over `Aₘ`), the
two SESs of `Rep.subrepresentation`s over `G/V` and `G/U` (whose objects may now
cross ambient reps — they are objects of one category `Rep k (G/·)` regardless),
and the two naturality squares `natf`/`natg` for `restrictedNormTransition`
across positions.  The single-ambient structure is the special case
`A₁ = A₂ = A₃`; it is kept untouched above.

Statements only here: the generalized law `restrictedTateδ_comp_deflationTransition'`
(δ commutes with the position-1 and position-3 `restrictedDeflationTransition`
legs over their own ambient reps) is stated with its proof deferred to the proof
child `class-formations-2-flexfamily-restricted-ses-multiambient-1`, mirroring
the single-ambient `restrictedTateδ_comp_deflationTransition` above.
-/
section RestrictedTateδSquareMulti

open CategoryTheory Representation

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A₁ A₂ A₃ : Rep k G}

/-- **A compatible short exact sequence of restricted layers, with per-position
ambient reps** (`\label{cf:flexibility}` / `profinite-cohom:deflation` (i)).
Generalizes `CompatibleRestrictedSES`: position `m ∈ {1,2,3}` carries its own
ambient rep `Aₘ` (all supplied as the implicit `{A₁ A₂ A₃ : Rep k G}` of the
surrounding section), with an invariant submodule `SVₘ ⊆ Rep.quotientToInvariants Aₘ V` and
`SUₘ ⊆ Rep.quotientToInvariants Aₘ U`, the per-position norm-transition compatibility
`(SVₘ).map (layerNormTransition (A := Aₘ) h) ≤ SUₘ`, the two short exact
sequences of `Rep.subrepresentation`s over `G/V` and `G/U` (objects may cross
ambient reps), and the two naturality squares `natf`/`natg` for
`restrictedNormTransition` between positions.  The single-ambient
`CompatibleRestrictedSES` is the case `A₁ = A₂ = A₃`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (compatible SES of restricted layers, per-position ambient reps A₁,A₂,A₃)
structure CompatibleRestrictedSES' {V U : OpenNormalSubgroup G} (h : V ≤ U)
    [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] where
  /-- The invariant submodule of `A₁^V` at position 1. -/
  SV₁ : Submodule k (Rep.quotientToInvariants A₁ V.toSubgroup)
  /-- The invariant submodule of `A₂^V` at position 2. -/
  SV₂ : Submodule k (Rep.quotientToInvariants A₂ V.toSubgroup)
  /-- The invariant submodule of `A₃^V` at position 3. -/
  SV₃ : Submodule k (Rep.quotientToInvariants A₃ V.toSubgroup)
  /-- The invariant submodule of `A₁^U` at position 1. -/
  SU₁ : Submodule k (Rep.quotientToInvariants A₁ U.toSubgroup)
  /-- The invariant submodule of `A₂^U` at position 2. -/
  SU₂ : Submodule k (Rep.quotientToInvariants A₂ U.toSubgroup)
  /-- The invariant submodule of `A₃^U` at position 3. -/
  SU₃ : Submodule k (Rep.quotientToInvariants A₃ U.toSubgroup)
  hV₁ : ∀ g, SV₁ ≤ SV₁.comap ((Rep.quotientToInvariants A₁ V.toSubgroup).ρ g)
  hV₂ : ∀ g, SV₂ ≤ SV₂.comap ((Rep.quotientToInvariants A₂ V.toSubgroup).ρ g)
  hV₃ : ∀ g, SV₃ ≤ SV₃.comap ((Rep.quotientToInvariants A₃ V.toSubgroup).ρ g)
  hU₁ : ∀ g, SU₁ ≤ SU₁.comap ((Rep.quotientToInvariants A₁ U.toSubgroup).ρ g)
  hU₂ : ∀ g, SU₂ ≤ SU₂.comap ((Rep.quotientToInvariants A₂ U.toSubgroup).ρ g)
  hU₃ : ∀ g, SU₃ ≤ SU₃.comap ((Rep.quotientToInvariants A₃ U.toSubgroup).ρ g)
  hcompat₁ : SV₁.map (layerNormTransition (A := A₁) h) ≤ SU₁
  hcompat₂ : SV₂.map (layerNormTransition (A := A₂) h) ≤ SU₂
  hcompat₃ : SV₃.map (layerNormTransition (A := A₃) h) ≤ SU₃
  /-- The `G/V`-layer SES maps between the restricted subrepresentations (which
  may cross ambient reps `A₁ → A₂ → A₃`). -/
  fV : Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup) SV₁ hV₁ ⟶
    Rep.subrepresentation (Rep.quotientToInvariants A₂ V.toSubgroup) SV₂ hV₂
  gV : Rep.subrepresentation (Rep.quotientToInvariants A₂ V.toSubgroup) SV₂ hV₂ ⟶
    Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) SV₃ hV₃
  zeroV : fV ≫ gV = 0
  shortExactV : (ShortComplex.mk fV gV zeroV).ShortExact
  -- NOTE (Option A, task `class-formations-un-residual-source-layer-cohtrivial-reformulate-1`).
  -- The former `shortExactVQ` field (short-exactness of the source SES after
  -- `Q`-invariants) has been REMOVED from this structure.  It is NOT derivable
  -- from `shortExactV` — right-exactness of `(gV)^Q` is an `H¹(Q, subrep_V₁)`-type
  -- obstruction that FAILS in general (concrete counterexample:
  -- `k = ℤ`, `G = ℤ/2`, `V = ⊥`, giving `H¹(ℤ/2, ℤ_sign) = ℤ/2 ≠ 0`; see the
  -- reformulate task).  It holds only under a genuine `Q`-cohomological-triviality
  -- hypothesis on the source layers (in `dual:abstract` supplied by divisibility ⇒
  -- `ℤ`-injectivity of the universal norms, blueprint `\label{cf:tate-les-lc-surj}`).
  -- To avoid burdening the many `≤ -1` δ-naturality consumers of
  -- `CompatibleRestrictedSES'` — which do NOT use the `Q`-invariants
  -- short-exactness — the datum is now passed as an EXPLICIT argument
  -- (`CompatibleRestrictedSES'.QShortExact D`) only to the degree-0 `Q`-seam
  -- machinery (`restrictedNormSnakeHomQ''` etc.), supplied at the site where the
  -- coh-triviality hypothesis is in force (`unSurjColumn_shortExactQ`).
  /-- The `G/U`-layer SES maps between the restricted subrepresentations. -/
  fU : Rep.subrepresentation (Rep.quotientToInvariants A₁ U.toSubgroup) SU₁ hU₁ ⟶
    Rep.subrepresentation (Rep.quotientToInvariants A₂ U.toSubgroup) SU₂ hU₂
  gU : Rep.subrepresentation (Rep.quotientToInvariants A₂ U.toSubgroup) SU₂ hU₂ ⟶
    Rep.subrepresentation (Rep.quotientToInvariants A₃ U.toSubgroup) SU₃ hU₃
  zeroU : fU ≫ gU = 0
  shortExactU : (ShortComplex.mk fU gU zeroU).ShortExact
  /-- Naturality of `fV`/`fU` w.r.t. the restricted norm transitions on positions
  1 and 2 (each over its own ambient rep): the morphism of SES commutes with the
  vertical deflation legs. -/
  natf : (restrictedNormTransition h SV₂ SU₂ hV₂ hU₂ hcompat₂).comp fV.hom.toLinearMap
    = fU.hom.toLinearMap.comp (restrictedNormTransition h SV₁ SU₁ hV₁ hU₁ hcompat₁)
  /-- Naturality of `gV`/`gU` w.r.t. the restricted norm transitions on positions
  2 and 3. -/
  natg : (restrictedNormTransition h SV₃ SU₃ hV₃ hU₃ hcompat₃).comp gV.hom.toLinearMap
    = gU.hom.toLinearMap.comp (restrictedNormTransition h SV₂ SU₂ hV₂ hU₂ hcompat₂)

/-! ### The multi-ambient `CompatibleRestrictedSES'` supporting machinery

The per-position analogue of the single-ambient `CompatibleRestrictedSES`
namespace.  Every intermediate object is taken over its own ambient rep
`A₁`/`A₂`/`A₃`; the constructions that never compare `A`-vectors across positions
(the transported `subrepUD` SES, its short-exactness, and the transport-iso
δ-naturality) go through verbatim, while the two homology-core lemmas that require
the cross-position `A`-vector coefficient-naturality bridge are deferred to proof
children. -/
namespace CompatibleRestrictedSES'

variable {V U : OpenNormalSubgroup G} {h : V ≤ U}
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]

/-- **The `Q`-invariants short-exactness datum of the source SES of `D`**
(`Q := quotOfQuot V U = U/V`).  This is the type of the datum formerly recorded
as the `shortExactVQ` field: short-exactness of `ShortComplex.mk D.fV D.gV D.zeroV`
after applying `Rep.quotientToInvariantsFunctor Q`.  It is NOT derivable from
`D.shortExactV` (right-exactness of `(gV)^Q` is an `H¹(Q, subrep_V₁)`-type
obstruction that fails in general), so it is now supplied as an explicit argument
to the degree-0 `Q`-seam machinery only, where the coh-triviality hypothesis is
in force. -/
-- blueprint.tex cf:tate-les-lc(i) (Q-invariants short-exactness datum, explicit argument)
def QShortExact
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) : Prop :=
  ((ShortComplex.mk D.fV D.gV D.zeroV).map
    (Rep.quotientToInvariantsFunctor (k := k)
      (quotOfQuot V.toSubgroup U.toSubgroup))).ShortExact

/-- The transported sub-object map `subrepUD₁ ⟶ subrepUD₂` over `(G/V)/Q`
(per-position ambient reps; mirror of `CompatibleRestrictedSES.subrepUDf`). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
noncomputable def subrepUDf (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    subrepUD h D.SU₁ D.hU₁ ⟶ subrepUD h D.SU₂ D.hU₂ :=
  Rep.liftHomOfSurj
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm.toMonoidHom
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm.surjective
    ((restrictedInfTransCoeffIso h D.SU₁ D.hU₁).hom ≫ D.fU
      ≫ (restrictedInfTransCoeffIso h D.SU₂ D.hU₂).inv)

attribute [implicit_reducible] subrepUDf

/-- The transported quotient map `subrepUD₂ ⟶ subrepUD₃` over `(G/V)/Q`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
noncomputable def subrepUDg (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    subrepUD h D.SU₂ D.hU₂ ⟶ subrepUD h D.SU₃ D.hU₃ :=
  Rep.liftHomOfSurj
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm.toMonoidHom
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm.surjective
    ((restrictedInfTransCoeffIso h D.SU₂ D.hU₂).hom ≫ D.gU
      ≫ (restrictedInfTransCoeffIso h D.SU₃ D.hU₃).inv)

attribute [implicit_reducible] subrepUDg

set_option backward.isDefEq.respectTransparency.types false in
/-- `res e` of `subrepUDf` is `φ₁ ≫ D.fU ≫ φ₂⁻¹`. -/
lemma subrepUDf_resFunctor_map (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    (Rep.resFunctor
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
        h).symm.toMonoidHom).map
        D.subrepUDf
      = (restrictedInfTransCoeffIso h D.SU₁ D.hU₁).hom ≫ D.fU
        ≫ (restrictedInfTransCoeffIso h D.SU₂ D.hU₂).inv := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  rw [Rep.resMap_hom_toLinearMap]
  simp only [subrepUDf, Rep.liftHomOfSurj_toLinearMap]

set_option backward.isDefEq.respectTransparency.types false in
/-- `res e` of `subrepUDg` is `φ₂ ≫ D.gU ≫ φ₃⁻¹`. -/
lemma subrepUDg_resFunctor_map (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    (Rep.resFunctor
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
        h).symm.toMonoidHom).map
        D.subrepUDg
      = (restrictedInfTransCoeffIso h D.SU₂ D.hU₂).hom ≫ D.gU
        ≫ (restrictedInfTransCoeffIso h D.SU₃ D.hU₃).inv := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  rw [Rep.resMap_hom_toLinearMap]
  simp only [subrepUDg, Rep.liftHomOfSurj_toLinearMap]

/-- Intertwining of `subrepUDf` with `D.fU`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
theorem restrictedInfTransCoeffIso_intertwines_fU
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    (Rep.resFunctor
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
        h).symm.toMonoidHom).map
          D.subrepUDf
        ≫ (restrictedInfTransCoeffIso h D.SU₂ D.hU₂).hom
      = (restrictedInfTransCoeffIso h D.SU₁ D.hU₁).hom ≫ D.fU := by
  rw [D.subrepUDf_resFunctor_map, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- Intertwining of `subrepUDg` with `D.gU`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
theorem restrictedInfTransCoeffIso_intertwines_gU
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    (Rep.resFunctor
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
        h).symm.toMonoidHom).map
          D.subrepUDg
        ≫ (restrictedInfTransCoeffIso h D.SU₃ D.hU₃).hom
      = (restrictedInfTransCoeffIso h D.SU₂ D.hU₂).hom ≫ D.gU := by
  rw [D.subrepUDg_resFunctor_map, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- `subrepUDf ≫ subrepUDg = 0`. -/
lemma subrepUDf_comp_subrepUDg
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    D.subrepUDf ≫ D.subrepUDg = 0 := by
  apply (Rep.resFunctor
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
      h).symm.toMonoidHom).map_injective
  rw [Functor.map_comp, Functor.map_zero, D.subrepUDf_resFunctor_map,
    D.subrepUDg_resFunctor_map]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  slice_lhs 2 3 => rw [D.zeroU]
  rw [Limits.zero_comp, Limits.comp_zero]

/-- **The intermediate `subrepUD` short complex over `(G/V)/Q`** (per-position). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
noncomputable def subrepUDShortComplex
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    ShortComplex (Rep k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)) :=
  ShortComplex.mk D.subrepUDf D.subrepUDg D.subrepUDf_comp_subrepUDg

attribute [implicit_reducible] subrepUDShortComplex

/-- **The intermediate `subrepUD` sequence over `(G/V)/Q` is short exact.** -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
theorem subrepUDShortComplex_shortExact
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    (D.subrepUDShortComplex).ShortExact := by
  set F := Rep.resFunctor (k := k)
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm.toMonoidHom
    with hF
  have Θ : (D.subrepUDShortComplex).map F ≅ ShortComplex.mk D.fU D.gU D.zeroU :=
    ShortComplex.isoMk
      (restrictedInfTransCoeffIso h D.SU₁ D.hU₁)
      (restrictedInfTransCoeffIso h D.SU₂ D.hU₂)
      (restrictedInfTransCoeffIso h D.SU₃ D.hU₃)
      (by
        change (restrictedInfTransCoeffIso h D.SU₁ D.hU₁).hom ≫ D.fU
          = F.map D.subrepUDf ≫ (restrictedInfTransCoeffIso h D.SU₂ D.hU₂).hom
        exact (D.restrictedInfTransCoeffIso_intertwines_fU).symm)
      (by
        change (restrictedInfTransCoeffIso h D.SU₂ D.hU₂).hom ≫ D.gU
          = F.map D.subrepUDg ≫ (restrictedInfTransCoeffIso h D.SU₃ D.hU₃).hom
        exact (D.restrictedInfTransCoeffIso_intertwines_gU).symm)
  have hmapSE : ((D.subrepUDShortComplex).map F).ShortExact :=
    (ShortComplex.shortExact_iff_of_iso Θ).mpr D.shortExactU
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · exact (D.subrepUDShortComplex.exact_map_iff_of_faithful F).mp hmapSE.exact
  · have hmf : Mono (F.map (D.subrepUDShortComplex).f) := hmapSE.mono_f
    exact F.mono_of_mono_map hmf
  · have hef : Epi (F.map (D.subrepUDShortComplex).g) := hmapSE.epi_g
    exact F.epi_of_epi_map hef

/-! #### The per-position deflation coefficient morphisms and δ-commutation

Multi-ambient analogue of the single-ambient
`restrictedDeflCoeffFamily_naturality`/`coeff₁₂₃`/`coeff_naturality_f`/`_g`
machinery.  The bridge lemma below is generalized to two positions `a`/`b` over
**different** ambient reps `Aa`/`Ab`: the a-side value lives over `Aa`, the
b-side value over `Ab`, and the final `A`-vector comparison happens on the b-side
(over `Ab`).  Each `A`-vector comparison stays internally consistent per position,
so the argument goes through verbatim. -/

-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (bridge: natf/natg ⟹ naturality of the deflation coefficient family;
--    per-position ambient reps Aa, Ab)
/-- **Bridge lemma (per-position ambient reps): naturality of the restricted
deflation coefficient family.** -/
private lemma restrictedDeflCoeffFamily_naturality'
    {Aa Ab : Rep k G}
    (SVa : Submodule k (Rep.quotientToInvariants Aa V.toSubgroup))
    (SVb : Submodule k (Rep.quotientToInvariants Ab V.toSubgroup))
    (SUa : Submodule k (Rep.quotientToInvariants Aa U.toSubgroup))
    (SUb : Submodule k (Rep.quotientToInvariants Ab U.toSubgroup))
    (hVa : ∀ g, SVa ≤ SVa.comap ((Rep.quotientToInvariants Aa V.toSubgroup).ρ g))
    (hVb : ∀ g, SVb ≤ SVb.comap ((Rep.quotientToInvariants Ab V.toSubgroup).ρ g))
    (hUa : ∀ g, SUa ≤ SUa.comap ((Rep.quotientToInvariants Aa U.toSubgroup).ρ g))
    (hUb : ∀ g, SUb ≤ SUb.comap ((Rep.quotientToInvariants Ab U.toSubgroup).ρ g))
    (hca : SVa.map (layerNormTransition (A := Aa) h) ≤ SUa)
    (hcb : SVb.map (layerNormTransition (A := Ab) h) ≤ SUb)
    (fV : Rep.subrepresentation (Rep.quotientToInvariants Aa V.toSubgroup) SVa hVa ⟶
      Rep.subrepresentation (Rep.quotientToInvariants Ab V.toSubgroup) SVb hVb)
    (fU : Rep.subrepresentation (Rep.quotientToInvariants Aa U.toSubgroup) SUa hUa ⟶
      Rep.subrepresentation (Rep.quotientToInvariants Ab U.toSubgroup) SUb hUb)
    (fUD : subrepUD h SUa hUa ⟶ subrepUD h SUb hUb)
    (hnat : (restrictedNormTransition h SVb SUb hVb hUb hcb).comp fV.hom.toLinearMap
      = fU.hom.toLinearMap.comp (restrictedNormTransition h SVa SUa hVa hUa hca))
    (hfUD : (Rep.resFunctor
          (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
            h).symm.toMonoidHom).map fUD
        = (restrictedInfTransCoeffIso h SUa hUa).hom ≫ fU
          ≫ (restrictedInfTransCoeffIso h SUb hUb).inv) :
    fV ≫ (Rep.toCoinvariantsMkQ
            (Rep.subrepresentation (Rep.quotientToInvariants Ab V.toSubgroup) SVb hVb)
            (quotOfQuot V.toSubgroup U.toSubgroup)
          ≫ (Rep.resFunctor
              (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))).map
              (restrictedCoeffNormLE h SVb SUb hVb hUb hcb))
      = (Rep.toCoinvariantsMkQ
            (Rep.subrepresentation (Rep.quotientToInvariants Aa V.toSubgroup) SVa hVa)
            (quotOfQuot V.toSubgroup U.toSubgroup)
          ≫ (Rep.resFunctor
              (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))).map
              (restrictedCoeffNormLE h SVa SUa hVa hUa hca))
        ≫ (Rep.resFunctor
            ((MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).comp
              (QuotientGroup.mk'
                (quotOfQuot V.toSubgroup U.toSubgroup)))).map fUD := by
  apply Rep.hom_ext
  ext x
  change (restrictedCoeffNormLE h SVb SUb hVb hUb hcb).hom
        (Coinvariants.mk _ (fV.hom x))
      = fUD.hom ((restrictedCoeffNormLE h SVa SUa hVa hUa hca).hom
          (Coinvariants.mk _ x))
  set wa := (restrictedCoeffNormLE h SVa SUa hVa hUa hca).hom (Coinvariants.mk _ x)
    with hwa
  have hUDlin : fUD.hom.toLinearMap
      = ((restrictedInfTransCoeffIso h SUa hUa).hom ≫ fU
          ≫ (restrictedInfTransCoeffIso h SUb hUb).inv).hom.toLinearMap := by
    have hc := congrArg (fun m => m.hom.toLinearMap) hfUD
    rwa [Rep.resMap_hom_toLinearMap] at hc
  have hUDx : fUD.hom wa
      = (restrictedInfTransCoeffIso h SUb hUb).inv.hom
          (fU.hom ((restrictedInfTransCoeffIso h SUa hUa).hom.hom wa)) := by
    have h2 := LinearMap.congr_fun hUDlin wa
    simp only [Rep.hom_comp_toLinearMap, LinearMap.comp_apply,
      Representation.IntertwiningMap.toLinearMap_apply] at h2
    exact h2
  rw [hUDx]
  have hφa : (restrictedInfTransCoeffIso h SUa hUa).hom.hom wa
      = restrictedNormTransition h SVa SUa hVa hUa hca x := by
    apply Subtype.ext
    apply Subtype.ext
    simp only [restrictedInfTransCoeffIso]
    change ((wa.val : Rep.quotientToInvariants Aa V.toSubgroup) : Aa)
      = ((layerNormTransition (A := Aa) h (x : Rep.quotientToInvariants Aa V.toSubgroup)
            : Rep.quotientToInvariants Aa U.toSubgroup) : Aa)
    have hwv : ((wa.val : Rep.quotientToInvariants Aa V.toSubgroup) : Aa)
        = ((normEndo (Rep.quotientToInvariants Aa V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup)
            (x : Rep.quotientToInvariants Aa V.toSubgroup) : Rep.quotientToInvariants Aa
              V.toSubgroup) : Aa) := by
      rw [hwa]
      exact congrArg (fun t : (Rep.quotientToInvariants Aa V.toSubgroup).V => (t : Aa))
        (restrictedCoeffNormLE_coe h SVa SUa hVa hUa hca x)
    rw [hwv, normEndo_quotOfQuot_coe]
  rw [hφa]
  have hnatx := LinearMap.congr_fun hnat x
  simp only [LinearMap.comp_apply,
    Representation.IntertwiningMap.toLinearMap_apply] at hnatx
  rw [← hnatx]
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  have hLA : ((((restrictedCoeffNormLE h SVb SUb hVb hUb hcb).hom
            (Coinvariants.mk _ (fV.hom x))).val : Rep.quotientToInvariants Ab V.toSubgroup) : Ab)
      = ((layerNormTransition (A := Ab) h (fV.hom x : Rep.quotientToInvariants Ab V.toSubgroup)
            : Rep.quotientToInvariants Ab U.toSubgroup) : Ab) := by
    have h1 := congrArg (fun t : (Rep.quotientToInvariants Ab V.toSubgroup).V => (t : Ab))
      (restrictedCoeffNormLE_coe h SVb SUb hVb hUb hcb (fV.hom x))
    rw [h1, normEndo_quotOfQuot_coe]
  have hRA : ((((restrictedInfTransCoeffIso h SUb hUb).inv.hom
            (restrictedNormTransition h SVb SUb hVb hUb hcb (fV.hom x))).val
              : Rep.quotientToInvariants Ab V.toSubgroup) : Ab)
      = ((layerNormTransition (A := Ab) h (fV.hom x : Rep.quotientToInvariants Ab V.toSubgroup)
            : Rep.quotientToInvariants Ab U.toSubgroup) : Ab) := by
    have hpres : ∀ w : (subrepUD h SUb hUb).V,
        (((restrictedInfTransCoeffIso h SUb hUb).hom.hom w : Rep.quotientToInvariants Ab
          U.toSubgroup) : Ab)
          = ((w.val : Rep.quotientToInvariants Ab V.toSubgroup) : Ab) := by
      intro w
      simp only [restrictedInfTransCoeffIso]
      rfl
    have hround : (restrictedInfTransCoeffIso h SUb hUb).hom.hom
          ((restrictedInfTransCoeffIso h SUb hUb).inv.hom
            (restrictedNormTransition h SVb SUb hVb hUb hcb (fV.hom x)))
        = restrictedNormTransition h SVb SUb hVb hUb hcb (fV.hom x) := by
      have h4 := congrArg (fun m => m
        (restrictedNormTransition h SVb SUb hVb hUb hcb (fV.hom x)))
        (restrictedInfTransCoeffIso h SUb hUb).inv_hom_id
      simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h4
    rw [← hpres ((restrictedInfTransCoeffIso h SUb hUb).inv.hom
      (restrictedNormTransition h SVb SUb hVb hUb hcb (fV.hom x))), hround,
      restrictedNormTransition_coe]
  rw [hLA, hRA]

/-- Position-1 per-position deflation coefficient morphism (over `A₁`). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
noncomputable def coeff₁ (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup) D.SV₁ D.hV₁ ⟶
      Rep.res (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))
        (subrepUD h D.SU₁ D.hU₁) :=
  Rep.toCoinvariantsMkQ (Rep.subrepresentation
    (Rep.quotientToInvariants A₁ V.toSubgroup) D.SV₁ D.hV₁)
      (quotOfQuot V.toSubgroup U.toSubgroup)
    ≫ (Rep.resFunctor (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))).map
        (restrictedCoeffNormLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁)

attribute [implicit_reducible] coeff₁

/-- Position-2 per-position deflation coefficient morphism (over `A₂`). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
noncomputable def coeff₂ (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    Rep.subrepresentation (Rep.quotientToInvariants A₂ V.toSubgroup) D.SV₂ D.hV₂ ⟶
      Rep.res (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))
        (subrepUD h D.SU₂ D.hU₂) :=
  Rep.toCoinvariantsMkQ (Rep.subrepresentation
    (Rep.quotientToInvariants A₂ V.toSubgroup) D.SV₂ D.hV₂)
      (quotOfQuot V.toSubgroup U.toSubgroup)
    ≫ (Rep.resFunctor (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))).map
        (restrictedCoeffNormLE h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂)

attribute [implicit_reducible] coeff₂

/-- Position-3 per-position deflation coefficient morphism (over `A₃`). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
noncomputable def coeff₃ (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃ ⟶
      Rep.res (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))
        (subrepUD h D.SU₃ D.hU₃) :=
  Rep.toCoinvariantsMkQ (Rep.subrepresentation
    (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃)
      (quotOfQuot V.toSubgroup U.toSubgroup)
    ≫ (Rep.resFunctor (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))).map
        (restrictedCoeffNormLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃)

attribute [implicit_reducible] coeff₃

/-- **Coefficient-naturality square `hf`** (per-position). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
theorem coeff_naturality_f (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    D.fV ≫ D.coeff₂
      = D.coeff₁ ≫ (Rep.resFunctor
          ((MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).comp
            (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup)))).map D.subrepUDf := by
  unfold coeff₁ coeff₂
  exact restrictedDeflCoeffFamily_naturality' D.SV₁ D.SV₂ D.SU₁ D.SU₂ D.hV₁ D.hV₂
    D.hU₁ D.hU₂ D.hcompat₁ D.hcompat₂ D.fV D.fU D.subrepUDf D.natf
    D.subrepUDf_resFunctor_map

/-- **Coefficient-naturality square `hg`** (per-position). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
theorem coeff_naturality_g (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    D.gV ≫ D.coeff₃
      = D.coeff₂ ≫ (Rep.resFunctor
          ((MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).comp
            (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup)))).map D.subrepUDg := by
  unfold coeff₂ coeff₃
  exact restrictedDeflCoeffFamily_naturality' D.SV₂ D.SV₃ D.SU₂ D.SU₃ D.hV₂ D.hV₃
    D.hU₂ D.hU₃ D.hcompat₂ D.hcompat₃ D.gV D.gU D.subrepUDg D.natg
    D.subrepUDg_resFunctor_map
/-- **δ commutes with `restrictedDeflationHomologyLE`** over the intermediate
`subrepUD`-SES (per-position homology core).  Mirror of the single-ambient
`CompatibleRestrictedSES.δ_comp_restrictedDeflationHomologyLE`; its proof needs
the cross-position `A`-vector coefficient-family naturality bridge, deferred to
the proof child. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (δ commutes with restrictedDeflationHomologyLE; per-position homology core)
theorem δ_comp_restrictedDeflationHomologyLE
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h)
    (n : ℕ) (hn : 1 ≤ n) :
    groupHomology.δ D.shortExactV n (n - 1) (by omega)
        ≫ restrictedDeflationHomologyLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ (n - 1)
      = restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ n
        ≫ groupHomology.δ D.subrepUDShortComplex_shortExact n (n - 1) (by omega) := by
  rw [restrictedDeflationHomologyLE_as_map, restrictedDeflationHomologyLE_as_map]
  exact groupHomology_map_δ_naturality
    ((MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).comp
      (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup)))
    D.shortExactV D.subrepUDShortComplex_shortExact
    D.coeff₁ D.coeff₂ D.coeff₃
    D.coeff_naturality_f D.coeff_naturality_g n (n - 1) (by omega)

/-- **δ-naturality of the restricted transport iso** (per-position): the Tate
connecting map commutes with `restrictedInfTransTateIso`, identifying the
`(G/V)/Q` picture with the `G/U` picture.  Direct instance of the Foundations
δ-engine; mirror of the single-ambient version. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (δ commutes with restrictedInfTransTateIso: (G/V)/Q ⇝ G/U; per-position)
theorem restrictedInfTransTateIso_δ_naturality
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) (i : ℤ) :
    (restrictedInfTransTateIso h D.SU₃ D.hU₃ i).hom
        ≫ TateCohomology.δ D.shortExactU i
      = TateCohomology.δ D.subrepUDShortComplex_shortExact i
        ≫ (restrictedInfTransTateIso h D.SU₁ D.hU₁ (i + 1)).hom :=
  CFT.Foundations.tateCohomologyIsoOfCompatiblePair_δ_naturality
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup h).symm
    D.shortExactU D.subrepUDShortComplex_shortExact
    (restrictedInfTransCoeffIso h D.SU₁ D.hU₁)
    (restrictedInfTransCoeffIso h D.SU₂ D.hU₂)
    (restrictedInfTransCoeffIso h D.SU₃ D.hU₃)
    D.restrictedInfTransCoeffIso_intertwines_fU
    D.restrictedInfTransCoeffIso_intertwines_gU
    i

-- The `-2` boundary clause chases the H₀ presentation and transport square across
-- the defeq `subrepUD ≡ Xⱼ` boundary.
set_option maxHeartbeats 800000 in
-- Genuine (non-looping) elaboration cost, per-position mirror of the single-ambient
-- core above.  MEASURED (hygiene-heartbeats-12, full `lake build`): times out at
-- `whnf` at 500000, builds green at 600000; retained at the 800000 ceiling for
-- headroom.  Not a divergent loop; the transport API does not cover this restricted
-- `subrepUᴅ` seam.
/-- **The restricted homology core, boundary degree `-2`** (per-position).
Mirror of the single-ambient `restrictedTateδ_deflationCore_negTwo`; deferred to
the proof child. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (restricted homology core, boundary degree -2; per-position)
theorem restrictedTateδ_deflationCore_negTwo
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    TateCohomology.δ D.shortExactV (-2)
        ≫ restrictedDeflationTateNegOne h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁
      = restrictedDeflationTateNeg h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (-2) (by norm_num)
        ≫ TateCohomology.δ D.shortExactU (-2) := by
  have hHB := restrictedDeflationTateNegOne_comp_modifiedHomologyZeroToHomologyZero
    h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁
  have hF :=
    CFT.Foundations.tateCohomologyIsoOfCompatiblePair_negOne_comp_modifiedHomologyZeroToHomologyZero
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
      (h : V.toSubgroup ≤ U.toSubgroup)).symm
    (restrictedInfTransCoeffIso h D.SU₁ D.hU₁)
  -- The common H₀ mono `Q` and the shared H₀ transport `Tr` (identical in `hHB`/`hF`).
  set Q := (modifiedHomologyZeroIsoTateNegOne
        (Rep.subrepresentation (Rep.quotientToInvariants A₁ U.toSubgroup) D.SU₁ D.hU₁)).inv
      ≫ modifiedHomologyZeroToHomologyZero
        (Rep.subrepresentation (Rep.quotientToInvariants A₁ U.toSubgroup) D.SU₁ D.hU₁) with hQ
  have : Mono Q := by rw [hQ]; infer_instance
  set Tr := groupHomology.map
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
        (h : V.toSubgroup ≤ U.toSubgroup)).symm.symm.toMonoidHom
      (resSymmResHom
          (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
            (h : V.toSubgroup ≤ U.toSubgroup)).symm
          (subrepUD h D.SU₁ D.hU₁)
        ≫ (Rep.resFunctor (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
              (h : V.toSubgroup ≤ U.toSubgroup)).symm.symm.toMonoidHom).map
            (restrictedInfTransCoeffIso h D.SU₁ D.hU₁).hom) 0 with hTr
  -- Source/target coefficient `TateCohomology.δ ↔ δ` bridges
  -- (`tateNegTwo_tateδ_conj_eq_homologyδ`).
  have SB : (tateNegIsoHomology
          (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
            (by norm_num)).inv
        ≫ TateCohomology.δ D.shortExactV (-2)
        ≫ (modifiedHomologyZeroIsoTateNegOne
            (Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup) D.SV₁ D.hV₁)).inv
        ≫ modifiedHomologyZeroToHomologyZero
            (Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup) D.SV₁ D.hV₁)
      = groupHomology.δ D.shortExactV 1 0 rfl :=
    CFT.ProfiniteCohomology.tateNegTwo_tateδ_conj_eq_homologyδ D.shortExactV
  have SBh := (Iso.inv_comp_eq _).mp SB
  have UB : (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) (-2) 1 (by norm_num)).inv
        ≫ TateCohomology.δ D.subrepUDShortComplex_shortExact (-2)
        ≫ (modifiedHomologyZeroIsoTateNegOne (subrepUD h D.SU₁ D.hU₁)).inv
        ≫ modifiedHomologyZeroToHomologyZero (subrepUD h D.SU₁ D.hU₁)
      = groupHomology.δ D.subrepUDShortComplex_shortExact 1 0 rfl :=
    CFT.ProfiniteCohomology.tateNegTwo_tateδ_conj_eq_homologyδ D.subrepUDShortComplex_shortExact
  -- δ commutes with `restrictedDeflationHomologyLE` (child -2-1), degrees `(1,0)`.
  -- (Main normalised the LE-core to degrees `n, n-1`; specialise at `n = 1`, restating with
  -- the literal `0` in place of the defeq `1 - 1` so simp matching succeeds under the
  -- dependently-typed degree positions.)
  have DH : groupHomology.δ D.shortExactV 1 0 (by norm_num)
        ≫ restrictedDeflationHomologyLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ 0
      = restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ 1
        ≫ groupHomology.δ D.subrepUDShortComplex_shortExact 1 0 (by norm_num) :=
    D.δ_comp_restrictedDeflationHomologyLE 1 le_rfl
  -- Transport-iso δ-naturality (already proven) and the H₀ transport bridge `KT`.
  have HT : (restrictedInfTransTateIso h D.SU₃ D.hU₃ (-2)).hom
        ≫ TateCohomology.δ D.shortExactU (-2)
      = TateCohomology.δ D.subrepUDShortComplex_shortExact (-2)
        ≫ (restrictedInfTransTateIso h D.SU₁ D.hU₁ (-1)).hom :=
    D.restrictedInfTransTateIso_δ_naturality (-2)
  have KT : (restrictedInfTransTateIso h D.SU₁ D.hU₁ (-1)).hom ≫ Q
      = (modifiedHomologyZeroIsoTateNegOne (subrepUD h D.SU₁ D.hU₁)).inv
        ≫ modifiedHomologyZeroToHomologyZero (subrepUD h D.SU₁ D.hU₁) ≫ Tr :=
    (Iso.eq_inv_comp _).mpr hF
  -- Reduce each leg (after cancelling the mono `Q`) to the shared homology form.
  -- Everything below is term-mode: the `tateCohomology`/`tateCohomologyFunctor.obj`
  -- and `subrepUD ≡ (subrepUDShortComplex).Xⱼ` defeqs block `rw`/`simp`'s
  -- motive/type-correctness check (exactly as documented in the whole-layer
  -- `CFT.ProfiniteCohomology.tateδ_comp_deflation_negTwo`), but are transparent to
  -- term elaboration.
  have lhsRed : (TateCohomology.δ D.shortExactV (-2)
        ≫ restrictedDeflationTateNegOne h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁) ≫ Q
      = (tateNegIsoHomology
            (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
              (by norm_num)).hom
        ≫ restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ 1
        ≫ groupHomology.δ D.subrepUDShortComplex_shortExact 1 0 rfl ≫ Tr :=
    (Category.assoc _ _ _).trans
      ((congrArg (TateCohomology.δ D.shortExactV (-2) ≫ ·) hHB).trans
        (((reassoc_of% SBh)
            (restrictedDeflationHomologyLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ 0 ≫ Tr)).trans
          (congrArg
            ((tateNegIsoHomology
                (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃)
                  (-2) 1
                (by norm_num)).hom ≫ ·)
            ((reassoc_of% DH) Tr))))
  have rhsRed : (restrictedDeflationTateNeg h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (-2) (by norm_num)
        ≫ TateCohomology.δ D.shortExactU (-2)) ≫ Q
      = (tateNegIsoHomology
            (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
              (by norm_num)).hom
        ≫ restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ 1
        ≫ groupHomology.δ D.subrepUDShortComplex_shortExact 1 0 rfl ≫ Tr := by
    have EL2 : restrictedDeflationTateNeg h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (-2) (by norm_num)
        = ((tateNegIsoHomology
              (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
                (by norm_num)).hom
            ≫ restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ 1
            ≫ (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) (-2) 1 (by norm_num)).inv)
          ≫ (restrictedInfTransTateIso h D.SU₃ D.hU₃ (-2)).hom := by
      rw [restrictedDeflationTateNeg_eq_layer h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (-2)
        (by norm_num) 1 (by norm_num)]
      rfl
    -- With the layer pre-unfolded by `EL2` (a cheap defeq on a small term), the
    -- target-leg reduction is term-mode reassociation plus the transport (`HT`),
    -- H₀-transport (`KT`) and coefficient (`UB`) bridges; each object-spelling
    -- junction is crossed a bounded number of times, so no motive/`whnf` blowup.
    have HTK : (restrictedInfTransTateIso h D.SU₃ D.hU₃ (-2)).hom
          ≫ TateCohomology.δ D.shortExactU (-2) ≫ Q
        = TateCohomology.δ D.subrepUDShortComplex_shortExact (-2)
          ≫ (modifiedHomologyZeroIsoTateNegOne (subrepUD h D.SU₁ D.hU₁)).inv
            ≫ modifiedHomologyZeroToHomologyZero (subrepUD h D.SU₁ D.hU₁) ≫ Tr :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Q) HT).trans
          ((Category.assoc _ _ _).trans
            (congrArg (TateCohomology.δ D.subrepUDShortComplex_shortExact (-2) ≫ ·) KT)))
    calc (restrictedDeflationTateNeg h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (-2) (by norm_num)
            ≫ TateCohomology.δ D.shortExactU (-2)) ≫ Q
        = restrictedDeflationTateNeg h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (-2) (by norm_num)
            ≫ TateCohomology.δ D.shortExactU (-2) ≫ Q := Category.assoc _ _ _
      _ = (((tateNegIsoHomology
              (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
                (by norm_num)).hom
            ≫ restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ 1
            ≫ (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) (-2) 1 (by norm_num)).inv) ≫
              (restrictedInfTransTateIso h D.SU₃ D.hU₃ (-2)).hom)
            ≫ TateCohomology.δ D.shortExactU (-2) ≫ Q :=
          congrArg (· ≫ TateCohomology.δ D.shortExactU (-2) ≫ Q) EL2
      _ = ((tateNegIsoHomology
              (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
                (by norm_num)).hom
            ≫ restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ 1
            ≫ (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) (-2) 1 (by norm_num)).inv)
            ≫ (restrictedInfTransTateIso h D.SU₃ D.hU₃ (-2)).hom ≫ TateCohomology.δ D.shortExactU
              (-2) ≫ Q := Category.assoc _ _ _
      _ = ((tateNegIsoHomology
              (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
                (by norm_num)).hom
            ≫ restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ 1
            ≫ (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) (-2) 1 (by norm_num)).inv)
            ≫ TateCohomology.δ D.subrepUDShortComplex_shortExact (-2) ≫
              (modifiedHomologyZeroIsoTateNegOne (subrepUD h D.SU₁ D.hU₁)).inv
                ≫ modifiedHomologyZeroToHomologyZero (subrepUD h D.SU₁ D.hU₁) ≫ Tr :=
          congrArg (((tateNegIsoHomology
              (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
                (by norm_num)).hom
            ≫ restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ 1
            ≫ (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) (-2) 1 (by norm_num)).inv) ≫ ·) HTK
      _ = (tateNegIsoHomology
              (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
                (by norm_num)).hom
            ≫ (restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ 1 ≫
              (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) (-2) 1 (by norm_num)).inv)
              ≫ TateCohomology.δ D.subrepUDShortComplex_shortExact (-2) ≫
                (modifiedHomologyZeroIsoTateNegOne (subrepUD h D.SU₁ D.hU₁)).inv
                  ≫ modifiedHomologyZeroToHomologyZero (subrepUD h D.SU₁ D.hU₁)
                    ≫ Tr := Category.assoc _ _ _
      _ = (tateNegIsoHomology
              (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
                (by norm_num)).hom
            ≫ restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ 1
            ≫ (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) (-2) 1 (by norm_num)).inv
              ≫ TateCohomology.δ D.subrepUDShortComplex_shortExact (-2) ≫
                (modifiedHomologyZeroIsoTateNegOne (subrepUD h D.SU₁ D.hU₁)).inv
                  ≫ modifiedHomologyZeroToHomologyZero (subrepUD h D.SU₁ D.hU₁) ≫ Tr :=
          congrArg ((tateNegIsoHomology
              (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
                (by norm_num)).hom ≫ ·) (Category.assoc _ _ _)
      _ = (tateNegIsoHomology
              (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
                (by norm_num)).hom
            ≫ restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ 1
            ≫ groupHomology.δ D.subrepUDShortComplex_shortExact 1 0 rfl ≫ Tr :=
          congrArg (fun t => (tateNegIsoHomology
              (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃) (-2) 1
                (by norm_num)).hom
              ≫ restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ 1 ≫ t)
                ((reassoc_of% UB) Tr)
  -- Assemble: cancel the mono `Q` and glue the two reductions.
  rw [← cancel_mono Q]
  exact lhsRed.trans rhsRed.symm

end CompatibleRestrictedSES'

variable {V U : OpenNormalSubgroup G} (h : V ≤ U)
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]

/-- **The restricted-δ deflation naturality square, per-position ambient reps**
(generalizes `RestrictedTateδDeflationSquare`): the Tate connecting map
`TateCohomology.δ` commutes with the restricted deflation transition
`restrictedDeflationTransition` on the sub-object (position 1, over `A₁`, at
degree `n+1`) and the quotient (position 3, over `A₃`, at degree `n`) of the
compatible SES `D`, degree-generic in `n, n+1 ≤ -1`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (δ commutes with restrictedDeflationTransition; per-position reps; n, n+1 ≤ -1)
def RestrictedTateδDeflationSquare' (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂)
      (A₃ := A₃) h) (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1) : Prop :=
  TateCohomology.δ D.shortExactV n
      ≫ restrictedDeflationTransition h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ (n + 1) hn1
    = restrictedDeflationTransition h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ n hn
      ≫ TateCohomology.δ D.shortExactU n

attribute [implicit_reducible] RestrictedTateδDeflationSquare'

-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (δ commutes with restrictedDeflationTransition; per-position reps, assembled)
-- The `n ≤ -3` clause chases a five-factor homology/transport square across the
-- defeq `subrepUD ≡ Xⱼ` boundary.
set_option backward.isDefEq.respectTransparency.types false in
/-- **δ commutes with `restrictedDeflationTransition`, per-position ambient reps**
(generalizes `restrictedTateδ_comp_deflationTransition`): for a compatible SES of
restricted layers `D` whose three positions live over `A₁`, `A₂`, `A₃` and every
`n, n+1 ≤ -1`, the Tate connecting map commutes with the restricted deflation
transitions on the two boundary terms over their own ambient reps.  This is the
reusable law that `class-formations-2-flexfamily-hyp-3-3-2-1-2-1` packages the
faithful `\UN` SES into, and `-2` consumes.

The proof mirrors the single-ambient `restrictedTateδ_comp_deflationTransition`
(same `n = -2` / `n ≤ -3` case split, same homology-core + transport-δ assembly),
with every per-position object taken over its own ambient rep; it requires
generalizing the supporting `CompatibleRestrictedSES` namespace (the `subrepUD`
intermediate SES, the coefficient-family naturality bridge, the homology core
`δ_comp_restrictedDeflationHomologyLE`, and the transport δ-naturality) to the
per-position setting.  Deferred to the proof child. -/
theorem restrictedTateδ_comp_deflationTransition' (D : CompatibleRestrictedSES' (A₁ := A₁)
      (A₂ := A₂) (A₃ := A₃) h) (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1) :
    RestrictedTateδDeflationSquare' h D n hn hn1 := by
  by_cases hc : n = -2
  · -- Boundary clause: source leg is `_negOne` at `-1`, target leg is `_neg` at `-2`.
    subst hc
    change TateCohomology.δ D.shortExactV (-2)
          ≫ restrictedDeflationTransition h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ (-1) (by norm_num)
        = restrictedDeflationTransition h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (-2) (by norm_num)
          ≫ TateCohomology.δ D.shortExactU (-2)
    rw [restrictedDeflationTransition_negOne h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ (by norm_num),
        restrictedDeflationTransition_neg h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (-2)
          (by norm_num) (by norm_num)]
    exact D.restrictedTateδ_deflationCore_negTwo
  · -- Generic clause: `n ≤ -3`, both legs are the `_neg` clause (both degrees ≤ -2).
    have hn3 : n ≤ -3 := by omega
    unfold RestrictedTateδDeflationSquare'
    obtain ⟨N, hN⟩ : ∃ N, (-n - 1).toNat = N + 1 := ⟨(-n - 1).toNat - 1, by omega⟩
    have hM : (-(n + 1) - 1).toNat = N := by omega
    have : NeZero (N + 1) := ⟨by omega⟩
    have : NeZero N := ⟨by omega⟩
    have : NeZero (N + 1 - 1) := ⟨by omega⟩
    have hmn : n = -(((N + 1 : ℕ) : ℤ) + 1) := by push_cast; omega
    have hmn' : n + 1 = -(((N : ℕ) : ℤ) + 1) := by omega
    rw [restrictedDeflationTransition_neg h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ (n + 1) hn1
          (by omega),
        restrictedDeflationTransition_neg h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ n hn (by omega),
        restrictedDeflationTateNeg_eq h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ (n + 1) (by omega) N
          hmn',
        restrictedDeflationTateNeg_eq h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ n (by omega) (N + 1)
          hmn]
    simp only [restrictedDeflationTateNegLayer]
    have HGV : (tateNegIsoHomology (Rep.subrepresentation
      (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃)
            n (N + 1) hmn).inv
          ≫ TateCohomology.δ D.shortExactV n
          ≫ (tateNegIsoHomology (Rep.subrepresentation
            (Rep.quotientToInvariants A₁ V.toSubgroup) D.SV₁ D.hV₁)
              (n + 1) N hmn').hom
        = groupHomology.δ D.shortExactV (N + 1) N (by omega) :=
      tateNegIsoHomology_intertwines_δ D.shortExactV (N + 1) n hmn hmn'
    have HGVQ : (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) n (N + 1) hmn).inv
          ≫ TateCohomology.δ D.subrepUDShortComplex_shortExact n
          ≫ (tateNegIsoHomology (subrepUD h D.SU₁ D.hU₁) (n + 1) N hmn').hom
        = groupHomology.δ D.subrepUDShortComplex_shortExact (N + 1) N (by omega) :=
      tateNegIsoHomology_intertwines_δ D.subrepUDShortComplex_shortExact (N + 1) n hmn hmn'
    have H33 : groupHomology.δ D.shortExactV (N + 1) N (by omega)
          ≫ restrictedDeflationHomologyLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ N
        = restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (N + 1)
          ≫ groupHomology.δ D.subrepUDShortComplex_shortExact (N + 1) N (by omega) :=
      D.δ_comp_restrictedDeflationHomologyLE (N + 1) (by omega)
    have Htr := D.restrictedInfTransTateIso_δ_naturality n
    have eG : TateCohomology.δ D.shortExactV n
        = (tateNegIsoHomology (Rep.subrepresentation
          (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃)
              n (N + 1) hmn).hom
          ≫ groupHomology.δ D.shortExactV (N + 1) N (by omega)
          ≫ (tateNegIsoHomology (Rep.subrepresentation
            (Rep.quotientToInvariants A₁ V.toSubgroup) D.SV₁ D.hV₁)
              (n + 1) N hmn').inv := by
      rw [← HGV]
      simp only [Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have keyUD : groupHomology.δ D.subrepUDShortComplex_shortExact (N + 1) N (by omega)
          ≫ (tateNegIsoHomology (subrepUD h D.SU₁ D.hU₁) (n + 1) N hmn').inv
        = (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) n (N + 1) hmn).inv
          ≫ TateCohomology.δ D.subrepUDShortComplex_shortExact n := by
      rw [Iso.comp_inv_eq]
      exact HGVQ.symm.trans (Category.assoc _ _ _).symm
    rw [eG]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    refine congrArg (fun t =>
        (tateNegIsoHomology (Rep.subrepresentation
          (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃)
            n (N + 1) hmn).hom ≫ t) ?_
    calc groupHomology.δ D.shortExactV (N + 1) N (by omega)
            ≫ restrictedDeflationHomologyLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ N
            ≫ (tateNegIsoHomology (subrepUD h D.SU₁ D.hU₁) (n + 1) N hmn').inv
            ≫ (restrictedInfTransTateIso h D.SU₁ D.hU₁ (n + 1)).hom
        = restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (N + 1)
            ≫ groupHomology.δ D.subrepUDShortComplex_shortExact (N + 1) N (by omega)
            ≫ (tateNegIsoHomology (subrepUD h D.SU₁ D.hU₁) (n + 1) N hmn').inv
            ≫ (restrictedInfTransTateIso h D.SU₁ D.hU₁ (n + 1)).hom :=
          (reassoc_of% H33) _
      _ = restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (N + 1)
            ≫ (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) n (N + 1) hmn).inv
            ≫ TateCohomology.δ D.subrepUDShortComplex_shortExact n
            ≫ (restrictedInfTransTateIso h D.SU₁ D.hU₁ (n + 1)).hom :=
          congrArg (fun t =>
            restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (N + 1) ≫ t)
            ((reassoc_of% keyUD) _)
      _ = restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (N + 1)
            ≫ (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) n (N + 1) hmn).inv
            ≫ (restrictedInfTransTateIso h D.SU₃ D.hU₃ n).hom
            ≫ TateCohomology.δ D.shortExactU n :=
          congrArg (fun t =>
            restrictedDeflationHomologyLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ (N + 1)
              ≫ (tateNegIsoHomology (subrepUD h D.SU₃ D.hU₃) n (N + 1) hmn).inv ≫ t)
            Htr.symm

end RestrictedTateδSquareMulti

end CFT.ClassFormations
