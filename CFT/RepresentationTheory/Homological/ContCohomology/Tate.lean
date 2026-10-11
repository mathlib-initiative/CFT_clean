/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation

public import CFT.RepresentationTheory.Homological.ContCohomology.TateCohomologyZeroNat

public import CFT.RepresentationTheory.Homological.ContCohomology.Colimit

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupIso

public import CFT.RepresentationTheory.Homological.TateCohomology.Annihilation

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Limits
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.GroupTheory.Torsion
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import CFT.RepresentationTheory.Homological.TateCohomology.Annihilation

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousCochain

public import CFT.RepresentationTheory.Homological.ContCohomology.UniversalNorms


/-!
# Part 7: Tate cohomology of a profinite group

This module defines the **Tate cohomology of a profinite group** `G` acting on a
discrete `G`-module `A`, faithfully to blueprint
`\label{profinite-cohom:tate-profinite}` (blueprint.tex lines ~5318–5352):

* for `i > 0`: `Ĥⁱ(G, A) = Hⁱ(G, A)`, ordinary continuous cohomology, which by
  `\label{profinite-cohom:colim}` is the **filtered colimit** of the finite-layer
  cohomologies `Hⁱ(G/U, A^U)` along the **inflation** maps. We take this as the
  definition of the degree-`i` object here (`colimit (finiteLayerSystem A i)`),
  so it stays in `ModuleCat k` and matches `Colimit.lean`;

* for `i ≤ 0`: `Ĥⁱ(G, A) = lim_{U, def} Ĥⁱ(G/U, A^U)`, the **cofiltered limit**
  over the open normal subgroups `U ⊴ G` with the **deflation** maps of
  `\label{profinite-cohom:deflation}` (`deflation`, built in `profinite-cohom-3-2`)
  as transition maps.

The transition maps for `i ≤ 0` run **opposite** to those of
`\label{profinite-cohom:colim}` (`profinite-cohom:tate-profinite-rk`): the
inflation colimit is over the *opposite* poset `(OpenNormalSubgroup G)ᵒᵖ` (coarser
→ finer), whereas the deflation limit is over the *non-opposite* poset
`OpenNormalSubgroup G` (finer → coarser). This direction is carried exactly:
`tateProfiniteDiagram` is a functor on `OpenNormalSubgroup G` sending a morphism
`V ⟶ U` (i.e. `V ≤ U`) to the deflation `Ĥⁱ(G/V, A^V) ⟶ Ĥⁱ(G/U, A^U)`.

## The transition map

For `V ≤ U` (open normal in `G`) the transition map `Ĥⁱ(G/V, A^V) ⟶ Ĥⁱ(G/U, A^U)`
is the composite of

* the deflation `deflation (Rep.quotientToInvariants A V) (quotOfQuot V U) i hi`, which is the
  deflation of `profinite-cohom:deflation` applied to the *finite* group `G/V`,
  its normal subgroup `U/V = quotOfQuot V U`, and coefficients `A^V = Rep.quotientToInvariants A V`
  (target `Ĥⁱ((G/V)/(U/V), (A^V)^{U/V})`); with

* the third-isomorphism transport isomorphism
  `tateCohomologyIsoOfCompatiblePair (QuotientGroup.quotientQuotientEquivQuotient V U).symm
      (infTransCoeffIso …)`,
  which identifies `Ĥⁱ((G/V)/(U/V), (A^V)^{U/V}) ≅ Ĥⁱ(G/U, A^U)` via Noether's
  third isomorphism `(G/V)/(U/V) ≅ G/U` and the coefficient identification
  `(A^V)^{U/V} = A^U`.

This is exactly the layer form of `deflation`/`deflationTransportIso` from
`Deflation.lean`, but built directly over the finite quotients `G/V`, `G/U`
(the `deflation`/`deflationTransportIso`/`deflation_comp_deflation` API there
assumes the *ambient* group is finite, which the profinite `G` is not, so the
transport is reassembled here from the finiteness-free pieces `infTransEquiv`,
`infTransCoeffIso`).

## Functoriality (`profinite-cohom:def-comp-def`)

Well-definedness/transitivity of the deflation inverse system
(`\label{profinite-cohom:def-comp-def}`, `deflation_comp_deflation` in
`Deflation.lean`) is what makes `tateProfiniteDiagram` a genuine functor. Its
`Deflation.lean` form assumes the ambient group is finite; the profinite-layer
functoriality (`map_id`/`map_comp` of `tateProfiniteDiagram`) is deferred to the
follow-up task `profinite-cohom-4-1-1`.

## Main definitions

* `ContinuousCohomology.tateProfiniteTransition A hVU i hi` — the deflation
  transition map `Ĥⁱ(G/V, A^V) ⟶ Ĥⁱ(G/U, A^U)` for `V ≤ U` (open normal), `i ≤ 0`.
* `ContinuousCohomology.tateProfiniteDiagram A i hi` — the deflation inverse
  system `OpenNormalSubgroup G ⥤ ModuleCat k`, `U ↦ Ĥⁱ(G/U, A^U)`.
* `ContinuousCohomology.tateProfinite A i` — `Ĥⁱ(G, A)`: the limit of the
  deflation diagram for `i ≤ 0`, the inflation colimit for `i > 0`.
* `ContinuousCohomology.tateProfiniteπ A hi U` — the projection
  `Ĥⁱ(G, A) ⟶ Ĥⁱ(G/U, A^U)` of the limit cone (`i ≤ 0`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep TateCohomology

namespace ContinuousCohomology

universe u

/-- Two coefficient `Submodule.mapQ`s whose underlying linear maps compose to the identity
compose to the identity of the source quotient in `ModuleCat`. This is the step the trivial-layer
clauses `tateProfiniteTransition_self_zero` / `_self_negOne` share (the degree `≤ -2` clause goes
through homology instead, `deflationHomology_quotOfQuot_self_transport`). -/
-- blueprint.tex profinite-cohom:def-comp-def (identity/map_id layer, coefficient step)
theorem ofHom_mapQ_comp_ofHom_mapQ_eq_id {k M N : Type u} [CommRing k] [AddCommGroup M]
    [Module k M] [AddCommGroup N] [Module k N] {p : Submodule k M} {q : Submodule k N}
    (f : M →ₗ[k] N) (g : N →ₗ[k] M) (hf : p ≤ q.comap f) (hg : q ≤ p.comap g)
    (hgf : g ∘ₗ f = LinearMap.id) :
    ModuleCat.ofHom (p.mapQ q f hf) ≫ ModuleCat.ofHom (q.mapQ p g hg)
      = 𝟙 (ModuleCat.of k (M ⧸ p)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
    Submodule.mapQ_apply, ModuleCat.hom_id, LinearMap.id_coe, id_eq]
  exact congrArg Submodule.Quotient.mk (LinearMap.congr_fun hgf x)

section ProfiniteTate

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G)

/-- Every open normal subgroup of a compact group has finite quotient. -/
noncomputable instance instFintypeQuotientOpenNormal (U : OpenNormalSubgroup G) :
    Fintype (G ⧸ (U : Subgroup G)) := by
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.isOpen
  exact Fintype.ofFinite _

/-- The layer subgroup `U/V = quotOfQuot V U ⊆ G/V` is finite (its ambient
finite quotient `G/V` is). Declared as a *single* canonical instance so that
`deflation` and the transport isomorphism below resolve to the same `Fintype`. -/
noncomputable instance instFintypeQuotOfQuotOpenNormal (V U : OpenNormalSubgroup G) :
    Fintype ↥(quotOfQuot (V : Subgroup G) (U : Subgroup G)) := Fintype.ofFinite _

/-- The **deflation transition map** `Ĥⁱ(G/V, A^V) ⟶ Ĥⁱ(G/U, A^U)` of the
profinite Tate inverse system, for `V ≤ U` open normal in `G` and `i ≤ 0`.

Built directly over the finite quotients `G/V`, `G/U`: the deflation of
`profinite-cohom:deflation` on the finite group `G/V` with normal subgroup
`U/V = quotOfQuot V U`, followed by the third-isomorphism transport
`Ĥⁱ((G/V)/(U/V), (A^V)^{U/V}) ≅ Ĥⁱ(G/U, A^U)`. -/
-- blueprint.tex profinite-cohom:tate-profinite (deflation transition map)
-- Transparent wrapper: the composite `deflation … ≫ (tateCohomologyIsoOfCompatiblePair …).hom`.
-- Declared `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def tateProfiniteTransition {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (i : ℤ) (hi : i ≤ 0) :
    (_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants A (V : Subgroup G)) ⟶
      (_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants A (U : Subgroup G)) := by
  refine deflation (Rep.quotientToInvariants A (V : Subgroup G))
      (quotOfQuot (V : Subgroup G) (U : Subgroup G)) i hi
    ≫ ?_
  exact (tateCohomologyIsoOfCompatiblePair
        (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G) hVU).symm
        (infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU) i).hom

omit [TotallyDisconnectedSpace G] in
/-- **Definitional unfolding** of `tateProfiniteTransition` into its two atoms
(the finite `deflation` on `G/V` at the layer `U/V`, followed by the
third-isomorphism transport).  Stated as a cheap `rfl` equation so downstream
proofs can rewrite without forcing whnf on the definition (which blows up when
`V`/`U` are themselves `restrictionONS`-images). -/
-- blueprint.tex profinite-cohom:tate-profinite (deflation transition map, unfolding)
theorem tateProfiniteTransition_eq {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (i : ℤ) (hi : i ≤ 0) :
    tateProfiniteTransition A hVU i hi
      = deflation (Rep.quotientToInvariants A (V : Subgroup G))
          (quotOfQuot (V : Subgroup G) (U : Subgroup G)) i hi
        ≫ (tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G) hVU).symm
            (infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU) i).hom := rfl

omit [TotallyDisconnectedSpace G] in
/-- **Identity layer** of the deflation transition (`\label{profinite-cohom:def-comp-def}`,
identity/`map_id` case): the deflation for the *trivial* layer subgroup
`quotOfQuot U U = ⊥ ⊆ G/U` composed with its third-isomorphism transport is the
identity on `Ĥⁱ(G/U, A^U)`. This is the profinite-layer form of the `map_id`
functor law of `tateProfiniteDiagram`.

Proof deferred (per degree) to the three clause children
`profinite-cohom-4-1-1-1-1` (`i = 0`), `profinite-cohom-4-1-1-1-2` (`i = -1`),
`profinite-cohom-4-1-1-1-3` (`i ≤ -2`), mirroring the degreewise clauses of
`profinite-cohom:deflation` (`deflationTateZero`/`deflationTateNegOne`/
`deflationTateNeg`). The main theorem is assembled from the three clauses by the
same `i ≤ 0` case split used for `deflation`/`deflation_comp_deflation`. -/
-- blueprint.tex profinite-cohom:def-comp-def (identity/map_id layer, degree 0)
-- Length (~40 lines, rule 6): it assembles the degree-0 clause from the presentation isos
-- (`tateCohomologyZeroIso`) and the coefficient `mapQ` pair. The step it shares with `_self_negOne`
-- ("two coefficient `mapQ`s composing to the identity") is extracted as
-- `ofHom_mapQ_comp_ofHom_mapQ_eq_id`; the rest is degree-specific (the conjugation bridges live on
-- different presentations, and `_self_neg` goes through homology), so no single transport lemma
-- covers the three clauses. Not circular; the unfolding goes through the API equations
-- `tateProfiniteTransition_eq`/`deflation_apply_zero`/`deflationTateZero_eq`.
theorem tateProfiniteTransition_self_zero {U : OpenNormalSubgroup G} (i : ℤ) (hi : i ≤ 0)
    (h0 : i = 0) :
    tateProfiniteTransition A (le_refl (U : Subgroup G)) i hi
      = 𝟙 ((_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants A (U : Subgroup G))) := by
  subst h0
  -- Abbreviations for the layer objects and the third-isomorphism transport pair.
  set B := Rep.quotientToInvariants A (U : Subgroup G) with hB
  set P := quotOfQuot (U : Subgroup G) (U : Subgroup G) with hP
  set e := (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
      (le_refl _)).symm with he
  set φ := TateCohomology.infTransCoeffIso A (U : Subgroup G) (U : Subgroup G) (le_refl _) with hφ
  -- `deflation … 0` reduces to `deflationTateZero`; the transport is a compatible-pair iso.
  rw [tateProfiniteTransition_eq, deflation_apply_zero, deflationTateZero_eq]
  -- Rewrite `(zeroIso (Rep.quotientToInvariants B P)).inv ≫ transport` via the degree-0
  -- conjugation bridge.
  have hconj : (tateCohomologyZeroIso (Rep.quotientToInvariants B P)).inv
        ≫ (tateCohomologyIsoOfCompatiblePair e φ 0).hom
      = ModuleCat.ofHom (Submodule.mapQ (normSubmodule (Rep.quotientToInvariants B P))
          (normSubmodule B)
          (compatibleInvariantsMap e φ) (compatibleInvariantsMap_norm_le e φ))
        ≫ (tateCohomologyZeroIso B).inv := by
    rw [Iso.eq_comp_inv, Category.assoc]
    exact tateCohomologyIsoOfCompatiblePair_zero_conj e φ
  -- The composite of the two coefficient maps on invariants is the identity.
  have hid : (compatibleInvariantsMap e φ).comp (invariantsInclToFixed B P) = LinearMap.id := by
    ext x
    rw [LinearMap.comp_apply, compatibleInvariantsMap_coe, hφ, infTransCoeffIso_hom_hom_apply_coe,
      LinearMap.id_apply]
    rfl
  -- The two coefficient `mapQ`s compose to the identity on the degree-0 quotient.
  have hmapQ : ModuleCat.ofHom (Submodule.mapQ (normSubmodule B)
          (normSubmodule (Rep.quotientToInvariants B P))
          (invariantsInclToFixed B P) (normSubmodule_le_comap B P))
        ≫ ModuleCat.ofHom (Submodule.mapQ (normSubmodule (Rep.quotientToInvariants B P))
            (normSubmodule B)
          (compatibleInvariantsMap e φ) (compatibleInvariantsMap_norm_le e φ))
      = 𝟙 (ModuleCat.of k (B.ρ.invariants ⧸ normSubmodule B)) :=
    ofHom_mapQ_comp_ofHom_mapQ_eq_id _ _ _ _ hid
  -- Assemble: the mapQ composite collapses to the identity, sandwiched by the presentation iso.
  rw [Category.assoc, Category.assoc, hconj, ← Category.assoc (ModuleCat.ofHom _),
    hmapQ, Category.id_comp, Iso.hom_inv_id]

omit [TotallyDisconnectedSpace G] in
/-- **Degree `-1` clause** of the trivial-layer identity: over the trivial layer
`quotOfQuot U U = ⊥`, the deflation is `deflationTateNegOne` (the coefficient
norm `N_⊥ = 𝟙`), and composed with its third-isomorphism transport it is the
identity on `Ĥ⁻¹(G/U, A^U)`.

Proof deferred to `profinite-cohom-4-1-1-1-2`. -/
-- blueprint.tex profinite-cohom:def-comp-def (identity/map_id layer, degree -1)
-- Length (> 40 lines, rule 6): same shape as `_self_zero` (degree -1 via
-- `modifiedHomologyZeroIsoTateNegOne`); the shared `mapQ` step is
-- `ofHom_mapQ_comp_ofHom_mapQ_eq_id`.
-- Not circular; the unfolding goes through the API equations
-- `tateProfiniteTransition_eq`/`deflation_apply_negOne`.
theorem tateProfiniteTransition_self_negOne {U : OpenNormalSubgroup G} (i : ℤ) (hi : i ≤ 0)
    (h1 : i = -1) :
    tateProfiniteTransition A (le_refl (U : Subgroup G)) i hi
      = 𝟙 ((_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants A (U : Subgroup G))) := by
  subst h1
  -- Abbreviations for the layer objects and the third-isomorphism transport pair.
  set B := Rep.quotientToInvariants A (U : Subgroup G) with hB
  set P := quotOfQuot (U : Subgroup G) (U : Subgroup G) with hP
  set e := (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
      (le_refl _)).symm with he
  set φ := TateCohomology.infTransCoeffIso A (U : Subgroup G) (U : Subgroup G) (le_refl _) with hφ
  -- The trivial layer `quotOfQuot U U = ⊥` (`ChangeOfGroup.quotOfQuot_self`).
  have hPbot : P = ⊥ := quotOfQuot_self (U : Subgroup G)
  -- `deflation … (-1)` is `deflationTateNegOne`; the transport is a compatible-pair iso.
  rw [tateProfiniteTransition_eq, deflation_apply_negOne, deflationTateNegOne]
  -- Conjugation bridge for the transport: through the modified-homology presentation
  -- `modifiedHomologyZeroIsoTateNegOne`, the transport is the `Submodule.mapQ` of the
  -- compatible-pair norm-kernel map.
  have hconj : (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants B P)).hom
        ≫ (tateCohomologyIsoOfCompatiblePair e φ (-1)).hom
      = ModuleCat.ofHom (Submodule.mapQ _ _ (compatibleNormKerMap e φ)
            (compatibleNormKerMap_augmentation_le e φ))
        ≫ (modifiedHomologyZeroIsoTateNegOne B).hom := by
    have h := tateCohomologyIsoOfCompatiblePair_negOne_conj e φ
    rw [← Category.assoc] at h
    exact (Iso.comp_inv_eq _).1 h
  -- The two coefficient norm-kernel maps compose to the identity on `{}_{N} B`: over the
  -- trivial layer `P = ⊥` the coefficient norm is the identity (`normEndo_of_eq_bot`) and
  -- the compatible-pair map is the identity on underlying vectors of `A`.
  have hid : (compatibleNormKerMap e φ).comp (coeffNormNormKer B P) = LinearMap.id := by
    ext x
    rw [LinearMap.comp_apply, compatibleNormKerMap_coe, hφ, infTransCoeffIso_hom_hom_apply_coe,
      coeffNormNormKer_coe, normEndo_of_eq_bot B hPbot, LinearMap.id_apply]
  -- The two coefficient `mapQ`s compose to the identity on the modified-homology quotient.
  have hmapQ : ModuleCat.ofHom (Submodule.mapQ _ _ (coeffNormNormKer B P)
          (coeffNormNormKer_augmentation_le B P))
        ≫ ModuleCat.ofHom (Submodule.mapQ _ _ (compatibleNormKerMap e φ)
          (compatibleNormKerMap_augmentation_le e φ))
      = 𝟙 (modifiedHomologyZero B) :=
    ofHom_mapQ_comp_ofHom_mapQ_eq_id _ _ _ _ hid
  -- Assemble: the mapQ composite collapses to the identity, sandwiched by the presentation iso.
  -- (`hmapQ` names its target `modifiedHomologyZero B` so that `Category.id_comp` matches the
  -- source of `(modifiedHomologyZeroIsoTateNegOne B).hom` syntactically; with `𝟙 _` the plain
  -- `rw` failed with "did not find an occurrence of the pattern 𝟙 ?m ≫ ?f".)
  rw [Category.assoc, Category.assoc, hconj]
  slice_lhs 2 3 => rw [hmapQ]
  rw [Category.id_comp, Iso.inv_hom_id]

omit [TotallyDisconnectedSpace G] in
/-- **Degrees `≤ -2` clause** of the trivial-layer identity: over the trivial
layer `quotOfQuot U U = ⊥`, the deflation is `deflationTateNeg` (homology
duality + coinflation + norm over the trivial subgroup), and composed with its
third-isomorphism transport it is the identity on `Ĥⁱ(G/U, A^U)`.

Proof deferred to `profinite-cohom-4-1-1-1-3`. -/
-- blueprint.tex profinite-cohom:def-comp-def (identity/map_id layer, degrees ≤ -2)
-- Length (> 40 lines, rule 6): the degree ≤ -2 clause goes through homology duality
-- (`tateNegIsoHomology`, `tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology`); the
-- statement `hbridge` is spelled out only to fix the `groupHomology.map` form; the trivial-layer
-- identity itself is the extracted `deflationHomology_quotOfQuot_self_transport`. Not circular; the
-- unfolding goes through the API equations `tateProfiniteTransition_eq`/`deflation_apply_neg`.
theorem tateProfiniteTransition_self_neg {U : OpenNormalSubgroup G} (i : ℤ) (hi : i ≤ 0)
    (h2 : i ≤ -2) :
    tateProfiniteTransition A (le_refl (U : Subgroup G)) i hi
      = 𝟙 ((_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants A (U : Subgroup G))) := by
  -- Degree data: `i = -(n+1)` with `n = (-i-1).toNat ≥ 1`.
  obtain ⟨n, hmn⟩ : ∃ n : ℕ, i = -((n : ℤ) + 1) :=
    ⟨(-i - 1).toNat, by
      have hcast : ((-i - 1).toNat : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
      push_cast [hcast]; omega⟩
  have : NeZero n := ⟨by omega⟩
  -- `tateProfiniteTransition` over the self-layer is `deflation` on the trivial
  -- layer `quotOfQuot U U` followed by its third-isomorphism transport iso.
  -- (The transport is the compatible-pair iso directly, *not* `deflationTransportIso`,
  -- since the latter is stated over a `[Fintype G]` ambient whereas here `G` is
  -- profinite; the finite groups in play are the quotients `G/U` and `(G/U)/(U/U)`.)
  -- Expand `deflation` (degrees ≤ -2) as `tateNegIso.hom ≫ deflationHomology ≫ tateNegIso.inv`.
  rw [tateProfiniteTransition_eq, deflation_apply_neg (Rep.quotientToInvariants A (U : Subgroup G))
      (quotOfQuot (U : Subgroup G) (U : Subgroup G)) i hi n hmn, deflationTateNeg_eq]
  -- Post-compose with the (iso, hence mono) target homology comparison so the
  -- transport iso sits next to a `tateNegIsoHomology.hom` and can be descended.
  rw [← cancel_mono (tateNegIsoHomology (Rep.quotientToInvariants A (U : Subgroup G)) i n hmn).hom]
  simp only [Category.assoc, Category.id_comp]
  -- Homology-duality bridge (`Fintype G`-free `Foundations` form): the transport
  -- descends to the `groupHomology.map` transport along the third-isomorphism pair.
  -- `tateNegIsoHomology` is defeq to `tateCohomologyIsoGroupHomology`, so the
  -- `Foundations` lemma proves this restatement directly.
  have hbridge :
      (tateCohomologyIsoOfCompatiblePair
          (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
              le_rfl).symm
          (infTransCoeffIso A (U : Subgroup G) (U : Subgroup G) le_rfl) i).hom
        ≫ (tateNegIsoHomology (Rep.quotientToInvariants A (U : Subgroup G)) i n hmn).hom
      = (tateNegIsoHomology
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
              (quotOfQuot (U : Subgroup G) (U : Subgroup G)))
            i n hmn).hom
        ≫ groupHomology.map
            (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
                le_rfl).symm.symm.toMonoidHom
            (resSymmResHom
                (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
                  le_rfl).symm
                ((Rep.quotientToInvariants A (U : Subgroup G)).quotientToInvariants
                  (quotOfQuot (U : Subgroup G) (U : Subgroup G)))
              ≫ (Rep.resFunctor
                  (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
                      le_rfl).symm.symm.toMonoidHom).map
                  (infTransCoeffIso A (U : Subgroup G) (U : Subgroup G) le_rfl).hom) n :=
    tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology
      (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G) le_rfl).symm
      (infTransCoeffIso A (U : Subgroup G) (U : Subgroup G) le_rfl) i n hmn
  rw [hbridge]
  -- Cancel the `tateNegIsoHomology` inverse–hom pair on the trivial-layer object.
  simp only [Iso.inv_hom_id_assoc]
  -- Collapse `deflationHomology ≫ transport` to `𝟙` by the trivial-layer HOM identity.
  rw [deflationHomology_quotOfQuot_self_transport A U n, Category.comp_id]

omit [TotallyDisconnectedSpace G] in
/-- **Identity layer** of the deflation transition (`\label{profinite-cohom:def-comp-def}`,
identity/`map_id` case), assembled from the three degree clauses by case split on
`i ≤ 0`. -/
-- blueprint.tex profinite-cohom:def-comp-def (identity/map_id layer)
theorem tateProfiniteTransition_self {U : OpenNormalSubgroup G} (i : ℤ) (hi : i ≤ 0) :
    tateProfiniteTransition A (le_refl (U : Subgroup G)) i hi
      = 𝟙 ((_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants A (U : Subgroup G))) := by
  by_cases h0 : i = 0
  · exact tateProfiniteTransition_self_zero A i hi h0
  · by_cases h1 : i = -1
    · exact tateProfiniteTransition_self_negOne A i hi h1
    · exact tateProfiniteTransition_self_neg A i hi (by omega)

omit [TotallyDisconnectedSpace G] in
/-- **Transitivity** of the deflation transition (`\label{profinite-cohom:def-comp-def}`,
composition/`map_comp` case): for `V ≤ U ≤ W` open normal in `G`, deflating
`G/V → G/U → G/W` equals the one-step deflation `G/V → G/W`. This is the
profinite-layer form of the `map_comp` functor law of `tateProfiniteDiagram`.

Proof deferred to `profinite-cohom-4-1-1-2`: instantiate the finite-group
transitivity `deflation_comp_deflation` on the finite quotient `G/V` with the
nested chain `⊥ ⊆ U/V ⊆ W/V`, threading the third-isomorphism transport
isomorphisms `infTransEquiv`/`infTransCoeffIso`. -/
-- blueprint.tex profinite-cohom:def-comp-def (transitivity/map_comp layer)
theorem tateProfiniteTransition_comp {V U W : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (hUW : (U : Subgroup G) ≤ (W : Subgroup G))
    (i : ℤ) (hi : i ≤ 0) :
    tateProfiniteTransition A hVU i hi ≫ tateProfiniteTransition A hUW i hi
      = tateProfiniteTransition A (hVU.trans hUW) i hi := by
  -- Abbreviations: ambient finite quotient `Ḡ = G/V`, coefficients `A' = A^V`.
  have hVn : (V : Subgroup G).Normal := V.isNormal'
  have hUn : (U : Subgroup G).Normal := U.isNormal'
  have hWn : (W : Subgroup G).Normal := W.isNormal'
  set A' := Rep.quotientToInvariants A (V : Subgroup G) with hA'
  -- The two layer subgroups `U/V`, `W/V ⊆ G/V` are normal (image of a normal
  -- subgroup under the surjection `G ↠ G/V`).
  have hVUn : (quotOfQuot (V : Subgroup G) (U : Subgroup G)).Normal :=
    hUn.map (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
  have hVWn : (quotOfQuot (V : Subgroup G) (W : Subgroup G)).Normal :=
    hWn.map (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
  -- Profinite third-isomorphism naturality of deflation (`profinite-cohom-4-1-1-2-3`):
  --   T_VU ≫ def_UW ≫ T_UW = def_second ≫ T'_bridge ≫ T_VW.
  have bridge := deflation_thirdIso_naturality_profinite A (V : Subgroup G)
    (U : Subgroup G) (W : Subgroup G) hVU hUW i hi
  -- Step A (finite ambient `Ḡ = G/V`): `def_VU ≫ def_second ≫ T'_bridge = def_VW`.
  -- This is `deflation_comp_deflation` on the chain `⊥ ≤ U/V ≤ W/V`, with the
  -- trivial base layer collapsed by `deflation_bot_layer` and the shared source
  -- iso `botLayerSourceIso` cancelled (it is epi).
  have hcomp := deflation_comp_deflation A' (⊥ : Subgroup (G ⧸ (V : Subgroup G)))
    (quotOfQuot (V : Subgroup G) (U : Subgroup G))
    (quotOfQuot (V : Subgroup G) (W : Subgroup G))
    bot_le (Subgroup.map_mono hUW) i hi
  -- Collapse the trivial `⊥` base layer on both sides (`deflation_bot_layer`).
  rw [reassoc_of% (deflation_bot_layer A' (quotOfQuot (V : Subgroup G) (U : Subgroup G)) i hi),
    deflation_bot_layer A' (quotOfQuot (V : Subgroup G) (W : Subgroup G)) i hi] at hcomp
  -- Cancel the shared source iso `botLayerSourceIso` (an iso, hence epi).
  have hSA := (cancel_epi (botLayerSourceIso A' i).hom).mp hcomp
  -- Rewrite the `deflationTransportIso` transport of `hSA` into its raw
  -- compatible-pair form (definitional expansion), matching `bridge`.
  simp only [deflationTransportIso] at hSA
  -- Assemble.  Unfold both transition maps to `def ≫ (raw compatible-pair iso)`.
  rw [tateProfiniteTransition_eq, tateProfiniteTransition_eq, tateProfiniteTransition_eq]
  simp only [Category.assoc]
  rw [bridge, ← hSA]
  simp only [Category.assoc]
  rfl

/-- The **deflation inverse system** of `profinite-cohom:tate-profinite` for
`i ≤ 0`: the functor on the poset of open normal subgroups `OpenNormalSubgroup G`
(ordered by inclusion — the **non-opposite** poset, transition maps running
finer → coarser, opposite to the inflation colimit `finiteLayerSystem`), sending
`U` to the Tate cohomology `Ĥⁱ(G/U, A^U)` of the *finite* quotient `G/U`, with the
deflation transitions `tateProfiniteTransition`.

Functoriality (`map_id`, `map_comp`) is transitivity of deflation
(`\label{profinite-cohom:def-comp-def}`); its profinite-layer form is deferred to
`profinite-cohom-4-1-1`. -/
-- blueprint.tex profinite-cohom:tate-profinite (the deflation inverse system over `U`)
-- Transparent wrapper: a `Functor` literal whose `obj`/`map` are known terms.
-- Declared `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def tateProfiniteDiagram (i : ℤ) (hi : i ≤ 0) :
    OpenNormalSubgroup G ⥤ ModuleCat.{u} k where
  obj U := (_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants A (U : Subgroup G))
  map {V U} f := tateProfiniteTransition A
    (show (V : Subgroup G) ≤ (U : Subgroup G) from fun _ hx => (leOfHom f) hx) i hi
  map_id U := tateProfiniteTransition_self A (U := U) i hi
  map_comp _ _ := (tateProfiniteTransition_comp A _ _ i hi).symm

/-- **Tate cohomology of a profinite group** (`\label{profinite-cohom:tate-profinite}`).

For a profinite group `G` and a discrete `G`-module `A`:

* for `i ≤ 0`, the cofiltered **limit** of the deflation inverse system
  `tateProfiniteDiagram A i` (`lim_{U, def} Ĥⁱ(G/U, A^U)`);
* for `i > 0`, the filtered **colimit** of the inflation direct system
  `finiteLayerSystem A i` (`= Hⁱ(G, A)` by `profinite-cohom:colim`).

The two branches carry the opposite transition directions demanded by
`profinite-cohom:tate-profinite-rk`. -/
-- blueprint.tex profinite-cohom:tate-profinite (Def.; Tate cohomology of profinite `G`)
noncomputable def tateProfinite (i : ℤ) : ModuleCat.{u} k :=
  if hi : i ≤ 0 then
    limit (tateProfiniteDiagram A i hi)
  else
    colimit (finiteLayerSystem A i.toNat)

omit [TotallyDisconnectedSpace G] in
/-- For `i ≤ 0`, `tateProfinite A i` is by definition the limit of the deflation
inverse system. -/
theorem tateProfinite_of_nonpos (i : ℤ) (hi : i ≤ 0) :
    tateProfinite A i = limit (tateProfiniteDiagram A i hi) := by
  rw [tateProfinite, dite_eq_left_of_eq_true (eq_true hi)]

omit [TotallyDisconnectedSpace G] in
/-- For `i > 0`, `tateProfinite A i` is by definition the inflation colimit,
i.e. `Hⁱ(G, A)`. -/
theorem tateProfinite_of_pos (i : ℤ) (hi : ¬ i ≤ 0) :
    tateProfinite A i = colimit (finiteLayerSystem A i.toNat) := by
  rw [tateProfinite, dite_eq_right_of_eq_false (eq_false hi)]

omit [TotallyDisconnectedSpace G] in
/-- **Torsion in positive degrees over a general coefficient ring** (`profinite-cohom:torsion`).
For an arbitrary commutative coefficient ring `k` and `A : Rep k G` (`G` profinite),
the positive-degree Tate group `Ĥⁱ(G, A) = Hⁱ(G, A)` (`i ≥ 1`) is a torsion abelian
group. This is the general-`k` analogue of `isTorsion_tateProfinite` (which is stated
for `A : Rep ℤ G` with `IsDiscrete A` in the `Topology` section below); neither the
`Rep ℤ` restriction nor `IsDiscrete` is used in the argument.

For `i ≥ 1`, `tateProfinite A i = colimit (finiteLayerSystem A i.toNat)`
(`tateProfinite_of_pos`). A filtered colimit of torsion modules is torsion: each
element is represented on a finite layer `Hⁿ(G/U, A^U)` (`n = i.toNat ≥ 1`) via
`Concrete.colimit_exists_rep`, and each such layer is annihilated by a positive
integer because `G/U` is finite (`exists_pos_smul_eq_zero_groupCohomology`, stated for
general `A : Rep k G` in `CFT/Foundations/Annihilation.lean`). -/
-- blueprint.tex profinite-cohom:torsion (`Ĥⁱ(G,A)` torsion for `i ≥ 1`, general `k`)
theorem isTorsion_tateProfinite_general {i : ℤ} (hi : 1 ≤ i) :
    IsAddTorsion (tateProfinite A i) := by
  have hpos : ¬ i ≤ 0 := by omega
  have hn : 1 ≤ i.toNat := by omega
  rw [tateProfinite_of_pos A i hpos]
  set n := i.toNat with hndef
  intro x
  have : PreservesColimitsOfShape (OpenNormalSubgroup G)ᵒᵖ (forget (ModuleCat k)) :=
    inferInstance
  obtain ⟨U, y, rfl⟩ := Concrete.colimit_exists_rep (finiteLayerSystem A n) x
  have : (U.unop : Subgroup G).Normal := U.unop.isNormal'
  obtain ⟨m, hmpos, hm⟩ :=
    exists_pos_smul_eq_zero_groupCohomology (Rep.quotientToInvariants A (U.unop : Subgroup G))
      (n := n) hn y
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hmpos, ?_⟩
  calc m • (colimit.ι (finiteLayerSystem A n) U) y
      = (colimit.ι (finiteLayerSystem A n) U) (m • y) := (map_nsmul _ m y).symm
    _ = (colimit.ι (finiteLayerSystem A n) U) 0 := by congr 1
    _ = 0 := map_zero _

/-- **Projection of the profinite Tate limit** onto the layer `Ĥⁱ(G/U, A^U)`
(`i ≤ 0`): the leg of the limit cone. This is the bundled-limit API consumed by
`profinite-cohom-4-2` and the downstream parts. -/
-- blueprint.tex profinite-cohom:tate-profinite (limit projection `Ĥⁱ(G,A) → Ĥⁱ(G/U,A^U)`)
-- Transparent wrapper: the composite `eqToHom _ ≫ limit.π _ U`.
-- Declared `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def tateProfiniteπ (i : ℤ) (hi : i ≤ 0) (U : OpenNormalSubgroup G) :
    tateProfinite A i ⟶ (_root_.tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants A (U : Subgroup G)) :=
  (eqToHom (tateProfinite_of_nonpos A i hi)) ≫ limit.π (tateProfiniteDiagram A i hi) U

omit [TotallyDisconnectedSpace G] in
/-- Compatibility of the limit projections with the deflation transitions: for
`V ≤ U`, projecting to `Ĥⁱ(G/V, A^V)` and then deflating to `Ĥⁱ(G/U, A^U)` equals
projecting directly to `Ĥⁱ(G/U, A^U)`. This is the cone condition of the limit. -/
-- blueprint.tex profinite-cohom:tate-profinite (limit cone compatibility)
theorem tateProfiniteπ_comp_transition (i : ℤ) (hi : i ≤ 0)
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    tateProfiniteπ A i hi V ≫ tateProfiniteTransition A hVU i hi
      = tateProfiniteπ A i hi U := by
  -- `limit.w` gives `π V ≫ diagram.map f = π U`; `diagram.map f` is defeq the transition.
  have hw : limit.π (tateProfiniteDiagram A i hi) V ≫ tateProfiniteTransition A hVU i hi
      = limit.π (tateProfiniteDiagram A i hi) U :=
    limit.w (tateProfiniteDiagram A i hi) (homOfLE (show V ≤ U from hVU))
  -- BUMP (A.1, translation 4): `rw [Category.assoc]` cannot unify the `tateProfinite A i` /
  -- `limit (tateProfiniteDiagram …)` objects at `implicit` transparency; reassociate by a term.
  simp only [tateProfiniteπ]
  exact (Category.assoc _ _ _).trans
    (congrArg (fun m => eqToHom (tateProfinite_of_nonpos A i hi) ≫ m) hw)

end ProfiniteTate

section Topology

/-!
## Topology on Tate cohomology (`profinite-cohom:topology`)

Faithful statements of blueprint `\label{profinite-cohom:topology}` (blueprint.tex
after line ~5340), for `A` finitely generated over `ℤ`:

* **(clause 1a — finiteness of finite layers)** each `Ĥⁱ(G/U, A^U)` is finite
  (`foundations:annihilation`, finite case);
* **(clause 1b — profinite structure)** hence for `i ≤ 0` the group `Ĥⁱ(G, A)` is
  the cofiltered limit of finite groups, i.e. profinite; the topological
  `ProfiniteGrp`/`limit`-structure of this is deferred to the infra proof child
  (see below), the finiteness core is stated here;
* **(clause 2 — discrete torsion)** for `i ≥ 1` the group `Ĥⁱ(G, A) = Hⁱ(G, A)`
  is torsion (`profinite-cohom:torsion`), given the discrete topology;
* **(clause 3 — p-adic degree-0)** `Ĥ⁰(G, A)(p) ≅ A^G ⊗ ℤ_p` when `p^∞ ∣ #G`,
  via `profinite-cohom:norm-padic-cofinal` (`norm_padic_cofinal`,
  `profinite-cohom-2`) applied to `B = A^G` with the norm filtration.

The *topological* structure proper (the `ProfiniteGrp` structure on the `i ≤ 0`
limit, the discrete topology in positive degrees) requires topological
infrastructure on `tateProfinite` that is not yet developed; it is filed as a
follow-up infra child (`profinite-cohom-4-2-1`). The algebraic cores that the
blueprint proof rests on (finiteness of the finite layers; torsion in positive
degrees; the p-adic isomorphism) are stated and proved/deferred here.
-/

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Finiteness of the finite layers** (`profinite-cohom:topology`(i), finite
case). For `A` finitely generated over `ℤ`, each open normal `U`, and every `i`,
the finite-layer Tate group `Ĥⁱ(G/U, A^U)` is finite: `G/U` is finite and `A^U`
is finitely generated over `ℤ`, so `foundations:annihilation` (finite case:
annihilated by `#(G/U)`, subquotient of a f.g. group) applies. This is the input
that makes `Ĥⁱ(G, A)` (`i ≤ 0`) an inverse limit of finite groups, hence
profinite. -/
-- blueprint.tex profinite-cohom:topology (i) (finiteness of `Ĥⁱ(G/U, A^U)`)
theorem finite_tateProfiniteLayer (A : Rep ℤ G) [Module.Finite ℤ A]
    (U : OpenNormalSubgroup G) (i : ℤ) :
    Finite ((_root_.tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants A (U : Subgroup G))) := by
  have : (U : Subgroup G).Normal := U.isNormal'
  -- `A^U = Rep.quotientToInvariants A U` is a submodule of the f.g. `ℤ`-module `A`, hence f.g.
  -- over the Noetherian ring `ℤ` (`foundations:annihilation`, finite case);
  -- `G/U` is a finite group, so `foundations:annihilation` applies to the finite
  -- quotient. The `Module.Finite ℤ (Rep.quotientToInvariants A U)` instance is the remaining input.
  --
  -- NOTE the `Module ℤ` diamond: `A.hV2` (the `Rep`'s declared module, which `A.ρ`
  -- and hence the invariants submodule `A^U` live over) vs. `AddCommGroup.toIntModule ↑A`
  -- (what typeclass search picks for a bare `↑A`). We pin every module argument to
  -- `A.hV2` with `@`, so `Representation.invariants (A.ρ.comp U.subtype)` and its
  -- Noetherian/f.g. facts are all over the same module; a final `convert` absorbs
  -- the harmless (`Subsingleton (Module ℤ ·)`) diamond against the target.
  have hAnoeth : @IsNoetherian ℤ ↑A _ _ A.hV2 := by
    convert isNoetherian_of_isNoetherianRing_of_finite ℤ ↑A using 2
  have hFG := hAnoeth.noetherian
    (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2 (A.ρ.comp (U : Subgroup G).subtype))
  have : Module.Finite ℤ (Rep.quotientToInvariants A (U : Subgroup G)) := by
    convert (@Module.Finite.iff_fg ℤ ↑A _ _ A.hV2
      (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
        (A.ρ.comp (U : Subgroup G).subtype))).mpr hFG using 2
    exact Subsingleton.elim _ _
  exact finite_tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) i

open scoped Multiplicative in
/-- **The finite-group deflation inverse system** (`profinite-cohom:topology`(i),
profinite conclusion). For `A` finitely generated over `ℤ` and `i ≤ 0`, the
deflation inverse system `tateProfiniteDiagram A i` of finite layers
`Ĥⁱ(G/U, A^U)`, viewed as a functor into the category `FiniteGrp` of *finite
discrete groups*: each layer is finite by `finite_tateProfiniteLayer`, its
abelian group is taken multiplicatively (`Multiplicative`) so it lands in
`FiniteGrp`, and the deflation transitions are the multiplicative reinterpretation
(`AddMonoidHom.toMultiplicative`) of the additive `ModuleCat ℤ` transition maps.

This is the lift of the `ModuleCat ℤ` diagram to finite discrete groups demanded
by the Lean-facing note `profinite-cohom:topology-mathlib`; composing with
`forget₂ FiniteGrp ProfiniteGrp` and taking the cofiltered `limit` exhibits
`Ĥⁱ(G, A)` (`i ≤ 0`) as a profinite group. -/
-- blueprint.tex profinite-cohom:topology (i) (finite-layer diagram in `FiniteGrp`)
-- Transparent wrapper: a `Functor` literal whose `obj`/`map` are known terms.
-- Declared `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def tateProfiniteFiniteDiagram (A : Rep ℤ G) [Module.Finite ℤ A]
    (i : ℤ) (hi : i ≤ 0) : OpenNormalSubgroup G ⥤ FiniteGrp.{0} where
  obj U :=
    haveI : Finite ↥((tateProfiniteDiagram A i hi).obj U) :=
      finite_tateProfiniteLayer A U i
    FiniteGrp.of (Multiplicative ↥((tateProfiniteDiagram A i hi).obj U))
  map {V U} f :=
    haveI : Finite ↥((tateProfiniteDiagram A i hi).obj V) :=
      finite_tateProfiniteLayer A V i
    haveI : Finite ↥((tateProfiniteDiagram A i hi).obj U) :=
      finite_tateProfiniteLayer A U i
    FiniteGrp.ofHom
      (((tateProfiniteDiagram A i hi).map f).hom.toAddMonoidHom.toMultiplicative)
  map_id U := by
    have : Finite ↥((tateProfiniteDiagram A i hi).obj U) :=
      finite_tateProfiniteLayer A U i
    ext x
    simp only [CategoryTheory.Functor.map_id, ModuleCat.hom_id]
    rfl
  map_comp {V U W} f g := by
    have : Finite ↥((tateProfiniteDiagram A i hi).obj V) :=
      finite_tateProfiniteLayer A V i
    have : Finite ↥((tateProfiniteDiagram A i hi).obj U) :=
      finite_tateProfiniteLayer A U i
    have : Finite ↥((tateProfiniteDiagram A i hi).obj W) :=
      finite_tateProfiniteLayer A W i
    ext x
    simp only [CategoryTheory.Functor.map_comp, ModuleCat.hom_comp]
    rfl

/-- **Profinite structure on `Ĥⁱ(G, A)` for `i ≤ 0`** (`profinite-cohom:topology`(i),
profinite conclusion). For `A` finitely generated over `ℤ` and `i ≤ 0`, the
`ProfiniteGrp` obtained as the cofiltered `limit` of the finite discrete layers
`Ĥⁱ(G/U, A^U)` (`tateProfiniteFiniteDiagram`, pushed into `ProfiniteGrp` by
`forget₂ FiniteGrp ProfiniteGrp`). By `profinite-cohom:tate-profinite` this is the
topological incarnation of `tateProfinite A i` — the profinite group `Ĥⁱ(G, A)`. -/
-- blueprint.tex profinite-cohom:topology (i) (`Ĥⁱ(G,A)` (i≤0) as a ProfiniteGrp)
-- Transparent wrapper: `limit` of a known functor composite.
-- Declared `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def tateProfiniteProfiniteGrp (A : Rep ℤ G) [Module.Finite ℤ A]
    (i : ℤ) (hi : i ≤ 0) : ProfiniteGrp.{0} :=
  limit (tateProfiniteFiniteDiagram A i hi ⋙ forget₂ FiniteGrp ProfiniteGrp)

/-- **Projection-compatible transport datum** for the `Module.Finite` profinite
structure on `Ĥⁱ(G, A)` (`i ≤ 0`, `profinite-cohom:topology`(i)).

Unlike the bare `Nonempty` faithfulness equivalence of
`tateProfinite_addEquiv_profiniteGrp`, this bundles a *concrete* additive
equivalence `Additive ↥(tateProfiniteProfiniteGrp A i hi) ≃+ Ĥⁱ(G,A)` together
with the record that it commutes with the cofiltered-limit projections: composing
with the `ModuleCat` layer projection `tateProfiniteπ A i hi U` recovers the
underlying function of the `ProfiniteGrp` limit projection
`limit.π (tateProfiniteFiniteDiagram A i hi ⋙ forget₂ FiniteGrp ProfiniteGrp) U`.
This is exactly the datum discarded when the `Nonempty` equivalence is
`Classical.choice`-selected; the continuity lemmas of
`NakayamaTateProfiniteTarget.lean` consume it. -/
-- blueprint.tex profinite-cohom:topology (i) (projection-compatible transport, `i ≤ 0`)
structure TateProfiniteTransportGrp (A : Rep ℤ G) [Module.Finite ℤ A]
    (i : ℤ) (hi : i ≤ 0) where
  /-- The transport additive equivalence `Additive ↥(Ĥⁱ_prof) ≃+ Ĥⁱ(G,A)`. -/
  addEquiv : Additive ↥(tateProfiniteProfiniteGrp A i hi) ≃+ ↥(tateProfinite A i)
  /-- Projection compatibility: `addEquiv` intertwines the `ModuleCat` layer
  projection `tateProfiniteπ` with the `ProfiniteGrp` limit projection. -/
  π_apply : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A i hi)),
    (tateProfiniteπ A i hi U) (addEquiv (Additive.ofMul a))
      = limit.π (tateProfiniteFiniteDiagram A i hi ⋙ forget₂ FiniteGrp ProfiniteGrp) U a

section LimitTransport

/-!
### Transport between a `ProfiniteGrp` limit and a `ModuleCat ℤ` limit

The profinite structure on `Ĥⁱ(G, A)` (`i ≤ 0`) is a limit in `ProfiniteGrp` of a lift of the
deflation diagram `tateProfiniteDiagram A i hi` (a `ModuleCat ℤ` diagram). The two limits have the
same underlying type: both forgetful functors to `Type` preserve limits, and the lift has the same
underlying type-valued functor (`Multiplicative` of the layers). The general statement is
`limitAddEquivOfForgetIsoModule` (any ring, any universe; `limitAddEquivOfForgetIso` is
its `ProfiniteGrp.{0}` / `ModuleCat.{0} ℤ` instance): a natural isomorphism `h` of the
underlying type-valued functors whose components turn multiplication into addition yields an
additive equivalence of the limits, compatible with the projections
(`limitAddEquivOfForgetIsoModule_π`). `tateProfiniteLimitAddEquiv`
composes it with the identification `tateProfinite A i = limit D`; both finite-layer transports
(`tateProfiniteTransportGrp` here, `tateProfiniteTransportGrpOfFinite` in
`TopologyFiniteLayers.lean`) are this construction applied to their diagram.
-/

/-- The isomorphism of underlying types between `limit F` (in `ProfiniteGrp`) and `limit D` (in
`ModuleCat R`, any ring `R`, any universe) induced by an isomorphism `h` of the underlying
type-valued functors: both forgetful functors preserve limits. The `ProfiniteGrp.{0}` /
`ModuleCat.{0} ℤ` instance is `limitForgetIsoOfForgetIso`. -/
-- blueprint.tex profinite-cohom:topology (i) (the two limits have the same underlying set)
noncomputable def limitForgetIsoOfForgetIsoModule {J : Type u} [SmallCategory J]
    {R : Type*} [Ring R] (F : J ⥤ ProfiniteGrp.{u}) (D : J ⥤ ModuleCat.{u} R)
    (h : F ⋙ forget ProfiniteGrp ≅ D ⋙ forget (ModuleCat R)) :
    (forget ProfiniteGrp).obj (limit F) ≅ (forget (ModuleCat R)).obj (limit D) :=
  haveI : PreservesLimit F (forget ProfiniteGrp) := by
    have h1 : PreservesLimit F (forget₂ ProfiniteGrp Profinite ⋙ forget Profinite) :=
      inferInstance
    rwa [HasForget₂.forget_comp] at h1
  preservesLimitIso (forget ProfiniteGrp) F ≪≫ HasLimit.isoOfNatIso h ≪≫
    (preservesLimitIso (forget (ModuleCat R)) D).symm

/-- `limitForgetIsoOfForgetIsoModule` commutes with the limit projections, through `h`. -/
-- blueprint.tex profinite-cohom:topology (i) (the identification respects the projections)
theorem limitForgetIsoOfForgetIsoModule_hom_π {J : Type u} [SmallCategory J]
    {R : Type*} [Ring R] (F : J ⥤ ProfiniteGrp.{u}) (D : J ⥤ ModuleCat.{u} R)
    (h : F ⋙ forget ProfiniteGrp ≅ D ⋙ forget (ModuleCat R)) (j : J) (a : ↥(limit F)) :
    limit.π D j ((limitForgetIsoOfForgetIsoModule F D h).hom a) =
      h.hom.app j (limit.π F j a) := by
  have hc : (limitForgetIsoOfForgetIsoModule F D h).hom ≫ (forget (ModuleCat R)).map
      (limit.π D j) = (forget ProfiniteGrp).map (limit.π F j) ≫ h.hom.app j := by
    rw [limitForgetIsoOfForgetIsoModule, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
      Category.assoc, Category.assoc, preservesLimitIso_inv_π, HasLimit.isoOfNatIso_hom_π,
      preservesLimitIso_hom_π_assoc]
  simpa using ConcreteCategory.congr_hom hc a

/-- **Limits of a `ProfiniteGrp` diagram and of a `ModuleCat R` diagram with the same underlying
types agree additively** (any ring `R`, any universe). If `h : F ⋙ forget ≅ D ⋙ forget` has
components turning multiplication into addition, then `Additive (limit F) ≃+ limit D`. The
`ProfiniteGrp.{0}` / `ModuleCat.{0} ℤ` instance is `limitAddEquivOfForgetIso`. -/
-- blueprint.tex profinite-cohom:topology (i) (the limits agree as abelian groups)
noncomputable def limitAddEquivOfForgetIsoModule {J : Type u} [SmallCategory J]
    {R : Type*} [Ring R] (F : J ⥤ ProfiniteGrp.{u}) (D : J ⥤ ModuleCat.{u} R)
    (h : F ⋙ forget ProfiniteGrp ≅ D ⋙ forget (ModuleCat R))
    (hmul : ∀ (j : J) (x y : ↥(F.obj j)), h.hom.app j (x * y) = h.hom.app j x + h.hom.app j y) :
    Additive ↥(limit F) ≃+ ↥(limit D) :=
  AddEquiv.mk' (Additive.toMul.trans (limitForgetIsoOfForgetIsoModule F D h).toEquiv)
    fun x y => by
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, toMul_add, Iso.toEquiv_fun]
      apply Concrete.limit_ext D
      intro j
      rw [map_add, limitForgetIsoOfForgetIsoModule_hom_π, limitForgetIsoOfForgetIsoModule_hom_π,
        limitForgetIsoOfForgetIsoModule_hom_π, map_mul, hmul]

/-- Projection compatibility of `limitAddEquivOfForgetIsoModule`. -/
-- blueprint.tex profinite-cohom:topology (i) (the additive identification respects projections)
theorem limitAddEquivOfForgetIsoModule_π {J : Type u} [SmallCategory J]
    {R : Type*} [Ring R] (F : J ⥤ ProfiniteGrp.{u}) (D : J ⥤ ModuleCat.{u} R)
    (h : F ⋙ forget ProfiniteGrp ≅ D ⋙ forget (ModuleCat R))
    (hmul : ∀ (j : J) (x y : ↥(F.obj j)), h.hom.app j (x * y) = h.hom.app j x + h.hom.app j y)
    (j : J) (a : ↥(limit F)) :
    limit.π D j (limitAddEquivOfForgetIsoModule F D h hmul (Additive.ofMul a)) =
      h.hom.app j (limit.π F j a) :=
  limitForgetIsoOfForgetIsoModule_hom_π F D h j a

variable {J : Type} [SmallCategory J]

/-- The isomorphism of underlying types between `limit F` (in `ProfiniteGrp`) and `limit D` (in
`ModuleCat ℤ`) induced by an isomorphism `h` of the underlying type-valued functors: both forgetful
functors preserve limits. The `ProfiniteGrp.{0}` / `ModuleCat.{0} ℤ` instance of
`limitForgetIsoOfForgetIsoModule`. -/
-- blueprint.tex profinite-cohom:topology (i) (the two limits have the same underlying set)
-- Transparent wrapper (an instance of `limitForgetIsoOfForgetIsoModule`):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def limitForgetIsoOfForgetIso (F : J ⥤ ProfiniteGrp.{0}) (D : J ⥤ ModuleCat.{0} ℤ)
    (h : F ⋙ forget ProfiniteGrp ≅ D ⋙ forget (ModuleCat ℤ)) :
    (forget ProfiniteGrp).obj (limit F) ≅ (forget (ModuleCat ℤ)).obj (limit D) :=
  limitForgetIsoOfForgetIsoModule F D h

/-- `limitForgetIsoOfForgetIso` commutes with the limit projections, through `h`. -/
-- blueprint.tex profinite-cohom:topology (i) (the identification respects the projections)
theorem limitForgetIsoOfForgetIso_hom_π (F : J ⥤ ProfiniteGrp.{0}) (D : J ⥤ ModuleCat.{0} ℤ)
    (h : F ⋙ forget ProfiniteGrp ≅ D ⋙ forget (ModuleCat ℤ)) (j : J) (a : ↥(limit F)) :
    limit.π D j ((limitForgetIsoOfForgetIso F D h).hom a) = h.hom.app j (limit.π F j a) :=
  limitForgetIsoOfForgetIsoModule_hom_π F D h j a

/-- **Limits of a `ProfiniteGrp` diagram and of a `ModuleCat ℤ` diagram with the same underlying
types agree additively.** If `h : F ⋙ forget ≅ D ⋙ forget` has components turning multiplication
into addition, then `Additive (limit F) ≃+ limit D`. The `ProfiniteGrp.{0}` / `ModuleCat.{0} ℤ`
instance of `limitAddEquivOfForgetIsoModule`. -/
-- blueprint.tex profinite-cohom:topology (i) (the limits agree as abelian groups)
-- Transparent wrapper (an instance of `limitAddEquivOfForgetIsoModule`):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def limitAddEquivOfForgetIso (F : J ⥤ ProfiniteGrp.{0}) (D : J ⥤ ModuleCat.{0} ℤ)
    (h : F ⋙ forget ProfiniteGrp ≅ D ⋙ forget (ModuleCat ℤ))
    (hmul : ∀ (j : J) (x y : ↥(F.obj j)), h.hom.app j (x * y) = h.hom.app j x + h.hom.app j y) :
    Additive ↥(limit F) ≃+ ↥(limit D) :=
  limitAddEquivOfForgetIsoModule F D h hmul

/-- Projection compatibility of `limitAddEquivOfForgetIso`. -/
-- blueprint.tex profinite-cohom:topology (i) (the additive identification respects projections)
theorem limitAddEquivOfForgetIso_π (F : J ⥤ ProfiniteGrp.{0}) (D : J ⥤ ModuleCat.{0} ℤ)
    (h : F ⋙ forget ProfiniteGrp ≅ D ⋙ forget (ModuleCat ℤ))
    (hmul : ∀ (j : J) (x y : ↥(F.obj j)), h.hom.app j (x * y) = h.hom.app j x + h.hom.app j y)
    (j : J) (a : ↥(limit F)) :
    limit.π D j (limitAddEquivOfForgetIso F D h hmul (Additive.ofMul a)) =
      h.hom.app j (limit.π F j a) :=
  limitAddEquivOfForgetIsoModule_π F D h hmul j a

end LimitTransport

/-- **Transport from a `ProfiniteGrp` lift of the deflation diagram to `Ĥⁱ(G, A)`**
(`profinite-cohom:topology`(i), `i ≤ 0`). For a `ProfiniteGrp`-valued functor `F` on the open
normal subgroups whose underlying types are identified with the layers `Ĥⁱ(G/U, A^U)` by `h`
(multiplication going to addition), `limitAddEquivOfForgetIso` followed by the identification
`limit D = Ĥⁱ(G,A)` (`tateProfinite_of_nonpos`). -/
-- blueprint.tex profinite-cohom:topology (i) (transport of a finite-layer lift, `i ≤ 0`)
noncomputable def tateProfiniteLimitAddEquiv (A : Rep ℤ G) (i : ℤ) (hi : i ≤ 0)
    (F : OpenNormalSubgroup G ⥤ ProfiniteGrp.{0})
    (h : F ⋙ forget ProfiniteGrp ≅ tateProfiniteDiagram A i hi ⋙ forget (ModuleCat ℤ))
    (hmul : ∀ (U : OpenNormalSubgroup G) (x y : ↥(F.obj U)),
      h.hom.app U (x * y) = h.hom.app U x + h.hom.app U y) :
    Additive ↥(limit F) ≃+ ↥(tateProfinite A i) :=
  (limitAddEquivOfForgetIso F _ h hmul).trans
    { toFun := eqToHom (tateProfinite_of_nonpos A i hi).symm
      invFun := eqToHom (tateProfinite_of_nonpos A i hi)
      left_inv := fun x => by
        rw [← ConcreteCategory.comp_apply, eqToHom_trans, eqToHom_refl, ConcreteCategory.id_apply]
      right_inv := fun x => by
        rw [← ConcreteCategory.comp_apply, eqToHom_trans, eqToHom_refl, ConcreteCategory.id_apply]
      map_add' := map_add _ }

omit [TotallyDisconnectedSpace G] in
/-- The layer projection `tateProfiniteπ` of the transport `tateProfiniteLimitAddEquiv` is the
`ProfiniteGrp` limit projection, read through `h`. -/
-- blueprint.tex profinite-cohom:topology (i) (transported projection = limit projection)
theorem tateProfiniteπ_tateProfiniteLimitAddEquiv (A : Rep ℤ G) (i : ℤ) (hi : i ≤ 0)
    (F : OpenNormalSubgroup G ⥤ ProfiniteGrp.{0})
    (h : F ⋙ forget ProfiniteGrp ≅ tateProfiniteDiagram A i hi ⋙ forget (ModuleCat ℤ))
    (hmul : ∀ (U : OpenNormalSubgroup G) (x y : ↥(F.obj U)),
      h.hom.app U (x * y) = h.hom.app U x + h.hom.app U y)
    (U : OpenNormalSubgroup G) (a : ↥(limit F)) :
    tateProfiniteπ A i hi U (tateProfiniteLimitAddEquiv A i hi F h hmul (Additive.ofMul a)) =
      h.hom.app U (limit.π F U a) := by
  rw [tateProfiniteLimitAddEquiv, AddEquiv.trans_apply, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    tateProfiniteπ, ← ConcreteCategory.comp_apply, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, limitAddEquivOfForgetIso_π]

/-- **Construction of the projection-compatible transport** for the
`Module.Finite` profinite structure (`profinite-cohom:topology`(i), `i ≤ 0`).

`tateProfiniteLimitAddEquiv` for the finite-layer diagram, whose underlying types are the layers
`Multiplicative Ĥⁱ(G/U, A^U)` (`Multiplicative.toAdd` componentwise). The `Nonempty` statement
`tateProfinite_addEquiv_profiniteGrp` is proved from this construction below. -/
-- blueprint.tex profinite-cohom:topology (i) (projection-compatible transport, `i ≤ 0`)
noncomputable def tateProfiniteTransportGrp (A : Rep ℤ G) [Module.Finite ℤ A]
    (i : ℤ) (hi : i ≤ 0) : TateProfiniteTransportGrp A i hi :=
  let h : (tateProfiniteFiniteDiagram A i hi ⋙ forget₂ FiniteGrp ProfiniteGrp) ⋙
      forget ProfiniteGrp ≅ tateProfiniteDiagram A i hi ⋙ forget (ModuleCat ℤ) :=
    NatIso.ofComponents (fun U =>
      (Multiplicative.toAdd : Multiplicative ↥((tateProfiniteDiagram A i hi).obj U) ≃ _).toIso)
      (fun _ => rfl)
  have hmul : ∀ (U : OpenNormalSubgroup G) (x y : ↥((tateProfiniteFiniteDiagram A i hi ⋙
      forget₂ FiniteGrp ProfiniteGrp).obj U)),
      h.hom.app U (x * y) = h.hom.app U x + h.hom.app U y :=
    fun _ _ _ => rfl
  { addEquiv := tateProfiniteLimitAddEquiv A i hi
      (tateProfiniteFiniteDiagram A i hi ⋙ forget₂ FiniteGrp ProfiniteGrp) h hmul
    π_apply := fun U a => tateProfiniteπ_tateProfiniteLimitAddEquiv A i hi
      (tateProfiniteFiniteDiagram A i hi ⋙ forget₂ FiniteGrp ProfiniteGrp) h hmul U a }

omit [TotallyDisconnectedSpace G] in
/-- **Faithfulness of the profinite structure** (`profinite-cohom:topology`(i)):
the underlying additive group of the profinite group `tateProfiniteProfiniteGrp A i`
is (additively) `Ĥⁱ(G, A) = tateProfinite A i`. Both are the cofiltered limit of
the same finite layers `Ĥⁱ(G/U, A^U)` — one in `ProfiniteGrp`, one in
`ModuleCat ℤ` — so the underlying abelian groups agree; this is what makes
`tateProfiniteProfiniteGrp` *the* profinite topology on `Ĥⁱ(G, A)`.

Proof: the `addEquiv` field of `tateProfiniteTransportGrp` (above). There, both sides are
limits of the *same* finite-layer diagram (multiplicative
vs. additive); the forgetful functors to `Type` create the limits, so both
underlying sets are the section subgroup, and the bijection transports the
group law from `Multiplicative` to `Additive` coordinatewise. -/
-- blueprint.tex profinite-cohom:topology (i) (profinite group is `Ĥⁱ(G,A)`)
theorem tateProfinite_addEquiv_profiniteGrp (A : Rep ℤ G) [Module.Finite ℤ A]
    (i : ℤ) (hi : i ≤ 0) :
    Nonempty (Additive ↥(tateProfiniteProfiniteGrp A i hi) ≃+ ↥(tateProfinite A i)) :=
  ⟨(tateProfiniteTransportGrp A i hi).addEquiv⟩

/-- The profinite Tate group `Ĥⁱ(G, A)` (`i ≤ 0`) is **abelian**: commutativity is
transported from the `ModuleCat ℤ` incarnation `tateProfinite A i` across the
faithfulness equivalence `tateProfinite_addEquiv_profiniteGrp` (commutativity is a
`Prop`, so any choice of equivalence suffices).  Registered on the additive
incarnation `Additive ↥(tateProfiniteProfiniteGrp A i hi)` — reusing the existing
`AddGroup` structure, so no instance diamond — so that the profinite `p`-Sylow
machinery (`abelianProfinitePSylow`, `comap_abelianProfinitePSylow_addEquiv`,
`exact_pSylowMap`) applies to it. -/
-- blueprint.tex profinite-cohom:topology (nonpositive-degree Tate profinite groups are abelian)
noncomputable instance instAddCommGroupAdditiveTateProfiniteProfiniteGrp
    (A : Rep ℤ G) [Module.Finite ℤ A] (i : ℤ) (hi : i ≤ 0) :
    AddCommGroup (Additive ↥(tateProfiniteProfiniteGrp A i hi)) :=
  { (inferInstance : AddGroup (Additive ↥(tateProfiniteProfiniteGrp A i hi))) with
    add_comm := fun x y => by
      obtain ⟨e⟩ := tateProfinite_addEquiv_profiniteGrp A i hi
      apply e.injective
      rw [map_add, map_add, add_comm] }

omit [TotallyDisconnectedSpace G] in
/-- **Layerwise formula for the transported layer projection** for the
`Module.Finite` profinite structure (`profinite-cohom:topology`(i), `i ≤ 0`).

For `v : Ĥⁱ(G,A)`, the layer projection `tateProfiniteπ A i hi U v` is the
`U`-component of the `ProfiniteGrp` limit thread obtained by transporting `v`
across the transport equivalence.  Pointwise consequence of `π_apply`; the bridge
used by the continuity lemmas. -/
-- blueprint.tex profinite-cohom:topology (i) (transported layer projection = limit projection,
-- `i ≤ 0`)
theorem tateProfiniteπ_eq_limitπ_Grp (A : Rep ℤ G) [Module.Finite ℤ A]
    (i : ℤ) (hi : i ≤ 0) (U : OpenNormalSubgroup G) (v : ↥(tateProfinite A i)) :
    (tateProfiniteπ A i hi U) v
      = limit.π (tateProfiniteFiniteDiagram A i hi ⋙ forget₂ FiniteGrp ProfiniteGrp) U
          (Additive.toMul ((tateProfiniteTransportGrp A i hi).addEquiv.symm v)) := by
  have h := (tateProfiniteTransportGrp A i hi).π_apply U
    (Additive.toMul ((tateProfiniteTransportGrp A i hi).addEquiv.symm v))
  have harg : ((tateProfiniteTransportGrp A i hi).addEquiv)
      (Additive.ofMul (Additive.toMul
        ((tateProfiniteTransportGrp A i hi).addEquiv.symm v))) = v := by
    change (tateProfiniteTransportGrp A i hi).addEquiv
      ((tateProfiniteTransportGrp A i hi).addEquiv.symm v) = v
    exact (tateProfiniteTransportGrp A i hi).addEquiv.apply_symm_apply v
  rw [harg] at h
  exact h

omit [TotallyDisconnectedSpace G] in
/-- **Torsion in positive degrees** (`profinite-cohom:topology`(i), `i ≥ 1`
clause, algebraic core). For a discrete `G`-module `A`, the Tate cohomology
`Ĥⁱ(G, A) = Hⁱ(G, A)` is torsion for `i ≥ 1` (`profinite-cohom:torsion`); it is
given the discrete topology (the topological statement is deferred to the infra
child). -/
-- blueprint.tex profinite-cohom:topology (i) (`Ĥⁱ(G,A)` torsion for `i ≥ 1`)
theorem isTorsion_tateProfinite {A : Rep ℤ G} (_hA : IsDiscrete A) {i : ℤ}
    (hi : 1 ≤ i) :
    IsAddTorsion (tateProfinite A i) :=
  -- The argument uses neither `IsDiscrete A` nor the `Rep ℤ` restriction; it is a
  -- specialisation of the general-`k` result `isTorsion_tateProfinite_general`.
  isTorsion_tateProfinite_general A hi

/-- **The discrete topology in positive degrees** (`profinite-cohom:topology`(i),
final sentence). For `i ≥ 1` the Tate cohomology group `Ĥⁱ(G, A) = Hⁱ(G, A)` is
given the *discrete* topology. This is a topological *choice* the blueprint
attaches to positive-degree Tate cohomology (consistent with it being torsion,
`isTorsion_tateProfinite`): unlike the `i ≤ 0` case — where the topology is the
non-trivial cofiltered-limit (profinite) topology `tateProfiniteProfiniteGrp` —
for `i ≥ 1` the group carries the bottom topology `⊥`. We record it as a
`TopologicalSpace` on the underlying group of `tateProfinite A i`. -/
-- blueprint.tex profinite-cohom:topology (i) (discrete topology for `i ≥ 1`)
@[reducible] def tateProfinitePosTopology {A : Rep ℤ G} {i : ℤ} (_hi : 1 ≤ i) :
    TopologicalSpace ↥(tateProfinite A i) := ⊥

omit [TotallyDisconnectedSpace G] in
/-- The positive-degree topology `tateProfinitePosTopology` on `Ĥⁱ(G, A)`
(`i ≥ 1`) is discrete (`profinite-cohom:topology`(i), final sentence). -/
-- blueprint.tex profinite-cohom:topology (i) (positive-degree topology is discrete)
theorem discreteTopology_tateProfinitePos {A : Rep ℤ G} {i : ℤ} (hi : 1 ≤ i) :
    @DiscreteTopology ↥(tateProfinite A i) (tateProfinitePosTopology (A := A) (i := i) hi) := by
  let : TopologicalSpace ↥(tateProfinite A i) := tateProfinitePosTopology (A := A) (i := i) hi
  exact ⟨rfl⟩

omit [TotallyDisconnectedSpace G] in
/-- With the discrete topology, positive-degree Tate cohomology `Ĥⁱ(G, A)`
(`i ≥ 1`) is a topological additive group (`profinite-cohom:topology`(i)). -/
-- blueprint.tex profinite-cohom:topology (i) (positive-degree group is a topological group)
theorem isTopologicalAddGroup_tateProfinitePos {A : Rep ℤ G} {i : ℤ} (hi : 1 ≤ i) :
    @IsTopologicalAddGroup ↥(tateProfinite A i)
      (tateProfinitePosTopology (A := A) (i := i) hi) _ := by
  let := tateProfinitePosTopology (A := A) (i := i) hi
  have : DiscreteTopology ↥(tateProfinite A i) := discreteTopology_tateProfinitePos hi
  infer_instance

/- **The degree-0 `p`-primary Tate group is the `p`-adic completion of `A^G`**
(`profinite-cohom:topology`(ii), `Ĥ⁰(G,A)(p) ≅ A^G ⊗ ℤ_p`).

This result is NOT stated here. `Tate.lean` cannot see the norm filtration
`normFiltration`/`invLimPrimary` (they live in `TateProfiniteZeroInvLim.lean`,
which imports `Tate.lean`), and the faithful model of the degree-`0` `p`-part is
`Ĥ⁰(G,A)(p) = varprojlim_V (A^G/N_{G/V}A^V)(p) = invLimPrimary (normFiltration A) p`
(blueprint convention `A(p) = varprojlim A_i(p)`), NOT the abstract
`AddCommGroup.primaryComponent` of the limit — those disagree already for
`A^G = ℤ`, where the limit is `≃+ ℤ_p` (torsion-free, so `primaryComponent = 0`)
while `invLimPrimary = ℤ_p ≠ 0` (see `UniversalNorms.invLimPrimary`).

The faithful statement is therefore RELOCATED to
`ContinuousCohomology.tateProfiniteZero_padic_iso` in
`TateProfiniteNormMult.lean` (whose norm-multiplicativity lemmas the proof
chains through `norm_padic_cofinal`), phrased with `invLimPrimary`. -/
-- blueprint.tex profinite-cohom:topology (ii) (`Ĥ⁰(G,A)(p) ≅ A^G ⊗ ℤ_p`)

end Topology

end ContinuousCohomology
