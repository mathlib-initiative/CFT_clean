/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NormImageTrivialTermCompact


/-!
# Compact-Hausdorff Tate term topology on the residual trivial-rep column term `X₁`

This module builds the compact-Hausdorff Tate **term** topology on the left
(`X₁`) term of the finite-layer surjectivity column `surjColumn A A'' j U`
(`CFT/ClassFormations/SurjectivityColumn.lean`),

  `(surjColumn A A'' j U).X₁ = Rep.trivial k (G ⧸ U) (residualA' A A'' j U)`
  (`surjColumn_X₁`),

where `residualA' A A'' j U := LinearMap.ker (normImageMap A A'' j U)` is a
submodule of the middle-term coefficient `normImage A U`.  The residual term
topology is built as the **subspace** topology inside the middle-term
(`X₂`) trivial-rep norm-image topology delivered by
`CFT/ClassFormations/NormImageTrivialTermCompact.lean`
(`normImageTrivialCoeffTopology` / `normImageTrivialTermTopology`).

This is the general-Tate-degree analogue, for the `surjColumn` column, of the
degree-`0` residual constructions `flexCoeffTopology` /
`flexResidualInvariantsTopology`
(`CFT/ClassFormations/DegreeZeroFlexibilityResidualCompact.lean`) and of the
fibre-system residual constructions `residualNormImageCoeffTopology` /
`residualNormImageTermTopology`
(`CFT/ClassFormations/ResidualNormImageHomologyCompact.lean`).

## Structure

1. **Generic term-map injectivity** (`tateTermTopo_map_injective`) — a reusable
   engine: an injective coefficient morphism `ψ : M ⟶ N` of `(G ⧸ U)`-reps
   induces, in every Tate degree `i`, an injective term map
   `(tateComplex.map ψ).f i`.  Additive-injectivity mirror of the continuity
   engine `tateTermTopo_continuous_map`
   (`CFT/ClassFormations/TransportTermContinuity.lean`).
2. **Residual coefficient topology** (`residualA'CoeffTopology`) — the subspace
   topology on `residualA' A A'' j U ⊆ normImage A U`, induced from the compact
   Hausdorff `normImageTrivialCoeffTopology`; closed (`ker (normImageMap …)`,
   preimage of `{0}` under the continuous coefficient map
   `surjColumn_g_continuous_coeff`), hence compact + T2 + topological add group.
3. **Residual term topology** (`residualA'TrivialTermTopology`) and its
   compactness / Hausdorffness, via the generic engines of
   `NormImageTrivialTermCompact.lean`.
4. **Left→middle leg** — continuity (`surjColumn_f_continuous_tate`) and
   injectivity (`surjColumn_f_injective_tate`) of the degree-`i` Tate-functor
   image of the residual inclusion `surjColumn`-leg `f`.

Blueprint `cf:tate-les-lc`(i) (blueprint.tex ~7250–7356, snake step ~7436–7438).
-/

@[expose] public section

open CategoryTheory ContinuousCohomology Representation

namespace ClassFieldTheory

universe u

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules.
noncomputable local instance instFintypeOfFiniteResidualTrivialTermCompact (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-! ## Generic term-map injectivity engine -/

section GenericInjective

variable {U : OpenNormalSubgroup G} [Finite (G ⧸ U.toSubgroup)]

omit [Finite (G ⧸ U.toSubgroup)] in
/-- **Coefficient-wise term-map injectivity engine.**  If a coefficient morphism
`ψ : M ⟶ N` of `(G ⧸ U)`-representations is injective on underlying modules, then
for every degree `i` the degree-`i` component `(tateComplex.map ψ).f i` is
injective.  In nonnegative degree the term map is coordinatewise postcomposition
`fun c x => ψ.hom (c x)`; in strictly negative degree it is
`Finsupp.mapRange.linearMap ψ.hom`, injective by `Finsupp.mapRange_injective`.
Additive-injectivity mirror of `tateTermTopo_continuous_map`. -/
-- blueprint.tex cf:tate-les-lc(i) (left→middle term-map injectivity)
theorem tateTermTopo_map_injective {M N : Rep k (G ⧸ U.toSubgroup)} (ψ : M ⟶ N)
    (hψ : Function.Injective ⇑ψ.hom) (i : ℤ) :
    Function.Injective ⇑((tateComplex.map ψ).f i).hom := by
  classical
  match i with
  | (n : ℕ) =>
      -- Nonnegative degree: the term map is `fun c x => ψ.hom (c x)` (rfl).
      change Function.Injective
        (fun c : (Fin n → (G ⧸ U.toSubgroup)) → M.V => fun x => ψ.hom (c x))
      intro a b hab
      funext x
      exact hψ (congrFun hab x)
  | .negSucc m =>
      -- Strictly negative degree: the term map is `Finsupp.mapRange.linearMap ψ.hom`.
      have hmap : ((tateComplex.map ψ).f (Int.negSucc m)).hom
          = Finsupp.mapRange.linearMap ψ.hom.toLinearMap := by
        simp only [CochainComplex.ConnectData.map_f]
        exact groupHomology.chainsMap_id_f_hom_eq_mapRange m ψ
      rw [hmap]
      change Function.Injective
        (Finsupp.mapRange ⇑ψ.hom.toLinearMap (map_zero ψ.hom.toLinearMap))
      exact Finsupp.mapRange_injective _ (map_zero ψ.hom.toLinearMap) hψ

end GenericInjective

/-! ## Residual coefficient topology on `A'(U) = ker(N_U(j)) ⊆ UN_U(A)` -/

section CoefficientTopology

variable {A A'' : Rep k G}

/-- **Coefficient topology on the residual trivial-rep column term** `A'(U)`:
the subspace topology on `residualA' A A'' j U ⊆ normImage A U`, induced along
the submodule inclusion `(residualA' A A'' j U).subtype` from the compact
Hausdorff middle-term coefficient topology `normImageTrivialCoeffTopology`.
General-Tate-degree analogue of `flexResidualInvariantsTopology`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U) = ker(N_U(j))` subspace topology)
@[reducible] noncomputable def residualA'CoeffTopology
    (hlcA : IsLevelCompact A) (A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G) :
    TopologicalSpace ↥(residualA' A A'' j U) :=
  TopologicalSpace.induced (residualA' A A'' j U).subtype (normImageTrivialCoeffTopology hlcA U)

variable (U : OpenNormalSubgroup G)

/-- **`A'(U) = ker(N_U(j))` is closed** in the compact Hausdorff middle-term
coefficient `normImage A U`: as a set it is `⇑(surjColumn …).g.hom ⁻¹' {0}`, the
preimage of the closed singleton `{0}` (target Hausdorff) under the continuous
coefficient map `surjColumn_g_continuous_coeff` (which requires the blueprint's
"continuous maps" clause `IsContinuousFixedMap` on `j`).  General-Tate-degree
analogue of `residualNormSubmodule_isClosed`. -/
-- blueprint.tex cf:tate-les-lc(i) (`N_U(j) : UN_U(A) → UN_U(A'')` continuous)
theorem normImageMap_continuous_coeff (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (j : A ⟶ A'') (hj : IsContinuousFixedMap hlcA hlcA'' j) :
    @Continuous _ _ (normImageTrivialCoeffTopology hlcA U)
      (normImageTrivialCoeffTopology hlcA'' U) ⇑(normImageMap A A'' j U) := by
  let tN : TopologicalSpace ↥(normImage A U) := normImageTrivialCoeffTopology hlcA U
  let tN'' : TopologicalSpace ↥(normImage A'' U) := normImageTrivialCoeffTopology hlcA'' U
  let tI : TopologicalSpace (invariants A.ρ) := invariantsTopology hlcA
  let tI'' : TopologicalSpace (invariants A''.ρ) := invariantsTopology hlcA''
  have key : @Continuous _ _ (normImageTrivialCoeffTopology hlcA U) (invariantsTopology hlcA'')
      (fun x : normImage A U => invariantsCoeffMap j (normImageInvIncl A U x)) :=
    (invariantsCoeffMap_continuous hlcA hlcA'' j hj).comp
      (@continuous_induced_dom _ _ (normImageInvIncl A U) (invariantsTopology hlcA))
  exact continuous_induced_rng.mpr (Continuous.congr key (fun x => Subtype.ext (by
    rw [invariantsCoeffMap_coe, normImageInvIncl_coe, Function.comp_apply, normImageInvIncl_coe,
      normImageMap_coe])))

/-- **`A'(U) = ker(N_U(j))` is closed** in the compact Hausdorff middle-term
coefficient `normImage A U`: as a set it is `⇑(normImageMap …) ⁻¹' {0}`, the
preimage of the closed singleton `{0}` (target Hausdorff) under the continuous
coefficient map `normImageMap_continuous_coeff` (which requires the blueprint's
"continuous maps" clause `IsContinuousFixedMap` on `j`).  General-Tate-degree
analogue of `residualNormSubmodule_isClosed`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U)` closed in `UN_U(A)`)
theorem residualA'_isClosed (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (j : A ⟶ A'') (hj : IsContinuousFixedMap hlcA hlcA'' j) :
    @IsClosed _ (normImageTrivialCoeffTopology hlcA U)
      (SetLike.coe (residualA' A A'' j U)) := by
  let tN : TopologicalSpace ↥(normImage A U) := normImageTrivialCoeffTopology hlcA U
  let tN'' : TopologicalSpace ↥(normImage A'' U) := normImageTrivialCoeffTopology hlcA'' U
  have : @T2Space _ tN'' := normImageTrivialCoeffTopology_t2Space hlcA'' U
  have hcont : @Continuous _ _ tN tN'' ⇑(normImageMap A A'' j U) :=
    normImageMap_continuous_coeff U hlcA hlcA'' j hj
  have hset : (SetLike.coe (residualA' A A'' j U) : Set ↥(normImage A U))
      = ⇑(normImageMap A A'' j U) ⁻¹' {0} := by
    ext x
    simp only [residualA', SetLike.mem_coe, LinearMap.mem_ker, Set.mem_preimage,
      Set.mem_singleton_iff]
  rw [hset]
  exact @IsClosed.preimage _ _ tN tN'' _ hcont _
    (@isClosed_singleton _ tN'' (@T2Space.t1Space _ tN'' ‹_›) 0)

/-- `A'(U)` is compact: homeomorphic (via the inducing injective inclusion) to the
closed subset `SetLike.coe (residualA' …)` (`residualA'_isClosed`) of the compact
`normImage A U`. -/
-- blueprint.tex cf:tate-les-lc(i)
theorem residualA'CoeffTopology_compactSpace (hlcA : IsLevelCompact A)
    (hlcA'' : IsLevelCompact A'') (j : A ⟶ A'') (hj : IsContinuousFixedMap hlcA hlcA'' j) :
    @CompactSpace _ (residualA'CoeffTopology hlcA A'' j U) := by
  let tR : TopologicalSpace ↥(residualA' A A'' j U) := residualA'CoeffTopology hlcA A'' j U
  let tN : TopologicalSpace ↥(normImage A U) := normImageTrivialCoeffTopology hlcA U
  have : @CompactSpace _ tN := normImageTrivialCoeffTopology_compactSpace hlcA U
  have hind : Topology.IsInducing ⇑(residualA' A A'' j U).subtype := ⟨rfl⟩
  have huniv : IsCompact (Set.univ : Set ↥(residualA' A A'' j U)) := by
    rw [hind.isCompact_iff, Set.image_univ]
    have hrange : Set.range ⇑(residualA' A A'' j U).subtype
        = SetLike.coe (residualA' A A'' j U) := Subtype.range_val
    rw [hrange]
    exact (residualA'_isClosed U hlcA hlcA'' j hj).isCompact
  exact ⟨huniv⟩

/-- `A'(U)` is Hausdorff: a subspace of the Hausdorff `normImage A U`. -/
-- blueprint.tex cf:tate-les-lc(i)
theorem residualA'CoeffTopology_t2Space (hlcA : IsLevelCompact A) (j : A ⟶ A'') :
    @T2Space _ (residualA'CoeffTopology hlcA A'' j U) := by
  let tN : TopologicalSpace ↥(normImage A U) := normImageTrivialCoeffTopology hlcA U
  have : @T2Space _ tN := normImageTrivialCoeffTopology_t2Space hlcA U
  exact @T2Space.of_injective_continuous _ _ (residualA'CoeffTopology hlcA A'' j U) tN _
    ⇑(residualA' A A'' j U).subtype (Subtype.val_injective)
    (@continuous_induced_dom _ _ _ tN)

/-- `A'(U)` is a topological additive group: induced along the `AddMonoidHom`
inclusion from the topological additive group `normImage A U`. -/
-- blueprint.tex cf:tate-les-lc(i)
theorem residualA'CoeffTopology_isTopologicalAddGroup (hlcA : IsLevelCompact A) (j : A ⟶ A'') :
    @IsTopologicalAddGroup _ (residualA'CoeffTopology hlcA A'' j U) _ := by
  let tN : TopologicalSpace ↥(normImage A U) := normImageTrivialCoeffTopology hlcA U
  have : @IsTopologicalAddGroup _ tN _ :=
    normImageTrivialCoeffTopology_isTopologicalAddGroup hlcA U
  exact isTopologicalAddGroup_induced (residualA' A A'' j U).subtype

end CoefficientTopology

/-! ## Residual term topology on the trivial-rep column term `X₁` -/

section TermTopology

variable {A A'' : Rep k G}

/-- **Term topology on the residual trivial-rep column term** `X₁`
`Rep.trivial k (G ⧸ U) (residualA' A A'' j U)`: the Pi/`Finsupp` topology on
`(tateComplex …).X i` with coefficient factor `residualA'CoeffTopology`.
General-Tate-degree analogue of `residualNormImageTermTopology`. -/
-- blueprint.tex cf:tate-les-lc(i)
@[reducible] noncomputable def residualA'TrivialTermTopology
    (hlcA : IsLevelCompact A) (A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (i : ℤ) :
    TopologicalSpace
      ((tateComplex (Rep.trivial k (G ⧸ U.toSubgroup) (residualA' A A'' j U))).X i) :=
  tateTermTopo U (Rep.trivial k (G ⧸ U.toSubgroup) (residualA' A A'' j U))
    (residualA'CoeffTopology hlcA A'' j U) i

variable (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]

/-- Each residual trivial-rep Tate term is compact. -/
-- blueprint.tex cf:tate-les-lc(i)
theorem residualA'TrivialTermTopology_compactSpace (hlcA : IsLevelCompact A)
    (hlcA'' : IsLevelCompact A'') (j : A ⟶ A'') (hj : IsContinuousFixedMap hlcA hlcA'' j)
    (i : ℤ) :
    @CompactSpace _ (residualA'TrivialTermTopology hlcA A'' j U i) :=
  tateTermTopo_compactSpace (M := Rep.trivial k (G ⧸ U.toSubgroup) (residualA' A A'' j U))
    (residualA'CoeffTopology hlcA A'' j U)
    (residualA'CoeffTopology_compactSpace U hlcA hlcA'' j hj) i

/-- Each residual trivial-rep Tate term is Hausdorff. -/
-- blueprint.tex cf:tate-les-lc(i)
theorem residualA'TrivialTermTopology_t2Space (hlcA : IsLevelCompact A) (j : A ⟶ A'')
    (i : ℤ) :
    @T2Space _ (residualA'TrivialTermTopology hlcA A'' j U i) :=
  tateTermTopo_t2Space (M := Rep.trivial k (G ⧸ U.toSubgroup) (residualA' A A'' j U))
    (residualA'CoeffTopology hlcA A'' j U)
    (residualA'CoeffTopology_t2Space U hlcA j) i

end TermTopology

/-! ## Left→middle leg: continuity and injectivity of the residual inclusion image -/

section LegMapContinuity

variable {A A'' : Rep k G} (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]

/-- The coefficient underlying map of the `surjColumn` left→middle leg `f` is the
submodule inclusion `A'(U) ↪ UN_U(A)`. -/
theorem surjColumn_f_hom_apply (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G)
    (x : residualA' A A'' j U) :
    ((surjColumn A A'' j U).f.hom x : normImage A U) = (x : normImage A U) := rfl

omit [Finite (G ⧸ U.toSubgroup)] in
/-- **Coefficient continuity of the `surjColumn` left→middle leg** `f`: the
inclusion `A'(U) ↪ UN_U(A)` is continuous for `residualA'CoeffTopology` (induced)
and `normImageTrivialCoeffTopology`. -/
-- blueprint.tex cf:tate-les-lc(i) (residual inclusion coefficient continuity)
theorem surjColumn_f_continuous_coeff (hlcA : IsLevelCompact A) (j : A ⟶ A'') :
    @Continuous _ _ (residualA'CoeffTopology hlcA A'' j U)
      (normImageTrivialCoeffTopology hlcA U)
      ⇑(surjColumn A A'' j U).f.hom := by
  let tR : TopologicalSpace ↥(residualA' A A'' j U) := residualA'CoeffTopology hlcA A'' j U
  let tN : TopologicalSpace ↥(normImage A U) := normImageTrivialCoeffTopology hlcA U
  refine Continuous.congr ?_ (fun x => rfl)
  exact @continuous_induced_dom _ _ (residualA' A A'' j U).subtype tN

/-- **Continuity of the degree-`i` Tate-functor image of the `surjColumn`
left→middle leg** `f` (the residual inclusion `A'(U) ↪ UN_U(A)`), for the residual
and middle-term term topologies.  This is the `hf_cont` input consumed by
`scLayer_continuous_tateδ` on the `surjColumn` layers.  Lift of
`surjColumn_f_continuous_coeff` through the Pi/`Finsupp` tower via
`tateTermTopo_continuous_map`. -/
-- blueprint.tex cf:tate-les-lc(i) (left→middle term-map continuity)
theorem surjColumn_f_continuous_tate (hlcA : IsLevelCompact A) (j : A ⟶ A'') (i : ℤ) :
    @Continuous _ _ (residualA'TrivialTermTopology hlcA A'' j U i)
      (normImageTrivialTermTopology hlcA U i)
      ⇑((tateComplex.map (surjColumn A A'' j U).f).f i).hom :=
  tateTermTopo_continuous_map (U := U) (surjColumn A A'' j U).f
    (residualA'CoeffTopology hlcA A'' j U) (normImageTrivialCoeffTopology hlcA U)
    (residualA'CoeffTopology_isTopologicalAddGroup U hlcA j)
    (normImageTrivialCoeffTopology_isTopologicalAddGroup hlcA U)
    (surjColumn_f_continuous_coeff U hlcA j) i

omit [Finite (G ⧸ U.toSubgroup)] in
/-- **Injectivity of the degree-`i` Tate-functor image of the `surjColumn`
left→middle leg** `f`, the `hf_inj` input consumed by `scLayer_continuous_tateδ`.
The coefficient map is the injective inclusion `A'(U) ↪ UN_U(A)`; injectivity
lifts through the Pi/`Finsupp` tower by `tateTermTopo_map_injective`. -/
-- blueprint.tex cf:tate-les-lc(i) (left→middle term-map injectivity)
theorem surjColumn_f_injective_tate (A A'' : Rep k G) (j : A ⟶ A'') (i : ℤ) :
    Function.Injective ⇑((tateComplex.map (surjColumn A A'' j U).f).f i).hom :=
  tateTermTopo_map_injective (U := U) (surjColumn A A'' j U).f
    (fun a b hab => Subtype.ext (by
      rw [← surjColumn_f_hom_apply A A'' j U a, ← surjColumn_f_hom_apply A A'' j U b, hab])) i

end LegMapContinuity

end ClassFieldTheory
