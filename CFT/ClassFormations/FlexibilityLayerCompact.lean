/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.TateLESDefs
import CFT.ClassFormations.FlexibilityProduct
import CFT.ClassFormations.RestrictedDeflationTransition
import CFT.Foundations.Annihilation

/-!
# Part 9: compact topology on the flexibility Tate layers `Θⁱ(G/U, A(U))`

This module builds the coefficient-level and cochain-term-level compact Hausdorff
topological-group structure on the flexibility layers of the flexibility lemma
`\label{cf:flexibility}` (blueprint.tex ~7353–7368). It is the flexibility-side
mirror of the `CoefficientTopology` and `TermTopology` sections of
`CFT/Duality/FiniteLayerCompact.lean`, whose coefficient module was the whole
fixed layer `Hom(A,C)^U`; here the coefficient is the *flexibility submodule*
`A(U) = F.residualRep U`, a **closed** `G`-submodule of the compact ambient layer
`A^U = Rep.quotientToInvariants A U.toSubgroup`, carrying the induced subspace topology.

## Faithfulness note (closedness)

The blueprint (`cf:flexibility`) requires each `A(U) ⊆ A^U` to be a **closed**
`G`-submodule. The bundled `FlexibleFamily` structure encodes closedness only as
`G/U`-invariance (`invt`), which is *not* topological closedness. Compactness of
`A(U)` as a subspace of the compact Hausdorff `A^U` genuinely needs topological
closedness, and `FlexibleFamily` carries no topology (`hlc`), so closedness
cannot be one of its fields. We thread it as an explicit hypothesis

  `hcl : ∀ V, @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))`

i.e. `A(V) = F.sub V` is closed in `A^V` for the level-compact topology
`hlc.topology V`. This is a faithful blueprint premise, not a strengthening of
any conclusion.

## Main definitions

* `flexCoeffTopology hlc F U` — the subspace topology on `A(U) = F.residualRep U`
  induced from `hlc.topology U.toOpenSubgroup` on the ambient layer `A^U`.
* `flexTermTopology hlc F U j` — the product/`Finsupp` topology on the
  degree-`j` term of `tateComplex (F.residualRep U)`.

with the accompanying `CompactSpace` / `T2Space` / `IsTopologicalAddGroup`
instances.
-/

open CategoryTheory CFT.ProfiniteCohomology Representation

namespace CFT.ClassFormations

universe u

/-- `Fintype` from `Finite`, local to this module: the presentation isos and finite sums
need an enumeration of the finite (quotient) groups the statements carry as `[Finite _]`. -/
noncomputable local instance instFintypeOfFiniteFlexibilityLayerCompact (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

section CoefficientTopology

variable {A : Rep k G}

/-- **Subspace topology on the flexibility coefficient module** `A(U) = F.residualRep U`
(`cf:flexibility`, blueprint.tex ~7353). The carrier `↥(F.residualRep U)` is defeq
to `↥(F.sub U)`, a subtype of the ambient compact layer
`A^U = Rep.quotientToInvariants A U.toSubgroup`.
We give it the topology induced by `Subtype.val` from the level-compact topology
`hlc.topology U.toOpenSubgroup` on `A^U`. -/
-- blueprint.tex cf:flexibility (compact coefficient topology, i ≤ -2)
@[reducible] noncomputable def flexCoeffTopology
    (hlc : IsLevelCompact A) (F : FlexibleFamily A) (U : OpenNormalSubgroup G) :
    TopologicalSpace ↥(F.residualRep U) :=
  TopologicalSpace.induced
    (Subtype.val : ↥(F.residualRep U) → ↥(Rep.quotientToInvariants A U.toSubgroup))
    (hlc.topology U.toOpenSubgroup)

/-- **`A(U)` is compact** for `flexCoeffTopology`: it is the `hcl`-closed subset
`A(U) ⊆ A^U` (`cf:flexibility`, closed submodule `A(U)`) of the compact ambient
layer `A^U` (`hlc.compactSpace`); a closed subset of a compact space is compact. -/
-- blueprint.tex cf:flexibility (closed submodule A(U) ⇒ compact coefficient)
theorem flexCoeffTopology_compactSpace
    (hlc : IsLevelCompact A) (F : FlexibleFamily A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    (U : OpenNormalSubgroup G) :
    @CompactSpace _ (flexCoeffTopology hlc F U) := by
  let tX : TopologicalSpace ↥(Rep.quotientToInvariants A U.toSubgroup) :=
      hlc.topology U.toOpenSubgroup
  have : @CompactSpace _ tX := hlc.compactSpace U.toOpenSubgroup
  have hcl' : @IsClosed _ tX (SetLike.coe (F.sub U)) := hcl U
  exact isCompact_iff_compactSpace.mp hcl'.isCompact

/-- **`A(U)` is Hausdorff** for `flexCoeffTopology`: a subspace of the Hausdorff
ambient layer `A^U` (`hlc.t2Space`). -/
-- blueprint.tex cf:flexibility (compact coefficient Hausdorff)
theorem flexCoeffTopology_t2Space
    (hlc : IsLevelCompact A) (F : FlexibleFamily A) (U : OpenNormalSubgroup G) :
    @T2Space _ (flexCoeffTopology hlc F U) := by
  let tX : TopologicalSpace ↥(Rep.quotientToInvariants A U.toSubgroup) :=
      hlc.topology U.toOpenSubgroup
  have : @T2Space _ tX := hlc.t2Space U.toOpenSubgroup
  exact @T2Space.of_injective_continuous _ _ (flexCoeffTopology hlc F U) tX _
    (Subtype.val : ↥(F.residualRep U) → ↥(Rep.quotientToInvariants A U.toSubgroup))
    Subtype.val_injective (@continuous_induced_dom _ _ _ tX)

/-- **`A(U)` is a topological additive group** for `flexCoeffTopology`: a submodule
(hence additive subgroup) of the topological additive group ambient layer `A^U`
(`hlc.topologicalAddGroup`, `Submodule.isTopologicalAddGroup`). -/
-- blueprint.tex cf:flexibility (compact coefficient topological add group)
theorem flexCoeffTopology_isTopologicalAddGroup
    (hlc : IsLevelCompact A) (F : FlexibleFamily A) (U : OpenNormalSubgroup G) :
    @IsTopologicalAddGroup _ (flexCoeffTopology hlc F U) _ := by
  let tX : TopologicalSpace ↥(Rep.quotientToInvariants A U.toSubgroup) :=
      hlc.topology U.toOpenSubgroup
  have : @IsTopologicalAddGroup _ tX _ := hlc.topologicalAddGroup U.toOpenSubgroup
  exact Submodule.isTopologicalAddGroup (F.sub U)

end CoefficientTopology

section TermTopology

variable {A : Rep k G} (hlc : IsLevelCompact A) (F : FlexibleFamily A)
  (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]

private abbrev flexCoeffMod := ↥(F.residualRep U)

/-- **Product topology on the terms of `tateComplex (F.residualRep U)`**
(`cf:flexibility`, blueprint.tex ~7353). Every term is a finite index set of copies
of the compact coefficient module `A(U)` (topology `flexCoeffTopology`):
* nonnegative degree `(m : ℕ)`: `(tateComplex M).X (m : ℤ)` is defeq to
  `((Fin m → G ⧸ U) → M)`, a genuine `Pi`, with the product topology;
* strictly negative degree `.negSucc m`: `(tateComplex M).X (Int.negSucc m)` is
  defeq to `((Fin m → G ⧸ U) →₀ M)`, whose topology we transport through
  `Finsupp.addEquivFunOnFinite` from the product topology.

Mirrors `termTopology` in `FiniteLayerCompact.lean` with factor topology
`flexCoeffTopology`. -/
-- blueprint.tex cf:flexibility (product topology on flexibility Tate terms, i ≤ -2)
@[reducible] noncomputable def flexTermTopology :
    ∀ j : ℤ, TopologicalSpace ((tateComplex (F.residualRep U)).X j)
  | (m : ℕ) =>
      @Pi.topologicalSpace (Fin m → (G ⧸ U.toSubgroup))
        (fun _ => flexCoeffMod F U) (fun _ => flexCoeffTopology hlc F U)
  | .negSucc m =>
      TopologicalSpace.induced
        (Finsupp.addEquivFunOnFinite :
          ((Fin m → (G ⧸ U.toSubgroup)) →₀ flexCoeffMod F U) ≃+
            ((Fin m → (G ⧸ U.toSubgroup)) → flexCoeffMod F U))
        (@Pi.topologicalSpace (Fin m → (G ⧸ U.toSubgroup))
          (fun _ => flexCoeffMod F U) (fun _ => flexCoeffTopology hlc F U))

/-- Each flexibility Tate term is compact for `flexTermTopology`: a product of
copies of the compact coefficient group (nonneg), or its homeomorphic `Finsupp`
image (neg). Uses the closedness premise `hcl` through
`flexCoeffTopology_compactSpace`. -/
-- blueprint.tex cf:flexibility (flexibility Tate terms compact, i ≤ -2)
theorem flexTermTopology_compactSpace
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    (j : ℤ) :
    @CompactSpace _ (flexTermTopology hlc F U j) := by
  let : TopologicalSpace (flexCoeffMod F U) := flexCoeffTopology hlc F U
  let : CompactSpace (flexCoeffMod F U) := flexCoeffTopology_compactSpace hlc F hcl U
  match j with
  | (m : ℕ) => exact Pi.compactSpace
  | .negSucc m =>
      let : TopologicalSpace ((Fin m → (G ⧸ U.toSubgroup)) →₀ flexCoeffMod F U) :=
        flexTermTopology hlc F U (Int.negSucc m)
      exact (Equiv.toHomeomorphOfIsInducing
        (Finsupp.addEquivFunOnFinite).toEquiv ⟨rfl⟩).symm.compactSpace

/-- Each flexibility Tate term is Hausdorff for `flexTermTopology`. -/
-- blueprint.tex cf:flexibility (flexibility Tate terms Hausdorff, i ≤ -2)
theorem flexTermTopology_t2Space (j : ℤ) :
    @T2Space _ (flexTermTopology hlc F U j) := by
  let : TopologicalSpace (flexCoeffMod F U) := flexCoeffTopology hlc F U
  let : T2Space (flexCoeffMod F U) := flexCoeffTopology_t2Space hlc F U
  match j with
  | (m : ℕ) => exact Pi.t2Space
  | .negSucc m =>
      let : TopologicalSpace ((Fin m → (G ⧸ U.toSubgroup)) →₀ flexCoeffMod F U) :=
        flexTermTopology hlc F U (Int.negSucc m)
      exact (Equiv.toHomeomorphOfIsInducing
        (Finsupp.addEquivFunOnFinite).toEquiv ⟨rfl⟩).symm.t2Space

/-- Each flexibility Tate term is a topological additive group for
`flexTermTopology`. -/
-- blueprint.tex cf:flexibility (flexibility Tate terms topological add group, i ≤ -2)
theorem flexTermTopology_isTopologicalAddGroup (j : ℤ) :
    @IsTopologicalAddGroup _ (flexTermTopology hlc F U j) _ := by
  let : TopologicalSpace (flexCoeffMod F U) := flexCoeffTopology hlc F U
  let : IsTopologicalAddGroup (flexCoeffMod F U) :=
    flexCoeffTopology_isTopologicalAddGroup hlc F U
  match j with
  | (m : ℕ) => exact Pi.isTopologicalAddGroup
  | .negSucc m =>
      let : TopologicalSpace ((tateComplex (F.residualRep U)).X (Int.negSucc m)) :=
        flexTermTopology hlc F U (Int.negSucc m)
      exact Topology.IsInducing.isTopologicalAddGroup
        (Finsupp.addEquivFunOnFinite :
          ((Fin m → (G ⧸ U.toSubgroup)) →₀ flexCoeffMod F U) ≃+
            ((Fin m → (G ⧸ U.toSubgroup)) → flexCoeffMod F U)) ⟨rfl⟩

end TermTopology

section DifferentialContinuity

variable {A : Rep k G} (hlc : IsLevelCompact A) (F : FlexibleFamily A)
  (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]

private abbrev flexCM := ↥(F.residualRep U)

omit [Finite (G ⧸ U.toSubgroup)] in
/-- **Continuity of the residual `G/U`-action on the coefficient module** `A(U)`
(`cf:flexibility`, blueprint.tex ~7353). For each `h : G ⧸ U`, the action
`(F.residualRep U).ρ h` is continuous for `flexCoeffTopology`.

The residual action is the restriction of the ambient `G/U`-action on
`A^U = Rep.quotientToInvariants A U` (`residualRep_ρ_coe`), which is continuous by
`continuous_layerAction` for `hlc.topology U`; since `A(U)` carries the induced
subspace topology, restrict via `continuous_induced_rng`/`continuous_induced_dom`. -/
-- blueprint.tex cf:flexibility (Tate differentials continuous, i ≤ -2)
theorem flexCoeffTopology_continuous_rho (h : G ⧸ U.toSubgroup) :
    @Continuous _ _ (flexCoeffTopology hlc F U) (flexCoeffTopology hlc F U)
      ⇑((F.residualRep U).ρ h) := by
  let tAmb : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
      hlc.topology U.toOpenSubgroup
  refine continuous_induced_rng.mpr ?_
  -- `Subtype.val ∘ ρ h = (ambient ρ h) ∘ Subtype.val` (`residualRep_ρ_coe`).
  have hcont := (continuous_layerAction hlc U h).comp
    (@continuous_induced_dom _ _
      (Subtype.val : ↥(F.residualRep U) → ↥(Rep.quotientToInvariants A U.toSubgroup)) tAmb)
  exact hcont.congr (fun x => (F.residualRep_ρ_coe U h x).symm)

omit [Finite (G ⧸ U.toSubgroup)] in
/-- Bridge: the module `(-1 : k) ^ n`-scaling agrees with the additive-group
`(-1 : ℤ) ^ n`-`zsmul`, so continuity can be taken from `continuous_zsmul`. -/
private theorem flex_neg_one_pow_smul_eq_zsmul (n : ℕ) (y : ↥(F.residualRep U)) :
    ((-1 : k) ^ n) • y = ((-1 : ℤ) ^ n) • y := by
  rw [← Int.cast_smul_eq_zsmul k ((-1 : ℤ) ^ n) y]
  push_cast
  rfl

/-- **Continuity of the nonnegative-degree flexibility Tate differential**
(cochain coboundary), mirroring `termTopology_continuous_cochain_d`. -/
-- blueprint.tex cf:flexibility (Tate differentials continuous, i ≤ -2)
theorem flexTermTopology_continuous_cochain_d (n : ℕ) :
    @Continuous _ _ (flexTermTopology hlc F U (n : ℤ)) (flexTermTopology hlc F U ((n : ℤ) + 1))
      ⇑((tateComplex (F.residualRep U)).d (n : ℤ) ((n : ℤ) + 1)).hom := by
  let : TopologicalSpace (flexCM F U) := flexCoeffTopology hlc F U
  let : IsTopologicalAddGroup (flexCM F U) :=
    flexCoeffTopology_isTopologicalAddGroup hlc F U
  rw [tateComplex_d_ofNat, groupCohomology.inhomogeneousCochains.d_def]
  change @Continuous ((Fin n → (G ⧸ U.toSubgroup)) → flexCM F U)
      ((Fin (n + 1) → (G ⧸ U.toSubgroup)) → flexCM F U)
      Pi.topologicalSpace Pi.topologicalSpace
      ⇑(inhomogeneousCochains.d (F.residualRep U) n).hom
  refine continuous_pi (fun g => ?_)
  simp only [_root_.inhomogeneousCochains.d_hom_apply]
  refine Continuous.add ?_ (continuous_finsetSum _ (fun j _ => ?_))
  · exact (flexCoeffTopology_continuous_rho hlc F U (g 0)).comp (continuous_apply _)
  · have hev : Continuous (fun a : (Fin n → (G ⧸ U.toSubgroup)) → flexCM F U =>
        a (Fin.contractNth j (· * ·) g)) := continuous_apply _
    have hz := (continuous_zsmul ((-1 : ℤ) ^ ((j : ℕ) + 1))).comp hev
    convert hz using 2 with a
    simp only [Function.comp_apply]
    exact flex_neg_one_pow_smul_eq_zsmul F U _ (a (Fin.contractNth j (· * ·) g))

-- Load-bearing (removal re-tested in port-classformations-l11-1): a `rw`/`simp` step here matches
-- only across the `tateComplex`/`ConnectData` carrier spellings with the type-level defeq check.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Continuity of the strictly-negative-degree flexibility Tate differential**
(chain boundary), mirroring `termTopology_continuous_chain_d`. -/
-- blueprint.tex cf:flexibility (Tate differentials continuous, i ≤ -2)
-- Long proof (≈66 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly bookkeeping: eight topology `let`s pin the term
--   topologies on both spellings of the carriers (`tateComplex.X` vs the `Finsupp` model),
--   then the chain boundary is written coordinatewise and each summand is shown continuous.
-- * General lemma to extract, or a construction to fix?  The coordinatewise continuity of an
--   inhomogeneous boundary is `chainsTermTopology_continuous_chainsMap_f`'s pattern; the shared
--   piece (evaluation `hDomEval` + `flex_neg_one_pow_smul_eq_zsmul`) is already extracted.  The
--   `let` block is the cost of `flexTermTopology` being defined by cases on the degree.
-- * Strategy suboptimal or circular?  Not circular (only earlier continuity lemmas are used); it
--   mirrors `termTopology_continuous_chain_d` for the finite-layer case.
theorem flexTermTopology_continuous_chain_d (m : ℕ) :
    @Continuous _ _ (flexTermTopology hlc F U (-(m + 2 : ℤ)))
      (flexTermTopology hlc F U (-(m + 1 : ℤ)))
      ⇑((tateComplex (F.residualRep U)).d (-(m + 2 : ℤ)) (-(m + 1 : ℤ))).hom := by
  classical
  let τM : TopologicalSpace (flexCM F U) := flexCoeffTopology hlc F U
  have : IsTopologicalAddGroup (flexCM F U) :=
    flexCoeffTopology_isTopologicalAddGroup hlc F U
  let tDomX : TopologicalSpace ((tateComplex (F.residualRep U)).X (-(m + 2 : ℤ))) :=
    flexTermTopology hlc F U (-(m + 2 : ℤ))
  let tCodX : TopologicalSpace ((tateComplex (F.residualRep U)).X (-(m + 1 : ℤ))) :=
    flexTermTopology hlc F U (-(m + 1 : ℤ))
  let tDom : TopologicalSpace ((Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ flexCM F U) :=
    flexTermTopology hlc F U (-(m + 2 : ℤ))
  let tCod : TopologicalSpace ((Fin m → (G ⧸ U.toSubgroup)) →₀ flexCM F U) :=
    flexTermTopology hlc F U (-(m + 1 : ℤ))
  have hdhom :
      ⇑((tateComplex (F.residualRep U)).d (-(m + 2 : ℤ)) (-(m + 1 : ℤ))).hom
        = ⇑(groupHomology.inhomogeneousChains.d (F.residualRep U) m).hom := by
    rw [tateComplex_d_neg, groupHomology.inhomogeneousChains.d_def]
    rfl
  set eD : ((Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ flexCM F U) ≃+
      ((Fin (m + 1) → (G ⧸ U.toSubgroup)) → flexCM F U) :=
    Finsupp.addEquivFunOnFinite with hEDdef
  set eC : ((Fin m → (G ⧸ U.toSubgroup)) →₀ flexCM F U) ≃+
      ((Fin m → (G ⧸ U.toSubgroup)) → flexCM F U) :=
    Finsupp.addEquivFunOnFinite with hECdef
  have hDomEq : flexTermTopology hlc F U (-(m + 2 : ℤ))
      = TopologicalSpace.induced eD Pi.topologicalSpace := rfl
  have hCodEq : flexTermTopology hlc F U (-(m + 1 : ℤ))
      = TopologicalSpace.induced eC Pi.topologicalSpace := rfl
  refine Continuous.congr ?_ (fun x => (congrFun hdhom x).symm)
  have hDomEval : ∀ g : Fin (m + 1) → (G ⧸ U.toSubgroup),
      @Continuous _ _ (flexTermTopology hlc F U (-(m + 2 : ℤ))) τM
        (fun x : (Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ flexCM F U => x g) := by
    intro g
    have he : @Continuous _ _ (flexTermTopology hlc F U (-(m + 2 : ℤ)))
        Pi.topologicalSpace (⇑eD) := by
      rw [hDomEq]; exact continuous_induced_dom
    exact (continuous_apply g).comp he
  rw [hCodEq]
  refine continuous_induced_rng.mpr (continuous_pi (fun t => ?_))
  simp only [Function.comp_apply]
  have hcoord : (fun x : (Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ flexCM F U =>
        (eC ((groupHomology.inhomogeneousChains.d (F.residualRep U) m).hom x)) t)
      = fun x => ∑ g : Fin (m + 1) → (G ⧸ U.toSubgroup),
          ((groupHomology.inhomogeneousChains.d (F.residualRep U) m).hom
            (Finsupp.single g (x g))) t := by
    funext x
    change ((groupHomology.inhomogeneousChains.d (F.residualRep U) m).hom x) t = _
    conv_lhs => rw [(Finsupp.univ_sum_single x).symm]
    rw [map_sum, Finsupp.finsetSum_apply]
  refine Continuous.congr ?_ (fun x => (congrFun hcoord x).symm)
  refine continuous_finsetSum Finset.univ (fun g _ => ?_)
  conv in ((groupHomology.inhomogeneousChains.d (F.residualRep U) m).hom _) =>
    rw [groupHomology.inhomogeneousChains.d_single]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  refine Continuous.add ?_ ?_
  · by_cases h : (fun i => g i.succ) = t
    · simp only [ite_eq_left h]
      exact (flexCoeffTopology_continuous_rho hlc F U (g 0)⁻¹).comp (hDomEval g)
    · simp only [ite_eq_right h]; exact continuous_const
  · refine continuous_finsetSum Finset.univ (fun j _ => ?_)
    by_cases h : Fin.contractNth j (· * ·) g = t
    · simp only [ite_eq_left h]
      have hz := (continuous_zsmul ((-1 : ℤ) ^ ((j : ℕ) + 1))).comp (hDomEval g)
      refine hz.congr (fun (x : (Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ flexCM F U) => ?_)
      simp only [Function.comp_apply]
      exact (flex_neg_one_pow_smul_eq_zsmul F U _ (x g)).symm
    · simp only [ite_eq_right h, smul_zero]; exact continuous_const

/-- **Continuity of the norm-seam flexibility Tate differential** `d (-1) 0`,
the Tate norm, mirroring `termTopology_continuous_tateNorm`. -/
-- blueprint.tex cf:flexibility (Tate differentials continuous, i ≤ -2)
-- Long proof (≈42 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: the Tate norm is a finite sum of continuous `ρ g`; the length
--   is the carrier/topology identification at the norm seam (`d (-1) 0`) on both sides.
-- * General lemma to extract, or a construction to fix?  None beyond
--   `flexCoeffTopology_continuous_rho`, already extracted; mirrors
--   `termTopology_continuous_tateNorm`.
-- * Strategy suboptimal or circular?  Neither.
theorem flexTermTopology_continuous_tateNorm :
    @Continuous _ _ (flexTermTopology hlc F U (-1)) (flexTermTopology hlc F U 0)
      ⇑((tateComplex (F.residualRep U)).d (-1) 0).hom := by
  let : TopologicalSpace (flexCM F U) := flexCoeffTopology hlc F U
  let : IsTopologicalAddGroup (flexCM F U) :=
    flexCoeffTopology_isTopologicalAddGroup hlc F U
  have hnorm : @Continuous _ _ (flexCoeffTopology hlc F U) (flexCoeffTopology hlc F U)
      ⇑((F.residualRep U).ρ.norm) := by
    have hval : ⇑((F.residualRep U).ρ.norm)
        = fun x => ∑ h : G ⧸ U.toSubgroup, (F.residualRep U).ρ h x := by
      funext x
      change (∑ g : G ⧸ U.toSubgroup, (F.residualRep U).ρ g) x = _
      rw [LinearMap.sum_apply]
    rw [hval]
    exact continuous_finsetSum Finset.univ
      (fun h _ => flexCoeffTopology_continuous_rho hlc F U h)
  let tD : TopologicalSpace ((Fin 0 → (G ⧸ U.toSubgroup)) →₀ flexCM F U) :=
    flexTermTopology hlc F U (-1)
  rw [tateComplex_d_neg_one]
  change Continuous ⇑((F.residualRep U).tateNorm.hom)
  set e := (Finsupp.addEquivFunOnFinite :
      ((Fin 0 → (G ⧸ U.toSubgroup)) →₀ flexCM F U) ≃+
        ((Fin 0 → (G ⧸ U.toSubgroup)) → flexCM F U)) with he
  have hval : ∀ f : (Fin 0 → (G ⧸ U.toSubgroup)) →₀ flexCM F U,
      ⇑((F.residualRep U).tateNorm.hom) f = fun _ : (Fin 0 → (G ⧸ U.toSubgroup)) =>
        (F.residualRep U).ρ.norm (f default) := by
    intro f
    rw [Rep.tateNorm_eq]
    funext y
    simp only [ModuleCat.hom_ofHom, Finsupp.lsum_apply]
    rw [Finsupp.sum_fintype _ _ (fun _ => map_zero _), Fintype.sum_unique, LinearMap.pi_apply]
    exact congrArg _ (congrArg _ (Subsingleton.elim _ _))
  have hψ : Continuous
      (fun F' : (Fin 0 → (G ⧸ U.toSubgroup)) → flexCM F U =>
        fun _ : (Fin 0 → (G ⧸ U.toSubgroup)) => (F.residualRep U).ρ.norm (F' default)) := by
    apply continuous_pi
    intro _
    exact hnorm.comp (continuous_apply default)
  refine (hψ.comp continuous_induced_dom).congr (fun f => ?_)
  change (fun F' : (Fin 0 → (G ⧸ U.toSubgroup)) → flexCM F U =>
      fun _ : (Fin 0 → (G ⧸ U.toSubgroup)) => (F.residualRep U).ρ.norm (F' default)) (⇑e f)
    = ⇑((F.residualRep U).tateNorm.hom) f
  rw [hval]
  funext _
  rfl

/-- **Continuity of every flexibility Tate-complex differential**
(`cf:flexibility`, blueprint.tex ~7353). For all `i j : ℤ`, the differential
`(tateComplex (F.residualRep U)).d i j` is continuous for the `flexTermTopology`
term topologies. Dispatches on the successor relation to
`flexTermTopology_continuous_cochain_d`, `flexTermTopology_continuous_chain_d`,
and `flexTermTopology_continuous_tateNorm`; off-relation differentials vanish. -/
-- blueprint.tex cf:flexibility (Tate differentials continuous, i ≤ -2)
theorem flexTermTopology_continuous_d (i j : ℤ) :
    @Continuous _ _ (flexTermTopology hlc F U i) (flexTermTopology hlc F U j)
      ⇑((tateComplex (F.residualRep U)).d i j).hom := by
  by_cases hij : (ComplexShape.up ℤ).Rel i j
  · rw [ComplexShape.up_Rel] at hij
    subst hij
    match i with
    | (n : ℕ) =>
        exact flexTermTopology_continuous_cochain_d hlc F U n
    | Int.negSucc n =>
        match n with
        | 0 =>
            rw [show (Int.negSucc 0) = (-1 : ℤ) from rfl,
              show ((-1 : ℤ) + 1) = 0 from by ring]
            exact flexTermTopology_continuous_tateNorm hlc F U
        | Nat.succ m =>
            rw [show (Int.negSucc (m + 1)) = (-(m + 2 : ℤ)) from rfl,
              show (-(m + 2 : ℤ) + 1) = (-(m + 1 : ℤ)) from by ring]
            exact flexTermTopology_continuous_chain_d hlc F U m
  · rw [HomologicalComplex.shape _ i j hij, ModuleCat.hom_zero]
    exact @continuous_const _ _ (flexTermTopology hlc F U i) (flexTermTopology hlc F U j) 0

end DifferentialContinuity

section HomologyModel

variable {A : Rep k G} (hlc : IsLevelCompact A) (F : FlexibleFamily A)
  (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (i : ℤ)

/-- **Short complex of the flexibility Tate complex at degree `i`**
(`cf:flexibility`, blueprint.tex ~7353). The degree-`i` short complex
`(tateComplex (F.residualRep U)).sc i`, whose homology *is* (defeq) the
flexibility Tate layer `(tateCohomologyFunctor i).obj (F.residualRep U)`.
Mirrors `finiteLayerSc` in `FiniteLayerCompact.lean`. -/
-- blueprint.tex cf:flexibility (degree-i short complex, i ≤ -2)
noncomputable abbrev flexLayerSc : ShortComplex (ModuleCat k) :=
  (tateComplex (F.residualRep U)).sc i

/-- **Cocycles `Zⁱ = ker(sc.g)`** of the flexibility Tate layer, a submodule of the
degree-`i` term. Mirrors `finiteLayerCycles`. -/
-- blueprint.tex cf:flexibility (concrete cocycles Zⁱ, i ≤ -2)
noncomputable abbrev flexLayerCycles :
    Submodule k ((flexLayerSc F U i).X₂) :=
  LinearMap.ker (flexLayerSc F U i).g.hom

/-- **Concrete subquotient model `Zⁱ/Bⁱ`** of the flexibility Tate layer
(`cf:flexibility`, blueprint.tex ~7353): the Mathlib explicit homology model
`ker sc.g ⧸ range sc.moduleCatToCycles` (`ShortComplex.moduleCatHomologyIso`).
Mirrors `finiteLayerQuot`. -/
-- blueprint.tex cf:flexibility (concrete Zⁱ/Bⁱ layer, i ≤ -2)
noncomputable abbrev flexLayerQuot : Type u :=
  ↑(flexLayerSc F U i).moduleCatLeftHomologyData.H

/-- **`AddEquiv` from the abstract flexibility layer to the concrete model**
(`cf:flexibility`, blueprint.tex ~7353). The flexibility Tate layer
`(tateCohomologyFunctor i).obj (F.residualRep U)` is (defeq) the homology
`sc.homology`, and `ShortComplex.moduleCatHomologyIso` identifies it linearly with
the concrete quotient `Zⁱ/Bⁱ`. Mirrors `finiteLayerHomologyEquiv`. -/
-- blueprint.tex cf:flexibility (abstract layer ≃+ Zⁱ/Bⁱ, i ≤ -2)
@[implicit_reducible]
noncomputable def flexLayerHomologyEquiv :
    (tateCohomologyFunctor i).obj (F.residualRep U) ≃+ flexLayerQuot F U i :=
  (ShortComplex.moduleCatHomologyIso (flexLayerSc F U i)).toLinearEquiv.toAddEquiv

/-- **The cocycles `Zⁱ` form a closed subset** of the degree-`i` term
(`cf:flexibility`, blueprint.tex ~7353). For `flexTermTopology`, `Zⁱ = ker (sc.g)`
is the preimage of `{0}` under the continuous additive map
`sc.g = (tateComplex M).d i (i+1)` (`flexTermTopology_continuous_d`) into the
Hausdorff term `X₃` (`flexTermTopology_t2Space`), hence closed. Mirrors
`termTopology_isClosed_cycles`. -/
-- blueprint.tex cf:flexibility (cocycles Zⁱ closed, i ≤ -2)
theorem flexTermTopology_isClosed_cycles :
    @IsClosed _ (flexTermTopology hlc F U i)
      (flexLayerCycles F U i : Set ((flexLayerSc F U i).X₂)) := by
  let tX₂ : TopologicalSpace ((flexLayerSc F U i).X₂) := flexTermTopology hlc F U i
  let tX₃ : TopologicalSpace ((flexLayerSc F U i).X₃) :=
    flexTermTopology hlc F U ((ComplexShape.up ℤ).next i)
  have hT2 : @T2Space _ tX₃ := flexTermTopology_t2Space hlc F U _
  have hcont : @Continuous _ _ tX₂ tX₃ ⇑(flexLayerSc F U i).g.hom :=
    flexTermTopology_continuous_d hlc F U i ((ComplexShape.up ℤ).next i)
  have hset : (flexLayerCycles F U i : Set ((flexLayerSc F U i).X₂)) =
      ⇑(flexLayerSc F U i).g.hom ⁻¹' {0} := by
    ext x
    simp only [flexLayerCycles, SetLike.mem_coe, LinearMap.mem_ker, Set.mem_preimage,
      Set.mem_singleton_iff]
  rw [hset]
  exact @IsClosed.preimage _ _ tX₂ tX₃ _ hcont _
    (@isClosed_singleton _ tX₃ (@T2Space.t1Space _ tX₃ hT2)
      (0 : (flexLayerSc F U i).X₃))

/-- The subspace topology on the cocycles `Zⁱ = flexLayerCycles`, induced from
`flexTermTopology` on the degree-`i` term. Mirrors `cyclesTopology`. -/
-- blueprint.tex cf:flexibility (subspace topology on Zⁱ, i ≤ -2)
@[reducible] noncomputable def flexCyclesTopology :
    TopologicalSpace ↥(flexLayerCycles F U i) :=
  TopologicalSpace.induced Subtype.val (flexTermTopology hlc F U i)

/-- **`Zⁱ` is compact** for `flexCyclesTopology`: a closed subset
(`flexTermTopology_isClosed_cycles`) of the compact term `X₂`
(`flexTermTopology_compactSpace`). Mirrors `termTopology_cycles_compactSpace`. -/
-- blueprint.tex cf:flexibility (cocycles Zⁱ compact, i ≤ -2)
theorem flexTermTopology_cycles_compactSpace
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))) :
    @CompactSpace _ (flexCyclesTopology hlc F U i) := by
  let tX₂ : TopologicalSpace ((flexLayerSc F U i).X₂) := flexTermTopology hlc F U i
  have : @CompactSpace _ tX₂ := flexTermTopology_compactSpace hlc F U hcl i
  have hcl' : @IsClosed _ tX₂ (flexLayerCycles F U i : Set _) :=
    flexTermTopology_isClosed_cycles hlc F U i
  exact isCompact_iff_compactSpace.mp hcl'.isCompact

/-- **`Zⁱ` is Hausdorff** for `flexCyclesTopology`: a subspace of the Hausdorff
term `X₂` (`flexTermTopology_t2Space`). Mirrors `termTopology_cycles_t2Space`. -/
-- blueprint.tex cf:flexibility (cocycles Zⁱ Hausdorff, i ≤ -2)
theorem flexTermTopology_cycles_t2Space :
    @T2Space _ (flexCyclesTopology hlc F U i) := by
  let tX₂ : TopologicalSpace ((flexLayerSc F U i).X₂) := flexTermTopology hlc F U i
  have : @T2Space _ tX₂ := flexTermTopology_t2Space hlc F U i
  exact inferInstance

/-- **`Zⁱ` is a topological additive group** for `flexCyclesTopology`: a submodule
of the topological additive group term `X₂`
(`flexTermTopology_isTopologicalAddGroup`, `Submodule.isTopologicalAddGroup`).
Mirrors `termTopology_cycles_isTopologicalAddGroup`. -/
-- blueprint.tex cf:flexibility (cocycles Zⁱ topological add group, i ≤ -2)
theorem flexTermTopology_cycles_isTopologicalAddGroup :
    @IsTopologicalAddGroup _ (flexCyclesTopology hlc F U i) _ := by
  let tX₂ : TopologicalSpace ((flexLayerSc F U i).X₂) := flexTermTopology hlc F U i
  have : @IsTopologicalAddGroup _ tX₂ _ := flexTermTopology_isTopologicalAddGroup hlc F U i
  exact Submodule.isTopologicalAddGroup (flexLayerCycles F U i)

/-- **Continuity of the boundary corestriction `moduleCatToCycles`**
(`cf:flexibility`, blueprint.tex ~7353). The `Bⁱ`-generator
`sc.moduleCatToCycles` from the degree-`(i-1)` term `X₁` into the cocycles
`Zⁱ` is continuous for `flexTermTopology` on `X₁` and the subspace
`flexCyclesTopology` on `Zⁱ`; the composite with `Subtype.val` is (defeq)
`sc.f.hom = d (prev i) i`, continuous by `flexTermTopology_continuous_d`.
Mirrors `termTopology_continuous_moduleCatToCycles`. -/
-- blueprint.tex cf:flexibility (moduleCatToCycles continuous, i ≤ -2)
theorem flexTermTopology_continuous_moduleCatToCycles :
    @Continuous _ _ (flexTermTopology hlc F U ((ComplexShape.up ℤ).prev i))
      (flexCyclesTopology hlc F U i)
      ⇑(flexLayerSc F U i).moduleCatToCycles := by
  let tX₁ : TopologicalSpace ((flexLayerSc F U i).X₁) :=
    flexTermTopology hlc F U ((ComplexShape.up ℤ).prev i)
  let tX₂ : TopologicalSpace ((flexLayerSc F U i).X₂) := flexTermTopology hlc F U i
  refine continuous_induced_rng.mpr ?_
  exact flexTermTopology_continuous_d hlc F U ((ComplexShape.up ℤ).prev i) i

-- blueprint.tex cf:flexibility (concrete coboundaries Bⁱ, i ≤ -2)
/-- **Coboundaries `Bⁱ = range moduleCatToCycles`** as a submodule of the cocycles
`Zⁱ = flexLayerCycles`. The `set_option`s keep the module instance on the
`ker`-carrier consistent with the `Submodule`-`.module` instance used by
`moduleCatToCycles`, matching `flexLayerQuot`'s `moduleCatLeftHomologyData`
quotient. Mirrors `finiteLayerBoundaries`. -/
noncomputable abbrev flexLayerBoundaries :=
  @LinearMap.range k k _ _ _ _ _ _ _
    (LinearMap.ker (flexLayerSc F U i).g.hom).module (RingHom.id k) _
    (flexLayerSc F U i).moduleCatToCycles

/-- **The coboundaries `Bⁱ` are compact, hence closed in the cocycles `Zⁱ`**
(`cf:flexibility`, blueprint.tex ~7353). `Bⁱ = range sc.moduleCatToCycles ⊆ Zⁱ`
is the continuous image (`flexTermTopology_continuous_moduleCatToCycles`) of the
compact degree-`(i-1)` term `X₁` (`flexTermTopology_compactSpace`, using `hcl`),
hence compact (`isCompact_range`); a compact subset of the Hausdorff cocycles
(`flexTermTopology_cycles_t2Space`) is closed. Mirrors
`termTopology_isClosed_boundaries`. -/
-- blueprint.tex cf:flexibility (coboundaries Bⁱ closed in Zⁱ, i ≤ -2)
theorem flexTermTopology_isClosed_boundaries
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))) :
    @IsClosed _ (flexCyclesTopology hlc F U i)
      (SetLike.coe (flexLayerBoundaries F U i)) := by
  let tCyc : TopologicalSpace ↥(flexLayerCycles F U i) := flexCyclesTopology hlc F U i
  let tX₁ : TopologicalSpace ((flexLayerSc F U i).X₁) :=
    flexTermTopology hlc F U ((ComplexShape.up ℤ).prev i)
  have hcompact : @CompactSpace _ tX₁ :=
    flexTermTopology_compactSpace hlc F U hcl ((ComplexShape.up ℤ).prev i)
  have hT2 : @T2Space _ tCyc := flexTermTopology_cycles_t2Space hlc F U i
  have hcont := flexTermTopology_continuous_moduleCatToCycles hlc F U i
  have hset : SetLike.coe (flexLayerBoundaries F U i)
      = Set.range ⇑(flexLayerSc F U i).moduleCatToCycles :=
    @LinearMap.coe_range k k _ _ _ _ _ _ _
      (LinearMap.ker (flexLayerSc F U i).g.hom).module (RingHom.id k) _
      (flexLayerSc F U i).moduleCatToCycles
  rw [hset]
  exact (@isCompact_range _ _ tX₁ tCyc hcompact _ hcont).isClosed

-- blueprint.tex cf:flexibility (quotient topology on Zⁱ/Bⁱ, i ≤ -2)
/-- **Quotient topology on the concrete flexibility layer `Zⁱ/Bⁱ`**
(`cf:flexibility`, blueprint.tex ~7353). `flexLayerQuot F U i` is defeq to the
`Submodule` quotient `↥(flexLayerCycles F U i) ⧸ Bⁱ`; we give it the quotient
topology of `flexCyclesTopology` via `QuotientModule.Quotient.topologicalSpace`.
Mirrors `quotTopology`. -/
@[reducible] noncomputable def flexQuotTopology :
    TopologicalSpace (flexLayerQuot F U i) :=
  @QuotientModule.Quotient.topologicalSpace k ↥(flexLayerCycles F U i) _ _
    (LinearMap.ker (flexLayerSc F U i).g.hom).module
    (flexCyclesTopology hlc F U i) (flexLayerBoundaries F U i)

/-- **The flexibility layer `Zⁱ/Bⁱ` is compact** for `flexQuotTopology`
(`cf:flexibility`): the quotient of the compact cocycles `Zⁱ`
(`flexTermTopology_cycles_compactSpace`) by `Bⁱ`. Mirrors
`quotTopology_compactSpace`. -/
-- blueprint.tex cf:flexibility (layer Zⁱ/Bⁱ compact, i ≤ -2)
theorem flexQuotTopology_compactSpace
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))) :
    @CompactSpace _ (flexQuotTopology hlc F U i) := by
  let tCyc : TopologicalSpace ↥(flexLayerCycles F U i) := flexCyclesTopology hlc F U i
  have : @CompactSpace _ tCyc := flexTermTopology_cycles_compactSpace hlc F U i hcl
  exact @Quotient.compactSpace _ tCyc _ _

/-- **The flexibility layer `Zⁱ/Bⁱ` is a topological additive group** for
`flexQuotTopology` (`cf:flexibility`): the quotient of the topological additive
group `Zⁱ` (`flexTermTopology_cycles_isTopologicalAddGroup`) by the submodule
`Bⁱ` (`Submodule.isTopologicalAddGroup_quotient`). Mirrors
`quotTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:flexibility (layer Zⁱ/Bⁱ topological add group, i ≤ -2)
theorem flexQuotTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup (flexLayerQuot F U i) (flexQuotTopology hlc F U i) _ := by
  let tCyc : TopologicalSpace ↥(flexLayerCycles F U i) := flexCyclesTopology hlc F U i
  have : @IsTopologicalAddGroup _ tCyc _ :=
    flexTermTopology_cycles_isTopologicalAddGroup hlc F U i
  exact @Submodule.isTopologicalAddGroup_quotient k ↥(flexLayerCycles F U i) _ _
      (LinearMap.ker (flexLayerSc F U i).g.hom).module tCyc
      (flexLayerBoundaries F U i) _

/-- **The flexibility layer `Zⁱ/Bⁱ` is Hausdorff** for `flexQuotTopology`
(`cf:flexibility`): the quotient of the Hausdorff topological additive group `Zⁱ`
by the **closed** submodule `Bⁱ` (`flexTermTopology_isClosed_boundaries`, using
`hcl`) is `T3Space` by `Submodule.t3_quotient_of_isClosed`, hence `T2Space`.
Mirrors `quotTopology_t2Space`. -/
-- blueprint.tex cf:flexibility (layer Zⁱ/Bⁱ Hausdorff, i ≤ -2)
theorem flexQuotTopology_t2Space
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))) :
    @T2Space (flexLayerQuot F U i) (flexQuotTopology hlc F U i) := by
  let tCyc : TopologicalSpace ↥(flexLayerCycles F U i) := flexCyclesTopology hlc F U i
  have : @IsTopologicalAddGroup _ tCyc _ :=
    flexTermTopology_cycles_isTopologicalAddGroup hlc F U i
  have hcl' : IsClosed (SetLike.coe (flexLayerBoundaries F U i)) :=
    flexTermTopology_isClosed_boundaries hlc F U i hcl
  have h3 := @Submodule.t3_quotient_of_isClosed k ↥(flexLayerCycles F U i) _ _
      (LinearMap.ker (flexLayerSc F U i).g.hom).module tCyc
      (flexLayerBoundaries F U i) _ hcl'
  exact @T25Space.t2Space (flexLayerQuot F U i) (flexQuotTopology hlc F U i)
    (@T3Space.t25Space (flexLayerQuot F U i) (flexQuotTopology hlc F U i) h3)

/-- **Topology on the abstract flexibility Tate layer**
`(tateCohomologyFunctor i).obj (F.residualRep U)` (`cf:flexibility`, blueprint.tex
~7353). Transported from the concrete compact-Hausdorff topological-group model
`Zⁱ/Bⁱ` (`flexQuotTopology`) across the additive equivalence
`flexLayerHomologyEquiv`, as the induced topology. With this topology
`flexLayerHomologyEquiv` is inducing by `rfl`. Mirrors
`finiteLayerHomologyTopology`. -/
-- blueprint.tex cf:flexibility (abstract flexibility layer topology, i ≤ -2)
@[reducible] noncomputable def flexLayerTopology :
    TopologicalSpace ((tateCohomologyFunctor i).obj (F.residualRep U)) :=
  TopologicalSpace.induced ⇑(flexLayerHomologyEquiv F U i) (flexQuotTopology hlc F U i)

/-- **The abstract flexibility Tate layer is compact** for `flexLayerTopology`
(`cf:flexibility`). Transported across the homeomorphism
`flexLayerHomologyEquiv : layer ≃ₜ Zⁱ/Bⁱ` (inducing by `rfl`) from the compact
concrete model (`flexQuotTopology_compactSpace`, using `hcl`). Mirrors
`finiteLayerHomologyTopology_compactSpace`. -/
-- blueprint.tex cf:flexibility (abstract flexibility layer compact, i ≤ -2)
theorem flexLayerTopology_compactSpace
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))) :
    @CompactSpace _ (flexLayerTopology hlc F U i) := by
  let tQ : TopologicalSpace (flexLayerQuot F U i) := flexQuotTopology hlc F U i
  have : @CompactSpace _ tQ := flexQuotTopology_compactSpace hlc F U i hcl
  let : TopologicalSpace ((tateCohomologyFunctor i).obj (F.residualRep U)) :=
    flexLayerTopology hlc F U i
  exact (Equiv.toHomeomorphOfIsInducing
    (flexLayerHomologyEquiv F U i).toEquiv ⟨rfl⟩).symm.compactSpace

/-- **The abstract flexibility Tate layer is Hausdorff** for `flexLayerTopology`
(`cf:flexibility`). Transported across `flexLayerHomologyEquiv` (inducing by
`rfl`) from the Hausdorff concrete model (`flexQuotTopology_t2Space`, using
`hcl`). Mirrors `finiteLayerHomologyTopology_t2Space`. -/
-- blueprint.tex cf:flexibility (abstract flexibility layer Hausdorff, i ≤ -2)
theorem flexLayerTopology_t2Space
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))) :
    @T2Space _ (flexLayerTopology hlc F U i) := by
  let tQ : TopologicalSpace (flexLayerQuot F U i) := flexQuotTopology hlc F U i
  have : @T2Space _ tQ := flexQuotTopology_t2Space hlc F U i hcl
  let : TopologicalSpace ((tateCohomologyFunctor i).obj (F.residualRep U)) :=
    flexLayerTopology hlc F U i
  exact (Equiv.toHomeomorphOfIsInducing
    (flexLayerHomologyEquiv F U i).toEquiv ⟨rfl⟩).symm.t2Space

/-- **The abstract flexibility Tate layer is a topological additive group** for
`flexLayerTopology` (`cf:flexibility`). Transported across
`flexLayerHomologyEquiv` (inducing by `rfl`) from the topological additive group
concrete model (`flexQuotTopology_isTopologicalAddGroup`). Mirrors
`finiteLayerHomologyTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:flexibility (abstract flexibility layer topological add group, i ≤ -2)
theorem flexLayerTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup _ (flexLayerTopology hlc F U i) _ := by
  let tQ : TopologicalSpace (flexLayerQuot F U i) := flexQuotTopology hlc F U i
  have : @IsTopologicalAddGroup _ tQ _ := flexQuotTopology_isTopologicalAddGroup hlc F U i
  let : TopologicalSpace ((tateCohomologyFunctor i).obj (F.residualRep U)) :=
    flexLayerTopology hlc F U i
  exact Topology.IsInducing.isTopologicalAddGroup (flexLayerHomologyEquiv F U i) ⟨rfl⟩

end HomologyModel

section ChainsIsoZero

/-- **Peeling a `ModuleCat` iso**: `e.hom x = y` gives `x = e.inv y`. -/
lemma moduleCatIso_eq_inv_hom_of_hom_eq {W₁ W₂ : ModuleCat.{u} k} (e : W₁ ≅ W₂) (x : W₁)
    (y : W₂) (hxy : e.hom.hom x = y) : x = e.inv.hom y := by
  rw [← hxy, ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]

/-- On chain degree `0`, the inverse of `groupHomology.chainsIso₀` sends `x` to the single
chain on the empty tuple. -/
lemma chainsIso₀_inv_hom_apply {H : Type u} [Group H] (M : Rep k H) (x : M.V) :
    (groupHomology.chainsIso₀ M).inv.hom x = Finsupp.single (default : Fin 0 → H) x := by
  simp only [groupHomology.chainsIso₀, LinearEquiv.toModuleIso, ModuleCat.hom_ofHom,
    LinearEquiv.coe_coe, Finsupp.uniqueLinearEquiv_symm_apply]

/-- On chain degree `0`, `groupHomology.chainsIso₀` sends a single chain (on the unique empty
tuple) to its coefficient. -/
lemma chainsIso₀_hom_hom_single {H : Type u} [Group H] (M : Rep k H) (g : Fin 0 → H)
    (b : M.V) : (groupHomology.chainsIso₀ M).hom.hom (Finsupp.single g b) = b := by
  rw [Subsingleton.elim g default, ← chainsIso₀_inv_hom_apply, ← ModuleCat.comp_apply,
    Iso.inv_hom_id, ModuleCat.id_apply]

end ChainsIsoZero

section TransitionContinuity

variable {A : Rep k G} (hlc : IsLevelCompact A) (F : FlexibleFamily A)
  {V U : OpenNormalSubgroup G} (h : V ≤ U)

/-- **A chain-map component preserves cocycles.**  If `η : C ⟶ D` is a morphism
of homological complexes and `x : C.X i` lies in the kernel of `C.d i j`, then
`η.f i` sends it into the kernel of `D.d i j`, by naturality (`η.comm i j`). -/
-- blueprint.tex cf:flexibility (chain-map component preserves cocycles)
private lemma homComplex_f_mem_ker {ι : Type*} {c : ComplexShape ι}
    {C D : HomologicalComplex (ModuleCat k) c} (η : C ⟶ D) (i j : ι)
    {x : C.X i} (hx : (C.d i j).hom x = 0) :
    (D.d i j).hom ((η.f i).hom x) = 0 := by
  have happ := congrArg (fun f => f.hom x) (η.comm i j)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  rw [happ, hx, map_zero]

-- Load-bearing (removal re-tested in port-classformations-l11-1): a `rw`/`simp` step here matches
-- only across the `tateComplex`/`ConnectData` carrier spellings with the type-level defeq check.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Descent-plumbing reduction for `flexLayer_continuous_transition`**
(`cf:flexibility`, blueprint.tex, transition continuity, descent plumbing,
`i ≤ -2`).  This is the reusable, transition-internals-free reduction lemma:
given a term-level lift `φ` of the transition on the degree-`i` Tate terms,
continuous for `flexTermTopology`, that carries cocycles to cocycles (`hZ`) and
whose induced cocycle map descends across the quotient maps to the conjugate of
the transition by `flexLayerHomologyEquiv` (`hdesc`), the transition is
continuous for `flexLayerTopology` on source and target.

This discharges the genuine quotient/subspace descent content (subspace
continuity of the restricted cocycle map via `Continuous.subtype_mk`, the
quotient universal property `isQuotientMap_mkQ.continuous_iff`, and `mkQ`
continuity) — it does **not** touch the internals of `F.transition` /
`restrictedDeflationTateNeg`.  It mirrors the accepted `flexLayer_continuous_inclusion`
glue in `WholeLayerCompact.lean`.  The boundary-preservation of `φ` is subsumed:
it is already witnessed by `hdesc`, since the transition is a genuine map on the
quotient.  Consumed by `flexLayer_continuous_transition` once the explicit lift
`φ` (children (a)/(b) of the RUN-2 recon) is supplied. -/
-- blueprint.tex cf:flexibility (transition continuity, descent plumbing, i ≤ -2)
-- Long proof (≈48 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: ten topology `let`s (terms, cycles, quotients, Tate groups on
--   both layers), then continuity of the cocycle map, of its quotient descent and of the
--   transport through the two homology-model equivalences — one step per `have`.
-- * General lemma to extract, or a construction to fix?  The lift hypothesis (`hdesc`) is already
--   the abstraction: every degree reuses this one proof through `flexTransitionLift_desc*`.
-- * Strategy suboptimal or circular?  Neither; continuity is read off the lift, not assumed.
theorem flexLayer_continuous_transition_of_lift (i : ℤ) (hi : i ≤ -1)
    (φ : (flexLayerSc F V i).X₂ →ₗ[k] (flexLayerSc F U i).X₂)
    (hcont : @Continuous _ _ (flexTermTopology hlc F V i) (flexTermTopology hlc F U i) ⇑φ)
    (hZ : ∀ x ∈ flexLayerCycles F V i, φ x ∈ flexLayerCycles F U i)
    (hdesc : ∀ z : ↥(flexLayerCycles F V i),
        flexLayerHomologyEquiv F U i
            ((F.transition h i hi).hom
              ((flexLayerHomologyEquiv F V i).symm (Submodule.Quotient.mk z)))
          = Submodule.Quotient.mk
              (⟨φ z.val, hZ z.val z.property⟩ : ↥(flexLayerCycles F U i))) :
    @Continuous _ _ (flexLayerTopology hlc F V i) (flexLayerTopology hlc F U i)
      ⇑(F.transition h i hi).hom := by
  let tTV : TopologicalSpace ((flexLayerSc F V i).X₂) := flexTermTopology hlc F V i
  let tTU : TopologicalSpace ((flexLayerSc F U i).X₂) := flexTermTopology hlc F U i
  let tCV : TopologicalSpace ↥(flexLayerCycles F V i) := flexCyclesTopology hlc F V i
  let tCU : TopologicalSpace ↥(flexLayerCycles F U i) := flexCyclesTopology hlc F U i
  let tQV : TopologicalSpace (flexLayerQuot F V i) := flexQuotTopology hlc F V i
  let tQU : TopologicalSpace (flexLayerQuot F U i) := flexQuotTopology hlc F U i
  let tLV : TopologicalSpace ((tateCohomologyFunctor i).obj (F.residualRep V)) :=
    flexLayerTopology hlc F V i
  let tLU : TopologicalSpace ((tateCohomologyFunctor i).obj (F.residualRep U)) :=
    flexLayerTopology hlc F U i
  -- The restricted cocycle map `ψ_Z : Zⁱ_V → Zⁱ_U`.
  set ψ_Z : ↥(flexLayerCycles F V i) → ↥(flexLayerCycles F U i) :=
    fun z => ⟨φ z.val, hZ z.val z.property⟩ with hψZ
  -- `ψ_Z` is continuous for the subspace topologies (`Continuous.subtype_mk`).
  have hvalV : @Continuous _ _ tCV tTV (Subtype.val : ↥(flexLayerCycles F V i) → _) :=
    @continuous_induced_dom _ _ (Subtype.val : ↥(flexLayerCycles F V i) → _) tTV
  have hφval : @Continuous _ _ tCV tTU (fun z : ↥(flexLayerCycles F V i) => φ z.val) :=
    @Continuous.comp _ _ _ tCV tTV tTU _ _ hcont hvalV
  have hψc : @Continuous _ _ tCV tCU ψ_Z :=
    hφval.subtype_mk (fun z => hZ z.val z.property)
  -- The concrete transported map on the `Zⁱ/Bⁱ` quotients is continuous, via the
  -- quotient universal property; `hdesc` identifies it with `mkQ ∘ ψ_Z`.
  have hmkU : @Continuous _ _ tCU tQU ⇑(flexLayerBoundaries F U i).mkQ :=
    (flexLayerBoundaries F U i).continuous_mkQ
  have key : @Continuous _ _ tCV tQU (fun z => Submodule.Quotient.mk (ψ_Z z)) :=
    hmkU.comp hψc
  have hφq : @Continuous _ _ tQV tQU
      (fun q => flexLayerHomologyEquiv F U i
        ((F.transition h i hi).hom
          ((flexLayerHomologyEquiv F V i).symm q))) := by
    refine ((flexLayerBoundaries F V i).isQuotientMap_mkQ).continuous_iff.mpr
      (key.congr (fun z => ?_))
    simp only [Function.comp_apply, Submodule.mkQ_apply]
    exact (hdesc z).symm
  -- Transport across the two homology-model add-equivalences (inducing by `rfl`).
  have heV : @Continuous _ _ tLV tQV ⇑(flexLayerHomologyEquiv F V i) :=
    (Equiv.toHomeomorphOfIsInducing (flexLayerHomologyEquiv F V i).toEquiv ⟨rfl⟩).continuous
  have heU : @Continuous _ _ tQU tLU ⇑(flexLayerHomologyEquiv F U i).symm :=
    (Equiv.toHomeomorphOfIsInducing (flexLayerHomologyEquiv F U i).toEquiv ⟨rfl⟩).symm.continuous
  have hcomp : @Continuous _ _ tLV tLU
      (fun x => (flexLayerHomologyEquiv F U i).symm
        ((fun q => flexLayerHomologyEquiv F U i
          ((F.transition h i hi).hom
            ((flexLayerHomologyEquiv F V i).symm q)))
          (flexLayerHomologyEquiv F V i x))) :=
    (heU.comp hφq).comp heV
  refine hcomp.congr (fun x => ?_)
  simp only [AddEquiv.symm_apply_apply]

/-- **The explicit term-level lift of the modified-deflation transition**
(`cf:flexibility`, blueprint.tex ~7358–7395), degree `i ≤ -1`.  It is the
composite (as `ModuleCat` morphisms, then `.hom`) of the six degree-matched term
maps of the four homology factors of `F.transition`, with `n = (-i-1).toNat`,
`i = Int.negSucc n`:
`restrictionXIso.inv ≫ tateNegTermHom(residualRep V) n ≫
restrictedDeflationChainsTerm n ≫ tateNegTermInv(subrepUD) n ≫
restrictionXIso.hom ≫ restrictedInfTransTateTerm i`.  `hdesc` below pins it to
the actual `F.transition`. -/
-- blueprint.tex cf:flexibility (term-level lift of the transition, i ≤ -1)
@[implicit_reducible]
noncomputable def flexTransitionLiftComp (n : ℕ) :
    (tateComplex (F.residualRep V)).X (Int.negSucc n) ⟶
      (tateComplex (F.residualRep U)).X (Int.negSucc n) :=
  ((tateComplex (F.residualRep V)).restrictionXIso
        (ComplexShape.embeddingUpIntLE (-1)) (i := n) (i' := Int.negSucc n)
        (by simp only [ComplexShape.embeddingUpIntLE_f]; omega)).inv
      ≫ tateNegTermHom (F.residualRep V) n
      ≫ restrictedDeflationChainsTerm h (F.sub V) (F.sub U)
          (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h) n
      ≫ tateNegTermInv (subrepUD h (F.sub U) (F.sub_le_comap U)) n
      ≫ ((tateComplex (subrepUD h (F.sub U) (F.sub_le_comap U))).restrictionXIso
          (ComplexShape.embeddingUpIntLE (-1)) (i := n) (i' := Int.negSucc n)
          (by simp only [ComplexShape.embeddingUpIntLE_f]; omega)).hom
      ≫ restrictedInfTransTateTerm h (F.sub U) (F.sub_le_comap U)
          (Int.negSucc n)

/-- **The modified-deflation chains composite `ψ` (factors 1..5 of the transition
lift)** (`cf:flexibility`, blueprint.tex ~7358–7395).  This is
`flexTransitionLiftComp` with the final `restrictedInfTransTateTerm` factor
removed: the composite of the two `restrictionXIso` seam plumbing maps, the two
`restrictionLEIso` term maps (`tateNegTermHom` / `tateNegTermInv`) and the middle
modified-deflation chains map `restrictedDeflationChainsTerm`.  It lands in
`(tateComplex (subrepUD …)).X (Int.negSucc n)`, one factor short of the residual
rep of `U`.  Isolated here because at the norm boundary `i = -1` (`n = 0`) the
seam differential `d (-1) 0 = tateNorm` leaves the chain (`≤ -1`) range, so
cocycle preservation of `ψ` at the seam is the genuinely new norm-compatibility
content (`flexTransitionLiftPsi_norm_ker`) separated from the final chain-iso
factor.  `flexTransitionLiftComp = ψ ≫ restrictedInfTransTateTerm …` by `rfl`
(`flexTransitionLiftComp_eq_psi`). -/
-- blueprint.tex cf:flexibility (modified-deflation chains composite ψ, factors 1..5)
@[implicit_reducible]
noncomputable def flexTransitionLiftPsi (n : ℕ) :
    (tateComplex (F.residualRep V)).X (Int.negSucc n) ⟶
      (tateComplex (subrepUD h (F.sub U) (F.sub_le_comap U))).X (Int.negSucc n) :=
  ((tateComplex (F.residualRep V)).restrictionXIso
        (ComplexShape.embeddingUpIntLE (-1)) (i := n) (i' := Int.negSucc n)
        (by simp only [ComplexShape.embeddingUpIntLE_f]; omega)).inv
      ≫ tateNegTermHom (F.residualRep V) n
      ≫ restrictedDeflationChainsTerm h (F.sub V) (F.sub U)
          (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h) n
      ≫ tateNegTermInv (subrepUD h (F.sub U) (F.sub_le_comap U)) n
      ≫ ((tateComplex (subrepUD h (F.sub U) (F.sub_le_comap U))).restrictionXIso
          (ComplexShape.embeddingUpIntLE (-1)) (i := n) (i' := Int.negSucc n)
          (by simp only [ComplexShape.embeddingUpIntLE_f]; omega)).hom

/-- **`flexTransitionLiftComp` factors as `ψ` followed by the final Tate chain-iso
term** (`cf:flexibility`).  Holds by `rfl` since `flexTransitionLiftPsi` is
literally the first five factors of `flexTransitionLiftComp`.  Consumed by the
`i = -1` norm-boundary cocycle argument (`flexTransitionLift_cycles_neg_one`,
task `-1-2`): it reduces preservation of the `ker (tateNorm)` cocycles to the
seam compatibility of `ψ` (`flexTransitionLiftPsi_norm_ker`) together with the
chain-iso commutativity of `restrictedInfTransTateComplexIso`. -/
-- blueprint.tex cf:flexibility (transition lift = ψ ≫ infTrans term)
lemma flexTransitionLiftComp_eq_psi (n : ℕ) :
    flexTransitionLiftComp F h n
      = flexTransitionLiftPsi F h n
        ≫ restrictedInfTransTateTerm h (F.sub U) (F.sub_le_comap U) (Int.negSucc n) :=
  rfl

/-- **Seam (norm-boundary) cocycle compatibility of the modified-deflation chains
composite `ψ` at `i = -1`** (`cf:flexibility`, blueprint.tex ~7358–7395).  At the
norm boundary `i = Int.negSucc 0 = -1` the seam differential
`(tateComplex ·).d (-1) 0 = Rep.tateNorm` (`tateComplex_d_neg_one`) leaves the
chain (`≤ -1`) range, so — unlike the uniform chain-range plumbing of the
`i ≤ -2` regime — the middle `restrictedDeflationChainsTerm 0` must be shown
compatible with the `tateNorm` seam on both sides.  This lemma states that `ψ`
carries the degree-`(-1)` cocycles `ker (tateNorm_{A(V)})` into the degree-`(-1)`
cocycles `ker (tateNorm_{subrepUD})`.  The genuine content is the
norm-compatibility of the modified-deflation chains map at chain degree `0`
(uses `hcompat : Norm_{U/V}(S_V) ⊆ S_U`, via
`restrictedCoeffNormKer` / `restrictedCoeffNormLE`, as in the degree-`-1`
flexibility limit `NegOneFlexibilityLimit.lean`), reduced to through the
`restrictionLEIso` / `restrictionXIso` seam identities of
`RestrictedDeflationNeg.lean`. -/
-- blueprint.tex cf:flexibility (ψ seam norm-compatibility at i = -1)
lemma flexTransitionLiftPsi_norm_ker
    (x : (tateComplex (F.residualRep V)).X (Int.negSucc 0))
    (hx : ((tateComplex (F.residualRep V)).d (Int.negSucc 0) 0).hom x = 0) :
    ((tateComplex (subrepUD h (F.sub U) (F.sub_le_comap U))).d (Int.negSucc 0) 0).hom
        ((flexTransitionLiftPsi F h 0).hom x) = 0 := by
  -- The seam differential `d (-1) 0` is `Rep.tateNorm` (`tateComplex_d_neg_one`,
  -- `rfl`); `Int.negSucc 0` is defeq to `-1`, so `hx` already says the source
  -- vector is a `tateNorm`-cocycle.
  have hxN : (Rep.tateNorm (F.residualRep V)).hom x = 0 := hx
  -- The genuine norm content: `restrictedDeflationChainsTerm 0` carries the
  -- `tateNorm`-cocycles into `tateNorm`-cocycles (prerequisite `-1-2-1-1`).
  have key := restrictedDeflationChainsTerm_zero_tateNorm_ker h (F.sub V) (F.sub U)
    (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h) x hxN
  -- Unfold `ψ`; the four seam-plumbing factors (`restrictionXIso.inv/.hom`,
  -- `tateNegTermHom`/`tateNegTermInv`) are `eqToHom` casts between the defeq
  -- `(tateComplex ·).X (negSucc 0)` and `(inhomogeneousChains ·).X 0`, so the
  -- composite is (definitionally) `restrictedDeflationChainsTerm 0` and the goal
  -- coincides with `key`.
  simp only [flexTransitionLiftPsi, tateNegTermHom, tateNegTermInv,
    HomologicalComplex.restrictionXIso, CochainComplex.ConnectData.restrictionLEIso,
    ModuleCat.comp_apply]
  exact key

/-- The six-factor term composite as a linear map between the degree-`Int.negSucc n`
Tate terms (`= flexLayerSc … (Int.negSucc n) .X₂`). -/
@[implicit_reducible]
noncomputable def flexTransitionLiftAux (n : ℕ) :
    (flexLayerSc F V (Int.negSucc n)).X₂ →ₗ[k] (flexLayerSc F U (Int.negSucc n)).X₂ :=
  (flexTransitionLiftComp F h n).hom

noncomputable def flexTransitionLift (i : ℤ) (hi : i ≤ -1) :
    (flexLayerSc F V i).X₂ →ₗ[k] (flexLayerSc F U i).X₂ :=
  cast (by rw [show Int.negSucc ((-i - 1).toNat) = i by omega])
    (flexTransitionLiftAux F h ((-i - 1).toNat))

/-- **Unfolding of `flexTransitionLift` at `i = Int.negSucc n`** (`cf:flexibility`):
the internal degree cast of the definition is discharged, exposing
`flexTransitionLift` at degree `Int.negSucc n` as the plain six-factor term
composite `flexTransitionLiftAux`.  Shared cast-freeing helper for the descent
(`flexTransitionLift_desc`) and cocycle (`flexTransitionLift_cycles`) proofs. -/
-- blueprint.tex cf:flexibility (term-level lift, cast-free unfolding at negSucc n)
lemma flexTransitionLift_eq (n : ℕ) (hi : Int.negSucc n ≤ -1) :
    flexTransitionLift F h (Int.negSucc n) hi = flexTransitionLiftAux F h n := by
  have hn : (-Int.negSucc n - 1).toNat = n := by omega
  rw [flexTransitionLift, cast_eq_iff_heq]
  exact congr_arg_heq (flexTransitionLiftAux F h) hn

-- Load-bearing (removal re-tested in port-classformations-l11-1): a `rw`/`simp` step here matches
-- only across the `tateComplex`/`ConnectData` carrier spellings with the type-level defeq check.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Cocycle preservation of `flexTransitionLift`** (`cf:flexibility`): the
term-level lift carries the degree-`i` cocycles `Zⁱ_V = ker g_V` into `Zⁱ_U`,
because each of its six factor maps is a component of an actual chain map and
hence commutes with the differential.  This is the `hZ` hypothesis of
`flexLayer_continuous_transition_of_lift`. -/
-- blueprint.tex cf:flexibility (term-level lift preserves cocycles, i ≤ -2 regime)
-- Long proof (≈87 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Largely: `flexTransitionLift` is a composite of four chain-level
--   factors and each factor's commutation with the differential has to be applied after the
--   index bookkeeping of `embeddingUpIntLE (-1)` (`hf0`, `hf1`, `hrelZ`).
-- * General lemma to extract, or a construction to fix?  The index bookkeeping is shared with
--   `flexTransitionLift_desc`; a construction-level fix would be to define the lift as the
--   degree component of a single chain map (then this lemma is `HomologicalComplex.Hom.comm`).
--   Kept as is for the port: the lift's definition is consumed by the whole slab.
-- * Strategy suboptimal or circular?  Not circular; it uses only the factors' chain-map squares.
lemma flexTransitionLift_cycles_le_two (i : ℤ) (hi : i ≤ -1) (hi2 : i ≤ -2) :
    ∀ x ∈ flexLayerCycles F V i, flexTransitionLift F h i hi x ∈ flexLayerCycles F U i := by
  -- `i ≤ -2` forces `i = Int.negSucc (m+1)` with chain index `m+1 ≥ 1`, so the
  -- Tate differential `d i (i+1) = d (negSucc (m+1)) (negSucc m)` stays in the
  -- `≤ -1` chain range where every factor of `flexTransitionLift` is a component
  -- of an actual chain map and hence commutes with the differential.
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = Int.negSucc n := by
    rcases i with p | q
    · exact absurd hi2 (by rw [Int.ofNat_eq_natCast]; omega)
    · exact ⟨q, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  intro x hx
  simp only [flexLayerCycles, LinearMap.mem_ker] at hx ⊢
  -- index/shape bookkeeping
  have hrelZ : (ComplexShape.up ℤ).Rel (Int.negSucc (m + 1)) (Int.negSucc m) := by
    simp only [ComplexShape.up_Rel]; omega
  have hf1 : (ComplexShape.embeddingUpIntLE (-1)).f (m + 1) = Int.negSucc (m + 1) := by
    simp only [ComplexShape.embeddingUpIntLE_f]; omega
  -- the chain index `m` maps to the `up ℤ`-successor of `iZ`, so the restriction
  -- differential `d (m+1) m` unfolds to the Tate differential `d iZ (next iZ)`.
  have hf0 : (ComplexShape.embeddingUpIntLE (-1)).f m
      = (ComplexShape.up ℤ).next (Int.negSucc (m + 1)) := by
    rw [(ComplexShape.up ℤ).next_eq' hrelZ]
    simp only [ComplexShape.embeddingUpIntLE_f]; omega
  rw [flexTransitionLift_eq F h (m + 1) hi]
  simp only [flexTransitionLiftAux, flexTransitionLiftComp]
  -- Step 1: `restrictionXIso.inv` carries the Tate cocycle `x` into the kernel of
  -- the restriction differential at `(m+1, m)`.
  have h1 : (((tateComplex (F.residualRep V)).restriction
        (ComplexShape.embeddingUpIntLE (-1))).d (m + 1) m).hom
      (((tateComplex (F.residualRep V)).restrictionXIso
          (ComplexShape.embeddingUpIntLE (-1)) hf1).inv.hom x) = 0 := by
    rw [HomologicalComplex.restriction_d_eq (K := tateComplex (F.residualRep V))
      (e := ComplexShape.embeddingUpIntLE (-1)) hf1 hf0]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [show ((tateComplex (F.residualRep V)).restrictionXIso
          (ComplexShape.embeddingUpIntLE (-1)) hf1).hom.hom
          (((tateComplex (F.residualRep V)).restrictionXIso
            (ComplexShape.embeddingUpIntLE (-1)) hf1).inv.hom x) = x from by
        rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]]
    rw [show ((tateComplex (F.residualRep V)).d (Int.negSucc (m + 1))
          ((ComplexShape.up ℤ).next (Int.negSucc (m + 1)))).hom x = 0 from hx, map_zero]
  -- Step 2: `tateNegTermHom = restrictionLEIso.hom.f (m+1)` (chain map).
  have h2 := homComplex_f_mem_ker
    (tateComplexConnectData (F.residualRep V)).restrictionLEIso.hom (m + 1) m h1
  -- Step 3: `restrictedDeflationChainsTerm = chainsMap.f (m+1)` (chain map).
  have h3 := homComplex_f_mem_ker
    (groupHomology.chainsMap
      ((MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ CFT.Foundations.quotOfQuot V.toSubgroup
          U.toSubgroup)).comp
        (QuotientGroup.mk' (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup)))
      (Rep.toCoinvariantsMkQ (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup)
          (F.sub V) (F.sub_le_comap V)) (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup)
        ≫ (Rep.resFunctor
            (QuotientGroup.mk' (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup))).map
            (restrictedCoeffNormLE h (F.sub V) (F.sub U) (F.sub_le_comap V)
              (F.sub_le_comap U) (F.transition_le h)))) (m + 1) m h2
  -- Step 4: `tateNegTermInv = restrictionLEIso.inv.f (m+1)` (chain map).
  have h4 := homComplex_f_mem_ker
    (tateComplexConnectData (subrepUD h (F.sub U) (F.sub_le_comap U))).restrictionLEIso.inv
    (m + 1) m h3
  -- Step 5: `restrictionXIso.hom` carries the restriction cocycle back into the
  -- kernel of the Tate differential at `(iZ, jZ)`.
  have h5 : ((tateComplex (subrepUD h (F.sub U) (F.sub_le_comap U))).d
        (Int.negSucc (m + 1)) ((ComplexShape.up ℤ).next (Int.negSucc (m + 1)))).hom
      (((tateComplex (subrepUD h (F.sub U) (F.sub_le_comap U))).restrictionXIso
          (ComplexShape.embeddingUpIntLE (-1)) hf1).hom.hom
        ((tateNegTermInv (subrepUD h (F.sub U) (F.sub_le_comap U)) (m + 1)).hom
          ((restrictedDeflationChainsTerm h (F.sub V) (F.sub U) (F.sub_le_comap V)
              (F.sub_le_comap U) (F.transition_le h) (m + 1)).hom
            ((tateNegTermHom (F.residualRep V) (m + 1)).hom
              (((tateComplex (F.residualRep V)).restrictionXIso
                (ComplexShape.embeddingUpIntLE (-1)) hf1).inv.hom x))))) = 0 := by
    have e4 := h4
    rw [HomologicalComplex.restriction_d_eq
        (K := tateComplex (subrepUD h (F.sub U) (F.sub_le_comap U)))
        (e := ComplexShape.embeddingUpIntLE (-1)) hf1 hf0] at e4
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e4
    have e5 := congrArg (((tateComplex (subrepUD h (F.sub U) (F.sub_le_comap U))).restrictionXIso
        (ComplexShape.embeddingUpIntLE (-1)) hf0).hom.hom) e4
    rw [map_zero, ← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply] at e5
    exact e5
  -- Step 6: `restrictedInfTransTateTerm = restrictedInfTransTateComplexIso.hom.f iZ`
  -- (chain map) lands in the goal complex `tateComplex (F.residualRep U)`.
  have h6 := homComplex_f_mem_ker
    (restrictedInfTransTateComplexIso h (F.sub U) (F.sub_le_comap U)).hom
    (Int.negSucc (m + 1)) ((ComplexShape.up ℤ).next (Int.negSucc (m + 1))) h5
  simp only [ModuleCat.hom_comp]
  exact h6

/-- **Cocycle preservation of `flexTransitionLift` at the norm boundary `i = -1`**
(`cf:flexibility`).  Isolated from the `i ≤ -2` regime because at `i = -1` the
differential `d (-1) 0 = tateNorm` leaves the chain (`≤ -1`) range: the six
factors of `flexTransitionLift` only commute automatically with the chain-range
differentials, so preservation of the `ker (tateNorm)` cocycles requires the
norm-compatibility of the modified-deflation chains map, a genuinely different
argument from the uniform chain-map plumbing of the `i ≤ -2` case. -/
-- blueprint.tex cf:flexibility (term-level lift preserves cocycles, i = -1 boundary)
-- Long proof (≈42 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: at the norm seam `-1` the lift factors as `ψ` then the final
--   Tate term, and both the factorisation and `ψ`'s norm compatibility must be invoked.
-- * General lemma to extract, or a construction to fix?  Already extracted:
--   `flexTransitionLiftComp_eq_psi`, `flexTransitionLiftPsi_norm_ker`.
-- * Strategy suboptimal or circular?  Neither.
lemma flexTransitionLift_cycles_neg_one (i : ℤ) (hi : i ≤ -1) (hne : i = -1) :
    ∀ x ∈ flexLayerCycles F V i, flexTransitionLift F h i hi x ∈ flexLayerCycles F U i := by
  subst hne
  intro x hx
  -- The `next` of `-1` in `ComplexShape.up ℤ` is `0` (the seam).
  have hnext : (ComplexShape.up ℤ).next (-1) = 0 :=
    ComplexShape.next_eq' _ (by simp)
  -- `x` is a degree-`(-1)` cocycle: `d^V (-1) 0 x = 0` (`sc.g = d i (next i)`).
  have hxd : ((tateComplex (F.residualRep V)).d (Int.negSucc 0) 0).hom x = 0 := by
    have hk : ((tateComplex (F.residualRep V)).d (-1)
        ((ComplexShape.up ℤ).next (-1))).hom x = 0 := LinearMap.mem_ker.mp hx
    exact hnext ▸ hk
  -- Factor the lift at `i = -1 = negSucc 0` as `ψ` followed by the final Tate
  -- chain-iso term (`flexTransitionLiftComp_eq_psi`), through the cast-free
  -- unfolding `flexTransitionLift_eq`.
  have hval : flexTransitionLift F h (-1) hi x
      = (restrictedInfTransTateTerm h (F.sub U) (F.sub_le_comap U) (Int.negSucc 0)).hom
          ((flexTransitionLiftPsi F h 0).hom x) := by
    have he : flexTransitionLift F h (-1) hi x = flexTransitionLiftAux F h 0 x :=
      LinearMap.congr_fun (flexTransitionLift_eq F h 0 hi) x
    rw [he]
    change (flexTransitionLiftComp F h 0).hom x = _
    rw [flexTransitionLiftComp_eq_psi]
    rfl
  -- Seam norm-compatibility of `ψ`: it carries `ker (tateNorm_{A(V)})` cocycles
  -- into `ker (tateNorm_{subrepUD})` cocycles (prerequisite task `-1-2-1`).
  have hpsi := flexTransitionLiftPsi_norm_ker F h x hxd
  -- The final factor `restrictedInfTransTateTerm` is the degree-`(negSucc 0)`
  -- component of the genuine Tate chain iso `restrictedInfTransTateComplexIso`, so
  -- it commutes with the seam differential `d (-1) 0` on both sides.
  have hcomm := (restrictedInfTransTateComplexIso h (F.sub U) (F.sub_le_comap U)).hom.comm
      (Int.negSucc 0) 0
  have h2 := congrArg
    (fun m : (tateComplex (subrepUD h (F.sub U) (F.sub_le_comap U))).X (Int.negSucc 0) ⟶
        (tateComplex (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) (F.sub U)
          (F.sub_le_comap U))).X 0 => m.hom ((flexTransitionLiftPsi F h 0).hom x)) hcomm
  simp only [ModuleCat.comp_apply] at h2
  -- On the right, `ψ x` lies in `ker (d^{subrepUD} (-1) 0)` by `hpsi`, so the
  -- commutativity yields that `restrictedInfTransTateTerm (ψ x)` is a seam cocycle.
  rw [hpsi, map_zero] at h2
  rw [LinearMap.mem_ker, hval]
  change ((tateComplex (F.residualRep U)).d (-1)
      ((ComplexShape.up ℤ).next (-1))).hom _ = 0
  exact hnext ▸ h2

/-- **Cocycle preservation of `flexTransitionLift`** (`cf:flexibility`): the
term-level lift carries the degree-`i` cocycles `Zⁱ_V = ker g_V` into `Zⁱ_U`.
Dispatched by the integer regime: the uniform chain-range argument for `i ≤ -2`
(`flexTransitionLift_cycles_le_two`) and the norm-boundary case `i = -1`
(`flexTransitionLift_cycles_neg_one`). -/
-- blueprint.tex cf:flexibility (term-level lift preserves cocycles, i ≤ -1)
lemma flexTransitionLift_cycles (i : ℤ) (hi : i ≤ -1) :
    ∀ x ∈ flexLayerCycles F V i, flexTransitionLift F h i hi x ∈ flexLayerCycles F U i := by
  rcases le_or_gt i (-2 : ℤ) with hi2 | hi2
  · exact flexTransitionLift_cycles_le_two F h i hi hi2
  · exact flexTransitionLift_cycles_neg_one F h i hi (by omega)

/-- **A chain map's degree-`n` component carries chains cocycles to chains
cocycles.**  For a morphism `φ` of homological complexes (here over
`ComplexShape.down ℕ`), `(K.sc n).g = K.d n (c.next n)` and `φ` commutes with the
boundary (`HomologicalComplex.Hom.comm`), so if `z ∈ ker (X.sc n).g` then
`(Y.sc n).g (φ.f n z) = φ.f (next n) ((X.sc n).g z) = 0`. -/
private lemma chainsMap_f_mem_ker_sc_g
    {X Y : HomologicalComplex (ModuleCat.{u} k) (ComplexShape.down ℕ)}
    (φ : X ⟶ Y) (n : ℕ) (z : X.X n)
    (hz : ((X.sc n).g).hom z = 0) :
    ((Y.sc n).g).hom ((φ.f n).hom z) = 0 := by
  -- `(K.sc n).g = K.d n (c.next n)`, and `φ` commutes with `d` (`Hom.comm`).
  have hzd : (X.d n ((ComplexShape.down ℕ).next n)).hom z = 0 := by
    have := hz; simp only [HomologicalComplex.shortComplexFunctor_obj_g] at this ; exact this
  have hcomm := φ.comm n ((ComplexShape.down ℕ).next n)
  have h2 := congrArg (fun m : X.X n ⟶ Y.X ((ComplexShape.down ℕ).next n) => m.hom z) hcomm
  simp only [ModuleCat.comp_apply] at h2
  have hgoal : (Y.d n ((ComplexShape.down ℕ).next n)).hom ((φ.f n).hom z) = 0 := by
    rw [h2, hzd, map_zero]
  simp only [HomologicalComplex.shortComplexFunctor_obj_g]
  exact hgoal

-- Load-bearing (removal re-tested in port-classformations-l11-1): a `rw`/`simp` step here matches
-- only across the `tateComplex`/`ConnectData` carrier spellings with the type-level defeq check.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Descent identity pinning `flexTransitionLift` to `F.transition`**
(`cf:flexibility`, `i ≤ -2`): on the `Zⁱ/Bⁱ` homology model, the cocycle map
induced by `flexTransitionLift` descends to the conjugate of the actual
modified-deflation transition `F.transition h i hi` by the two
`flexLayerHomologyEquiv` model equivalences.  This is exactly the `hdesc`
hypothesis of `flexLayer_continuous_transition_of_lift`, and it is what makes
`flexTransitionLift` a *faithful* lift.  Proved by unfolding `F.transition`
(`restrictedDeflationTransition_neg` → `restrictedDeflationTateNeg_eq_layer` →
`restrictedDeflationTateNegLayer`) into its four homology factors and rewriting
factor-by-factor with the four induced-homology `mkQ` identities. -/
-- blueprint.tex cf:flexibility (term-level lift descends to F.transition, i ≤ -2)
-- Long proof (≈109 lines, 95 without comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes, and the length is intrinsic: the transition is a composite of
--   four homology factors (`restrictedDeflationTateNegLayer`), and for each factor the proof
--   supplies the cocycle membership (`hz1`…`hz4`) and peels one `mkQ` identity (`h1`…`h3`); the
--   statements of those memberships are long because they name the factor maps explicitly.
-- * General lemma to extract, or a construction to fix?  Extraction attempted: the four `mkQ`
--   identities and the four membership facts are already separate lemmas
--   (`tateNegIsoHomology_hom_mkQ`, `restrictedDeflationHomologyLE_mkQ`,
--   `tateNegIsoHomology_inv_mkQ`, `restrictedInfTransTateIso_hom_mkQ`,
--   `tateNegTermHom_mem_ker`, `chainsMap_f_mem_ker_sc_g`, …); what remains is their
--   composition.  The generic iso-peeling step (formerly an inline `peel` helper) is extracted
--   as `moduleCatIso_eq_inv_hom_of_hom_eq`.
-- * Strategy suboptimal or circular?  Not circular; see `flexTransitionLift_cycles_le_two` for
--   the construction-level alternative (one chain map instead of four factors).
lemma flexTransitionLift_desc (i : ℤ) (hi : i ≤ -1) (hi2 : i ≤ -2)
    (z : ↥(flexLayerCycles F V i)) :
    flexLayerHomologyEquiv F U i
        ((F.transition h i hi).hom
          ((flexLayerHomologyEquiv F V i).symm (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk
          (⟨flexTransitionLift F h i hi z.val,
              flexTransitionLift_cycles F h i hi z.val z.property⟩ :
            ↥(flexLayerCycles F U i)) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = Int.negSucc n := ⟨(-i - 1).toNat, by omega⟩
  have : NeZero n := ⟨by rintro rfl; rw [Int.negSucc_eq] at hi2; norm_num at hi2⟩
  have hres : (ComplexShape.embeddingUpIntLE (-1)).f n = Int.negSucc n := by
    simp only [ComplexShape.embeddingUpIntLE_f]; omega
  -- Restate the whole goal in the raw `Rep.subrepresentation` spelling (defeq to
  -- `F.residualRep`, checked at default transparency by `show`) AND with `F.transition`
  -- delta-unfolded to `restrictedDeflationTransition`.  This makes every object uniformly
  -- `subrepresentation`-typed, so the transition rewrites act between morphisms of the *same*
  -- type (no `.hom`-projection type-pinning) and the four `mkQ` lemmas match syntactically.
  change ((tateComplex (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) (F.sub U)
          (F.sub_le_comap U))).sc (Int.negSucc n)).moduleCatHomologyIso.hom.hom
        ((restrictedDeflationTransition h (F.sub V) (F.sub U) (F.sub_le_comap V)
            (F.sub_le_comap U) (F.transition_le h) (Int.negSucc n) hi).hom
          (((tateComplex (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) (F.sub V)
              (F.sub_le_comap V))).sc (Int.negSucc n)).moduleCatHomologyIso.inv.hom
            (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk
          (⟨flexTransitionLift F h (Int.negSucc n) hi z.val,
              flexTransitionLift_cycles F h (Int.negSucc n) hi z.val z.property⟩ :
            ↥(flexLayerCycles F U (Int.negSucc n)))
  -- Unfold the transition into the four homology factors (all `subrepresentation`-typed).
  rw [restrictedDeflationTransition_neg h (F.sub V) (F.sub U) (F.sub_le_comap V)
      (F.sub_le_comap U) (F.transition_le h) (Int.negSucc n) hi hi2,
    restrictedDeflationTateNeg_eq_layer h (F.sub V) (F.sub U) (F.sub_le_comap V)
      (F.sub_le_comap U) (F.transition_le h) (Int.negSucc n) hi2 n (Int.negSucc_eq n ▸ rfl)]
  simp only [restrictedDeflationTateNegLayer, ModuleCat.hom_comp, LinearMap.comp_apply]
  -- The three intermediate cocycle memberships (each: one factor term map sends
  -- `ker g → ker g'`, from the factor's underlying chain-map commutativity).
  have hz1 : (tateNegTermHom (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup)
      (F.sub V)
        (F.sub_le_comap V)) n).hom
      (((tateComplex (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) (F.sub V)
          (F.sub_le_comap V))).restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
          (i := n) (i' := Int.negSucc n) hres).inv.hom z.val)
      ∈ LinearMap.ker ((groupHomology.inhomogeneousChains
          (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) (F.sub V)
            (F.sub_le_comap V))).sc n).g.hom :=
    tateNegTermHom_mem_ker (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup)
        (F.sub V)
      (F.sub_le_comap V)) n z
  have h1 :=
    moduleCatIso_eq_inv_hom_of_hom_eq _ _ _ (tateNegIsoHomology_hom_mkQ
    (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) (F.sub V)
        (F.sub_le_comap V)) n z hz1)
  set t1 : LinearMap.ker ((groupHomology.inhomogeneousChains
      (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) (F.sub V)
          (F.sub_le_comap V))).sc n).g.hom
      := ⟨_, hz1⟩ with ht1
  have hz2 : (restrictedDeflationChainsTerm h (F.sub V) (F.sub U) (F.sub_le_comap V)
        (F.sub_le_comap U) (F.transition_le h) n).hom t1.val
      ∈ LinearMap.ker ((groupHomology.inhomogeneousChains
          (subrepUD h (F.sub U) (F.sub_le_comap U))).sc n).g.hom :=
    -- `restrictedDeflationChainsTerm … n` is defeq to `(chainsMap f φ).f n`, the
    -- degree-`n` component of the chain map on `inhomogeneousChains`, so it carries
    -- the chains cocycle `t1` to a chains cocycle by `chainsMap_f_mem_ker_sc_g`.
    by
      exact (chainsMap_f_mem_ker_sc_g
        (groupHomology.chainsMap
          ((MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ CFT.Foundations.quotOfQuot V.toSubgroup
              U.toSubgroup)).comp
            (QuotientGroup.mk' (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup)))
          (Rep.toCoinvariantsMkQ (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup)
              (F.sub V) (F.sub_le_comap V)) (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup)
            ≫ (Rep.resFunctor
                (QuotientGroup.mk' (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup))).map
                (restrictedCoeffNormLE h (F.sub V) (F.sub U) (F.sub_le_comap V)
                  (F.sub_le_comap U) (F.transition_le h))))
        n t1.val (LinearMap.mem_ker.mp t1.2))
  have h2 :=
    moduleCatIso_eq_inv_hom_of_hom_eq _ _ _ (restrictedDeflationHomologyLE_mkQ h (F.sub V)
    (F.sub U) (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h) n t1 hz2)
  set t2 : LinearMap.ker ((groupHomology.inhomogeneousChains
      (subrepUD h (F.sub U) (F.sub_le_comap U))).sc n).g.hom := ⟨_, hz2⟩ with ht2
  have hz3 : ((tateComplex (subrepUD h (F.sub U) (F.sub_le_comap U))).restrictionXIso
          (ComplexShape.embeddingUpIntLE (-1)) (i := n) (i' := Int.negSucc n) hres).hom.hom
        ((tateNegTermInv (subrepUD h (F.sub U) (F.sub_le_comap U)) n).hom t2.val)
      ∈ LinearMap.ker ((tateComplex (subrepUD h (F.sub U) (F.sub_le_comap U))).sc
          (Int.negSucc n)).g.hom :=
    tateNegTermInv_restrictionXIso_mem_cycles
      (subrepUD h (F.sub U) (F.sub_le_comap U)) n t2
  have h3 :=
    moduleCatIso_eq_inv_hom_of_hom_eq _ _ _ (tateNegIsoHomology_inv_mkQ
    (subrepUD h (F.sub U) (F.sub_le_comap U)) n t2 hz3)
  set t3 : LinearMap.ker ((tateComplex (subrepUD h (F.sub U) (F.sub_le_comap U))).sc
      (Int.negSucc n)).g.hom := ⟨_, hz3⟩ with ht3
  have hz4 : (restrictedInfTransTateTerm h (F.sub U) (F.sub_le_comap U) (Int.negSucc n)).hom t3.val
      ∈ LinearMap.ker ((tateComplex (Rep.subrepresentation (Rep.quotientToInvariants A
          U.toSubgroup) (F.sub U)
          (F.sub_le_comap U))).sc (Int.negSucc n)).g.hom := by
    have hc := flexTransitionLift_cycles F h (Int.negSucc n) hi z.val z.property
    rwa [flexTransitionLift_eq F h n hi] at hc
  rw [h1, h2, h3, restrictedInfTransTateIso_hom_mkQ h (F.sub U) (F.sub_le_comap U)
    (Int.negSucc n) t3 hz4]
  -- Close by the underlying-vector equality (default transparency: the six-factor composite
  -- `restrictedInfTransTateTerm.hom t3.val` is defeq to `flexTransitionLiftAux z.val`, which
  -- equals `flexTransitionLift z.val` by `flexTransitionLift_eq`).
  have hval : (restrictedInfTransTateTerm h (F.sub U) (F.sub_le_comap U) (Int.negSucc n)).hom t3.val
      = flexTransitionLift F h (Int.negSucc n) hi z.val :=
    (LinearMap.congr_fun (flexTransitionLift_eq F h n hi) z.val).symm
  exact congrArg Submodule.Quotient.mk (Subtype.ext hval)

/- The assembled proof `flexTransitionLift_continuous` (and its consumer
`flexLayer_continuous_transition`) lives at the end of section
`TransitionTermTopologyRealFactors`, once the six per-factor continuities are
available. -/
end TransitionContinuity


section TransitionTermTopology

/-!
### Intermediate term topologies and continuity of the structural reindexing factors

`flexTransitionLift F h i hi` at `i = Int.negSucc n` is `.hom` of a six-factor
`ModuleCat` composite (`flexTransitionLiftComp`).  Four of its factors are purely
*structural reindexing* isomorphisms — `eqToHom` transports along the degree
bookkeeping `(embeddingUpIntLE (-1)).f n = -1 - n = Int.negSucc n` — namely
`(tateComplex M).restrictionXIso …` (`.inv`/`.hom`) and the components
`tateNegTermHom M n = restrictionLEIso.hom.f n`, `tateNegTermInv M n =
restrictionLEIso.inv.f n`.  All four are the two directions of the single
reindexing iso `tateNegReindexXIso M n` between the degree-`n` term of the `≤ -1`
restriction of `tateComplex M` and the degree-`Int.negSucc n` Tate term (whose
common underlying module is `(Fin n → H) →₀ M`).

We equip the restriction term with the topology *induced* from any topology on the
Tate term along this reindexing iso (`tateNegRestrictionTopology`), so that both
directions are automatically continuous (`continuous_induced_dom` /
`continuous_induced_rng`).  For the concrete flexibility instantiation the base
topology on the Tate term is the product/`Finsupp` topology `tateNegTermTopology`
(the generic form of `flexTermTopology … (Int.negSucc n)`; they agree
definitionally with `τ := flexCoeffTopology`).  These lemmas are `τ`-agnostic, so
they apply verbatim to `M = F.residualRep V` (base `flexTermTopology`) and to
`M = subrepUD …` (whatever base topology its own coefficient topology induces),
as required by the reindexing factors of `flexTransitionLiftComp`. -/

variable {H : Type u} [Group H] [Finite H]

/-- **Product/`Finsupp` topology on the degree-`Int.negSucc n` Tate term of `M`**
(`cf:flexibility`, transition maps continuous, `i ≤ -2`).  The term
`(tateComplex M).X (Int.negSucc n)` is defeq to `(Fin n → H) →₀ M`; we transport
the product topology (coefficient topology `τ`) through `Finsupp.addEquivFunOnFinite`,
exactly as `flexTermTopology … (Int.negSucc n)` does with `τ := flexCoeffTopology`. -/
-- blueprint.tex cf:flexibility (transition maps continuous, i ≤ -2)
@[reducible] noncomputable def tateNegTermTopology (M : Rep k H)
    (τ : TopologicalSpace M) (n : ℕ) :
    TopologicalSpace ((tateComplex M).X (Int.negSucc n)) :=
  TopologicalSpace.induced
    (Finsupp.addEquivFunOnFinite : ((Fin n → H) →₀ M) ≃+ ((Fin n → H) → M))
    (@Pi.topologicalSpace (Fin n → H) (fun _ => M) (fun _ => τ))

/-- **The structural reindexing iso** identifying the degree-`n` term of the `≤ -1`
restriction of `tateComplex M` with the degree-`Int.negSucc n` Tate term
(`cf:flexibility`).  Both underlying modules are `(Fin n → H) →₀ M`; this is the
`eqToHom` transport along `(embeddingUpIntLE (-1)).f n = Int.negSucc n`.  It is the
common factor of `flexTransitionLiftComp`'s `restrictionXIso.inv`/`.hom` and of
`tateNegTermHom`/`tateNegTermInv` (`= restrictionLEIso.hom.f n`/`.inv.f n`). -/
-- blueprint.tex cf:flexibility (transition maps continuous, i ≤ -2)
@[implicit_reducible]
noncomputable def tateNegReindexXIso (M : Rep k H) (n : ℕ) :
    ((tateComplex M).restriction (ComplexShape.embeddingUpIntLE (-1))).X n ≅
      (tateComplex M).X (Int.negSucc n) :=
  (tateComplex M).restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
    (i := n) (i' := Int.negSucc n) (by simp only [ComplexShape.embeddingUpIntLE_f]; omega)

/-- **Topology on the degree-`n` term of the `≤ -1` restriction of `tateComplex M`**
(`cf:flexibility`): the topology induced from any topology `τ` on the Tate term
along the reindexing iso `tateNegReindexXIso`.  With `τ := tateNegTermTopology …`
this is the product/`Finsupp` topology on `(Fin n → H) →₀ M`. -/
-- blueprint.tex cf:flexibility (transition maps continuous, i ≤ -2)
@[reducible] noncomputable def tateNegRestrictionTopology (M : Rep k H) (n : ℕ)
    (τ : TopologicalSpace ((tateComplex M).X (Int.negSucc n))) :
    TopologicalSpace (((tateComplex M).restriction (ComplexShape.embeddingUpIntLE (-1))).X n) :=
  TopologicalSpace.induced (⇑(tateNegReindexXIso M n).hom.hom) τ

/-- **`restrictionXIso.hom` is continuous** (`cf:flexibility`): by definition of
`tateNegRestrictionTopology` as the induced topology, `continuous_induced_dom`. -/
-- blueprint.tex cf:flexibility (transition maps continuous, i ≤ -2)
theorem tateNegRestrictionTopology_continuous_reindex_hom (M : Rep k H) (n : ℕ)
    (τ : TopologicalSpace ((tateComplex M).X (Int.negSucc n))) :
    @Continuous _ _ (tateNegRestrictionTopology M n τ) τ ⇑(tateNegReindexXIso M n).hom.hom :=
  @continuous_induced_dom _ _ _ τ

/-- **`restrictionXIso.inv` is continuous** (`cf:flexibility`): via
`continuous_induced_rng`, since `hom ∘ inv = id` (`Iso.inv_hom_id`). -/
-- blueprint.tex cf:flexibility (transition maps continuous, i ≤ -2)
theorem tateNegRestrictionTopology_continuous_reindex_inv (M : Rep k H) (n : ℕ)
    (τ : TopologicalSpace ((tateComplex M).X (Int.negSucc n))) :
    @Continuous _ _ τ (tateNegRestrictionTopology M n τ) ⇑(tateNegReindexXIso M n).inv.hom := by
  refine (@continuous_induced_rng _ _ _ _ _ τ _).mpr ?_
  have hid : (⇑(tateNegReindexXIso M n).hom.hom ∘ ⇑(tateNegReindexXIso M n).inv.hom) = id := by
    ext x
    simp only [Function.comp_apply, id_eq, ← ModuleCat.comp_apply, Iso.inv_hom_id]
    rfl
  rw [hid]
  exact continuous_id

/-- **`tateNegTermHom M n = restrictionLEIso.hom.f n` is continuous** (`cf:flexibility`):
it *is* `tateNegReindexXIso M n |>.hom` (its target Tate term is defeq to
`(inhomogeneousChains M).X n`), so `continuous_induced_dom`. -/
-- blueprint.tex cf:flexibility (transition maps continuous, i ≤ -2)
theorem tateNegRestrictionTopology_continuous_tateNegTermHom (M : Rep k H) (n : ℕ)
    (τ : TopologicalSpace ((tateComplex M).X (Int.negSucc n))) :
    @Continuous _ _ (tateNegRestrictionTopology M n τ) τ ⇑(tateNegTermHom M n).hom :=
  tateNegRestrictionTopology_continuous_reindex_hom M n τ

/-- **`tateNegTermInv M n = restrictionLEIso.inv.f n` is continuous** (`cf:flexibility`):
it *is* `tateNegReindexXIso M n |>.inv`, so `continuous_induced_rng`. -/
-- blueprint.tex cf:flexibility (transition maps continuous, i ≤ -2)
theorem tateNegRestrictionTopology_continuous_tateNegTermInv (M : Rep k H) (n : ℕ)
    (τ : TopologicalSpace ((tateComplex M).X (Int.negSucc n))) :
    @Continuous _ _ τ (tateNegRestrictionTopology M n τ) ⇑(tateNegTermInv M n).hom :=
  tateNegRestrictionTopology_continuous_reindex_inv M n τ

/-! ### Continuity of a `chainsMap` term (coefficient-continuity reduction)

The deflation factor `restrictedDeflationChainsTerm … n` is, by construction,
`(groupHomology.chainsMap f φ).f n` for a group homomorphism `f` and a coefficient
morphism `φ`.  On a generator `Finsupp.single x a` it is
`Finsupp.single (f ∘ x) (φ.hom a)` (`groupHomology.chainsMap_f_single`): a
reindexing of the tuple along `f` composed with the coefficient transport `φ.hom`.
We equip each chains term `(inhomogeneousChains M).X n = (Fin n → H') →₀ M` with the
product/`Finsupp` topology (`chainsTermTopology`) and prove that this factor is
continuous **provided the coefficient morphism `φ.hom` is continuous** — the
reindexing/finite-sum bookkeeping is discharged here, exactly as in
`flexTermTopology_continuous_chain_d`. -/

/-- **Product/`Finsupp` topology on the degree-`n` inhomogeneous chains term of `M`**
(`cf:flexibility`, transition maps continuous, `i ≤ -2`).  `(inhomogeneousChains M).X n`
has carrier `(Fin n → H') →₀ M`; transport the product topology (coefficient
topology `τ`) through `Finsupp.addEquivFunOnFinite`.  This is the chains-term
analogue of `tateNegTermTopology` (to which it is defeq under
`(tateComplex M).X (Int.negSucc n) = (inhomogeneousChains M).X n`). -/
-- blueprint.tex cf:flexibility (transition maps continuous, i ≤ -2)
@[reducible] noncomputable def chainsTermTopology {H' : Type u} [Group H']
    [Finite H'] (M : Rep k H') (τ : TopologicalSpace M) (n : ℕ) :
    TopologicalSpace ((groupHomology.inhomogeneousChains M).X n) :=
  TopologicalSpace.induced
    (Finsupp.addEquivFunOnFinite : ((Fin n → H') →₀ M) ≃+ ((Fin n → H') → M))
    (@Pi.topologicalSpace (Fin n → H') (fun _ => M) (fun _ => τ))

/-- **Continuity of a `chainsMap` term reduces to continuity of the coefficient
morphism** (`cf:flexibility`, transition maps continuous, `i ≤ -2`).  For the
product/`Finsupp` chains-term topologies, `(groupHomology.chainsMap f φ).f n` is
continuous whenever `φ.hom` is continuous for the coefficient topologies `τA`,
`τB`.  The reindexing along `f` and the finite-sum bookkeeping are handled here
(mirror of `flexTermTopology_continuous_chain_d`); only the coefficient transport
is left as a hypothesis. -/
-- blueprint.tex cf:flexibility (transition maps continuous, i ≤ -2)
-- Long proof (≈44 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: `chainsMap_f` is a finite sum of single-point pushforwards;
--   the proof identifies the carriers with function spaces (`eA`, `eB`) and shows each
--   coordinate is a finite sum of continuous evaluations.
-- * General lemma to extract, or a construction to fix?  This lemma *is* the extracted general
--   statement (arbitrary `f`, `φ`, topologies), used by the deflation-term continuity below.
-- * Strategy suboptimal or circular?  Neither.
theorem chainsTermTopology_continuous_chainsMap_f
    {G' H' : Type u} [Group G'] [Group H'] [Finite G'] [Finite H']
    {A : Rep k G'} {B : Rep k H'} (f : G' →* H') (φ : A ⟶ Rep.res f B) (n : ℕ)
    (τA : TopologicalSpace A) (τB : TopologicalSpace B)
    (haddB : @ContinuousAdd B τB _) (hφ : @Continuous _ _ τA τB ⇑φ.hom) :
    @Continuous _ _ (chainsTermTopology A τA n) (chainsTermTopology B τB n)
      ⇑((groupHomology.chainsMap f φ).f n).hom := by
  classical
  let : TopologicalSpace A := τA
  let : TopologicalSpace B := τB
  let : ContinuousAdd B := haddB
  let : TopologicalSpace ((groupHomology.inhomogeneousChains A).X n) :=
    chainsTermTopology A τA n
  let : TopologicalSpace ((groupHomology.inhomogeneousChains B).X n) :=
    chainsTermTopology B τB n
  set eA : ((groupHomology.inhomogeneousChains A).X n) ≃+ ((Fin n → G') → A) :=
    Finsupp.addEquivFunOnFinite with hEA
  set eB : ((groupHomology.inhomogeneousChains B).X n) ≃+ ((Fin n → H') → B) :=
    Finsupp.addEquivFunOnFinite with hEB
  have hDomEval : ∀ g : Fin n → G',
      @Continuous _ _ (chainsTermTopology A τA n) τA
        (fun x : ((groupHomology.inhomogeneousChains A).X n) => x g) := by
    intro g
    have he : @Continuous _ _ (chainsTermTopology A τA n) Pi.topologicalSpace (⇑eA) :=
      continuous_induced_dom
    exact (continuous_apply g).comp he
  refine continuous_induced_rng.mpr (continuous_pi (fun t => ?_))
  have hcoord : (fun x : ((groupHomology.inhomogeneousChains A).X n) =>
        (eB (((groupHomology.chainsMap f φ).f n).hom x)) t)
      = fun x => ∑ g : Fin n → G',
          (((groupHomology.chainsMap f φ).f n).hom (Finsupp.single g (x g))) t := by
    funext x
    change (((groupHomology.chainsMap f φ).f n).hom x) t = _
    conv_lhs => rw [(Finsupp.univ_sum_single x).symm]
    rw [map_sum, Finsupp.finsetSum_apply]
  refine Continuous.congr ?_ (fun x => (congrFun hcoord x).symm)
  refine continuous_finsetSum Finset.univ (fun g _ => ?_)
  have hsingle : ∀ x : ((groupHomology.inhomogeneousChains A).X n),
      (((groupHomology.chainsMap f φ).f n).hom (Finsupp.single g (x g))) t
        = (Finsupp.single (f ∘ g) (φ.hom (x g))) t := by
    intro x
    rw [show (((groupHomology.chainsMap f φ).f n).hom (Finsupp.single g (x g)))
          = (groupHomology.chainsMap f φ).f n (Finsupp.single g (x g)) from rfl,
      groupHomology.chainsMap_f_single]
  refine Continuous.congr ?_ (fun x => (hsingle x).symm)
  simp only [Finsupp.single_apply]
  by_cases hgt : (f ∘ g) = t
  · simp only [ite_eq_left hgt]
    exact hφ.comp (hDomEval g)
  · simp only [ite_eq_right hgt]
    exact continuous_const

end TransitionTermTopology

section TransitionTermTopologyRealFactors

open CFT.Foundations

variable {A : Rep k G} (hlc : IsLevelCompact A) (F : FlexibleFamily A)
  {V U : OpenNormalSubgroup G} (h : V ≤ U)

/-- **Coefficient topology on the "down" subrepresentation `subrepUD`**
(`cf:flexibility`, transition maps continuous, `i ≤ -2`).  The third-isomorphism
coefficient iso `restrictedInfTransCoeffIso` identifies `subrepUD`'s coefficient
module with the flexibility coefficient module `A(U) = F.residualRep U` (it is
the identity on the underlying `A`-vectors, `restrictedInfTransCoeffLinearEquiv_coe`).
We give `subrepUD` the topology *induced* from `flexCoeffTopology` along that iso,
so the third-iso coefficient map is a homeomorphism.  This is the coefficient
topology threaded through the `subrepUD` Tate/chains terms by children (2)/(3)
of `class-formations-5-2-2-1-3-2-4-3` (via `tateNegTermTopology`). -/
-- blueprint.tex cf:flexibility (transition maps continuous, i ≤ -2)
@[reducible] noncomputable def subrepUDCoeffTopology :
    TopologicalSpace (subrepUD h (F.sub U) (F.sub_le_comap U)) :=
  TopologicalSpace.induced
    (⇑(restrictedInfTransCoeffIso h (F.sub U) (F.sub_le_comap U)).hom.hom)
    (flexCoeffTopology hlc F U)

/-- `subrepUD …` is a topological additive group for `subrepUDCoeffTopology`
(`cf:flexibility`): the topology is induced along the additive equivalence
`restrictedInfTransCoeffLinearEquiv` from the topological additive group
`flexCoeffTopology hlc F U` (`flexCoeffTopology_isTopologicalAddGroup`), so
`isTopologicalAddGroup_induced` applies. -/
-- blueprint.tex cf:flexibility (transition maps continuous, i ≤ -2)
theorem subrepUDCoeffTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup _ (subrepUDCoeffTopology hlc F h) _ := by
  let tSU : TopologicalSpace ↥(F.sub U) := flexCoeffTopology hlc F U
  have : @IsTopologicalAddGroup _ tSU _ := flexCoeffTopology_isTopologicalAddGroup hlc F U
  exact isTopologicalAddGroup_induced
    (restrictedInfTransCoeffLinearEquiv h (F.sub U)).toLinearMap.toAddMonoidHom

/-- `subrepUD …` has continuous addition for `subrepUDCoeffTopology`
(`cf:flexibility`): consequence of `subrepUDCoeffTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:flexibility (transition maps continuous, i ≤ -2)
theorem subrepUDCoeffTopology_continuousAdd :
    @ContinuousAdd _ (subrepUDCoeffTopology hlc F h) _ :=
  (subrepUDCoeffTopology_isTopologicalAddGroup hlc F h).toContinuousAdd

/-- **Continuity of the deflation coefficient morphism `φ.hom`** for the chosen
coefficient topologies (`cf:flexibility`, transition maps continuous, `i ≤ -2`).
With `φ = toCoinvariantsMkQ subrep_V Q ≫ (resFunctor (mk' Q)).map
(restrictedCoeffNormLE …)`, reducing through the two induced topologies
(`subrepUDCoeffTopology` along `restrictedInfTransCoeffLinearEquiv`, then
`flexCoeffTopology U` along `Subtype.val`) leaves the ambient claim
`ι_U ∘ restrictedInfTransCoeffLinearEquiv ∘ φ.hom = layerNormTransition h ∘ ι_V`,
which is `continuous_layerNormTransition` precomposed with `ι_V`
(`continuous_induced_dom`). -/
-- blueprint.tex cf:flexibility (transition maps continuous, i ≤ -2)
theorem restrictedDeflationCoeff_continuous :
    @Continuous _ _ (flexCoeffTopology hlc F V) (subrepUDCoeffTopology hlc F h)
      ⇑(Rep.toCoinvariantsMkQ
            (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) (F.sub V)
                (F.sub_le_comap V))
            (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup)
          ≫ (Rep.resFunctor
              (QuotientGroup.mk' (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup))).map
              (restrictedCoeffNormLE h (F.sub V) (F.sub U) (F.sub_le_comap V)
                (F.sub_le_comap U) (F.transition_le h))).hom := by
  let tAmbU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
      hlc.topology U.toOpenSubgroup
  let tAmbV : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) :=
      hlc.topology V.toOpenSubgroup
  let tCV : TopologicalSpace ↥(F.residualRep V) := flexCoeffTopology hlc F V
  let tSU : TopologicalSpace ↥(F.sub U) := flexCoeffTopology hlc F U
  -- reduce across the two induced topologies
  refine continuous_induced_rng.mpr ?_
  refine continuous_induced_rng.mpr ?_
  -- the ambient composite equals `layerNormTransition h ∘ Subtype.val`
  have hval : @Continuous _ _ (flexCoeffTopology hlc F V) tAmbV
      (Subtype.val : ↥(F.residualRep V) → (Rep.quotientToInvariants A V.toSubgroup)) :=
    continuous_induced_dom
  have hbase : @Continuous _ _ (flexCoeffTopology hlc F V) tAmbU
      (fun x : ↥(F.residualRep V) =>
        layerNormTransition (A := A) h (Subtype.val x)) :=
    (continuous_layerNormTransition hlc h).comp hval
  refine hbase.congr (fun x => ?_)
  -- pointwise: `layerNormTransition h (ι_V x) = ι_U (equiv (φ.hom x))`
  change layerNormTransition (A := A) h (Subtype.val x)
      = Subtype.val
          (restrictedInfTransCoeffLinearEquiv h (F.sub U)
            ((restrictedCoeffNormLE h (F.sub V) (F.sub U) (F.sub_le_comap V)
                (F.sub_le_comap U) (F.transition_le h)).hom (Coinvariants.mk _ x)))
  rw [restrictedInfTransCoeffLinearEquiv_coe]
  apply Subtype.ext
  -- underlying `A`-vectors: `infTransCoeffLinearEquiv` is the identity on `A`
  have e1 :
      ((CFT.Foundations.infTransCoeffLinearEquiv A V.toSubgroup U.toSubgroup (toSubgroup_le h)
          (((restrictedCoeffNormLE h (F.sub V) (F.sub U) (F.sub_le_comap V)
              (F.sub_le_comap U) (F.transition_le h)).hom (Coinvariants.mk _ x)).val)
          : Rep.quotientToInvariants A U.toSubgroup) : A)
        = (((((restrictedCoeffNormLE h (F.sub V) (F.sub U) (F.sub_le_comap V)
              (F.sub_le_comap U) (F.transition_le h)).hom (Coinvariants.mk _ x)).val
            : (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
                (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup)).V)
              : Rep.quotientToInvariants A V.toSubgroup) : A) :=
    rfl
  rw [e1, restrictedCoeffNormLE_coe, normEndo_quotOfQuot_coe]

/-- **Coefficient-continuity instantiation: the deflation chains-term factor is
continuous** (`cf:flexibility`, transition maps continuous, `i ≤ -2`).  Since
`restrictedDeflationChainsTerm … n` is definitionally `(chainsMap f φ).f n`, this
is the generic reduction `chainsTermTopology_continuous_chainsMap_f` applied with
the deflation `f`/`φ`, the target `ContinuousAdd`
(`subrepUDCoeffTopology_continuousAdd`), and the coefficient continuity
(`restrictedDeflationCoeff_continuous`). -/
-- blueprint.tex cf:flexibility (transition maps continuous, i ≤ -2)
theorem restrictedDeflationChainsTerm_continuous (n : ℕ) :
    @Continuous _ _
      (chainsTermTopology (F.residualRep V) (flexCoeffTopology hlc F V) n)
      (chainsTermTopology (subrepUD h (F.sub U) (F.sub_le_comap U))
        (subrepUDCoeffTopology hlc F h) n)
      ⇑(restrictedDeflationChainsTerm h (F.sub V) (F.sub U) (F.sub_le_comap V)
          (F.sub_le_comap U) (F.transition_le h) n).hom :=
  chainsTermTopology_continuous_chainsMap_f
    ((MonoidHom.id ((G ⧸ V.toSubgroup) ⧸
        CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup)).comp
      (QuotientGroup.mk' (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup)))
    (Rep.toCoinvariantsMkQ
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) (F.sub V)
            (F.sub_le_comap V))
        (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup)
      ≫ (Rep.resFunctor
          (QuotientGroup.mk' (CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup))).map
          (restrictedCoeffNormLE h (F.sub V) (F.sub U) (F.sub_le_comap V)
            (F.sub_le_comap U) (F.transition_le h))) n
    (flexCoeffTopology hlc F V) (subrepUDCoeffTopology hlc F h)
    (subrepUDCoeffTopology_continuousAdd hlc F h)
    (restrictedDeflationCoeff_continuous hlc F h)

/-- **The third-iso coefficient map is continuous** (`cf:flexibility`): by
definition of `subrepUDCoeffTopology` as the induced topology,
`continuous_induced_dom`. -/
-- blueprint.tex cf:flexibility (transition maps continuous, i ≤ -2)
theorem subrepUDCoeffTopology_continuous_coeffIso :
    @Continuous _ _ (subrepUDCoeffTopology hlc F h) (flexCoeffTopology hlc F U)
      ⇑(restrictedInfTransCoeffIso h (F.sub U) (F.sub_le_comap U)).hom.hom :=
  @continuous_induced_dom _ _ _ (flexCoeffTopology hlc F U)

-- Load-bearing (removal re-tested in port-classformations-l11-1): a `rw`/`simp` step here matches
-- only across the `tateComplex`/`ConnectData` carrier spellings with the type-level defeq check.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Continuity of the restricted third-iso Tate-term factor**
(`cf:flexibility`, transition maps continuous, `i ≤ -2`).  The final factor
`restrictedInfTransTateTerm … (Int.negSucc n)` of `flexTransitionLiftComp` is a
group-relabeling-plus-coefficient chain map: on a chain generator
`Finsupp.single x a` it sends `x` to `infTransEquiv ∘ x` and `a` to the
third-iso coefficient `restrictedInfTransCoeffIso.hom.hom a`
(`restrictedInfTransTateTerm_negSucc_single`).  It is continuous from the
`subrepUD` Tate-term topology (`tateNegTermTopology` with coefficient
`subrepUDCoeffTopology`) to the flexibility Tate-term topology
`flexTermTopology hlc F U (Int.negSucc n)`: on the `Pi`/`Finsupp` model each
target coordinate is a domain evaluation (reindexed along `infTransEquiv`)
composed with the coefficient iso (continuous by
`subrepUDCoeffTopology_continuous_coeffIso`), transported through
`Finsupp.addEquivFunOnFinite`. -/
-- blueprint.tex cf:flexibility (transition maps continuous, i ≤ -2)
-- Long proof (≈79 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly: the term map reindexes along
--   `quotientQuotientEquivQuotient` and applies the coefficient iso, and both endpoint
--   topologies must be rewritten as induced-from-`Pi` (`hDomEq`, `hCodEq`) before coordinatewise
--   continuity applies.
-- * General lemma to extract, or a construction to fix?  The coordinatewise reindex step is the
--   pattern of `chainsTermTopology_continuous_chainsMap_f`; extracting a common "reindex +
--   coefficient map is continuous on finitely supported cochains" lemma would shorten both, but
--   their carriers differ (Tate term vs chains) and the gain is a few lines each.
-- * Strategy suboptimal or circular?  Neither.
theorem flexTermTopology_continuous_restrictedInfTransTateTerm (n : ℕ) :
    @Continuous _ _
      (tateNegTermTopology (subrepUD h (F.sub U) (F.sub_le_comap U))
        (subrepUDCoeffTopology hlc F h) n)
      (flexTermTopology hlc F U (Int.negSucc n))
      ⇑(restrictedInfTransTateTerm h (F.sub U) (F.sub_le_comap U)
          (Int.negSucc n)).hom := by
  set e := QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
    (toSubgroup_le h) with he
  set φ : (subrepUD h (F.sub U) (F.sub_le_comap U)) → (F.residualRep U) :=
    ⇑(restrictedInfTransCoeffIso h (F.sub U) (F.sub_le_comap U)).hom.hom with hφ
  let tSub : TopologicalSpace (subrepUD h (F.sub U) (F.sub_le_comap U)) :=
    subrepUDCoeffTopology hlc F h
  let tRes : TopologicalSpace (F.residualRep U) := flexCoeffTopology hlc F U
  -- endpoint Tate-term topologies as `induced (addEquivFunOnFinite) Pi`
  set eD := (Finsupp.addEquivFunOnFinite :
      ((Fin n → ((G ⧸ V.toSubgroup) ⧸ CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup)) →₀
        (subrepUD h (F.sub U) (F.sub_le_comap U))) ≃+
      ((Fin n → ((G ⧸ V.toSubgroup) ⧸ CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup)) →
        (subrepUD h (F.sub U) (F.sub_le_comap U)))) with hEDdef
  set eC := (Finsupp.addEquivFunOnFinite :
      ((Fin n → (G ⧸ U.toSubgroup)) →₀ (F.residualRep U)) ≃+
        ((Fin n → (G ⧸ U.toSubgroup)) → (F.residualRep U))) with hECdef
  have hDomEq : tateNegTermTopology (subrepUD h (F.sub U) (F.sub_le_comap U))
        (subrepUDCoeffTopology hlc F h) n
      = TopologicalSpace.induced eD Pi.topologicalSpace := rfl
  have hCodEq : flexTermTopology hlc F U (Int.negSucc n)
      = TopologicalSpace.induced eC Pi.topologicalSpace := rfl
  -- domain evaluation at a fixed index is continuous
  let tDom : TopologicalSpace ((tateComplex (subrepUD h (F.sub U) (F.sub_le_comap U))).X
      (Int.negSucc n)) :=
    tateNegTermTopology (subrepUD h (F.sub U) (F.sub_le_comap U))
      (subrepUDCoeffTopology hlc F h) n
  have hDomEval : ∀ g : Fin n → ((G ⧸ V.toSubgroup) ⧸
        CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup),
      @Continuous _ _ tDom tSub
        (fun x : (Fin n → ((G ⧸ V.toSubgroup) ⧸
            CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup)) →₀
            (subrepUD h (F.sub U) (F.sub_le_comap U)) => x g) := by
    intro g
    exact (continuous_apply g).comp
      (@continuous_induced_dom _ _ (⇑eD) Pi.topologicalSpace)
  -- `L`: the factor's underlying linear map, viewed on the `Finsupp` carriers
  -- (defeq to the Tate-term carriers), so `Finsupp` lemmas apply directly.
  let L : ((Fin n → ((G ⧸ V.toSubgroup) ⧸
        CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup)) →₀
        (subrepUD h (F.sub U) (F.sub_le_comap U))) →ₗ[k]
      ((Fin n → (G ⧸ U.toSubgroup)) →₀ (F.residualRep U)) :=
    (restrictedInfTransTateTerm h (F.sub U) (F.sub_le_comap U) (Int.negSucc n)).hom
  have hLsingle : ∀ (y : Fin n → ((G ⧸ V.toSubgroup) ⧸
        CFT.Foundations.quotOfQuot V.toSubgroup U.toSubgroup))
      (a : (subrepUD h (F.sub U) (F.sub_le_comap U))),
      L (Finsupp.single y a) = Finsupp.single (fun i => e (y i)) (φ a) :=
    fun y a => restrictedInfTransTateTerm_negSucc_single h (F.sub U) (F.sub_le_comap U) n y a
  rw [hCodEq]
  refine continuous_induced_rng.mpr (continuous_pi (fun t => ?_))
  simp only [Function.comp_apply]
  -- each target coordinate `t` is `φ ∘ (eval at the reindexed point `e.symm ∘ t`)`
  have hcoord : (fun x : (Fin n → ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)) →₀
          (subrepUD h (F.sub U) (F.sub_le_comap U)) =>
        (eC (⇑(restrictedInfTransTateTerm h (F.sub U) (F.sub_le_comap U)
          (Int.negSucc n)).hom x)) t)
      = fun x => φ (x (fun i => e.symm (t i))) := by
    funext x
    change (eC (L x)) t = φ (x (fun i => e.symm (t i)))
    -- `eC f s = f s` definitionally (`addEquivFunOnFinite` is the `Finsupp` coe)
    have hEC : ∀ (f : (Fin n → (G ⧸ U.toSubgroup)) →₀ (F.residualRep U))
        (s : Fin n → (G ⧸ U.toSubgroup)), eC f s = f s := fun _ _ => rfl
    conv_lhs => rw [← Finsupp.univ_sum_single x, map_sum, map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single (fun i => e.symm (t i))]
    · have hpos : (fun i => e (e.symm (t i))) = t := by
        funext i; simp only [MulEquiv.apply_symm_apply]
      rw [hLsingle, hEC, hpos, Finsupp.single_eq_same]
    · intro y _ hy
      rw [hLsingle, hEC]
      apply Finsupp.single_eq_of_ne
      intro hcontr
      apply hy
      funext i
      have hi : t i = e (y i) := congrFun hcontr i
      rw [hi, MulEquiv.symm_apply_apply]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  refine Continuous.congr ?_ (fun x => (congrFun hcoord x).symm)
  exact (subrepUDCoeffTopology_continuous_coeffIso hlc F h).comp
    (hDomEval (fun i => e.symm (t i)))

/-- **Continuity of the term-level flexibility transition lift** (`cf:flexibility`,
`i ≤ -1`).  The explicit term-level lift `flexTransitionLift` of the transition is
the six-factor `ModuleCat` composite `flexTransitionLiftComp` (at `i = Int.negSucc n`);
its underlying function is, by `ModuleCat.hom_comp`, the composition of the six
factors' underlying functions.  Continuity assembles from the four structural
reindexing factors (child (1), threading the intermediate term topologies
`tateNegRestrictionTopology`), the deflation chains factor
(`restrictedDeflationChainsTerm_continuous`, child (2)) and the third-iso Tate
factor (`flexTermTopology_continuous_restrictedInfTransTateTerm`, child (3)).
This is the `hcont` hypothesis of `flexLayer_continuous_transition_of_lift`. -/
-- blueprint.tex cf:flexibility (transition maps continuous, i ≤ -2)
lemma flexTransitionLift_continuous (i : ℤ) (hi : i ≤ -1) :
    @Continuous _ _ (flexTermTopology hlc F V i) (flexTermTopology hlc F U i)
      ⇑(flexTransitionLift F h i hi) := by
  -- write `i = Int.negSucc n`, where `flexTransitionLift` is the six-factor composite
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = Int.negSucc n := ⟨(-i - 1).toNat, by omega⟩
  -- unfold the internal degree cast: `flexTransitionLift = flexTransitionLiftComp.hom`
  have hfun : ⇑(flexTransitionLift F h (Int.negSucc n) hi)
      = ⇑(flexTransitionLiftComp F h n).hom := by
    rw [flexTransitionLift_eq F h n hi]; rfl
  rw [hfun]
  -- register the seven term topologies (endpoints + the five intermediate carriers)
  -- so instance synthesis in the composition below can locate them
  let := flexTermTopology hlc F V (Int.negSucc n)
  let := flexTermTopology hlc F U (Int.negSucc n)
  let := tateNegRestrictionTopology (F.residualRep V) n
    (flexTermTopology hlc F V (Int.negSucc n))
  let := chainsTermTopology (F.residualRep V) (flexCoeffTopology hlc F V) n
  let := chainsTermTopology (subrepUD h (F.sub U) (F.sub_le_comap U))
    (subrepUDCoeffTopology hlc F h) n
  let := tateNegRestrictionTopology (subrepUD h (F.sub U) (F.sub_le_comap U)) n
    (tateNegTermTopology (subrepUD h (F.sub U) (F.sub_le_comap U))
      (subrepUDCoeffTopology hlc F h) n)
  let := tateNegTermTopology (subrepUD h (F.sub U) (F.sub_le_comap U))
    (subrepUDCoeffTopology hlc F h) n
  -- per-factor continuities threading the intermediate term topologies of child (1)
  have f1 := tateNegRestrictionTopology_continuous_reindex_inv (F.residualRep V) n
    (flexTermTopology hlc F V (Int.negSucc n))
  have f2 := tateNegRestrictionTopology_continuous_tateNegTermHom (F.residualRep V) n
    (flexTermTopology hlc F V (Int.negSucc n))
  have f3 := restrictedDeflationChainsTerm_continuous hlc F h n
  have f4 := tateNegRestrictionTopology_continuous_tateNegTermInv
    (subrepUD h (F.sub U) (F.sub_le_comap U)) n
    (tateNegTermTopology (subrepUD h (F.sub U) (F.sub_le_comap U))
      (subrepUDCoeffTopology hlc F h) n)
  have f5 := tateNegRestrictionTopology_continuous_reindex_hom
    (subrepUD h (F.sub U) (F.sub_le_comap U)) n
    (tateNegTermTopology (subrepUD h (F.sub U) (F.sub_le_comap U))
      (subrepUDCoeffTopology hlc F h) n)
  have f6 := flexTermTopology_continuous_restrictedInfTransTateTerm hlc F h n
  -- `ModuleCat.hom_comp` turns the composite's underlying function into the
  -- composition of the six factors' underlying functions
  simp only [flexTransitionLiftComp, ModuleCat.hom_comp, LinearMap.coe_comp]
  exact f6.comp (f5.comp (f4.comp (f3.comp (f2.comp f1))))

/-- **Continuity of the flexibility modified-deflation transition map**
(`cf:flexibility`, blueprint.tex ~7358–7395), for `i ≤ -2`.  For `V ≤ U` open
normal, the modified-deflation transition
`F.transition h i hi : Θⁱ(G/V, A(V)) ⟶ Θⁱ(G/U, A(U))` is continuous for the
compact-Hausdorff `flexLayerTopology` on source and target. -/
-- blueprint.tex cf:flexibility (transition maps continuous, i ≤ -2)
theorem flexLayer_continuous_transition (i : ℤ) (hi : i ≤ -1) (hi2 : i ≤ -2) :
    @Continuous _ _ (flexLayerTopology hlc F V i) (flexLayerTopology hlc F U i)
      ⇑(F.transition h i hi).hom :=
  flexLayer_continuous_transition_of_lift hlc F h i hi
    (flexTransitionLift F h i hi)
    (flexTransitionLift_continuous hlc F h i hi)
    (flexTransitionLift_cycles F h i hi)
    (flexTransitionLift_desc F h i hi hi2)

-- Load-bearing (removal re-tested in port-classformations-l11-1): a `rw`/`simp` step here matches
-- only across the `tateComplex`/`ConnectData` carrier spellings with the type-level defeq check.
set_option backward.isDefEq.respectTransparency.types false in
/-- **The concrete `Zⁱ/Bⁱ` description of `ShortComplex.homologyMap`** for a
morphism `γ` of module short complexes.  Local copy of the private helper
`moduleCatHomologyIso_hom_homologyMap_mkQ'`
(`CFT/ClassFormations/RestrictedDeflationNeg.lean` / `PresentationBridgeNegOne.lean`),
re-derived here because those files' copies are `private`.  It states that
transporting a cocycle class `mk z` back through `moduleCatHomologyIso.inv`,
applying `homologyMap γ`, and re-identifying via `moduleCatHomologyIso.hom`
yields the class of `γ.τ₂` on cocycles. -/
-- blueprint.tex profinite-cohom:homology-rk (concrete Zⁱ/Bⁱ description of homologyMap)
private lemma flexModuleCatHomologyIso_hom_homologyMap_mkQ'
    {S S' : ShortComplex (ModuleCat k)} [S.HasHomology] [S'.HasHomology]
    (γ : S ⟶ S') (z : LinearMap.ker S.g.hom)
    (hz : γ.τ₂.hom z.val ∈ LinearMap.ker S'.g.hom) :
    S'.moduleCatHomologyIso.hom.hom
        ((ShortComplex.homologyMap γ).hom
          (S.moduleCatHomologyIso.inv.hom (S.moduleCatLeftHomologyData.π.hom z)))
      = S'.moduleCatLeftHomologyData.π.hom
          (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom) := by
  have hcyceq : (ShortComplex.cyclesMap γ).hom (S.moduleCatCyclesIso.inv.hom z)
      = S'.moduleCatCyclesIso.inv.hom (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom) := by
    apply (ModuleCat.mono_iff_injective S'.iCycles).1 inferInstance
    rw [← ModuleCat.comp_apply, ShortComplex.cyclesMap_i, ModuleCat.comp_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
    rfl
  have hBrel : S.moduleCatHomologyIso.inv.hom (S.moduleCatLeftHomologyData.π.hom z)
      = S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom z) := by
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
      ShortComplex.moduleCatCyclesIso_inv_π]
  have hnat : (ShortComplex.homologyMap γ).hom
        (S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom z))
      = S'.homologyπ.hom ((ShortComplex.cyclesMap γ).hom (S.moduleCatCyclesIso.inv.hom z)) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ShortComplex.homologyπ_naturality,
      ModuleCat.hom_comp, LinearMap.comp_apply]
  have hDrel : S'.homologyπ.hom
        (S'.moduleCatCyclesIso.inv.hom (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom))
      = S'.moduleCatHomologyIso.inv.hom
          (S'.moduleCatLeftHomologyData.π.hom
            (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom)) := by
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
      ShortComplex.moduleCatCyclesIso_inv_π]
  rw [hBrel, hnat, hcyceq, hDrel, ← ModuleCat.comp_apply, Iso.inv_hom_id,
    ModuleCat.id_apply]

-- Load-bearing (removal re-tested in port-classformations-l11-1): a `rw`/`simp` step here matches
-- only across the `tateComplex`/`ConnectData` carrier spellings with the type-level defeq check.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Abstract single-complex presentation bridge** for one representation `M` of a
*finite* group `H` (general commutative ring `k`).  Flexibility-layer analogue of
the duality `presentationBridgeAux` (`CFT/Duality/PresentationBridgeNegOne.lean`).
For a norm-kernel representative `c : ↥(normKer M)` and a degree-`(-1)` cocycle
`z` whose underlying vector is `chainsIso₀`-transposed to `c` (`hcz`), the class of
`c` pushed through `modifiedHomologyZeroIsoTateNegOne M` and `moduleCatHomologyIso`
equals the class `mk z`.  The bridge morphism `γ = tateComplexScNegOneIso.inv ≫
isoSc'.inv` folds the two `homologyMap` factors of
`modifiedHomologyZeroIsoTateNegOne` into `homologyMap γ`, after which the helper
reads off the result on cocycle representatives (`γ.τ₂` is the identity on the
shared middle term). -/
-- blueprint.tex profinite-cohom:homology-rk (single-complex presentation bridge, general M)
-- Long proof (≈50 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: it chases one class through
--   `modifiedHomologyZeroIsoNormShortComplexH`, the bridge morphism `γ` and
--   `tateComplexScNegOneIso`, one `have` per square.
-- * General lemma to extract, or a construction to fix?  It is itself the extracted auxiliary of
--   `flexPresentationBridgeNegOne`.
-- * Strategy suboptimal or circular?  Neither.
private theorem flexPresentationBridgeAux
    {H : Type u} [Group H] [Finite H] (M : Rep k H)
    (c : ↥(ProfiniteCohomology.normKer M))
    (z : ↥(LinearMap.ker ((tateComplex M).sc (-1)).g.hom))
    (hcz : (tateComplexScNegOneIso M).hom.τ₂.hom z.val = c.val) :
    ((tateComplex M).sc (-1)).moduleCatHomologyIso.hom.hom
        ((modifiedHomologyZeroIsoTateNegOne M).hom.hom
          (@Submodule.Quotient.mk k _ _ _ (ProfiniteCohomology.normKer M).module _ c))
      = ((tateComplex M).sc (-1)).moduleCatLeftHomologyData.π.hom z := by
  have hprev : (ComplexShape.up ℤ).prev (-1) = -2 := by simp
  have hnext : (ComplexShape.up ℤ).next (-1) = 0 := by simp
  -- `c` lies in the kernel of the norm map `= (normShortComplex M).g`.
  have hc : c.val ∈ LinearMap.ker (normShortComplex M).g.hom := c.property
  -- The bridge morphism `γ : normShortComplex M ⟶ (tateComplex M).sc (-1)`.
  set γ : normShortComplex M ⟶ (tateComplex M).sc (-1) :=
      (tateComplexScNegOneIso M).inv ≫
        ((tateComplex M).isoSc' (-2) (-1) 0 hprev hnext).inv with hγ
  -- `chainsIso₀ = tateComplexScNegOneIso.τ₂` carries `c` back to `z` (from `hcz`).
  have hid : (tateComplexScNegOneIso M).hom.τ₂ ≫ (tateComplexScNegOneIso M).inv.τ₂
      = 𝟙 _ := by
    rw [← ShortComplex.comp_τ₂, (tateComplexScNegOneIso M).hom_inv_id,
      ShortComplex.id_τ₂]
  have hchain : (tateComplexScNegOneIso M).inv.τ₂.hom c.val = z.val := by
    rw [← hcz, ← ModuleCat.comp_apply, hid, ModuleCat.id_apply]
  -- The index-bridge iso is the identity on the shared middle term, so `γ.τ₂ c = z`.
  have hτ : γ.τ₂.hom c.val = z.val := by
    rw [hγ, ShortComplex.comp_τ₂, ModuleCat.comp_apply, hchain]
    rfl
  -- `γ.τ₂ c` is a cocycle (it equals `z.val`).
  have hz : γ.τ₂.hom c.val ∈ LinearMap.ker ((tateComplex M).sc (-1)).g.hom := by
    rw [hτ]; exact z.property
  -- The class of `c` through `modifiedHomologyZeroIsoNormShortComplexH` is `π ⟨c, hc⟩`.
  have hstep1 :
      (modifiedHomologyZeroIsoNormShortComplexH M).hom.hom
          (@Submodule.Quotient.mk k _ _ _ (ProfiniteCohomology.normKer M).module _ c)
      = (normShortComplex M).moduleCatLeftHomologyData.π.hom
          (⟨c.val, hc⟩ : LinearMap.ker (normShortComplex M).g.hom) := rfl
  -- Unfold the modified-homology iso into a single `homologyMap γ` on the
  -- representative, absorbing both `homologyMap` factors by functoriality.
  have key :
      (modifiedHomologyZeroIsoTateNegOne M).hom.hom
          (@Submodule.Quotient.mk k _ _ _ (ProfiniteCohomology.normKer M).module _ c)
      = (ShortComplex.homologyMap γ).hom
          ((normShortComplex M).moduleCatHomologyIso.inv.hom
            ((normShortComplex M).moduleCatLeftHomologyData.π.hom
              (⟨c.val, hc⟩ : LinearMap.ker (normShortComplex M).g.hom))) := by
    simp only [modifiedHomologyZeroIsoTateNegOne, Iso.trans_hom, Iso.symm_hom,
      ModuleCat.comp_apply, ShortComplex.homologyMapIso_inv,
      HomologicalComplex.homologyIsoSc']
    rw [hstep1, hγ, ShortComplex.homologyMap_comp, ModuleCat.comp_apply]
    -- The remaining difference is only in the (irrelevant) `prev/next` proof terms
    -- carried by `isoSc'`.
    rfl
  rw [key,
    flexModuleCatHomologyIso_hom_homologyMap_mkQ' γ
      (⟨c.val, hc⟩ : LinearMap.ker (normShortComplex M).g.hom) hz]
  -- Both sides are `π` of the same cocycle (`γ.τ₂ c = z`).
  congr 1
  exact Subtype.ext hτ

/-- **Single-complex presentation bridge at `i = -1`** (`cf:flexibility`).
For one layer `X`, on `M = F.residualRep X`, a norm-kernel representative
`c : ↥(normKer M)` and a concrete degree-`(-1)` cocycle `z` whose `chainsIso₀`
transpose is `c` (`hcz`), the class of `c` in the modified-homology model
`modifiedHomologyZero M`, pushed through `modifiedHomologyZeroIsoTateNegOne M` and
then `flexLayerHomologyEquiv F X (-1)`, equals the class of `z` in the concrete
`Z⁻¹/B⁻¹` quotient `flexLayerQuot F X (-1)`.  This is the flexibility-layer
analogue of the duality bridge `presentationBridgeAux`
(`CFT/Duality/PresentationBridgeNegOne.lean`); it contains **no** deflation /
transition content — purely the two-model presentation identification for a single
complex, discharged via `flexPresentationBridgeAux`. -/
-- blueprint.tex cf:flexibility (single-complex presentation bridge, i = -1)
lemma flexPresentationBridgeNegOne (X : OpenNormalSubgroup G)
    (c : ↥(ProfiniteCohomology.normKer (F.residualRep X)))
    (z : ↥(flexLayerCycles F X (-1)))
    (hcz : (tateComplexScNegOneIso (F.residualRep X)).hom.τ₂.hom z.val = c.val) :
    flexLayerHomologyEquiv F X (-1)
        ((modifiedHomologyZeroIsoTateNegOne (F.residualRep X)).hom.hom
          (Submodule.Quotient.mk c))
      = Submodule.Quotient.mk z :=
  -- `flexLayerHomologyEquiv F X (-1) e` unfolds (defeq) to
  -- `((tateComplex (F.residualRep X)).sc (-1)).moduleCatHomologyIso.hom.hom e`, and
  -- `moduleCatLeftHomologyData.π.hom z` is defeq to `Submodule.Quotient.mk z`, so the
  -- abstract bridge applies directly for `M = F.residualRep X`.
  flexPresentationBridgeAux (F.residualRep X) c z hcz

-- Load-bearing (removal re-tested in port-classformations-l11-1): a `rw`/`simp` step here matches
-- only across the `tateComplex`/`ConnectData` carrier spellings with the type-level defeq check.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Coefficient identity for the term-level lift at `i = -1`** (`cf:flexibility`).
The underlying norm-kernel value of the six-factor term composite
`flexTransitionLift F h (-1) hi` transports, across the degree-`(-1)`
presentation `tateComplexScNegOneIso`, to the restricted coefficient norm
`restrictedCoeffNormKer` (`= N_{U/V}` on norm kernels).  Concretely, for a cocycle
`z` with `chainsIso₀`-transpose `c`, the `chainsIso₀`-transpose of
`flexTransitionLift z.val` on the `U` layer equals `restrictedCoeffNormKer … c`.
This is the genuine cochain/norm content isolating `flexTransitionLift` from the
homology-model plumbing.  Deferred proof (task `-2`). -/
-- blueprint.tex cf:flexibility (term-level lift coefficient identity, i = -1)
-- Long proof (≈95 lines, 85 without comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly: at chain degree `0` the lift is `ψ` followed by the final
--   Tate term, and the proof evaluates both on `chainsIso₀` (Helpers A and B), each by unfolding
--   one factor to the coefficient map on the empty tuple.
-- * General lemma to extract, or a construction to fix?  Extracted: the two general
--   degree-`0` facts about `groupHomology.chainsIso₀` (formerly the inline `hsingle_inv` /
--   `hsingleU`) are now `chainsIso₀_inv_hom_apply` / `chainsIso₀_hom_hom_single`, stated for any
--   `M : Rep k H` (Mathlib has neither).  Helpers A and B stay inline: their statements name this
--   goal's `ψ`, `subrepUD` and `restrictedInfTransTateTerm` and each is used once; the remaining
--   cause is the four-factor definition of `flexTransitionLift` (see
--   `flexTransitionLift_cycles_le_two`).
-- * Strategy suboptimal or circular?  Not circular.
lemma flexTransitionLift_negOne_chainsIso₀ (hi : (-1 : ℤ) ≤ -1)
    (z : ↥(flexLayerCycles F V (-1)))
    (c : ↥(ProfiniteCohomology.normKer (F.residualRep V)))
    (hc : (tateComplexScNegOneIso (F.residualRep V)).hom.τ₂.hom z.val = c.val) :
    (tateComplexScNegOneIso (F.residualRep U)).hom.τ₂.hom
        (flexTransitionLift F h (-1) hi z.val)
      = (restrictedCoeffNormKer h (F.sub V) (F.sub U) (F.sub_le_comap V)
          (F.sub_le_comap U) (F.transition_le h) c).val := by
  -- Identify `tateComplexScNegOneIso.hom.τ₂ = chainsIso₀` on both layers.
  have hτV : (tateComplexScNegOneIso (F.residualRep V)).hom.τ₂
      = (groupHomology.chainsIso₀ (F.residualRep V)).hom := by simp [tateComplexScNegOneIso]
  rw [hτV] at hc
  change (groupHomology.chainsIso₀ (F.residualRep U)).hom.hom
      (flexTransitionLift F h (-1) hi z.val)
    = (restrictedCoeffNormKer h (F.sub V) (F.sub U) (F.sub_le_comap V)
        (F.sub_le_comap U) (F.transition_le h) c).val
  -- Factor the lift at `i = -1 = negSucc 0` as `ψ` followed by the final Tate
  -- chain-iso term (`flexTransitionLiftComp_eq_psi`), through the cast-free
  -- unfolding `flexTransitionLift_eq`.
  have hval : flexTransitionLift F h (-1) hi z.val
      = (restrictedInfTransTateTerm h (F.sub U) (F.sub_le_comap U) (Int.negSucc 0)).hom
          ((flexTransitionLiftPsi F h 0).hom z.val) := by
    have he : flexTransitionLift F h (-1) hi z.val = flexTransitionLiftAux F h 0 z.val :=
      LinearMap.congr_fun (flexTransitionLift_eq F h 0 hi) z.val
    rw [he]
    change (flexTransitionLiftComp F h 0).hom z.val = _
    rw [flexTransitionLiftComp_eq_psi]
    rfl
  rw [hval]
  -- Helper A: on `chainsIso₀`, `ψ` (definitionally `restrictedDeflationChainsTerm 0`
  -- after the seam casts collapse) acts as the restricted degree-`0` coefficient norm.
  have hA : (groupHomology.chainsIso₀ (subrepUD h (F.sub U) (F.sub_le_comap U))).hom.hom
        ((flexTransitionLiftPsi F h 0).hom z.val)
      = restrictedCoeffNormLEVal h (F.sub V) (F.sub U) (F.sub_le_comap V)
          (F.sub_le_comap U) (F.transition_le h) c.val := by
    have hpsi_dc : (flexTransitionLiftPsi F h 0).hom z.val
        = (restrictedDeflationChainsTerm h (F.sub V) (F.sub U) (F.sub_le_comap V)
            (F.sub_le_comap U) (F.transition_le h) 0).hom z.val := by
      simp only [flexTransitionLiftPsi, tateNegTermHom, tateNegTermInv,
        HomologicalComplex.restrictionXIso, CochainComplex.ConnectData.restrictionLEIso,
        ModuleCat.comp_apply]
      rfl
    rw [hpsi_dc]
    unfold restrictedDeflationChainsTerm
    rw [groupHomology.chainsMap_f_0_comp_chainsIso₀_apply]
    exact congrArg _ hc
  -- Helper B: on `chainsIso₀` (chain degree `0`, empty tuple) the third-iso term
  -- `restrictedInfTransTateTerm (negSucc 0)` acts as the coefficient iso
  -- `restrictedInfTransCoeffIso.hom` (its group relabel is trivial on `Fin 0`).
  have hB : (groupHomology.chainsIso₀ (F.residualRep U)).hom.hom
        ((restrictedInfTransTateTerm h (F.sub U) (F.sub_le_comap U) (Int.negSucc 0)).hom
          ((flexTransitionLiftPsi F h 0).hom z.val))
      = (restrictedInfTransCoeffIso h (F.sub U) (F.sub_le_comap U)).hom.hom
          ((groupHomology.chainsIso₀ (subrepUD h (F.sub U) (F.sub_le_comap U))).hom.hom
            ((flexTransitionLiftPsi F h 0).hom z.val)) := by
    set y := (flexTransitionLiftPsi F h 0).hom z.val with hy_def
    set a := (groupHomology.chainsIso₀ (subrepUD h (F.sub U) (F.sub_le_comap U))).hom.hom y
      with ha
    have hy : y = Finsupp.single
        (default : Fin 0 → ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)) a := by
      have hinv : (groupHomology.chainsIso₀ (subrepUD h (F.sub U) (F.sub_le_comap U))).inv.hom a
          = y := by
        rw [ha, ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
      rw [← hinv, chainsIso₀_inv_hom_apply]
      exact congrArg (fun p => Finsupp.single p a) (Subsingleton.elim _ _)
    have hstep : (restrictedInfTransTateTerm h (F.sub U) (F.sub_le_comap U)
          (Int.negSucc 0)).hom (Finsupp.single
            (default : Fin 0 → ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)) a)
        = Finsupp.single
            (fun i => QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                (toSubgroup_le h)
              ((default : Fin 0 → ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)) i))
            ((restrictedInfTransCoeffIso h (F.sub U) (F.sub_le_comap U)).hom.hom a) :=
      restrictedInfTransTateTerm_negSucc_single h (F.sub U) (F.sub_le_comap U) 0 default a
    rw [hy, hstep]
    exact chainsIso₀_hom_hom_single _ _ _
  rw [hB, hA]
  -- Both sides reduce to `layerNormTransition h` on underlying `A`-vectors.
  have hitc : ∀ y : (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup)).V,
      ((infTransCoeffLinearEquiv A V.toSubgroup U.toSubgroup (toSubgroup_le h) y
          : (Rep.quotientToInvariants A U.toSubgroup).V) : A)
        = ((y : (Rep.quotientToInvariants A V.toSubgroup).V) : A) := fun _ => rfl
  apply Subtype.ext
  rw [restrictedCoeffNormKer_coe, restrictedNormTransition_coe,
    show (restrictedInfTransCoeffIso h (F.sub U) (F.sub_le_comap U)).hom.hom
          (restrictedCoeffNormLEVal h (F.sub V) (F.sub U) (F.sub_le_comap V)
            (F.sub_le_comap U) (F.transition_le h) c.val)
        = restrictedInfTransCoeffLinearEquiv h (F.sub U)
            (restrictedCoeffNormLEVal h (F.sub V) (F.sub U) (F.sub_le_comap V)
              (F.sub_le_comap U) (F.transition_le h) c.val) from rfl,
    restrictedInfTransCoeffLinearEquiv_coe]
  apply Subtype.ext
  rw [hitc, restrictedCoeffNormLEVal_coe]
  exact normEndo_quotOfQuot_coe h _

-- Load-bearing (removal re-tested in port-classformations-l11-1): a `rw`/`simp` step here matches
-- only across the `tateComplex`/`ConnectData` carrier spellings with the type-level defeq check.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Descent identity pinning `flexTransitionLift` to `F.transition` at the norm
boundary `i = -1`** (`cf:flexibility`).  Norm-boundary analogue of
`flexTransitionLift_desc` (`i ≤ -2`): on the `Z⁻¹/B⁻¹` homology model, the
cocycle map induced by `flexTransitionLift` descends to the conjugate of the
degree-`(-1)` modified-deflation transition `F.transition h (-1) hi` (which
unfolds to `restrictedDeflationTateNegOne`, the norm-map presentation
`modifiedHomologyZeroIsoTateNegOne` + `restrictedCoeffNormKer`, see
`RestrictedDeflation.lean:247`) by the two `flexLayerHomologyEquiv` model
equivalences.  This is exactly the `hdesc` hypothesis of
`flexLayer_continuous_transition_of_lift` at `i = -1`, the only remaining
obligation feeding `flexLayer_continuous_transition_negOne` — the assembly
(cocycle preservation `flexTransitionLift_cycles`, term continuity
`flexTransitionLift_continuous`, and the quotient/subspace descent plumbing
`flexLayer_continuous_transition_of_lift`) is already machine-checked.

Unlike the `i ≤ -2` case, the transition here is `restrictedDeflationTateNegOne`
(the `dif_pos` clause of `restrictedDeflationTransition`), whose homology
factorization goes through the norm-kernel `Submodule.mapQ` rather than the
deflation-shift factors — a genuinely different argument, isolated in its own
proof task. -/
-- blueprint.tex cf:flexibility (term-level lift descends to F.transition, i = -1)
-- Long proof (≈76 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: the degree-`(-1)` descent runs through the norm-kernel
--   presentation on both layers (`flexPresentationBridgeNegOne` at `V` and at `U`) and the
--   conjugation description of `restrictedDeflationTateNegOne`.
-- * General lemma to extract, or a construction to fix?  The bridge and the chain-level identity
--   are already extracted (`flexPresentationBridgeNegOne`, `flexTransitionLift_negOne_chainsIso₀`).
-- * Strategy suboptimal or circular?  Neither.
lemma flexTransitionLift_desc_neg_one (i : ℤ) (hi : i ≤ -1) (hne : i = -1)
    (z : ↥(flexLayerCycles F V i)) :
    flexLayerHomologyEquiv F U i
        ((F.transition h i hi).hom
          ((flexLayerHomologyEquiv F V i).symm (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk
          (⟨flexTransitionLift F h i hi z.val,
              flexTransitionLift_cycles F h i hi z.val z.property⟩ :
            ↥(flexLayerCycles F U i)) := by
  subst hne
  -- The seam differential `d (-1) 0 = tateNorm`; extract that `z` is a
  -- `tateNorm`-cocycle and package its `chainsIso₀`-transpose as `cV ∈ normKer`.
  have hnext : (ComplexShape.up ℤ).next (-1) = 0 := ComplexShape.next_eq' _ (by simp)
  have hzN : (Rep.tateNorm (F.residualRep V)).hom z.val = 0 := by
    have hk := LinearMap.mem_ker.mp z.property
    change ((tateComplex (F.residualRep V)).d (-1) ((ComplexShape.up ℤ).next (-1))).hom z.val = 0
      at hk
    rw [hnext, tateComplex_d_neg_one] at hk
    exact hk
  have hmem : (groupHomology.chainsIso₀ (F.residualRep V)).hom.hom z.val
      ∈ ProfiniteCohomology.normKer (F.residualRep V) := by
    have h2 : (groupCohomology.cochainsIso₀ (F.residualRep V)).hom.hom
          ((Rep.tateNorm (F.residualRep V)).hom z.val)
        = (Representation.norm (F.residualRep V).ρ)
            ((groupHomology.chainsIso₀ (F.residualRep V)).hom.hom z.val) := by
      rw [← ModuleCat.comp_apply, CFT.Foundations.tateNorm_cochains (F.residualRep V),
        ModuleCat.comp_apply]
      rfl
    rw [hzN, map_zero] at h2
    exact LinearMap.mem_ker.mpr h2.symm
  set cV : ↥(ProfiniteCohomology.normKer (F.residualRep V)) :=
    ⟨(groupHomology.chainsIso₀ (F.residualRep V)).hom.hom z.val, hmem⟩ with hcVdef
  have hczV : (tateComplexScNegOneIso (F.residualRep V)).hom.τ₂.hom z.val = cV.val := rfl
  -- Presentation bridge at `V`, inverted to describe `eV.symm (mk z)`.
  have hbridgeV := flexPresentationBridgeNegOne F V cV z hczV
  have hEVinv : (flexLayerHomologyEquiv F V (-1)).symm (Submodule.Quotient.mk z)
      = (modifiedHomologyZeroIsoTateNegOne (F.residualRep V)).hom.hom
          (Submodule.Quotient.mk cV) := by
    rw [← hbridgeV, AddEquiv.symm_apply_apply]
  -- The transition at `-1` is `restrictedDeflationTateNegOne`, the conjugate by
  -- `modifiedHomologyZeroIsoTateNegOne` of `Submodule.mapQ (restrictedCoeffNormKer)`.
  set c' := restrictedCoeffNormKer h (F.sub V) (F.sub U) (F.sub_le_comap V)
    (F.sub_le_comap U) (F.transition_le h) cV with hc'def
  have e1 : F.transition h (-1) hi
      = restrictedDeflationTateNegOne h (F.sub V) (F.sub U) (F.sub_le_comap V)
          (F.sub_le_comap U) (F.transition_le h) := by
    change restrictedDeflationTransition h (F.sub V) (F.sub U) (F.sub_le_comap V)
        (F.sub_le_comap U) (F.transition_le h) (-1) hi = _
    rw [restrictedDeflationTransition_negOne h (F.sub V) (F.sub U) (F.sub_le_comap V)
      (F.sub_le_comap U) (F.transition_le h) hi]
  -- The negOne deflation as a conjugate of the norm-kernel `mapQ`; the middle map
  -- is *ascribed* the `modifiedHomologyZero (F.residualRep ·)` domain/codomain so the
  -- `≫` composite stays syntactically in the `F.residualRep` spelling (avoiding the
  -- `modifiedHomologyZero` vs raw-quotient defeq wall on `≫` re-elaboration).
  have hconj : restrictedDeflationTateNegOne h (F.sub V) (F.sub U) (F.sub_le_comap V)
        (F.sub_le_comap U) (F.transition_le h)
      = (modifiedHomologyZeroIsoTateNegOne (F.residualRep V)).inv
          ≫ (ModuleCat.ofHom (Submodule.mapQ _ _
              (restrictedCoeffNormKer h (F.sub V) (F.sub U) (F.sub_le_comap V)
                (F.sub_le_comap U) (F.transition_le h))
              (restrictedCoeffNormKer_augmentation_le h (F.sub V) (F.sub U)
                (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h))) :
            modifiedHomologyZero (F.residualRep V) ⟶ modifiedHomologyZero (F.residualRep U))
          ≫ (modifiedHomologyZeroIsoTateNegOne (F.residualRep U)).hom := rfl
  have htr : (F.transition h (-1) hi).hom
        ((modifiedHomologyZeroIsoTateNegOne (F.residualRep V)).hom.hom
          (Submodule.Quotient.mk cV))
      = (modifiedHomologyZeroIsoTateNegOne (F.residualRep U)).hom.hom
          (Submodule.Quotient.mk c') := by
    rw [e1, hconj, ModuleCat.comp_apply, ModuleCat.comp_apply,
      ← ModuleCat.comp_apply (modifiedHomologyZeroIsoTateNegOne (F.residualRep V)).hom
        (modifiedHomologyZeroIsoTateNegOne (F.residualRep V)).inv,
      Iso.hom_inv_id, ModuleCat.id_apply]
    -- remaining goal `mhzU.hom (mapQ (mk cV)) = mhzU.hom (mk c')` closes definitionally
    -- (`mapQ` on `mk cV` computes to `mk (rCNK cV)`, and `c' = rCNK cV`).
    congr 1
  rw [hEVinv, htr]
  -- Presentation bridge at `U`, applied to the actual lift cocycle: its
  -- `chainsIso₀`-transpose is `restrictedCoeffNormKer … cV = c'` (coefficient identity).
  have hcyc := flexTransitionLift_cycles F h (-1) hi z.val z.property
  have hczU : (tateComplexScNegOneIso (F.residualRep U)).hom.τ₂.hom
        (flexTransitionLift F h (-1) hi z.val) = c'.val :=
    flexTransitionLift_negOne_chainsIso₀ F h hi z cV hczV
  exact flexPresentationBridgeNegOne F U c'
    ⟨flexTransitionLift F h (-1) hi z.val, hcyc⟩ hczU

/-- **Continuity of the flexibility modified-deflation transition map at the norm
boundary `i = -1`** (`cf:flexibility`, blueprint.tex ~7358–7395).  For `V ≤ U`
open normal, the degree-`(-1)` modified-deflation transition
`F.transition h (-1) hi : Θ⁻¹(G/V, A(V)) ⟶ Θ⁻¹(G/U, A(U))` is continuous for the
compact-Hausdorff `flexLayerTopology` on source and target.  The complement of
`flexLayer_continuous_transition` (`i ≤ -2`): same `of_lift` assembly and same
term-level lift `flexTransitionLift`, with the descent supplied by the
norm-boundary `flexTransitionLift_desc_neg_one`. -/
-- blueprint.tex cf:flexibility (transition maps continuous, i = -1)
theorem flexLayer_continuous_transition_negOne (i : ℤ) (hi : i ≤ -1) (hne : i = -1) :
    @Continuous _ _ (flexLayerTopology hlc F V i) (flexLayerTopology hlc F U i)
      ⇑(F.transition h i hi).hom :=
  flexLayer_continuous_transition_of_lift hlc F h i hi
    (flexTransitionLift F h i hi)
    (flexTransitionLift_continuous hlc F h i hi)
    (flexTransitionLift_cycles F h i hi)
    (flexTransitionLift_desc_neg_one F h i hi hne)

end TransitionTermTopologyRealFactors

end CFT.ClassFormations
