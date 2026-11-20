/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.InvariantsCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.WholeLayerCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TransportTermContinuity

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompactMap

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibleFamilyResidual


/-!
# Compact-Hausdorff Tate term topology on the trivial-rep norm-image column terms

This module builds the compact-Hausdorff Tate **term** topology on the
trivial-`G/U`-representation `Rep.trivial k (G ⧸ U) (normImage A U)`, the middle
(`X₂`) / right (`X₃`) terms of the finite-layer surjectivity column
`surjColumn A A'' j U` (`CFT/ClassFormations/SurjectivityColumn.lean`,
`surjColumn_X₂` / `surjColumn_X₃`, both `rfl`).

The coefficient `normImage A U = N_{G/U}C^U ⊆ A^G` carries the **trivial**
`G/U`-action.  This is a *different* object from the layer norm-image
`layerNormImageRep hVU = N_{U/V}A^V ⊆ A^U` of
`NormImageHomologyCompact.lean` / `NormImageChainCycleCompact.lean`: the latter
is the fibre system of the *limit*, while here we equip the single-layer
trivial-rep term of `surjColumn` with its own compact term topology.

## Structure

1. **Generic term package** (`tateTermTopo_compactSpace` / `_t2Space` /
   `_isTopologicalAddGroup` / `_continuous_d`, and the cocycles compactness
   `tateTermTopo_cycles_compactSpace`) — reusable engines that upgrade a compact
   Hausdorff topological-add-group **coefficient** topology `τ` on `M.V`, with
   continuous `M.ρ`-action, to the Pi/`Finsupp` **term** topologies
   `tateTermTopo U M τ` (`CFT/ClassFormations/TransportTermContinuity.lean`),
   mirroring the `wholeTermTopology*` proofs of
   `CFT/ClassFormations/WholeLayerCompact.lean`.
2. **Coefficient topology** (`normImageTrivialCoeffTopology`) — the subspace
   topology on `normImage A U`, obtained as a closed subset of the compact
   Hausdorff invariants `C^G = invariants A.ρ` (`invariantsTopology hlc`,
   `CFT/ClassFormations/InvariantsCompact.lean`), closed by
   `tateZeroDenom_isClosed`.
3. **Term topology** (`normImageTrivialTermTopology`) and its compactness /
   Hausdorff / topological-add-group / differential continuity / cocycles
   compactness, obtained by instantiating the generic engines.
4. **Map continuity** (`normImageMapTrivial_continuous_tate`) — continuity of the
   degree-`j` Tate-functor image of the norm-image map `normImageMap A A'' j U`
   (the `surjColumn` middle→right leg), via `tateTermTopo_continuous_map`.

Both the `X₂` (`A`) and `X₃` (`A''`) terms are covered by applying the same
declarations to `A` and `A''`.

Blueprint `cf:tate-les-lc`(i) (blueprint.tex ~7250–7356, snake step ~7436–7438),
`cf:universal-norms-lc`.
-/

@[expose] public section

open CategoryTheory ContinuousCohomology Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-! ## Generic term package over a compact Hausdorff coefficient -/

section GenericTermPackage

variable {U : OpenNormalSubgroup G} [Finite (G ⧸ U.toSubgroup)]
  {M : Rep k (G ⧸ U.toSubgroup)} (τ : TopologicalSpace M.V)

/-- Each Tate term is compact for `tateTermTopo U M τ`: a product of copies of
the compact coefficient (nonneg), or its homeomorphic `Finsupp` image (neg).
Generic mirror of `wholeTermTopology_compactSpace`. -/
-- blueprint.tex cf:universal-norms-lc
theorem tateTermTopo_compactSpace (hc : @CompactSpace _ τ) (j : ℤ) :
    @CompactSpace _ (tateTermTopo U M τ j) := by
  let : TopologicalSpace M.V := τ
  let : CompactSpace M.V := hc
  match j with
  | (m : ℕ) => exact Pi.compactSpace
  | .negSucc m =>
      let : TopologicalSpace ((Fin m → (G ⧸ U.toSubgroup)) →₀ M.V) :=
        tateTermTopo U M τ (Int.negSucc m)
      exact (Equiv.toHomeomorphOfIsInducing
        (Finsupp.addEquivFunOnFinite).toEquiv ⟨rfl⟩).symm.compactSpace

/-- Each Tate term is Hausdorff for `tateTermTopo U M τ`. Generic mirror of
`wholeTermTopology_t2Space`. -/
-- blueprint.tex cf:universal-norms-lc
theorem tateTermTopo_t2Space (hT2 : @T2Space _ τ) (j : ℤ) :
    @T2Space _ (tateTermTopo U M τ j) := by
  let : TopologicalSpace M.V := τ
  let : T2Space M.V := hT2
  match j with
  | (m : ℕ) => exact Pi.t2Space
  | .negSucc m =>
      let : TopologicalSpace ((Fin m → (G ⧸ U.toSubgroup)) →₀ M.V) :=
        tateTermTopo U M τ (Int.negSucc m)
      exact (Equiv.toHomeomorphOfIsInducing
        (Finsupp.addEquivFunOnFinite).toEquiv ⟨rfl⟩).symm.t2Space

/-- Each Tate term is a topological additive group for `tateTermTopo U M τ`.
Generic mirror of `wholeTermTopology_isTopologicalAddGroup`. -/
-- blueprint.tex cf:universal-norms-lc
theorem tateTermTopo_isTopologicalAddGroup (hg : @IsTopologicalAddGroup _ τ _) (j : ℤ) :
    @IsTopologicalAddGroup _ (tateTermTopo U M τ j) _ := by
  let : TopologicalSpace M.V := τ
  let : IsTopologicalAddGroup M.V := hg
  match j with
  | (m : ℕ) => exact Pi.isTopologicalAddGroup
  | .negSucc m =>
      let : TopologicalSpace ((tateComplex M).X (Int.negSucc m)) :=
        tateTermTopo U M τ (Int.negSucc m)
      exact Topology.IsInducing.isTopologicalAddGroup
        (Finsupp.addEquivFunOnFinite :
          ((Fin m → (G ⧸ U.toSubgroup)) →₀ M.V) ≃+
            ((Fin m → (G ⧸ U.toSubgroup)) → M.V)) ⟨rfl⟩

omit [IsTopologicalGroup G] [CompactSpace G] [Finite (G ⧸ U.toSubgroup)] in
/-- Bridge: the module `(-1 : k) ^ n`-scaling agrees with the additive-group
`(-1 : ℤ) ^ n`-`zsmul`. Generic mirror of `whole_neg_one_pow_smul_eq_zsmul`. -/
private theorem tateTermTopo_neg_one_pow_smul_eq_zsmul (n : ℕ) (y : M.V) :
    ((-1 : k) ^ n) • y = ((-1 : ℤ) ^ n) • y := by
  rw [← Int.cast_smul_eq_zsmul k ((-1 : ℤ) ^ n) y]
  push_cast
  rfl

/-- **Continuity of the nonnegative-degree Tate differential** (cochain
coboundary) for `tateTermTopo U M τ`, given continuity of the `M`-action.
Generic mirror of `wholeTermTopology_continuous_cochain_d`. -/
-- blueprint.tex cf:universal-norms-lc
theorem tateTermTopo_continuous_cochain_d
    (hg : @IsTopologicalAddGroup _ τ _)
    (hρ : ∀ h : G ⧸ U.toSubgroup, @Continuous _ _ τ τ ⇑(M.ρ h)) (n : ℕ) :
    @Continuous _ _ (tateTermTopo U M τ (n : ℤ)) (tateTermTopo U M τ ((n : ℤ) + 1))
      ⇑((tateComplex M).d (n : ℤ) ((n : ℤ) + 1)).hom := by
  let : TopologicalSpace M.V := τ
  let : IsTopologicalAddGroup M.V := hg
  rw [tateComplex_d_ofNat, groupCohomology.inhomogeneousCochains.d_def]
  change @Continuous ((Fin n → (G ⧸ U.toSubgroup)) → M.V)
      ((Fin (n + 1) → (G ⧸ U.toSubgroup)) → M.V)
      Pi.topologicalSpace Pi.topologicalSpace
      ⇑(inhomogeneousCochains.d M n).hom
  refine continuous_pi (fun g => ?_)
  simp only [_root_.inhomogeneousCochains.d_hom_apply]
  refine Continuous.add ?_ (continuous_finsetSum _ (fun j _ => ?_))
  · exact (hρ (g 0)).comp (continuous_apply _)
  · have hev : Continuous (fun a : (Fin n → (G ⧸ U.toSubgroup)) → M.V =>
        a (Fin.contractNth j (· * ·) g)) := continuous_apply _
    have hz := (continuous_zsmul ((-1 : ℤ) ^ ((j : ℕ) + 1))).comp hev
    convert hz using 2 with a
    simp only [Function.comp_apply]
    exact tateTermTopo_neg_one_pow_smul_eq_zsmul (M := M) _ (a (Fin.contractNth j (· * ·) g))

/-- **Continuity of the strictly-negative-degree Tate differential** (chain
boundary) for `tateTermTopo U M τ`. Generic mirror of
`wholeTermTopology_continuous_chain_d`. -/
-- blueprint.tex cf:universal-norms-lc
-- Long proof (≈57 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly: the chain differential is computed coordinatewise through
--   `Finsupp.addEquivFunOnFinite` (the Pi-induced term topology), `d_single` splits each
--   coordinate into the face-`0` term and the alternating sum, and each of the four resulting
--   summand cases needs its own continuity witness.  Unused topology `let`s were removed.
-- * General lemma to extract, or a construction to fix?  This is the generic mirror of
--   `wholeTermTopology_continuous_chain_d` (WholeLayerCompact); the right extraction is to derive
--   that one from this (cross-module, recorded in the task notes).  `tateTermTopo` is fine.
-- * Strategy suboptimal or circular?  Direct and not circular.
theorem tateTermTopo_continuous_chain_d
    (hg : @IsTopologicalAddGroup _ τ _)
    (hρ : ∀ h : G ⧸ U.toSubgroup, @Continuous _ _ τ τ ⇑(M.ρ h)) (m : ℕ) :
    @Continuous _ _ (tateTermTopo U M τ (-(m + 2 : ℤ)))
      (tateTermTopo U M τ (-(m + 1 : ℤ)))
      ⇑((tateComplex M).d (-(m + 2 : ℤ)) (-(m + 1 : ℤ))).hom := by
  classical
  let τM : TopologicalSpace M.V := τ
  have : IsTopologicalAddGroup M.V := hg
  let tDomX : TopologicalSpace ((tateComplex M).X (-(m + 2 : ℤ))) :=
    tateTermTopo U M τ (-(m + 2 : ℤ))
  let tCodX : TopologicalSpace ((tateComplex M).X (-(m + 1 : ℤ))) :=
    tateTermTopo U M τ (-(m + 1 : ℤ))
  have hdhom :
      ⇑((tateComplex M).d (-(m + 2 : ℤ)) (-(m + 1 : ℤ))).hom
        = ⇑(groupHomology.inhomogeneousChains.d M m).hom := by
    rw [tateComplex_d_neg, groupHomology.inhomogeneousChains.d_def]
  set eD : ((Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ M.V) ≃+
      ((Fin (m + 1) → (G ⧸ U.toSubgroup)) → M.V) :=
    Finsupp.addEquivFunOnFinite
  set eC : ((Fin m → (G ⧸ U.toSubgroup)) →₀ M.V) ≃+
      ((Fin m → (G ⧸ U.toSubgroup)) → M.V) :=
    Finsupp.addEquivFunOnFinite
  have hDomEq : tateTermTopo U M τ (-(m + 2 : ℤ))
      = TopologicalSpace.induced eD Pi.topologicalSpace := rfl
  have hCodEq : tateTermTopo U M τ (-(m + 1 : ℤ))
      = TopologicalSpace.induced eC Pi.topologicalSpace := rfl
  refine Continuous.congr ?_ (fun x => (congrFun hdhom x).symm)
  have hDomEval : ∀ g : Fin (m + 1) → (G ⧸ U.toSubgroup),
      @Continuous _ _ (tateTermTopo U M τ (-(m + 2 : ℤ))) τM
        (fun x : (Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ M.V => x g) := by
    intro g
    have he : @Continuous _ _ (tateTermTopo U M τ (-(m + 2 : ℤ)))
        Pi.topologicalSpace (⇑eD) := by
      rw [hDomEq]; exact continuous_induced_dom
    exact (continuous_apply g).comp he
  rw [hCodEq]
  refine continuous_induced_rng.mpr (continuous_pi (fun t => ?_))
  have hcoord : (fun x : (Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ M.V =>
        (eC ((groupHomology.inhomogeneousChains.d M m).hom x)) t)
      = fun x => ∑ g : Fin (m + 1) → (G ⧸ U.toSubgroup),
          ((groupHomology.inhomogeneousChains.d M m).hom
            (Finsupp.single g (x g))) t := by
    funext x
    change ((groupHomology.inhomogeneousChains.d M m).hom x) t = _
    conv_lhs => rw [(Finsupp.univ_sum_single x).symm]
    rw [map_sum, Finsupp.finsetSum_apply]
  refine Continuous.congr ?_ (fun x => (congrFun hcoord x).symm)
  refine continuous_finsetSum Finset.univ (fun g _ => ?_)
  conv in ((groupHomology.inhomogeneousChains.d M m).hom _) =>
    rw [groupHomology.inhomogeneousChains.d_single]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  refine Continuous.add ?_ ?_
  · by_cases h : (fun i => g i.succ) = t
    · simp only [h, ↓reduceIte]
      exact (hρ (g 0)⁻¹).comp (hDomEval g)
    · simp only [h, ↓reduceIte]; exact continuous_const
  · refine continuous_finsetSum Finset.univ (fun j _ => ?_)
    by_cases h : Fin.contractNth j (· * ·) g = t
    · simp only [h, ↓reduceIte]
      have hz := (continuous_zsmul ((-1 : ℤ) ^ ((j : ℕ) + 1))).comp (hDomEval g)
      refine hz.congr (fun (x : (Fin (m + 1) → (G ⧸ U.toSubgroup)) →₀ M.V) => ?_)
      exact (tateTermTopo_neg_one_pow_smul_eq_zsmul (M := M) _ (x g)).symm
    · simp only [h, ↓reduceIte, smul_zero]; exact continuous_const

/-- **Continuity of the norm-seam Tate differential** `d (-1) 0` (the Tate norm)
for `tateTermTopo U M τ`. Generic mirror of `wholeTermTopology_continuous_tateNorm`. -/
-- blueprint.tex cf:universal-norms-lc
theorem tateTermTopo_continuous_tateNorm
    (hg : @IsTopologicalAddGroup _ τ _)
    (hρ : ∀ h : G ⧸ U.toSubgroup, @Continuous _ _ τ τ ⇑(M.ρ h)) :
    @Continuous _ _ (tateTermTopo U M τ (-1)) (tateTermTopo U M τ 0)
      ⇑((tateComplex M).d (-1) 0).hom := by
  let : TopologicalSpace M.V := τ
  let : IsTopologicalAddGroup M.V := hg
  have hnorm : @Continuous _ _ τ τ ⇑(M.ρ.norm) := by
    have hval : ⇑(M.ρ.norm) = fun x => ∑ h : G ⧸ U.toSubgroup, M.ρ h x := by
      funext x
      change (∑ g : G ⧸ U.toSubgroup, M.ρ g) x = _
      rw [LinearMap.sum_apply]
    rw [hval]
    exact continuous_finsetSum Finset.univ (fun h _ => hρ h)
  let tD : TopologicalSpace ((Fin 0 → (G ⧸ U.toSubgroup)) →₀ M.V) :=
    tateTermTopo U M τ (-1)
  rw [tateComplex_d_neg_one]
  change Continuous ⇑(M.tateNorm.hom)
  set e := (Finsupp.addEquivFunOnFinite :
      ((Fin 0 → (G ⧸ U.toSubgroup)) →₀ M.V) ≃+
        ((Fin 0 → (G ⧸ U.toSubgroup)) → M.V)) with he
  have hval : ∀ f : (Fin 0 → (G ⧸ U.toSubgroup)) →₀ M.V,
      ⇑(M.tateNorm.hom) f = fun _ : (Fin 0 → (G ⧸ U.toSubgroup)) =>
        M.ρ.norm (f default) := by
    intro f
    rw [Rep.tateNorm_eq]
    funext y
    simp only [ModuleCat.hom_ofHom, Finsupp.lsum_apply]
    rw [Finsupp.sum_fintype _ _ (fun _ => map_zero _), Fintype.sum_unique, LinearMap.pi_apply]
    exact congrArg _ (congrArg _ (Subsingleton.elim _ _))
  have hψ : Continuous
      (fun F' : (Fin 0 → (G ⧸ U.toSubgroup)) → M.V =>
        fun _ : (Fin 0 → (G ⧸ U.toSubgroup)) => M.ρ.norm (F' default)) := by
    apply continuous_pi
    intro _
    exact hnorm.comp (continuous_apply default)
  refine (hψ.comp continuous_induced_dom).congr (fun f => ?_)
  change (fun F' : (Fin 0 → (G ⧸ U.toSubgroup)) → M.V =>
      fun _ : (Fin 0 → (G ⧸ U.toSubgroup)) => M.ρ.norm (F' default)) (⇑e f)
    = ⇑(M.tateNorm.hom) f
  rw [hval]
  funext _
  rfl

/-- **Continuity of every Tate-complex differential** for `tateTermTopo U M τ`.
Generic mirror of `wholeTermTopology_continuous_d`. -/
-- blueprint.tex cf:universal-norms-lc
theorem tateTermTopo_continuous_d
    (hg : @IsTopologicalAddGroup _ τ _)
    (hρ : ∀ h : G ⧸ U.toSubgroup, @Continuous _ _ τ τ ⇑(M.ρ h)) (i j : ℤ) :
    @Continuous _ _ (tateTermTopo U M τ i) (tateTermTopo U M τ j)
      ⇑((tateComplex M).d i j).hom := by
  by_cases hij : (ComplexShape.up ℤ).Rel i j
  · rw [ComplexShape.up_Rel] at hij
    subst hij
    match i with
    | (n : ℕ) => exact tateTermTopo_continuous_cochain_d τ hg hρ n
    | Int.negSucc n =>
        match n with
        | 0 =>
            rw [show (Int.negSucc 0) = (-1 : ℤ) from rfl,
              show ((-1 : ℤ) + 1) = 0 from by ring]
            exact tateTermTopo_continuous_tateNorm τ hg hρ
        | Nat.succ m =>
            rw [show (Int.negSucc (m + 1)) = (-(m + 2 : ℤ)) from rfl,
              show (-(m + 2 : ℤ) + 1) = (-(m + 1 : ℤ)) from by ring]
            exact tateTermTopo_continuous_chain_d τ hg hρ m
  · rw [HomologicalComplex.shape _ i j hij, ModuleCat.hom_zero]
    exact @continuous_const _ _ (tateTermTopo U M τ i) (tateTermTopo U M τ j) 0

/-- **The cocycles `Zⁱ` of the Tate complex are compact** for the subspace
topology from `tateTermTopo U M τ`. `Zⁱ = ker g = ker (d i (i+1))` is a closed
subset (preimage of `{0}` under the continuous `d` into the Hausdorff term
`X₃`) of the compact degree-`i` term. Feeds the `hZ3compact` input of
`scLayer_continuous_tateδ`. Generic mirror of `wholeTermTopology_cycles_compactSpace`. -/
-- blueprint.tex cf:universal-norms-lc (cocycles Zⁱ compact)
theorem tateTermTopo_cycles_compactSpace
    (hc : @CompactSpace _ τ) (hT2 : @T2Space _ τ)
    (hg : @IsTopologicalAddGroup _ τ _)
    (hρ : ∀ h : G ⧸ U.toSubgroup, @Continuous _ _ τ τ ⇑(M.ρ h)) (i : ℤ) :
    @CompactSpace _
      (scCyclesTopology ((tateComplex M).sc i) (tateTermTopo U M τ i)) := by
  let tX₂ : TopologicalSpace (((tateComplex M).sc i).X₂) := tateTermTopo U M τ i
  let tX₃ : TopologicalSpace (((tateComplex M).sc i).X₃) :=
    tateTermTopo U M τ ((ComplexShape.up ℤ).next i)
  have : @CompactSpace _ tX₂ := tateTermTopo_compactSpace τ hc i
  have hT2' : @T2Space _ tX₃ := tateTermTopo_t2Space τ hT2 _
  have hcont : @Continuous _ _ tX₂ tX₃ ⇑((tateComplex M).sc i).g.hom :=
    tateTermTopo_continuous_d τ hg hρ i ((ComplexShape.up ℤ).next i)
  have hset : (scCycles ((tateComplex M).sc i) : Set (((tateComplex M).sc i).X₂)) =
      ⇑((tateComplex M).sc i).g.hom ⁻¹' {0} := by
    ext x
    simp only [scCycles, SetLike.mem_coe, LinearMap.mem_ker, Set.mem_preimage,
      Set.mem_singleton_iff]
  have hclosed : @IsClosed _ tX₂
      (scCycles ((tateComplex M).sc i) : Set (((tateComplex M).sc i).X₂)) := by
    rw [hset]
    exact @IsClosed.preimage _ _ tX₂ tX₃ _ hcont _
      (@isClosed_singleton _ tX₃ (@T2Space.t1Space _ tX₃ hT2') 0)
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

end GenericTermPackage

/-! ## Coefficient topology on the trivial-rep norm-image layer -/

section CoefficientTopology

variable {A : Rep k G}

/-- The `k`-linear inclusion `normImage A U ↪ C^G = invariants A.ρ`: every
universal-norm element is `G`-invariant (`normImage_mem_invariants`). -/
-- blueprint.tex cf:universal-norms-lc (`N_{G/U}C^U ⊆ C^G`)
noncomputable def normImageInvIncl (A : Rep k G) (U : OpenNormalSubgroup G) :
    normImage A U →ₗ[k] invariants A.ρ where
  toFun x := ⟨(x : A), normImage_mem_invariants A U x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem normImageInvIncl_coe (A : Rep k G) (U : OpenNormalSubgroup G)
    (x : normImage A U) : ((normImageInvIncl A U x : invariants A.ρ) : A) = (x : A) := rfl

theorem normImageInvIncl_injective (A : Rep k G) (U : OpenNormalSubgroup G) :
    Function.Injective (normImageInvIncl A U) := by
  intro a b h
  apply Subtype.ext
  rw [← normImageInvIncl_coe A U a, ← normImageInvIncl_coe A U b, h]

theorem normImageInvIncl_range (A : Rep k G) (U : OpenNormalSubgroup G) :
    Set.range (normImageInvIncl A U)
      = SetLike.coe ((normImage A U).comap (invariants A.ρ).subtype) := by
  ext y
  simp only [Set.mem_range, SetLike.mem_coe, Submodule.mem_comap, Submodule.subtype_apply]
  constructor
  · rintro ⟨x, rfl⟩; rw [normImageInvIncl_coe]; exact x.property
  · intro hy; exact ⟨⟨(y : A), hy⟩, Subtype.ext (normImageInvIncl_coe A U _)⟩

/-- **Coefficient topology on the trivial-rep norm-image layer** `normImage A U`:
the subspace topology induced from the compact Hausdorff invariants
`C^G = invariants A.ρ` (`invariantsTopology hlc`) along the inclusion
`normImageInvIncl`. Applied to `A` this is the `X₂` coefficient, to `A''` the
`X₃` coefficient of `surjColumn`. -/
-- blueprint.tex cf:universal-norms-lc / cf:tate-les-lc(i)
@[reducible] noncomputable def normImageTrivialCoeffTopology
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    TopologicalSpace ↥(normImage A U) :=
  TopologicalSpace.induced (normImageInvIncl A U) (invariantsTopology hlc)

/-- `normImage A U` is compact: it is homeomorphic (via the inducing injective
`normImageInvIncl`) to the closed subset `(normImage A U).comap subtype`
(`tateZeroDenom_isClosed`) of the compact `C^G`. -/
-- blueprint.tex cf:universal-norms-lc (i)
theorem normImageTrivialCoeffTopology_compactSpace
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    @CompactSpace _ (normImageTrivialCoeffTopology hlc U) := by
  let tC : TopologicalSpace ↥(normImage A U) := normImageTrivialCoeffTopology hlc U
  let tI : TopologicalSpace (invariants A.ρ) := invariantsTopology hlc
  have : CompactSpace ↥(invariants A.ρ) := invariants_compactSpace hlc
  have hind : Topology.IsInducing (normImageInvIncl A U) := ⟨rfl⟩
  have huniv : IsCompact (Set.univ : Set ↥(normImage A U)) := by
    rw [hind.isCompact_iff, Set.image_univ, normImageInvIncl_range]
    exact (tateZeroDenom_isClosed hlc U).isCompact
  exact ⟨huniv⟩

/-- `normImage A U` is Hausdorff: a subspace of the Hausdorff `C^G`. -/
-- blueprint.tex cf:universal-norms-lc
theorem normImageTrivialCoeffTopology_t2Space
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    @T2Space _ (normImageTrivialCoeffTopology hlc U) := by
  let tI : TopologicalSpace (invariants A.ρ) := invariantsTopology hlc
  have : @T2Space _ tI := invariants_t2Space hlc
  exact @T2Space.of_injective_continuous _ _ (normImageTrivialCoeffTopology hlc U) tI _
    (normImageInvIncl A U) (normImageInvIncl_injective A U)
    (@continuous_induced_dom _ _ _ tI)

/-- `normImage A U` is a topological additive group: induced along the
`AddMonoidHom` `normImageInvIncl` from the topological additive group `C^G`. -/
-- blueprint.tex cf:universal-norms-lc
theorem normImageTrivialCoeffTopology_isTopologicalAddGroup
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    @IsTopologicalAddGroup _ (normImageTrivialCoeffTopology hlc U) _ := by
  let tI : TopologicalSpace (invariants A.ρ) := invariantsTopology hlc
  have : @IsTopologicalAddGroup _ tI _ := invariants_topologicalAddGroup hlc
  exact isTopologicalAddGroup_induced (normImageInvIncl A U)

/-- The **trivial** `G/U`-action on `normImage A U` is continuous for
`normImageTrivialCoeffTopology`: `(Rep.trivial …).ρ h` is the identity. -/
-- blueprint.tex cf:tate-les-lc(i) (trivial G/U-action on `N_{G/U}C^U`)
theorem normImageTrivial_continuous_rho
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) (h : G ⧸ U.toSubgroup) :
    @Continuous _ _ (normImageTrivialCoeffTopology hlc U)
      (normImageTrivialCoeffTopology hlc U)
      ⇑((Rep.trivial k (G ⧸ U.toSubgroup) (normImage A U)).ρ h) := by
  have hid : ⇑((Rep.trivial k (G ⧸ U.toSubgroup) (normImage A U)).ρ h)
      = (id : ↥(normImage A U) → ↥(normImage A U)) := by
    funext x; rfl
  rw [hid]
  exact @continuous_id _ (normImageTrivialCoeffTopology hlc U)

end CoefficientTopology

/-! ## Term topology on the trivial-rep norm-image column terms -/

section TermTopology

variable {A : Rep k G}

/-- **Term topology on the trivial-rep norm-image column term**
`Rep.trivial k (G ⧸ U) (normImage A U)` (the `surjColumn` `X₂` for `A`, `X₃` for
`A''`): the Pi/`Finsupp` topology on `(tateComplex …).X j` with coefficient
factor `normImageTrivialCoeffTopology`. -/
-- blueprint.tex cf:tate-les-lc(i) / cf:universal-norms-lc
@[reducible] noncomputable def normImageTrivialTermTopology
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]
    (j : ℤ) :
    TopologicalSpace ((tateComplex (Rep.trivial k (G ⧸ U.toSubgroup) (normImage A U))).X j) :=
  tateTermTopo U (Rep.trivial k (G ⧸ U.toSubgroup) (normImage A U))
    (normImageTrivialCoeffTopology hlc U) j

variable (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]

/-- Each trivial-rep norm-image Tate term is compact. -/
-- blueprint.tex cf:tate-les-lc(i)
theorem normImageTrivialTermTopology_compactSpace (j : ℤ) :
    @CompactSpace _ (normImageTrivialTermTopology hlc U j) :=
  tateTermTopo_compactSpace _ (normImageTrivialCoeffTopology_compactSpace hlc U) j

/-- Each trivial-rep norm-image Tate term is Hausdorff. -/
-- blueprint.tex cf:tate-les-lc(i)
theorem normImageTrivialTermTopology_t2Space (j : ℤ) :
    @T2Space _ (normImageTrivialTermTopology hlc U j) :=
  tateTermTopo_t2Space _ (normImageTrivialCoeffTopology_t2Space hlc U) j

/-- Each trivial-rep norm-image Tate term is a topological additive group. -/
-- blueprint.tex cf:tate-les-lc(i)
theorem normImageTrivialTermTopology_isTopologicalAddGroup (j : ℤ) :
    @IsTopologicalAddGroup _ (normImageTrivialTermTopology hlc U j) _ :=
  tateTermTopo_isTopologicalAddGroup _
    (normImageTrivialCoeffTopology_isTopologicalAddGroup hlc U) j

/-- **Continuity of every trivial-rep norm-image Tate differential.** -/
-- blueprint.tex cf:tate-les-lc(i) / cf:universal-norms-lc
theorem normImageTrivialTermTopology_continuous_d (i j : ℤ) :
    @Continuous _ _ (normImageTrivialTermTopology hlc U i)
      (normImageTrivialTermTopology hlc U j)
      ⇑((tateComplex (Rep.trivial k (G ⧸ U.toSubgroup) (normImage A U))).d i j).hom :=
  tateTermTopo_continuous_d _
    (normImageTrivialCoeffTopology_isTopologicalAddGroup hlc U)
    (normImageTrivial_continuous_rho hlc U) i j

/-- **Cocycles compactness** for the trivial-rep norm-image `X₃` term: `Zⁱ` is a
closed subset of the compact degree-`i` term. Feeds the `hZ3compact` input of
`scLayer_continuous_tateδ`. -/
-- blueprint.tex cf:tate-les-lc(i)
theorem normImageTrivialTermTopology_cycles_compactSpace (i : ℤ) :
    @CompactSpace _
      (scCyclesTopology
        ((tateComplex (Rep.trivial k (G ⧸ U.toSubgroup) (normImage A U))).sc i)
        (normImageTrivialTermTopology hlc U i)) :=
  tateTermTopo_cycles_compactSpace _
    (normImageTrivialCoeffTopology_compactSpace hlc U)
    (normImageTrivialCoeffTopology_t2Space hlc U)
    (normImageTrivialCoeffTopology_isTopologicalAddGroup hlc U)
    (normImageTrivial_continuous_rho hlc U) i

end TermTopology

/-! ## Continuity of the middle→right leg (`normImageMap`) -/

section MapContinuity

variable {A A'' : Rep k G}

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- `j.hom` carries `C^G = invariants A.ρ` into `invariants A''.ρ`. -/
theorem jhom_mem_invariants (j : A ⟶ A'') (x : invariants A.ρ) :
    j.hom (x : A) ∈ invariants A''.ρ := by
  rw [mem_invariants]
  intro g
  have hx : A.ρ g (x : A) = (x : A) := by
    have hx2 := x.property
    rw [mem_invariants] at hx2
    exact hx2 g
  calc A''.ρ g (j.hom (x : A)) = j.hom (A.ρ g (x : A)) := (Rep.hom_comm_apply j g (x : A)).symm
    _ = j.hom (x : A) := by rw [hx]

/-- The coefficient map `C^G → (C'')^G` induced by `j.hom` on the invariants. -/
noncomputable def invariantsCoeffMap (j : A ⟶ A'') : invariants A.ρ → invariants A''.ρ :=
  fun x => ⟨j.hom (x : A), jhom_mem_invariants j x⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
@[simp] theorem invariantsCoeffMap_coe (j : A ⟶ A'') (x : invariants A.ρ) :
    ((invariantsCoeffMap j x : invariants A''.ρ) : A'') = j.hom (x : A) := rfl

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **Continuity of the invariants coefficient map** for the `invariantsTopology`s,
given the blueprint's "continuous maps" clause `IsContinuousFixedMap` on `j` (used
at the top layer `⊤`).  Reduces via `invariantsTopology = induced invariantsEquivTop`
to continuity of the top-layer coefficient map `fixedRepMap A A'' j ⊤`. -/
-- blueprint.tex cf:tate-les-lc ("with continuous maps" clause, at `C^G`)
theorem invariantsCoeffMap_continuous (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (j : A ⟶ A'') (hj : IsContinuousFixedMap hlcA hlcA'' j) :
    @Continuous _ _ (invariantsTopology hlcA) (invariantsTopology hlcA'')
      (invariantsCoeffMap j) := by
  let : TopologicalSpace (invariants A.ρ) := invariantsTopology hlcA
  let : TopologicalSpace (invariants A''.ρ) := invariantsTopology hlcA''
  let : TopologicalSpace (invSub A (⊤ : OpenSubgroup G)) :=
    hlcA.topology (⊤ : OpenSubgroup G)
  let : TopologicalSpace (invSub A'' (⊤ : OpenSubgroup G)) :=
    hlcA''.topology (⊤ : OpenSubgroup G)
  let : TopologicalSpace (invSub A topOpenNormal.toOpenSubgroup) :=
    hlcA.topology topOpenNormal.toOpenSubgroup
  let : TopologicalSpace (invSub A'' topOpenNormal.toOpenSubgroup) :=
    hlcA''.topology topOpenNormal.toOpenSubgroup
  -- target `invariantsTopology hlcA''` is induced along `invariantsEquivTop A''`.
  have key : @Continuous _ _ (invariantsTopology hlcA)
      (hlcA''.topology topOpenNormal.toOpenSubgroup)
      (fun x : invariants A.ρ =>
        (fixedRepMap A A'' j topOpenNormal.toSubgroup).hom (invariantsEquivTop A x)) :=
    (continuous_fixedRepMap hj topOpenNormal).comp
      (@continuous_induced_dom _ _ (invariantsEquivTop A) (hlcA.topology (⊤ : OpenSubgroup G)))
  refine continuous_induced_rng.mpr (Continuous.congr key (fun x => Subtype.ext ?_))
  exact (fixedRepMap_val A A'' j topOpenNormal _).trans (invariantsCoeffMap_coe j x).symm

variable (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]

omit [Finite (G ⧸ U.toSubgroup)] in
/-- **Coefficient continuity of the `surjColumn` middle→right leg.** The
coefficient map `⇑(surjColumn A A'' j U).g.hom = normImageMap A A'' j U` is
continuous for the `normImageTrivialCoeffTopology`s of `A` (`X₂`) and `A''`
(`X₃`); it is the restriction of the continuous `invariantsCoeffMap j`. -/
-- blueprint.tex cf:tate-les-lc(i) (`N_U(j) : UN_U(A) → UN_U(A'')`)
theorem surjColumn_g_continuous_coeff (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (j : A ⟶ A'') (hj : IsContinuousFixedMap hlcA hlcA'' j) :
    @Continuous _ _ (normImageTrivialCoeffTopology hlcA U)
      (normImageTrivialCoeffTopology hlcA'' U)
      ⇑(surjColumn A A'' j U).g.hom := by
  let : TopologicalSpace (normImage A U) := normImageTrivialCoeffTopology hlcA U
  let : TopologicalSpace (normImage A'' U) := normImageTrivialCoeffTopology hlcA'' U
  let : TopologicalSpace (invariants A.ρ) := invariantsTopology hlcA
  let : TopologicalSpace (invariants A''.ρ) := invariantsTopology hlcA''
  -- goal: `Continuous (normImageInvIncl A'' ∘ (surjColumn.g).hom)` into `invariantsTopology`.
  have key : @Continuous _ _ (normImageTrivialCoeffTopology hlcA U) (invariantsTopology hlcA'')
      (fun x : normImage A U => invariantsCoeffMap j (normImageInvIncl A U x)) :=
    (invariantsCoeffMap_continuous hlcA hlcA'' j hj).comp
      (@continuous_induced_dom _ _ (normImageInvIncl A U) (invariantsTopology hlcA))
  refine continuous_induced_rng.mpr (Continuous.congr key (fun x => Subtype.ext ?_))
  rw [invariantsCoeffMap_coe, normImageInvIncl_coe, Function.comp_apply, normImageInvIncl_coe]
  exact (normImageMap_coe A A'' j U x).symm

/-- **Continuity of the degree-`i` Tate-functor image of the `surjColumn`
middle→right leg** `normImageMap A A'' j U`, for the `normImageTrivialTermTopology`
term topologies.  This is the `hg_cont` input consumed by
`scLayer_continuous_tateδ` on the `surjColumn` layers.  Lift of
`surjColumn_g_continuous_coeff` through the Pi/`Finsupp` tower via
`tateTermTopo_continuous_map`. -/
-- blueprint.tex cf:tate-les-lc(i) (middle→right term-map continuity)
theorem surjColumn_g_continuous_tate (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (j : A ⟶ A'') (hj : IsContinuousFixedMap hlcA hlcA'' j) (i : ℤ) :
    @Continuous _ _ (normImageTrivialTermTopology hlcA U i)
      (normImageTrivialTermTopology hlcA'' U i)
      ⇑((tateComplex.map (surjColumn A A'' j U).g).f i).hom :=
  tateTermTopo_continuous_map (U := U) (surjColumn A A'' j U).g
    (normImageTrivialCoeffTopology hlcA U) (normImageTrivialCoeffTopology hlcA'' U)
    (normImageTrivialCoeffTopology_isTopologicalAddGroup hlcA U)
    (normImageTrivialCoeffTopology_isTopologicalAddGroup hlcA'' U)
    (surjColumn_g_continuous_coeff U hlcA hlcA'' j hj) i

end MapContinuity

end ClassFieldTheory
