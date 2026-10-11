/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateRestrictionLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyDeflationRestrictionLayer

public import CFT.RepresentationTheory.Homological.ContCohomology.TateCohomologyZeroRes

public import CFT.RepresentationTheory.Homological.ContCohomology.TateNegOneResNaturality

public import CFT.RepresentationTheory.Homological.ContCohomology.TateNegOneCoeffNaturality

public import CFT.RepresentationTheory.Homological.ContCohomology.TateNegOneNaturality

public import CFT.RepresentationTheory.Homological.ContCohomology.DoubleCosetMatching


/-!
# Foundations finite-group lemma: Tate restriction commutes with deflation

This module states the **finite-group deflation / negative-degree (Tate)
analogue** of `foundations:change-compat` clause (3) `inf_res`
(`CFT/Foundations/ChangeCompat.lean`). Where `inf_res` states that ordinary
inflation commutes with restriction in *positive*-degree group cohomology, the
statement here is that the **subgroup Tate restriction** `TateCohomology.tateRes`
commutes with the **deflation** `ContinuousCohomology.deflation`, for a
*finite* group `G` and `i ≤ 0`.

## Setting

`[Finite G]`, `A : Rep k G`, a normal subgroup `U ⊴ G`
(`[U.Normal] [Finite U]`), and a subgroup `K ≤ G` (`[Finite K]`). The commuting
square identifies the two composites

* `deflation A U i hi` (`G → G/U`, target `Ĥⁱ(G/U, A^U)`), then the subgroup Tate
  restriction to the image `corLayerSubgroup K U ⊆ G/U`, then the group-relabel
  transport `tateCohomologyIsoOfCompatiblePair (corLayerEquiv K U) …` and the
  coefficient inclusion `A^U ↪ A^{K∩U}` (`fixedInclRes`) — i.e. exactly the
  composite that makes up the finite-layer `tateLayerRes`; with
* Tate restriction `tateRes A K i` to `K`, then deflation by the layer subgroup
  `U ∩ K = U.subgroupOf K` of `K` (target `Ĥⁱ(K/(K∩U), A^{K∩U})`).

The group-relabel transport (`corLayerEquiv K U : K/(K∩U) ≃* corLayerSubgroup K U`,
second isomorphism theorem) and the coefficient inclusion `fixedInclRes`
(`A^U ↪ A^{K∩U}`) together bridge the two targets, mirroring the way `inf_res`
folds both composites through `groupCohomology.map` of a compatible pair.

The statement is faithful: no strengthened hypotheses beyond a finite `G`, a
normal `U`, and a subgroup `K`. The proof is deferred to
`profinite-cohom-18-2-4-1-1-1`.

## Main statement

* `ContinuousCohomology.deflation_comp_tateRes_layer` — the finite-group
  square, consumed by `profinite-cohom-18-2-4-1-2` to prove the layer square
  `tateProfiniteTransition_comp_tateLayerRes`
  (`TateDeflationRestrictionCompat.lean`).
-/

@[expose] public section

open CategoryTheory Rep TateCohomology

namespace ContinuousCohomology

universe u

/-- Enumerations of the finite coset types (and the fibers of `corLayerRefine`) are supplied by
`Fintype.ofFinite` (the named replacement of a file-level
`attribute [local instance] Fintype.ofFinite`, matching `DoubleCosetMatching.lean`). -/
noncomputable local instance instFintypeOfFiniteTateDeflationRestrictionFinite
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-- **The inverse of a compatible-pair homology isomorphism as a `groupHomology.map`.**
For a group isomorphism `e : H₁ ≃* H₂` and a compatible coefficient isomorphism
`φ : Rep.res e.toMonoidHom B ≅ A`, the inverse of `groupHomologyIsoOfCompatiblePair e φ n`
is the ordinary change-of-group functoriality map along `e.symm` with the composite
coefficient morphism `ψ = resSymmResHom e B ≫ (resFunctor e.symm.toMonoidHom).map φ.hom`
(exactly the shape produced by `tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology`).

This is the coherence bridging the two conventions for the homology change-of-group
map: the `.inv` form used by `deflationHomology_comp_homologyRes_layer` and the
`groupHomology.map e.symm …` form produced by the Tate compatible-pair descent. -/
-- blueprint.tex foundations:inf (Def. 1.15); foundations:conj (Prop. 1.18)
theorem groupHomologyIsoOfCompatiblePair_inv_eq_map {k : Type u} [CommRing k]
    {H₁ H₂ : Type u} [Group H₁] [Group H₂] (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (n : ℕ) :
    (groupHomologyIsoOfCompatiblePair e φ n).inv
      = groupHomology.map e.symm.toMonoidHom
          (resSymmResHom e B ≫ (Rep.resFunctor e.symm.toMonoidHom).map φ.hom) n := by
  have key : (groupHomologyIsoOfCompatiblePair e φ n).hom
        ≫ groupHomology.map e.symm.toMonoidHom
            (resSymmResHom e B ≫ (Rep.resFunctor e.symm.toMonoidHom).map φ.hom) n
      = 𝟙 (groupHomology A n) := by
    rw [groupHomologyIsoOfCompatiblePair_hom, ← groupHomology.map_comp,
      show (𝟙 (groupHomology A n)) = groupHomology.map (MonoidHom.id H₁) (𝟙 A) n from
        (groupHomology.map_id (A := A) (n := n)).symm]
    refine groupHomology.map_congr ?_ ?_ n
    · exact MonoidHom.ext fun x => e.symm_apply_apply x
    · -- Underlying-linear-map computation: `φ.hom ∘ id ∘ φ.inv = id`.
      rw [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap, Rep.hom_comp_toLinearMap,
        Rep.resMap_hom_toLinearMap, resSymmResHom_hom_toLinearMap]
      have h := congrArg (fun m : A ⟶ A => m.hom.toLinearMap) φ.inv_hom_id
      rw [Rep.hom_comp_toLinearMap] at h
      simpa [LinearMap.comp_id] using h
  exact ((groupHomologyIsoOfCompatiblePair e φ n).hom_comp_eq_id.mp key).symm

/-- **The negative-degree Tate compatible-pair transport through the homology duality.**
For a group isomorphism `e : H₁ ≃* H₂` and a compatible coefficient isomorphism
`φ : Rep.res e.toMonoidHom B ≅ A`, in degree `m = -(n+1)` the Tate transport
`tateCohomologyIsoOfCompatiblePair e φ m` is, read through `tateNegIsoHomology`, the inverse of
the compatible-pair homology isomorphism `groupHomologyIsoOfCompatiblePair e φ n`. -/
theorem tateCohomologyIsoOfCompatiblePair_hom_eq_negIso {k : Type u} [CommRing k]
    {H₁ H₂ : Type u} [Group H₁] [Group H₂] [Finite H₁] [Finite H₂] (e : H₁ ≃* H₂)
    {A : Rep k H₁} {B : Rep k H₂} (φ : Rep.res e.toMonoidHom B ≅ A) (m : ℤ) (n : ℕ)
    (hmn : m = -(n + 1)) [NeZero n] :
    (tateCohomologyIsoOfCompatiblePair e φ m).hom
      = (tateNegIsoHomology B m n hmn).hom
        ≫ (groupHomologyIsoOfCompatiblePair e φ n).inv
        ≫ (tateNegIsoHomology A m n hmn).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv, groupHomologyIsoOfCompatiblePair_inv_eq_map]
  exact tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology e φ m n hmn

section TateDeflationRestrictionFinite

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
  (A : Rep k G) (U : Subgroup G) [U.Normal] [Finite U]
  (K : Subgroup G) [Finite K]

/-- Degree-`0` clause of `deflation_comp_tateRes_layer` (`deflationTateZero`,
identity on `A^G`). Proof deferred to `profinite-cohom-18-2-4-1-1-1-1`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — deflation/inf_res square, i = 0
theorem deflation_comp_tateRes_layer_zero (i : ℤ) (hi : i ≤ 0) (h0 : i = 0) :
    haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
    deflation A U i hi
        ≫ tateRes (Rep.quotientToInvariants A U) (corLayerSubgroup K U) i
        ≫ (tateCohomologyIsoOfCompatiblePair (corLayerEquiv K U)
            (tateLayerRelabelIso A K) i).hom
        ≫ (_root_.tateCohomologyFunctor i).map fixedInclRes
      = tateRes A K i ≫ deflation (Rep.res K.subtype A) (U.subgroupOf K) i hi := by
  subst h0
  -- Rewrite both `deflation`s at `i = 0` into `deflationTateZero`.
  rw [deflation_apply_zero A U hi,
    deflation_apply_zero (Rep.res K.subtype A) (U.subgroupOf K) hi]
  -- `tateZeroπ A` is surjective, hence an epimorphism, so it suffices to compare
  -- the two composites after precomposing with it; each leg is then replaced by
  -- its degree-0 `tateZeroπ`-form (an invariants map).
  have : Epi (tateZeroπ A) := by
    rw [ModuleCat.epi_iff_surjective]; exact tateZeroπ_surjective A
  rw [← cancel_epi (tateZeroπ A)]
  rw [reassoc_of% (tateZeroπ_comp_deflationTateZero A U),
    reassoc_of% (tateZeroπ_comp_tateRes (Rep.quotientToInvariants A U) (corLayerSubgroup K U)),
    reassoc_of% (tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair (corLayerEquiv K U)
      (tateLayerRelabelIso A K)),
    tateZeroπ_comp_tateCohomologyFunctor_map (fixedInclRes (A := A) (H := K) (U := U)),
    reassoc_of% (tateZeroπ_comp_tateRes A K),
    tateZeroπ_comp_deflationTateZero (Rep.res K.subtype A) (U.subgroupOf K)]
  -- Both sides are now `ofHom (…) ≫ tateZeroπ (Rep.quotientToInvariants (Rep.res K.subtype A) …)`.
  -- Merge the coefficient legs into one invariants map on each side.
  simp only [← Category.assoc, ← ModuleCat.ofHom_comp]
  -- The two merged invariants maps `A^G → (A^{K∩U})^{K/(K∩U)}` coincide
  -- on underlying vectors: every leg is the identity/inclusion, and the relabel leg is
  -- rewritten through its elementwise API `tateLayerRelabelIso_hom_hom_apply`.
  refine congrArg (fun f => ModuleCat.ofHom f ≫ _) (LinearMap.ext fun x => ?_)
  apply Subtype.ext
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, coeffInvariantsMap_coe,
    compatibleInvariantsMap_coe, tateLayerRelabelIso_hom_hom_apply]
  rfl

omit [Finite ↥U] in
/-- **Repartition of the refined `K`-coset blocks.**  Summing `refinedBlock` over the
double cosets recovers the full sum over the right cosets of `K`: the fibers of
`corLayerRefine` partition `rightCosets K`.  `refinedBlock` enumerates its fibers with
`DoubleCosetMatching`'s private `Fintype` instance and the reindexing `key` with this file's
(both reduce to `Fintype.ofFinite`, so the per-coset `rw [refinedBlock]` closes). -/
theorem sum_refinedBlock_eq (x : A.V) :
    ∑ c : rightCosets (corLayerSubgroup K U), refinedBlock A K U c x
      = ∑ q : rightCosets K, normEndo (Rep.res K.subtype A) (U.subgroupOf K)
          (A.ρ (Quotient.out q) x) := by
  have key : ∑ c : rightCosets (corLayerSubgroup K U),
        ∑ q : {q : rightCosets K // corLayerRefine K U q = corLayerRightCosetEquiv K U c},
          normEndo (Rep.res K.subtype A) (U.subgroupOf K)
            (A.ρ (Quotient.out (q : rightCosets K)) x)
      = ∑ q : rightCosets K, normEndo (Rep.res K.subtype A) (U.subgroupOf K)
          (A.ρ (Quotient.out q) x) := by
    rw [Equiv.sum_comp (corLayerRightCosetEquiv K U)
        (fun d => ∑ q : {q : rightCosets K // corLayerRefine K U q = d},
          normEndo (Rep.res K.subtype A) (U.subgroupOf K)
            (A.ρ (Quotient.out (q : rightCosets K)) x))]
    rw [← Fintype.sum_sigma'
        (fun (d : rightCosets (K ⊔ U))
            (q : {q : rightCosets K // corLayerRefine K U q = d}) =>
          normEndo (Rep.res K.subtype A) (U.subgroupOf K)
            (A.ρ (Quotient.out (q : rightCosets K)) x))]
    exact Fintype.sum_bijective (Equiv.sigmaFiberEquiv (corLayerRefine K U))
      (Equiv.sigmaFiberEquiv (corLayerRefine K U)).bijective _ _ (fun _ => rfl)
  rw [← key]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [refinedBlock]

omit [Finite ↥K] in
/-- **Underlying value of the left composite of the degree-`(-1)` square**: coefficient norm
`N_U`, restriction/relabel to the layer and the coefficient inclusion send `x` to
`∑_c A.ρ(g_c)(N_U x)` in `A.V`. -/
theorem coeffMapNormKer_relabel_res_coeffNormNormKer_coe (x : normKer A) :
    (((coeffMapNormKer (fixedInclRes (A := A) (H := K) (U := U))
          (compatibleNormKerMap (corLayerEquiv K U) (tateLayerRelabelIso A K)
            (resNormKerMap (Rep.quotientToInvariants A U) (corLayerSubgroup K U)
              (coeffNormNormKer A U x))))
        : (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)).V) : A.V)
      = ∑ c : rightCosets (corLayerSubgroup K U),
          A.ρ (corLayerLiftToG K U c) (normEndo A U (x : A.V)) := by
  have hincl : ∀ w : (Rep.quotientToInvariants A U).V,
      ((fixedInclRes (A := A) (H := K) (U := U)).hom w : A.V) = (w : A.V) :=
    fun _ => rfl
  have hres : (↑(resNormKerMap (Rep.quotientToInvariants A U) (corLayerSubgroup K U)
        (coeffNormNormKer A U x)) : (Rep.quotientToInvariants A U).V)
        = ∑ c : rightCosets (corLayerSubgroup K U),
            (Rep.quotientToInvariants A U).ρ (Quotient.out c)
              (↑(coeffNormNormKer A U x) : (Rep.quotientToInvariants A U).V) := by
    rw [resNormKerMap_coe (Rep.quotientToInvariants A U) (corLayerSubgroup K U)
      (coeffNormNormKer A U x)]
    congr 1
    exact congrArg _ (Subsingleton.elim _ _)
  rw [coeffMapNormKer_coe, compatibleNormKerMap_coe, tateLayerRelabelIso_hom_hom_apply,
    hincl, hres,
    AddSubmonoidClass.coe_finsetSum]
  apply Finset.sum_congr rfl
  intro c _
  have hc : (Quotient.out c : G ⧸ U) = ((corLayerLiftToG K U c : G) : G ⧸ U) := by
    rw [corLayerLiftToG]; exact (Quotient.out_eq _).symm
  rw [hc, fixedRep_rho_coe, coeffNormNormKer_coe]

/-- **The mod-augmentation crux of the degree-`(-1)` square.**  The two composite
norm-kernel maps (coefficient norm `N_U`, restriction/relabel to the layer, coefficient
inclusion; versus restriction to `K`, then the layer norm `N_{K∩U}`) agree modulo the target
augmentation submodule: they are coset sums over independently chosen transversals, and
changing a representative changes a summand by an element `(A.ρ k - 1)(…)` of it. -/
theorem deflation_tateRes_negOne_sub_mem (x : normKer A) :
    (coeffMapNormKer (fixedInclRes (A := A) (H := K) (U := U))
        (compatibleNormKerMap (corLayerEquiv K U) (tateLayerRelabelIso A K)
          (resNormKerMap (Rep.quotientToInvariants A U) (corLayerSubgroup K U)
            (coeffNormNormKer A U x))))
      - coeffNormNormKer (Rep.res K.subtype A) (U.subgroupOf K) (resNormKerMap A K x)
    ∈ (Representation.Coinvariants.ker
          (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)).ρ).comap
        (normKer (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).subtype := by
  classical
  -- Membership in the augmentation kernel, transported through the injective
  -- inclusion `A^{U∩K} ↪ A.V`: it suffices to prove the underlying `A.V`-value
  -- lies in `augIC`.
  have hconv : ∀ w : (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)).V,
      ((w : A.V) ∈ augIC A K U) →
        w ∈ Representation.Coinvariants.ker
            (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)).ρ := by
    intro w hw
    rw [augIC, Submodule.mem_map] at hw
    obtain ⟨z, hz, hzeq⟩ := hw
    have hzw : z = w := by
      apply Subtype.ext
      simpa using hzeq
    rwa [hzw] at hz
  -- Underlying-`A.V` value of the LHS composite: `∑_c A.ρ(g_c)(N_U x)`.
  have hLHS := coeffMapNormKer_relabel_res_coeffNormNormKer_coe A U K x
  -- Underlying-`A.V` value of the RHS composite: `∑_c refinedBlock c x`.
  have hRHS :
      (((coeffNormNormKer (Rep.res K.subtype A) (U.subgroupOf K) (resNormKerMap A K x))
          : (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)).V) : A.V)
        = ∑ c : rightCosets (corLayerSubgroup K U), refinedBlock A K U c (x : A.V) := by
    rw [coeffNormNormKer_coe]
    have hq : (↑(resNormKerMap A K x) : (Rep.res K.subtype A).V)
        = ∑ q : rightCosets K, A.ρ (Quotient.out q) (x : A.V) := by
      rw [resNormKerMap_coe A K x]
      congr 1
      exact congrArg _ (Subsingleton.elim _ _)
    rw [hq, map_sum]
    exact (sum_refinedBlock_eq A U K (x : A.V)).symm
  -- Assemble: the `A.V`-difference is a sum of per-coset generators in `augIC`.
  apply hconv
  rw [map_sub, AddSubgroupClass.coe_sub, Submodule.subtype_apply, Submodule.subtype_apply,
    hLHS, hRHS, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ (fun c _ => perCoset_match A K U c (x : A.V))

/-- **The `Submodule.mapQ` composite identity of the degree-`(-1)` square**, on the
norm-kernel / augmentation quotients: every leg is a `mapQ`, so the composite acts on
representatives by the composite norm-kernel map, and the two representatives agree modulo
the target augmentation submodule (`deflation_tateRes_negOne_sub_mem`). -/
theorem deflation_tateRes_negOne_mapQ :
    ModuleCat.ofHom (Submodule.mapQ _ _ (coeffNormNormKer A U)
          (coeffNormNormKer_augmentation_le A U))
        ≫ ModuleCat.ofHom (Submodule.mapQ _ _
            (resNormKerMap (Rep.quotientToInvariants A U) (corLayerSubgroup K U))
            (resNormKerMap_augmentation_le (Rep.quotientToInvariants A U) (corLayerSubgroup K U)))
        ≫ ModuleCat.ofHom (Submodule.mapQ _ _
            (compatibleNormKerMap (corLayerEquiv K U) (tateLayerRelabelIso A K))
            (compatibleNormKerMap_augmentation_le (corLayerEquiv K U)
              (tateLayerRelabelIso A K)))
        ≫ ModuleCat.ofHom (Submodule.mapQ _ _
            (coeffMapNormKer (fixedInclRes (A := A) (H := K) (U := U)))
            (coeffMapNormKer_augmentation_le (fixedInclRes (A := A) (H := K) (U := U))))
      = ModuleCat.ofHom (Submodule.mapQ _ _ (resNormKerMap A K)
            (resNormKerMap_augmentation_le A K))
        ≫ ModuleCat.ofHom (Submodule.mapQ _ _
            (coeffNormNormKer (Rep.res K.subtype A) (U.subgroupOf K))
            (coeffNormNormKer_augmentation_le (Rep.res K.subtype A) (U.subgroupOf K))) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    Submodule.mapQ_apply]
  rw [Submodule.Quotient.eq]
  exact deflation_tateRes_negOne_sub_mem A U K x

/-- Degree-`(-1)` clause of `deflation_comp_tateRes_layer` (`deflationTateNegOne`,
coefficient norm `N_U`). Proof deferred to `profinite-cohom-18-2-4-1-1-1-2`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — deflation/inf_res square, i = -1
theorem deflation_comp_tateRes_layer_negOne (i : ℤ) (hi : i ≤ 0) (hm1 : i = -1) :
    haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
    deflation A U i hi
        ≫ tateRes (Rep.quotientToInvariants A U) (corLayerSubgroup K U) i
        ≫ (tateCohomologyIsoOfCompatiblePair (corLayerEquiv K U)
            (tateLayerRelabelIso A K) i).hom
        ≫ (_root_.tateCohomologyFunctor i).map fixedInclRes
      = tateRes A K i ≫ deflation (Rep.res K.subtype A) (U.subgroupOf K) i hi := by
  subst hm1
  -- Reduce both `deflation`s at `i = -1` to `deflationTateNegOne`.
  rw [deflation_apply_negOne A U hi,
    deflation_apply_negOne (Rep.res K.subtype A) (U.subgroupOf K) hi]
  -- The conjugation bridges for the non-deflation factors: each, conjugated through
  -- the degree-`(-1)` presentation `modifiedHomologyZeroIsoTateNegOne`, is a
  -- `Submodule.mapQ` on the norm-kernel / augmentation quotients.  We isolate each
  -- factor as `M(src).inv ≫ mapQ ≫ M(tgt).hom` (the `deflationTateNegOne`s are already
  -- in that shape by definition).
  have cres := tateRes_negOne_conj (Rep.quotientToInvariants A U) (corLayerSubgroup K U)
  have crel := tateCohomologyIsoOfCompatiblePair_negOne_conj
    (corLayerEquiv K U) (tateLayerRelabelIso A K)
  have ccoeff := tateNegOne_coeffMap_conj (fixedInclRes (A := A) (H := K) (U := U))
  have cresK := tateRes_negOne_conj A K
  have hres := (Iso.comp_inv_eq _).1 ((Iso.eq_inv_comp _).2 cres)
  rw [Category.assoc] at hres
  have hrel := (Iso.comp_inv_eq _).1 ((Iso.eq_inv_comp _).2 crel)
  rw [Category.assoc] at hrel
  have hcoeff := (Iso.comp_inv_eq _).1 ((Iso.eq_inv_comp _).2 ccoeff)
  rw [Category.assoc] at hcoeff
  have hresK := (Iso.comp_inv_eq _).1 ((Iso.eq_inv_comp _).2 cresK)
  rw [Category.assoc] at hresK
  have hPQ := deflation_tateRes_negOne_mapQ A U K
  -- Precompose with `M(A).hom` (epi); unfold every factor into `M.inv ≫ mapQ ≫ M.hom`
  -- form and telescope all interior presentation isos (`erw`, defeq-tolerant across
  -- the quotient / `modifiedHomologyZero` boundary).  What remains is `hPQ`, with a
  -- trailing `M(A^{K∩U}).hom` reappended.
  refine (cancel_epi (modifiedHomologyZeroIsoTateNegOne A).hom).mp ?_
  rw [hres, hrel, hcoeff, hresK, deflationTateNegOne, deflationTateNegOne]
  simp only [Category.assoc]
  rw [Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
  have hfinal := hPQ =≫ (modifiedHomologyZeroIsoTateNegOne
    (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).hom
  simp only [Category.assoc] at hfinal ⊢
  exact hfinal

/-- Degrees `i ≤ -2` clause of `deflation_comp_tateRes_layer` (`deflationTateNeg`,
homology-duality). Proof deferred to `profinite-cohom-18-2-4-1-1-1-3`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — deflation/inf_res square, i ≤ -2
theorem deflation_comp_tateRes_layer_neg (i : ℤ) (hi : i ≤ 0) (hi2 : i ≤ -2) :
    haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
    deflation A U i hi
        ≫ tateRes (Rep.quotientToInvariants A U) (corLayerSubgroup K U) i
        ≫ (tateCohomologyIsoOfCompatiblePair (corLayerEquiv K U)
            (tateLayerRelabelIso A K) i).hom
        ≫ (_root_.tateCohomologyFunctor i).map fixedInclRes
      = tateRes A K i ≫ deflation (Rep.res K.subtype A) (U.subgroupOf K) i hi := by
  -- Length (~60 lines): necessary — each of the six factors of the square (two deflations,
  -- two restrictions, the relabel, the coefficient inclusion) is translated through the
  -- Tate↔homology duality `tateNegIsoHomology` once, then the duality isos cancel and the
  -- homology-level square `deflationHomology_comp_homologyRes_layer` closes.  The one
  -- factor translation that is general (the compatible-pair relabel) is extracted as
  -- `tateCohomologyIsoOfCompatiblePair_hom_eq_negIso`; the others are one-line
  -- instantiations of existing lemmas.  Not circular, no construction to fix.
  -- Degree data `i = -(n+1)`, `n ≥ 1`.
  obtain ⟨n, hmn⟩ : ∃ n : ℕ, i = -((n : ℤ) + 1) :=
    ⟨(-i - 1).toNat, by
      have hcast : ((-i - 1).toNat : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
      push_cast [hcast]; omega⟩
  have : NeZero n := ⟨by omega⟩
  -- Tate restriction to `corLayerSubgroup K U`, read as `homologyRes`.
  have hRes1 : tateRes (Rep.quotientToInvariants A U) (corLayerSubgroup K U) i
      = (tateNegIsoHomology (Rep.quotientToInvariants A U) i n hmn).hom
        ≫ homologyRes (Rep.quotientToInvariants A U) (corLayerSubgroup K U) n
        ≫ (tateNegIsoHomology
            (Rep.res (corLayerSubgroup K U).subtype (Rep.quotientToInvariants A U)) i n
              hmn).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact (tateNegIsoHomology_comp_homologyRes (Rep.quotientToInvariants A U)
      (corLayerSubgroup K U) i n hmn).symm
  -- Tate restriction to `K`, read as `homologyRes`.
  have hResK : tateRes A K i
      = (tateNegIsoHomology A i n hmn).hom ≫ homologyRes A K n
        ≫ (tateNegIsoHomology (Rep.res K.subtype A) i n hmn).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact (tateNegIsoHomology_comp_homologyRes A K i n hmn).symm
  -- Group-relabel transport, read as the compatible-pair homology iso (its `.inv`).
  have hT := tateCohomologyIsoOfCompatiblePair_hom_eq_negIso (corLayerEquiv K U)
    (tateLayerRelabelIso A K) i n hmn
  -- Coefficient inclusion `A^U ↪ A^{K∩U}`, read off by coefficient naturality.
  have natf := (TateCohomology.isoGroupHomology (R := k)
      (G := K ⧸ U.subgroupOf K) i n hmn).hom.naturality (fixedInclRes (A := A) (H := K) (U := U))
  have hIncl : (_root_.tateCohomologyFunctor i).map (fixedInclRes (A := A) (H := K) (U := U))
      = (tateNegIsoHomology
            (Rep.res (restrictionQuotientMap K U) (Rep.quotientToInvariants A U)) i n hmn).hom
        ≫ groupHomology.map (MonoidHom.id (K ⧸ U.subgroupOf K))
            (fixedInclRes (A := A) (H := K) (U := U)) n
        ≫ (tateNegIsoHomology
            (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)) i n hmn).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, ← groupHomology.functor_map]
    exact natf
  -- Post-compose with the target duality iso (a mono) so the trailing
  -- `tateNegIsoHomology.inv` factors cancel and the tail becomes pure `groupHomology`.
  rw [← cancel_mono (tateNegIsoHomology
    (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)) i n hmn).hom]
  -- Substitute all six factors and cancel the `tateNegIsoHomology` inverse–hom pairs.
  rw [deflation_apply_neg A U i hi n hmn, deflationTateNeg_eq A U i n hmn,
    deflation_apply_neg (Rep.res K.subtype A) (U.subgroupOf K) i hi n hmn,
    deflationTateNeg_eq (Rep.res K.subtype A) (U.subgroupOf K) i n hmn,
    hRes1, hT, hIncl, hResK]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  -- Close with the homology-level deflation/restriction square across the `K/U` layer,
  -- rewriting its coefficient functor map to the `groupHomology.map (id)` form used above.
  have hsq := deflationHomology_comp_homologyRes_layer A U K n
  simp only [groupHomology.functor_map] at hsq
  rw [Iso.cancel_iso_hom_left]
  exact hsq

/-- **Tate restriction commutes with deflation** (finite group, `i ≤ 0`) — the
deflation / negative-degree (Tate) analogue of `foundations:change-compat`
clause (3) `inf_res`.

For a finite group `G`, `A : Rep k G`, a normal subgroup `U ⊴ G` and a subgroup
`K ≤ G`, the square

```
deflation A U ≫ tateRes to corLayerSubgroup K U ≫ relabel ≫ (A^U ↪ A^{K∩U})
  = tateRes A K ≫ deflation (A|_K) (U.subgroupOf K)
```

commutes on Tate cohomology, for `i ≤ 0`. The left composite is precisely the
finite-layer `tateLayerRes` construction; the group relabel is
`tateCohomologyIsoOfCompatiblePair (corLayerEquiv K U) (tateLayerRelabelIso A K)`
(second isomorphism theorem `K/(K∩U) ≃* corLayerSubgroup K U`), and the
coefficient inclusion is `fixedInclRes` (`A^U ↪ A^{K∩U}`).

The proof splits by the three degree clauses of `deflation`; see the per-degree
helper lemmas below (`deflation_comp_tateRes_layer_zero`,
`deflation_comp_tateRes_layer_negOne`, `deflation_comp_tateRes_layer_neg`). -/
-- blueprint.tex profinite-cohom:functor-limit (b) — deflation analogue of inf_res, i ≤ 0
theorem deflation_comp_tateRes_layer (i : ℤ) (hi : i ≤ 0) :
    haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
    deflation A U i hi
        ≫ tateRes (Rep.quotientToInvariants A U) (corLayerSubgroup K U) i
        ≫ (tateCohomologyIsoOfCompatiblePair (corLayerEquiv K U)
            (tateLayerRelabelIso A K) i).hom
        ≫ (_root_.tateCohomologyFunctor i).map fixedInclRes
      = tateRes A K i ≫ deflation (Rep.res K.subtype A) (U.subgroupOf K) i hi := by
  -- Split the unified deflation family into its three degree clauses:
  -- `i = 0`, `i = -1`, and `i ≤ -2` (see `deflation`'s `by_cases` definition).
  rcases lt_or_eq_of_le hi with hlt | h0
  · have hle1 : i ≤ -1 := by omega
    rcases lt_or_eq_of_le hle1 with hlt2 | hm1
    · exact deflation_comp_tateRes_layer_neg A U K i hi (by omega)
    · exact deflation_comp_tateRes_layer_negOne A U K i hi hm1
  · exact deflation_comp_tateRes_layer_zero A U K i hi h0

end TateDeflationRestrictionFinite

end ContinuousCohomology
