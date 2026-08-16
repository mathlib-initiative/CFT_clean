/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.CompleteStandardComplex
import CFT.Foundations.StandardComplexGroupIso
import CFT.Foundations.DualStandardComplexGroupIso

-- Route P (gate p15-finite-refactor-1-6-1): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary.
attribute [local instance] Fintype.ofFinite

/-!
# Foundations: group-relabel chain iso of the complete standard resolution

blueprint.tex `foundations:tate-def` (Def. 1.11); `foundations:tate-cor-res`
(Prop. 1.20).

For a group isomorphism `e : G₁ ≃* G₂` (finite groups), the two-sided complete
standard resolution `completeStandardComplex k G : ChainComplex (Rep k G) ℤ`
(glued from the positive half `Rep.standardComplex k G` and the negative half
`dualStandardComplex k G` across the norm seam `∂₀ = ε ≫ μ`) is functorial along
`e`: relabeling the group by `e` induces a `k[G₁]`-linear chain isomorphism

  `(Rep.resFunctor e.toMonoidHom).mapHomologicalComplex _ |>.obj
      (completeStandardComplex k G₂) ≅ completeStandardComplex k G₁`.

This assembles the positive-half relabel iso
`CFT.Foundations.relabelStandardComplex` (`StandardComplexGroupIso.lean`) and the
negative-half relabel iso `CFT.Foundations.relabelDualStandardComplex`
(`DualStandardComplexGroupIso.lean`) across the norm seam.  Away from the seam the
commutation is inherited degreewise from the two half relabel chain maps; at the
seam `∂₀ = ε ≫ μ` it is the **norm-seam invariance** under relabeling — the
positive-half reindexing carries the `G₁`-augmentation/coaugmentation seam onto
the `e`-transport of the `G₂`-seam (`relabelCompleteSeamSquare`).

## Main definitions

* `CFT.Foundations.relabelCompleteStandardComplexHom e` — the assembled chain map.
* `CFT.Foundations.relabelCompleteStandardComplex e` — the chain isomorphism.

Direction: transport of side `G₂` to side `G₁`, matching the two half relabel
isos and the direction the complete-resolution comparison consumes.
-/

open CategoryTheory

universe u

namespace CFT.Foundations

variable {k : Type u} [CommRing k] {G₁ G₂ : Type u} [Group G₁] [Group G₂]
variable [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂]

/-- The augmentation covector `ε_G = (completeAugmentation k G).hom.toLinearMap`
(the sum-of-coordinates functional on `X₀ = k[G]`) is `Module.Basis.toDual`
(dual-basis map for `Finsupp.basisSingleOne`) applied to the **norm element**
`N_G = ∑_{s} δ_s ∈ k[G^1]`.  Indeed `ε_G(δ_j) = 1 = ∑_s [s = j] = (toDual N_G)(δ_j)`.

This identifies the augmentation covector, which lives in the internal-hom
target of the norm seam, with a `toDual` image, so that the negative-half
reindexing `resDualDiagCongr` (a conjugation of `resDiagCongr` through the
self-duality `dualStandardComplex_xIso`) can be computed on it. -/
lemma completeAugmentation_toLinearMap_eq_toDual
    (G : Type u) [Group G] [Finite G] [DecidableEq G] :
    (completeAugmentation k G).hom.toLinearMap
      = (Finsupp.basisSingleOne (ι := Fin 1 → G) (R := k)).toDual
          (∑ s : Fin 1 → G, Finsupp.single s 1) := by
  refine Finsupp.lhom_ext' fun (j : Fin 1 → G) => LinearMap.ext_ring ?_
  have hL : (completeAugmentation k G).hom.toLinearMap (Finsupp.single j (1 : k)) = 1 := by
    simp only [completeAugmentation]
    change Finsupp.linearCombination k (fun _ => (1 : k)) (Finsupp.single j 1) = 1
    rw [Finsupp.linearCombination_single, smul_eq_mul, mul_one]
  have hR : (Finsupp.basisSingleOne (ι := Fin 1 → G) (R := k)).toDual
        (∑ s : Fin 1 → G, Finsupp.single s 1) (Finsupp.single j 1) = 1 := by
    rw [map_sum, LinearMap.sum_apply]
    simp only [toDual_single_single]
    rw [Finset.sum_ite_eq' Finset.univ j (fun _ => (1 : k))]
    simp
  -- Compare the two functionals on the basis vector `single j 1` (using `X₀.V`
  -- ≡ `(Fin 1 → G) →₀ k` definitionally).
  change (completeAugmentation k G).hom.toLinearMap (Finsupp.single j 1)
      = (Finsupp.basisSingleOne (ι := Fin 1 → G) (R := k)).toDual
          (∑ s : Fin 1 → G, Finsupp.single s 1) (Finsupp.single j 1)
  rw [hL, hR]

/-- **Norm-covector transport.**  The negative-half degree-`0` reindexing
`resDualDiagCongr e 0` carries the `G₂`-augmentation covector `ε_{G₂}` onto the
`G₁`-augmentation covector `ε_{G₁}`.  Expressing each covector as `toDual` of the
norm element and unfolding `resDualDiagCongr` as a conjugation of `resDiagCongr`
through the self-duality `dualStandardComplex_xIso`, this is the invariance of the
norm element under reindexing the group by the bijection `e` (cf. `norm_res`). -/
lemma relabelCompleteSeamSquare_norm_covector (e : G₁ ≃* G₂) :
    (resDualDiagCongr e 0).hom.hom.toLinearMap ((completeAugmentation k G₂).hom.toLinearMap)
      = (completeAugmentation k G₁).hom.toLinearMap := by
  rw [resDualDiagCongr_hom, Rep.hom_comp_toLinearMap, Rep.hom_comp_toLinearMap,
    Rep.res_map_hom_toLinearMap]
  simp only [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply]
  -- Step 1: the forward `xIso` for `G₂` sends the covector to `toDualEquiv.symm`
  -- of it, whereupon the covector can be safely expanded to `toDual N₂`.
  erw [dualStandardComplex_xIso_hom_hom_apply]
  rw [completeAugmentation_toLinearMap_eq_toDual (k := k) G₂,
    ← Module.Basis.toDualEquiv_apply, LinearEquiv.symm_apply_apply]
  -- Step 2: reindex the norm element along `e` (`relabelPi e 1` is a bijection).
  rw [map_sum,
    Fintype.sum_equiv (relabelPi e (0 + 1))
      (fun s => (resDiagCongr e (0 + 1)).hom.hom (Finsupp.single s (1 : k)))
      (fun t => Finsupp.single t (1 : k))
      (fun s => resDiagCongr_hom_single e (0 + 1) s 1)]
  -- Step 3: the inverse `xIso` for `G₁` sends `N₁` to `toDual N₁`.
  erw [dualStandardComplex_xIso_inv_hom_apply]
  rw [completeAugmentation_toLinearMap_eq_toDual (k := k) G₁]

/-- **Norm-seam invariance under relabeling.**  The positive-half degree-`0`
reindexing `resDiagCongr e 1` carries the `G₁`-norm seam `∂₀ = ε ≫ μ` onto the
`e`-transport of the `G₂`-norm seam, landing in the negative-half degree-`0`
reindexing `resDualDiagCongr e 0`:

  `(resDiagCongr e 1).hom ≫ completeSeam k G₁
      = F.map (completeSeam k G₂) ≫ (resDualDiagCongr e 0).hom`,  `F = res e`.

Both sides are the norm/augmentation seam, invariant under relabeling by the
bijection `e` (cf. `norm_res` for the Tate-complex analogue): the augmentation
`ε` is the sum-of-coordinates covector, unchanged under reindexing the group by a
bijection, and the coaugmentation `μ` is its `k`-linear transpose.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
theorem relabelCompleteSeamSquare (e : G₁ ≃* G₂) :
    (resDiagCongr e 1).hom ≫ completeSeam k G₁
      = (Rep.resFunctor e.toMonoidHom).map (completeSeam k G₂)
          ≫ (resDualDiagCongr e 0).hom := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  refine Finsupp.lhom_ext' fun (c : Fin 1 → G₂) => LinearMap.ext_ring ?_
  -- Both sides applied to the generator `single c 1` (using `standardComplex.X 0`
  -- ≡ `ofMulAction` and `res` ≡ identity on underlying maps, all definitional).
  change (completeSeam k G₁).hom.toLinearMap
      ((resDiagCongr e 1).hom.hom.toLinearMap (Finsupp.single c (1 : k)))
    = (resDualDiagCongr e 0).hom.hom.toLinearMap
        ((completeSeam k G₂).hom.toLinearMap (Finsupp.single c (1 : k)))
  -- Rewrite the positive-half reindexing on the generator `single c 1`.
  have hres : (resDiagCongr e 1).hom.hom.toLinearMap (Finsupp.single c (1 : k))
      = (Finsupp.single (relabelPi e 1 c) 1 : ((Rep.standardComplex k G₁).X 0)) := by
    rw [Representation.IntertwiningMap.toLinearMap_apply]
    exact resDiagCongr_hom_single e 1 c 1
  rw [hres, completeSeam_hom_single, completeSeam_hom_single, one_smul, one_smul]
  -- Remaining goal: `ε_{G₁} = (resDualDiagCongr e 0) ε_{G₂}`, the norm-covector
  -- transport, which is `key`.
  exact (relabelCompleteSeamSquare_norm_covector e).symm

/-! ## Covering the identity augmentation

The relabel chain iso `relabelCompleteStandardComplex e` covers the identity
augmentation: its degree-`0` and degree-`(-1)` components fit into the two
covering squares of `CompleteResolution.Covers`
(`CFT/Foundations/CompleteResolutionComparison.lean`), where the augmentation
`ε` and coaugmentation `μ` on the two sides are identified through the canonical
iso `resTrivialIso e : res e (trivial k G₂ k) ≅ trivial k G₁ k`.

We state the two squares as standalone lemmas: the abstract
`CompleteResolution.Covers` predicate additionally requires a
`CompleteResolution k G₁` structure on the `e`-transport
`(res e).obj (completeStandardComplex k G₂)`, which is not yet available as a
transported resolution object (follow-up).

blueprint.tex `foundations:tate-def` (Def. 1.11); `foundations:tate-cor-res`
(Prop. 1.20). -/

/-- **The canonical identification `res e (trivial k G₂ k) ≅ trivial k G₁ k`.**
Restricting the trivial `G₂`-representation on `k` along `e : G₁ ≃* G₂` yields the
trivial `G₁`-representation on `k`: the action is trivial on both sides, so the
underlying `k`-module identity is `G₁`-equivariant.  Definitionally this is the
identity iso (`Representation.trivial` is the trivial monoid hom `1`, and
`1.comp e.toMonoidHom = 1`). -/
-- blueprint.tex foundations:tate-def (Def. 1.11)
noncomputable def resTrivialIso (e : G₁ ≃* G₂) :
    (Rep.resFunctor e.toMonoidHom).obj (Rep.trivial k G₂ k) ≅ Rep.trivial k G₁ k :=
  Iso.refl _

/-- The **all-ones vector** `∑_c single c 1 ∈ k[Fin 1 → G]` (the sum of all
standard basis vectors), the self-dual counterpart of the augmentation covector
`ε = ∑_s δ_s` under `Rep.ofMulActionDualIso`. -/
noncomputable def allOnes (k G : Type u) [CommRing k] [Group G] [Finite G]
    [DecidableEq G] : (Fin 1 → G) →₀ k :=
  ∑ c : (Fin 1 → G), Finsupp.single c 1

/-- Applying a `Rep`-isomorphism's inverse to the image of a vector under its
forward map returns the vector. -/
private theorem iso_inv_hom_apply {A B : Rep k G₁} (i : A ≅ B) (v : A) :
    i.inv.hom (i.hom.hom v) = v := by
  have h : Rep.Hom.hom (i.hom ≫ i.inv) v = Rep.Hom.hom (𝟙 A) v := by rw [i.hom_inv_id]
  simpa using h

/-- **The dual of the all-ones vector is the augmentation covector.**  Under the
self-duality `Rep.ofMulActionDualIso` (`Module.Basis.toDual` for the standard
basis), the all-ones vector `∑_c single c 1` maps to the augmentation
(sum-of-coordinates) covector `ε`. -/
theorem toDual_allOnes {G : Type u} [Group G] [Finite G] [DecidableEq G] :
    (Finsupp.basisSingleOne (ι := Fin 1 → G) (R := k)).toDual (allOnes k G)
      = (completeAugmentation k G).hom.toLinearMap := by
  rw [allOnes, map_sum]
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.coe_sum, Finset.sum_apply]
  have hc : ∀ c : Fin 1 → G, (Finsupp.basisSingleOne (ι := Fin 1 → G) (R := k)).toDual
      (Finsupp.single c 1) x = x c := by
    intro c
    have := (Finsupp.basisSingleOne (ι := Fin 1 → G) (R := k)).toDual_apply_right c x
    simpa [Finsupp.coe_basisSingleOne] using this
  simp only [hc]
  have haug : (completeAugmentation k G).hom.toLinearMap x = ∑ c, x c := by
    simp only [completeAugmentation]
    change Finsupp.linearCombination k (fun _ => (1 : k)) x = _
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    · simp
    · intro; simp
  exact haug.symm

/-- The degree-`0` reindexing `resDiagCongr e 1` (i.e. `lmapDomain (relabelPi e 1)`)
carries the all-ones vector for `G₂` onto the all-ones vector for `G₁`, since it
reindexes the standard basis along the bijection `relabelPi e 1`. -/
theorem lmapDomain_allOnes (e : G₁ ≃* G₂) :
    Finsupp.lmapDomain k k (relabelPi e 1) (allOnes k G₂) = allOnes k G₁ := by
  rw [allOnes, map_sum, allOnes]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact Equiv.sum_comp (relabelPi e 1) (fun t => Finsupp.single t (1 : k))

/-- **Augmentation covering square.**  The degree-`0` component
`(relabelStandardComplexHom e).f 0 = (resDiagCongr e 1).hom` of the relabel chain
iso carries the `G₁`-augmentation onto the `e`-transport of the `G₂`-augmentation,
identified through `resTrivialIso e`:

  `(resDiagCongr e 1).hom ≫ ε_{G₁}
      = (res e).map ε_{G₂} ≫ (resTrivialIso e).hom`.

The augmentation `ε` is the sum-of-coordinates covector, invariant under
reindexing the group by the bijection `e`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11); foundations:tate-cor-res (Prop. 1.20)
theorem relabelCompleteAugmentationSquare (e : G₁ ≃* G₂) :
    (resDiagCongr e 1).hom ≫ completeAugmentation k G₁
      = (Rep.resFunctor e.toMonoidHom).map (completeAugmentation k G₂)
          ≫ (resTrivialIso e).hom := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  refine Finsupp.lhom_ext' fun (c : Fin 1 → G₂) => LinearMap.ext_ring ?_
  have haug : ∀ {G : Type u} [Group G] [Finite G] [DecidableEq G] (d : Fin 1 → G) (a : k),
      (completeAugmentation k G).hom.toLinearMap (Finsupp.single d a) = a := by
    intro G _ _ _ d a
    simp only [completeAugmentation]
    change Finsupp.linearCombination k (fun _ => (1 : k)) (Finsupp.single d a) = a
    rw [Finsupp.linearCombination_single, smul_eq_mul, mul_one]
  rw [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.comp_apply, Finsupp.lsingle_apply]
  change (completeAugmentation k G₁).hom ((resDiagCongr e 1).hom.hom (Finsupp.single c (1 : k)))
      = (resTrivialIso e).hom.hom ((completeAugmentation k G₂).hom (Finsupp.single c (1 : k)))
  rw [resDiagCongr_hom_single]
  change (completeAugmentation k G₁).hom.toLinearMap (Finsupp.single (relabelPi e 1 c) 1)
      = (resTrivialIso e).hom.hom.toLinearMap
          ((completeAugmentation k G₂).hom.toLinearMap (Finsupp.single c (1 : k)))
  rw [haug, haug]
  rfl

/-- **The relabeled dual of the augmentation is the augmentation.**  The
degree-`(-1)` reindexing `resDualDiagCongr e 0` (the `k`-linear transpose of the
degree-`0` reindexing through the self-duality `dualStandardComplex_xIso`) carries
the `G₂`-augmentation covector `ε_{G₂}` onto `ε_{G₁}`: it is the transpose of
`lmapDomain_allOnes` via `toDual_allOnes`. -/
theorem resDualDiagCongr_augmentation (e : G₁ ≃* G₂) :
    (resDualDiagCongr e 0).hom.hom.toLinearMap
        ((completeAugmentation k G₂).hom.toLinearMap)
      = (completeAugmentation k G₁).hom.toLinearMap := by
  rw [resDualDiagCongr_hom]
  have hsymm : (dualStandardComplex_xIso k G₂ 0).hom.hom.toLinearMap
        ((completeAugmentation k G₂).hom.toLinearMap) = allOnes k G₂ := by
    rw [dualStandardComplex_xIso_hom, ← toDual_allOnes, ← Rep.ofMulActionDualIso_hom_hom_apply]
    exact iso_inv_hom_apply _ _
  change (dualStandardComplex_xIso k G₁ 0).inv.hom.toLinearMap
      ((resDiagCongr e 1).hom.hom.toLinearMap
        (((Rep.resFunctor e.toMonoidHom).map (dualStandardComplex_xIso k G₂ 0).hom).hom.toLinearMap
          ((completeAugmentation k G₂).hom.toLinearMap))) = _
  rw [Rep.res_map_hom_toLinearMap, hsymm,
    show (resDiagCongr e 1).hom.hom.toLinearMap (allOnes k G₂)
      = Finsupp.lmapDomain k k (relabelPi e 1) (allOnes k G₂) from rfl,
    lmapDomain_allOnes, dualStandardComplex_xIso_inv]
  change (Rep.ofMulActionDualIso (Fin 1 → G₁)).hom.hom (allOnes k G₁) = _
  rw [Rep.ofMulActionDualIso_hom_hom_apply, toDual_allOnes]

/-- The coaugmentation `μ = ε^*` sends `1 ∈ k` to the augmentation covector. -/
private theorem completeCoseam_one {G : Type u} [Group G] [Finite G] [DecidableEq G] :
    (completeCoseam k G).hom.toLinearMap (1 : k) = (completeAugmentation k G).hom.toLinearMap := by
  rw [completeCoseam_hom_smul_augmentation, one_smul]

/-- **Coaugmentation covering square.**  The degree-`(-1)` component
`(relabelDualStandardComplexHom e).f 0 = (resDualDiagCongr e 0).hom` of the
relabel chain iso carries the `e`-transport of the `G₂`-coaugmentation onto the
`G₁`-coaugmentation, identified through `resTrivialIso e`:

  `(resTrivialIso e).hom ≫ μ_{G₁}
      = (res e).map μ_{G₂} ≫ (resDualDiagCongr e 0).hom`.

This is the `k`-linear transpose of `relabelCompleteAugmentationSquare` through
the self-duality `dualStandardComplex_xIso`, i.e. `resDualDiagCongr_augmentation`
since the coaugmentation `μ` sends `1` to `ε`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11); foundations:tate-cor-res (Prop. 1.20)
theorem relabelCompleteCoaugmentationSquare (e : G₁ ≃* G₂) :
    (resTrivialIso e).hom ≫ completeCoseam k G₁
      = (Rep.resFunctor e.toMonoidHom).map (completeCoseam k G₂)
          ≫ (resDualDiagCongr e 0).hom := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  refine LinearMap.ext_ring ?_
  change (completeCoseam k G₁).hom.toLinearMap ((resTrivialIso e).hom.hom.toLinearMap (1 : k))
    = (resDualDiagCongr e 0).hom.hom.toLinearMap
        (((Rep.resFunctor e.toMonoidHom).map (completeCoseam k G₂)).hom.toLinearMap (1 : k))
  rw [Rep.res_map_hom_toLinearMap]
  change (completeCoseam k G₁).hom.toLinearMap (1 : k)
    = (resDualDiagCongr e 0).hom.hom.toLinearMap ((completeCoseam k G₂).hom.toLinearMap (1 : k))
  rw [completeCoseam_one, completeCoseam_one, resDualDiagCongr_augmentation]

/-- **The group-relabeling chain map of the complete standard resolution.**  For a
group isomorphism `e : G₁ ≃* G₂`, the positive-half reindexing maps
(`resDiagCongr e (n+1)`) and the negative-half reindexing maps
(`resDualDiagCongr e n`) assemble into a chain map from the `e`-restriction of
`completeStandardComplex k G₂` to `completeStandardComplex k G₁`.  Away from the
seam this is the degreewise commutation of the two half relabel chain maps; at
the seam it is `relabelCompleteSeamSquare`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11); foundations:tate-cor-res (Prop. 1.20)
noncomputable def relabelCompleteStandardComplexHom (e : G₁ ≃* G₂) :
    ((Rep.resFunctor e.toMonoidHom).mapHomologicalComplex _).obj
        (completeStandardComplex k G₂) ⟶ completeStandardComplex k G₁ where
  f
    | .ofNat n => (relabelStandardComplexHom e).f n
    | .negSucc n => (relabelDualStandardComplexHom e).f n
  comm' i j hij := by
    simp only [ComplexShape.down_Rel] at hij
    rcases i with (a | a) <;> rcases j with (b | b) <;>
      simp only [Int.negSucc_eq, Int.ofNat_eq_natCast] at hij
    · exact (relabelStandardComplexHom e).comm a b
    · obtain rfl : a = 0 := by omega
      obtain rfl : b = 0 := by omega
      exact relabelCompleteSeamSquare e
    · omega
    · exact (relabelDualStandardComplexHom e).comm a b

@[simp] lemma relabelCompleteStandardComplexHom_f_ofNat (e : G₁ ≃* G₂) (n : ℕ) :
    (relabelCompleteStandardComplexHom (k := k) e).f n = (relabelStandardComplexHom e).f n := rfl

@[simp] lemma relabelCompleteStandardComplexHom_f_negSucc (e : G₁ ≃* G₂) (n : ℕ) :
    (relabelCompleteStandardComplexHom (k := k) e).f (.negSucc n)
      = (relabelDualStandardComplexHom e).f n := rfl

instance relabelCompleteStandardComplexHom_f_isIso (e : G₁ ≃* G₂) (i : ℤ) :
    IsIso ((relabelCompleteStandardComplexHom (k := k) e).f i) := by
  rcases i with (n | n)
  · show IsIso ((relabelStandardComplexHom e).f n); infer_instance
  · show IsIso ((relabelDualStandardComplexHom e).f n); infer_instance

instance relabelCompleteStandardComplexHom_isIso (e : G₁ ≃* G₂) :
    IsIso (relabelCompleteStandardComplexHom (k := k) e) :=
  HomologicalComplex.Hom.isIso_of_components _

/-- **The group-relabeling chain isomorphism of the complete standard resolution.**
For a group isomorphism `e : G₁ ≃* G₂`, an isomorphism of
`ChainComplex (Rep k G₁) ℤ`

  `(Rep.resFunctor e.toMonoidHom).mapHomologicalComplex _ |>.obj
      (completeStandardComplex k G₂) ≅ completeStandardComplex k G₁`

assembled from the positive-half relabel iso `relabelStandardComplex` and the
negative-half relabel iso `relabelDualStandardComplex` across the norm seam. -/
-- blueprint.tex foundations:tate-def (Def. 1.11); foundations:tate-cor-res (Prop. 1.20)
noncomputable def relabelCompleteStandardComplex (e : G₁ ≃* G₂) :
    ((Rep.resFunctor e.toMonoidHom).mapHomologicalComplex _).obj
        (completeStandardComplex k G₂) ≅ completeStandardComplex k G₁ :=
  asIso (relabelCompleteStandardComplexHom e)

@[simp] lemma relabelCompleteStandardComplex_hom_f_ofNat (e : G₁ ≃* G₂) (n : ℕ) :
    (relabelCompleteStandardComplex (k := k) e).hom.f n = (relabelStandardComplexHom e).f n := rfl

@[simp] lemma relabelCompleteStandardComplex_hom_f_negSucc (e : G₁ ≃* G₂) (n : ℕ) :
    (relabelCompleteStandardComplex (k := k) e).hom.f (.negSucc n)
      = (relabelDualStandardComplexHom e).f n := rfl

end CFT.Foundations
