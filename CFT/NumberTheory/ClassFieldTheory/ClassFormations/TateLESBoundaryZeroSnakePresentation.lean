/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeLayer

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormFlexibleFamily


/-!
# Per-level presentation of `Θ⁻¹(G/U, \UN_U(A''))` as the `Y`-quotient of the honest snake source

Task `class-formations-…-2-6-1-1`.  This file supplies the substantive per-level
*bridge* between the two presentations of the degree-`(-1)` Tate group of the
residual universal-norm representation:

* the **honest snake source**
  `unSnakeSource A'' U = ker(N_{G/U} : \UN_U(A'') → (A'')^G)`
  (`TateLESBoundaryZeroSnakeLayer.lean`), the `ModuleCat.{u} k` kernel of
  `unLayerNorm A'' U`, whose vertical leg norms into the **full** `G`-invariants; and
* the **Tate group**
  `Θ⁻¹(G/U, \UN_U(A'')) = (tateCohomologyFunctor (-1)).obj
     ((univNormFamily A'').residualRep U)`, which by
  `TateCohomology.tateCohomologyNegOneIsoKerNorm` is
  `ker(N_{G/U} : M_{G/U} → M^{G/U}) = ₙM/I_{G/U}·M`
  (`M = residualRep U = \UN_U(A'')` as a `G/U`-rep, norm from the COINVARIANTS
  into the RESIDUAL invariants).

## The bridge

The finite-group norm `N_{G/U}` on `M = \UN_U(A'')` factors through the coinvariants:
`unLayerNorm` is the composite `M ↠ M_{G/U} →^{N̄} M^{G/U} ↪ M`.  Consequently the
map `x ↦ [x]_{G/U}` sends the honest kernel `ₙ_full = ker(unLayerNorm)` ONTO
`ker(N̄) = Θ⁻¹`, with kernel exactly the augmentation submodule
`Y(A'',U) = I_{G/U}·\UN_U(A'')`, giving

  `Θ⁻¹(G/U, \UN_U(A''))  ≅  ↥(unSnakeSource A'' U) ⧸ Y(A'',U)`
                         `≅  cokernel (Y ↪ unSnakeSource A'' U)`.

(Blueprint `cf:tate-les-lc`(i), blueprint.tex ~7455–7466: the `ₙM/I·M`
presentation of `Ĥ⁻¹`.)

## Main definitions

* `ClassFieldTheory.unSnakeAug A'' U : Submodule k ↥(unSnakeSource A'' U)` —
  the augmentation submodule `Y(A'',U) = I_{G/U}·\UN_U(A'')` sitting inside the
  honest snake source.
* `ClassFieldTheory.unSnakePresQuotIso A'' U` — the quotient presentation iso
  `Θ⁻¹(G/U, \UN_U(A'')) ≅ ModuleCat.of k (↥(unSnakeSource A'' U) ⧸ unSnakeAug A'' U)`.
* `ClassFieldTheory.unSnakePresIso A'' U` — the cokernel presentation iso
  `Θ⁻¹(G/U, \UN_U(A'')) ≅ cokernel (ModuleCat.ofHom (unSnakeAug A'' U).subtype)`,
  exhibiting the quotient epi as a categorical cokernel usable to descend maps
  out of the Tate group.

## Reuse

`TateCohomology.tateCohomologyNegOneIsoKerNorm` / `normCoinvariantsToInvariants`
(`Foundations/Tate.lean`) for the `ₙM/I·M` presentation of `Ĥ⁻¹`;
`ModuleCat.kernelIsoKer` / `ModuleCat.cokernelIsoRangeQuotient`
(`Mathlib/Algebra/Category/ModuleCat/Kernels.lean`);
`LinearMap.quotKerEquivOfSurjective` (`Mathlib/LinearAlgebra/Isomorphisms.lean`)
for the first-isomorphism-theorem quotient.  No norm machinery is redefined.
-/

@[expose] public section

open CategoryTheory Limits Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u


variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

section Presentation

variable (A'' : Rep k G) (U : OpenNormalSubgroup G)

/-- Underlying-value of the residual-rep norm: for `y ∈ \UN_U(A'')`, the norm of
the residual `G/U`-representation `M = residualRep U` agrees, on underlying
`(A'')^U`-values, with the finite-layer norm `layerNorm A'' U`. -/
private lemma residualRep_norm_coe
    (y : (univNormFamily A'').residualRep U) :
    ((Representation.norm ((univNormFamily A'').residualRep U).ρ y).1
        : Rep.quotientToInvariants A'' U.toSubgroup)
      = layerNorm A'' U (y.1 : Rep.quotientToInvariants A'' U.toSubgroup) := by
  have h1 : Representation.norm ((univNormFamily A'').residualRep U).ρ y
      = ∑ g : G ⧸ U.toSubgroup, ((univNormFamily A'').residualRep U).ρ g y := by
    simp only [Representation.norm, LinearMap.sum_apply]
  have h2 : (Representation.norm ((univNormFamily A'').residualRep U).ρ y).1
      = ∑ g : G ⧸ U.toSubgroup, (((univNormFamily A'').residualRep U).ρ g y).1 := by
    rw [h1]; exact AddSubmonoidClass.coe_finsetSum _ _
  rw [h2, layerNorm]
  simp only [Representation.norm, LinearMap.sum_apply]
  exact Finset.sum_congr rfl
    (fun g _ => FlexibleFamily.residualRep_ρ_coe (univNormFamily A'') U g y)

/-- Kernel membership for the honest norm leg: `y ∈ ker(unLayerNorm A'' U)` iff the
finite-layer norm `layerNorm A'' U y` vanishes. -/
private lemma mem_ker_unLayerNorm_iff (y : layerUniversalNorms A'' U) :
    y ∈ LinearMap.ker (unLayerNorm A'' U)
      ↔ layerNorm A'' U (y : Rep.quotientToInvariants A'' U.toSubgroup) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have hh : ((layerNorm A'' U (y.1 : Rep.quotientToInvariants A'' U.toSubgroup) :
        Rep.quotientToInvariants A'' U.toSubgroup)
        : A'') = 0 := by
      rw [← unLayerNorm_coe, h]; rfl
    exact Subtype.ext (hh.trans (ZeroMemClass.coe_zero _).symm)
  · intro h
    apply Subtype.ext
    change ((unLayerNorm A'' U y : invariants A''.ρ) : A'') = 0
    rw [unLayerNorm_coe, h]; rfl

/-- The concrete first-isomorphism-theorem surjection
`ker(unLayerNorm A'' U) → ker(N̄ : M_{G/U} → M^{G/U})`, `x ↦ [x]_{G/U}`.

Exposed (non-`private`) for the presentation-iso collapse
`cokernelπ_comp_unSnakePresIso_inv`, which identifies the honest source quotient
epi `unSnakeQ` with `unSnakeSourceIsoKer.hom ≫ ofHom kerUnLayerNormToTate ≫
tateCohomologyNegOneIsoKerNorm.inv`. -/
noncomputable def kerUnLayerNormToTate :
    ↥(LinearMap.ker (unLayerNorm A'' U)) →ₗ[k]
      ↥(LinearMap.ker
        (normCoinvariantsToInvariants ((univNormFamily A'').residualRep U)).hom) where
  toFun x :=
    ⟨Representation.Coinvariants.mk ((univNormFamily A'').residualRep U).ρ
        (x.1 : (univNormFamily A'').residualRep U), by
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      change Representation.norm ((univNormFamily A'').residualRep U).ρ
        (x.1 : (univNormFamily A'').residualRep U) = 0
      have hx : layerNorm A'' U (x.1.1 : Rep.quotientToInvariants A'' U.toSubgroup) = 0 :=
        (mem_ker_unLayerNorm_iff A'' U x.1).1 x.2
      apply Subtype.ext
      -- BUMP (A.1, translation 1): pin the element so the `↥(layerUniversalNorms A'' U)` vs
      -- `↑((univNormFamily A'').residualRep U)` carrier seam is unified at `default`.
      refine (residualRep_norm_coe A'' U (x.1 : (univNormFamily A'').residualRep U)).trans ?_
      rw [hx]; rfl⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' c x := Subtype.ext (map_smul _ _ _)

/-- Underlying value of `kerUnLayerNormToTate`: the coinvariant class `[x]_{G/U}`. -/
theorem kerUnLayerNormToTate_apply_coe (x : ↥(LinearMap.ker (unLayerNorm A'' U))) :
    (kerUnLayerNormToTate A'' U x).1
      = Representation.Coinvariants.mk ((univNormFamily A'').residualRep U).ρ
          (x.1 : (univNormFamily A'').residualRep U) :=
  rfl

lemma kerUnLayerNormToTate_surjective :
    Function.Surjective (kerUnLayerNormToTate A'' U) := by
  rintro ⟨c, hc⟩
  obtain ⟨y, rfl⟩ :=
    Representation.Coinvariants.mk_surjective ((univNormFamily A'').residualRep U).ρ c
  have hy : Representation.norm ((univNormFamily A'').residualRep U).ρ y = 0 :=
    congrArg Subtype.val ((LinearMap.mem_ker).1 hc)
  have hker : layerNorm A'' U (y.1 : Rep.quotientToInvariants A'' U.toSubgroup) = 0 := by
    rw [← residualRep_norm_coe A'' U y, hy]; rfl
  refine ⟨⟨y, (mem_ker_unLayerNorm_iff A'' U y).2 hker⟩, ?_⟩
  apply Subtype.ext
  exact kerUnLayerNormToTate_apply_coe A'' U _

/-- The augmentation submodule `Y(A'',U) = I_{G/U}·\UN_U(A'')`, realised as the
kernel of the first-isomorphism-theorem surjection to `Θ⁻¹`, as a submodule of the
honest kernel `ker(unLayerNorm A'' U)`.  See `unSnakeAugKer_eq_augmentation` for the
identification with `I_{G/U}·\UN_U(A'')`. -/
@[implicit_reducible]
noncomputable def unSnakeAugKer : Submodule k ↥(LinearMap.ker (unLayerNorm A'' U)) :=
  LinearMap.ker (kerUnLayerNormToTate A'' U)

/-- `unSnakeAugKer` is exactly the augmentation submodule `I_{G/U}·\UN_U(A'')`
restricted to the honest kernel: `x ∈ Y` iff `x ∈ I_{G/U}·M`. -/
private lemma mem_unSnakeAugKer_iff (x : ↥(LinearMap.ker (unLayerNorm A'' U))) :
    x ∈ unSnakeAugKer A'' U
      ↔ (x.1 : (univNormFamily A'').residualRep U)
          ∈ Representation.Coinvariants.ker ((univNormFamily A'').residualRep U).ρ := by
  rw [unSnakeAugKer, LinearMap.mem_ker, Subtype.ext_iff, kerUnLayerNormToTate_apply_coe,
    ZeroMemClass.coe_zero]
  exact Representation.Coinvariants.mk_eq_zero _

/-- The quotient presentation, in the concrete honest-kernel form:
`Θ⁻¹(G/U, \UN_U(A'')) ≅ ↥(ker(unLayerNorm)) ⧸ Y`. -/
noncomputable def kerNormQuotIso :
    (tateCohomologyFunctor (-1)).obj ((univNormFamily A'').residualRep U)
      ≅ ModuleCat.of k (↥(LinearMap.ker (unLayerNorm A'' U)) ⧸ unSnakeAugKer A'' U) :=
  TateCohomology.tateCohomologyNegOneIsoKerNorm ((univNormFamily A'').residualRep U) ≪≫
    ((kerUnLayerNormToTate A'' U).quotKerEquivOfSurjective
      (kerUnLayerNormToTate_surjective A'' U)).symm.toModuleIso

/-- The `ModuleCat` iso `unSnakeSource A'' U ≅ ModuleCat.of k (ker(unLayerNorm A'' U))`
provided by `ModuleCat.kernelIsoKer` (recall `unSnakeSource A'' U` is by definition the
categorical kernel of `ModuleCat.ofHom (unLayerNorm A'' U)`). -/
@[implicit_reducible]
noncomputable def unSnakeSourceIsoKer :
    unSnakeSource A'' U ≅ ModuleCat.of k (LinearMap.ker (unLayerNorm A'' U)) :=
  ModuleCat.kernelIsoKer (ModuleCat.ofHom (unLayerNorm A'' U))

/-- The underlying element of `unSnakeSourceIsoKer.hom z` is the categorical kernel inclusion
of `z` (`ModuleCat.kernelIsoKer_hom_ker_subtype`, elementwise). -/
theorem unSnakeSourceIsoKer_hom_apply_coe (z : unSnakeSource A'' U) :
    ((unSnakeSourceIsoKer A'' U).hom z).1
      = (kernel.ι (ModuleCat.ofHom (unLayerNorm A'' U))).hom z :=
  ModuleCat.kernelIsoKer_hom_ker_subtype_apply (ModuleCat.ofHom (unLayerNorm A'' U)) z

/-- The augmentation submodule `Y(A'',U) = I_{G/U}·\UN_U(A'')`, transported onto the
honest snake source `unSnakeSource A'' U`. -/
-- blueprint.tex cf:tate-les-lc(i) (`Y(A'',U) = I_{G/U}·\UN_U(A'')`)
@[implicit_reducible]
noncomputable def unSnakeAug : Submodule k ↥(unSnakeSource A'' U) :=
  (unSnakeAugKer A'' U).map
    ((unSnakeSourceIsoKer A'' U).toLinearEquiv.symm : _ →ₗ[k] _)

/-- **Characterization of the augmentation submodule** `Y(A'',U)` on the honest
snake source, exported for the δ-kills-`Y` descent (`class-formations-…-2-6-1-2-1`).
An element `z ∈ unSnakeSource A'' U` lies in `Y = I_{G/U}·\UN_U(A'')` iff its image
under the concrete kernel iso `unSnakeSourceIsoKer` lands in the coinvariant
augmentation kernel `Coinvariants.ker` of the residual `G/U`-representation. -/
-- blueprint.tex cf:tate-les-lc(i) (`z ∈ Y ↔ [z] ∈ I_{G/U}·\UN_U(A'')`)
lemma mem_unSnakeAug_iff (z : ↥(unSnakeSource A'' U)) :
    z ∈ unSnakeAug A'' U ↔
      (((unSnakeSourceIsoKer A'' U).toLinearEquiv z :
            ↥(LinearMap.ker (unLayerNorm A'' U))).1
          : (univNormFamily A'').residualRep U)
        ∈ Representation.Coinvariants.ker ((univNormFamily A'').residualRep U).ρ := by
  rw [unSnakeAug, Submodule.mem_map_equiv]
  simp only [LinearEquiv.symm_symm]
  rw [mem_unSnakeAugKer_iff]

/-- The `Y`-quotient presentation of the residual Tate group, in the honest snake
source form:
`Θ⁻¹(G/U, \UN_U(A'')) ≅ ModuleCat.of k (↥(unSnakeSource A'' U) ⧸ unSnakeAug A'' U)`. -/
-- blueprint.tex cf:tate-les-lc(i) (`Ĥ⁻¹ ≅ ₙM/I·M`, ~7455–7466)
noncomputable def unSnakePresQuotIso :
    (tateCohomologyFunctor (-1)).obj ((univNormFamily A'').residualRep U)
      ≅ ModuleCat.of k (↥(unSnakeSource A'' U) ⧸ unSnakeAug A'' U) :=
  kerNormQuotIso A'' U ≪≫
    (Submodule.Quotient.equiv (unSnakeAug A'' U) (unSnakeAugKer A'' U)
      (unSnakeSourceIsoKer A'' U).toLinearEquiv
      ((Submodule.map_symm_eq_iff (unSnakeSourceIsoKer A'' U).toLinearEquiv).1
        rfl)).symm.toModuleIso

/-- The cokernel presentation of the residual Tate group: `Θ⁻¹` is a cokernel of the
augmentation inclusion `Y ↪ unSnakeSource A'' U`, hence carries the universal property
needed to descend maps OUT of the Tate group.  Blueprint `cf:tate-les-lc`(i). -/
-- blueprint.tex cf:tate-les-lc(i) (`Θ⁻¹` as cokernel of the augmentation `Y ↪ X`)
@[implicit_reducible]
noncomputable def unSnakePresIso :
    (tateCohomologyFunctor (-1)).obj ((univNormFamily A'').residualRep U)
      ≅ cokernel (ModuleCat.ofHom (unSnakeAug A'' U).subtype) :=
  unSnakePresQuotIso A'' U ≪≫
    (Submodule.quotEquivOfEq (unSnakeAug A'' U)
      (LinearMap.range (ModuleCat.ofHom (unSnakeAug A'' U).subtype).hom)
      (by rw [ModuleCat.hom_ofHom, Submodule.range_subtype])).toModuleIso ≪≫
    (ModuleCat.cokernelIsoRangeQuotient (ModuleCat.ofHom (unSnakeAug A'' U).subtype)).symm

/-- **Presentation-iso collapse of the honest source quotient epi.**
The cokernel projection of the augmentation inclusion `Y ↪ X`, post-composed with the
inverse of the cokernel presentation iso `unSnakePresIso`, collapses to the concrete
composite `unSnakeSourceIsoKer.hom ≫ ofHom kerUnLayerNormToTate ≫
tateCohomologyNegOneIsoKerNorm.inv`.  This is pure presentation-iso algebra (no
deflation content); it is the content behind `unSnakeQ_eq`. -/
-- blueprint.tex cf:tate-les-lc(i) (presentation-iso collapse of the source quotient epi)
lemma cokernelπ_comp_unSnakePresIso_inv :
    cokernel.π (ModuleCat.ofHom (unSnakeAug A'' U).subtype) ≫ (unSnakePresIso A'' U).inv
      = (unSnakeSourceIsoKer A'' U).hom
          ≫ ModuleCat.ofHom (kerUnLayerNormToTate A'' U)
          ≫ (TateCohomology.tateCohomologyNegOneIsoKerNorm
                ((univNormFamily A'').residualRep U)).inv := by
  -- Move `presIso.inv` to the other side, so we work with the (unfolded) forward iso.
  rw [Iso.comp_inv_eq, unSnakePresIso, unSnakePresQuotIso, kerNormQuotIso]
  simp only [Iso.trans_hom, Iso.symm_hom, LinearEquiv.toModuleIso_hom, Category.assoc,
    Iso.inv_hom_id_assoc]
  -- Turn `cokernel.π` into `ofHom (range).mkQ ≫ cokernelIsoRangeQuotient.inv`.
  rw [← ModuleCat.range_mkQ_cokernelIsoRangeQuotient_inv
        (ModuleCat.ofHom (unSnakeAug A'' U).subtype)]
  -- Left-associate so both sides end with `≫ cokernelIsoRangeQuotient.inv`, then peel it off.
  simp only [← Category.assoc]
  congr 1
  -- Remaining: the prefix `isoKer.hom ≫ φ ≫ (quotKerEquiv).symm ≫ (Quotient.equiv).symm
  --   ≫ (quotEquivOfEq)` equals the range quotient map `ofHom (range).mkQ`.
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  -- `isoKer` round-trips to the identity on the honest source.
  have hz : (unSnakeSourceIsoKer A'' U).toLinearEquiv.symm
      ((ModuleCat.Hom.hom (unSnakeSourceIsoKer A'' U).hom) z) = z :=
    (unSnakeSourceIsoKer A'' U).toLinearEquiv.symm_apply_apply z
  -- Unfold `unSnakeAugKer = ker (kerUnLayerNormToTate)` so the quotient types line up
  -- syntactically, then run the `first-isomorphism-theorem` collapse under plain `rw`.
  unfold unSnakeAugKer
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    LinearEquiv.coe_coe, Submodule.Quotient.equiv_symm]
  -- `quotKerEquiv.symm (φ x) = [x]`; the `Quotient.equiv`/`quotEquivOfEq` legs then
  -- collapse to `[isoKer⁻¹ (isoKer z)]`, and `hz` finishes `= [z]`.
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.Quotient.equiv_apply,
    Submodule.mapQ_apply, Submodule.quotEquivOfEq_mk, Submodule.mkQ_apply,
    LinearEquiv.coe_coe, hz]

end Presentation

end ClassFieldTheory
