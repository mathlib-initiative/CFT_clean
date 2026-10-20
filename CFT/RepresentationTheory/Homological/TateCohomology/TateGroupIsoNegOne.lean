/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation


/-!
# Foundations: degree-`(-1)` (H₀-homology) transport of the compatible-pair Tate iso

blueprint.tex `foundations:conj` (Prop. 1.18); `foundations:tate-cor-res` (Prop. 1.20).

This module supplies the **degree-`(-1)` (H₀-homology) analogue** of the Foundations
lemma `tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology`
(`CFT/Foundations/TateGroupIso.lean`, valid only for `m = -(n+1) ≤ -2`, i.e.
`[NeZero n]`) and the degree-`0` (invariants) analogue
`tateH0ToTateZero_comp_tateCohomologyIsoOfCompatiblePair_zero`.

For a group isomorphism `e : H₁ ≃* H₂`, reps `A : Rep k H₁`, `B : Rep k H₂` and a
compatible coefficient iso `φ : Rep.res e.toMonoidHom B ≅ A`, the compatible-pair
Tate iso at degree `-1`, read through the modified-homology presentation
`modifiedHomologyZeroIsoTateNegOne` (`Ĥ₀ ≅ Θ⁻¹`) on both ends and pushed into full
degree-`0` group homology `H₀` via the natural mono
`modifiedHomologyZeroToHomologyZero`, equals the ordinary group-homology
change-of-group functoriality map
`groupHomology.map e.symm.toMonoidHom (resSymmResHom e B ≫ …) 0`.

The natural home of this fact is the Foundations chapter — it is a general fact
about `tateCohomologyIsoOfCompatiblePair`, not a ClassFormations-local notion.
(It cannot live literally inside `TateGroupIso.lean`, which does not — and, to avoid
an import cycle with `ContinuousCohomology.Deflation`, cannot — import the modified
homology seam `modifiedHomologyZeroToHomologyZero`; hence this dedicated Foundations
module importing `Deflation`.)

## Consumers

Consumed by the restricted H₀ bridge `class-formations-2-1-3-1-2-2-1-2-1-3-1-2-2`
to connect `restrictedDeflationHomologyLE … 0` (landing over `(G/V)/Q`) to full H₀
over `G/U` through the restricted third-isomorphism `restrictedInfTransTateIso`.
-/

@[expose] public section

open CategoryTheory Rep Representation groupCohomology groupHomology
open ContinuousCohomology

namespace TateCohomology

universe u

variable {k : Type u} [CommRing k] {H₁ H₂ : Type u} [Group H₁] [Group H₂]
  [Finite H₁] [Finite H₂]

attribute [local instance] Fintype.ofFinite in
/-- **Degree-`(-1)` (H₀-homology) transport of the compatible-pair Tate iso.**

For a group isomorphism `e : H₁ ≃* H₂`, reps `A : Rep k H₁`, `B : Rep k H₂` and a
compatible coefficient iso `φ : Rep.res e.toMonoidHom B ≅ A`, the compatible-pair
Tate iso at degree `-1`, read through the modified-homology presentation
`modifiedHomologyZeroIsoTateNegOne` (`Ĥ₀ ≅ Θ⁻¹`) on both ends and pushed into full
degree-`0` group homology `H₀` via the natural mono
`modifiedHomologyZeroToHomologyZero`, equals the ordinary group-homology
change-of-group functoriality map
`groupHomology.map e.symm.toMonoidHom ψ 0` for the composite coefficient morphism
`ψ = resSymmResHom e B ≫ (resFunctor e.symm.toMonoidHom).map φ.hom : B ⟶ Res_{e.symm} A`.

This is the `n = 0` (boundary) analogue of the `n ≤ -2`
`tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology`; at the boundary the
homology–duality comparison `tateNegIsoHomology` (available only for `NeZero n`) is
replaced by the modified-homology seam `modifiedHomologyZeroIsoTateNegOne` /
`modifiedHomologyZeroToHomologyZero`, exactly as the degree-`0` invariants clause
`tateH0ToTateZero_comp_tateCohomologyIsoOfCompatiblePair_zero` replaces the
positive-degree comparison by the tying surjection `Ĥ⁰ = H⁰/N`. -/
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
theorem tateCohomologyIsoOfCompatiblePair_negOne_comp_modifiedHomologyZeroToHomologyZero
    (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) :
    (modifiedHomologyZeroIsoTateNegOne B).hom
        ≫ (tateCohomologyIsoOfCompatiblePair e φ (-1)).hom
        ≫ (modifiedHomologyZeroIsoTateNegOne A).inv
        ≫ modifiedHomologyZeroToHomologyZero A
      = modifiedHomologyZeroToHomologyZero B
        ≫ groupHomology.map e.symm.toMonoidHom
            (resSymmResHom e B ≫ (Rep.resFunctor e.symm.toMonoidHom).map φ.hom) 0 := by
  -- Front factor: conjugate the compatible-pair Tate iso through the modified-homology
  -- presentation `modifiedHomologyZeroIsoTateNegOne` to the norm-kernel `Submodule.mapQ`
  -- (`tateCohomologyIsoOfCompatiblePair_negOne_conj`).
  rw [reassoc_of% tateCohomologyIsoOfCompatiblePair_negOne_conj e φ]
  -- Both sides now agree elementwise on a norm-kernel class `mk c`: they reduce, via
  -- `modifiedHomologyZeroToHomologyZero_mk` and `groupHomology.H0π_comp_map`, to the
  -- coinvariant class `H0π A (φ.hom c)` of the transported vector.
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  change (modifiedHomologyZeroToHomologyZero A).hom
      (Submodule.Quotient.mk (compatibleNormKerMap e φ c))
    = (groupHomology.map e.symm.toMonoidHom
        (resSymmResHom e B ≫ (Rep.resFunctor e.symm.toMonoidHom).map φ.hom) 0).hom
        ((modifiedHomologyZeroToHomologyZero B).hom (Submodule.Quotient.mk c))
  rw [modifiedHomologyZeroToHomologyZero_mk A (compatibleNormKerMap e φ c),
    modifiedHomologyZeroToHomologyZero_mk B c, groupHomology.H0π_comp_map_apply]
  rfl

end TateCohomology
