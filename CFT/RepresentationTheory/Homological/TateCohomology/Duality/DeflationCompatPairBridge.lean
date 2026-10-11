/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.DeflNegHomologyMap

public import CFT.RepresentationTheory.Homological.ContCohomology.DeflationCompatiblePair


/-!
# Duality — compatible-pair transport ↔ `deflCoeffThird` transport bridge

This module discharges the ONE genuinely-missing named declaration in the
`i = -2` (`n = 1`) deflation glue `dual-3-2-2-2-1-3-3-2-1-1-1-2-2`
(task `dual-3-2-2-2-1-3-3-2-1-1-1-2-2-1`): the residual coefficient-transport
bookkeeping identity relating

* the group-relabel compatible-pair transport
  `tateCohomologyIsoOfCompatiblePair e φ (-2)`
  (`e = (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm`,
  `φ = infTransCoeffIso …`), conjugated by the modified-homology bridge
  `tateNegIsoHomology (-2) 1` (`Ĥ⁻² ≅ H₁`), and
* the third-isomorphism coefficient transport
  `groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
    (deflCoeffThird A C hVU) 1`.

The proof is a two-step reduction:

1. `tateNegIsoHomology_compatiblePair_naturality`
   (`CFT/ProfiniteCohomology/DeflationCompatiblePair.lean`) supplies the
   compatible-pair ↔ `groupHomology.map` naturality square, with coefficient
   morphism
   `resSymmResHom e (B.quotientToInvariants P) ≫ (resFunctor e.symm.toMonoidHom).map φ.hom`.
2. That composite coefficient morphism is identified with `deflCoeffThird A C hVU`
   (both are the identity-on-underlying-`Hom^G`-vectors morphism, transported to
   the same equivariance group) via `groupHomology.map_congr`, using
   `MulEquiv.symm_symm` for the group hom and `resSymmResHom_hom_toLinearMap`
   plus the `infTransCoeffLinearEquiv` carrier lemma for the coefficient map.

Faithful to blueprint `profinite-cohom:deflation` /
`profinite-cohom:homology-duality`.
-/

@[expose] public section

open CategoryTheory ContinuousCohomology TateCohomology Rep

namespace TateCohomology

universe u

variable {G : Type} [Group G]

variable (A C : Rep ℤ G) {V U : Subgroup G} [V.Normal] [U.Normal]
  [Finite (G ⧸ V)] [Finite (G ⧸ U)]

/-- **Compatible-pair transport equals the `deflCoeffThird` coefficient
transport, at Tate degree `-2` / homology degree `1`**
(`dual-3-2-2-2-1-3-3-2-1-1-1-2-2-1`).

With `B := (homRep A C).quotientToInvariants V`,
`D := (homRep A C).quotientToInvariants U`,
`P := quotOfQuot V U`, `e := (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm`,
`φ := infTransCoeffIso (homRep A C) V U hVU`:

  `groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom`
    `(deflCoeffThird A C hVU) 1`
    `≫ (tateNegIsoHomology D (-2) 1 _).inv`
  `= (tateNegIsoHomology (B.quotientToInvariants P) (-2) 1 _).inv`
    `≫ (tateCohomologyIsoOfCompatiblePair e φ (-2)).hom`.

This is the residual coefficient-bookkeeping bridge consumed by the `i = -2`
deflation glue. -/
-- blueprint.tex profinite-cohom:deflation + profinite-cohom:homology-duality
-- (compatible-pair transport ↔ deflCoeffThird transport, Tate degree -2 / n = 1)
theorem deflCoeffThird_compatiblePair_bridge (hVU : V ≤ U) :
    groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
          (deflCoeffThird A C hVU) 1
        ≫ (tateNegIsoHomology (Rep.quotientToInvariants (homRep A C) U) (-2 : ℤ) 1
            (by norm_num)).inv
      = (tateNegIsoHomology
            ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U))
            (-2 : ℤ) 1 (by norm_num)).inv
          ≫ (tateCohomologyIsoOfCompatiblePair
              (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm
              (infTransCoeffIso (homRep A C) V U hVU) (-2 : ℤ)).hom := by
  -- Step 1: the compatible-pair ↔ groupHomology.map naturality square.
  have hnat := tateNegIsoHomology_compatiblePair_naturality
    (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm
    (infTransCoeffIso (homRep A C) V U hVU) (-2 : ℤ) 1 (by norm_num)
  -- Step 2: identify the naturality coefficient morphism with `deflCoeffThird`: both are
  -- `φ.hom` precomposed with a morphism that is the identity on underlying vectors.
  have hmapeq :
      groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm.symm.toMonoidHom
          (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm
              ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U))
            ≫ (Rep.resFunctor
                (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm.symm.toMonoidHom).map
                (infTransCoeffIso (homRep A C) V U hVU).hom) 1
        = groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
            (deflCoeffThird A C hVU) 1 := by
    refine groupHomology.map_congr ?_ ?_ 1
    · rw [MulEquiv.symm_symm]
    refine DFunLike.ext _ _ fun z => ?_
    rw [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap, resSymmResHom_hom_toLinearMap,
      deflCoeffThird, Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap]
    simp only [LinearMap.comp_apply, LinearMap.id_coe, id_eq]
    -- the `eqToHom` transport is the identity on underlying vectors
    -- (stated over any ring: at `ℤ` the `toLinearMap` would pick `AddCommGroup.toIntModule`)
    have hEqid : ∀ {k H : Type} [CommRing k] [Monoid H] {X W : Rep k H} (h : X = W) (x : X.V),
        HEq ((eqToHom h).hom.toLinearMap x) x := by
      rintro k H _ _ X W rfl x
      rw [eqToHom_refl, Rep.hom_id, Representation.IntertwiningMap.toLinearMap_id,
        LinearMap.id_apply]
    exact congrArg _ (eq_of_heq (hEqid (W := Rep.res
      (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
      (Rep.res (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm.toMonoidHom
        ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U))))
      _ z)).symm
  rw [hmapeq] at hnat
  -- Step 3: rearrange the naturality square into the bridge identity.
  rw [← cancel_epi (tateNegIsoHomology
      ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U))
      (-2 : ℤ) 1 (by norm_num)).hom, Iso.hom_inv_id_assoc,
    ← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end TateCohomology
