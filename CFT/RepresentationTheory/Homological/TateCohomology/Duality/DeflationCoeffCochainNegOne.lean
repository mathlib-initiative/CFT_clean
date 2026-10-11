/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.DeflationChainMapAssembly

public import CFT.RepresentationTheory.Homological.ContCohomology.TateNegOneNaturality


/-!
# Duality — degree `-1` coefficient cochain computation (`dual-3-2-2-2-1-3-2-b-b`)

This file contains the purely coefficient-level half of the `-1` compatibility
bridge: it shows that the concrete negative-degree deflation term map
`deflNegTermMap A C hVU 0`, conjugated by the degree-0 chains identifications
`groupHomology.chainsIso₀`, agrees with the abstract coefficient-norm / third-iso
composite `compatibleNormKerMap e φ ∘ coeffNormNormKer B P`.

It contains no homology plumbing (no `moduleCatHomologyIso`, no
`modifiedHomologyZeroIsoTateNegOne`); the glue that assembles this with the
presentation bridge is `dual-3-2-2-2-1-3-2-b-c`.
-/

@[expose] public section

open CategoryTheory Rep Representation ContinuousCohomology TateCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A C : Rep ℤ G) [Module.Finite ℤ A]
  {V U : OpenNormalSubgroup G}
  (hVU : (V : Subgroup G) ≤ (U : Subgroup G))

-- blueprint.tex profinite-cohom:deflation (iii, degree -1) — abstract composite = N_{U/V}
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Underlying value of the abstract coefficient-norm / third-iso composite.**
On underlying `Hom(A,C)`-vectors, `compatibleNormKerMap e φ (coeffNormNormKer B P c)`
(with `e = (infTransEquiv V U hVU).symm`, `φ = infTransCoeffIso`,
`B = coeffM A C V`, `P = quotOfQuot V U`) is the layer norm
`N_{U/V} = normEndo B P`, because `φ` is the identity on underlying vectors and
`coeffNormNormKer` underlying is `normToInvariants = normEndo`. -/
theorem compatibleNormKerMap_infTrans_coeffNormNormKer_coe
    (c : ↥(normKer (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)))) :
    ((compatibleNormKerMap
          (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G) hVU).symm
          (TateCohomology.infTransCoeffIso (homRep A C) (V : Subgroup G) (U : Subgroup G) hVU)
          (coeffNormNormKer (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
            (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G)) c) :
        (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)).V) : homRep A C)
      = ((normEndo (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
            (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G))
            (c : (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).V) :
          (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).V) : homRep A C) := by
  -- `φ = infTransCoeffIso` is the identity on underlying vectors, and
  -- `coeffNormNormKer B P c` underlying is `normEndo B P c`: both through their API lemmas.
  rw [compatibleNormKerMap_coe, infTransCoeffIso_hom_hom_apply_coe, coeffNormNormKer_coe]

-- blueprint.tex profinite-cohom:deflation (iii, degree -1) — coefficient cochain identity
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Degree `-1` coefficient cochain computation** (`dual-3-2-2-2-1-3-2-b-b`).

For every `c : ↥(normKer (coeffM A C V))`, the negative-degree deflation term map
`deflNegTermMap A C hVU 0`, applied to the degree-0 chains representative
`(chainsIso₀ B).inv c` of `c`, equals `(chainsIso₀ D).inv` of the abstract
coefficient-norm / third-iso composite
`compatibleNormKerMap e φ (coeffNormNormKer B P c)`, where
`B = coeffM A C V`, `D = coeffM A C U`, `P = quotOfQuot V U`,
`e = (infTransEquiv V U hVU).symm`, `φ = infTransCoeffIso (homRep A C) V U hVU`.

This is the coefficient-level identity `deflCoeffNeg = compatibleNormKerMap ∘
coeffNormNormKer` on underlying `Hom(A,C)`-vectors: both sides are the layer norm
`N_{U/V}`. -/
theorem deflNegTermMap_zero_chainsIso₀_coeff
    (c : ↥(normKer (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)))) :
    (deflNegTermMap A C hVU 0).hom
        ((groupHomology.chainsIso₀
            (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).inv.hom
          (c : (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).V))
      = (groupHomology.chainsIso₀
          (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).inv.hom
          ((compatibleNormKerMap
              (QuotientGroup.quotientQuotientEquivQuotient
                  (V : Subgroup G) (U : Subgroup G) hVU).symm
              (TateCohomology.infTransCoeffIso (homRep A C) (V : Subgroup G) (U : Subgroup G) hVU)
              (coeffNormNormKer (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
                (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G)) c) :
            (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)).V)) := by
  -- The conjugated value of the deflation term map is `deflCoeffNeg` on the coefficient.
  have key : (groupHomology.chainsIso₀
      (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).hom.hom
        ((deflNegTermMap A C hVU 0).hom
          ((groupHomology.chainsIso₀
              (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).inv.hom
            (c : (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).V)))
      = ((compatibleNormKerMap
            (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G) hVU).symm
            (TateCohomology.infTransCoeffIso (homRep A C) (V : Subgroup G) (U : Subgroup G) hVU)
            (coeffNormNormKer (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
              (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G)) c) :
          (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)).V)) := by
    have happ : (deflNegTermMap A C hVU 0).hom
          ((groupHomology.chainsIso₀
              (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).inv.hom
            (c : (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).V))
        = (groupHomology.chainsMap (deflProj hVU) (deflCoeffNeg A C hVU)).f 0
            ((groupHomology.chainsIso₀
                (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).inv.hom
              (c : (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).V)) := rfl
    rw [happ, groupHomology.chainsMap_f_0_comp_chainsIso₀_apply,
      ModuleCat.hom_inv_apply]
    -- Now: `(deflCoeffNeg A C hVU).hom c = compatibleNormKerMap e φ (coeffNormNormKer B P c)`
    -- as elements of `D.V`; prove it on underlying `Hom(A,C)`-vectors.
    apply Subtype.ext
    rw [deflCoeffNeg_hom_coe A C hVU
          (c : (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).V),
      compatibleNormKerMap_infTrans_coeffNormNormKer_coe A C hVU c]
  -- Transport `key` by `(chainsIso₀ D).inv` to obtain the stated identity.
  have hfin := congrArg
    (groupHomology.chainsIso₀
        (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).inv.hom key
  -- [BUMP A.1] `rw [ModuleCat.inv_hom_apply]` no longer matches through the `chainsIso₀` carrier;
  -- instantiate the lemma and compose as a term.
  exact (ModuleCat.inv_hom_apply (groupHomology.chainsIso₀
      (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)))
    _).symm.trans hfin

end TateCohomology
