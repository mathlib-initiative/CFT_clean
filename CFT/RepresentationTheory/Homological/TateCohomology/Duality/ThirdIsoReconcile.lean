/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.DeflationChainMapNeg

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupIso

public import CFT.RepresentationTheory.Homological.ContCohomology.Homology


/-!
# Duality — the third-iso transport is the change-of-group Tate-layer iso

This module reconciles the *transport factor*

  `groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
  (deflCoeffThird A C hVU) n`

(source over the double quotient `(G/V)/(U/V)`, target over `G/U`) with the
abstract change-of-group Tate isomorphism induced by the compatible pair
`(QuotientGroup.quotientQuotientEquivQuotient V U hVU, infTransCoeffIso (homRep A C) V U hVU)`.

Concretely we

1. expose the compatible-pair Tate-layer isomorphism
   `deflThirdCompatIso A C hVU n` at Tate degree `-(n+1)`, and

2. prove (`deflThirdCompatIso_hom_bridge`) that it agrees, under the
   negative-degree Tate↔homology bridges `tateNegIsoHomology` (`Ĥ⁻ⁿ⁻¹ ≅ Hₙ`),
   with `groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
   (deflCoeffThird …) n`;

3. deduce that the transport factor is itself an isomorphism
   (`isIso_groupHomology_map_deflCoeffThird`).

Everything is routed through
`TateCohomology.tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology`,
the general bridge relating a compatible-pair Tate isomorphism at degree
`m = -(n+1)` to the ordinary group-homology change-of-group functoriality map.

Mind the `.symm` orientation: `deflCoeffThird` is built over
`QuotientGroup.quotientQuotientEquivQuotient`
(direct), whereas the compatible coefficient iso `infTransCoeffIso` is stated
over `QuotientGroup.quotientQuotientEquivQuotient.symm`, so the abstract pair uses
`e = (QuotientGroup.quotientQuotientEquivQuotient …).symm`
and the bridge produces `groupHomology.map e.symm.toMonoidHom …`, i.e.
`(QuotientGroup.quotientQuotientEquivQuotient …).symm.symm.toMonoidHom`.

Faithful to blueprint `foundations:inf` (Def. 1.15) and
`profinite-cohom:deflation`.
-/

@[expose] public section

open CategoryTheory Rep Representation
open ContinuousCohomology TateCohomology

namespace TateCohomology

universe u

variable {G : Type} [Group G]

section ThirdIsoReconcile

variable (A C : Rep ℤ G) {V U : Subgroup G} [V.Normal] [U.Normal]

/-- **The compatible-pair Tate-layer isomorphism at degree `-(n+1)`.**  This is
the abstract change-of-group isomorphism induced by the compatible pair
`(e, φ) = ((QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm,
  infTransCoeffIso (homRep A C) V U hVU)`,
applied at Tate degree `-(n+1)`:

  `Ĥ⁻ⁿ⁻¹((G/V)/(U/V), (A^V)^{U/V}) ≅ Ĥ⁻ⁿ⁻¹(G/U, A^U)`.

Being an `Iso`, it is manifestly invertible; `deflThirdCompatIso_hom_bridge`
identifies it (through the `tateNegIsoHomology` bridges) with the transport
factor `groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient …) (deflCoeffThird …) n`. -/
-- blueprint.tex foundations:inf (Def. 1.15); profinite-cohom:deflation
noncomputable def deflThirdCompatIso [Finite (G ⧸ V)] [Finite (G ⧸ U)]
    (hVU : V ≤ U) (n : ℕ) :
    tateCohomology
        ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U))
            (-(n + 1 : ℤ))
      ≅ tateCohomology (Rep.quotientToInvariants (homRep A C) U) (-(n + 1 : ℤ)) :=
  tateCohomologyIsoOfCompatiblePair (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm
    (infTransCoeffIso (homRep A C) V U hVU) (-(n + 1))

/-- **Coefficient reconciliation of the transport factor.**  The bridge lemma
`tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology` (with
`e = (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm`) produces the change-of-group map
over
`e.symm.toMonoidHom = (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm.symm.toMonoidHom`
with the
coefficient morphism `resSymmResHom e (…) ≫ (resFunctor e.symm).map φ.hom`.  This
lemma identifies that map with the transport factor built from `deflCoeffThird`
over `QuotientGroup.quotientQuotientEquivQuotient` directly: the two group homs coincide by
`MulEquiv.symm_symm`, and the two coefficient morphisms have the same underlying
`ℤ`-linear map (`infTransCoeffLinearEquiv`, i.e. the identity on underlying
vectors), so `groupHomology.map_congr` closes the square. -/
-- blueprint.tex foundations:inf (Def. 1.15); profinite-cohom:deflation
theorem groupHomology_map_deflCoeffThird_eq [Finite (G ⧸ V)] (hVU : V ≤ U) (n : ℕ) :
    groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm.symm.toMonoidHom
        (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm
            ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U))
          ≫ (Rep.resFunctor
              (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm.symm.toMonoidHom).map
              (infTransCoeffIso (homRep A C) V U hVU).hom) n
      = groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
          (deflCoeffThird A C hVU) n := by
  refine groupHomology.map_congr ?_ ?_ n
  · exact congrArg MulEquiv.toMonoidHom (MulEquiv.symm_symm _)
  · rw [deflCoeffThird, Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap,
      resSymmResHom_hom_toLinearMap, Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap,
      LinearMap.comp_id]
    refine DFunLike.ext _ _ fun x => ?_
    rw [LinearMap.comp_apply]
    congr 1
    symm
    exact eq_of_heq (hom_eqToHom_apply _ x)

/-- **The transport factor is the compatible-pair Tate-layer iso.**  Under the
negative-degree Tate↔homology bridges `tateNegIsoHomology` (`Ĥ⁻ⁿ⁻¹ ≅ Hₙ`), the
compatible-pair isomorphism `deflThirdCompatIso A C hVU n` conjugates to the
transport factor
`groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
(deflCoeffThird A C hVU) n`. -/
-- blueprint.tex foundations:inf (Def. 1.15); profinite-cohom:deflation
theorem deflThirdCompatIso_hom_bridge [Finite (G ⧸ V)] [Finite (G ⧸ U)]
    (hVU : V ≤ U) (n : ℕ) [NeZero n] :
    (deflThirdCompatIso A C hVU n).hom ≫
        (tateNegIsoHomology (Rep.quotientToInvariants (homRep A C) U) (-(n + 1)) n rfl).hom
      = (tateNegIsoHomology
              ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U))
              (-(n + 1)) n rfl).hom
          ≫ groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
              (deflCoeffThird A C hVU) n := by
  have hbridge := tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology
    (k := ℤ) (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm
    (infTransCoeffIso (homRep A C) V U hVU) (-(n + 1)) n rfl
  rw [deflThirdCompatIso, ← groupHomology_map_deflCoeffThird_eq A C hVU n]
  -- `tateNegIsoHomology` and `tateCohomologyIsoGroupHomology` are the same iso.
  exact hbridge

/-- **The transport factor is an isomorphism.**  Follows from
`deflThirdCompatIso_hom_bridge`: the transport factor equals the compatible-pair
isomorphism `deflThirdCompatIso` conjugated by the invertible bridges
`tateNegIsoHomology`. -/
-- blueprint.tex foundations:inf (Def. 1.15); profinite-cohom:deflation
theorem isIso_groupHomology_map_deflCoeffThird [Finite (G ⧸ V)] [Finite (G ⧸ U)]
    (hVU : V ≤ U) (n : ℕ) [NeZero n] :
    IsIso (groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
      (deflCoeffThird A C hVU) n) := by
  have hbridge := deflThirdCompatIso_hom_bridge A C hVU n
  have hmap : groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
        (deflCoeffThird A C hVU) n
      = (tateNegIsoHomology
              ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U))
              (-(n + 1)) n rfl).inv
          ≫ (deflThirdCompatIso A C hVU n).hom
          ≫ (tateNegIsoHomology (Rep.quotientToInvariants (homRep A C) U)
              (-(n + 1)) n rfl).hom := by
    rw [hbridge, Iso.inv_hom_id_assoc]
  rw [hmap]
  infer_instance

/-- **The transport factor as a bundled isomorphism.**  The `Iso` whose `hom` is
the transport factor `groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient …)
(deflCoeffThird …) n`,
obtained from `isIso_groupHomology_map_deflCoeffThird`. -/
-- blueprint.tex foundations:inf (Def. 1.15); profinite-cohom:deflation
noncomputable def deflThirdHomologyIso [Finite (G ⧸ V)] [Finite (G ⧸ U)]
    (hVU : V ≤ U) (n : ℕ) [NeZero n] :
    groupHomology
        ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U)) n
      ≅ groupHomology (Rep.quotientToInvariants (homRep A C) U) n :=
  haveI := isIso_groupHomology_map_deflCoeffThird A C hVU n
  asIso (groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
    (deflCoeffThird A C hVU) n)

end ThirdIsoReconcile

end TateCohomology
