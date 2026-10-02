/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.TruncHomRelabel
import CFT.Duality.ThirdIsoReconcile
import CFT.Duality.PresentationHomologyIso

/-!
# Third-iso reconciliation: presentation compatibility.

This file discharges task `dual-3-2-2-2-1-3-3-2-1-2-3-1-2`: it shows that the
bundled change-of-group Tate-layer isomorphism `Θ` from part 1
(`deflThirdCompatIso` / `deflThirdHomologyIso`, `ThirdIsoReconcile.lean`) is
compatible with the concrete `truncHomComplex` presentations used on the two
sides of the assembly step.

The two presentations to reconcile are:

* the `(U/V)`-over-`(G/V)` (double-quotient) side, presented by
  `truncHomHomologyIso` on
  `truncHomComplex ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants
    (quotOfQuot V U))` over the double quotient `(G/V)/(U/V)`; and
* the `U`-over-`G` side, presented by `truncHomHomologyIso` (and, over an open
  normal subgroup, `finiteLayerTruncHomIso`) on
  `truncHomComplex (Rep.quotientToInvariants (homRep A C) U)` over `G/U`.

The core result `infTrans_truncHomHomologyIso_square` states that transporting
the double-quotient presentation along the `truncHomComplex`-layer relabelling
`infTransTruncHomComplex` lands, under the abstract Tate-layer presentation
`truncHomHomologyIso`, on the `U`-side presentation twisted by the Tate-layer
change-of-group iso `deflThirdCompatIso` (i.e. `Θ`).  This is exactly the target
identification the assembly step `dual-3-2-2-2-1-3-3-2-1-2-3` must absorb.

It is obtained by conjugating the `groupHomology`-level compatibility square
`infTrans_truncHomHomology_square` (`TruncHomRelabel.lean`) through the
negative-degree Tate↔homology bridges `tateNegIsoHomology`, using
`deflThirdCompatIso_hom_bridge` to identify the transport factor
`groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient …) (deflCoeffThird …) (m+2)`
with `Θ`.
-/

open CategoryTheory CFT.ProfiniteCohomology CFT.Foundations Rep

namespace CFT.Duality

universe u

section PresentationCompat

variable {G : Type} [Group G] [Finite G] (A C : Rep ℤ G)
  (V U : Subgroup G) [V.Normal] [U.Normal] (hVU : V ≤ U)

-- Transparency relaxed: conjugating the change-of-group square through
-- the `tateNegIsoHomology` bridges runs heavy `isDefEq` on the negative-degree
-- proof arguments (the `-(↑m+3)` vs `-(↑(m+2)+1)` normalisation), as in the
-- neighbouring `deflThirdCompatIso_hom_bridge` / `finiteLayerTruncHomIso` lemmas.
set_option backward.isDefEq.respectTransparency false in
/-- **Tate-layer presentation-compatibility square** (deliverable of
`dual-3-2-2-2-1-3-3-2-1-2-3-1-2`).

Transporting the double-quotient `truncHomComplex` presentation
`truncHomHomologyIso` along the `truncHomComplex`-layer inflation-transitivity
relabelling `infTransTruncHomComplex` lands, on the `U`-side, on the presentation
`truncHomHomologyIso` twisted by the change-of-group Tate-layer isomorphism
`Θ = deflThirdCompatIso A C hVU (m+2)`.  Both `truncHomHomologyIso` isos land in
the abstract Tate layer `(tateCohomologyFunctor (-(m+3))).obj (-)`; `Θ` is the
change-of-group iso identifying the `(G/V)/(U/V)`-layer with the `G/U`-layer.

This is the presentation-level form of the `groupHomology`-level square
`infTrans_truncHomHomology_square`. -/
-- blueprint.tex foundations:inf (Def. 1.15) / profinite-cohom:homology-duality
-- / profinite-cohom:deflation
theorem infTrans_truncHomHomologyIso_square (m : ℕ) :
    HomologicalComplex.homologyMap (infTransTruncHomComplex A C V U hVU) (m + 1)
        ≫ (truncHomHomologyIso (Rep.quotientToInvariants (homRep A C) U) m).hom
      = (truncHomHomologyIso
          ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U)) m).hom
        ≫ (deflThirdCompatIso A C hVU (m + 2)).hom := by
  have : NeZero (m + 2) := ⟨by omega⟩
  set gmap := groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
      (deflCoeffThird A C hVU) (m + 2) with hgmap
  set tnU := tateNegIsoHomology (Rep.quotientToInvariants (homRep A C) U) (-(m + 3) : ℤ) (m + 2)
      (by push_cast; ring) with htnU
  set tnD := tateNegIsoHomology
      ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U))
      (-(m + 3) : ℤ) (m + 2) (by push_cast; ring) with htnD
  -- `groupHomology`-level square from the prerequisite bridge.
  have hsq := infTrans_truncHomHomology_square A C V U hVU m
  -- Tate↔homology conjugation of `Θ` with the transport factor.
  have hbr := deflThirdCompatIso_hom_bridge A C hVU (m + 2)
  rw [truncHomHomologyIso_hom, truncHomHomologyIso_hom]
  rw [← Category.assoc, hsq, Category.assoc, Category.assoc]
  -- Goal: tth_D.hom ≫ gmap ≫ tnU.inv = tth_D.hom ≫ tnD.inv ≫ Θ.hom
  congr 1
  -- gmap ≫ tnU.inv = tnD.inv ≫ Θ.hom
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact hbr.symm

/-- **groupHomology-level presentation-compatibility square** (downstream form).

The same compatibility expressed with the `truncHomHomologyToHomology` bridges
(`homology (m+1) ≅ groupHomology (m+2)`) and the bundled change-of-group
isomorphism `Θ = deflThirdHomologyIso A C hVU (m+2)` (the `groupHomology`-level
form of `Θ`, which is the form the assembly step consumes).  This is
`infTrans_truncHomHomology_square` repackaged through `deflThirdHomologyIso`,
whose `hom` is by definition the transport factor
`groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient …) (deflCoeffThird …)
(m+2)`. -/
-- blueprint.tex foundations:inf (Def. 1.15) / profinite-cohom:homology-duality
theorem infTrans_truncHomHomologyToHomology_square (m : ℕ) :
    HomologicalComplex.homologyMap (infTransTruncHomComplex A C V U hVU) (m + 1)
        ≫ (truncHomHomologyToHomology (Rep.quotientToInvariants (homRep A C) U) m).hom
      = (truncHomHomologyToHomology
          ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U)) m).hom
        ≫ (deflThirdHomologyIso A C hVU (m + 2)).hom := by
  have : NeZero (m + 2) := ⟨by omega⟩
  rw [deflThirdHomologyIso, asIso_hom]
  exact infTrans_truncHomHomology_square A C V U hVU m

end PresentationCompat

end CFT.Duality
