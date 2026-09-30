/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.DeflationChainMapNeg

/-!
# Duality — step 2: folding the deflation chains map into `deflationHomology`

This module proves the *coefficient-fold / functoriality* identity that is the
second genuinely-distinct piece of the deep chains-naturality reconciliation
`dual-3-2-2-2-1-3-3-2-1-2` (its "step 2").

The negative-degree deflation term map is, by construction,
`(groupHomology.chainsMap (deflProj hVU) (deflCoeffNeg A C hVU)).f n`
(`CFT/Duality/DeflationChainMapNeg.lean`).  The induced map on group homology is
`HomologicalComplex.homologyMap` of that chain map, i.e. `groupHomology.map`.

We show this equals the deflation-on-homology map `deflationHomology`
(`CFT/ProfiniteCohomology/Deflation.lean`) followed by the change-of-group map
along the third-isomorphism equivalence `QuotientGroup.quotientQuotientEquivQuotient V U hVU` with
the
re-oriented coefficient morphism `deflCoeffThird`:

  `groupHomology.map (deflProj hVU) (deflCoeffNeg A C hVU) n`
    `= deflationHomology (Rep.quotientToInvariants (homRep A C) V) (quotOfQuot V U) n`
        `≫ groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
        (deflCoeffThird A C hVU) n`.

The proof is pure functoriality bookkeeping:
* `deflCoeffNeg` unfolds to `(toCoinvariantsMkQ ≫ res(coeffNorm ≫ deflCoeffThird))`
  transported along `infTransEquiv_comp_mk'_eq_deflProj` (an `eqToHom`);
* the transport is absorbed by `groupHomology.map` because `deflProj` *equals*
  `QuotientGroup.quotientQuotientEquivQuotient.comp (mk' (quotOfQuot V U))` (`map_res_eqToHom`);
* `groupHomology.map_comp` splits the composite change-of-group map into the
  `mk'`-part (which is `deflationHomology` via `deflationHomology_as_map`) and the
  `QuotientGroup.quotientQuotientEquivQuotient`-part (which is `map … deflCoeffThird`).

The trailing `groupHomology.map … deflCoeffThird` factor is exactly the
third-isomorphism transport that the *assembly* step
(`dual-3-2-2-2-1-3-3-2-1-2-3`) absorbs into the target identification, so this is
the faithful "`deflCoeffNeg` folds into `coinflation ≫ coeffNorm`" identity the
parent's proof route calls for.
-/

open CategoryTheory Rep Representation CFT.ProfiniteCohomology CFT.Foundations

namespace CFT.Duality

universe u

variable {G : Type} [Group G]

/-- Absorbing an `eqToHom` transport of the coefficient representation into
`groupHomology.map`: if two group homomorphisms `f g : G →* H` are *equal*, then
the change-of-group map along `g` of a coefficient morphism `χ` transported from
`res f` to `res g` (by the `eqToHom` coming from `f = g`) is the change-of-group
map along `f` of `χ`.  Proved by `subst`-ing the equality, after which the
`eqToHom` is the identity. -/
-- blueprint.tex profinite-cohom:deflation — functoriality transport bookkeeping
theorem map_res_eqToHom {H : Type} [Group H] {A' : Rep ℤ G} {B' : Rep ℤ H}
    (f g : G →* H) (hfg : f = g) (χ : A' ⟶ Rep.res f B') (n : ℕ) :
    groupHomology.map g
        (χ ≫ eqToHom (congrArg (fun m => (Rep.resFunctor m).obj B') hfg)) n
      = groupHomology.map f χ n := by
  subst hfg
  simp

variable (A C : Rep ℤ G) {V U : Subgroup G} [V.Normal] [U.Normal]

set_option backward.isDefEq.respectTransparency false in
/-- **Step 2 of the chains-naturality reconciliation**
(`dual-3-2-2-2-1-3-3-2-1-2-2`).

The map induced on group homology by the negative-degree deflation chain map
`groupHomology.chainsMap (deflProj hVU) (deflCoeffNeg A C hVU)` equals
`deflationHomology (Rep.quotientToInvariants (homRep A C) V) (quotOfQuot V U) n` followed by the
change-of-group map along the third-isomorphism equivalence with the re-oriented
coefficient morphism `deflCoeffThird`.

This folds `deflCoeffNeg = toCoinvariantsMkQ ≫ res(coeffNorm ≫ deflCoeffThird)`
into `deflationHomology = coinflation ≫ coeffNorm` (plus the `deflCoeffThird`
transport factor absorbed by the assembly step). -/
-- blueprint.tex profinite-cohom:deflation (clause (i)) — chains map folds into deflationHomology
theorem homologyMap_chainsMap_deflCoeffNeg [Finite (G ⧸ V)] (hVU : V ≤ U) (n : ℕ) :
    haveI : Fintype (quotOfQuot V U) := Fintype.ofFinite _
    HomologicalComplex.homologyMap
        (groupHomology.chainsMap (deflProj hVU) (deflCoeffNeg A C hVU)) n
      = deflationHomology (Rep.quotientToInvariants (homRep A C) V) (quotOfQuot V U) n
          ≫ groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
              (deflCoeffThird A C hVU) n := by
  have : Fintype (quotOfQuot V U) := Fintype.ofFinite _
  -- `HomologicalComplex.homologyMap (chainsMap …)` is `groupHomology.map`.
  change groupHomology.map (deflProj hVU) (deflCoeffNeg A C hVU) n = _
  -- Unfold `deflCoeffNeg`, absorb the `eqToHom` transport (`map_res_eqToHom`,
  -- rewriting
  -- `deflProj = QuotientGroup.quotientQuotientEquivQuotient.comp (mk' (quotOfQuot V U))`).
  rw [deflCoeffNeg]
  erw [map_res_eqToHom _ _ (infTransEquiv_comp_mk'_eq_deflProj hVU)]
  -- Split the coefficient (`Functor.map_comp`), fuse via `map_comp`, and refold the
  -- `mk'`-part as `deflationHomology`, letting `simp` absorb the `toCoinvariants`
  -- defeq and the `Fintype` instance bookkeeping.
  simp only [Category.assoc, ← groupHomology.map_comp, deflationHomology_as_map]
  rfl

end CFT.Duality
