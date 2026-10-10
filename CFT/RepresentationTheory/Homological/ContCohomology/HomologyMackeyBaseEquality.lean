/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyMackeyInvariantsSideBaseAssembly

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyMackeyCoinvariantsBaseChar

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyMackeyMatching


/-!
# Base-degree (`n = 0`) equality of the two homology Mackey sides

ASSEMBLY of the base-degree homology bridge (parent `…-1-2-1-2`, child `…-2-3`).
Fix a finite group `G`, `A : Rep k G`, a normal subgroup `U ⊴ G`, and a subgroup
`K ≤ G`; write `C := Rep.res K.subtype A`, `U' := U.subgroupOf K`, and
`T := fixedRep C U' = A^{K∩U}`.

This module discharges the base-degree equality of the two Mackey sides
    `homologyMackeyInvariantsSide A U K 0 = homologyMackeyCoinvariantsSide A U K 0`
in `groupHomology A 0 ⟶ groupHomology T 0` by combining the two per-side
`groupHomology.H0Iso` base characterizations with the module-level Mackey matching:

* `homologyMackeyInvariantsSide_H0Iso_base` (INVARIANTS side ↦
  `invLiftNormSumCorLayer`, `HomologyMackeyInvariantsSideBaseAssembly.lean`);
* `homologyMackeyCoinvariantsSide_zero_H0Iso` (COINVARIANTS side ↦
  `invLiftRestrictNormSumK`, `HomologyMackeyCoinvariantsBaseChar.lean`);
* the bridge `coinvMk_eq_iff_mkQ_augIC` and the matching `mackeyBase_match`
  (both `HomologyMackeyMatching.lean`), which turn the coinvariants equality into
  the `A.V ⧸ augIC` equality `[normSumCorLayer] = [restrictNormSumK]`.

The equality is the genuine `∑_U`-vs-`∑_{U'}` matching transported to `H₀` base
degree (never a raw `Rep`-level equality): both sides are compared *inside*
coinvariants, mod `augIC`, via the two H0Iso characterizations.

## Reuse

`homologyMackeyInvariantsSide` / `homologyMackeyCoinvariantsSide`
(`HomologyMackeySides.lean`), `homologyMackeyInvariantsSide_H0Iso_base`
(`HomologyMackeyInvariantsSideBaseAssembly.lean`),
`homologyMackeyCoinvariantsSide_zero_H0Iso`
(`HomologyMackeyCoinvariantsBaseChar.lean`), `coinvMk_eq_iff_mkQ_augIC` /
`mackeyBase_match` (`HomologyMackeyMatching.lean`), `invLiftNormSumCorLayer_coe` /
`invLiftRestrictNormSumK_coe` (base modules), `groupHomology.H0Iso`
(Mathlib `GroupHomology.LowDegree`), `Representation.Coinvariants.mk_surjective`.

-- blueprint.tex profinite-cohom:functor-limit (b) (base-degree Mackey side equality)
-/

@[expose] public section

open CategoryTheory Rep Representation TateCohomology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
  (A : Rep k G) (U : Subgroup G) [U.Normal] [Finite U]
  (K : Subgroup G) [Finite K]

/-- **Base-degree (`n = 0`) equality of the two homology Mackey sides.**

The restriction-of-`G⧸U`-norm side and the `U'`-norm-of-restriction side agree at
base degree.  Combining the two per-side `H0Iso` characterizations
(`homologyMackeyInvariantsSide_H0Iso_base`,
`homologyMackeyCoinvariantsSide_zero_H0Iso`) reduces the morphism equality to a
coinvariants equality `[invLiftNormSumCorLayer] = [invLiftRestrictNormSumK]`;
the bridge `coinvMk_eq_iff_mkQ_augIC` turns it into the `A.V ⧸ augIC` equality
`[normSumCorLayer] = [restrictNormSumK]`, closed by `mackeyBase_match`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — base-degree Mackey side equality
theorem homologyMackeyInvariantsSide_zero_eq_coinvariantsSide :
    homologyMackeyInvariantsSide A U K 0 = homologyMackeyCoinvariantsSide A U K 0 := by
  -- Conjugate both morphisms by the `H0Iso` isos so the domain becomes coinvariants
  -- and the codomain is compared inside coinvariants.
  rw [← Iso.cancel_iso_inv_left (groupHomology.H0Iso A),
    ← Iso.cancel_iso_hom_right _ _
      (groupHomology.H0Iso (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)))]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  -- `Coinvariants.mk` is surjective: check on a generator `[x]`.
  obtain ⟨x, rfl⟩ := Representation.Coinvariants.mk_surjective A.ρ c
  simp only [Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply]
  -- Rewrite both sides by their per-side H0Iso base characterizations.
  rw [homologyMackeyInvariantsSide_H0Iso_base, homologyMackeyCoinvariantsSide_zero_H0Iso]
  refine (coinvMk_eq_iff_mkQ_augIC A K U (invLiftNormSumCorLayer A K U x)
    (invLiftRestrictNormSumK A U K x)).mpr ?_
  rw [invLiftNormSumCorLayer_coe, invLiftRestrictNormSumK_coe]
  exact mackeyBase_match A K U x

end ContinuousCohomology
