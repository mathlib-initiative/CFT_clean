/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.TateNegOnePresentation

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation


/-!
# Degree-`(-1)` deflation on an explicit norm-kernel representative

Assembly of the degree-`(-1)` deflation-on-representative bridging lemma
(`profinite-cup-1-1-2-1-2`, the `i = -1` clause of `profinite-cohom:deflation`,
clause (iii)): the map `deflationTateNegOne A U` sends the explicit class
`tateNegOneClass A a ha` (`Ĥ⁻¹(G, A)` represented by `a ∈ ₙA`) to the class
`tateNegOneClass (Rep.quotientToInvariants A U) (N_U a) ha'` (`Ĥ⁻¹(G/U, A^U)` represented by the
coefficient norm `N_U a = normToInvariants A U a`).

The proof is a mechanical assembly on top of the presentation-compatibility
helper `ContinuousCohomology.modifiedHomologyZeroIsoTateNegOne_inv_tateNegOneClass`
(`profinite-cup-1-1-2-1-1`): unfold `deflationTateNegOne` as
`inv-iso ≫ mapQ (coeffNormNormKer A U) ≫ hom-iso`, rewrite the source class as
the explicit norm-kernel quotient class `[a]` via the helper, push it through
`Submodule.mapQ` of `coeffNormNormKer A U` (which is `normToInvariants A U` on
underlying vectors), and identify the resulting `hom-iso` value with the target
explicit class via the helper again (in its inverse direction).
-/

@[expose] public section

open CategoryTheory groupHomology groupCohomology
open ContinuousCohomology groupCohomology TateCohomology

namespace ContinuousCohomology

-- `Fintype` out of `[Finite]`: `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` supplies the same `Fintype.ofFinite` datum (idiom of
-- `CFT/Cup/TateExplicit.lean`).
noncomputable local instance instFintypeOfFiniteDTNO (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-- **Degree-`(-1)` deflation on an explicit norm-kernel representative**
(`profinite-cohom:deflation`, clause (iii), `i = -1`).

`deflationTateNegOne A U` sends `tateNegOneClass A a ha` to
`tateNegOneClass (Rep.quotientToInvariants A U) (normToInvariants A U a) ha'`, where `ha'` is the
norm-kernel hypothesis for the coefficient norm `N_U a = normToInvariants A U a`
in `A^U`.  (`ha'` is a proposition, so any valid proof term produces the same
class by proof irrelevance; the intended derivation from `ha` is via
`normToInvariants_mem_normKer` / `mem_normKer_of_normCoinvariants_eq_zero`.)

Combined with `deflation_neg_one` (`deflation A U (-1) _ = deflationTateNegOne A U`)
this gives the representative-level formula for `deflation` in degree `-1`. -/
-- blueprint.tex profinite-cohom:deflation (clause (iii), i = -1) — on explicit rep.
theorem deflationTateNegOne_tateNegOneClass (A : Rep k G) (U : Subgroup G)
    [U.Normal] [Finite U] (a : A)
    (ha : (TateCohomology.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom a) = 0)
    (ha' : (TateCohomology.normCoinvariantsToInvariants (Rep.quotientToInvariants A U)).hom
            (((Rep.coinvariantsMk k (G ⧸ U)).app (Rep.quotientToInvariants A U)).hom
              (normToInvariants A U a)) = 0) :
    (deflationTateNegOne A U).hom (groupCohomology.tateNegOneClass A a ha)
      = groupCohomology.tateNegOneClass (Rep.quotientToInvariants A U) (normToInvariants A U a)
          ha' := by
  -- Unfold `deflationTateNegOne` by its equation lemma as `inv ≫ ofHom (mapQ …) ≫ hom`
  -- (its API: `dashboard/definitions/ContinuousCohomology.deflationTateNegOne.json`).
  rw [deflationTateNegOne, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, ModuleCat.hom_ofHom,
    modifiedHomologyZeroIsoTateNegOne_inv_tateNegOneClass A a ha, Submodule.mapQ_apply]
  -- `coeffNormNormKer A U ⟨a, _⟩ = ⟨normToInvariants A U a, _⟩` on underlying vectors.
  have hx : coeffNormNormKer A U
        ⟨a, mem_normKer_of_normCoinvariants_eq_zero A a ha⟩
      = ⟨normToInvariants A U a, mem_normKer_of_normCoinvariants_eq_zero
          (Rep.quotientToInvariants A U) (normToInvariants A U a) ha'⟩ := by
    ext
    rw [coeffNormNormKer_coe, normToInvariants_coe]
  -- Identify the `hom-iso` value with the target class via the helper (inverse dir.).
  rw [hx, ← modifiedHomologyZeroIsoTateNegOne_inv_tateNegOneClass
    (Rep.quotientToInvariants A U) (normToInvariants A U a) ha', Iso.inv_hom_id_apply]

end ContinuousCohomology
