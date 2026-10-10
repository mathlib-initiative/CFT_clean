/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual (task p15-finite-refactor-6-1; operator STANDING
-- generalization commit 2343add70): this file is in the irreducible Tate-norm defeq cone
-- anchored by the kept-[Fintype] Foundations bridges CompleteResolutionTateBridge{Zero,NegOne};
-- migrating it to [Finite]+ofFinite breaks those defeq consumers in-session (machine-checked
-- 2026, TateCohomologyZero->CompleteResolutionTateBridgeZero:93,185). Collected by -6-4/-10 sweep.
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateNegOneShapiroReadOff

public import CFT.RepresentationTheory.Homological.ContCohomology.TateNegOneCounitShapiroInverse


/-!
# The coset-sum modified-homology map is the middle factor `homologyIsoOp.hom`

blueprint.tex `foundations:restr-complete` (Lemma 1.19), `foundations:tate-def`
(Def. 1.11), `foundations:tate-cor-res` (Prop. 1.20).

This module performs the final assembly of the degree-`(-1)` Tate–Shapiro
identification.  It combines two already-proved facts:

* `shapiroNegOne_readOff` (`CFT/ProfiniteCohomology/TateNegOneShapiroReadOff.lean`):
  the induced homology map of the explicit comparison map `f.op` under
  `Hom_↥H(-, B)`, conjugated through the two concrete degree-`(-1)` Hom
  presentations, equals the `Submodule.mapQ` induced by the Shapiro concentration
  `shapiroNegOneNormKer B` — i.e. the `.inv` / section direction of
  `homologyIsoOp`, by `homologyIsoOp_inv_eq_f`.
* `shapiroModHomZero_comp_cosetSumModHomZero`
  (`CFT/ProfiniteCohomology/TateNegOneCounitShapiroInverse.lean`): the coset-sum
  quotient map `cosetSumModHomZero B` and the Shapiro `mapQ` are mutually
  inverse.

Since the middle factor `homologyIsoOp (…) (-1)` is an isomorphism, conjugating it
by the two presentations yields an isomorphism `S` whose `.hom`-side (the
`.inv`/`f`-read-off `S`) equals the Shapiro `mapQ` and whose `.inv`-side is the
required `homologyIsoOp.hom`-conjugate.  As `cosetSumModHomZero B` is the
two-sided inverse of the Shapiro `mapQ`, uniqueness of inverses identifies it
with that conjugated `.hom`.

## Nodes

* `cosetSumModHomZero_eq_homologyIsoOp_hom_conj` — the parent identification:
  `ModuleCat.ofHom (cosetSumModHomZero B)` equals the middle factor
  `homologyIsoOp (…) (-1)).hom` conjugated through the two degree-`(-1)`
  presentations.
-/

@[expose] public section

open CategoryTheory Opposite
open TateCohomology


namespace ContinuousCohomology

universe u

variable {k : Type u} {G : Type u} [CommRing k] [Group G] [Fintype G] [DecidableEq G]
variable {H : Subgroup G} [Fintype ↥H] [DecidableEq ↥H]

-- BUMP (Lean v4.31 → v4.35, BUMP.md A.1): `backward.isDefEq.respectTransparency.types` now
-- defaults to `true`, so the `(ComplexShape.down ℤ).symm ≡ up ℤ` seam of
-- `CompleteResolution.homologyIsoOp` (statement-level, through
-- `modifiedHomologyZeroIsoCompleteRestrictedHomNegOne`) no longer unifies inside the final
-- `rw [Iso.trans_inv, …] at hcoset`.  Per-declaration opt-out, as Mathlib does.
set_option backward.isDefEq.respectTransparency.types false in
/-- **The coset-sum modified-homology map as the middle factor `homologyIsoOp.hom`.**

`ModuleCat.ofHom (cosetSumModHomZero B)` — the counit / coset-sum direction
`Ĥ₀(G, coind B) → Ĥ₀(H, B)` — equals the abstract middle transport factor
`homologyIsoOp (…) (-1)).hom` conjugated through the two concrete degree-`(-1)`
Hom presentations `modifiedHomologyZeroIsoCompleteRestrictedHomNegOne B`
(coind / P side) and `modifiedHomologyZeroIsoCompleteStandardHomNegOne B`
(↥H / Q side).

The proof consumes `shapiroNegOne_readOff` (which pins the `.inv`/section
direction `homologyIsoOp.inv` conjugate as the Shapiro `mapQ`, via
`homologyIsoOp_inv_eq_f`) and `shapiroModHomZero_comp_cosetSumModHomZero` (which
identifies `cosetSumModHomZero B` as the two-sided inverse of that Shapiro
`mapQ`).  Bundling the conjugation as an isomorphism `Siso`, its `.hom` is the
Shapiro `mapQ` and its `.inv` is the required `homologyIsoOp.hom` conjugate; since
`cosetSumModHomZero B` right-inverts `Siso.hom`, it equals `Siso.inv`.

-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-cor-res (Prop. 1.20) -/
theorem cosetSumModHomZero_eq_homologyIsoOp_hom_conj (B : Rep k ↥H) :
    ModuleCat.ofHom (cosetSumModHomZero B) =
      (modifiedHomologyZeroIsoCompleteRestrictedHomNegOne B).hom ≫
        (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
            (completeStandardResolutionRestricted (k := k) H)
            (completeStandardResolution k ↥H) (-1)).hom ≫
        (modifiedHomologyZeroIsoCompleteStandardHomNegOne B).inv := by
  -- Read-off of the `.inv` / section direction, with `homologyIsoOp.inv` folded in.
  have hread := shapiroNegOne_readOff B
  rw [homologyIsoOp_inv_eq_f] at hread
  -- Abbreviate the two presentation isomorphisms; `set` folds them in `hread`.
  set P₁ := modifiedHomologyZeroIsoCompleteRestrictedHomNegOne B with hP₁
  set P₂ := modifiedHomologyZeroIsoCompleteStandardHomNegOne B with hP₂
  -- The conjugation of the middle factor, bundled as an isomorphism.
  set Siso := P₂ ≪≫ (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
      (completeStandardResolutionRestricted (k := k) H)
      (completeStandardResolution k ↥H) (-1)).symm ≪≫ P₁.symm with hSiso
  -- `Siso.hom` is exactly the Shapiro `mapQ` (`shapiroModHomZero B`).
  have hshom : Siso.hom = ModuleCat.ofHom (shapiroModHomZero B) := by
    simp only [hSiso, Iso.trans_hom, Iso.symm_hom]
    exact hread
  -- `cosetSum` right-inverts `Siso.hom`.
  have key : ModuleCat.ofHom (cosetSumModHomZero B) ≫ Siso.hom = 𝟙 _ := by
    rw [hshom]
    calc ModuleCat.ofHom (cosetSumModHomZero B) ≫ ModuleCat.ofHom (shapiroModHomZero B)
        = ModuleCat.ofHom ((shapiroModHomZero B).comp (cosetSumModHomZero B)) := rfl
      _ = ModuleCat.ofHom (LinearMap.id) := by
          rw [shapiroModHomZero_comp_cosetSumModHomZero]
      _ = 𝟙 _ := ModuleCat.ofHom_id
  -- Uniqueness of inverses: a right inverse of `Siso.hom` equals `Siso.inv`,
  -- which unfolds to the required `homologyIsoOp.hom` conjugate.
  have hcoset : ModuleCat.ofHom (cosetSumModHomZero B) = Siso.inv :=
    (Iso.comp_hom_eq_id Siso).mp key
  rw [hSiso, Iso.trans_inv, Iso.trans_inv, Iso.symm_inv, Iso.symm_inv,
    Category.assoc] at hcoset
  exact hcoset

end ContinuousCohomology
