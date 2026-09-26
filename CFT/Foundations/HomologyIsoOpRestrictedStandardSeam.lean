/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.ShapiroHomologyIsoOpCancelUp
import CFT.Foundations.CompleteStandardHomologyIsoGroupHomology
import CFT.Foundations.TateGroupIso
import CFT.Foundations.HomologyRestrictionShapiroStandardBridge

/-!
# ProfiniteCohomology leg of the homology `(-2) ↔ (+1)` seam: peeling the Tate bridge

This module handles the ProfiniteCohomology-layer leg of the homology-side degree
`(-2) ↔ (+1)` seam.  The Foundations "bar leg" already landed as
`CFT.Foundations.completeStandardHomComplexIsoGroupHomology` /
`CFT.Foundations.tateComplexStandardHomIso_homologyMap_eq_homologyIsoNeg`
(`CFT/Foundations/CompleteStandardHomologyIsoGroupHomology.lean`).

The consumer (`profinite-cohom-…-1-1-3`, step 3) needs to identify, at degree `-2`,
the two *middle* factors of `tateCohomologyCoindIso_hom_factors` restricted to the
standard/complete leg, namely

    F := (homologyIsoOp REST STD (-2)).hom
           ≫ homologyMap (tateComplexStandardHomIso (Res A)).inv (-2)

(with `REST = completeStandardResolutionRestricted K`,
`STD = completeStandardResolution k ↥K`, `Res A = Rep.res K.subtype A`), post-composed
with the Tate→group-homology comparison `tateCohomologyIsoGroupHomology (Res A) (-2) 1`,
with the positive-part (deg `+1`) `completeStandardRestrictedPosResolution K`
`groupHomologyIso` presentation of `H₁(K, Res A)`.

## What lands here (machine-checked, no `sorry`)

`homologyIsoOp_restricted_std_hom_seam_peel` **peels the Tate bridge**: it proves,
purely from the landed Foundations lemmas, that

    F ≫ (tateCohomologyIsoGroupHomology (Res A) (-2) 1 _).hom
      = (homologyIsoOp REST STD (-2)).hom
          ≫ (completeStandardHomComplexIsoGroupHomology (Res A)).hom.

The two `tateComplexStandardHomIso` factors cancel (`inv ≫ hom = 𝟙` on homology)
against the landed bar leg (`tateComplexStandardHomIso_homologyMap_eq_homologyIsoNeg`
and `tateCohomologyIsoGroupHomology_eq`), leaving the single abstract `homologyIsoOp`
factor followed by the landed bar leg iso.  The `homologyIsoOp` factor is left
untouched (rewriting it to `homologyMap (barCmpLiftHomComplexMapUp K (Res A)) (-2)`
via `homologyIsoOp_restricted_std_hom_eq_homologyMap_up` opens the folded-`up ℤ`
seam, so that retyping is deferred to the residual step).

## What remains (reduced residual crux — deferred)

The remaining obligation is to identify the RHS above — `(homologyIsoOp REST STD (-2)).hom`
(equivalently `homologyMap (barCmpLiftHomComplexMapUp K (Res A)) (-2)`) followed by
`completeStandardHomComplexIsoGroupHomology` — with the positive-part
`completeStandardRestrictedPosResolution K` `groupHomologyIso` presentation of
`H₁(K, Res A)`.  This is the `coinvariantsTensor`(pos, deg `1`) `↔` Hom-complex(op,
deg `-2`) duality **on the restricted resolution**, tracked in the child task.

-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13),
-- foundations:tate-def (Def. 1.11)
-/

attribute [local instance] Fintype.ofFinite

open CategoryTheory CFT.Foundations

-- Relocation note (task profinite-cohom-relocate-restricted-std-duality-to-foundations):
-- moved from CFT/ProfiniteCohomology/ into CFT/Foundations/ for in-layer reuse; namespace
-- kept as `CFT.ProfiniteCohomology` (fallback per task spec) so consumer references are unchanged.
namespace CFT.ProfiniteCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
    (A : Rep.{u} k G) (K : Subgroup G) [Finite ↥K] [DecidableEq ↥K]

/-- **The Tate-bridge peel for the homology `(-2) ↔ (+1)` seam (std/complete leg).**

The two middle factors of `tateCohomologyCoindIso_hom_factors` on the standard leg,

    (homologyIsoOp REST STD (-2)).hom ≫ homologyMap (tateComplexStandardHomIso (Res A)).inv (-2),

post-composed with the Tate→group-homology comparison
`tateCohomologyIsoGroupHomology (Res A) (-2) 1`, equal the single abstract
`homologyIsoOp` factor post-composed with the landed bar leg
`completeStandardHomComplexIsoGroupHomology (Res A)`.

Proof (a genuine, lossy peel from landed lemmas):
* `tateCohomologyIsoGroupHomology_eq` rewrites the Tate comparison to the Tate
  `ConnectData`'s `homologyIsoNeg`, and
  `tateComplexStandardHomIso_homologyMap_eq_homologyIsoNeg` expresses that as
  `homologyMap (tateComplexStandardHomIso (Res A)).hom (-2) ≫ (bar leg).hom`;
* the pair `homologyMap inv (-2) ≫ homologyMap hom (-2) = homologyMap (inv ≫ hom) (-2)
  = homologyMap 𝟙 = 𝟙` cancels, leaving the bar leg. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11)
theorem homologyIsoOp_restricted_std_hom_seam_peel :
    (CompleteResolution.homologyIsoOp
          ((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A))
          (completeStandardResolutionRestricted (k := k) K)
          (completeStandardResolution k ↥K) (-2)).hom
        ≫ HomologicalComplex.homologyMap
            (tateComplexStandardHomIso (Rep.res K.subtype A)).inv (-2)
        ≫ (tateCohomologyIsoGroupHomology (Rep.res K.subtype A) (-2) 1 (by norm_num)).hom
      = (CompleteResolution.homologyIsoOp
            ((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A))
            (completeStandardResolutionRestricted (k := k) K)
            (completeStandardResolution k ↥K) (-2)).hom
          ≫ (completeStandardHomComplexIsoGroupHomology (Rep.res K.subtype A)).hom := by
  have key : (tateCohomologyIsoGroupHomology (Rep.res K.subtype A) (-2) 1 (by norm_num)).hom
      = HomologicalComplex.homologyMap
            (tateComplexStandardHomIso (Rep.res K.subtype A)).hom (-2)
          ≫ (completeStandardHomComplexIsoGroupHomology (Rep.res K.subtype A)).hom := by
    rw [tateCohomologyIsoGroupHomology_eq]
    exact tateComplexStandardHomIso_homologyMap_eq_homologyIsoNeg (Rep.res K.subtype A)
  -- Cancel only the `tateComplexStandardHomIso` pair, leaving the abstract
  -- `homologyIsoOp` factor untouched (rewriting it would open the folded-`up ℤ` seam).
  -- `key` rewrites the rightmost factor (cleanly typed at the `tateComplex` end); then
  -- the `inv ≫ hom = id` cancellation acts on the `completeStandardHomComplex`-typed
  -- inner pair, targeted by fixing the leading factor of `Category.assoc`.
  erw [key,
    ← Category.assoc
      (HomologicalComplex.homologyMap (tateComplexStandardHomIso (Rep.res K.subtype A)).inv (-2)),
    ← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id,
    HomologicalComplex.homologyMap_id, Category.id_comp]

end CFT.ProfiniteCohomology
