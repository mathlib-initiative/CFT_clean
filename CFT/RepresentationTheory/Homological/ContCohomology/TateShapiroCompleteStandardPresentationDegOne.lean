/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.TateChangeOfGroup

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroDegOneAssembly

public import CFT.RepresentationTheory.Homological.TateCohomology.HomologyIsoOpRestrictedStandardDuality


/-!
# COMPLETE/STANDARD-side presentation bridge: Tate-Shapiro deg-1 = restricted `groupHomologyIso`

This module is the COMPLETE/STANDARD-side counterpart of the BAR-side bridge
`indIso_restrictedBar_comparison_sameClass_deg_one`
(`HomologyRestrictionShapiroIndIsoBarPresentationDegOne.lean`, sibling `-2`),
supplying the degree-`1` residual content of the Shapiro resolution-independence
kernel `profinite-cohom-18-2-4-1-1-1-3-1-2-1-3-1-1`.

The complete/standard-resolution Tate-Shapiro identification of
`Ĥ⁻²(G, Coind_K^G(Res A))` with `H₁(K, Res A)` (`Res A := Rep.res K.subtype A`)
is read off as the composite

    (tateCohomologyCoindIso (Res A) (-2)).hom        -- Ĥ⁻²(G, Coind) ≅ Ĥ⁻²(K, Res A)
      ≫ (tateCohomologyIsoGroupHomology (Res A) (-2) 1 _).hom  -- Ĥ⁻²(K, Res A) ≅ H₁(K, Res A)

Via `TateCohomology.tateCohomologyCoindIso_hom_factors`, the first factor expands
into the three-factor composite

    homologyMap (tateComplexCoindHomIso (Res A)).hom (-2)
      ≫ (CompleteResolution.homologyIsoOp _ (completeStandardResolutionRestricted K)
            (completeStandardResolution k ↥K) (-2)).hom
      ≫ homologyMap (tateComplexStandardHomIso (Res A)).inv (-2)

whose last two factors, once composed with `tateCohomologyIsoGroupHomology`, are
identified by the landed homology-side `(-2) ↔ (+1)` seam
`homologyIsoOp_restricted_std_hom_seam_eq_posResolution`
(`HomologyIsoOpRestrictedStandardDuality.lean`) with the greenfield restricted
duality iso `restrictedOpHomDualityDegNegTwo` followed by the inverse of the
positive-part restricted `completeStandardRestrictedPosResolution K`
`groupHomologyIso` presentation of `H₁(K, Res A)`.

Combined with the landed COMPLETE/STANDARD-side comparison
`completeStandardRestricted_sameClass_deg_one`
(`HomologyRestrictionShapiroStandardBridge.lean`), this reads the Tate-Shapiro
class over the positive-part restricted resolution and then over the intrinsic
`Rep.standardResolution k ↥K` via `completeStandardRestrictedComparisonMapDegOne A K`
— precisely the presentation the kernel-assembly child `-4` consumes, matching
the BAR-side sibling's statement shape.

-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13),
-- foundations:tate-def (Def. 1.11)
-/

@[expose] public section

open CategoryTheory TateCohomology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
    (A : Rep.{u} k G) (K : Subgroup G) [Finite ↥K] [DecidableEq ↥K]

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (same idiom as `CFT/ProfiniteCohomology/TateNegOneCorestriction.lean`).
noncomputable local instance instFintypeOfFiniteTateShapiroCSPDegOne (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-- **COMPLETE/STANDARD-side Tate-Shapiro identification in `groupHomologyIso`
presentation normal form (categorical).**

The complete/standard-resolution Tate-Shapiro identification of
`Ĥ⁻²(G, Coind_K^G(Res A))` with `H₁(K, Res A)`, i.e. the composite

    (tateCohomologyCoindIso (Res A) (-2)).hom
      ≫ (tateCohomologyIsoGroupHomology (Res A) (-2) 1 _).hom,

equals the coinduced Tate/Hom bridge `homologyMap (tateComplexCoindHomIso (Res A)).hom (-2)`
followed by the greenfield restricted duality iso `restrictedOpHomDualityDegNegTwo A K`
and the inverse of the positive-part restricted
`completeStandardRestrictedPosResolution K` `groupHomologyIso` presentation.

The left-hand side is spelled with the **three explicit factors** of
`TateCohomology.tateCohomologyCoindIso_hom_factors` — the coinduced Tate/Hom bridge
`homologyMap (tateComplexCoindHomIso (Res A)).hom (-2)`, the complete-resolution
homology transport `CompleteResolution.homologyIsoOp`, and the inverse standard Tate
bridge `homologyMap (tateComplexStandardHomIso (Res A)).inv (-2)` — post-composed with
`tateCohomologyIsoGroupHomology (Res A) (-2) 1`.  By `tateCohomologyCoindIso_hom_factors`
this three-factor prefix *is* `(tateCohomologyCoindIso (Res A) (-2)).hom`, so the
statement expresses the full complete/standard Tate-Shapiro identification of
`Ĥ⁻²(G, Coind_K^G(Res A)) ≅ H₁(K, Res A)`.

Proof: the trailing two factors post-composed with `tateCohomologyIsoGroupHomology`
are identified with `restrictedOpHomDualityDegNegTwo A K` followed by the inverse
positive-part restricted `groupHomologyIso` presentation by the landed homology-side
seam `homologyIsoOp_restricted_std_hom_seam_eq_posResolution`; whiskering the coinduced
factor on the left closes the goal.  (Stating the LHS with the explicit factors avoids
reassociating across the `homologyIsoOp` → standard-Hom `(down ℤ).symm`/`up ℤ` reshape
seam, which is defeq only at a transparency `rw`/`exact` cannot afford here.) -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11)
theorem tateShapiro_completeStandard_presentation_deg_one_hom :
    HomologicalComplex.homologyMap
          (tateComplexCoindHomIso (Rep.res K.subtype A)).hom (-2)
        ≫ (CompleteResolution.homologyIsoOp
              ((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A))
              (completeStandardResolutionRestricted (k := k) K)
              (completeStandardResolution k ↥K) (-2)).hom
        ≫ HomologicalComplex.homologyMap
            (tateComplexStandardHomIso (Rep.res K.subtype A)).inv (-2)
        ≫ (tateCohomologyIsoGroupHomology (Rep.res K.subtype A) (-2) 1 (by norm_num)).hom
      = HomologicalComplex.homologyMap
            (tateComplexCoindHomIso (Rep.res K.subtype A)).hom (-2)
          ≫ (restrictedOpHomDualityDegNegTwo A K).hom
          ≫ (groupHomologyIso (Rep.res K.subtype A) 1
              (completeStandardRestrictedPosResolution (k := k) (G := G) K)).inv :=
  congrArg (fun m => HomologicalComplex.homologyMap
      (tateComplexCoindHomIso (Rep.res K.subtype A)).hom (-2) ≫ m)
    (homologyIsoOp_restricted_std_hom_seam_eq_posResolution A K)

omit [DecidableEq ↥K] in
open scoped Classical in
omit [DecidableEq G] in
/-- **COMPLETE/STANDARD-side presentation bridge (class level): the Tate-Shapiro
class read off through the restricted `groupHomologyIso` presentation and
`completeStandardRestrictedComparisonMapDegOne`.**

Fix `w : Ĥ⁻²(G, Coind_K^G(Res A))` (`Res A := Rep.res K.subtype A`).  Let
`c := (tateCohomologyCoindIso (Res A) (-2)).hom w` transported through
`tateCohomologyIsoGroupHomology (Res A) (-2) 1` — the complete/standard-resolution
Tate-Shapiro identification of `w` in `H₁(K, Res A)`.  Presenting `c` over the
positive-part restricted complete standard resolution
`completeStandardRestrictedPosResolution K` (via `groupHomologyIso .. hom`) and
applying the COMPLETE/STANDARD-side comparison
`completeStandardRestrictedComparisonMapDegOne A K` lands on the intrinsic
`Rep.standardResolution k ↥K` presentation of the very same class `c`.

This mirrors the BAR-side sibling
`indIso_restrictedBar_comparison_sameClass_deg_one` and is the form the
kernel-assembly child `-4` composes with it. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13)
theorem tateShapiro_completeStandard_restricted_comparison_sameClass_deg_one
    (w : _root_.tateCohomology (Rep.coind K.subtype (Rep.res K.subtype A)) (-2)) :
    (completeStandardRestrictedComparisonMapDegOne A K).hom
        ((groupHomologyIso (Rep.res K.subtype A) 1
            (completeStandardRestrictedPosResolution (k := k) (G := G) K)).hom.hom
          ((tateCohomologyIsoGroupHomology (Rep.res K.subtype A) (-2) 1 (by norm_num)).hom.hom
            ((tateCohomologyCoindIso (Rep.res K.subtype A) (-2)).hom.hom w)))
      = (groupHomologyIso (Rep.res K.subtype A) 1 (Rep.standardResolution k ↥K)).hom.hom
          ((tateCohomologyIsoGroupHomology (Rep.res K.subtype A) (-2) 1 (by norm_num)).hom.hom
            ((tateCohomologyCoindIso (Rep.res K.subtype A) (-2)).hom.hom w)) :=
  completeStandardRestricted_sameClass_deg_one A K
    ((tateCohomologyIsoGroupHomology (Rep.res K.subtype A) (-2) 1 (by norm_num)).hom.hom
      ((tateCohomologyCoindIso (Rep.res K.subtype A) (-2)).hom.hom w))

end ContinuousCohomology
