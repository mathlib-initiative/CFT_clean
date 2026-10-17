/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionTateBridge

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupIso


/-!
# Foundations: negative-degree homology reduction of the complete-standard Hom complex

blueprint.tex `foundations:tate-def` (Def. 1.11).

This module is the **homology-side counterpart** of
`CFT/Foundations/CompleteResolutionTateBridgeGroupIso.lean`
(`completeStandardHomComplexIsoGroupCohomology` /
`tateComplexStandardHomIso_homologyMap_eq_homologyIsoPos`).  Where the cohomology
side identifies the *positive*-degree homology of the contravariant
`Hom_Γ(-, M)` complex over the complete standard resolution with ordinary group
cohomology `Hⁿ(Γ, M)`, this module identifies the **negative** degree `-2`
homology of the same Hom-complex with ordinary group **homology** `H₁(Γ, M)`:

  `completeStandardHomComplexIsoGroupHomology M :`
  `    (completeStandardHomComplex M).homology (-2 : ℤ) ≅ groupHomology M 1`.

## Packaging note (see the seam task `profinite-cohom-18-2-4-1-1-1-3-1-2-1-3-1-1-3-p1`)

As on the cohomology side, we reduce the complete-standard Hom complex to group
homology through the already established, fully-proved chain isomorphism

  `tateComplexStandardHomIso M : tateComplex M ≅ completeStandardHomComplex M`
  (`CFT/Foundations/CompleteResolutionTateBridge.lean`),

which identifies the degree `-2` homology of `completeStandardHomComplex M` with
`(tateComplex M).homology (-2)`, and then Mathlib's Tate/group-homology
identification `tateCohomologyIsoGroupHomology M (-2) 1` (`CFT/Foundations/Tate.lean`,
over `TateCohomology.isoGroupHomology`).  The Tate complex's own negative part is
built (in `TateCohomology.isoGroupHomology`) precisely from the standard/bar
projective resolution machinery computing group homology, so the composite is the
desired negative-degree reduction; and both legs are sorry-free.

This is the *Foundations-layer* leg of the homology-side degree `(-2)↔(+1)` seam
requested by `profinite-cohom-18-2-4-1-1-1-3-1-2-1-3-1-1-3-p1`.  The remaining
piece of that seam — relating `CompleteResolution.homologyIsoOp` on the
*restricted* complete standard resolution to the `coinvariantsTensor`
group-homology presentation `completeStandardRestrictedPosResolution`
`groupHomologyIso` — lives in the `CFT/ProfiniteCohomology/` layer (it depends on
`completeStandardRestrictedPosResolution`) and consumes this lemma as its "bar
leg", exactly as the cohomology Shapiro glue consumes
`completeStandardHomComplexIsoGroupCohomology`.
-/

@[expose] public section

open CategoryTheory

namespace TateCohomology

universe u

variable {k : Type u} [CommRing k]
variable {Γ : Type u} [Group Γ] [Finite Γ] [DecidableEq Γ]

attribute [local instance] Fintype.ofFinite in
/-- **Homology-side bar leg of the resolution-independence crux.**  The
negative-degree (`-2`) homology of the contravariant `Hom_Γ(-, M)` complex over
the complete standard resolution is the ordinary group homology `H₁(Γ, M)`.

Built by transporting through the fully-proved chain isomorphism
`tateComplexStandardHomIso M : tateComplex M ≅ completeStandardHomComplex M`
(which identifies the homology with `(tateComplex M).homology (-2)`) followed by
Mathlib's Tate/group-homology identification `tateCohomologyIsoGroupHomology`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — homology bar leg -/
noncomputable def completeStandardHomComplexIsoGroupHomology
    (M : Rep k Γ) :
    (completeStandardHomComplex M).homology (-2 : ℤ) ≅ groupHomology M 1 :=
  ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) (-2 : ℤ)).mapIso
      (tateComplexStandardHomIso M)).symm ≪≫ tateCohomologyIsoGroupHomology M (-2) 1 (by norm_num)

-- PORT_STANDARD.md §3 rule 2 / §5 (task port-foundations-p15-seamtags): transparent wrapper — an
-- iso composite of the two known isos `tateComplexStandardHomIso` (transported by the homology
-- functor) and Mathlib's `tateCohomologyIsoGroupHomology`; no data of its own.  It is one of the
-- four definitions in the `.default` over-approximation of the load-bearing set of
-- `CompleteStandardHomIntertwiner::…_intertwines_resCoindYoneda_residual`, so the tag removes it
-- from that set whether or not it is genuinely load-bearing there.
attribute [implicit_reducible] completeStandardHomComplexIsoGroupHomology

attribute [local instance] Fintype.ofFinite in
/-- **Homology-side crux assembly.**  The complete-standard Hom bridge homology
map at degree `-2`, composed with the negative-degree reduction
`completeStandardHomComplexIsoGroupHomology`, agrees with the Tate `ConnectData`
negative-degree identification `homologyIsoNeg` (which is the map
`Ĥ⁻²(Γ, M) → H₁(Γ, M)`).

Proof: `completeStandardHomComplexIsoGroupHomology` is defined as the transported
homology iso followed by `tateCohomologyIsoGroupHomology`.  Its `hom` component
starts with `homologyMap (tateComplexStandardHomIso M).inv`, which cancels the
leading `homologyMap (tateComplexStandardHomIso M).hom`, leaving
`tateCohomologyIsoGroupHomology M (-2) 1`, which equals `homologyIsoNeg` by
`tateCohomologyIsoGroupHomology_eq`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — homology crux assembly -/
theorem tateComplexStandardHomIso_homologyMap_eq_homologyIsoNeg
    (M : Rep k Γ) :
    ((tateComplexConnectData M).homologyIsoNeg 1 (-2) (by norm_num)).hom
      = HomologicalComplex.homologyMap (tateComplexStandardHomIso M).hom (-2 : ℤ)
          ≫ (completeStandardHomComplexIsoGroupHomology M).hom := by
  simp only [completeStandardHomComplexIsoGroupHomology,
    ← HomologicalComplex.homologyFunctor_map (ModuleCat k) (ComplexShape.up ℤ) (-2 : ℤ),
    ← Functor.mapIso_hom, tateCohomologyIsoGroupHomology_eq]
  exact (Iso.hom_inv_id_assoc _ _).symm

end TateCohomology
