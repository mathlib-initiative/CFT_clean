/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Shapiro

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionTateBridgeCoind


/-!
# Foundations: CRUX2(a) — the coind-side Hom-adjunction identity for Shapiro

blueprint.tex `foundations:shapiro` (Prop. 1.13), `foundations:restr-complete`
(Lemma 1.19).

This module records the **coind-side matching half** of the CRUX2 reduction of
`tateSh_hom_comp_iso` (see `tasks/foundations-10-2-5-1-1-2-1`): the identity that
the `Res ⊣ Coind` Hom-adjunction natural isomorphism `resCoindYonedaIso B`
(`CompleteResolutionTateBridgeCoind.lean`) and Mathlib's cochain-level Shapiro
isomorphism-builder
`groupCohomology.linearYonedaObjResProjectiveResolutionIso` (which underlies
`shPhi H B`, `Shapiro.lean`) are built from **one and the same** adjunction
equivalence `Rep.resCoindHomEquiv`.

## Design note (why this half is stated *degreewise*, not on homology)

The parent task description phrased CRUX2(a) as a homology-map equality
`HomologicalComplex.homologyMap (shPhi H B) n = F.map (RCY B).inv`.  That equation
is **type-incorrect in isolation**: `shPhi H B` lives over the *bar* resolution
`barResolution k G`, whereas `RCY B` transports `resCoindYonedaIso` along the
*complete standard* resolution `completeStandardResolution k G` (and even over a
different `ComplexShape`, `(down ℤ).symm` vs `down ℕ`).  Passing between the two
homology groups requires the resolution-comparison bridge that is precisely
CRUX2(b) (`homologyIsoOp_hom_eq_of_covers`); the two halves are entangled at the
homology level.

What *is* well-typed and self-contained — and is the genuine mathematical content
attributable to (a) alone — is the **degreewise** statement that both isomorphisms
have the same components, namely `resCoindHomEquiv`.  Mathlib builds
`linearYonedaObjResProjectiveResolutionIso P B` via
`HomologicalComplex.Hom.isoOfComponents` with degreewise component
`(resCoindHomEquiv _ _ _).toModuleIso`; `resCoindYonedaIso B` is
`NatIso.ofComponents (fun P => (resCoindHomEquiv H.subtype P.unop B).toModuleIso)`.
The lemmas below expose that shared component so that the CRUX2(b) /
assembly worker can transport `resCoindYonedaIso`'s naturality (already available
as `resCoindYonedaIso_naturality`) against the resolution-comparison map without
re-deriving the adjunction identity.

Consumed by `foundations-10-2-5-1-1-2-1-2` (CRUX2(b)) and
`foundations-10-2-5-1-1-2-1-3` (assembly).
-/

@[expose] public section

open CategoryTheory Opposite Rep

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- **The `resCoindYonedaIso` component is the adjunction equivalence.**  The
value of the coefficient natural iso `resCoindYonedaIso B` at `op P` is, on the
nose, the `Res ⊣ Coind` Hom-adjunction equivalence `resCoindHomEquiv H.subtype P B`.
This is definitional (`NatIso.ofComponents`), recorded so the CRUX2 assembly can
rewrite either presentation into the other. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — Res ⊣ Coind component
lemma resCoindYonedaIso_app_hom
    {H : Subgroup G} (B : Rep k ↥H) (P : Rep.{u, u, u} k G) :
    ((resCoindYonedaIso B).app (op P)).hom =
      (Rep.resCoindHomEquiv.{u, u, u, u} H.subtype P B).toModuleIso.hom :=
  rfl

/-- **The Mathlib Shapiro iso-builder component is the same adjunction
equivalence.**  Mathlib's `linearYonedaObjResProjectiveResolutionIso P B` (which
underlies `shPhi H B` over `barResolution k G`) has degree-`n` component the
`Res ⊣ Coind` Hom-adjunction equivalence `resCoindHomEquiv H.subtype (P.complex.X n) B`.
This is definitional (`isoOfComponents`). -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — Res ⊣ Coind component of shPhi
lemma linearYonedaObjResProjectiveResolutionIso_hom_f
    {H : Subgroup G} (B : Rep.{u} k ↥H)
    (P : ProjectiveResolution (Rep.trivial k G k)) (n : ℕ) :
    (groupCohomology.linearYonedaObjResProjectiveResolutionIso P B).hom.f n =
      (Rep.resCoindHomEquiv.{u, u, u, u} H.subtype (P.complex.X n) B).toModuleIso.hom :=
  rfl

/-- **CRUX2(a) (degreewise form): `resCoindYonedaIso` and `shPhi`'s underlying iso
share the same degreewise component.**  For every projective resolution `P` of the
trivial `G`-module `k` and degree `n`, the `n`-th component of Mathlib's Shapiro
iso-builder `linearYonedaObjResProjectiveResolutionIso P B` equals the value of the
coefficient natural iso `resCoindYonedaIso B` at `op (P.complex.X n)`.

Both are the single `Res ⊣ Coind` Hom-adjunction equivalence
`resCoindHomEquiv H.subtype (P.complex.X n) B`; the equation is the honest,
type-correct content of the coind-matching half of CRUX2.  The homology-level
matching against `RCY B` (transported along the *complete standard* resolution)
is deferred to CRUX2(b) / the assembly, which supply the resolution-comparison
bridge that makes the two homology groups comparable. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — coind-side Hom-adjunction match
lemma linearYonedaObjResProjectiveResolutionIso_hom_f_eq_resCoindYonedaIso
    {H : Subgroup G} (B : Rep.{u} k ↥H)
    (P : ProjectiveResolution (Rep.trivial k G k)) (n : ℕ) :
    (groupCohomology.linearYonedaObjResProjectiveResolutionIso P B).hom.f n =
      ((resCoindYonedaIso B).app (op (P.complex.X n))).hom :=
  rfl

/-- **CRUX2(a) at the bar resolution.**  Specialisation of
`linearYonedaObjResProjectiveResolutionIso_hom_f_eq_resCoindYonedaIso` to
`P = barResolution k G`, i.e. the resolution over which `shPhi H B` is built
(`Shapiro.lean`).  In degree `n`, the component of `shPhi`'s underlying iso is the
value of `resCoindYonedaIso B` at `op ((barResolution k G).complex.X n)`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — coind-side match on the bar resolution
lemma shPhi_underlyingIso_hom_f_eq_resCoindYonedaIso
    {H : Subgroup G} (B : Rep.{u} k ↥H) (n : ℕ) :
    (groupCohomology.linearYonedaObjResProjectiveResolutionIso
        (barResolution k G) B).hom.f n =
      ((resCoindYonedaIso B).app (op ((barResolution k G).complex.X n))).hom :=
  rfl

end TateCohomology
