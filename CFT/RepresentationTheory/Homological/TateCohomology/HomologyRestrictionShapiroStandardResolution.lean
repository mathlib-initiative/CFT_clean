/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionInstancesRestricted

public import CFT.RepresentationTheory.Homological.TateCohomology.HomologyRestrictionShapiroDegreeOne


/-!
# Positive-part projective resolution of `completeStandardResolutionRestricted K`

This module exposes the **positive (chain) half** of the restricted complete
standard resolution `completeStandardResolutionRestricted K`
(`CFT/Foundations/CompleteResolutionInstancesRestricted.lean`) as an honest
`ProjectiveResolution (Rep.trivial k ↥K k)`, for a finite group `G` and a finite
subgroup `K ≤ G`.

The positive half of `completeStandardComplex k G` is *definitionally*
`Rep.standardComplex k G` (see `CFT/Foundations/CompleteStandardComplex.lean`,
lemma `X_ofNat`/`d_ofNat`), i.e. the complex of the intrinsic
`Rep.standardResolution k G`.  Restricting scalars along `K.subtype`, the positive
half of `completeStandardComplexRestricted K` is, in each nonnegative degree
`n : ℕ`, definitionally `(Rep.resFunctor K.subtype).obj ((Rep.standardComplex k G).X n)`
(see `completeStandardComplexRestricted.X_ofNat`).  Hence the natural
`ProjectiveResolution` presenting that positive half is

  `(Rep.resFunctor K.subtype).mapProjectiveResolution (Rep.standardResolution k G)`,

which resolves `(Rep.resFunctor K.subtype).obj (Rep.trivial k G k) = Rep.trivial k ↥K k`
(the res-of-trivial identity is definitional, exactly as on the bar side in
`CFT/Foundations/ShapiroGlue.lean` with `barResolution k G`).

## Main definitions / results

* `completeStandardRestrictedPosResolution K : ProjectiveResolution (Rep.trivial k ↥K k)`
  — the positive-degree part of `completeStandardResolutionRestricted K`.
* `completeStandardRestrictedPosResolution_complex_X_ofNat` /
  `completeStandardRestrictedPosResolution_complex_d_ofNat` — the degreewise
  definitional identification of its complex with the nonnegative-degree part of
  `completeStandardComplexRestricted K`.
* `completeStandardRestrictedPosResolution_coinvariantsTensorObj_X` — the
  degreewise definitional identification of its `coinvariantsTensorObj` over
  `C := Rep.res K.subtype A` with the nonnegative-degree `coinvariantsTensorObj`
  of `completeStandardComplexRestricted K`.

No Tate/Shapiro transport appears here; this is pure resolution plumbing for the
STANDARD-side deg-1 bridge.

-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:tate-def (Def. 1.11)
-/

@[expose] public section

-- Route P (gate p15-finite-refactor-1-2-gate): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary
-- (Fintype.ofFinite; proof-irrelevance defeq).
attribute [local instance] Fintype.ofFinite

open CategoryTheory

-- Relocation note (task profinite-cohom-relocate-restricted-std-duality-to-foundations):
-- moved from CFT/ProfiniteCohomology/ into CFT/Foundations/ for in-layer reuse; namespace
-- kept as `ContinuousCohomology` (fallback per task spec) so consumer references are unchanged.
namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
    (A : Rep.{u} k G) (K : Subgroup G) [Finite ↥K] [DecidableEq ↥K]

/-- **Positive-part projective resolution of `completeStandardResolutionRestricted K`.**

The positive (chain) half of the restricted complete standard resolution,
packaged as a `ProjectiveResolution` of the trivial `↥K`-representation `k`.  It
is `(Rep.resFunctor K.subtype).mapProjectiveResolution (Rep.standardResolution k G)`,
which resolves `(Rep.resFunctor K.subtype).obj (Rep.trivial k G k) = Rep.trivial k ↥K k`
(res-of-trivial is definitional).  In each nonnegative degree `n : ℕ` its complex
is `(Rep.resFunctor K.subtype).obj ((Rep.standardComplex k G).X n)`, which is
definitionally the degree-`n` object of `completeStandardComplexRestricted K`
(see the rewrite lemmas below).

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
noncomputable def completeStandardRestrictedPosResolution :
    ProjectiveResolution (Rep.trivial k ↥K k) :=
  (Rep.resFunctor K.subtype).mapProjectiveResolution (Rep.standardResolution k G)

-- PORT_STANDARD.md §3 rule 2 / §5 (task port-foundations-p15-seamtags): transparent wrapper — the
-- one-application functor image `(Rep.resFunctor K.subtype).mapProjectiveResolution
-- (Rep.standardResolution k G)` of a known projective resolution; no data of its own.  Tagged for
-- the same reason as `completeStandardHomComplexIsoGroupHomology` (over-approximated load-bearing
-- set of the intertwiner residual).
attribute [implicit_reducible] completeStandardRestrictedPosResolution

omit [Finite G] [Finite ↥K] [DecidableEq ↥K] in
/-- The complex of `completeStandardRestrictedPosResolution K` at a nonnegative
degree `n : ℕ` is definitionally the degree-`(n : ℤ)` object of
`completeStandardComplexRestricted K`. -/
lemma completeStandardRestrictedPosResolution_complex_X_ofNat (n : ℕ) :
    (completeStandardRestrictedPosResolution (k := k) (G := G) K).complex.X n
      = (TateCohomology.completeStandardComplexRestricted K).X (n : ℤ) := rfl

omit [Finite G] [Finite ↥K] [DecidableEq ↥K] in
/-- The differentials of `completeStandardRestrictedPosResolution K` in
nonnegative degrees are definitionally those of `completeStandardComplexRestricted K`. -/
lemma completeStandardRestrictedPosResolution_complex_d_ofNat (n m : ℕ) :
    (completeStandardRestrictedPosResolution (k := k) (G := G) K).complex.d n m
      = (TateCohomology.completeStandardComplexRestricted K).d (n : ℤ) (m : ℤ) := rfl

omit [Finite G] [Finite ↥K] [DecidableEq ↥K] in
/-- The `coinvariantsTensorObj` over `C := Rep.res K.subtype A` of the positive
resolution complex agrees, in each nonnegative degree `n : ℕ`, with the
`coinvariantsTensorObj` of the nonnegative-degree part of
`completeStandardComplexRestricted K`.  This records that the degree-`1`
`coinvariantsTensor` homology term of `completeStandardRestrictedPosResolution K`
over `C` is the same term the parent's complete/standard route
(`completeStandardResolutionRestricted K`) produces. -/
lemma completeStandardRestrictedPosResolution_coinvariantsTensorObj_X (n : ℕ) :
    ((completeStandardRestrictedPosResolution (k := k) (G := G) K).complex.coinvariantsTensorObj
        (Rep.res K.subtype A)).X n
      = (((Rep.coinvariantsTensor k ↥K).obj (Rep.res K.subtype A)).obj
          ((TateCohomology.completeStandardComplexRestricted K).X (n : ℤ))) := rfl

end ContinuousCohomology
