/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroHomologyIsoOpCancelUp

public import CFT.RepresentationTheory.Homological.TateCohomology.RestrictedStandardComplex


/-!
# Foundations: `ConnectData` packaging of the RESTRICTED complete-standard Hom complex

blueprint.tex `foundations:restr-complete` (Lemma 1.19), `foundations:tate-def`
(Def. 1.11).

This module is the RESTRICTED analogue of `CompleteStandardHomConnectData.lean`.
Where that module packages the *unrestricted* complete-standard Hom complex
`completeStandardHomComplex M` (`M : Rep k Γ`) as a `CochainComplex.ConnectData`
and reads off its positive-degree ℤ→ℕ homology reindex `csHomComplexHomologyIsoPos`,
this module does the same for the RESTRICTED complex
`completeStandardHomComplexRestrictedUp H B`
(`CFT/Foundations/ShapiroHomologyIsoOpCancelUp.lean`), the folded `reshape rfl`
of the `Hom_↥H(-, B)` complex over the *restricted* complete standard resolution
`Res^G_H X_•(G)` (`completeStandardResolutionRestricted H`).

* `restrictedDualStandardComplexHomComplex H B : ChainComplex (ModuleCat k) ℕ` —
  the negative (dual) part, `Hom_↥H(Res(dualStandardComplex k G), B)`, built with
  the same `rightOp.mapHomologicalComplex + unop` pattern as
  `dualStandardComplexHomComplex`.
* `restrictedHomConnectData H B : CochainComplex.ConnectData
    (restrictedDualStandardComplexHomComplex H B)
    ((restrictedStandardComplex H).linearYonedaObj k B)` — the seam datum, with
  positive part `Hom_↥H(Res(standardComplex k G), B)` and seam differential
  `d₀ = (completeStandardHomComplexRestrictedUp H B).d (-1) 0`.
* `restrictedHomComplexIso H B :
    (restrictedHomConnectData H B).cochainComplex ≅ completeStandardHomComplexRestrictedUp H B`
  — the degreewise-`rfl` reshape iso.
* `completeStandardHomRestrictedHomologyIsoPos H B n :
    (completeStandardHomComplexRestrictedUp H B).homology (n : ℤ)
      ≅ ((restrictedStandardComplex H).linearYonedaObj k B).homology n` — the
  positive-degree ℤ→ℕ reindex (the restricted analogue of
  `csHomComplexHomologyIsoPos`), obtained as the reshape-transported
  `ConnectData.homologyIsoPos`.
* `restrictedStdLinearYonedaIsoNaturalityEndpoint H B` — the degreewise-`rfl` iso
  identifying the positive part `(restrictedStandardComplex H).linearYonedaObj k B`
  with the codomain of the naturality-core std endpoint
  `(((Rep.resFunctor H.subtype).op ⋙ (linearYoneda k (Rep k ↥H)).obj B)
      .mapHomologicalComplex (down ℕ).symm).obj (standardComplex k G).op`
  (`resCoindYonedaIso_barStdComparison_naturality_homologyMap`,
  `ShapiroNaturalityCore.lean`).

The construction is **Tate-free / `groupCohomologyIso`-free**: it never routes
through `completeStandardHomComplexIsoGroupCohomology`, the Tate bridge, or the
`-5-1` bridge — it is the pure `CochainComplex.ConnectData` positive-degree
`homologyIsoPos`, exactly as `csHomComplexHomologyIsoPos` is.

This supplies the missing restricted-side reindex that piece (3) of the residual
`foundations-10-2-5-1-1-2-1-3-1-5-2-3-1-3`
(`CFT/Foundations/ShapiroThetaStdPresentation.lean`) is blocked on.
-/

@[expose] public section

open CategoryTheory Opposite

namespace TateCohomology

universe u

-- Route P (p15-finite-refactor-1): hypothesis-binders [Fintype _]->[Finite _];
-- the enumeration required by the Tate/Shapiro APIs is supplied locally via
-- Fintype.ofFinite (proof-irrelevance defeq).
attribute [local instance] Fintype.ofFinite

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
variable (H : Subgroup G) [Finite ↥H] [DecidableEq ↥H]

/-- **The restricted dual-standard Hom chain complex** `Hom_↥H(Res(dualStandardComplex k G), B)`.

This is the negative (dual) part of `completeStandardHomComplexRestrictedUp H B`.
It is built with exactly the `rightOp.mapHomologicalComplex + unop` pattern of
`dualStandardComplexHomComplex`, but on the *restricted* dual-standard cochain
complex `Res^G_H (dualStandardComplex k G)` (= `(resFunctor H.subtype).mapHC`
applied to `dualStandardComplex k G`).  In degree `n` it is
`Hom_↥H(Res((dualStandardComplex k G).X n), B)`, which is degreewise (by `rfl`)
the `(negSucc n)`-object of `completeStandardHomComplexRestrictedUp H B`
(`completeStandardComplex.X_negSucc` restricted). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11)
noncomputable def restrictedDualStandardComplexHomComplex (B : Rep k ↥H) :
    ChainComplex (ModuleCat k) ℕ :=
  (((((linearYoneda k (Rep k ↥H)).obj B).rightOp.mapHomologicalComplex
      (ComplexShape.up ℕ)).obj
      (((Rep.resFunctor H.subtype).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (dualStandardComplex k G)))).unop

/-- **`ConnectData` packaging of `completeStandardHomComplexRestrictedUp`.**
The gluing datum whose positive part is `(restrictedStandardComplex H).linearYonedaObj k B`
(= `Hom_↥H(Res(standardComplex k G), B)`), whose negative part is
`restrictedDualStandardComplexHomComplex H B`, and whose seam differential `d₀`
is the contravariant-Hom image of the restricted norm seam (definitionally
`(completeStandardHomComplexRestrictedUp H B).d (-1) 0`).

This mirrors `csHomConnectData` for the restricted resolution. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11)
noncomputable def restrictedHomConnectData (B : Rep k ↥H) :
    CochainComplex.ConnectData (restrictedDualStandardComplexHomComplex H B)
      ((restrictedStandardComplex H).linearYonedaObj k B) where
  d₀ := (completeStandardHomComplexRestrictedUp H B).d (Int.negSucc 0) 0
  comp_d₀ :=
    (completeStandardHomComplexRestrictedUp H B).d_comp_d (Int.negSucc 1) (Int.negSucc 0) 0
  d₀_comp := (completeStandardHomComplexRestrictedUp H B).d_comp_d (Int.negSucc 0) 0 1

/-- **Reshape iso identifying the packaged complex with
`completeStandardHomComplexRestrictedUp`.**  Degreewise the objects agree
definitionally (positive part via `completeStandardComplex.X_ofNat` restricted
and `linearYonedaObj`, negative part via `completeStandardComplex.X_negSucc`
restricted), and the differentials agree by the `ConnectData.d` case split
matching the reshaped `mapHomologicalComplex` differential and the seam.

This mirrors `csHomComplexIso`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11)
noncomputable def restrictedHomComplexIso (B : Rep k ↥H) :
    (restrictedHomConnectData H B).cochainComplex ≅
      completeStandardHomComplexRestrictedUp H B :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => match i with
      | (_ : ℕ) => Iso.refl _
      | Int.negSucc _ => Iso.refl _)
    (fun i j hij => by
      rw [ComplexShape.up_Rel] at hij
      subst hij
      match i with
      | (n : ℕ) => simp only [Iso.refl_hom]; rfl
      | Int.negSucc 0 => simp only [Iso.refl_hom]; rfl
      | Int.negSucc (n + 1) => simp only [Iso.refl_hom]; rfl)

/-- **Restricted positive-degree ℤ→ℕ reindex** (the restricted analogue of
`csHomComplexHomologyIsoPos`).  The positive-degree homology of
`completeStandardHomComplexRestrictedUp H B`, transported across
`restrictedHomComplexIso H B` and reindexed by the `ConnectData.homologyIsoPos`
of `restrictedHomConnectData H B`, is the ordinary (ℕ-graded) homology of the
positive part `(restrictedStandardComplex H).linearYonedaObj k B`
(= `Hom_↥H(Res(standardComplex k G), B)`).

Pure `ConnectData` reindex — Tate-free, `groupCohomologyIso`-free. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11)
noncomputable def completeStandardHomRestrictedHomologyIsoPos (B : Rep k ↥H) (n : ℕ) [NeZero n] :
    (completeStandardHomComplexRestrictedUp H B).homology (n : ℤ) ≅
      ((restrictedStandardComplex H).linearYonedaObj k B).homology n :=
  HomologicalComplex.homologyMapIso (restrictedHomComplexIso H B).symm (n : ℤ) ≪≫
    (restrictedHomConnectData H B).homologyIsoPos n (n : ℤ) rfl

/-- **The positive part identified with the naturality-core std endpoint codomain.**
The `ConnectData` positive part `(restrictedStandardComplex H).linearYonedaObj k B`
(= `Hom_↥H(Res(standardComplex k G), B)`) coincides, degreewise by `rfl`, with the
codomain of the naturality-core std endpoint
`(NatIso.mapHomologicalComplex (resCoindYonedaIso B) (down ℕ).symm).hom.app
  (standardComplex k G).op`
(`resCoindYonedaIso_barStdComparison_naturality_homologyMap`,
`ShapiroNaturalityCore.lean`), namely
`(((Rep.resFunctor H.subtype).op ⋙ (linearYoneda k (Rep k ↥H)).obj B)
    .mapHomologicalComplex (down ℕ).symm).obj (standardComplex k G).op`.

Both are `Hom_↥H(op(Res((standardComplex k G).X n)), B)` in degree `n`, with the
same precomposition differential; the shapes `(up ℕ)` (from `linearYonedaObj`)
and `(down ℕ).symm` are defeq, so the identification is a degreewise-`rfl` iso. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13)
noncomputable def restrictedStdLinearYonedaIsoNaturalityEndpoint (B : Rep k ↥H) :
    (restrictedStandardComplex H).linearYonedaObj k B ≅
      ((((Rep.resFunctor H.subtype).op ⋙ (linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex
          (ComplexShape.down ℕ).symm).obj ((Rep.standardComplex k G).op)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun _ => Iso.refl _)
    (fun i j hij => by
      simp only [Iso.refl_hom]; rfl)

omit [Finite G] [DecidableEq G] [Finite ↥H] [DecidableEq ↥H] in
/-- Degreewise action of the inverse of the degreewise-`rfl` reshape
`restrictedStdLinearYonedaIsoNaturalityEndpoint`: the identity on elements. -/
lemma restrictedStdLinearYonedaIsoNaturalityEndpoint_inv_f_hom_apply (B : Rep k ↥H) (n : ℕ)
    (x : ((((Rep.resFunctor H.subtype).op ⋙ (linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex
          (ComplexShape.down ℕ).symm).obj ((Rep.standardComplex k G).op)).X n) :
    ((restrictedStdLinearYonedaIsoNaturalityEndpoint H B).inv.f n).hom x = x := rfl

end TateCohomology
