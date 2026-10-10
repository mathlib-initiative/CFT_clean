/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedNormSnakeDeflation'


/-!
# `tateδ`-level reconciliation of the two `(G/V)/Q` presentations

This module supplies the missing coherence link between the two `(G/V)/Q`
presentations of the deflated layer SES that the last-mile `G/U` Tate-transport
child (`class-formations-2-flexfamily-hyp-3-3-4-2-1-2-1-2-1-1-3-3-2-1`) needs:

* the **honest `Q`-invariants** presentation
  `hSEQ : D.QShortExact`
  (`CFT/ClassFormations/RestrictedDeflationTransition.lean`), the short exact sequence
  `(ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor Q)`
  whose term objects are `(Rep.quotientToInvariantsFunctor Q).obj (subrep_Vⱼ)`;
* the **`subrepUD`** presentation `D.subrepUDShortComplex_shortExact`
  (`CFT/ClassFormations/RestrictedDeflationTransition.lean`), whose term objects
  are `subrepUD h D.SUⱼ D.hUⱼ`.

Both are short exact sequences of `Rep k ((G ⧸ V) ⧸ Q)` over the **same** group,
and they are tied objectwise by the honest invariants-domain coefficient norm
`restrictedInvCoeffNormLE` — packaged as the morphism of short complexes
`restrictedInvCoeffNormRow' D` (already established, with its commuting squares
`restrictedInvCoeffNormLE_naturality_f'`/`_g'`, in
`RestrictedNormSnakeDeflation'.lean`).

## The reconciliation is *plain* δ-naturality, not a compatible-pair iso

`restrictedInvCoeffNormLE` is the genuine coefficient norm `N_Q` (its underlying
`fixedRep A V`-vector is `normEndo … t.1`), which is **off by `|Q| = [U:V]`** and
is therefore *not* a module isomorphism over a general `CommRing` (the `|Q|`
obstruction documented at length in `RestrictedNormSnakeDeflation.lean`).  So the
reconciliation is **not** an instance of the compatible-pair δ-engine
`TateCohomology.tateCohomologyIsoOfCompatiblePair_δ_naturality` — that engine
consumes coefficient *isomorphisms*, which do not exist here.

Instead the correct, faithful form is the ordinary naturality of the Tate
connecting map with respect to the morphism of short exact sequences
`restrictedInvCoeffNormRow' D` (identity change-of-group on `(G/V)/Q`), i.e. a
direct instance of `TateCohomology.tateδ_naturality`.  The induced maps on
`Ĥ⁻¹` / `Ĥ⁰` are the coefficient-functoriality images
`(tateCohomologyFunctor _).map (restrictedInvCoeffNormLE …)` — deflation-type
presentation maps, *not* isomorphisms — exactly as the whole-layer model
`ContinuousCohomology.tateδ_comp_deflationTateZero_eq` threads its deflation
maps `deflationTateZero` / `deflationTateNegOne` (also not isomorphisms) rather
than isos.  Pasting naturality squares to reach the `G/U` layer needs only
morphisms, so the morphism form is what the last mile composes with the group
transport `restrictedInfTransTateIso_δ_naturality`.

This is `class-formations-2-flexfamily-hyp-3-3-4-2-1-2-1-2-1-1-3-3-2-1-1`.
-/

@[expose] public section

universe u

open CategoryTheory
open ContinuousCohomology TateCohomology

namespace ClassFieldTheory

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A₁ A₂ A₃ : Rep k G}
  {V U : OpenNormalSubgroup G} {h : V ≤ U}
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]
  [Finite (G ⧸ V.toSubgroup)]

omit [Finite (G ⧸ V.toSubgroup)] in
/-- **`tateδ`-level reconciliation of the two `(G/V)/Q` presentations**
(per-position).  The Tate connecting map `TateCohomology.tateδ` commutes with the
morphism of short exact sequences `restrictedInvCoeffNormRow' D` relating the
honest `Q`-invariants presentation `hSEQ : D.QShortExact` and the `subrepUD`
presentation `D.subrepUDShortComplex_shortExact` — both over `(G ⧸ V) ⧸ Q`.

This is a direct instance of `TateCohomology.tateδ_naturality` for the identity
change-of-group on `(G/V)/Q`; the intertwining maps on `Ĥ⁻¹` / `Ĥ⁰` are the
coefficient-functoriality images of the invariants-domain coefficient norm
`restrictedInvCoeffNormLE` (the `.τ₁` / `.τ₃` legs of `restrictedInvCoeffNormRow'`,
see `restrictedTateδ_presReconcile_τ₁'` / `_τ₃'`).  These are *not* isomorphisms
(the `|Q|` obstruction), so this is the faithful morphism form the last-mile `G/U`
transport pastes with `restrictedInfTransTateIso_δ_naturality`; it is NOT a
compatible-pair iso. -/
-- blueprint.tex cf:flexibility / profinite-cohom:tate-les
--   (δ-naturality reconciling D.QShortExact ↔ subrepUDShortComplex, per-pos)
theorem restrictedTateδ_presReconcile'
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h)
    (hSEQ : D.QShortExact) (i : ℤ) :
    TateCohomology.δ hSEQ i
        ≫ (tateCohomologyFunctor (i + 1)).map
            (restrictedInvCoeffNormRow' D).τ₁
      = (tateCohomologyFunctor i).map (restrictedInvCoeffNormRow' D).τ₃
        ≫ TateCohomology.δ D.subrepUDShortComplex_shortExact i :=
  TateCohomology.δ_naturality hSEQ
    D.subrepUDShortComplex_shortExact (restrictedInvCoeffNormRow' D) i

omit [Finite (G ⧸ V.toSubgroup)] in
/-- The position-`1` intertwining leg of `restrictedTateδ_presReconcile'` is the
coefficient norm `restrictedInvCoeffNormLE` at position `1`. -/
lemma restrictedTateδ_presReconcile_τ₁'
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    (restrictedInvCoeffNormRow' D).τ₁
      = restrictedInvCoeffNormLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ :=
  rfl

omit [Finite (G ⧸ V.toSubgroup)] in
/-- The position-`3` intertwining leg of `restrictedTateδ_presReconcile'` is the
coefficient norm `restrictedInvCoeffNormLE` at position `3`. -/
lemma restrictedTateδ_presReconcile_τ₃'
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    (restrictedInvCoeffNormRow' D).τ₃
      = restrictedInvCoeffNormLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ :=
  rfl

end ClassFieldTheory
