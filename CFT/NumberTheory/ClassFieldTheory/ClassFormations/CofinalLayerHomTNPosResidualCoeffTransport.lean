/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPosResidualNTRecon

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryaginNat


/-!
# Coefficient transport iso `T` for the residual coefficient clause `-3-2`

The coefficient clause of the cofinal Hom-side positive-degree naturality square
(`class-formations-…-3-2`) compares two Tate layers over
`Q_K = (G ⧸ K) ⧸ N_K`, `N_K = K.map (mk' K)`, whose coefficient objects are
genuinely different:

* the LHS layer `eL_K (homTransition x)` has coefficient
  `Hom(Rep.quotientToInvariants A^K N_K, Rep.quotientToInvariants C^K N_K)`
  (`(Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A K) N_K)).obj
  (Rep.quotientToInvariants (Rep.quotientToInvariants C K) N_K)`);
* the RHS layer `finiteHeartHomInflationMul … q̄ … (eL_U x)` has coefficient
  `Hom(res q̄ (A^U)^{N_U}, res q̄ (C^U)^{N_U})`
  (`(Rep.ihom (Rep.res q̄ (Rep.quotientToInvariants (Rep.quotientToInvariants A U) N_U))).obj
      (Rep.res q̄ (Rep.quotientToInvariants (Rep.quotientToInvariants C U) N_U))`).

This module supplies the **coefficient transport iso** `T`
(`coeffTransportIso`, a `Rep ℤ Q_K`-iso) that reconciles the two, built by
*reusing* the `-3-3-1` (C) coefficient reconciliation isos
`residualCoeffReconIsoA` / `residualCoeffReconIsoC`
(`ClassFieldTheory.CofinalLayerHomTNPosResidualNTRecon`) functorially through
the internal hom `Rep.ihom` (contravariant in the first argument), together with
its Tate-level image `Ttate` (`coeffTransportTate`).

## Main definitions

* `ClassFieldTheory.ihomCongr` — generic congruence iso
  `(Rep.ihom A₁).obj B₁ ≅ (Rep.ihom A₂).obj B₂` from `eA : A₁ ≅ A₂`,
  `eB : B₁ ≅ B₂`, assembled from the closed-monoidal bifunctor
  `MonoidalClosed.internalHom` (contravariant in the first, covariant in the
  second argument).  Its underlying map is conjugation `φ ↦ eB.hom ∘ φ ∘ eA.inv`
  (`ihomCongr_hom_apply`).
* `ClassFieldTheory.coeffTransportIso` — the transport iso `T` over `Q_K`,
  `ihomCongr` of the (A-side) and (C-side) `-3-3-1` reconciliation isos.
* `ClassFieldTheory.coeffTransportTate` — its Tate-level image `Ttate`,
  `(tateCohomologyFunctor i).mapIso T`, the Rep-cohomology transport the clause
  assembly `-3-2-2` consumes.

## Reuse

The two coefficient reconciliation isos over `Q_K`
(`res q̄ (Rep.quotientToInvariants (Rep.quotientToInvariants A U) N_U) ≅
Rep.quotientToInvariants (Rep.quotientToInvariants A K) N_K`, and the same
with `C`) are **not** re-derived here — they are imported as
`residualCoeffReconIsoA` / `residualCoeffReconIsoC` from `-3-3-1`.  `T` merely
maps them through `Rep.ihom`.  This module is `ClassFormations`-local (no
`CFT/Duality/` import).
-/

@[expose] public section

open CategoryTheory Rep MonoidalClosed Opposite

namespace ClassFieldTheory

open ContinuousCohomology (IsDiscrete IsFixedBy)

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Congruence iso for the internal hom** `Rep.ihom` in both arguments.  From
`eA : A₁ ≅ A₂` (first argument, contravariant) and `eB : B₁ ≅ B₂` (second
argument, covariant) this builds `(Rep.ihom A₁).obj B₁ ≅ (Rep.ihom A₂).obj B₂`.

Assembled from the closed-monoidal internal-hom bifunctor
`MonoidalClosed.internalHom : (Rep k H)ᵒᵖ ⥤ Rep k H ⥤ Rep k H` (whose object at
`op A` is `Rep.ihom A` and whose first-argument map is `MonoidalClosed.pre`):
apply `eB` in the second slot and `eA.op` (contravariantly) in the first slot.
On underlying modules it is conjugation `φ ↦ eB.hom ∘ₗ φ ∘ₗ eA.inv`
(`ihomCongr_hom_apply`). -/
-- blueprint.tex tn:nakayama-tate (Hom form) — internal-hom congruence for coefficient transport
-- `@[implicit_reducible]`: a transparent wrapper (a `≪≫` composite of two `mapIso`s of
-- `MonoidalClosed.internalHom`).
@[implicit_reducible]
noncomputable def ihomCongr {k : Type} [CommRing k] {H : Type} [Group H]
    {A₁ A₂ B₁ B₂ : Rep k H} (eA : A₁ ≅ A₂) (eB : B₁ ≅ B₂) :
    (Rep.ihom A₁).obj B₁ ≅ (Rep.ihom A₂).obj B₂ :=
  (MonoidalClosed.internalHom.obj (op A₁)).mapIso eB ≪≫
    ((MonoidalClosed.internalHom.mapIso eA.op).app B₂).symm

/-- The underlying `k`-linear action of `ihomCongr eA eB` on a hom
`φ : A₁.V →ₗ[k] B₁.V` is conjugation `φ ↦ eB.hom ∘ₗ φ ∘ₗ eA.inv`.  Definitional:
`MonoidalClosed.pre` is precomposition and `Rep.ihom _` acts by post-composition. -/
-- blueprint.tex tn:nakayama-tate (Hom form) — ihomCongr acts by conjugation
@[simp] lemma ihomCongr_hom_apply {k : Type} [CommRing k] {H : Type} [Group H]
    {A₁ A₂ B₁ B₂ : Rep k H} (eA : A₁ ≅ A₂) (eB : B₁ ≅ B₂) (φ : A₁.V →ₗ[k] B₁.V) :
    (ihomCongr eA eB).hom.hom.toLinearMap φ
      = eB.hom.hom.toLinearMap ∘ₗ φ ∘ₗ eA.inv.hom.toLinearMap :=
  rfl

/-- The `ihomCongr eA eB` conjugation on an internal-hom vector, evaluated at a point:
`(eB ∘ φ ∘ eA⁻¹) a = eB (φ (eA⁻¹ a))`.  Stated on the internal-hom carrier (not on
`A₁.V →ₗ[k] B₁.V`, the form of `ihomCongr_hom_apply`) so it rewrites the elements that
`Rep.Hom.hom` of an internal-hom morphism produces; the iso analogue of
`ihomCongrMor_hom_apply_apply`. -/
-- blueprint.tex tn:nakayama-tate (Hom form) — ihomCongr acts by conjugation, pointwise
lemma ihomCongr_hom_apply_apply {k : Type} [CommRing k] {H : Type} [Group H]
    {A₁ A₂ B₁ B₂ : Rep k H} (eA : A₁ ≅ A₂) (eB : B₁ ≅ B₂) (φ : (Rep.ihom A₁).obj B₁)
    (a : A₂) :
    (show A₂.V →ₗ[k] B₂.V from (ihomCongr eA eB).hom.hom φ) a
      = eB.hom.hom ((show A₁.V →ₗ[k] B₁.V from φ) (eA.inv.hom a)) :=
  rfl

/-- **Congruence MORPHISM for the internal hom** `Rep.ihom`, the honest
morphism analogue of `ihomCongr` when only the first argument is reconciled by an
iso.  From `eA : A₁ ≅ A₂` (first argument, contravariant, needs an iso to invert)
and `fB : B₁ ⟶ B₂` (second argument, covariant, only a morphism) this builds
`(Rep.ihom A₁).obj B₁ ⟶ (Rep.ihom A₂).obj B₂`.

Built exactly as `ihomCongr eA (–)` unfolds, but with the covariant factor a
`.map` of a *morphism* instead of `.hom` of an iso:
`(Rep.ihom A₁).map fB ≫ ((internalHom.mapIso eA.op).app B₂).inv`.  Definitionally
`ihomCongr eA eB = ihomCongrMor eA eB.hom` (so the two agree whenever `fB` is
`eB.hom`).  This is the version the route-2 residual coefficient transport uses:
the C-side is only the honest forward morphism `residualCoeffReconMorphismC`
(needs no `IsFixedBy C U`), while the A-side stays a genuine iso via `hAU`. -/
-- blueprint.tex tn:nakayama-tate (Hom form) — internal-hom congruence morphism (iso/mor slots)
-- `@[implicit_reducible]`: a transparent wrapper (a composite of an `internalHom` map and an
-- inverse `mapIso` component), so consumers see through it at `.implicit` (PORT_STANDARD rule 3).
@[implicit_reducible]
noncomputable def ihomCongrMor {k : Type} [CommRing k] {H : Type} [Group H]
    {A₁ A₂ B₁ B₂ : Rep k H} (eA : A₁ ≅ A₂) (fB : B₁ ⟶ B₂) :
    (Rep.ihom A₁).obj B₁ ⟶ (Rep.ihom A₂).obj B₂ :=
  (MonoidalClosed.internalHom.obj (op A₁)).map fB ≫
    ((MonoidalClosed.internalHom.mapIso eA.op).app B₂).inv

/-- The underlying `k`-linear action of `ihomCongrMor eA fB` on a hom
`φ : A₁.V →ₗ[k] B₁.V` is conjugation `φ ↦ fB.hom ∘ₗ φ ∘ₗ eA.inv`, mirroring
`ihomCongr_hom_apply`. -/
-- blueprint.tex tn:nakayama-tate (Hom form) — ihomCongrMor acts by conjugation
@[simp] lemma ihomCongrMor_hom_apply {k : Type} [CommRing k] {H : Type} [Group H]
    {A₁ A₂ B₁ B₂ : Rep k H} (eA : A₁ ≅ A₂) (fB : B₁ ⟶ B₂) (φ : A₁.V →ₗ[k] B₁.V) :
    (ihomCongrMor eA fB).hom.toLinearMap φ
      = fB.hom.toLinearMap ∘ₗ φ ∘ₗ eA.inv.hom.toLinearMap :=
  rfl

/-- The `ihomCongrMor eA fB` conjugation on an internal-hom vector, evaluated at a point:
`(fB ∘ φ ∘ eA⁻¹) a = fB (φ (eA⁻¹ a))`.  Stated on the internal-hom carrier (not on
`A₁.V →ₗ[k] B₁.V`, the form of `ihomCongrMor_hom_apply`) so it rewrites the elements that
`Rep.Hom.hom` of an internal-hom morphism produces. -/
-- blueprint.tex tn:nakayama-tate (Hom form) — ihomCongrMor acts by conjugation, pointwise
lemma ihomCongrMor_hom_apply_apply {k : Type} [CommRing k] {H : Type} [Group H]
    {A₁ A₂ B₁ B₂ : Rep k H} (eA : A₁ ≅ A₂) (fB : B₁ ⟶ B₂) (φ : (Rep.ihom A₁).obj B₁)
    (a : A₂) :
    (show A₂.V →ₗ[k] B₂.V from (ihomCongrMor eA fB).hom φ) a
      = fB.hom ((show A₁.V →ₗ[k] B₁.V from φ) (eA.inv.hom a)) :=
  rfl

/-- **Coefficient transport MORPHISM `T`** over `Q_K = (G ⧸ K) ⧸ N_K`, the honest
route-2 replacement for `coeffTransportIso` that carries **only** `hAU` (no
`hfixC`).  Built by `ihomCongrMor` of the kept A-side reconciliation ISO
`residualCoeffReconIsoA` (valid via `hAU`, used contravariantly in the first
`Rep.ihom` slot) and the honest C-side forward MORPHISM
`residualCoeffReconMorphismC` (needs only `K ≤ U`, covariant in the second slot).

This matches that the honest target coefficient map `homReducedCoeffMap` is itself
only a morphism: for a genuine class module `C` (`C^U ⊊ C^K`) there is no C-side
iso, so the transport degrades to a morphism while the A-side (the ℤ-free module
trivialised by the cofinal subsystem) stays an iso.  Definitionally
`coeffTransportMor A C U K hUK hfixA` equals `(coeffTransportIso …).hom` whenever
`hfixC` holds (both C-side factors are the vector-identity inclusion). -/
-- blueprint.tex tn:nakayama-tate (Hom form); foundations:inf-res (Prop. 1.29)
-- coefficient transport MORPHISM T over Q_K (no hfixC)
-- `@[implicit_reducible]`: a transparent wrapper (`ihomCongrMor` of the two named
-- reconciliation maps under four `letI`s).
@[implicit_reducible]
noncomputable def coeffTransportMor (A C : Rep ℤ G) (U K : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G))
    (hfixA : IsFixedBy A (U : Subgroup G)) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (K : Subgroup G).Normal := K.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))).Normal :=
      Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
    (Rep.ihom (Rep.res (homReducedQuot U K U K hUK hUK)
        (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))).obj
        (Rep.res (homReducedQuot U K U K hUK hUK)
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))) ⟶
      (Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (K : Subgroup G))
          ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))))).obj
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (K : Subgroup G))
          ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G)))) :=
  letI : (U : Subgroup G).Normal := U.isNormal'
  letI : (K : Subgroup G).Normal := K.isNormal'
  letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))).Normal :=
    Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
  ihomCongrMor (residualCoeffReconIsoA A U K hUK hfixA)
    (residualCoeffReconMorphismC C U K hUK)

/-- **Tate-level coefficient transport MORPHISM `Ttate`** over `Q_K`, the image of
`coeffTransportMor` under the Tate cohomology functor `Ĥⁱ(Q_K, -)` — a
`ModuleCat ℤ`-morphism (NOT an iso `.mapIso`).  The route-2 replacement for
`coeffTransportTate` carrying only `hAU`. -/
-- blueprint.tex tn:nakayama-tate (Hom form) — Tate-level coefficient transport morphism Ttate
-- `@[implicit_reducible]`: a transparent wrapper
-- (`(tateCohomologyFunctor i).map coeffTransportMor`).
@[implicit_reducible]
noncomputable def coeffTransportTateMor (A C : Rep ℤ G) (U K : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G))
    (hfixA : IsFixedBy A (U : Subgroup G)) (i : ℤ) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (K : Subgroup G).Normal := K.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))).Normal :=
      Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
    (_root_.tateCohomologyFunctor i).obj
        ((Rep.ihom (Rep.res (homReducedQuot U K U K hUK hUK)
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))).obj
        (Rep.res (homReducedQuot U K U K hUK hUK)
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))) ⟶
      (_root_.tateCohomologyFunctor i).obj
        ((Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (K : Subgroup G))
            ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))))).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (K : Subgroup G))
            ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))))) :=
  letI : (U : Subgroup G).Normal := U.isNormal'
  letI : (K : Subgroup G).Normal := K.isNormal'
  letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))).Normal :=
    Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
  (_root_.tateCohomologyFunctor i).map (coeffTransportMor A C U K hUK hfixA)

/-- **`N_U` as an `OpenNormalSubgroup` of the finite quotient `Γ_U = G ⧸ U`.**
The residual normal subgroup `N_U = U.map (mk' U) ⊴ G ⧸ U` bundled with its
openness (automatic: `G ⧸ U` is finite discrete) and normality, so that the
N-level `homFixedRepIso` (stated for an `OpenNormalSubgroup` of a profinite group)
applies over `Γ_U`.  This is the same `N_U` that `cofinalLayerCoeffEquiv`
(`eL`) forms internally over the abstract finite `Γ`. -/
-- blueprint.tex cf:nakayama-tate-profinite (residual normal N_U over Γ_U = G⧸U)
@[implicit_reducible]
noncomputable def homReducedN (U : OpenNormalSubgroup G) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    OpenNormalSubgroup (G ⧸ (U : Subgroup G)) :=
  letI : (U : Subgroup G).Normal := U.isNormal'
  { toOpenSubgroup :=
      { toSubgroup := (U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))
        isOpen' := isOpen_discrete _ }
    isNormal' := Subgroup.Normal.map U.isNormal' _ (QuotientGroup.mk'_surjective _) }

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Membership in `homReducedN U`**: it is the image `U.map (mk' U)`.  The API consumers use
instead of unfolding the bundled subgroup. -/
theorem mem_homReducedN (U : OpenNormalSubgroup G) (x : G ⧸ (U : Subgroup G)) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    x ∈ (homReducedN U : Subgroup (G ⧸ (U : Subgroup G)))
      ↔ x ∈ (U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)) :=
  Iff.rfl

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`N_U` acts trivially on `A^U`.**  When `A` is fixed by `U` (`hfixA`), the
residual normal `N_U = U.map (mk' U)` acts trivially on the fixed-point layer
`Rep.quotientToInvariants A U` over `Γ_U`: for `n = [u] ∈ N_U` (`u ∈ U`) and `a ∈ A^U`, the
`Γ_U`-action is `A.ρ u a = a`.  This is the `htriv` hypothesis the N-level
`homFixedRepIso` requires. -/
-- blueprint.tex tn:nakayama-tate (finite/Hom form) — trivial N_U-action on the fixed layer
lemma homReducedN_triv (A : Rep ℤ G) (U : OpenNormalSubgroup G)
    (_hfixA : IsFixedBy A (U : Subgroup G)) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    ∀ (u : (homReducedN U : Subgroup (G ⧸ (U : Subgroup G))))
        (a : (Rep.quotientToInvariants A (U : Subgroup G))),
      (Rep.quotientToInvariants A (U : Subgroup G)).ρ (u : G ⧸ (U : Subgroup G)) a = a := by
  let : (U : Subgroup G).Normal := U.isNormal'
  rintro ⟨u, hu⟩ a
  obtain ⟨g, hg, rfl⟩ := (mem_homReducedN U u).1 hu
  apply Subtype.ext
  change A.ρ g (a.val : A) = a.val
  exact a.property ⟨g, hg⟩

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Route-2 morphism form of `homReducedCoeffMap_eq`.**  The honest reduced
coefficient morphism `homReducedCoeffMap` (which itself carries only `hfixA`)
equals the abstract `res q̄`/internal-hom coefficient morphism `resIhomIso q̄ …`
followed by the coefficient transport MORPHISM `T = coeffTransportMor` (no
`hfixC`), conjugated by the two N-level `homFixedRepIso` identifications.

This is the exact analogue of `homReducedCoeffMap_eq` with the C-side iso factor
`(coeffTransportIso …).hom` replaced by the honest morphism `coeffTransportMor …`;
the two coincide (both C-side factors are the vector-identity inclusion).  The proof
is elementwise: after `Rep.hom_ext` and extensionality on the internal-hom vector it
rewrites both sides to the same vector through the `_apply`/`_coe` API lemmas of each
factor.  Carries only `hAU = hfixA`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); tn:nakayama-tate (Hom form)
-- morphism form of the reduced Hom inflation coefficient-morphism compatibility (no hfixC)
lemma homReducedCoeffMap_eq_mor (A C : Rep ℤ G) (U K : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G))
    (hfixA : IsFixedBy A (U : Subgroup G)) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (K : Subgroup G).Normal := K.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))).Normal :=
      Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
    homReducedCoeffMap A C U K U K hUK hUK hfixA
      = (Rep.resFunctor (homReducedQuot U K U K hUK hUK)).map
            (homFixedRepIso (Rep.quotientToInvariants A (U : Subgroup G))
                (Rep.quotientToInvariants C (U : Subgroup G))
              (homReducedN U) (homReducedN_triv A U hfixA)).hom
          ≫ (resIhomIso (homReducedQuot U K U K hUK hUK)
              (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
                ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
                ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))).hom
          ≫ coeffTransportMor A C U K hUK hfixA
          ≫ (homFixedRepIso (Rep.quotientToInvariants A (K : Subgroup G))
                (Rep.quotientToInvariants C (K : Subgroup G))
              (homReducedN K)
              (homReducedN_triv A K (fun a k hk => hfixA a k (hUK hk)))).inv := by
  let : (U : Subgroup G).Normal := U.isNormal'
  let : (K : Subgroup G).Normal := K.isNormal'
  let : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))).Normal :=
    Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
  refine Rep.hom_ext (DFunLike.ext _ _ fun x => Subtype.ext ?_)
  refine @LinearMap.ext ℤ ℤ _ _ _ _ _ _ (Rep.hV2 _) (Rep.hV2 _) _ _ _ fun b => Subtype.ext ?_
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [homFixedRepIso_inv_hom_apply_coe, coeffTransportMor, ihomCongrMor_hom_apply_apply,
    residualCoeffReconMorphismC_hom_coe, resIhomIso_hom_hom_apply, Rep.resMap_hom_apply,
    homFixedRepIso_hom_hom_apply_coe, homReducedCoeffMap_hom_apply_coe, homReducedCoeffStep]
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [homFixedRepIso_hom_hom_apply_coe, TateCohomology.quotInvariantsChange_hom_apply,
    Submodule.coe_inclusion, Rep.resMap_hom_apply, homFixedRepIso_inv_hom_apply_coe,
    residualCoeffReconIsoA]
  refine congrArg _ (congrArg _ (Subtype.ext ?_))
  rw [residualCoeffReconIso_inv_coe]

end ClassFieldTheory
