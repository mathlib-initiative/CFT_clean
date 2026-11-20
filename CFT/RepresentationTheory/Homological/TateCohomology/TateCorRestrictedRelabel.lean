/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.TateChangeOfGroup

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupIso

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardComplexRelabelIso

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionInstancesRestricted

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionComparison

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionTateBridgeGroupIsoRelabel


/-!
# Foundations: restricted-level relabel of the complete standard resolution

This file collects the shared plumbing needed by *both*
`TateCohomology.TateCorGroupIso` and
`TateCohomology.TateCorHomComplexRelabel`, so that neither has to import the
other (they used to form an import cycle):

* `compatiblePairSubEquiv` — the restriction of a group isomorphism `e : G₁ ≃* G₂`
  to a pulled-back subgroup `↥(H₂.comap e.toMonoidHom) ≃* ↥H₂`, together with its
  coercion simp lemma;
* the `RestrictedRelabel` section — `completeStandardComplexRestrictedRelabelIso`
  and its degreewise / augmentation covering lemmas.

These are relocated here verbatim from `TateCorGroupIso.lean`; all names and
namespaces are unchanged so downstream references resolve as before.
-/

@[expose] public section

open CategoryTheory Rep Representation

namespace TateCohomology

universe u

-- Route P (p15-finite-refactor-1): hypothesis-binders [Fintype _]->[Finite _].
-- NOTE: the file-wide `attribute [local instance] Fintype.ofFinite` is deliberately
-- confined to `section RestrictedRelabel` below (where the complete-standard-
-- resolution APIs require the enumeration at signature-elaboration time).
-- Placing it earlier would perturb the elaboration of `compatiblePairSubEquiv`
-- (which needs NO finiteness) and break its rfl coe-simp-lemma downstream in
-- ProfiniteCohomology/TateDeflationRestrictionCompat (machine-checked -1-4).
variable {k : Type u} [CommRing k] {G₁ G₂ : Type u} [Group G₁] [Group G₂]
  [Finite G₁] [Finite G₂]

omit [Finite G₁] [Finite G₂] in
/-- **Restriction of a group isomorphism to a pulled-back subgroup.**  For a group
isomorphism `e : G₁ ≃* G₂` and a subgroup `H₂ : Subgroup G₂`, `e` restricts to a
group isomorphism `↥(H₂.comap e.toMonoidHom) ≃* ↥H₂`: an element `x` of the
pullback satisfies `e x ∈ H₂`, and `e.symm` provides the inverse. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — e restricted to H₁ ≃* H₂
-- PORT (PORT_STANDARD.md rule 3 / §5): transparent wrapper — a `MulEquiv` structure literal whose
-- fields are `e` and `e.symm` composed with the subtype coercion (no content of its own); tagging
-- removes the `ours` seams of the degreewise lemmas below.
-- Verdict: dashboard/definitions/TateCohomology.compatiblePairSubEquiv.json.
@[implicit_reducible]
noncomputable def compatiblePairSubEquiv (e : G₁ ≃* G₂) (H₂ : Subgroup G₂) :
    ↥(H₂.comap e.toMonoidHom) ≃* ↥H₂ where
  toFun x := ⟨e x, Subgroup.mem_comap.mp x.property⟩
  invFun y := ⟨e.symm y, by
    rw [Subgroup.mem_comap]; simp⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_mul' x y := by ext; exact map_mul e ↑x ↑y

omit [Finite G₁] [Finite G₂] in
@[simp] lemma compatiblePairSubEquiv_coe_apply (e : G₁ ≃* G₂) (H₂ : Subgroup G₂)
    (x : ↥(H₂.comap e.toMonoidHom)) :
    ((compatiblePairSubEquiv e H₂ x : ↥H₂) : G₂) = e x := rfl

/-! ### Restricted-level relabel chain iso of the complete standard resolution

blueprint.tex `foundations:restr-complete` (Lemma 1.19); `foundations:tate-cor-res`
(Prop. 1.20).

We transport the ambient group-relabel chain iso
`completeStandardComplexRelabelIso e` (`CompleteStandardComplexRelabelIso.lean`,
direction `X_•(G₁) ≅ Res_e X_•(G₂)`) through restriction of scalars
`resFunctor H₁.subtype` to the pulled-back subgroup `H₁ := H₂.comap e.toMonoidHom`,
obtaining a `k[↥H₁]`-linear chain isomorphism between the `e'`-relabel
(`e' := compatiblePairSubEquiv e H₂ : ↥H₁ ≃* ↥H₂`) of `H₂`'s restricted complete
resolution and `H₁`'s restricted complete resolution.

The construction rests on the functor-composition identity (verified
definitionally below): as restriction functors on `Rep k`,
`resFunctor e' ⋙ resFunctor H₂.subtype = resFunctor H₁.subtype ⋙ resFunctor e`,
both being restriction along the common monoid hom `x ↦ e x : ↥H₁ →* G₂`
(`H₂.subtype ∘ e'.toMonoidHom = e.toMonoidHom ∘ H₁.subtype`).  Hence applying
`(resFunctor H₁.subtype).mapHomologicalComplex` to the ambient iso lands the two
restricted complexes directly (no `eqToIso` needed — the objects agree by `rfl`). -/

section RestrictedRelabel

-- PORT (PORT_STANDARD.md rule 1): the source made the enumeration available with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  Only one
-- `Fintype` argument is actually needed by this section — that of the section variable `G₂`, which
-- enters through `completeStandardComplexRelabelIso` / `resDualDiagCongr` — so exactly that one is
-- supplied here, in the narrow one-instance-per-section-variable form used by
-- `CFT/Cup/DiagonalBasis.lean` (not as a blanket `∀ α [Finite α], Fintype α`, which would be the
-- forbidden file-level attribute under another name).  It is declared inside
-- `section RestrictedRelabel`, so — exactly as in the source — it does not perturb the elaboration
-- of `compatiblePairSubEquiv` above (which needs no finiteness) or of its `rfl` coe-simp lemma.
-- `local` scopes the *instance attribute*, not the declaration: the constant below is global, and
-- it does occur in the elaborated statements of `..._hom_f_negSucc` and `..._inv_f_negSucc` (where
-- `Fintype.ofFinite` stood before).  It is therefore `@[implicit_reducible]` — a transparent
-- wrapper of `Fintype.ofFinite` — so those two statements stay defeq-transparent for the
-- downstream files that consume them.  Both were seam-checked (the gate does not look at them, as
-- they are unchanged here): `TateCorHomComplexRelabel` has `hidden_needs_ours = 0`;
-- `TateCorGroupIso` has 8 PRE-EXISTING hidden `ours` seams, none of which mentions this constant or
-- any `Fintype` at all (.lake/seams-downstream.json).
-- Verdict: dashboard/definitions/TateCohomology.fintypeOfFiniteG₂.json.
@[implicit_reducible]
noncomputable local instance fintypeOfFiniteG₂ : Fintype G₂ := Fintype.ofFinite G₂

variable [DecidableEq G₁] [DecidableEq G₂]

/-- **The restricted-level group-relabel chain isomorphism** of the complete
standard resolution.  For `e : G₁ ≃* G₂`, `H₂ : Subgroup G₂` with pullback
`H₁ := H₂.comap e.toMonoidHom` and restricted iso `e' := compatiblePairSubEquiv e H₂`,
the `k[↥H₁]`-linear chain isomorphism

  `(resFunctor e').mapHomologicalComplex.obj (completeStandardComplexRestricted k H₂)`
  `  ≅ completeStandardComplexRestricted k H₁`,

obtained by applying `(resFunctor H₁.subtype).mapHomologicalComplex` to the
ambient relabel iso `completeStandardComplexRelabelIso e` and taking the inverse
direction.  The `(resFunctor e')`-transport of `H₂`'s restricted complex is
*definitionally* the `(resFunctor H₁.subtype)`-transport of the
`(resFunctor e)`-transport of `X_•(G₂)`, by the functor-composition identity. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:tate-cor-res (Prop. 1.20)
-- PORT (PORT_STANDARD.md rule 3 / §5): transparent wrapper — an iso relabel, namely
-- `((resFunctor H₁.subtype).mapHomologicalComplex _).mapIso` of the known ambient iso
-- `completeStandardComplexRelabelIso e`, inverted.
-- Verdict: dashboard/definitions/TateCohomology.completeStandardComplexRestrictedRelabelIso.json.
@[implicit_reducible]
noncomputable def completeStandardComplexRestrictedRelabelIso (e : G₁ ≃* G₂)
    (H₂ : Subgroup G₂) :
    ((Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).mapHomologicalComplex
        (ComplexShape.down ℤ)).obj (completeStandardComplexRestricted (k := k) H₂)
      ≅ completeStandardComplexRestricted (k := k) (H₂.comap e.toMonoidHom) :=
  ((Rep.resFunctor (H₂.comap e.toMonoidHom).subtype).mapHomologicalComplex
    (ComplexShape.down ℤ)).mapIso (completeStandardComplexRelabelIso e) |>.symm

/-- Degreewise (non-negative part): the `n`-component of the restricted relabel
iso's forward map is the restriction of the positive-half reindexing iso
`resDiagCongr e (n+1)`. -/
@[simp] lemma completeStandardComplexRestrictedRelabelIso_hom_f_ofNat (e : G₁ ≃* G₂)
    (H₂ : Subgroup G₂) (n : ℕ) :
    (completeStandardComplexRestrictedRelabelIso (k := k) e H₂).hom.f (n : ℤ)
      = (Rep.resFunctor (H₂.comap e.toMonoidHom).subtype).map (resDiagCongr e (n + 1)).hom := by
  simp only [completeStandardComplexRestrictedRelabelIso, Iso.symm_hom,
    Functor.mapIso_inv, Functor.mapHomologicalComplex_map_f]
  rw [completeStandardComplexRelabelIso_inv_f_ofNat]
  rfl

/-- Degreewise (negative part): the `Int.negSucc n`-component of the restricted
relabel iso's forward map is the restriction of the negative-half reindexing iso
`resDualDiagCongr e n`. -/
@[simp] lemma completeStandardComplexRestrictedRelabelIso_hom_f_negSucc (e : G₁ ≃* G₂)
    (H₂ : Subgroup G₂) (n : ℕ) :
    (completeStandardComplexRestrictedRelabelIso (k := k) e H₂).hom.f (Int.negSucc n)
      = (Rep.resFunctor (H₂.comap e.toMonoidHom).subtype).map (resDualDiagCongr e n).hom := by
  simp only [completeStandardComplexRestrictedRelabelIso, Iso.symm_hom,
    Functor.mapIso_inv, Functor.mapHomologicalComplex_map_f]
  -- PORT: the trailing `rfl` of the source is redundant now that `completeStandardComplex` is
  -- `@[implicit_reducible]` (the negative half is reached without unfolding the wrapper).
  rw [completeStandardComplexRelabelIso_inv_f_negSucc]

/-- Degreewise (non-negative part) of the *reverse* restricted relabel iso. -/
@[simp] lemma completeStandardComplexRestrictedRelabelIso_inv_f_ofNat (e : G₁ ≃* G₂)
    (H₂ : Subgroup G₂) (n : ℕ) :
    (completeStandardComplexRestrictedRelabelIso (k := k) e H₂).inv.f (n : ℤ)
      = (Rep.resFunctor (H₂.comap e.toMonoidHom).subtype).map (resDiagCongr e (n + 1)).inv := by
  simp only [completeStandardComplexRestrictedRelabelIso, Iso.symm_inv,
    Functor.mapIso_hom, Functor.mapHomologicalComplex_map_f]
  rw [completeStandardComplexRelabelIso_hom_f_ofNat]
  rfl

/-- Degreewise (negative part) of the *reverse* restricted relabel iso. -/
@[simp] lemma completeStandardComplexRestrictedRelabelIso_inv_f_negSucc (e : G₁ ≃* G₂)
    (H₂ : Subgroup G₂) (n : ℕ) :
    (completeStandardComplexRestrictedRelabelIso (k := k) e H₂).inv.f (Int.negSucc n)
      = (Rep.resFunctor (H₂.comap e.toMonoidHom).subtype).map (resDualDiagCongr e n).inv := by
  simp only [completeStandardComplexRestrictedRelabelIso, Iso.symm_inv,
    Functor.mapIso_hom, Functor.mapHomologicalComplex_map_f]
  -- PORT: the trailing `rfl` of the source is redundant now that `completeStandardComplex` is
  -- `@[implicit_reducible]` (see the `hom` case above).
  rw [completeStandardComplexRelabelIso_hom_f_negSucc]

/-- **Augmentation covering square** at degree `0` for the identity augmentation.
The degree-`0` component of the reverse map of the restricted relabel iso
(i.e. `H₁`'s complex `⟶` the `e'`-transport of `H₂`'s complex, the covering lift)
carries `H₁`'s restricted augmentation onto the `e'`-transport of `H₂`'s
restricted augmentation:

  `(iso).inv.f 0 ≫ (res e').map ε_{H₂} = ε_{H₁}`.

This is the `augmentation` half of `CompleteResolution.Covers`
(`CompleteResolutionComparison.lean`) for the identity augmentation `φ = 𝟙`; it is
`resFunctor H₁.subtype` applied to the ambient augmentation covering square
`completeStandardComplexRelabelIso_hom_f_zero_comp_augmentation`, using the
functor-composition identity to identify the transported augmentations.  (A full
`CompleteResolution.Covers` term additionally needs a `CompleteResolution k ↥H₁`
structure on the `e'`-transport of `completeStandardResolutionRestricted k H₂`,
which transports freeness/contractibility along the ring iso `k[↥H₁] ≅ k[↥H₂]`
induced by `e'`; that packaging is deferred, exactly as in the ambient
`CompleteStandardComplexGroupIso.lean`.) -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:tate-cor-res (Prop. 1.20)
theorem completeStandardComplexRestrictedRelabelIso_inv_f_zero_comp_augmentation
    (e : G₁ ≃* G₂) (H₂ : Subgroup G₂) :
    (completeStandardComplexRestrictedRelabelIso (k := k) e H₂).inv.f 0
        ≫ (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map
            (completeStandardComplexRestricted.augmentation H₂)
      = completeStandardComplexRestricted.augmentation (H₂.comap e.toMonoidHom) := by
  have e1 : (completeStandardComplexRestrictedRelabelIso (k := k) e H₂).inv.f 0
        ≫ (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map
            (completeStandardComplexRestricted.augmentation H₂)
      = (Rep.resFunctor (H₂.comap e.toMonoidHom).subtype).map
          ((completeStandardComplexRelabelIso (k := k) e).hom.f 0
            ≫ (Rep.resFunctor e.toMonoidHom).map (completeStandardComplex.augmentation k G₂)) := by
    rw [Functor.map_comp]; rfl
  rw [e1, completeStandardComplexRelabelIso_hom_f_zero_comp_augmentation]
  rfl

/-- **Coaugmentation covering square** at degree `-1` for the identity
augmentation.  The degree-`(-1)` component of the reverse map of the restricted
relabel iso carries `H₁`'s restricted coaugmentation onto the `e'`-transport of
`H₂`'s restricted coaugmentation:

  `μ_{H₁} ≫ (iso).inv.f (-1) = (res e').map μ_{H₂}`.

This is the `coaugmentation` half of `CompleteResolution.Covers` for the identity
augmentation; it is `resFunctor H₁.subtype` applied to the ambient coaugmentation
covering square
`completeStandardComplexRelabelIso_coaugmentation_comp_hom_f_negOne`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:tate-cor-res (Prop. 1.20)
theorem completeStandardComplexRestrictedRelabelIso_coaugmentation_comp_inv_f_negOne
    (e : G₁ ≃* G₂) (H₂ : Subgroup G₂) :
    completeStandardComplexRestricted.coaugmentation (H₂.comap e.toMonoidHom)
        ≫ (completeStandardComplexRestrictedRelabelIso (k := k) e H₂).inv.f (-1)
      = (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map
          (completeStandardComplexRestricted.coaugmentation H₂) := by
  have e1 : completeStandardComplexRestricted.coaugmentation (H₂.comap e.toMonoidHom)
        ≫ (completeStandardComplexRestrictedRelabelIso (k := k) e H₂).inv.f (-1)
      = (Rep.resFunctor (H₂.comap e.toMonoidHom).subtype).map
          (completeStandardComplex.coaugmentation k G₁
            ≫ (completeStandardComplexRelabelIso (k := k) e).hom.f (-1)) := by
    rw [Functor.map_comp]; rfl
  rw [e1, completeStandardComplexRelabelIso_coaugmentation_comp_hom_f_negOne]
  rfl

end RestrictedRelabel
end TateCohomology
