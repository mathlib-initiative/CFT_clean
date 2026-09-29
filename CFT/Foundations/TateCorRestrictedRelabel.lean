/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.TateChangeOfGroup
import CFT.Foundations.TateGroupIso
import CFT.Foundations.CompleteStandardComplexRelabelIso
import CFT.Foundations.CompleteResolutionInstancesRestricted
import CFT.Foundations.CompleteResolutionComparison
import CFT.Foundations.CompleteResolutionTateBridgeGroupIsoRelabel

/-!
# Foundations: restricted-level relabel of the complete standard resolution

This file collects the shared plumbing needed by *both*
`CFT.Foundations.TateCorGroupIso` and
`CFT.Foundations.TateCorHomComplexRelabel`, so that neither has to import the
other (they used to form an import cycle):

* `compatiblePairSubEquiv` — the restriction of a group isomorphism `e : G₁ ≃* G₂`
  to a pulled-back subgroup `↥(H₂.comap e.toMonoidHom) ≃* ↥H₂`, together with its
  coercion simp lemma;
* the `RestrictedRelabel` section — `completeStandardComplexRestrictedRelabelIso`
  and its degreewise / augmentation covering lemmas.

These are relocated here verbatim from `TateCorGroupIso.lean`; all names and
namespaces are unchanged so downstream references resolve as before.
-/

open CategoryTheory Rep Representation

namespace CFT.Foundations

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
noncomputable def compatiblePairSubEquiv (e : G₁ ≃* G₂) (H₂ : Subgroup G₂) :
    ↥(H₂.comap e.toMonoidHom) ≃* ↥H₂ where
  toFun x := ⟨e x, Subgroup.mem_comap.mp x.2⟩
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

-- The complete-standard-resolution APIs used in this section need `Fintype` on `G₁`/`G₂`
-- (already at signature-elaboration time).  The source module got it from a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids (rule 1);
-- pin the same canonical instance term as a named local instance, confined to this section
-- exactly as the note above requires.
noncomputable local instance instFintypeOfFiniteTateCorRestrictedRelabel {α : Type*}
    [Finite α] : Fintype α := Fintype.ofFinite α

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
noncomputable def completeStandardComplexRestrictedRelabelIso (e : G₁ ≃* G₂)
    (H₂ : Subgroup G₂) :
    ((Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).mapHomologicalComplex
        (ComplexShape.down ℤ)).obj (completeStandardComplexRestricted (k := k) H₂)
      ≅ completeStandardComplexRestricted (k := k) (H₂.comap e.toMonoidHom) :=
  ((Rep.resFunctor (H₂.comap e.toMonoidHom).subtype).mapHomologicalComplex
    (ComplexShape.down ℤ)).mapIso (completeStandardComplexRelabelIso e) |>.symm

/- Degreewise (non-negative part): the `n`-component of the restricted relabel
iso's forward map is the restriction of the positive-half reindexing iso
`resDiagCongr e (n+1)`. -/
/- Declared seam (PORT_STANDARD.md §3 rule 2; annotated in `dashboard/annotations.json`,
`cause: construction`; per-definition verdicts under `dashboard/definitions/`).  The flag must
sit above the docstring (TechDebt Part I §9 trap 1) and `dashboard/tools/seamcheck.py` only
looks three lines up, so the original docstring prose is kept verbatim in the block comment
above it. -/
set_option backward.isDefEq.respectTransparency false in
/-- Degreewise (non-negative part) of the forward relabel iso; the displayed identity and
its prose are in the block comment above. -/
@[simp] lemma completeStandardComplexRestrictedRelabelIso_hom_f_ofNat (e : G₁ ≃* G₂)
    (H₂ : Subgroup G₂) (n : ℕ) :
    (completeStandardComplexRestrictedRelabelIso (k := k) e H₂).hom.f (n : ℤ)
      = (Rep.resFunctor (H₂.comap e.toMonoidHom).subtype).map (resDiagCongr e (n + 1)).hom := by
  simp only [completeStandardComplexRestrictedRelabelIso, Iso.symm_hom,
    Functor.mapIso_inv, Functor.mapHomologicalComplex_map_f]
  rw [completeStandardComplexRelabelIso_inv_f_ofNat]

/- Degreewise (negative part): the `Int.negSucc n`-component of the restricted
relabel iso's forward map is the restriction of the negative-half reindexing iso
`resDualDiagCongr e n`. -/
/- Declared seam (PORT_STANDARD.md §3 rule 2; annotated in `dashboard/annotations.json`,
`cause: construction`; per-definition verdicts under `dashboard/definitions/`).  The flag must
sit above the docstring (TechDebt Part I §9 trap 1) and `dashboard/tools/seamcheck.py` only
looks three lines up, so the original docstring prose is kept verbatim in the block comment
above it. -/
set_option backward.isDefEq.respectTransparency false in
/-- Degreewise (negative part) of the forward relabel iso; the displayed identity and
its prose are in the block comment above. -/
@[simp] lemma completeStandardComplexRestrictedRelabelIso_hom_f_negSucc (e : G₁ ≃* G₂)
    (H₂ : Subgroup G₂) (n : ℕ) :
    (completeStandardComplexRestrictedRelabelIso (k := k) e H₂).hom.f (Int.negSucc n)
      = (Rep.resFunctor (H₂.comap e.toMonoidHom).subtype).map (resDualDiagCongr e n).hom := by
  simp only [completeStandardComplexRestrictedRelabelIso, Iso.symm_hom,
    Functor.mapIso_inv, Functor.mapHomologicalComplex_map_f]
  rw [completeStandardComplexRelabelIso_inv_f_negSucc]

set_option backward.isDefEq.respectTransparency false in
/-- Degreewise (non-negative part) of the *reverse* restricted relabel iso. -/
@[simp] lemma completeStandardComplexRestrictedRelabelIso_inv_f_ofNat (e : G₁ ≃* G₂)
    (H₂ : Subgroup G₂) (n : ℕ) :
    (completeStandardComplexRestrictedRelabelIso (k := k) e H₂).inv.f (n : ℤ)
      = (Rep.resFunctor (H₂.comap e.toMonoidHom).subtype).map (resDiagCongr e (n + 1)).inv := by
  simp only [completeStandardComplexRestrictedRelabelIso, Iso.symm_inv,
    Functor.mapIso_hom, Functor.mapHomologicalComplex_map_f]
  rw [completeStandardComplexRelabelIso_hom_f_ofNat]

set_option backward.isDefEq.respectTransparency false in
/-- Degreewise (negative part) of the *reverse* restricted relabel iso. -/
@[simp] lemma completeStandardComplexRestrictedRelabelIso_inv_f_negSucc (e : G₁ ≃* G₂)
    (H₂ : Subgroup G₂) (n : ℕ) :
    (completeStandardComplexRestrictedRelabelIso (k := k) e H₂).inv.f (Int.negSucc n)
      = (Rep.resFunctor (H₂.comap e.toMonoidHom).subtype).map (resDualDiagCongr e n).inv := by
  simp only [completeStandardComplexRestrictedRelabelIso, Iso.symm_inv,
    Functor.mapIso_hom, Functor.mapHomologicalComplex_map_f]
  rw [completeStandardComplexRelabelIso_hom_f_negSucc]

/- **Augmentation covering square** at degree `0` for the identity augmentation.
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
/- Declared seam (PORT_STANDARD.md §3 rule 2; annotated in `dashboard/annotations.json`,
`cause: construction`; per-definition verdicts under `dashboard/definitions/`).  The flag must
sit above the docstring (TechDebt Part I §9 trap 1) and `dashboard/tools/seamcheck.py` only
looks three lines up, so the original docstring prose is kept verbatim in the block comment
above it. -/
set_option backward.isDefEq.respectTransparency false in
/-- **Augmentation covering square** at degree `0`; statement and prose in the block above. -/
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

/- **Coaugmentation covering square** at degree `-1` for the identity
augmentation.  The degree-`(-1)` component of the reverse map of the restricted
relabel iso carries `H₁`'s restricted coaugmentation onto the `e'`-transport of
`H₂`'s restricted coaugmentation:

  `μ_{H₁} ≫ (iso).inv.f (-1) = (res e').map μ_{H₂}`.

This is the `coaugmentation` half of `CompleteResolution.Covers` for the identity
augmentation; it is `resFunctor H₁.subtype` applied to the ambient coaugmentation
covering square
`completeStandardComplexRelabelIso_coaugmentation_comp_hom_f_negOne`. -/
/- Declared seam (PORT_STANDARD.md §3 rule 2; annotated in `dashboard/annotations.json`,
`cause: construction`; per-definition verdicts under `dashboard/definitions/`).  The flag must
sit above the docstring (TechDebt Part I §9 trap 1) and `dashboard/tools/seamcheck.py` only
looks three lines up, so the original docstring prose is kept verbatim in the block comment
above it. -/
set_option backward.isDefEq.respectTransparency false in
/-- **Coaugmentation covering square** at degree `-1`; prose in the block above. -/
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
end CFT.Foundations

-- Port note (task port-foundations-p15-payload, PORT_STANDARD.md §3 rules 2-3): transparency
-- tags for the two transparent wrapper definitions above (`compatiblePairSubEquiv` is a
-- `MulEquiv` structure literal whose components are `e`/`e.symm` on the pullback,
-- `completeStandardComplexRestrictedRelabelIso` is `mapIso`-transport of the ambient relabel
-- iso).  Written as separate `attribute` commands so the declaration signatures stay
-- byte-identical to `port-source` (rule 5, `sigdiff`).
attribute [implicit_reducible] CFT.Foundations.compatiblePairSubEquiv
attribute [implicit_reducible] CFT.Foundations.completeStandardComplexRestrictedRelabelIso
