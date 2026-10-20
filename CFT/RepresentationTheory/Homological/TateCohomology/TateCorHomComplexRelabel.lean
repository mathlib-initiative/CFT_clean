/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionTateBridgeGroupIsoRelabel

public import CFT.RepresentationTheory.Homological.TateCohomology.TateCorRestrictedRelabel


/-!
# Foundations: restricted-level group-relabel of the complete-standard Hom complex

For a group isomorphism `e : G₁ ≃* G₂`, a subgroup `H₂ : Subgroup G₂` with
pullback `H₁ := H₂.comap e.toMonoidHom`, restricted iso
`e' := compatiblePairSubEquiv e H₂ : ↥H₁ ≃* ↥H₂`, and a coefficient module
`B : Rep k ↥H₂`, the contravariant `Hom_{↥H₂}(-, B)` complex over the *restricted*
complete standard resolution of `H₂` is isomorphic, degreewise, to
`Hom_{↥H₁}(-, Rep.res e'.toMonoidHom B)` over the restricted complete standard
resolution of `H₁`.

This is the restricted-level mirror of `relabelStandardHomComplexIso`
(`CompleteResolutionTateBridgeGroupIsoRelabel.lean`), built via the same abstract
engine `homRelabelEquiv`, but with the degreewise resolution-relabel components
taken from `completeStandardComplexRestrictedRelabelIso e H₂`
(`TateCorRestrictedRelabel.lean`) instead of `relabelCompleteStandardComplex e`.

Prerequisite of `profinite-cohom-18-5-2-1-2-2-1-2-1-1-2`: this provides the LEFT
vertical relabel map on the homology of the RESTRICTED-resolution Hom complex.
-/

@[expose] public section

open CategoryTheory Rep

namespace TateCohomology

universe u

variable {k : Type u} [CommRing k] {G₁ G₂ : Type u} [Group G₁] [Group G₂]
  [Finite G₁] [Finite G₂] [DecidableEq G₁] [DecidableEq G₂]

/-- **The restricted complete-standard differential of the Hom complex, evaluated
on an element.**  Mirror of `completeStandardHomComplex_d_apply` for the restricted
resolution: for `f : (completeStandardComplexRestricted H).X i ⟶ B` the Hom
differential of the contravariant `Hom_{↥H}(-, B)` complex over
`completeStandardResolutionRestricted (k := k) H` sends `f` to the precomposition
`(completeStandardComplexRestricted H).d j i ≫ f`.
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — restricted Hom-complex diff eval -/
lemma completeStandardHomComplexRestricted_d_apply {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) (B : Rep k ↥H) (i j : ℤ)
    (f : (completeStandardComplexRestricted H).X i ⟶ B) :
    (ModuleCat.Hom.hom (((((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex _).obj
        ((completeStandardResolutionRestricted (k := k) H).complex.op)).d i j)) f
      = (completeStandardComplexRestricted H).d j i ≫ f := by
  change (ModuleCat.Hom.hom (((linearYoneda k (Rep k ↥H)).obj B).map
      ((completeStandardResolutionRestricted (k := k) H).complex.op.d i j))) f = _
  rw [HomologicalComplex.op_d]
  rfl

/-- **The degreewise restricted resolution relabel iso**, extracted from the
chain-level `completeStandardComplexRestrictedRelabelIso e H₂` by evaluation at
degree `i`.  This is the uniform component
`res_{e'}((completeStandardComplexRestricted (k := k) H₂).X i)
  ≅ (completeStandardComplexRestricted H₁).X i` underlying every degree of the
restricted Hom-complex relabel.
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:tate-cor-res (Prop. 1.20) -/
noncomputable def restrRelabelResX (e : G₁ ≃* G₂) (H₂ : Subgroup G₂) (i : ℤ) :
    Rep.res (compatiblePairSubEquiv e H₂).toMonoidHom
        ((completeStandardComplexRestricted (k := k) H₂).X i)
      ≅ (completeStandardComplexRestricted (k := k) (H₂.comap e.toMonoidHom)).X i :=
  (HomologicalComplex.eval (Rep k ↥(H₂.comap e.toMonoidHom)) (ComplexShape.down ℤ) i).mapIso
    (completeStandardComplexRestrictedRelabelIso (k := k) e H₂)

/-- **Degreewise group-relabel component isomorphism of the restricted
complete-standard Hom complex.**  For `e : G₁ ≃* G₂`, `H₂ : Subgroup G₂`, a
coefficient `B : Rep k ↥H₂`, and `i : ℤ`, the identification

  `Hom_{↥H₂}((completeStandardComplexRestricted (k := k) H₂).X i, B)`
  `  ≅ Hom_{↥H₁}((completeStandardComplexRestricted H₁).X i, Rep.res e'.toMonoidHom B)`,

built intrinsically from `restrRelabelResX` via `homRelabelEquiv e'`.
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — restricted relabel component -/
noncomputable def restrRelabelHomComplexXIso (e : G₁ ≃* G₂) (H₂ : Subgroup G₂)
    (B : Rep k ↥H₂) (i : ℤ) :
    ((((linearYoneda k (Rep k ↥H₂)).obj B).mapHomologicalComplex _).obj
        ((completeStandardResolutionRestricted (k := k) H₂).complex.op)).X i
      ≅
    ((((linearYoneda k (Rep k ↥(H₂.comap e.toMonoidHom))).obj
          (Rep.res (compatiblePairSubEquiv e H₂).toMonoidHom B)).mapHomologicalComplex _).obj
        ((completeStandardResolutionRestricted (k := k)
          (H₂.comap e.toMonoidHom)).complex.op)).X i :=
  letI : Fintype ↥H₂ := Fintype.ofFinite _
  letI : Fintype ↥(H₂.comap e.toMonoidHom) := Fintype.ofFinite _
  (homRelabelEquiv (compatiblePairSubEquiv e H₂) (restrRelabelResX e H₂ i) B).toModuleIso

/-- **The restricted resolution relabel component, forward map.**  The forward map of
`restrRelabelResX e H₂ i` is the degree-`i` component of the chain-level relabel iso
`completeStandardComplexRestrictedRelabelIso e H₂`; this is the interface consumers use
instead of unfolding `restrRelabelResX`.
-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
lemma restrRelabelResX_hom (e : G₁ ≃* G₂) (H₂ : Subgroup G₂) (i : ℤ) :
    (restrRelabelResX (k := k) e H₂ i).hom
      = (completeStandardComplexRestrictedRelabelIso (k := k) e H₂).hom.f i := rfl

/-- **The restricted resolution relabel component, inverse map.**  The inverse of
`restrRelabelResX e H₂ i` is the degree-`i` component of the inverse of the chain-level
relabel iso `completeStandardComplexRestrictedRelabelIso e H₂`.
-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
lemma restrRelabelResX_inv (e : G₁ ≃* G₂) (H₂ : Subgroup G₂) (i : ℤ) :
    (restrRelabelResX (k := k) e H₂ i).inv
      = (completeStandardComplexRestrictedRelabelIso (k := k) e H₂).inv.f i := rfl

/-- **Restricted-end augmentation covering square, on the degreewise forward component.**
The degree-`0` forward component of `restrRelabelResX e H₂` intertwines the two restricted
augmentations: the `.hom`-direction restatement of
`completeStandardComplexRestrictedRelabelIso_inv_f_zero_comp_augmentation`.
-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
lemma restrRelabelResX_hom_zero_comp_augmentation (e : G₁ ≃* G₂) (H₂ : Subgroup G₂) :
    (restrRelabelResX (k := k) e H₂ 0).hom
        ≫ completeStandardComplexRestricted.augmentation (H₂.comap e.toMonoidHom)
      = (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map
          (completeStandardComplexRestricted.augmentation H₂) := by
  have L := completeStandardComplexRestrictedRelabelIso_inv_f_zero_comp_augmentation (k := k) e H₂
  rw [← restrRelabelResX_inv] at L
  exact ((Iso.inv_comp_eq _).mp L).symm

/-- **Restricted-end coaugmentation covering square, on the degreewise forward component.**
The degree-`-1` forward component of `restrRelabelResX e H₂` intertwines the two restricted
coaugmentations: the `.hom`-direction restatement of
`completeStandardComplexRestrictedRelabelIso_coaugmentation_comp_inv_f_negOne`.
-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
lemma coaugmentation_comp_restrRelabelResX_hom_negOne (e : G₁ ≃* G₂) (H₂ : Subgroup G₂) :
    (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map
          (completeStandardComplexRestricted.coaugmentation H₂)
        ≫ (restrRelabelResX (k := k) e H₂ (-1)).hom
      = completeStandardComplexRestricted.coaugmentation (H₂.comap e.toMonoidHom) := by
  have L := completeStandardComplexRestrictedRelabelIso_coaugmentation_comp_inv_f_negOne
    (k := k) e H₂
  rw [← restrRelabelResX_inv] at L
  exact ((Iso.comp_inv_eq _).mp L).symm

/-- **The restricted Hom-complex relabel component, evaluated on an element.**  The
degree-`i` component `restrRelabelHomComplexXIso e H₂ B i` sends `f` to
`(restrRelabelResX e H₂ i).inv ≫ (resFunctor e').map f` (the `homRelabelEquiv` engine);
consumers rewrite with this instead of unfolding `restrRelabelHomComplexXIso`.
-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
lemma restrRelabelHomComplexXIso_hom_apply (e : G₁ ≃* G₂) (H₂ : Subgroup G₂)
    (B : Rep k ↥H₂) (i : ℤ) (f : (completeStandardComplexRestricted (k := k) H₂).X i ⟶ B) :
    ModuleCat.Hom.hom (restrRelabelHomComplexXIso e H₂ B i).hom f
      = (restrRelabelResX e H₂ i).inv
        ≫ (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map f := rfl

/-- **Uniform differential-commutation square** for the restricted Hom-complex
relabel.  For any degrees `i j : ℤ`, the degreewise relabel component isos
intertwine the Hom differentials of the restricted `Hom_{↥H₂}(-, B)` complex (over
`↥H₂`) and the restricted `Hom_{↥H₁}(-, Rep.res e'.toMonoidHom B)` complex (over
`↥H₁`).  The proof reduces to the chain-map commutation of
`completeStandardComplexRestrictedRelabelIso e H₂`, exactly mirroring
`relabelStandardHomComplexXIso_comm`.
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — uniform restricted relabel commutation -/
theorem restrRelabelHomComplexXIso_comm (e : G₁ ≃* G₂) (H₂ : Subgroup G₂)
    (B : Rep k ↥H₂) (i j : ℤ) :
    (restrRelabelHomComplexXIso e H₂ B i).hom
        ≫ ((((linearYoneda k (Rep k ↥(H₂.comap e.toMonoidHom))).obj
              (Rep.res (compatiblePairSubEquiv e H₂).toMonoidHom B)).mapHomologicalComplex _).obj
            ((completeStandardResolutionRestricted (k := k)
              (H₂.comap e.toMonoidHom)).complex.op)).d i j
      = ((((linearYoneda k (Rep k ↥H₂)).obj B).mapHomologicalComplex _).obj
            ((completeStandardResolutionRestricted (k := k) H₂).complex.op)).d i j
        ≫ (restrRelabelHomComplexXIso e H₂ B j).hom := by
  have h : (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map
        ((completeStandardComplexRestricted (k := k) H₂).d j i) ≫ (restrRelabelResX e H₂ i).hom
      = (restrRelabelResX e H₂ j).hom
        ≫ (completeStandardComplexRestricted (k := k) (H₂.comap e.toMonoidHom)).d j i := by
    have hc := (completeStandardComplexRestrictedRelabelIso (k := k) e H₂).hom.comm j i
    rw [Functor.mapHomologicalComplex_obj_d] at hc
    rw [restrRelabelResX_hom, restrRelabelResX_hom]
    exact hc.symm
  have key : (completeStandardComplexRestricted (k := k) (H₂.comap e.toMonoidHom)).d j i
        ≫ (restrRelabelResX e H₂ i).inv
      = (restrRelabelResX e H₂ j).inv
        ≫ (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map
          ((completeStandardComplexRestricted (k := k) H₂).d j i) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact h.symm
  refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    restrRelabelHomComplexXIso_hom_apply e H₂ B i f,
    completeStandardHomComplexRestricted_d_apply H₂ B i j f,
    restrRelabelHomComplexXIso_hom_apply e H₂ B j _,
    completeStandardHomComplexRestricted_d_apply (H₂.comap e.toMonoidHom) _ i j _,
    Functor.map_comp (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom)
      ((completeStandardComplexRestricted (k := k) H₂).d j i) f,
    ← Category.assoc, key, Category.assoc]

/-- **Restricted-level group-relabel isomorphism of the complete-standard Hom
complex** (mirror of `relabelStandardHomComplexIso`).  For `e : G₁ ≃* G₂`,
`H₂ : Subgroup G₂` with pullback `H₁ := H₂.comap e.toMonoidHom`, restricted iso
`e' := compatiblePairSubEquiv e H₂`, and `B : Rep k ↥H₂`, the contravariant
`Hom_{↥H₂}(-, B)` complex over the restricted complete standard resolution of `H₂`
is isomorphic, as a `ℤ`-graded chain complex, to the analogous complex for
`Rep.res e'.toMonoidHom B` over `↥H₁`.  Assembled degreewise from
`restrRelabelHomComplexXIso` with the uniform differential-commutation square
`restrRelabelHomComplexXIso_comm`.
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:tate-cor-res (Prop. 1.20) -/
noncomputable def relabelStandardHomComplexRestrictedIso (e : G₁ ≃* G₂) (H₂ : Subgroup G₂)
    (B : Rep k ↥H₂) :
    (((linearYoneda k (Rep k ↥H₂)).obj B).mapHomologicalComplex _).obj
        ((completeStandardResolutionRestricted (k := k) H₂).complex.op)
      ≅
    (((linearYoneda k (Rep k ↥(H₂.comap e.toMonoidHom))).obj
          (Rep.res (compatiblePairSubEquiv e H₂).toMonoidHom B)).mapHomologicalComplex _).obj
        ((completeStandardResolutionRestricted (k := k) (H₂.comap e.toMonoidHom)).complex.op) :=
  HomologicalComplex.Hom.isoOfComponents (restrRelabelHomComplexXIso e H₂ B)
    (fun i j _ => restrRelabelHomComplexXIso_comm e H₂ B i j)

/-- **The relabel-transported comparison lift.**  Given a comparison lift
`g : X_•(↥H₂) ⟶ Res^{G₂}_{H₂} X_•(G₂)` (standard ⟶ restricted complete resolution
of `↥H₂`), its `e'`-transport to a lift over `↥H₁`: conjugate the
`(resFunctor e')`-transport of `g` by the two resolution-level relabel isos
`relabelCompleteStandardComplex e'` (standard) and
`completeStandardComplexRestrictedRelabelIso e H₂` (restricted).
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:tate-cor-res (Prop. 1.20) -/
noncomputable def relabelTransportLift (e : G₁ ≃* G₂) (H₂ : Subgroup G₂)
    [Finite ↥H₂] [Finite ↥(H₂.comap e.toMonoidHom)]
    [DecidableEq ↥H₂] [DecidableEq ↥(H₂.comap e.toMonoidHom)]
    (g : (completeStandardResolution k ↥H₂).complex ⟶
      (completeStandardResolutionRestricted (k := k) H₂).complex) :
    (completeStandardResolution k ↥(H₂.comap e.toMonoidHom)).complex ⟶
      (completeStandardResolutionRestricted (k := k) (H₂.comap e.toMonoidHom)).complex :=
  (relabelCompleteStandardComplex (compatiblePairSubEquiv e H₂)).inv
    ≫ ((Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).mapHomologicalComplex
        (ComplexShape.down ℤ)).map g
    ≫ (completeStandardComplexRestrictedRelabelIso (k := k) e H₂).hom

attribute [local instance] Fintype.ofFinite in
/-- **The standard resolution relabel component, inverse map.**  The inverse of
`relabelResX e' i` is the degree-`i` component of the forward map of
`completeStandardComplexRelabelIso e'` (which is `(relabelCompleteStandardComplex e').symm`).
-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
lemma relabelResX_inv_eq_completeStandardComplexRelabelIso_hom_f {H₁ H₂ : Type u} [Group H₁]
    [Group H₂] [Finite H₁] [Finite H₂] [DecidableEq H₁] [DecidableEq H₂] (e : H₁ ≃* H₂) (i : ℤ) :
    (relabelResX (k := k) e i).inv = (completeStandardComplexRelabelIso (k := k) e).hom.f i := rfl

attribute [local instance] Fintype.ofFinite in
/-- **Standard-end augmentation covering square, on the degreewise inverse component.**
The degree-`0` inverse component of `relabelResX e` intertwines the two standard
augmentations: `completeStandardComplexRelabelIso_hom_f_zero_comp_augmentation` restated on
`relabelResX`.
-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
lemma relabelResX_inv_zero_comp_augmentation {H₁ H₂ : Type u} [Group H₁] [Group H₂]
    [Finite H₁] [Finite H₂] [DecidableEq H₁] [DecidableEq H₂] (e : H₁ ≃* H₂) :
    (relabelResX (k := k) e 0).inv
        ≫ (Rep.resFunctor e.toMonoidHom).map (completeStandardComplex.augmentation k H₂)
      = completeStandardComplex.augmentation k H₁ := by
  rw [relabelResX_inv_eq_completeStandardComplexRelabelIso_hom_f]
  exact completeStandardComplexRelabelIso_hom_f_zero_comp_augmentation (k := k) e

attribute [local instance] Fintype.ofFinite in
/-- **Standard-end coaugmentation covering square, on the degreewise inverse component.**
The degree-`-1` inverse component of `relabelResX e` intertwines the two standard
coaugmentations: `completeStandardComplexRelabelIso_coaugmentation_comp_hom_f_negOne`
restated on `relabelResX`.
-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
lemma coaugmentation_comp_relabelResX_inv_negOne {H₁ H₂ : Type u} [Group H₁] [Group H₂]
    [Finite H₁] [Finite H₂] [DecidableEq H₁] [DecidableEq H₂] (e : H₁ ≃* H₂) :
    completeStandardComplex.coaugmentation k H₁ ≫ (relabelResX (k := k) e (-1)).inv
      = (Rep.resFunctor e.toMonoidHom).map (completeStandardComplex.coaugmentation k H₂) := by
  rw [relabelResX_inv_eq_completeStandardComplexRelabelIso_hom_f]
  exact completeStandardComplexRelabelIso_coaugmentation_comp_hom_f_negOne (k := k) e

/-- **Degreewise components of the relabel-transported lift.**  In degree `i`, the
transported lift `relabelTransportLift e H₂ g` is the conjugate
`(relabelResX e' i).inv ≫ (resFunctor e').map (g.f i) ≫ (restrRelabelResX e H₂ i).hom`
of the `e'`-transport of `g.f i` by the two degreewise resolution relabel isos.
-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
lemma relabelTransportLift_f (e : G₁ ≃* G₂) (H₂ : Subgroup G₂)
    [Finite ↥H₂] [Finite ↥(H₂.comap e.toMonoidHom)]
    [DecidableEq ↥H₂] [DecidableEq ↥(H₂.comap e.toMonoidHom)]
    (g : (completeStandardResolution k ↥H₂).complex ⟶
      (completeStandardResolutionRestricted (k := k) H₂).complex) (i : ℤ) :
    (relabelTransportLift e H₂ g).f i
      = (relabelResX (compatiblePairSubEquiv e H₂) i).inv
        ≫ (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map (g.f i)
        ≫ (restrRelabelResX e H₂ i).hom := rfl

/-- **The transported lift covers the identity augmentation.**  Obligation split
to child `profinite-cohom-18-5-2-1-2-2-1-2-1-1-2-4`.  Route: `Covers` is a pair of
seam squares at degrees `0` and `-1`; on each the transported lift factors through
the resolution-relabel covering squares
`completeStandardComplexRestrictedRelabelIso_inv_f_zero_comp_augmentation` /
`..._coaugmentation_comp_inv_f_negOne` (restricted end) and their standard
analogues in `CompleteStandardComplexRelabelIso.lean`, with the given `hg` for `g`.
-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
theorem relabelTransportLift_covers (e : G₁ ≃* G₂) (H₂ : Subgroup G₂)
    [Finite ↥H₂] [Finite ↥(H₂.comap e.toMonoidHom)]
    [DecidableEq ↥H₂] [DecidableEq ↥(H₂.comap e.toMonoidHom)]
    (g : (completeStandardResolution k ↥H₂).complex ⟶
      (completeStandardResolutionRestricted (k := k) H₂).complex)
    (hg : (completeStandardResolution k ↥H₂).Covers
      (completeStandardResolutionRestricted (k := k) H₂)
      (𝟙 (Rep.trivial k ↥H₂ k)) g) :
    (completeStandardResolution k ↥(H₂.comap e.toMonoidHom)).Covers
      (completeStandardResolutionRestricted (k := k) (H₂.comap e.toMonoidHom))
      (𝟙 (Rep.trivial k ↥(H₂.comap e.toMonoidHom) k))
      (relabelTransportLift e H₂ g) := by
  -- Three questions (PORT_STANDARD §3 rule 7).  Length: ~27 tactic lines, kept only because of
  -- the spelling gap below.  Extraction: done — the four `g`-independent covering squares of
  -- the degreewise relabel isos are the lemmas `relabelResX_inv_zero_comp_augmentation`,
  -- `coaugmentation_comp_relabelResX_inv_negOne`, `restrRelabelResX_hom_zero_comp_augmentation`,
  -- `coaugmentation_comp_restrRelabelResX_hom_negOne`.  Strategy: not circular; what remains is
  -- the `resFunctor e'`-image of `hg` and one composite per seam square.  `g.f i` is typed on
  -- `(completeStandardResolution…).complex.X i` while the covering lemmas are on
  -- `(completeStandardComplex…).X i`, so `rw [← Functor.map_comp …, hg0]` and
  -- `rw [← Category.assoc …]` fail to find the pattern even with explicit arguments (kabstract
  -- does not unify the two object spellings); the composites are therefore built as terms.
  -- The minimised seamcheck residue of this theorem is convention-only (no `CFT.*` constant).
  have hg0 : g.f 0 ≫ completeStandardComplexRestricted.augmentation H₂
      = completeStandardComplex.augmentation k ↥H₂ := by
    simpa [completeStandardResolutionRestricted, completeStandardResolution] using hg.1
  have hgN1 : completeStandardComplex.coaugmentation k ↥H₂ ≫ g.f (-1)
      = completeStandardComplexRestricted.coaugmentation H₂ := by
    simpa [completeStandardResolutionRestricted, completeStandardResolution] using hg.2
  -- Writing `F := Rep.resFunctor e'.toMonoidHom`, the `F`-images of the covering squares of `g`.
  have hgAugRes :=
    ((Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map_comp _ _).symm.trans
      (congrArg (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map hg0)
  have hgCoaugRes :=
    ((Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map_comp _ _).symm.trans
      (congrArg (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map hgN1)
  refine ⟨?_, ?_⟩
  · -- augmentation seam
    rw [relabelTransportLift_f, Category.comp_id, Category.assoc, Category.assoc]
    exact (congrArg (fun t => (relabelResX (k := k) (compatiblePairSubEquiv e H₂) 0).inv
        ≫ (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map (g.f 0) ≫ t)
        (restrRelabelResX_hom_zero_comp_augmentation e H₂)).trans
      ((congrArg (fun t => (relabelResX (k := k) (compatiblePairSubEquiv e H₂) 0).inv ≫ t)
        hgAugRes).trans (relabelResX_inv_zero_comp_augmentation _))
  · -- coaugmentation seam
    rw [relabelTransportLift_f, Category.id_comp, ← Category.assoc, ← Category.assoc]
    exact (congrArg (fun t => (t ≫ (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map
        (g.f (-1))) ≫ (restrRelabelResX (k := k) e H₂ (-1)).hom)
        (coaugmentation_comp_relabelResX_inv_negOne _)).trans
      ((congrArg (fun t => t ≫ (restrRelabelResX (k := k) e H₂ (-1)).hom) hgCoaugRes).trans
        (coaugmentation_comp_restrRelabelResX_hom_negOne e H₂))

/-- **The `Hom(-, B)` image of a chain map, evaluated on an element.**  For a chain map
`φ : K ⟶ L` of `ℤ`-graded complexes of `Rep k H`, the degree-`i` component of
`Hom_H(φ, B)` sends `f : L.X i ⟶ B` to the precomposition `φ.f i ≫ f`.
-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
lemma linearYonedaHomComplexMap_f_apply {H : Type u} [Group H]
    {K L : ChainComplex (Rep k H) ℤ} (φ : K ⟶ L) (B : Rep k H) (i : ℤ) (f : L.X i ⟶ B) :
    ModuleCat.Hom.hom (((((linearYoneda k (Rep k H)).obj B).mapHomologicalComplex
        (ComplexShape.down ℤ).symm).map
          ((HomologicalComplex.opFunctor (Rep k H) (ComplexShape.down ℤ)).map φ.op)).f i) f
      = φ.f i ≫ f := rfl

/-- **Degreewise components of the restricted Hom-complex relabel iso.**
-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
lemma relabelStandardHomComplexRestrictedIso_hom_f (e : G₁ ≃* G₂) (H₂ : Subgroup G₂)
    (B : Rep k ↥H₂) (i : ℤ) :
    (relabelStandardHomComplexRestrictedIso e H₂ B).hom.f i
      = (restrRelabelHomComplexXIso e H₂ B i).hom := rfl

/-- **Degreewise components of the standard Hom-complex relabel iso** (the mirror
`relabelStandardHomComplexIso`), in the uniform spelling `relabelStandardHomComplexXIso`.
-- blueprint.tex foundations:tate-def (Def. 1.11) -/
lemma relabelStandardHomComplexIso_hom_f {H₁ H₂ : Type u} [Group H₁] [Group H₂] [Finite H₁]
    [Finite H₂] [DecidableEq H₁] [DecidableEq H₂] (e : H₁ ≃* H₂) (B : Rep k H₂) (i : ℤ) :
    (relabelStandardHomComplexIso e B).hom.f i = (relabelStandardHomComplexXIso e B i).hom := rfl

/-- **The standard Hom-complex relabel component, evaluated on an element.**  The
degree-`i` component of `relabelStandardHomComplexIso e B` sends `f` to
`(relabelResX e i).inv ≫ (resFunctor e).map f`.
-- blueprint.tex foundations:tate-def (Def. 1.11) -/
lemma relabelStandardHomComplexIso_hom_f_apply {H₁ H₂ : Type u} [Group H₁] [Group H₂]
    [Finite H₁] [Finite H₂] [DecidableEq H₁] [DecidableEq H₂] (e : H₁ ≃* H₂) (B : Rep k H₂)
    (i : ℤ) (f : (completeStandardComplex k H₂).X i ⟶ B) :
    ModuleCat.Hom.hom ((relabelStandardHomComplexIso e B).hom.f i) f
      = (relabelResX e i).inv ≫ (Rep.resFunctor e.toMonoidHom).map f := by
  rw [relabelStandardHomComplexIso_hom_f, relabelStandardHomComplexXIso_eq]
  exact homRelabelEquiv_apply e (relabelResX e i) B f

/-- **The degreewise relabel square of the transported lift.**  For
`f : (completeStandardResolutionRestricted H₂).complex.X i ⟶ B`, transporting
`g.f i ≫ f` along `relabelResX e' i` agrees with precomposing the
`restrRelabelResX e H₂ i`-transport of `f` by the transported lift: the
`restrRelabelResX` factors of `relabelTransportLift_f` cancel.
-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
lemma relabelTransportLift_f_comp_restrRelabelResX_inv (e : G₁ ≃* G₂) (H₂ : Subgroup G₂)
    [Finite ↥H₂] [Finite ↥(H₂.comap e.toMonoidHom)]
    [DecidableEq ↥H₂] [DecidableEq ↥(H₂.comap e.toMonoidHom)]
    (g : (completeStandardResolution k ↥H₂).complex ⟶
      (completeStandardResolutionRestricted (k := k) H₂).complex) (i : ℤ) {B : Rep k ↥H₂}
    (f : (completeStandardComplexRestricted (k := k) H₂).X i ⟶ B) :
    (relabelResX (compatiblePairSubEquiv e H₂) i).inv
        ≫ (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map (g.f i ≫ f)
      = (relabelTransportLift e H₂ g).f i ≫ (restrRelabelResX e H₂ i).inv
        ≫ (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map f := by
  rw [relabelTransportLift_f, Functor.map_comp, Category.assoc, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- **The relabel Hom-complex square for the transported lift.**  Obligation split
to child `profinite-cohom-18-5-2-1-2-2-1-2-1-1-2-5`.  Both Hom-complex relabel isos
are built via the same engine `homRelabelEquiv e'` (`.hom f = φ.inv ≫
(resFunctor e').map f`), so degreewise the square reduces to `resX_Q.inv ≫
(resFunctor e').map (g.f i) = (relabelTransportLift e H₂ g).f i ≫ resX_P.inv`,
which holds from `relabelTransportLift`'s conjugation by the resolution relabel isos.
-- blueprint.tex foundations:restr-complete (Lemma 1.19) -/
theorem relabelTransportLift_homSquare (e : G₁ ≃* G₂) (H₂ : Subgroup G₂)
    [Finite ↥H₂] [Finite ↥(H₂.comap e.toMonoidHom)]
    [DecidableEq ↥H₂] [DecidableEq ↥(H₂.comap e.toMonoidHom)]
    (B : Rep k ↥H₂)
    (g : (completeStandardResolution k ↥H₂).complex ⟶
      (completeStandardResolutionRestricted (k := k) H₂).complex) :
    (((linearYoneda k (Rep k ↥H₂)).obj B).mapHomologicalComplex (ComplexShape.down ℤ).symm).map
          ((HomologicalComplex.opFunctor (Rep k ↥H₂) (ComplexShape.down ℤ)).map g.op)
        ≫ (relabelStandardHomComplexIso (compatiblePairSubEquiv e H₂) B).hom
      = (relabelStandardHomComplexRestrictedIso e H₂ B).hom
        ≫ (((linearYoneda k (Rep k ↥(H₂.comap e.toMonoidHom))).obj
              (Rep.res (compatiblePairSubEquiv e H₂).toMonoidHom B)).mapHomologicalComplex
              (ComplexShape.down ℤ).symm).map
            ((HomologicalComplex.opFunctor (Rep k ↥(H₂.comap e.toMonoidHom))
                (ComplexShape.down ℤ)).map (relabelTransportLift e H₂ g).op) := by
  refine HomologicalComplex.hom_ext _ _ (fun i => ModuleCat.hom_ext (LinearMap.ext fun f => ?_))
  refine (Eq.trans ?_ (relabelTransportLift_f_comp_restrRelabelResX_inv e H₂ g i f)).trans ?_
  · exact (congrArg (fun φ => ModuleCat.Hom.hom φ f) (HomologicalComplex.comp_f _ _ i)).trans
      ((ModuleCat.comp_apply _ _ f).trans
        ((congrArg (ModuleCat.Hom.hom _) (linearYonedaHomComplexMap_f_apply g B i f)).trans
          (relabelStandardHomComplexIso_hom_f_apply _ B i (g.f i ≫ f))))
  · exact (linearYonedaHomComplexMap_f_apply (relabelTransportLift e H₂ g) _ i _).symm.trans
      ((congrArg (ModuleCat.Hom.hom _) ((restrRelabelHomComplexXIso_hom_apply e H₂ B i f).symm.trans
          (congrArg (fun φ => ModuleCat.Hom.hom φ f)
            (relabelStandardHomComplexRestrictedIso_hom_f e H₂ B i).symm))).trans
        ((ModuleCat.comp_apply _ _ f).symm.trans
          (congrArg (fun φ => ModuleCat.Hom.hom φ f) (HomologicalComplex.comp_f _ _ i).symm)))

attribute [local instance] Fintype.ofFinite in
/-- **Group-relabel compatibility of the middle transport factor
`CompleteResolution.homologyIsoOp` of `tateCohomologyCoindIso`.**

The middle factor of `tateCohomologyCoindIso` (`TateChangeOfGroup.lean`) is
`CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
  (completeStandardResolutionRestricted H) (completeStandardResolution ↥H) n`,
comparing the homology of `Hom_{↥H}(-, B)` over the restricted vs. the standard
complete standard resolution — both of the **same** group `↥H`.

For `e : G₁ ≃* G₂`, `H₂ : Subgroup G₂`, `H₁ := H₂.comap e.toMonoidHom`,
`e' := compatiblePairSubEquiv e H₂` and `B : Rep k ↥H₂`, the middle factor over
`↥H₂` (coefficient `B`) matches the middle factor over `↥H₁` (coefficient
`Rep.res e'.toMonoidHom B`), intertwined by the two Hom-complex group-relabel
chain isos: on the restricted side by `relabelStandardHomComplexRestrictedIso`
(this file) and on the standard side by `relabelStandardHomComplexIso`
(`CompleteResolutionTateBridgeGroupIsoRelabel.lean`).  The coefficient bridge
`Rep.res e' B → Rep.res H₁.subtype A` (through `φ`) is a separate
`homologyIsoOp_naturality` step spliced downstream in the assembly task.

Proof: reduce both `homologyIsoOp` via lift-independence
(`homologyIsoOp_hom_eq_of_covers`) to the homology map of an explicit
identity-covering lift — on `↥H₂` the chosen comparison lift `g`, on `↥H₁` its
`e'`-transport `relabelTransportLift e H₂ g` — then close by functoriality of
`homologyMap` and the chain-level relabel square `relabelTransportLift_homSquare`.
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:tate-cor-res (Prop. 1.20) -/
theorem homologyIsoOp_relabel_compat (e : G₁ ≃* G₂) (H₂ : Subgroup G₂)
    [Finite ↥H₂] [Finite ↥(H₂.comap e.toMonoidHom)]
    [DecidableEq ↥H₂] [DecidableEq ↥(H₂.comap e.toMonoidHom)]
    (B : Rep k ↥H₂) (n : ℤ) :
    (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H₂)).obj B)
        (completeStandardResolutionRestricted (k := k) H₂)
        (completeStandardResolution k ↥H₂) n).hom
      ≫ HomologicalComplex.homologyMap
          (relabelStandardHomComplexIso (compatiblePairSubEquiv e H₂) B).hom n
      = HomologicalComplex.homologyMap
          (relabelStandardHomComplexRestrictedIso e H₂ B).hom n
        ≫ (CompleteResolution.homologyIsoOp
            ((linearYoneda k (Rep k ↥(H₂.comap e.toMonoidHom))).obj
              (Rep.res (compatiblePairSubEquiv e H₂).toMonoidHom B))
            (completeStandardResolutionRestricted (k := k) (H₂.comap e.toMonoidHom))
            (completeStandardResolution k ↥(H₂.comap e.toMonoidHom)) n).hom := by
  set g := ((completeStandardResolution k ↥H₂).lift
      (completeStandardResolutionRestricted (k := k) H₂) (𝟙 _)).choose with hgdef
  have hg := ((completeStandardResolution k ↥H₂).lift
      (completeStandardResolutionRestricted (k := k) H₂) (𝟙 _)).choose_spec
  rw [CompleteResolution.homologyIsoOp_hom_eq_of_covers
        ((linearYoneda k (Rep k ↥H₂)).obj B)
        (completeStandardResolutionRestricted (k := k) H₂)
        (completeStandardResolution k ↥H₂) n g hg,
      CompleteResolution.homologyIsoOp_hom_eq_of_covers
        ((linearYoneda k (Rep k ↥(H₂.comap e.toMonoidHom))).obj
          (Rep.res (compatiblePairSubEquiv e H₂).toMonoidHom B))
        (completeStandardResolutionRestricted (k := k) (H₂.comap e.toMonoidHom))
        (completeStandardResolution k ↥(H₂.comap e.toMonoidHom)) n
        (relabelTransportLift e H₂ g) (relabelTransportLift_covers e H₂ g hg)]
  refine Eq.trans (HomologicalComplex.homologyMap_comp _ _ n).symm
    (Eq.trans ?_ (HomologicalComplex.homologyMap_comp _ _ n))
  exact congrArg (fun t => HomologicalComplex.homologyMap t n)
    (relabelTransportLift_homSquare e H₂ B g)

end TateCohomology
