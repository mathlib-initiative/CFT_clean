/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.CompleteResolutionTateBridgeGroupIsoRelabel
import CFT.Foundations.TateCorRestrictedRelabel

attribute [local instance] Fintype.ofFinite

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

open CategoryTheory Rep

namespace CFT.Foundations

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

set_option backward.isDefEq.respectTransparency false in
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

set_option backward.isDefEq.respectTransparency false in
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

set_option backward.isDefEq.respectTransparency false in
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
  let : Fintype ↥H₂ := Fintype.ofFinite _
  let : Fintype ↥(H₂.comap e.toMonoidHom) := Fintype.ofFinite _
  set φi := restrRelabelResX (k := k) e H₂ i with hφi
  set φj := restrRelabelResX (k := k) e H₂ j with hφj
  have h : (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map
        ((completeStandardComplexRestricted (k := k) H₂).d j i) ≫ φi.hom
      = φj.hom ≫ (completeStandardComplexRestricted (k := k) (H₂.comap e.toMonoidHom)).d j i :=
    ((completeStandardComplexRestrictedRelabelIso (k := k) e H₂).hom.comm j i).symm
  have key : (completeStandardComplexRestricted (k := k) (H₂.comap e.toMonoidHom)).d j i ≫ φi.inv
      = φj.inv ≫ (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map
          ((completeStandardComplexRestricted (k := k) H₂).d j i) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact h.symm
  refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
  simp only [restrRelabelHomComplexXIso, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearEquiv.toModuleIso_hom]
  erw [homRelabelEquiv_apply, homRelabelEquiv_apply,
    completeStandardHomComplexRestricted_d_apply,
    completeStandardHomComplexRestricted_d_apply]
  rw [Functor.map_comp, ← Category.assoc, key, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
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

set_option backward.isDefEq.respectTransparency false in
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

set_option backward.isDefEq.respectTransparency false in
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
  -- The standard-end covering squares (`relabelCompleteStandardComplex` at ↥H-level),
  -- restated on the `.inv` direction used by `relabelTransportLift`.
  have hStdAug : (relabelCompleteStandardComplex (k := k) (compatiblePairSubEquiv e H₂)).inv.f 0
        ≫ (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map
            (completeStandardComplex.augmentation k ↥H₂)
      = completeStandardComplex.augmentation k ↥(H₂.comap e.toMonoidHom) :=
    completeStandardComplexRelabelIso_hom_f_zero_comp_augmentation (k := k)
      (compatiblePairSubEquiv e H₂)
  have hStdCoaug : completeStandardComplex.coaugmentation k ↥(H₂.comap e.toMonoidHom)
        ≫ (relabelCompleteStandardComplex (k := k) (compatiblePairSubEquiv e H₂)).inv.f (-1)
      = (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map
          (completeStandardComplex.coaugmentation k ↥H₂) :=
    completeStandardComplexRelabelIso_coaugmentation_comp_hom_f_negOne (k := k)
      (compatiblePairSubEquiv e H₂)
  -- The restricted-end covering squares, restated on the `.hom` direction used by
  -- `relabelTransportLift` (the given lemmas are on `.inv`; conjugate by the iso).
  have hRestrAug : (completeStandardComplexRestrictedRelabelIso (k := k) e H₂).hom.f 0
        ≫ completeStandardComplexRestricted.augmentation (H₂.comap e.toMonoidHom)
      = (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map
          (completeStandardComplexRestricted.augmentation H₂) := by
    rw [← completeStandardComplexRestrictedRelabelIso_inv_f_zero_comp_augmentation (k := k) e H₂]
    erw [← Category.assoc, ← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f,
      Category.id_comp]
  have hRestrCoaug : (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map
          (completeStandardComplexRestricted.coaugmentation H₂)
        ≫ (completeStandardComplexRestrictedRelabelIso (k := k) e H₂).hom.f (-1)
      = completeStandardComplexRestricted.coaugmentation (H₂.comap e.toMonoidHom) := by
    rw [← completeStandardComplexRestrictedRelabelIso_coaugmentation_comp_inv_f_negOne
      (k := k) e H₂]
    erw [Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f,
      Category.comp_id]
  -- The transported covering squares of `g`, unfolded to the complex-level names.
  have hg0 : g.f 0 ≫ completeStandardComplexRestricted.augmentation H₂
      = completeStandardComplex.augmentation k ↥H₂ := by
    have := hg.1
    simpa [completeStandardResolutionRestricted, completeStandardResolution] using this
  have hgN1 : completeStandardComplex.coaugmentation k ↥H₂ ≫ g.f (-1)
      = completeStandardComplexRestricted.coaugmentation H₂ := by
    have := hg.2
    simpa [completeStandardResolutionRestricted, completeStandardResolution] using this
  -- The `resFunctor e'`-images of the covering squares of `g`.
  have hgAugRes : (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map (g.f 0)
        ≫ (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map
            (completeStandardComplexRestricted.augmentation H₂)
      = (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map
          (completeStandardComplex.augmentation k ↥H₂) :=
    ((Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map_comp _ _).symm.trans
      (congrArg (fun t => (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map t) hg0)
  have hgCoaugRes : (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map
          (completeStandardComplex.coaugmentation k ↥H₂)
        ≫ (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map (g.f (-1))
      = (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map
          (completeStandardComplexRestricted.coaugmentation H₂) :=
    ((Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map_comp _ _).symm.trans
      (congrArg (fun t => (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map t) hgN1)
  refine ⟨?_, ?_⟩
  · -- augmentation seam
    simp only [relabelTransportLift, HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_map_f,
      completeStandardResolutionRestricted, completeStandardResolution, Category.comp_id]
    erw [Category.assoc, Category.assoc, hRestrAug, hgAugRes]
    exact hStdAug
  · -- coaugmentation seam
    simp only [relabelTransportLift, HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_map_f,
      completeStandardResolutionRestricted, completeStandardResolution, Category.id_comp]
    erw [← Category.assoc, hStdCoaug, ← Category.assoc, hgCoaugRes]
    exact hRestrCoaug

set_option backward.isDefEq.respectTransparency false in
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
  refine HomologicalComplex.hom_ext _ _ (fun i => ?_)
  -- Reduce to the resolution-level identity `(*)` at degree `i`.
  -- Unfold both Hom-complex relabel isos into their engine `homRelabelEquiv` components.
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    HomologicalComplex.opFunctor_map_f, Quiver.Hom.unop_op,
    relabelStandardHomComplexIso, relabelStandardHomComplexRestrictedIso,
    HomologicalComplex.Hom.isoOfComponents_hom_f, restrRelabelHomComplexXIso,
    LinearEquiv.toModuleIso_hom]
  rw [relabelStandardHomComplexXIso_eq]
  refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
  -- Both `linearYoneda` factors are precomposition; `homRelabelEquiv` unfolds to `φ.inv ≫ res.map`.
  -- All reductions here are definitional (up to instance transparency).
  change (relabelResX (compatiblePairSubEquiv e H₂) i).inv
      ≫ (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map (g.f i ≫ f)
    = (relabelTransportLift e H₂ g).f i
      ≫ (restrRelabelResX e H₂ i).inv
        ≫ (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map f
  -- `relabelTransportLift.f i` is the conjugate
  -- `relabelResX.inv ≫ res(g.f i) ≫ restrRelabelResX.hom`
  -- (degreewise, all three factors are `eval`-images of the chain-level relabel isos).
  have hlift : (relabelTransportLift e H₂ g).f i
      = (relabelResX (compatiblePairSubEquiv e H₂) i).inv
        ≫ (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map (g.f i)
        ≫ (restrRelabelResX e H₂ i).hom := rfl
  rw [hlift, Functor.map_comp]
  -- Align the `.complex`-projection aliases so the associativity/cancellation fire,
  -- then cancel `restrRelabelResX.hom ≫ restrRelabelResX.inv = 𝟙`.
  dsimp only [completeStandardResolution, completeStandardResolutionRestricted]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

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

end CFT.Foundations
