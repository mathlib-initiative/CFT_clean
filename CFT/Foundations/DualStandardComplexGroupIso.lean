/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual: see gate p15-finite-refactor-1-2-gate (2026-07-25).
import CFT.Foundations.StandardComplexGroupIso
import CFT.Foundations.DualStandardComplexDifferential

/-!
# Foundations: group-relabel chain iso of the negative half `dualStandardComplex`

For a group isomorphism `e : G₁ ≃* G₂` (with `G₁ G₂` finite), the negative
(dual) half of the complete standard resolution —
`CFT.Foundations.dualStandardComplex k G : CochainComplex (Rep k G) ℕ`, the
`k`-linear (contragredient) dual of `Rep.standardComplex k G` — is functorial
along `e`: relabeling the group by `e` induces a `k[G₁]`-linear chain isomorphism

  `(Rep.resFunctor e.toMonoidHom).mapHomologicalComplex _ |>.obj (dualStandardComplex k G₂)
      ≅ dualStandardComplex k G₁`.

Direction: transport of side `G₂` to side `G₁`, matching the positive-half
`relabelStandardComplex` of `CFT/Foundations/StandardComplexGroupIso.lean` and the
transport direction the complete-resolution relabel iso consumes.

Each degree `n` is obtained by conjugating the positive-half reindexing
isomorphism `resDiagCongr e (n+1)` (reindex `Fin (n+1) → G₂ ≃ Fin (n+1) → G₁`
componentwise along `e.symm`) through the degreewise permutation-module
identification `dualStandardComplex_xIso` (self-duality
`Rep.ofMulActionDualIso`).  The differential square commutes because the dual
differential, transported through `dualStandardComplex_xIso`, is the explicit
alternating **coface** map (`dualStandardComplex_xIso_conj_d`,
`single c 1 ↦ ∑ p, ∑ h, single (Fin.insertNth p h c) ((-1)^p)`), and inserting a
coordinate commutes with the componentwise relabeling `relabelPi` (up to the
bijective reindexing of the inner sum over `H` along `e.symm`).

This is the negative-half prerequisite for the complete-resolution relabel iso
`profinite-cohom-18-5-2-1-2-2-1-2-1-1-2-2`.

-- blueprint.tex foundations:tate-def (Def. 1.11)
-/

open CategoryTheory MonoidalClosed Rep

universe u

namespace CFT.Foundations

variable {k : Type u} [CommRing k] {G₁ G₂ : Type u} [Group G₁] [Group G₂]

/-- Componentwise relabeling `relabelPi` commutes with inserting a coordinate:
`e.symm` applied to `Fin.insertNth p h c` is `Fin.insertNth p (e.symm h)` applied
to the relabeled `c`. -/
lemma relabelPi_insertNth (e : G₁ ≃* G₂) {n : ℕ} (p : Fin (n + 2)) (h : G₂)
    (c : Fin (n + 1) → G₂) :
    relabelPi e (n + 2) (Fin.insertNth p h c)
      = Fin.insertNth p (e.symm h) (relabelPi e (n + 1) c) := by
  funext i
  refine Fin.succAboveCases p ?_ ?_ i
  · simp [relabelPi_apply, Fin.insertNth_apply_same]
  · intro j; simp [relabelPi_apply, Fin.insertNth_apply_succAbove]

variable [Fintype G₁] [DecidableEq G₁] [Fintype G₂] [DecidableEq G₂]

/-- **Degreewise group-relabeling isomorphism** of the negative (dual) half.  For a
group isomorphism `e : G₁ ≃* G₂`, an iso of `Rep k G₁`

  `res e ((dualStandardComplex k G₂).X n) ≅ (dualStandardComplex k G₁).X n`

obtained by conjugating the positive-half reindexing `resDiagCongr e (n+1)`
through the degreewise permutation-module identification `dualStandardComplex_xIso`
(self-duality of the finite permutation module). -/
-- blueprint.tex foundations:tate-def (Def. 1.11)
noncomputable def resDualDiagCongr (e : G₁ ≃* G₂) (n : ℕ) :
    (Rep.resFunctor e.toMonoidHom).obj ((dualStandardComplex k G₂).X n) ≅
      (dualStandardComplex k G₁).X n :=
  (Rep.resFunctor e.toMonoidHom).mapIso (dualStandardComplex_xIso k G₂ n) ≪≫
    resDiagCongr e (n + 1) ≪≫ (dualStandardComplex_xIso k G₁ n).symm

set_option maxRecDepth 8000 in
/-- The `.hom` of the degreewise negative-half relabel iso, expanded into its three
composite factors (definitional). -/
lemma resDualDiagCongr_hom (e : G₁ ≃* G₂) (n : ℕ) :
    (resDualDiagCongr e n).hom
      = (Rep.resFunctor e.toMonoidHom).map (dualStandardComplex_xIso k G₂ n).hom
          ≫ (resDiagCongr e (n + 1)).hom ≫ (dualStandardComplex_xIso k G₁ n).inv := rfl

set_option maxRecDepth 8000 in
/-- **Core commutation identity** on the permutation modules.  Conjugating the dual
differential to the explicit coface map, the group-relabel reindexing
`resDiagCongr` intertwines the coface differentials for `G₂` and `G₁`.  This is
the heart of the differential square of the negative-half relabel iso: it is the
transpose of the positive-half relabel square. -/
lemma resDualDiag_core (e : G₁ ≃* G₂) (n : ℕ) :
    (Rep.resFunctor e.toMonoidHom).map
        ((dualStandardComplex_xIso k G₂ n).inv ≫ (dualStandardComplex k G₂).d n (n + 1)
          ≫ (dualStandardComplex_xIso k G₂ (n + 1)).hom)
      ≫ (resDiagCongr e (n + 2)).hom
    = (resDiagCongr e (n + 1)).hom ≫
        ((dualStandardComplex_xIso k G₁ n).inv ≫ (dualStandardComplex k G₁).d n (n + 1)
          ≫ (dualStandardComplex_xIso k G₁ (n + 1)).hom) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  refine MonoidAlgebra.lhom_ext' fun (c : Fin (n + 1) → G₂) => LinearMap.ext_ring ?_
  -- reduce both sides to linear-map applications on the generator `single c 1`
  change (resDiagCongr e (n + 2)).hom.hom
      (((dualStandardComplex_xIso k G₂ n).inv ≫ (dualStandardComplex k G₂).d n (n + 1)
          ≫ (dualStandardComplex_xIso k G₂ (n + 1)).hom).hom (MonoidAlgebra.single c (1 : k)))
    = ((dualStandardComplex_xIso k G₁ n).inv ≫ (dualStandardComplex k G₁).d n (n + 1)
          ≫ (dualStandardComplex_xIso k G₁ (n + 1)).hom).hom
        ((resDiagCongr e (n + 1)).hom.hom (MonoidAlgebra.single c (1 : k)))
  rw [dualStandardComplex_xIso_conj_d, resDiagCongr_hom_single,
    dualStandardComplex_xIso_conj_d]
  -- LHS: apply the reindexing to the `G₂`-coface sum; RHS: `G₁`-coface sum of the
  -- reindexed generator
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum]
  -- reindex the inner sum over `G₂` to `G₁` along `e.symm`, using
  -- `relabelPi_insertNth`
  refine Fintype.sum_equiv e.symm.toEquiv
    (fun x : G₂ => (resDiagCongr e (n + 2)).hom.hom
      (MonoidAlgebra.single (Fin.insertNth p x c) ((-1 : k) ^ (p : ℕ))))
    (fun h : G₁ => MonoidAlgebra.single (Fin.insertNth p h (relabelPi e (n + 1) c)) ((-1 : k) ^ (p
      : ℕ)))
    fun x => ?_
  rw [resDiagCongr_hom_single, relabelPi_insertNth]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **The group-relabeling chain map of the negative (dual) standard complex.**
For a group isomorphism `e : G₁ ≃* G₂`, the conjugated reindexing maps in each
degree assemble into a chain map from the `e`-restriction of
`dualStandardComplex k G₂` to `dualStandardComplex k G₁`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11)
noncomputable def relabelDualStandardComplexHom (e : G₁ ≃* G₂) :
    ((Rep.resFunctor e.toMonoidHom).mapHomologicalComplex _).obj (dualStandardComplex k G₂) ⟶
      dualStandardComplex k G₁ where
  f n := (resDualDiagCongr e n).hom
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    subst hij
    change (resDualDiagCongr e i).hom ≫ (dualStandardComplex k G₁).d i (i + 1)
        = (Rep.resFunctor e.toMonoidHom).map ((dualStandardComplex k G₂).d i (i + 1))
          ≫ (resDualDiagCongr e (i + 1)).hom
    -- rewrite both differentials through the `dualStandardComplex_xIso` conjugation
    have hd₂ : (dualStandardComplex k G₂).d i (i + 1)
        = (dualStandardComplex_xIso k G₂ i).hom ≫
            ((dualStandardComplex_xIso k G₂ i).inv ≫ (dualStandardComplex k G₂).d i (i + 1)
              ≫ (dualStandardComplex_xIso k G₂ (i + 1)).hom)
            ≫ (dualStandardComplex_xIso k G₂ (i + 1)).inv := by
      simp
    have hd₁ : (dualStandardComplex k G₁).d i (i + 1)
        = (dualStandardComplex_xIso k G₁ i).hom ≫
            ((dualStandardComplex_xIso k G₁ i).inv ≫ (dualStandardComplex k G₁).d i (i + 1)
              ≫ (dualStandardComplex_xIso k G₁ (i + 1)).hom)
            ≫ (dualStandardComplex_xIso k G₁ (i + 1)).inv := by
      simp
    rw [resDualDiagCongr_hom, resDualDiagCongr_hom, hd₂, hd₁,
      Functor.map_comp, Functor.map_comp]
    -- cancel the paired `xIso` factors and invoke the core identity
    have hcore := resDualDiag_core (k := k) e i
    have hcancel : (Rep.resFunctor e.toMonoidHom).map (dualStandardComplex_xIso k G₂ (i + 1)).inv
          ≫ (Rep.resFunctor e.toMonoidHom).map (dualStandardComplex_xIso k G₂ (i + 1)).hom
        = 𝟙 _ := by
      rw [← (Rep.resFunctor e.toMonoidHom).map_comp, Iso.inv_hom_id,
        (Rep.resFunctor e.toMonoidHom).map_id]
    slice_lhs 3 4 => rw [Iso.inv_hom_id]
    slice_rhs 3 4 => rw [hcancel]
    simp only [Category.id_comp, Category.assoc]
    erw [reassoc_of% hcore]

instance relabelDualStandardComplexHom_f_isIso (e : G₁ ≃* G₂) (n : ℕ) :
    IsIso ((relabelDualStandardComplexHom (k := k) e).f n) := by
  dsimp only [relabelDualStandardComplexHom]
  infer_instance

instance relabelDualStandardComplexHom_isIso (e : G₁ ≃* G₂) :
    IsIso (relabelDualStandardComplexHom (k := k) e) :=
  HomologicalComplex.Hom.isIso_of_components _

/-- **The group-relabeling chain isomorphism of the negative (dual) standard
complex.**  For a group isomorphism `e : G₁ ≃* G₂`, an isomorphism of
`CochainComplex (Rep k G₁) ℕ`

  `(Rep.resFunctor e.toMonoidHom).mapHomologicalComplex _ |>.obj (dualStandardComplex k G₂)
      ≅ dualStandardComplex k G₁`

induced degreewise by conjugating the reindexing `resDiagCongr e (n+1)` (relabel
`Fin (n+1) → G₂ ≃ Fin (n+1) → G₁` along `e.symm`) through
`dualStandardComplex_xIso`.  Each component is `(resDualDiagCongr e n).hom`; its
generatorwise action is the reindexing on generators (`resDiagCongr_hom_single`),
the transpose/contravariant-dual image of the positive-half relabel iso
`relabelStandardComplex`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11)
noncomputable def relabelDualStandardComplex (e : G₁ ≃* G₂) :
    ((Rep.resFunctor e.toMonoidHom).mapHomologicalComplex _).obj (dualStandardComplex k G₂) ≅
      dualStandardComplex k G₁ :=
  asIso (relabelDualStandardComplexHom e)

@[simp] lemma relabelDualStandardComplex_hom_f (e : G₁ ≃* G₂) (n : ℕ) :
    (relabelDualStandardComplex (k := k) e).hom.f n = (resDualDiagCongr e n).hom := rfl

end CFT.Foundations
