/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.Resolution
public import Mathlib.RepresentationTheory.Rep.Res

/-!
# Foundations: group-relabel chain iso of the positive half `Rep.standardComplex`

For a group isomorphism `e : G₁ ≃* G₂` the positive half of the complete standard
resolution — Mathlib's `Rep.standardComplex k G : ChainComplex (Rep k G) ℕ` with
`X n ≅ Rep.ofMulAction k G (Fin (n+1) → G)` (`Rep.standardComplex.xIso`) — is
functorial along `e`: relabeling the group by the bijection `e` induces a
`k[G₁]`-linear chain isomorphism

  `(Rep.resFunctor e.toMonoidHom).mapHomologicalComplex _ |>.obj (standardComplex k G₂)
      ≅ standardComplex k G₁`.

Each degree `n` is the reindexing linear isomorphism `(Fin (n+1) → G₂) →₀ k`
`≃ₗ` `(Fin (n+1) → G₁) →₀ k` induced by the bijection
`Fin (n+1) → G₂ ≃ Fin (n+1) → G₁` reindexing componentwise along `e.symm`
(mirroring `relabelChains` in `CFT/Foundations/TateGroupIso.lean`, which reindexes
the inhomogeneous chains along `e.symm`).  The reindex is `G₁`-equivariant because
`e.symm` is a group homomorphism, and it commutes with the standard differential
`standardComplex.d_eq` because that differential only omits coordinates
(`c ∘ p.succAbove`), which commutes with a componentwise relabeling.

This is the positive-half prerequisite for the complete-resolution relabel iso
`profinite-cohom-18-5-2-1-2-2-1-2-1-1-2-2`.

-- blueprint.tex foundations:tate-def (Def. 1.11); foundations:tate-cor-res (Prop. 1.20)
-/

@[expose] public section

open CategoryTheory Rep Representation

namespace TateCohomology

universe u

variable {k : Type u} [CommRing k] {G₁ G₂ : Type u} [Group G₁] [Group G₂]

/-- The componentwise relabeling equivalence `(Fin m → G₂) ≃ (Fin m → G₁)`,
reindexing each coordinate along the group isomorphism `e.symm : G₂ ≃* G₁`. -/
def relabelPi (e : G₁ ≃* G₂) (m : ℕ) : (Fin m → G₂) ≃ (Fin m → G₁) :=
  Equiv.piCongrRight fun _ : Fin m => e.symm.toEquiv

@[simp] lemma relabelPi_apply (e : G₁ ≃* G₂) {m : ℕ} (c : Fin m → G₂) (i : Fin m) :
    relabelPi e m c i = e.symm (c i) := rfl

@[simp] lemma relabelPi_symm_apply (e : G₁ ≃* G₂) {m : ℕ} (d : Fin m → G₁) (i : Fin m) :
    (relabelPi e m).symm d i = e (d i) := rfl

/-- **Degreewise group-relabeling isomorphism** of the diagonal `G`-modules
`k[Gᵐ]`.  For a group isomorphism `e : G₁ ≃* G₂`, the reindexing of
`k[G₂ᵐ]` to `k[G₁ᵐ]` along `e.symm` (componentwise) is `G₁`-equivariant, where the
source carries the `G₁`-action restricted from `G₂` along `e`.  This is the local
building block of the chain relabeling in every degree.

The equivariance is `e.symm (e g * x) = g * e.symm x`, i.e. `e.symm` is a group
homomorphism. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20)
noncomputable def resDiagCongr (e : G₁ ≃* G₂) (m : ℕ) :
    Rep.res e.toMonoidHom (Rep.ofMulAction k G₂ (Fin m → G₂)) ≅
      Rep.ofMulAction k G₁ (Fin m → G₁) where
  hom := Rep.ofHom ⟨MonoidAlgebra.mapDomainLinearMap k k (relabelPi e m), fun g => by
    change (MonoidAlgebra.mapDomainLinearMap k k (relabelPi e m)) ∘ₗ
        (Representation.ofMulAction k G₂ (Fin m → G₂) (e.toMonoidHom g))
      = (Representation.ofMulAction k G₁ (Fin m → G₁) g) ∘ₗ
        (MonoidAlgebra.mapDomainLinearMap k k (relabelPi e m))
    refine MonoidAlgebra.lhom_ext' fun (c : Fin m → G₂) => LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, MonoidAlgebra.lsingle_apply,
      Representation.ofMulAction_single, MonoidAlgebra.mapDomainLinearMap_single]
    have : relabelPi e m (e.toMonoidHom g • c) = g • relabelPi e m c := by
      funext i
      change e.symm (e g * c i) = g * e.symm (c i)
      rw [map_mul, MulEquiv.symm_apply_apply]
    rw [this]⟩
  inv := Rep.ofHom ⟨MonoidAlgebra.mapDomainLinearMap k k (relabelPi e m).symm, fun g => by
    change (MonoidAlgebra.mapDomainLinearMap k k (relabelPi e m).symm) ∘ₗ
        (Representation.ofMulAction k G₁ (Fin m → G₁) g)
      = (Representation.ofMulAction k G₂ (Fin m → G₂) (e.toMonoidHom g)) ∘ₗ
        (MonoidAlgebra.mapDomainLinearMap k k (relabelPi e m).symm)
    refine MonoidAlgebra.lhom_ext' fun (c : Fin m → G₁) => LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, MonoidAlgebra.lsingle_apply,
      Representation.ofMulAction_single, MonoidAlgebra.mapDomainLinearMap_single]
    have : (relabelPi e m).symm (g • c) = e.toMonoidHom g • (relabelPi e m).symm c := by
      funext i
      change e (g * c i) = e g * e (c i)
      rw [map_mul]
    rw [this]⟩
  hom_inv_id := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.toLinearMap_injective
    refine MonoidAlgebra.lhom_ext' fun (c : Fin m → G₂) => LinearMap.ext_ring ?_
    change MonoidAlgebra.mapDomainLinearMap k k (relabelPi e m).symm
        (MonoidAlgebra.mapDomainLinearMap k k (relabelPi e m) (MonoidAlgebra.single c 1)) =
          MonoidAlgebra.single c 1
    simp only [MonoidAlgebra.mapDomainLinearMap_single, Equiv.symm_apply_apply]
  inv_hom_id := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.toLinearMap_injective
    refine MonoidAlgebra.lhom_ext' fun (c : Fin m → G₁) => LinearMap.ext_ring ?_
    change MonoidAlgebra.mapDomainLinearMap k k (relabelPi e m)
        (MonoidAlgebra.mapDomainLinearMap k k (relabelPi e m).symm (MonoidAlgebra.single c 1)) =
          MonoidAlgebra.single c 1
    simp only [MonoidAlgebra.mapDomainLinearMap_single, Equiv.apply_symm_apply]

-- Transparent wrapper: an `Iso` whose `hom`/`inv` are `MonoidAlgebra.mapDomainLinearMap` of the
-- known reindexing `relabelPi e m` (the iso laws are proofs).
attribute [implicit_reducible] resDiagCongr

@[simp] lemma relabelPi_comp_succAbove (e : G₁ ≃* G₂) {n : ℕ} (c : Fin (n + 1) → G₂)
    (p : Fin (n + 1)) :
    relabelPi e n (c ∘ p.succAbove) = (relabelPi e (n + 1) c) ∘ p.succAbove := rfl

/-- The `k`-linear map underlying `resDiagCongr` sends a `Finsupp.single` basis
vector to the reindexed basis vector. -/
@[simp] lemma resDiagCongr_hom_single (e : G₁ ≃* G₂) (m : ℕ) (c : Fin m → G₂) (r : k) :
    (resDiagCongr e m).hom.hom (MonoidAlgebra.single c r) =
      MonoidAlgebra.single (relabelPi e m c) r := by
  change MonoidAlgebra.mapDomainLinearMap k k (relabelPi e m) (MonoidAlgebra.single c r) = _
  rw [MonoidAlgebra.mapDomainLinearMap_single]

open Rep.standardComplex in
/-- **The group-relabeling chain map of the positive standard complex.**  For a
group isomorphism `e : G₁ ≃* G₂`, the reindexing-by-`e.symm` maps in each degree
assemble into a chain map from the `e`-restriction of `standardComplex k G₂` to
`standardComplex k G₁`.  Commutativity uses `standardComplex.d_eq`: the
differential omits coordinates, which commutes with componentwise relabeling. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20)
noncomputable def relabelStandardComplexHom (e : G₁ ≃* G₂) :
    ((Rep.resFunctor e.toMonoidHom).mapHomologicalComplex _).obj (Rep.standardComplex k G₂) ⟶
      Rep.standardComplex k G₁ where
  f n := (resDiagCongr e (n + 1)).hom
  comm' i j hij := by
    simp only [ComplexShape.down_Rel] at hij
    subst hij
    -- reduce to a linear-map identity on `Finsupp` generators
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.toLinearMap_injective
    refine MonoidAlgebra.lhom_ext' fun (c : Fin (j + 1 + 1) → G₂) => LinearMap.ext_ring ?_
    -- the ascription spells the `G₂`-side generator at `k[Fin (j+2) → G₂]` (Mathlib's `d_apply`
    -- binder type) rather than at the `classifyingSpaceUniversalCover` carrier, so plain `rw` fires
    change ((standardComplex k G₁).d (j + 1) j).hom
        ((resDiagCongr e (j + 1 + 1)).hom.hom (MonoidAlgebra.single c (1 : k)))
      = (resDiagCongr e (j + 1)).hom.hom
          (((standardComplex k G₂).d (j + 1) j).hom
            (MonoidAlgebra.single c (1 : k) : MonoidAlgebra k (Fin (j + 1 + 1) → G₂)))
    rw [resDiagCongr_hom_single, Rep.standardComplex.d_apply, Rep.standardComplex.d_apply,
      Rep.standardComplex.d_of, Rep.standardComplex.d_of, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [resDiagCongr_hom_single, relabelPi_comp_succAbove]

-- Transparent wrapper: a `HomologicalComplex.Hom` whose only datum is the known
-- degreewise family `(resDiagCongr e (n + 1)).hom` (the `comm'` field is a proof).
attribute [implicit_reducible] relabelStandardComplexHom

instance relabelStandardComplexHom_f_isIso (e : G₁ ≃* G₂) (n : ℕ) :
    IsIso ((relabelStandardComplexHom (k := k) e).f n) :=
  Iso.isIso_hom (resDiagCongr e (n + 1))

instance relabelStandardComplexHom_isIso (e : G₁ ≃* G₂) :
    IsIso (relabelStandardComplexHom (k := k) e) :=
  HomologicalComplex.Hom.isIso_of_components _

/-- **The group-relabeling chain isomorphism of the positive standard complex.**
For a group isomorphism `e : G₁ ≃* G₂`, an isomorphism of `ChainComplex (Rep k G₁) ℕ`

  `(Rep.resFunctor e.toMonoidHom).mapHomologicalComplex _ |>.obj (standardComplex k G₂)
      ≅ standardComplex k G₁`

induced degreewise by reindexing `Fin (n+1) → G₂ ≃ Fin (n+1) → G₁` along `e.symm`.
Each component is `(resDiagCongr e (n+1)).hom`, whose action on a `Finsupp.single`
generator is `resDiagCongr_hom_single` (pure reindexing along `e`). -/
-- blueprint.tex foundations:tate-def (Def. 1.11); foundations:tate-cor-res (Prop. 1.20)
noncomputable def relabelStandardComplex (e : G₁ ≃* G₂) :
    ((Rep.resFunctor e.toMonoidHom).mapHomologicalComplex _).obj (Rep.standardComplex k G₂) ≅
      Rep.standardComplex k G₁ :=
  asIso (relabelStandardComplexHom e)

-- Transparent wrapper: `asIso` of the known chain map `relabelStandardComplexHom e` (the `Iso`
-- fields are that map, its inverse and two proofs).
attribute [implicit_reducible] relabelStandardComplex

@[simp] lemma relabelStandardComplex_hom_f (e : G₁ ≃* G₂) (n : ℕ) :
    (relabelStandardComplex (k := k) e).hom.f n = (resDiagCongr e (n + 1)).hom := rfl

/-- The `k`-linear map underlying `(resDiagCongr e m).inv` sends a `Finsupp.single`
basis vector to the reindexed basis vector along `e.symm.symm = e`. -/
@[simp] lemma resDiagCongr_inv_single (e : G₁ ≃* G₂) (m : ℕ) (c : Fin m → G₁) (r : k) :
    (resDiagCongr e m).inv.hom (MonoidAlgebra.single c r) =
      MonoidAlgebra.single ((relabelPi e m).symm c) r := by
  change MonoidAlgebra.mapDomainLinearMap k k (relabelPi e m).symm (MonoidAlgebra.single c r) = _
  rw [MonoidAlgebra.mapDomainLinearMap_single]

/-- **The positive-half group-relabel chain isomorphism**, in the direction
requested by the ambient relabel machinery: an isomorphism of
`ChainComplex (Rep k G₁) ℕ`

  `Rep.standardComplex k G₁
      ≅ (resFunctor e.toMonoidHom).mapHomologicalComplex _ |>.obj (standardComplex k G₂)`.

This is simply the inverse of `relabelStandardComplex e`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:tate-cor-res (Prop. 1.20)
noncomputable def standardComplexRelabelIso (e : G₁ ≃* G₂) :
    Rep.standardComplex k G₁ ≅
      ((Rep.resFunctor e.toMonoidHom).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (Rep.standardComplex k G₂) :=
  (relabelStandardComplex e).symm

-- Transparent wrapper: `(relabelStandardComplex e).symm`, i.e. the same iso with `hom`/`inv`
-- swapped.
attribute [implicit_reducible] standardComplexRelabelIso

@[simp] lemma standardComplexRelabelIso_inv_f (e : G₁ ≃* G₂) (n : ℕ) :
    (standardComplexRelabelIso (k := k) e).inv.f n = (resDiagCongr e (n + 1)).hom := by
  simp only [standardComplexRelabelIso, Iso.symm_inv, relabelStandardComplex, asIso_hom]
  rfl

/- Read off from `inv_hom_id` and `standardComplexRelabelIso_inv_f` rather than through
`HomologicalComplex.Hom.inv_f_apply`, whose `inv` lives in the res-functor image category. -/
@[simp] lemma standardComplexRelabelIso_hom_f (e : G₁ ≃* G₂) (n : ℕ) :
    (standardComplexRelabelIso (k := k) e).hom.f n = (resDiagCongr e (n + 1)).inv := by
  have h := congrArg (fun f => HomologicalComplex.Hom.f f n)
    (standardComplexRelabelIso (k := k) e).inv_hom_id
  simp only [HomologicalComplex.comp_f, standardComplexRelabelIso_inv_f,
    HomologicalComplex.id_f] at h
  exact (Iso.hom_comp_eq_id (resDiagCongr e (n + 1))).1 h

/-- **Augmentation compatibility of the positive-half relabel iso.**  The degree-`0`
component intertwines the standard augmentations `ε : k[G¹] → k` of the two groups:
composing it with the `e`-restriction of `Rep.standardComplex.ε k G₂` recovers
`Rep.standardComplex.ε k G₁` (using that restriction fixes the trivial module,
`(resFunctor e).obj (trivial k G₂ k) = trivial k G₁ k`). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:tate-cor-res (Prop. 1.20)
lemma standardComplexRelabelIso_hom_f_zero_comp_ε (e : G₁ ≃* G₂) :
    (standardComplexRelabelIso (k := k) e).hom.f 0 ≫
        (Rep.resFunctor e.toMonoidHom).map (Rep.standardComplex.ε k G₂)
      = Rep.standardComplex.ε k G₁ := by
  rw [standardComplexRelabelIso_hom_f]
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  refine MonoidAlgebra.lhom_ext' fun (c : Fin 1 → G₁) => LinearMap.ext_ring ?_
  change (Rep.standardComplex.ε k G₂).hom
      ((resDiagCongr e 1).inv.hom (MonoidAlgebra.single c (1 : k)))
    = (Rep.standardComplex.ε k G₁).hom (MonoidAlgebra.single c (1 : k))
  rw [resDiagCongr_inv_single]
  change Finsupp.linearCombination k (fun _ => (1 : k)) _
    = Finsupp.linearCombination k (fun _ => (1 : k)) _
  simp [MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]

end TateCohomology
