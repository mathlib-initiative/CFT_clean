/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionTateBridge

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupIso

public import CFT.RepresentationTheory.Homological.TateCohomology.StandardComplexGroupIso

public import CFT.RepresentationTheory.Homological.TateCohomology.DualStandardComplexGroupIso

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardComplexGroupIso


/-!
# Foundations: intrinsic group-relabel of the complete-standard Hom complex

For a group isomorphism `e : H₁ ≃* H₂` and a coefficient module `B : Rep k H₂`,
the contravariant Hom complex `completeStandardHomComplex B` over the complete
standard resolution of `H₂` is isomorphic, degreewise, to
`completeStandardHomComplex (Rep.res e.toMonoidHom B)` over the complete standard
resolution of `H₁`.

This file provides **Step 1** of that construction: the degreewise component
isomorphisms

  `relabelStandardHomComplexXIso e B i :`
  `  (completeStandardHomComplex B).X i`
  `    ≅ (completeStandardHomComplex (Rep.res e.toMonoidHom B)).X i`

built *intrinsically* from the resolution relabeling (not by transporting the
Tate-side `relabelTateIso` through `tateComplexStandardHomIso`).

The construction is uniform in the two degree halves.  In degree `i`, the object
`(completeStandardHomComplex B).X i` is `Hom_{H₂}((completeStandardComplex k H₂).X i, B)`
(`linearYoneda`).  Given a `Rep k H₁`-isomorphism
`φ : Rep.res e.toMonoidHom X₂ ≅ X₁`, the general helper `homRelabelEquiv` produces a
`k`-linear bijection

  `(X₂ ⟶ B) ≃ₗ[k] (X₁ ⟶ Rep.res e.toMonoidHom B)`,

`f ↦ φ.inv ≫ (resFunctor e).map f`, whose inverse uses `Rep.liftHomOfSurj`
(the restriction functor along the surjection `e` is fully faithful).  We then
supply `φ` degreewise:

* non-negative degrees `i = (n : ℤ)`: the positive/standard half, with
  `φ = resDiagCongr e (n+1)` (reindexing `k[H₂^{n+1}] ≅ k[H₁^{n+1}]` along `e`,
  matching the `LinearEquiv.funCongrLeft`/`e` form of `relabelCochains`'s
  component in `TateGroupIso.lean`);
* strictly-negative degrees `i = Int.negSucc n`: the dual half, with
  `φ = resDualDiagCongr e n` (the transpose reindexing via `e.symm`, matching the
  `Finsupp.mapDomain`/`e.symm` form of `relabelChains`'s component).
-/

@[expose] public section

open CategoryTheory Rep

namespace TateCohomology

universe u

variable {k : Type u} [CommRing k] {H₁ H₂ : Type u} [Group H₁] [Group H₂]
  [Finite H₁] [Finite H₂] [DecidableEq H₁] [DecidableEq H₂]

omit [Finite H₁] [Finite H₂] [DecidableEq H₁] [DecidableEq H₂] in
/-- The underlying set-surjectivity of `e.toMonoidHom` (as `⇑e.toMonoidHom = ⇑e`
definitionally). -/
lemma toMonoidHom_surjective (e : H₁ ≃* H₂) : Function.Surjective ⇑e.toMonoidHom := by
  rw [MulEquiv.coe_toMonoidHom]; exact e.surjective

/-- **The Hom-space relabel equivalence.**  For a group isomorphism
`e : H₁ ≃* H₂`, a `Rep k H₁`-isomorphism `φ : Rep.res e.toMonoidHom X₂ ≅ X₁`
between the `e`-restriction of an `H₂`-module `X₂` and an `H₁`-module `X₁`, and a
coefficient `H₂`-module `B`, the `k`-linear bijection

  `(X₂ ⟶ B) ≃ₗ[k] (X₁ ⟶ Rep.res e.toMonoidHom B)`

sending `f` to `φ.inv ≫ (Rep.resFunctor e.toMonoidHom).map f`.  The inverse uses
`Rep.liftHomOfSurj` (restriction along the surjection `e` is fully faithful), so
no coefficient information is lost.  This is the abstract engine behind every
degreewise component of the group-relabel iso of the complete-standard Hom
complex.
-- blueprint.tex foundations:tate-def (Def. 1.11) — Hom-space relabel equivalence -/
noncomputable def homRelabelEquiv (e : H₁ ≃* H₂) {X₂ : Rep k H₂} {X₁ : Rep k H₁}
    (φ : Rep.res e.toMonoidHom X₂ ≅ X₁) (B : Rep k H₂) :
    (X₂ ⟶ B) ≃ₗ[k] (X₁ ⟶ Rep.res e.toMonoidHom B) where
  toFun f := φ.inv ≫ (Rep.resFunctor e.toMonoidHom).map f
  map_add' f f' := by
    rw [Functor.map_add, Preadditive.comp_add]
  map_smul' r f := by
    rw [Functor.map_smul, Linear.comp_smul, RingHom.id_apply]
  invFun g := Rep.liftHomOfSurj e.toMonoidHom (toMonoidHom_surjective e) (φ.hom ≫ g)
  left_inv f := by
    change Rep.liftHomOfSurj e.toMonoidHom (toMonoidHom_surjective e)
        (φ.hom ≫ φ.inv ≫ (Rep.resFunctor e.toMonoidHom).map f) = f
    rw [Iso.hom_inv_id_assoc]
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.toLinearMap_injective
    rfl
  right_inv g := by
    have hmap : (Rep.resFunctor e.toMonoidHom).map
          (Rep.liftHomOfSurj e.toMonoidHom (toMonoidHom_surjective e) (φ.hom ≫ g))
          = φ.hom ≫ g := by
      apply Rep.hom_ext
      apply Representation.IntertwiningMap.toLinearMap_injective
      rfl
    change φ.inv ≫ (Rep.resFunctor e.toMonoidHom).map
          (Rep.liftHomOfSurj e.toMonoidHom (toMonoidHom_surjective e) (φ.hom ≫ g)) = g
    rw [hmap, Iso.inv_hom_id_assoc]

omit [Finite H₁] [Finite H₂] [DecidableEq H₁] [DecidableEq H₂] in
@[simp] lemma homRelabelEquiv_apply (e : H₁ ≃* H₂) {X₂ : Rep k H₂} {X₁ : Rep k H₁}
    (φ : Rep.res e.toMonoidHom X₂ ≅ X₁) (B : Rep k H₂) (f : X₂ ⟶ B) :
    homRelabelEquiv e φ B f = φ.inv ≫ (Rep.resFunctor e.toMonoidHom).map f := rfl

attribute [local instance] Fintype.ofFinite in
/-- **Degreewise group-relabel component isomorphism of the complete-standard Hom
complex.**  For a group isomorphism `e : H₁ ≃* H₂`, a coefficient module
`B : Rep k H₂`, and `i : ℤ`,

  `(completeStandardHomComplex B).X i`
  `  ≅ (completeStandardHomComplex (Rep.res e.toMonoidHom B)).X i`.

Non-negative degrees `i = (n : ℤ)` use the positive/standard half
(`φ = resDiagCongr e (n+1)`, reindexing `k[H₂^{n+1}] ≅ k[H₁^{n+1}]` along `e`);
strictly-negative degrees `i = Int.negSucc n` use the dual half
(`φ = resDualDiagCongr e n`, the transpose reindexing via `e.symm`).  Built
intrinsically from the resolution relabeling via `homRelabelEquiv`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — degreewise relabel component -/
noncomputable def relabelStandardHomComplexXIso (e : H₁ ≃* H₂) (B : Rep k H₂) : (i : ℤ) →
    (completeStandardHomComplex B).X i
      ≅ (completeStandardHomComplex (Rep.res e.toMonoidHom B)).X i
  | (n : ℕ) => (homRelabelEquiv e (resDiagCongr e (n + 1)) B).toModuleIso
  | Int.negSucc n => (homRelabelEquiv e (resDualDiagCongr e n) B).toModuleIso

attribute [local instance] Fintype.ofFinite in
set_option linter.unusedDecidableInType false in
/-- **The complete-standard differential of the Hom complex, evaluated on an
element.**  For `f : (completeStandardComplex k H).X i ⟶ B` (an element of the
degree-`i` object of the contravariant Hom complex), the Hom differential
`(completeStandardHomComplex B).d i j` sends `f` to the precomposition
`(completeStandardComplex k H).d j i ≫ f`.  This is `linearYoneda`'s
`Linear.leftComp` applied to the opposite resolution differential
`(complex.op).d i j = (complex.d j i).op`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — Hom-complex differential eval -/
lemma completeStandardHomComplex_d_apply {H : Type u} [Group H] [Finite H] [DecidableEq H]
    (B : Rep k H) (i j : ℤ) (f : (completeStandardComplex k H).X i ⟶ B) :
    (ModuleCat.Hom.hom ((completeStandardHomComplex B).d i j)) f
      = (completeStandardComplex k H).d j i ≫ f := by
  change (ModuleCat.Hom.hom
      (((linearYoneda k (Rep k H)).obj B).map
        ((completeStandardResolution k H).complex.op.d i j))) f = _
  rw [HomologicalComplex.op_d]
  rfl

/-- **The degreewise resolution relabel iso**, extracted from the chain-level
`relabelCompleteStandardComplex e` by evaluation at degree `i`.  This is the
uniform component `res((completeStandardComplex k H₂).X i) ≅
(completeStandardComplex k H₁).X i` underlying every degree of the Hom-complex
relabel; on `Int.ofNat n` it is `resDiagCongr e (n+1)` and on `Int.negSucc n` it
is `resDualDiagCongr e n`.
-- blueprint.tex foundations:tate-def (Def. 1.11); tate-cor-res (Prop. 1.20)

Tagged `implicit_reducible`: a transparent wrapper (the degree-`i` evaluation functor applied
to the known iso `relabelCompleteStandardComplex e`), so proofs that see through it are not seams
on our definition (`dashboard/definitions/TateCohomology.relabelResX.json`). -/
@[implicit_reducible]
noncomputable def relabelResX (e : H₁ ≃* H₂) (i : ℤ) :
    Rep.res e.toMonoidHom ((completeStandardComplex k H₂).X i)
      ≅ (completeStandardComplex k H₁).X i :=
  (HomologicalComplex.eval (Rep k H₁) (ComplexShape.down ℤ) i).mapIso
    (relabelCompleteStandardComplex e)

lemma relabelResX_ofNat (e : H₁ ≃* H₂) (n : ℕ) :
    relabelResX (k := k) e (Int.ofNat n) = resDiagCongr (k := k) e (n + 1) := by
  apply Iso.ext
  rfl

attribute [local instance] Fintype.ofFinite in
lemma relabelResX_negSucc (e : H₁ ≃* H₂) (n : ℕ) :
    relabelResX (k := k) e (Int.negSucc n) = resDualDiagCongr (k := k) e n := by
  apply Iso.ext
  rfl

lemma relabelStandardHomComplexXIso_eq (e : H₁ ≃* H₂) (B : Rep k H₂) (i : ℤ) :
    relabelStandardHomComplexXIso e B i
      = (homRelabelEquiv e (relabelResX e i) B).toModuleIso := by
  cases i with
  | ofNat n => rw [relabelResX_ofNat]; rfl
  | negSucc n => rw [relabelResX_negSucc]; rfl

attribute [local instance] Fintype.ofFinite in
/-- **Elementwise form of the degreewise relabel component**, stated in the spelling the
Hom-complex goals carry (`ModuleCat.Hom.hom` applied to an element of
`(completeStandardHomComplex B).X i`): `f ↦ (relabelResX e i).inv ≫ (resFunctor e).map f`.
This is the API consumers rewrite with instead of unfolding `relabelStandardHomComplexXIso`. -/
lemma relabelStandardHomComplexXIso_hom_apply (e : H₁ ≃* H₂) (B : Rep k H₂) (i : ℤ)
    (f : (completeStandardHomComplex B).X i) :
    (ModuleCat.Hom.hom (relabelStandardHomComplexXIso e B i).hom) f
      = ((relabelResX e i).inv ≫ (Rep.resFunctor e.toMonoidHom).map
          (f : (completeStandardComplex k H₂).X i ⟶ B) :
          (completeStandardComplex k H₁).X i ⟶ Rep.res e.toMonoidHom B) := by
  rw [relabelStandardHomComplexXIso_eq]
  exact homRelabelEquiv_apply e (relabelResX e i) B f

attribute [local instance] Fintype.ofFinite in
/-- The strictly-negative component of `relabelStandardHomComplexXIso`, as an equation of
morphisms (the API the negative bridge square rewrites with). -/
lemma relabelStandardHomComplexXIso_negSucc_hom (e : H₁ ≃* H₂) (B : Rep k H₂) (n : ℕ) :
    (relabelStandardHomComplexXIso e B (Int.negSucc n)).hom
      = (homRelabelEquiv e (resDualDiagCongr e n) B).toModuleIso.hom := rfl

attribute [local instance] Fintype.ofFinite in
set_option backward.isDefEq.respectTransparency false in
/-- **Uniform differential-commutation square** for the Hom-complex relabel.  For
any degrees `i j : ℤ`, the degreewise relabel component isos intertwine the Hom
differentials of `completeStandardHomComplex B` (over `H₂`) and
`completeStandardHomComplex (Rep.res e.toMonoidHom B)` (over `H₁`).  The proof
reduces to the chain-map commutation of `relabelCompleteStandardComplex e`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — uniform relabel commutation -/
theorem relabelStandardHomComplexXIso_comm (e : H₁ ≃* H₂) (B : Rep k H₂) (i j : ℤ) :
    (relabelStandardHomComplexXIso e B i).hom
        ≫ (completeStandardHomComplex (Rep.res e.toMonoidHom B)).d i j
      = (completeStandardHomComplex B).d i j
        ≫ (relabelStandardHomComplexXIso e B j).hom := by
  have key : (completeStandardComplex k H₁).d j i ≫ (relabelResX (k := k) e i).inv
      = (relabelResX e j).inv
        ≫ (Rep.resFunctor e.toMonoidHom).map ((completeStandardComplex k H₂).d j i) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (relabelCompleteStandardComplex (k := k) e).hom.comm j i
  refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [relabelStandardHomComplexXIso_hom_apply, relabelStandardHomComplexXIso_hom_apply,
    completeStandardHomComplex_d_apply, completeStandardHomComplex_d_apply]
  rw [Functor.map_comp, ← Category.assoc, key, Category.assoc]

attribute [local instance] Fintype.ofFinite in
/-- **Commutation square in non-negative degrees** (`n ⟶ n+1`).  Instance of the
uniform square `relabelStandardHomComplexXIso_comm` on the positive/standard
half; reduces to commutation of the cochain relabel with the standard
differential.
-- blueprint.tex foundations:tate-def (Def. 1.11) — nonneg relabel commutation -/
theorem relabelStandardHomComplexXIso_comm_nonneg (e : H₁ ≃* H₂) (B : Rep k H₂) (n : ℕ) :
    (relabelStandardHomComplexXIso e B (n : ℤ)).hom
        ≫ (completeStandardHomComplex (Rep.res e.toMonoidHom B)).d (n : ℤ) ((n : ℤ) + 1)
      = (completeStandardHomComplex B).d (n : ℤ) ((n : ℤ) + 1)
        ≫ (relabelStandardHomComplexXIso e B ((n : ℤ) + 1)).hom :=
  relabelStandardHomComplexXIso_comm e B (n : ℤ) ((n : ℤ) + 1)

attribute [local instance] Fintype.ofFinite in
/-- **Commutation square in strictly-negative degrees.**  Instance of the uniform
square on the dual half; reduces to commutation of the chain relabel with the
dual differential.
-- blueprint.tex foundations:tate-def (Def. 1.11) — negative relabel commutation -/
theorem relabelStandardHomComplexXIso_comm_neg (e : H₁ ≃* H₂) (B : Rep k H₂) (n : ℕ) :
    (relabelStandardHomComplexXIso e B (Int.negSucc (n + 1))).hom
        ≫ (completeStandardHomComplex (Rep.res e.toMonoidHom B)).d
            (Int.negSucc (n + 1)) (Int.negSucc n)
      = (completeStandardHomComplex B).d (Int.negSucc (n + 1)) (Int.negSucc n)
        ≫ (relabelStandardHomComplexXIso e B (Int.negSucc n)).hom :=
  relabelStandardHomComplexXIso_comm e B (Int.negSucc (n + 1)) (Int.negSucc n)

attribute [local instance] Fintype.ofFinite in
/-- **Norm-seam commutation square** (`d (-1) 0`).  Instance of the uniform square
at the seam; here the underlying resolution square is the norm-seam invariance
`relabelCompleteSeamSquare` (the relabel analogue of `norm_res`), matched against
`completeStandardComplex.d_zero_negOne` (`= completeSeam k H`).
-- blueprint.tex foundations:tate-def (Def. 1.11) — norm-seam relabel commutation -/
theorem relabelStandardHomComplexXIso_comm_seam (e : H₁ ≃* H₂) (B : Rep k H₂) :
    (relabelStandardHomComplexXIso e B (-1)).hom
        ≫ (completeStandardHomComplex (Rep.res e.toMonoidHom B)).d (-1) 0
      = (completeStandardHomComplex B).d (-1) 0
        ≫ (relabelStandardHomComplexXIso e B 0).hom :=
  relabelStandardHomComplexXIso_comm e B (-1) 0

/-- **Intrinsic group-relabel isomorphism of the complete-standard Hom complex.**
For a group isomorphism `e : H₁ ≃* H₂` and `B : Rep k H₂`, the contravariant
`Hom_H(-, B)` complex over the complete standard resolution of `H₂` is isomorphic,
as a `ℤ`-graded chain complex, to the analogous complex for `Rep.res e.toMonoidHom B`
over `H₁`.  Assembled degreewise from `relabelStandardHomComplexXIso` with the
uniform differential-commutation square `relabelStandardHomComplexXIso_comm`.
Closes `profinite-cohom-18-5-2-1-2-2-1-2-1-1-3-1-1` (deliverable 1).
-- blueprint.tex foundations:tate-def (Def. 1.11) — intrinsic relabel assembly -/
noncomputable def relabelStandardHomComplexIso (e : H₁ ≃* H₂) (B : Rep k H₂) :
    (((linearYoneda k (Rep k H₂)).obj B).mapHomologicalComplex _).obj
        ((completeStandardResolution k H₂).complex.op)
      ≅
    (((linearYoneda k (Rep k H₁)).obj (Rep.res e.toMonoidHom B)).mapHomologicalComplex _).obj
        ((completeStandardResolution k H₁).complex.op) :=
  HomologicalComplex.Hom.isoOfComponents (relabelStandardHomComplexXIso e B)
    (fun i j _ => relabelStandardHomComplexXIso_comm e B i j)

/-- **General `single`-computation for `Rep.diagonalSuccIsoFree`.**  For
`c : Fin (n+1) → H` and `a : k`, the forward map of `k[H^{n+1}] ≅ (Fin n → H) →₀ k[H]`
sends `single c a ↦ single (fun i ↦ (c i.castSucc)⁻¹ * c i.succ) (single (c 0) a)`.
This is the arbitrary-degree version of `diagonalSuccIsoFree_hom_single` (which
handles `n = 0`); the same unfolding through `diagonalSuccIsoTensorTrivial` and
`leftRegularTensorTrivialIsoFree` works uniformly using the general
`Action.diagonalSuccIsoTensorTrivial_hom_hom_apply`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — diagonal↔free single, general degree -/
lemma diagonalSuccIsoFree_hom_single_gen {H : Type u} [Group H] (n : ℕ)
    (c : Fin (n + 1) → H) (a : k) :
    (Rep.diagonalSuccIsoFree k H n).hom.hom (MonoidAlgebra.single c a)
      = Finsupp.single (fun i : Fin n => (c i.castSucc)⁻¹ * c i.succ)
          (MonoidAlgebra.single (c 0) a) := by
  rw [show (MonoidAlgebra.single c a : MonoidAlgebra k (Fin (n + 1) → H))
      = a • MonoidAlgebra.single c (1 : k) by simp]
  rw [Rep.diagonalSuccIsoFree]
  simp only [Iso.trans_hom, Rep.hom_comp, Representation.IntertwiningMap.comp_apply, map_smul]
  change a • (Representation.leftRegularTensorTrivialIsoFree (Fin n → H))
      (((Representation.linearizeOfMulActionIso k H H).toIntertwiningMap.tensor
          (Representation.linearizeTrivialIso k H (Fin n → H)).toIntertwiningMap)
        ((Representation.LinearizeMonoidal.δ (Action.leftRegular H) (Action.trivial H (Fin n → H)))
          ((Representation.linearizeMap (Action.diagonalSuccIsoTensorTrivial H n).hom)
            (MonoidAlgebra.single c (1 : k))))) =
      Finsupp.single (fun i : Fin n => (c i.castSucc)⁻¹ * c i.succ) (MonoidAlgebra.single (c 0) a)
  simp only [Representation.linearizeMap_single,
    Representation.LinearizeMonoidal.δ_apply_single,
    Representation.IntertwiningMap.tensor_apply]
  have h1 : ((ConcreteCategory.hom (Action.diagonalSuccIsoTensorTrivial H n).hom.hom) c).1 = c 0 :=
    congrArg Prod.fst (Action.diagonalSuccIsoTensorTrivial_hom_hom_apply c)
  have h2 : ((ConcreteCategory.hom (Action.diagonalSuccIsoTensorTrivial H n).hom.hom) c).2
      = (fun i : Fin n => (c i.castSucc)⁻¹ * c i.succ) :=
    congrArg Prod.snd (Action.diagonalSuccIsoTensorTrivial_hom_hom_apply c)
  rw [h1, h2]
  change a • (Representation.leftRegularTensorTrivialIsoFree (Fin n → H))
      (MonoidAlgebra.single (c 0) (1 : k) ⊗ₜ[k]
        MonoidAlgebra.single (fun i : Fin n => (c i.castSucc)⁻¹ * c i.succ) (1 : k))
      = Finsupp.single (fun i : Fin n => (c i.castSucc)⁻¹ * c i.succ) (MonoidAlgebra.single (c 0) a)
  rw [Representation.leftRegularTensorTrivialIsoFree_apply_single_tmul_single]
  simp [Finsupp.smul_single]

/-- The degree-`n` component of the bar↔standard comparison inverse is the
`k[H^{n+1}] ≅ (Fin n → H) →₀ k[H]` map `diagonalSuccIsoFree` (definitionally, since
`isoStandardComplex` is `isoOfComponents (λ i, (diagonalSuccIsoFree i).symm)`).
-- blueprint.tex foundations:tate-def (Def. 1.11) -/
lemma barIsoStd_inv_f {H : Type u} [Group H] (n : ℕ) :
    (Rep.barComplex.isoStandardComplex k H).inv.f n = (Rep.diagonalSuccIsoFree k H n).hom := rfl

omit [Finite H₁] [Finite H₂] [DecidableEq H₁] [DecidableEq H₂] in
/-- The degree-`n` cochain relabel component reindexes a cochain along `e`:
`h ↦ (d ↦ h (e ∘ d))`.
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) -/
lemma relabelCochains_f_hom_apply (e : H₁ ≃* H₂) (B : Rep k H₂) (n : ℕ)
    (h : (Fin n → H₂) → B) :
    ((relabelCochains e B).f n).hom h = fun d : Fin n → H₁ => h (fun i => e (d i)) := rfl

/-- Evaluation of the free-lift representation morphism on a `single`-generator:
`freeLift.symm x` sends `single i (single g r) ↦ r • A.ρ g (x i)`. -/
lemma freeLiftLEquiv_symm_apply_single {G : Type u} [Group G] {α : Type u} (A : Rep k G)
    (x : α → A) (i : α) (g : G) (r : k) :
    (ConcreteCategory.hom ((Rep.freeLiftLEquiv k G α A).symm x))
        (Finsupp.single i (MonoidAlgebra.single g r)) = r • A.ρ g (x i) := by
  change (Representation.freeLift A.ρ x) (Finsupp.single i (MonoidAlgebra.single g r)) = _
  rw [Representation.freeLift_single_single]

omit [Finite H₁] [Finite H₂] [DecidableEq H₁] [DecidableEq H₂] in
/-- Applying `(resFunctor e).map p` on an element equals applying `p` (restriction
is transparent on underlying maps, `Rep.res_map_hom_toLinearMap`). -/
lemma resFunctor_map_concrete {X Y : Rep k H₂} (e : H₁ ≃* H₂) (p : X ⟶ Y) (v : X) :
    (ConcreteCategory.hom ((resFunctor e.toMonoidHom).map p)) v = (ConcreteCategory.hom p) v := rfl

attribute [local instance] Fintype.ofFinite in
/-- `tateComplexStandardXIso` in non-negative degrees, elementwise and in the spelling the
bridge goals carry: a cochain `h` goes to `diagonalSuccIsoFree ≫ freeLift.symm h`. -/
lemma tateComplexStandardXIso_hom_ofNat_apply {H : Type u} [Group H] [Finite H] [DecidableEq H]
    (B : Rep k H) (n : ℕ) (h : (Fin n → H) → B) :
    (ModuleCat.Hom.hom (tateComplexStandardXIso B (Int.ofNat n)).hom) h
      = (Rep.diagonalSuccIsoFree k H n).hom ≫ (Rep.freeLiftLEquiv k H (Fin n → H) B).symm h :=
  rfl

/-- `relabelStandardHomComplexXIso` in non-negative degrees, elementwise, on a morphism out of
`Rep.diagonal k H₂ (n + 1)` (the spelling `tateComplexStandardXIso_hom_ofNat_apply` produces):
`f ↦ (resDiagCongr e (n + 1)).inv ≫ (resFunctor e).map f`. -/
lemma relabelStandardHomComplexXIso_hom_ofNat_apply (e : H₁ ≃* H₂) (B : Rep k H₂) (n : ℕ)
    (f : Rep.diagonal k H₂ (n + 1) ⟶ B) :
    (ModuleCat.Hom.hom (relabelStandardHomComplexXIso e B (Int.ofNat n)).hom) f
      = (resDiagCongr e (n + 1)).inv ≫ (Rep.resFunctor e.toMonoidHom).map f := rfl

omit [DecidableEq H₁] [DecidableEq H₂] in
/-- `relabelTate` in non-negative degrees, elementwise and in the spelling the bridge goals
carry: `h ↦ (d ↦ h (e ∘ d))` (`relabelCochains_f_hom_apply` through `relabelTate`). -/
lemma relabelTate_f_ofNat_apply (e : H₁ ≃* H₂) (B : Rep k H₂) (n : ℕ)
    (h : (Fin n → H₂) → B) :
    (ModuleCat.Hom.hom ((relabelTate e B).f (Int.ofNat n))) h
      = fun d : Fin n → H₁ => h (fun i => e (d i)) := rfl

/-- `freeLiftLEquiv_symm_apply_single` with the `Rep.Hom.hom` coercion the generator goals
carry (after `Rep.hom_comp_toLinearMap`). -/
lemma freeLiftLEquiv_symm_hom_single {G : Type u} [Group G] {α : Type u} (A : Rep k G)
    (x : α → A) (i : α) (g : G) (r : k) :
    (Rep.Hom.hom ((Rep.freeLiftLEquiv k G α A).symm x))
        (Finsupp.single i (MonoidAlgebra.single g r)) = r • A.ρ g (x i) :=
  freeLiftLEquiv_symm_apply_single A x i g r

attribute [local instance] Fintype.ofFinite in
set_option backward.isDefEq.respectTransparency false in
/-- **Degreewise compatibility square, non-negative degrees.**  In degree
`(n : ℤ)` the Tate/complete-standard bridge `tateComplexStandardXIso` intertwines
the intrinsic Hom-complex relabel `relabelStandardHomComplexXIso` with the
cochain relabel component `(relabelTate e B).f (n:ℤ) = (relabelCochains e B).f n`.
Reduces to the positive bridge `inhomogeneousCochainsStandardHomIso` under the
cochain relabel `LinearEquiv.funCongrLeft`.
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — relabel square, nonneg -/
theorem tateComplexStandardHomIso_relabel_square_nonneg (e : H₁ ≃* H₂) (B : Rep k H₂)
    (n : ℕ) :
    (tateComplexStandardXIso B (Int.ofNat n)).hom
        ≫ (relabelStandardHomComplexXIso e B (Int.ofNat n)).hom
      = (relabelTate e B).f (Int.ofNat n)
        ≫ (tateComplexStandardXIso (Rep.res e.toMonoidHom B) (Int.ofNat n)).hom := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (h : (Fin n → H₂) → B) => ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [tateComplexStandardXIso_hom_ofNat_apply, relabelStandardHomComplexXIso_hom_ofNat_apply,
    relabelTate_f_ofNat_apply, tateComplexStandardXIso_hom_ofNat_apply]
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  refine MonoidAlgebra.lhom_ext' fun (c : Fin (n + 1) → H₁) => LinearMap.ext_ring ?_
  simp only [Rep.hom_comp_toLinearMap, LinearMap.comp_apply, MonoidAlgebra.lsingle_apply,
    Rep.resMap_hom_toLinearMap,
    Representation.IntertwiningMap.toLinearMap_apply]
  rw [resDiagCongr_inv_single, diagonalSuccIsoFree_hom_single_gen,
    diagonalSuccIsoFree_hom_single_gen]
  simp only [relabelPi_symm_apply]
  rw [freeLiftLEquiv_symm_hom_single, freeLiftLEquiv_symm_hom_single, one_smul, one_smul]
  rw [coe_res_obj_ρ', MulEquiv.coe_toMonoidHom]
  simp only [map_mul, map_inv]

attribute [local instance] Fintype.ofFinite in
-- Length (~42 lines): necessary as written — it reduces the square to `Finsupp`/`single`
-- generators through three spellings (`dualHomChainsXEquiv`, `relabelChains`, `resDualDiagCongr`).
-- Extractable: the `hGF` identification of `relabelChains` with `Finsupp.mapDomain (relabelPi e n)`
-- is a natural `relabelChains_f_apply` lemma for `TateGroupIso` (not done here: it would edit a
-- landed module for one consumer). Strategy is not circular; no earlier construction is wrong.
set_option backward.isDefEq.respectTransparency false in
/-- **Degreewise compatibility square, strictly-negative degrees.**  In degree
`Int.negSucc n` the Tate/complete-standard bridge `tateComplexStandardXIso`
intertwines the intrinsic Hom-complex relabel `relabelStandardHomComplexXIso`
with the chain relabel component
`(relabelTate e B).f (Int.negSucc n) = (relabelChains e B).f n`.  Reduces to the
dual bridge under the chain relabel `Finsupp.mapDomain`.
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — relabel square, neg -/
theorem tateComplexStandardHomIso_relabel_square_neg (e : H₁ ≃* H₂) (B : Rep k H₂)
    (n : ℕ) :
    (tateComplexStandardXIso B (Int.negSucc n)).hom
        ≫ (relabelStandardHomComplexXIso e B (Int.negSucc n)).hom
      = (relabelTate e B).f (Int.negSucc n)
        ≫ (tateComplexStandardXIso (Rep.res e.toMonoidHom B) (Int.negSucc n)).hom := by
  have hL : (tateComplexStandardXIso B (Int.negSucc n)).hom
      = (dualHomChainsXIso B n).symm.hom := rfl
  have hR : (tateComplexStandardXIso (Rep.res e.toMonoidHom B) (Int.negSucc n)).hom
      = (dualHomChainsXIso (Rep.res e.toMonoidHom B) n).symm.hom := rfl
  have htate : (relabelTate e B).f (Int.negSucc n) = (relabelChains e B).f n := rfl
  rw [hL, hR, relabelStandardHomComplexXIso_negSucc_hom, htate]
  refine ModuleCat.hom_ext (LinearMap.ext fun F => ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom]
  change homRelabelEquiv e (resDualDiagCongr e n) B ((dualHomChainsXEquiv B n).symm F)
    = (dualHomChainsXEquiv (Rep.res e.toMonoidHom B) n).symm
        ((ModuleCat.Hom.hom ((relabelChains e B).f n)) F)
  rw [homRelabelEquiv_apply, dualHomChainsXEquiv_symm_apply, dualHomChainsXEquiv_symm_apply]
  -- rewrite the relabelChains component and `resDualDiagCongr` inverse.
  have hGF : (ModuleCat.Hom.hom ((relabelChains e B).f n)) F
      = Finsupp.mapDomain (relabelPi e n) F := by
    have hEq : (relabelChains e B).f n =
        (Finsupp.mapDomain.linearEquiv B.V k (relabelPi e n)).toModuleIso.hom := by
      apply ModuleCat.hom_ext
      simp only [relabelChains, groupHomology.chainsMap_f,
        resSymmResHom_hom_toLinearMap, Finsupp.mapRange.linearMap_id]
      rfl
    rw [hEq]; rfl
  rw [hGF, Iso.inv_comp_eq, resDualDiagCongr_hom, Functor.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  -- Core identity on the permutation modules `ofMulAction k H₁ (Fin (n+1) → H₁)`.
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  refine MonoidAlgebra.lhom_ext' fun (d : Fin (n + 1) → H₂) => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Rep.hom_comp_toLinearMap, MonoidAlgebra.lsingle_apply,
    Rep.resMap_hom_toLinearMap, Representation.IntertwiningMap.toLinearMap_apply]
  rw [resDiagCongr_hom_single, diagonalHomEquiv_symm_apply, diagonalHomEquiv_symm_apply]
  simp only [relabelPi_apply]
  have harg : (fun i => (e.symm (d i.castSucc))⁻¹ * e.symm (d i.succ))
      = relabelPi e n (fun i => (d i.castSucc)⁻¹ * d i.succ) := by
    funext i
    simp only [relabelPi_apply, map_mul, map_inv]
  rw [harg, Finsupp.mapDomain_apply_of_injective (relabelPi e n).injective]
  -- the two representations agree: `(res e B).ρ (e.symm (d 0)) = B.ρ (d 0)`.
  rw [Rep.of_ρ]
  simp only [MonoidHom.coe_comp, Function.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]

attribute [local instance] Fintype.ofFinite in
/-- **Compatibility square: `relabelTateIso` intertwines with
`relabelStandardHomComplexIso` through `tateComplexStandardHomIso`.**  For a group
isomorphism `e : H₁ ≃* H₂` and `B : Rep k H₂`,

  `(tateComplexStandardHomIso B).hom ≫ (relabelStandardHomComplexIso e B).hom`
  `  = (relabelTateIso e B).hom ≫ (tateComplexStandardHomIso (Rep.res e.toMonoidHom B)).hom`.

Proved degreewise via `HomologicalComplex.hom_ext`: the two ends are chain
isomorphisms `tateComplex B ≅ completeStandardHomComplex (Rep.res e.toMonoidHom B)`
over `H₁`, so the identity splits into per-degree component identities, discharged
by `tateComplexStandardHomIso_relabel_square_nonneg` (non-negative degrees) and
`tateComplexStandardHomIso_relabel_square_neg` (strictly-negative degrees).
Deliverable 2 of `profinite-cohom-18-5-2-1-2-2-1-2-1-1-3-1`.
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — relabel compatibility square -/
theorem tateComplexStandardHomIso_relabel_square (e : H₁ ≃* H₂) (B : Rep k H₂) :
    (tateComplexStandardHomIso B).hom ≫ (relabelStandardHomComplexIso e B).hom
      = (relabelTateIso e B).hom
        ≫ (tateComplexStandardHomIso (Rep.res e.toMonoidHom B)).hom := by
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  simp only [HomologicalComplex.comp_f, tateComplexStandardHomIso,
    relabelStandardHomComplexIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    relabelTateIso, asIso_hom]
  cases i with
  | ofNat n => exact tateComplexStandardHomIso_relabel_square_nonneg e B n
  | negSucc n => exact tateComplexStandardHomIso_relabel_square_neg e B n

attribute [local instance] Fintype.ofFinite in
set_option backward.isDefEq.respectTransparency false in
/-- **Compatible-pair compatibility square through `tateComplexStandardHomIso`.**
For a group isomorphism `e : H₁ ≃* H₂`, `A : Rep k H₁`, `B : Rep k H₂`, and a
compatible coefficient isomorphism `φ : Rep.res e.toMonoidHom B ≅ A`, the
compatible-pair Tate chain iso `tateComplexIsoOfCompatiblePair e φ` intertwines,
through `tateComplexStandardHomIso B` / `tateComplexStandardHomIso A`, with the
relabel iso of the Hom complexes over the standard complete resolutions:
first the intrinsic group-relabel `relabelStandardHomComplexIso e B`, then the
coefficient map induced by `φ` (postcomposition `linearYoneda.map φ.hom`).

Proof: splice the group-relabel half `tateComplexStandardHomIso_relabel_square`
(for `relabelTateIso e B`) with the coefficient half
`tateComplexStandardHomIso_naturality` (over `H₁`, applied to `φ.hom`).
Instantiating `e := compatiblePairSubEquiv e H₂` and `φ := compatiblePairSubCoeffIso e φ H₂`
gives the subgroup-level statement of `profinite-cohom-18-5-2-1-2-2-1-2-1-1-3`.
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20) -/
theorem tateComplexStandardHomIso_compatiblePair_square (e : H₁ ≃* H₂)
    {A : Rep k H₁} {B : Rep k H₂} (φ : Rep.res e.toMonoidHom B ≅ A) :
    (tateComplexStandardHomIso B).hom
        ≫ (relabelStandardHomComplexIso e B).hom
        ≫ (NatTrans.mapHomologicalComplex
              ((linearYoneda k (Rep k H₁)).map φ.hom) _).app
            ((completeStandardResolution k H₁).complex.op)
      = (tateComplexIsoOfCompatiblePair e φ).hom
        ≫ (tateComplexStandardHomIso A).hom := by
  rw [tateComplexIsoOfCompatiblePair, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, tateComplexStandardHomIso_relabel_square e B, Category.assoc]
  exact congrArg (fun m => (relabelTateIso e B).hom ≫ m)
    (tateComplexStandardHomIso_naturality φ.hom).symm

end TateCohomology
