/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.FiniteReciprocity.NaturalityGroupIso
import CFT.ClassFormations.CofinalLayerHomTNNonposRecon
import CFT.ClassFormations.FiniteNakayamaTatePontryaginNat

/-!
# Part 6: general-coefficient group-iso naturality of the Nakayama–Tate pairing

This file generalises the `A = Zrep`, `i = 0` results of
`CFT.FiniteReciprocity.NaturalityGroupIso`
(`evalPairing_compatiblePair_groupIso`,
`nakayamaPairing_zrep_compatiblePair_groupIso`) to **arbitrary** coefficients
`A : Rep ℤ G` and degree `i`, as needed by the residual `(G/U)/N ↔ G/U`
collapse (`dual-4-3-1-3-1-3-1-3`).

Setting: a group isomorphism `e : G₁ ≃* G₂` of finite groups, coefficient
representations `A₁ : Rep ℤ G₁`, `A₂ : Rep ℤ G₂`, `C₁ : Rep ℤ G₁`,
`C₂ : Rep ℤ G₂`, and compatible coefficient isos
`φB : A₁ ≅ Rep.res e A₂`, `φC : C₁ ≅ Rep.res e C₂`.

## Main results

* `ihomResGen e φB φC : (Rep.ihom A₁).obj C₁ ≅ Rep.res e ((Rep.ihom A₂).obj C₂)`
  — the internal-hom relabel, the general-`A` analog of `ihomRes` (which is only
  defined for `A = Zrep` via `evalZC`).  Built from `φB` and `φC` through the
  covariant/contravariant internal-hom transports (`(Rep.ihom _).mapIso`,
  `CFT.ClassFormations.ihomPreIso`) and the `res`/`ihom` reconciliation
  `CFT.ClassFormations.resIhomIso`.  Its inverse acts on a hom `f` by
  `f ↦ φC⁻¹ ∘ f ∘ φB` (`ihomResGen_inv_eq`).
* `evalPairing_gen_compatiblePair_groupIso` (general `A`) — the `cupCoeff` square
  feeding `CFT.Cup.tateCup_compatiblePair` for the evaluation pairing
  `evalPairing A C`.  On a pure tensor `f ⊗ₜ a` both sides send it to
  `φC⁻¹ (f a)`.
* `nakayamaPairing_compatiblePair_groupIso` (general `A`, `i`) — the relabel
  square for `nakayamaPairing C A i`, obtained by unfolding `nakayamaPairing`
  to `CFT.Cup.tateCup` and applying `CFT.Cup.tateCup_compatiblePair … i (2 - i)`
  with the evaluation-pairing square above as its `hφ`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
  CFT.Foundations CFT.TateNakayama

namespace CFT.FiniteReciprocity

variable {G₁ G₂ : Type} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
  [DecidableEq G₁] [DecidableEq G₂]

/-- **General-coefficient internal-hom relabel.**  For a group iso
`e : G₁ ≃* G₂` and compatible coefficient isos `φB : A₁ ≅ Rep.res e A₂`,
`φC : C₁ ≅ Rep.res e C₂`, the induced iso on the internal-hom coefficient
`Hom(A, C)`:
    `(Rep.ihom A₁).obj C₁ ≅ Rep.res e ((Rep.ihom A₂).obj C₂)`.

This is the general-`A` analog of `ihomRes` (the `A = Zrep` case, built via
`evalZC`).  It is assembled from the covariant transport `(Rep.ihom A₁).mapIso φC`
(second argument `C`), the contravariant transport
`CFT.ClassFormations.ihomPreIso φB` (first argument `A`), and the `res`/`ihom`
reconciliation `CFT.ClassFormations.resIhomIso` (which peels `Rep.res e` past the
internal hom). -/
-- blueprint.tex thm:finrec-nakayama-map (internal-hom relabel, general A)
-- `@[implicit_reducible]`: transparent wrapper, an iso composite of three known isos
-- (PORT_STANDARD.md rule 2).
@[implicit_reducible] noncomputable def ihomResGen (e : G₁ ≃* G₂)
    {A₁ : Rep ℤ G₁} {A₂ : Rep ℤ G₂} {C₁ : Rep ℤ G₁} {C₂ : Rep ℤ G₂}
    (φB : A₁ ≅ Rep.res e.toMonoidHom A₂) (φC : C₁ ≅ Rep.res e.toMonoidHom C₂) :
    (Rep.ihom A₁).obj C₁ ≅ Rep.res e.toMonoidHom ((Rep.ihom A₂).obj C₂) :=
  (Rep.ihom A₁).mapIso φC
    ≪≫ (CFT.ClassFormations.ihomPreIso φB (Rep.res e.toMonoidHom C₂)).symm
    ≪≫ (CFT.ClassFormations.resIhomIso (k := ℤ) e.toMonoidHom A₂ C₂).symm

omit [Finite G₁] [Finite G₂] [DecidableEq G₁] [DecidableEq G₂] in
/-- **Categorical factorization of `(ihomResGen e φB φC)⁻¹`.**  The inverse of the
internal-hom relabel factors, in `Rep ℤ G₁`, through the three transports it is
built from: `resIhomIso.hom` (peel `Rep.res e` inside the internal hom),
`ihomPreIso φB` (contravariant first-argument transport), and
`(Rep.ihom A₁).mapIso φC.symm` (covariant second-argument transport).  On an
underlying hom `f : A₂.V →ₗ C₂.V` this acts by `f ↦ φC⁻¹ ∘ f ∘ φB`. -/
-- blueprint.tex thm:finrec-nakayama-map (internal-hom relabel action)
lemma ihomResGen_inv_eq (e : G₁ ≃* G₂)
    {A₁ : Rep ℤ G₁} {A₂ : Rep ℤ G₂} {C₁ : Rep ℤ G₁} {C₂ : Rep ℤ G₂}
    (φB : A₁ ≅ Rep.res e.toMonoidHom A₂) (φC : C₁ ≅ Rep.res e.toMonoidHom C₂) :
    (ihomResGen e φB φC).inv
      = (CFT.ClassFormations.resIhomIso (k := ℤ) e.toMonoidHom A₂ C₂).hom
          ≫ (CFT.ClassFormations.ihomPreIso φB (Rep.res e.toMonoidHom C₂)).hom
          ≫ ((Rep.ihom A₁).mapIso φC.symm).hom := by
  simp only [ihomResGen, Iso.trans_inv]
  rfl

omit [Finite G₁] [Finite G₂] [DecidableEq G₁] [DecidableEq G₂] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **General-coefficient group-iso compatibility of the evaluation pairing.**
The `cupCoeff` square feeding `CFT.Cup.tateCup_compatiblePair` for arbitrary
coefficients `A`: the evaluation pairing `evalPairing A C : Hom(A,C) ⊗ A ⟶ C`
is compatible with the change-of-group relabel `e : G₁ ≃* G₂` and the shared
coefficient isos `φA := (ihomResGen e φB φC).symm`, `φB' := φB.symm`,
`φC' := φC.symm`.

On a pure tensor `f ⊗ₜ a` both sides send it to `φC⁻¹ (f a)`: the `cupCoeff`
applies the two coefficient maps factorwise and `evalPairing` then evaluates,
while `ihomResGen⁻¹` conjugates `f` by `φB`/`φC⁻¹` (`ihomResGen_inv_eq`),
and the `φB`/`φB⁻¹` round-trip on the argument cancels. -/
-- blueprint.tex thm:finrec-nakayama-map (evalPairing compatibility, general A)
lemma evalPairing_gen_compatiblePair_groupIso (e : G₁ ≃* G₂)
    {A₁ : Rep ℤ G₁} {A₂ : Rep ℤ G₂} {C₁ : Rep ℤ G₁} {C₂ : Rep ℤ G₂}
    (φB : A₁ ≅ Rep.res e.toMonoidHom A₂) (φC : C₁ ≅ Rep.res e.toMonoidHom C₂) :
    CFT.Cup.cupCoeff e.toMonoidHom ((Rep.ihom A₂).obj C₂) A₂
        ((Rep.ihom A₁).obj C₁) A₁
        (ihomResGen e φB φC).symm.hom φB.symm.hom
      ≫ CFT.Cup.evalPairing A₁ C₁
     = (Rep.resFunctor e.toMonoidHom).map (CFT.Cup.evalPairing A₂ C₂)
      ≫ φC.symm.hom := by
  -- Length (~50 lines, half comments and ten `Rep.hV2` pins): necessary at this API. The
  -- pins are load-bearing (without them: "synthesized type class instance is not
  -- definitionally equal"); no general lemma to extract beyond the existing element-level
  -- API (`cupCoeff_hom_tmul`, `evalPairing_hom_tmul`, `ihom*_hom_hom_apply`,
  -- `resIhomIso_hom_hom_apply`). Strategy direct (ext to pure tensors), not circular.
  -- `erw` kept where `rw` fails: `evalPairing_hom_tmul` is typed on `A ⟹ C`, the goal on
  -- `(Rep.ihom A).obj C` (`rw`: instance mismatch); `ihom_mapIso_hom_hom_apply` /
  -- `ihomPreIso_hom_hom_apply` state their LHS through `show … from`, which elaborates to a
  -- `have` (`rw`: pattern not found); `Rep.hom_comp` on the `Rep.resFunctor` map (`rw`:
  -- pattern not found).
  -- Reduce to the underlying pure-tensor identity `f ⊗ₜ a ↦ φC⁻¹ (f a)`.
  -- `cupCoeff_hom_tmul` factors the coefficient maps, `evalPairing_hom_tmul`
  -- evaluates on both sides, and `ihomResGen_inv_eq` characterizes the
  -- internal-hom relabel as `f ↦ φC⁻¹ ∘ f ∘ φB`, so the `φB`/`φB⁻¹` round-trip
  -- on the argument cancels.
  -- Pin the `Rep`-carried `ℤ`-modules (`.hV2`) on the internal-hom / coefficient
  -- carriers so the element-level rewrites do not synthesize the
  -- `AddCommGroup.toIntModule` diamond on the restricted internal-hom carrier.
  let : Module ℤ (↑A₁ : Type) := A₁.hV2
  let : Module ℤ (↑A₂ : Type) := A₂.hV2
  let : Module ℤ (↑C₁ : Type) := C₁.hV2
  let : Module ℤ (↑C₂ : Type) := C₂.hV2
  let : Module ℤ (↑((Rep.ihom A₂).obj C₂) : Type) := ((Rep.ihom A₂).obj C₂).hV2
  let : Module ℤ (↑((Rep.ihom A₁).obj C₁) : Type) := ((Rep.ihom A₁).obj C₁).hV2
  let : Module ℤ (↑(Rep.res e.toMonoidHom ((Rep.ihom A₂).obj C₂)) : Type) :=
    (Rep.res e.toMonoidHom ((Rep.ihom A₂).obj C₂)).hV2
  let : Module ℤ
      (↑((Rep.ihom (Rep.res e.toMonoidHom A₂)).obj (Rep.res e.toMonoidHom C₂)) : Type) :=
    ((Rep.ihom (Rep.res e.toMonoidHom A₂)).obj (Rep.res e.toMonoidHom C₂)).hV2
  let : Module ℤ (↑((Rep.ihom A₁).obj (Rep.res e.toMonoidHom C₂)) : Type) :=
    ((Rep.ihom A₁).obj (Rep.res e.toMonoidHom C₂)).hV2
  let : Module ℤ
      (↑((Rep.resFunctor e.toMonoidHom).obj
          (MonoidalCategory.tensorObj ((Rep.ihom A₂).obj C₂) A₂)) : Type) :=
    ((Rep.resFunctor e.toMonoidHom).obj
      (MonoidalCategory.tensorObj ((Rep.ihom A₂).obj C₂) A₂)).hV2
  -- Rewrite the internal-hom relabel coefficient to its categorical factorization
  -- `f ↦ φC⁻¹ ∘ f ∘ φB` (`ihomResGen_inv_eq`).
  rw [Iso.symm_hom, ihomResGen_inv_eq]
  apply Rep.hom_ext
  refine Representation.IntertwiningMap.ext (TensorProduct.ext' fun f a => ?_)
  -- Split the two outer composites into element-level applications, reducing the
  -- `res`-map on the RHS and the `cupCoeff` factorwise on the pure tensor.
  simp only [Rep.hom_comp_toLinearMap, LinearMap.comp_apply]
  rw [CFT.Cup.cupCoeff_hom_tmul]
  -- LHS: evaluate `evalPairing A₁ C₁` on the pure tensor, then unfold the relabelled hom
  -- `φC⁻¹ ∘ f ∘ φB` applied at the round-tripped argument `φB⁻¹ a`.
  erw [CFT.Cup.evalPairing_hom_tmul (k := ℤ) A₁ C₁]
  simp only [Rep.hom_comp_toLinearMap, LinearMap.comp_apply,
    Representation.IntertwiningMap.toLinearMap_apply]
  erw [CFT.ClassFormations.ihom_mapIso_hom_hom_apply,
    CFT.ClassFormations.ihomPreIso_hom_hom_apply]
  -- LHS: `resIhomIso.hom` is the identity on the underlying vector (`LinearEquiv.refl`).
  rw [CFT.ClassFormations.resIhomIso_hom_hom_apply]
  -- LHS: `φB`/`φB⁻¹` round-trip on the argument cancels (`φB.inv_hom_id`).
  have hb : (Rep.Hom.hom φB.hom).toLinearMap ((Rep.Hom.hom φB.symm.hom) a) = a := by
    rw [Representation.IntertwiningMap.toLinearMap_apply]
    exact Iso.inv_hom_id_apply φB a
  rw [hb]
  -- RHS: split `res(evalPairing A₂ C₂) ⪰ φC⁻¹` and evaluate `evalPairing A₂ C₂`.
  erw [Rep.hom_comp]
  rw [Representation.IntertwiningMap.comp_apply]
  erw [CFT.Cup.evalPairing_hom_tmul (k := ℤ) A₂ C₂]
  rw [Representation.IntertwiningMap.toLinearMap_apply]

omit [DecidableEq G₁] [DecidableEq G₂] in
/-- **General-coefficient, general-degree group-iso relabel square of
`nakayamaPairing`.**  The Tate–Nakayama cup pairing `nakayamaPairing C A i`
(`= tateCup ((ihom A).obj C) A C (evalPairing A C) i (2 - i)`) relabels across a
group iso `e : G₁ ≃* G₂` by conjugation with the three degree-wise
`tateCohomologyIsoOfCompatiblePair` isos built from the coefficient isos
`φA := (ihomResGen e φB φC).symm`, `φB' := φB.symm`, `φC' := φC.symm`.

Proof: unfold `nakayamaPairing` to `CFT.Cup.tateCup` and apply
`CFT.Cup.tateCup_compatiblePair … i (2 - i)` with the `cupCoeff` compatibility
`evalPairing_gen_compatiblePair_groupIso` as its `hφ`. -/
-- blueprint.tex thm:finrec-nakayama-map (nakayamaPairing group-iso relabel, general A, i)
lemma nakayamaPairing_compatiblePair_groupIso (e : G₁ ≃* G₂)
    {A₁ : Rep ℤ G₁} {A₂ : Rep ℤ G₂} {C₁ : Rep ℤ G₁} {C₂ : Rep ℤ G₂}
    (φB : A₁ ≅ Rep.res e.toMonoidHom A₂) (φC : C₁ ≅ Rep.res e.toMonoidHom C₂)
    (i : ℤ) :
    nakayamaPairing C₁ A₁ i
      = MonoidalCategory.tensorHom
            (Foundations.tateCohomologyIsoOfCompatiblePair e
              (ihomResGen e φB φC).symm i).inv
            (Foundations.tateCohomologyIsoOfCompatiblePair e φB.symm (2 - i)).inv
        ≫ nakayamaPairing C₂ A₂ i
          ≫ (Foundations.tateCohomologyIsoOfCompatiblePair e φC.symm (i + (2 - i))).hom := by
  rw [nakayamaPairing, nakayamaPairing]
  exact CFT.Cup.tateCup_compatiblePair e
    ((Rep.ihom A₂).obj C₂) A₂ C₂
    ((Rep.ihom A₁).obj C₁) A₁ C₁
    (ihomResGen e φB φC).symm φB.symm φC.symm
    (CFT.Cup.evalPairing A₂ C₂) (CFT.Cup.evalPairing A₁ C₁)
    (evalPairing_gen_compatiblePair_groupIso e φB φC) i (2 - i)

end CFT.FiniteReciprocity
