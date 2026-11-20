/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers

public import CFT.RepresentationTheory.Homological.ContCohomology.ModuleColimit

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Basic

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Cohomology

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.ChangeOfGroup


/-!
# Part 7: tensor coefficients for the profinite cup product (`profinite-cohom:functor-limit` (d))

This module builds the *definitional* infrastructure that clause (d) of the
blueprint proposition `\label{profinite-cohom:functor-limit}` is stated against:
the profinite cup product on discrete `G`-modules `A, B` as the colimit, over the
**diagonal** filtered system of open normal `U ⊴ G`, of the finite-layer cups
`Hᵖ(G/U, A^U) × Hᵍ(G/U, B^U) → Hᵖ⁺ᵍ(G/U, A^U ⊗ B^U)` (`cup:cochain`), composed
with the canonical coefficient map `A^U ⊗ B^U → (A ⊗ B)^U` into the fixed points
of the tensor product.

## Main definitions

* The tensor of discrete `G`-modules is Mathlib's monoidal `A ⊗ B` on `Rep k G`
  (the same object `cup:cochain` in `CFT/Cup/Basic.lean` uses); we do **not**
  redefine it.

* `ContinuousCohomology.tensorCoeff A B U` — the **canonical coefficient map**
  `A^U ⊗ B^U ⟶ (A ⊗ B)^U`, a morphism of `G ⧸ U`-representations sending the
  invariant pure tensor `a ⊗ b` (with `a ∈ A^U`, `b ∈ B^U`) to the invariant
  vector `a ⊗ b` of `(A ⊗ B)^U`.
  -- blueprint.tex profinite-cohom:functor-limit (d) (coefficient map `A^U⊗B^U→(A⊗B)^U`)

## Deferred (child tasks)

The remaining clause-(d) definitional pieces are split out because each needs a
body of theory beyond the layer-level coefficient map:

* the diagonal finite-layer coefficient system `U ↦ A^U ⊗ B^U` with its
  inflation transition maps (built from `fixedIncl` on each factor and the
  monoidality of restriction), and the compatibility of `tensorCoeff` with those
  transitions — task `profinite-cohom-1-3-4-1-2`;
* the identification `A ⊗ B = varinjlim_U (A^U ⊗ B^U)` is stated below
  (`isColimit_tensorCoeffCocone`); its colimit-exactness proof (tensor commutes
  with the filtered colimits `A = varinjlim_U A^U`, `B = varinjlim_U B^U`) is
  deferred to task `profinite-cohom-1-3-4-1-3-1`.

## Reuse

`Rep.quotientToInvariants`, `canonicalInf`, `fixedIncl`, `finiteLayerSystem` from
`CFT/ProfiniteCohomology/FiniteLayers.lean`; the monoidal `⊗` and `tensor_ρ` /
`tprod_apply` from `Mathlib/RepresentationTheory/Rep/Basic.lean`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Rep Representation TensorProduct

namespace ContinuousCohomology

universe u

section Coeff

variable {k G : Type u} [CommRing k] [Group G] (A B : Rep k G) (U : Subgroup G) [U.Normal]

/-- The underlying `k`-linear map `A^U ⊗ B^U → A ⊗ B` of the coefficient map: the
tensor of the two inclusions `A^U ↪ A`, `B^U ↪ B`. -/
-- blueprint.tex profinite-cohom:functor-limit (d) (underlying map of `A^U⊗B^U→(A⊗B)^U`)
@[implicit_reducible]
noncomputable def tensorCoeffLin :
    (Rep.quotientToInvariants A U).V ⊗[k] (Rep.quotientToInvariants B U).V →ₗ[k]
        (A ⊗ B : Rep k G).V :=
  TensorProduct.map (invariants (A.ρ.comp U.subtype)).subtype
    (invariants (B.ρ.comp U.subtype)).subtype

variable {A B U}

/-- The coefficient map lands in the `U`-invariants of `A ⊗ B`: a tensor of
`U`-invariant vectors is `U`-invariant in `A ⊗ B`. -/
-- blueprint.tex profinite-cohom:functor-limit (d) (`A^U⊗B^U` maps into `(A⊗B)^U`)
theorem tensorCoeffLin_mem_invariants (x : (Rep.quotientToInvariants A U).V ⊗[k]
    (Rep.quotientToInvariants B U).V) :
    tensorCoeffLin A B U x ∈ invariants ((A ⊗ B : Rep k G).ρ.comp U.subtype) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [mem_invariants]
    intro s
    change (A ⊗ B : Rep k G).ρ (s : G) (a.val ⊗ₜ[k] b.val) = a.val ⊗ₜ[k] b.val
    rw [tensor_ρ, tprod_apply, TensorProduct.map_tmul,
      show (A.ρ (s : G)) a.val = a.val from a.property s, show (B.ρ (s : G)) b.val = b.val from
          b.property s]
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

end Coeff

section Coeff

variable {k G : Type u} [CommRing k] [Group G] (A B : Rep k G) (U : Subgroup G) [U.Normal]

/-- The **canonical coefficient map** `A^U ⊗ B^U ⟶ (A ⊗ B)^U`, a morphism of
`G ⧸ U`-representations. On invariant pure tensors it is
`(a, b) ↦ a ⊗ b`, with the coefficient module of the target the fixed points
`(A ⊗ B)^U` of the tensor product. This is the map through which the finite-layer
cup `Hᵖ(G/U,A^U) × Hᵍ(G/U,B^U) → Hᵖ⁺ᵍ(G/U,A^U⊗B^U)` factors before inflation to
`Hᵖ⁺ᵍ(G, A⊗B)`. -/
-- blueprint.tex profinite-cohom:functor-limit (d) (coefficient map `A^U⊗B^U→(A⊗B)^U`)
noncomputable def tensorCoeff :
    (Rep.quotientToInvariants A U ⊗ Rep.quotientToInvariants B U) ⟶
      Rep.quotientToInvariants (A ⊗ B : Rep k G) U :=
  Rep.ofHom
    ⟨LinearMap.codRestrict _ (tensorCoeffLin A B U) (tensorCoeffLin_mem_invariants),
      fun g => by
        refine QuotientGroup.induction_on g fun g => ?_
        ext x
        rfl⟩

/-- The underlying linear map of `tensorCoeff` is the corestriction of `tensorCoeffLin` (the
definition's intended unfolding point; consumers rewrite with it instead of unfolding). -/
theorem tensorCoeff_hom_toLinearMap :
    (tensorCoeff A B U).hom.toLinearMap =
      LinearMap.codRestrict _ (tensorCoeffLin A B U) tensorCoeffLin_mem_invariants :=
  rfl

@[simp]
theorem tensorCoeff_hom_apply_tmul (a : (Rep.quotientToInvariants A U).V)
    (b : (Rep.quotientToInvariants B U).V) :
    ((tensorCoeff A B U).hom (a ⊗ₜ[k] b) : (A ⊗ B : Rep k G).V) = a.val ⊗ₜ[k] b.val :=
  rfl

end Coeff

section Diagonal

open MonoidalCategory groupCohomology

variable {k G : Type u} [CommRing k] [Group G] (A B : Rep k G)

/-- The **tensor inflation transition** `A^U ⊗ B^U ⟶ A^V ⊗ B^V` for `V ≤ U`
(both open normal), restricted along the quotient map `φ : G ⧸ V ↠ G ⧸ U`. It is
the tensor of the two coefficient inclusions `fixedIncl` (one for `A`, one for
`B`), using that `res φ` is monoidal — `res φ (X ⊗ Y) = res φ X ⊗ res φ Y`
definitionally in `Rep`. These are the transition maps of the **diagonal**
finite-layer coefficient system. -/
-- blueprint.tex profinite-cohom:functor-limit (d) (diagonal transition `A^U⊗B^U → A^V⊗B^V`)
noncomputable def tensorFixedIncl {V U : Subgroup G} [V.Normal] [U.Normal] (h : V ≤ U) :
    res (QuotientGroup.map (N := V) U (MonoidHom.id G) (by simpa using h))
        (Rep.quotientToInvariants A U ⊗ Rep.quotientToInvariants B U)
            ⟶ Rep.quotientToInvariants A V ⊗ Rep.quotientToInvariants B V :=
  Rep.ofHom
    ⟨TensorProduct.map (Submodule.inclusion (invariants_comp_subtype_mono (A := A) h))
        (Submodule.inclusion (invariants_comp_subtype_mono (A := B) h)),
      fun g => by
        refine QuotientGroup.induction_on g fun g => ?_
        ext x
        induction x using TensorProduct.inductionOn with
        | tmul a b => rfl
        | add x y hx hy => simp only [map_add, hx, hy]⟩

variable {A B}

/-- The underlying linear map of `tensorFixedIncl` is the tensor of the two inclusions (the
definition's intended unfolding point; consumers rewrite with it instead of unfolding). -/
theorem tensorFixedIncl_hom_toLinearMap {V U : Subgroup G} [V.Normal] [U.Normal] (h : V ≤ U) :
    (tensorFixedIncl A B h).hom.toLinearMap =
      TensorProduct.map (Submodule.inclusion (invariants_comp_subtype_mono (A := A) h))
        (Submodule.inclusion (invariants_comp_subtype_mono (A := B) h)) :=
  rfl

@[simp]
theorem tensorFixedIncl_hom_apply_tmul {V U : Subgroup G} [V.Normal] [U.Normal] (h : V ≤ U)
    (a : (Rep.quotientToInvariants A U).V) (b : (Rep.quotientToInvariants B U).V) :
    ((tensorFixedIncl A B h).hom (a ⊗ₜ[k] b) :
        (Rep.quotientToInvariants A V ⊗ Rep.quotientToInvariants B V).V)
      = (Submodule.inclusion (invariants_comp_subtype_mono (A := A) h) a) ⊗ₜ[k]
        (Submodule.inclusion (invariants_comp_subtype_mono (A := B) h) b) := by
  rfl

/-- The **diagonal finite-layer inflation** on cohomology,
`Hⁿ(G ⧸ U, A^U ⊗ B^U) ⟶ Hⁿ(G ⧸ V, A^V ⊗ B^V)` for `V ≤ U` (both open normal):
inflate along `G ⧸ V ↠ G ⧸ U` with the tensor coefficient inclusion
`tensorFixedIncl`. These are the transition maps of the diagonal direct system. -/
-- blueprint.tex profinite-cohom:functor-limit (d) (diagonal inflation on cohomology)
noncomputable def tensorInflationMap {V U : Subgroup G} [V.Normal] [U.Normal] (h : V ≤ U)
    (n : ℕ) :
    groupCohomology (Rep.quotientToInvariants A U ⊗ Rep.quotientToInvariants B U) n ⟶
      groupCohomology (Rep.quotientToInvariants A V ⊗ Rep.quotientToInvariants B V) n :=
  groupCohomology.map (QuotientGroup.map (N := V) U (MonoidHom.id G) (by simpa using h))
    (tensorFixedIncl A B h) n

/-- Functoriality of the diagonal transition maps: the identity inflation is the
identity map. -/
-- blueprint.tex profinite-cohom:functor-limit (d) (functoriality of diagonal transitions)
@[simp]
theorem tensorInflationMap_refl {U : Subgroup G} [U.Normal] (n : ℕ) :
    tensorInflationMap (A := A) (B := B) (le_refl U) n = 𝟙 _ := by
  have hf : QuotientGroup.map U U (MonoidHom.id G) (by simp) = MonoidHom.id (G ⧸ U) := by
    ext g; rfl
  rw [tensorInflationMap]
  refine Eq.trans (groupCohomology.map_congr
    (f := QuotientGroup.map U U (MonoidHom.id G) (by simp)) (g := MonoidHom.id (G ⧸ U))
    (φ := tensorFixedIncl A B (le_refl U))
    (ψ := 𝟙 (Rep.quotientToInvariants A U ⊗ Rep.quotientToInvariants B U)) hf ?_ n)
    (groupCohomology.map_id (B := Rep.quotientToInvariants A U ⊗ Rep.quotientToInvariants B U) n)
  rw [tensorFixedIncl_hom_toLinearMap]
  refine TensorProduct.ext' fun a b => ?_
  rw [TensorProduct.map_tmul]
  rfl

/-- Functoriality of the diagonal transition maps: transitivity of inflation for
`W ≤ V ≤ U`. -/
-- blueprint.tex profinite-cohom:functor-limit (d) (functoriality of diagonal transitions)
theorem tensorInflationMap_comp {W V U : Subgroup G} [W.Normal] [V.Normal] [U.Normal]
    (h₁ : V ≤ U) (h₂ : W ≤ V) (n : ℕ) :
    tensorInflationMap (A := A) (B := B) h₁ n ≫ tensorInflationMap (A := A) (B := B) h₂ n
      = tensorInflationMap (A := A) (B := B) (h₂.trans h₁) n := by
  have hf : (QuotientGroup.map V U (MonoidHom.id G) (by simpa using h₁)).comp
      (QuotientGroup.map W V (MonoidHom.id G) (by simpa using h₂))
      = QuotientGroup.map W U (MonoidHom.id G) (by simpa using h₂.trans h₁) := by
    ext g; rfl
  have hcomp := groupCohomology.map_comp
    (A := Rep.quotientToInvariants A U ⊗ Rep.quotientToInvariants B U)
        (B := Rep.quotientToInvariants A V ⊗ Rep.quotientToInvariants B V)
    (C := Rep.quotientToInvariants A W ⊗ Rep.quotientToInvariants B W)
    (QuotientGroup.map V U (MonoidHom.id G) (by simpa using h₁))
    (QuotientGroup.map W V (MonoidHom.id G) (by simpa using h₂))
    (tensorFixedIncl A B h₁) (tensorFixedIncl A B h₂) n
  rw [tensorInflationMap, tensorInflationMap, tensorInflationMap]
  refine hcomp.symm.trans ?_
  refine groupCohomology.map_congr hf ?_ n
  rw [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap, tensorFixedIncl_hom_toLinearMap,
    tensorFixedIncl_hom_toLinearMap, tensorFixedIncl_hom_toLinearMap]
  refine TensorProduct.ext' fun a b => ?_
  rw [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
    TensorProduct.map_tmul]
  rfl

variable (A B) [TopologicalSpace G]

/-- The **diagonal finite-layer direct system** as a functor on the poset of open
normal subgroups (ordered by reverse inclusion, i.e. the opposite category),
sending `U` to `Hⁿ(G ⧸ U, A^U ⊗ B^U)` with the diagonal inflation maps
`tensorInflationMap` as transition morphisms. Mirrors `finiteLayerSystem` with the
diagonal coefficient object at each layer. -/
-- blueprint.tex profinite-cohom:functor-limit (d) (diagonal direct system `U ↦ Hⁿ(G/U,A^U⊗B^U)`)
noncomputable def diagFiniteLayerSystem (n : ℕ) :
    (OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat k where
  obj U := groupCohomology
    (Rep.quotientToInvariants A (U.unop : Subgroup G) ⊗
        Rep.quotientToInvariants B (U.unop : Subgroup G)) n
  map {U V} f := tensorInflationMap (A := A) (B := B)
    (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx) n
  map_id _ := tensorInflationMap_refl n
  map_comp _ _ := (tensorInflationMap_comp _ _ n).symm

variable {A B}

omit [TopologicalSpace G] in
/-- **Compatibility square** of clause (d): the coefficient maps `tensorCoeff`
form a morphism from the diagonal system to `finiteLayerSystem (A ⊗ B)`. The
layer coefficient map (restricted along `φ : G ⧸ V ↠ G ⧸ U`) followed by the
ordinary fixed-point inclusion of `A ⊗ B` equals the diagonal transition
`tensorFixedIncl` followed by the coefficient map at the `V`-layer. -/
-- blueprint.tex profinite-cohom:functor-limit (d) (compatibility of coeff maps with transitions)
theorem tensorCoeff_comp_fixedIncl {V U : Subgroup G} [V.Normal] [U.Normal] (h : V ≤ U) :
    (resFunctor (QuotientGroup.map (N := V) U (MonoidHom.id G) (by simpa using h))).map
        (tensorCoeff A B U) ≫ fixedIncl (A := (A ⊗ B : Rep k G)) h
      = tensorFixedIncl A B h ≫ tensorCoeff A B V := by
  refine Rep.hom_ext (IntertwiningMap.ext ?_)
  simp only [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap, fixedIncl_hom_toLinearMap,
    tensorFixedIncl_hom_toLinearMap, tensorCoeff_hom_toLinearMap]
  refine TensorProduct.ext' fun a b => Subtype.ext ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul]
  rfl

end Diagonal

section Discrete

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The stabiliser subgroup `{g | A.ρ g a = a}` of a vector `a` under a
representation `A` of `G`. `IsDiscrete A` says exactly that this subgroup is open
for every `a` (its carrier is definitionally the set appearing in `IsDiscrete`). -/
-- blueprint.tex profinite-cohom:functor-limit (d) (stabiliser subgroups)
def stabSubgroup (A : Rep k G) (a : A) : Subgroup G where
  carrier := {g : G | A.ρ g a = a}
  one_mem' := by simp
  mul_mem' := fun {g h} hg hh => by
    have hga : A.ρ g a = a := hg
    have hha : A.ρ h a = a := hh
    change A.ρ (g * h) a = a
    rw [map_mul, mul_apply_eq_comp, hha, hga]
  inv_mem' := fun {g} hg => by
    have hga : A.ρ g a = a := hg
    change A.ρ g⁻¹ a = a
    have h : A.ρ g⁻¹ (A.ρ g a) = A.ρ g⁻¹ a := by rw [hga]
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
      one_apply_eq_self] at h
    exact h.symm

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem mem_stabSubgroup {A : Rep k G} {a : A} {g : G} :
    g ∈ stabSubgroup A a ↔ A.ρ g a = a :=
  Iff.rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem coe_stabSubgroup (A : Rep k G) (a : A) :
    (stabSubgroup A a : Set G) = {g : G | A.ρ g a = a} :=
  rfl

/-- **Clause (d) of `profinite-cohom:functor-limit`**: the tensor product of two
discrete `G`-modules is discrete. For a pure tensor `a ⊗ b` the stabiliser
`{g | (A ⊗ B).ρ g (a ⊗ b) = a ⊗ b}` contains the open subgroup
`stabSubgroup A a ⊓ stabSubgroup B b`; for a general finite sum
`x = Σ aᵢ ⊗ bᵢ` take the finite intersection of these open subgroups, and a
subgroup containing an open subgroup is open (`Subgroup.isOpen_mono`). -/
-- blueprint.tex profinite-cohom:functor-limit (d) (discreteness of `A ⊗ B`)
theorem isDiscrete_tensor {A B : Rep k G} (hA : IsDiscrete A) (hB : IsDiscrete B) :
    IsDiscrete (A ⊗ B : Rep k G) := by
  intro x
  -- It suffices to find an open subgroup contained in the stabiliser of `x`.
  suffices h : ∃ V : Subgroup G, IsOpen (V : Set G) ∧ V ≤ stabSubgroup (A ⊗ B : Rep k G) x by
    obtain ⟨V, hVo, hVle⟩ := h
    rw [← coe_stabSubgroup]
    exact Subgroup.isOpen_mono hVle hVo
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    refine ⟨stabSubgroup A a ⊓ stabSubgroup B b, ?_, ?_⟩
    · rw [Subgroup.coe_inf, coe_stabSubgroup, coe_stabSubgroup]
      exact (hA a).inter (hB b)
    · intro g hg
      obtain ⟨hga, hgb⟩ := Subgroup.mem_inf.mp hg
      rw [mem_stabSubgroup] at hga hgb ⊢
      rw [tensor_ρ, tprod_apply, TensorProduct.map_tmul, hga, hgb]
  | add x y hx hy =>
    obtain ⟨V, hVo, hVle⟩ := hx
    obtain ⟨W, hWo, hWle⟩ := hy
    refine ⟨V ⊓ W, ?_, ?_⟩
    · rw [Subgroup.coe_inf]
      exact hVo.inter hWo
    · intro g hg
      obtain ⟨hgV, hgW⟩ := Subgroup.mem_inf.mp hg
      have hgx := mem_stabSubgroup.mp (hVle hgV)
      have hgy := mem_stabSubgroup.mp (hWle hgW)
      rw [mem_stabSubgroup, map_add, hgx, hgy]

end Discrete

section ModuleColimit

open CategoryTheory CategoryTheory.Limits

variable {k G : Type u} [CommRing k] [Group G]

/-- The underlying `k`-linear **diagonal transition** `A^U ⊗ B^U → A^V ⊗ B^V`
(for `V ≤ U` open normal), the tensor of the two coefficient inclusions
`A^U ↪ A^V`, `B^U ↪ B^V`. This is the underlying map of `tensorFixedIncl`, packaged
at the level of `k`-modules for the (module-level) diagonal direct system. -/
-- blueprint.tex profinite-cohom:functor-limit (d) (module transition `A^U⊗B^U → A^V⊗B^V`)
@[implicit_reducible]
noncomputable def tensorFixedInclLin (A B : Rep k G) {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) :
    (Rep.quotientToInvariants A U).V ⊗[k] (Rep.quotientToInvariants B U).V →ₗ[k]
        (Rep.quotientToInvariants A V).V ⊗[k] (Rep.quotientToInvariants B V).V :=
  TensorProduct.map (Submodule.inclusion (invariants_comp_subtype_mono (A := A) h))
    (Submodule.inclusion (invariants_comp_subtype_mono (A := B) h))

variable {A B : Rep k G}

@[simp]
theorem tensorFixedInclLin_apply_tmul {V U : Subgroup G} [V.Normal] [U.Normal] (h : V ≤ U)
    (a : (Rep.quotientToInvariants A U).V) (b : (Rep.quotientToInvariants B U).V) :
    tensorFixedInclLin A B h (a ⊗ₜ[k] b)
      = (Submodule.inclusion (invariants_comp_subtype_mono (A := A) h) a) ⊗ₜ[k]
        (Submodule.inclusion (invariants_comp_subtype_mono (A := B) h) b) :=
  rfl

/-- Functoriality of the module-level diagonal transitions: the identity
transition is the identity map. -/
-- blueprint.tex profinite-cohom:functor-limit (d) (functoriality of module transitions)
theorem tensorFixedInclLin_refl {U : Subgroup G} [U.Normal] :
    tensorFixedInclLin A B (le_refl U) = LinearMap.id := by
  ext a b
  rfl

/-- Functoriality of the module-level diagonal transitions: transitivity for
`W ≤ V ≤ U`. -/
-- blueprint.tex profinite-cohom:functor-limit (d) (functoriality of module transitions)
theorem tensorFixedInclLin_comp {W V U : Subgroup G} [W.Normal] [V.Normal] [U.Normal]
    (h₁ : V ≤ U) (h₂ : W ≤ V) :
    (tensorFixedInclLin A B h₂).comp (tensorFixedInclLin A B h₁)
      = tensorFixedInclLin A B (h₂.trans h₁) := by
  ext a b
  rfl

/-- Compatibility of the coefficient map `tensorCoeffLin` with the module-level
diagonal transitions: including `A^U ⊗ B^U ↪ A^V ⊗ B^V` and then into `A ⊗ B`
recovers the direct inclusion `A^U ⊗ B^U ↪ A ⊗ B`. This is the cocone-compatibility
of the coefficient maps. -/
-- blueprint.tex profinite-cohom:functor-limit (d) (`tensorCoeffLin` is a cocone map)
theorem tensorCoeffLin_comp_tensorFixedInclLin {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) :
    (tensorCoeffLin A B V).comp (tensorFixedInclLin A B h) = tensorCoeffLin A B U := by
  ext a b
  rfl

variable (A B) [TopologicalSpace G]

/-- The **module-level diagonal direct system** as a functor on the poset of open
normal subgroups (ordered by reverse inclusion), sending `U` to the `k`-module
`A^U ⊗ B^U` with the tensor coefficient inclusions `tensorFixedInclLin` as
transition maps. This is the diagram whose filtered colimit is `A ⊗ B` for `A`,
`B` discrete. -/
-- blueprint.tex profinite-cohom:functor-limit (d) (module diagonal system `U ↦ A^U⊗B^U`)
@[implicit_reducible]
noncomputable def diagModuleSystem : (OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat k where
  obj U := ModuleCat.of k
    ((Rep.quotientToInvariants A (U.unop : Subgroup G)).V ⊗[k]
        (Rep.quotientToInvariants B (U.unop : Subgroup G)).V)
  map {U V} f := ModuleCat.ofHom (tensorFixedInclLin A B
    (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx))
  map_id U := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    exact LinearMap.congr_fun (tensorFixedInclLin_refl (A := A) (B := B)) x
  map_comp {U V W} f g := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    exact (LinearMap.congr_fun (tensorFixedInclLin_comp
      (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => leOfHom f.unop hx)
      (show (W.unop : Subgroup G) ≤ V.unop from fun _ hx => leOfHom g.unop hx)) x).symm

/-- The **coefficient cocone** with apex the discrete `G`-module `A ⊗ B` over the
diagonal system `diagModuleSystem A B`: the structure map at the layer `U` is the
coefficient map `A^U ⊗ B^U → A ⊗ B`, the tensor of the two inclusions
`A^U ↪ A`, `B^U ↪ B` (equivalently `tensorCoeff A B U` post-composed with the
inclusion `(A ⊗ B)^U ↪ A ⊗ B`). Cocone compatibility is
`tensorCoeffLin_comp_tensorFixedInclLin`. -/
-- blueprint.tex profinite-cohom:functor-limit (d) (coefficient cocone into `A ⊗ B`)
noncomputable def tensorCoeffCocone : Cocone (diagModuleSystem A B) where
  pt := ModuleCat.of k (A ⊗ B : Rep k G).V
  ι :=
    { app := fun U => ModuleCat.ofHom (tensorCoeffLin A B (U.unop : Subgroup G))
      naturality := fun U V f => by
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun x => ?_
        exact LinearMap.congr_fun (tensorCoeffLin_comp_tensorFixedInclLin
          (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx)) x }

@[simp]
theorem tensorCoeffCocone_pt :
    (tensorCoeffCocone A B).pt = ModuleCat.of k (A ⊗ B : Rep k G).V := rfl

@[simp]
theorem tensorCoeffCocone_ι_app (U : (OpenNormalSubgroup G)ᵒᵖ) :
    (tensorCoeffCocone A B).ι.app U
      = ModuleCat.ofHom (tensorCoeffLin A B (U.unop : Subgroup G)) := rfl

section ColimitProof

open Opposite

/- The colimit identification genuinely needs `G` profinite (every vector of a
discrete module is fixed by an open normal subgroup); these instances are
faithful to the blueprint, where `G` is profinite throughout the chapter, and
match the single-module prerequisite `isColimit_fixedModuleCocone`. -/
variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
variable {A B}
variable (s : Cocone (diagModuleSystem A B))

/-- The value of a cocone `s` over the diagonal system on the invariant pure
tensor `a ⊗ b` at the layer `U`: apply the structure map `s.ι.app (op U)` to the
invariant pure tensor `⟨a⟩ ⊗ ⟨b⟩ ∈ A^U ⊗ B^U`. -/
-- blueprint.tex profinite-cohom:functor-limit (d) (cocone value on invariant pure tensors)
@[implicit_reducible]
noncomputable def tCoconeVal {U : OpenNormalSubgroup G} (a : A.V) (b : B.V)
    (ha : a ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hb : b ∈ invariants (B.ρ.comp (U : Subgroup G).subtype)) : s.pt :=
  (s.ι.app (op U)).hom (⟨a, ha⟩ ⊗ₜ[k] ⟨b, hb⟩)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem tCoconeVal_def {U : OpenNormalSubgroup G} (a : A.V) (b : B.V)
    (ha : a ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hb : b ∈ invariants (B.ρ.comp (U : Subgroup G).subtype)) :
    tCoconeVal s a b ha hb = (s.ι.app (op U)).hom (⟨a, ha⟩ ⊗ₜ[k] ⟨b, hb⟩) := rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The cocone value is unchanged on passing from `U` to a smaller open normal
`W ≤ U`: the transition `A^U ⊗ B^U → A^W ⊗ B^W` is the inclusion, and cocone
compatibility (`s.w`) does the rest. -/
theorem tCoconeVal_incl {W U : OpenNormalSubgroup G} (hWU : W ≤ U) (a : A.V) (b : B.V)
    (ha : a ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hb : b ∈ invariants (B.ρ.comp (U : Subgroup G).subtype)) :
    tCoconeVal s a b ha hb
      = tCoconeVal s a b
          (invariants_comp_subtype_mono (fun _ hx => hWU hx) ha)
          (invariants_comp_subtype_mono (fun _ hx => hWU hx) hb) := by
  have hnat := s.w ((homOfLE hWU).op)
  rw [tCoconeVal_def, tCoconeVal_def, ← hnat]
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The cocone value is independent of the chosen open normal `U` fixing `a`, `b`:
two choices agree via their intersection `U ⊓ V`. -/
theorem tCoconeVal_indep {U V : OpenNormalSubgroup G} (a : A.V) (b : B.V)
    (haU : a ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hbU : b ∈ invariants (B.ρ.comp (U : Subgroup G).subtype))
    (haV : a ∈ invariants (A.ρ.comp (V : Subgroup G).subtype))
    (hbV : b ∈ invariants (B.ρ.comp (V : Subgroup G).subtype)) :
    tCoconeVal s a b haU hbU = tCoconeVal s a b haV hbV := by
  rw [tCoconeVal_incl s (inf_le_left : U ⊓ V ≤ U) a b haU hbU,
      tCoconeVal_incl s (inf_le_right : U ⊓ V ≤ V) a b haV hbV]

/-- For discrete `A`, `B` over a profinite `G`, any two vectors `a`, `b` are
jointly fixed by some open normal subgroup `U` (`a ∈ A^U`, `b ∈ B^U`). -/
-- blueprint.tex profinite-cohom:functor-limit (d) (`a ⊗ b` lies in some `A^U ⊗ B^U`)
theorem exists_common (hA : IsDiscrete A) (hB : IsDiscrete B) (a : A.V) (b : B.V) :
    ∃ U : OpenNormalSubgroup G,
      a ∈ invariants (A.ρ.comp (U : Subgroup G).subtype) ∧
      b ∈ invariants (B.ρ.comp (U : Subgroup G).subtype) := by
  obtain ⟨Ua, ha⟩ := exists_openNormalSubgroup_mem_invariants hA a
  obtain ⟨Ub, hb⟩ := exists_openNormalSubgroup_mem_invariants hB b
  exact ⟨Ua ⊓ Ub,
    invariants_comp_subtype_mono (fun _ hx => (inf_le_left : Ua ⊓ Ub ≤ Ua) hx) ha,
    invariants_comp_subtype_mono (fun _ hx => (inf_le_right : Ua ⊓ Ub ≤ Ub) hx) hb⟩

/-- Underlying function of the descent `A ⊗ B → s.pt`, defined on pure tensors
`a ⊗ b` by `tCoconeVal` at any layer fixing both `a` and `b` (well-defined by
`tCoconeVal_indep`). -/
noncomputable def tCoconeDescFun (hA : IsDiscrete A) (hB : IsDiscrete B) (a : A.V) (b : B.V) :
    s.pt :=
  tCoconeVal s a b (exists_common hA hB a b).choose_spec.1
    (exists_common hA hB a b).choose_spec.2

theorem tCoconeDescFun_apply (hA : IsDiscrete A) (hB : IsDiscrete B)
    {U : OpenNormalSubgroup G} (a : A.V) (b : B.V)
    (ha : a ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hb : b ∈ invariants (B.ρ.comp (U : Subgroup G).subtype)) :
    tCoconeDescFun s hA hB a b = tCoconeVal s a b ha hb :=
  tCoconeVal_indep s a b _ _ ha hb

/-- The descent `A ⊗ B → s.pt` as a `k`-bilinear map on `A.V × B.V`. Bilinearity
reduces, in each variable, to the linearity of `s.ι.app (op W)` after choosing a
common layer `W` fixing all the vectors involved. -/
noncomputable def tCoconeBilin (hA : IsDiscrete A) (hB : IsDiscrete B) :
    A.V →ₗ[k] B.V →ₗ[k] s.pt :=
  LinearMap.mk₂ k (tCoconeDescFun s hA hB)
    (fun a₁ a₂ b => by
      obtain ⟨U₁, h₁⟩ := exists_openNormalSubgroup_mem_invariants hA a₁
      obtain ⟨U₂, h₂⟩ := exists_openNormalSubgroup_mem_invariants hA a₂
      obtain ⟨V, hb⟩ := exists_openNormalSubgroup_mem_invariants hB b
      set W : OpenNormalSubgroup G := U₁ ⊓ U₂ ⊓ V with hW
      have ha₁ : a₁ ∈ invariants (A.ρ.comp (W : Subgroup G).subtype) :=
        invariants_comp_subtype_mono
          (fun _ hx => (le_trans inf_le_left inf_le_left : W ≤ U₁) hx) h₁
      have ha₂ : a₂ ∈ invariants (A.ρ.comp (W : Subgroup G).subtype) :=
        invariants_comp_subtype_mono
          (fun _ hx => (le_trans inf_le_left inf_le_right : W ≤ U₂) hx) h₂
      have hbW : b ∈ invariants (B.ρ.comp (W : Subgroup G).subtype) :=
        invariants_comp_subtype_mono (fun _ hx => (inf_le_right : W ≤ V) hx) hb
      rw [tCoconeDescFun_apply s hA hB a₁ b ha₁ hbW,
          tCoconeDescFun_apply s hA hB a₂ b ha₂ hbW,
          tCoconeDescFun_apply s hA hB (a₁ + a₂) b (Submodule.add_mem _ ha₁ ha₂) hbW,
          tCoconeVal_def, tCoconeVal_def, tCoconeVal_def]
      rw [show (⟨a₁ + a₂, Submodule.add_mem _ ha₁ ha₂⟩ : (Rep.quotientToInvariants A
          (W : Subgroup G)).V)
            = ⟨a₁, ha₁⟩ + ⟨a₂, ha₂⟩ from rfl, TensorProduct.add_tmul]
      exact map_add _ _ _)
    (fun c a b => by
      obtain ⟨U, ha⟩ := exists_openNormalSubgroup_mem_invariants hA a
      obtain ⟨V, hb⟩ := exists_openNormalSubgroup_mem_invariants hB b
      set W : OpenNormalSubgroup G := U ⊓ V with hW
      have haW : a ∈ invariants (A.ρ.comp (W : Subgroup G).subtype) :=
        invariants_comp_subtype_mono (fun _ hx => (inf_le_left : W ≤ U) hx) ha
      have hbW : b ∈ invariants (B.ρ.comp (W : Subgroup G).subtype) :=
        invariants_comp_subtype_mono (fun _ hx => (inf_le_right : W ≤ V) hx) hb
      rw [tCoconeDescFun_apply s hA hB a b haW hbW,
          tCoconeDescFun_apply s hA hB (c • a) b (Submodule.smul_mem _ c haW) hbW,
          tCoconeVal_def, tCoconeVal_def]
      rw [show (⟨c • a, Submodule.smul_mem _ c haW⟩ : (Rep.quotientToInvariants A
          (W : Subgroup G)).V)
            = c • ⟨a, haW⟩ from rfl, ← TensorProduct.smul_tmul']
      exact map_smul _ _ _)
    (fun a b₁ b₂ => by
      obtain ⟨U, ha⟩ := exists_openNormalSubgroup_mem_invariants hA a
      obtain ⟨V₁, h₁⟩ := exists_openNormalSubgroup_mem_invariants hB b₁
      obtain ⟨V₂, h₂⟩ := exists_openNormalSubgroup_mem_invariants hB b₂
      set W : OpenNormalSubgroup G := U ⊓ V₁ ⊓ V₂ with hW
      have haW : a ∈ invariants (A.ρ.comp (W : Subgroup G).subtype) :=
        invariants_comp_subtype_mono
          (fun _ hx => (le_trans inf_le_left inf_le_left : W ≤ U) hx) ha
      have hb₁ : b₁ ∈ invariants (B.ρ.comp (W : Subgroup G).subtype) :=
        invariants_comp_subtype_mono
          (fun _ hx => (le_trans inf_le_left inf_le_right : W ≤ V₁) hx) h₁
      have hb₂ : b₂ ∈ invariants (B.ρ.comp (W : Subgroup G).subtype) :=
        invariants_comp_subtype_mono (fun _ hx => (inf_le_right : W ≤ V₂) hx) h₂
      rw [tCoconeDescFun_apply s hA hB a b₁ haW hb₁,
          tCoconeDescFun_apply s hA hB a b₂ haW hb₂,
          tCoconeDescFun_apply s hA hB a (b₁ + b₂) haW (Submodule.add_mem _ hb₁ hb₂),
          tCoconeVal_def, tCoconeVal_def, tCoconeVal_def]
      rw [show (⟨b₁ + b₂, Submodule.add_mem _ hb₁ hb₂⟩ : (Rep.quotientToInvariants B
          (W : Subgroup G)).V)
            = ⟨b₁, hb₁⟩ + ⟨b₂, hb₂⟩ from rfl, TensorProduct.tmul_add]
      exact map_add _ _ _)
    (fun c a b => by
      obtain ⟨U, ha⟩ := exists_openNormalSubgroup_mem_invariants hA a
      obtain ⟨V, hb⟩ := exists_openNormalSubgroup_mem_invariants hB b
      set W : OpenNormalSubgroup G := U ⊓ V with hW
      have haW : a ∈ invariants (A.ρ.comp (W : Subgroup G).subtype) :=
        invariants_comp_subtype_mono (fun _ hx => (inf_le_left : W ≤ U) hx) ha
      have hbW : b ∈ invariants (B.ρ.comp (W : Subgroup G).subtype) :=
        invariants_comp_subtype_mono (fun _ hx => (inf_le_right : W ≤ V) hx) hb
      rw [tCoconeDescFun_apply s hA hB a b haW hbW,
          tCoconeDescFun_apply s hA hB a (c • b) haW (Submodule.smul_mem _ c hbW),
          tCoconeVal_def, tCoconeVal_def]
      rw [show (⟨c • b, Submodule.smul_mem _ c hbW⟩ : (Rep.quotientToInvariants B
          (W : Subgroup G)).V)
            = c • ⟨b, hbW⟩ from rfl, TensorProduct.tmul_smul]
      exact map_smul _ _ _)

/-- The descent `A ⊗ B → s.pt` as a `k`-linear map, the lift of `tCoconeBilin`. -/
noncomputable def tCoconeDesc (hA : IsDiscrete A) (hB : IsDiscrete B) :
    (A ⊗ B : Rep k G).V →ₗ[k] s.pt :=
  TensorProduct.lift (tCoconeBilin s hA hB)

/-- Key factorisation: the descent post-composed with the coefficient map
`A^U ⊗ B^U → A ⊗ B` (`tensorCoeffLin`) recovers the cocone structure map
`s.ι.app (op U)`. This is the cocone-`fac` identity at the level of underlying
modules. -/
theorem tCoconeDesc_tensorCoeffLin (hA : IsDiscrete A) (hB : IsDiscrete B)
    (U : OpenNormalSubgroup G)
    (x : (Rep.quotientToInvariants A (U : Subgroup G)).V ⊗[k]
        (Rep.quotientToInvariants B (U : Subgroup G)).V) :
    tCoconeDesc s hA hB (tensorCoeffLin A B (U : Subgroup G) x)
      = (s.ι.app (op U)).hom x := by
  have H : (tCoconeDesc s hA hB).comp (tensorCoeffLin A B (U : Subgroup G))
      = (s.ι.app (op U)).hom := by
    refine TensorProduct.ext' fun a b => ?_
    rw [LinearMap.comp_apply, tensorCoeffLin, TensorProduct.map_tmul, tCoconeDesc,
        TensorProduct.lift.tmul, tCoconeBilin, LinearMap.mk₂_apply,
        tCoconeDescFun_apply s hA hB (U := U)
          ((invariants (A.ρ.comp (U : Subgroup G).subtype)).subtype a)
          ((invariants (B.ρ.comp (U : Subgroup G).subtype)).subtype b) a.property b.property]
    rfl
  exact LinearMap.congr_fun H x

/-- **Clause (d) of `profinite-cohom:functor-limit`, tensor colimit identification
(colimit witness).** For discrete `G`-modules `A`, `B` over a profinite `G`, the
coefficient cocone `tensorCoeffCocone A B` is a colimit cocone over the diagonal
system `U ↦ A^U ⊗ B^U`, i.e. `A ⊗ B = varinjlim_U (A^U ⊗ B^U)`. The descent is
`tCoconeDesc`; existence/factorisation/uniqueness follow from
`tCoconeDesc_tensorCoeffLin` and joint discreteness (`exists_common`). -/
-- blueprint.tex profinite-cohom:functor-limit (d) (`A ⊗ B = varinjlim_U (A^U ⊗ B^U)`)
noncomputable def isColimitTensorCoeffCocone (hA : IsDiscrete A) (hB : IsDiscrete B) :
    IsColimit (tensorCoeffCocone A B) where
  desc s := ModuleCat.ofHom (tCoconeDesc s hA hB)
  fac s U := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    simp only [tensorCoeffCocone_ι_app]
    exact tCoconeDesc_tensorCoeffLin s hA hB U.unop x
  uniq s m hm := by
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun a b => ?_
    obtain ⟨U, ha, hb⟩ := exists_common hA hB a b
    have hcoeff : tensorCoeffLin A B (U : Subgroup G) (⟨a, ha⟩ ⊗ₜ[k] ⟨b, hb⟩)
        = (a ⊗ₜ[k] b : (A ⊗ B : Rep k G).V) := by
      rw [tensorCoeffLin, TensorProduct.map_tmul]; rfl
    have key : (ModuleCat.Hom.hom m)
          (tensorCoeffLin A B (U : Subgroup G) (⟨a, ha⟩ ⊗ₜ[k] ⟨b, hb⟩))
        = (s.ι.app (op U)).hom (⟨a, ha⟩ ⊗ₜ[k] ⟨b, hb⟩) := by
      rw [← hm (op U)]; rfl
    rw [hcoeff] at key
    have hdesc : tCoconeDesc s hA hB (a ⊗ₜ[k] b)
        = (s.ι.app (op U)).hom (⟨a, ha⟩ ⊗ₜ[k] ⟨b, hb⟩) := by
      rw [← hcoeff, tCoconeDesc_tensorCoeffLin s hA hB U]
    change (ModuleCat.Hom.hom m) (a ⊗ₜ[k] b) = tCoconeDesc s hA hB (a ⊗ₜ[k] b)
    rw [hdesc]; exact key

end ColimitProof

/-- **Clause (d) of `profinite-cohom:functor-limit`, tensor colimit identification.**
For discrete `G`-modules `A`, `B` the coefficient cocone `tensorCoeffCocone A B`
exhibits `A ⊗ B` as the filtered colimit of the diagonal system
`U ↦ A^U ⊗ B^U` over the open normal `U ⊴ G`; equivalently the canonical map
`varinjlim_U (A^U ⊗ B^U) → A ⊗ B` is an isomorphism. This is the statement that
tensor commutes with the filtered colimits `A = varinjlim_U A^U`,
`B = varinjlim_U B^U`. -/
-- blueprint.tex profinite-cohom:functor-limit (d) (`A ⊗ B = varinjlim_U (A^U ⊗ B^U)`)
theorem isColimit_tensorCoeffCocone [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (hA : IsDiscrete A) (hB : IsDiscrete B) :
    Nonempty (IsColimit (tensorCoeffCocone A B)) :=
  ⟨isColimitTensorCoeffCocone hA hB⟩

end ModuleColimit

section FiniteLayerCup

open groupCohomology groupCohomology

variable {k G : Type u} [CommRing k] [Group G] (A B : Rep k G)

/-- The cohomology-level **finite-layer cup** at an open normal `U ⊴ G`:
`Hᵖ(G ⧸ U, A^U) × Hᵍ(G ⧸ U, B^U) → Hᵖ⁺ᵍ(G ⧸ U, (A ⊗ B)^U)`. It is the general
cohomology-level cup product `groupCohomology.cupH` (descended from the cochain cup
`cup:cochain`) for the finite quotient group `G ⧸ U` acting on the fixed modules
`A^U`, `B^U`, post-composed with the cohomology map induced by the canonical
coefficient morphism `tensorCoeff : A^U ⊗ B^U ⟶ (A ⊗ B)^U`. This is the layer
avatar whose colimit over the diagonal system of open normal `U` is the profinite
cup product of clause (d). -/
-- blueprint.tex profinite-cohom:functor-limit (d) (finite-layer cup `Hᵖ×Hᵍ→Hᵖ⁺ᵍ((A⊗B)^U)`)
@[implicit_reducible]
noncomputable def finiteLayerCup (U : Subgroup G) [U.Normal] (p q : ℕ) :
    groupCohomology (Rep.quotientToInvariants A U) p →ₗ[k]
      groupCohomology (Rep.quotientToInvariants B U) q →ₗ[k]
        groupCohomology (Rep.quotientToInvariants (A ⊗ B : Rep k G) U) (p + q) :=
  (cupH (Rep.quotientToInvariants A U) (Rep.quotientToInvariants B U) p q).compr₂
    ((groupCohomology.functor k (G ⧸ U) (p + q)).map (tensorCoeff A B U)).hom

/-- Pointwise unfolding of `finiteLayerCup`: it applies the coefficient map
`groupCohomology.map (id) (tensorCoeff)` to the abstract cohomology cup `cupH`.
This peels the `compr₂`/`functor.map` plumbing (both `rfl`) so downstream proofs
need only reason about `groupCohomology.map … (cupH …)`. -/
-- blueprint.tex profinite-cohom:functor-limit (d) (finite-layer cup, pointwise form)
theorem finiteLayerCup_apply (U : Subgroup G) [U.Normal] (p q : ℕ)
    (x : groupCohomology (Rep.quotientToInvariants A U) p)
    (y : groupCohomology (Rep.quotientToInvariants B U) q) :
    finiteLayerCup A B U p q x y
      = (groupCohomology.map (MonoidHom.id (G ⧸ U)) (tensorCoeff A B U) (p + q)).hom
          (cupH (Rep.quotientToInvariants A U) (Rep.quotientToInvariants B U) p q x y) :=
  rfl

variable {A B}

/-- **Compatibility of the finite-layer cups with inflation** (the naturality
underlying the diagonal cup system of clause (d)): for `V ≤ U` open normal, the
layer cup at the finer layer `V`, evaluated on inflated classes, equals the
inflation to `V` of the layer cup at `U`. Equivalently the coefficient-composed
layer cups `finiteLayerCup` form a morphism of direct systems from the diagonal
system `U ↦ Hᵖ(G/U,A^U) × Hᵍ(G/U,B^U)` to `finiteLayerSystem (A ⊗ B)`. This is
what lets the layer cups descend to the colimit as the profinite cup product. -/
-- blueprint.tex profinite-cohom:functor-limit (d) (layer cups are compatible with inflation)
theorem finiteLayerCup_inflation {V U : Subgroup G} [V.Normal] [U.Normal] (h : V ≤ U)
    (p q : ℕ) (x : groupCohomology (Rep.quotientToInvariants A U) p)
    (y : groupCohomology (Rep.quotientToInvariants B U) q) :
    finiteLayerCup A B V p q
        ((inflationMap (A := A) h p).hom x) ((inflationMap (A := B) h q).hom y)
      = (inflationMap (A := (A ⊗ B : Rep k G)) h (p + q)).hom
          (finiteLayerCup A B U p q x y) := by
  set φ := QuotientGroup.map (N := V) U (MonoidHom.id G) (by simpa using h) with hφ
  -- Peel the layer cups (`finiteLayerCup_apply`) and the tagged `inflationMap` wrapper.
  simp only [finiteLayerCup_apply, inflationMap]
  -- Rewrite the outer `cupH` on inflated classes via change-of-group naturality.
  rw [groupCohomology.cupH_map φ (Rep.quotientToInvariants A U) (Rep.quotientToInvariants B U)
      (Rep.quotientToInvariants A V) (Rep.quotientToInvariants B V)
    (fixedIncl h) (fixedIncl h)]
  -- Both sides are now `map`s applied to `cupH (Rep.quotientToInvariants A U)
  -- (Rep.quotientToInvariants B U) p q x y`;
  -- reduce to a morphism-level identity.
  set C := cupH (Rep.quotientToInvariants A U) (Rep.quotientToInvariants B U) p q x y with hC
  -- Package the two composite morphisms.
  have key :
      groupCohomology.map φ
            (cupCoeff φ (Rep.quotientToInvariants A U) (Rep.quotientToInvariants B U)
                (Rep.quotientToInvariants A V) (Rep.quotientToInvariants B V)
              (fixedIncl h) (fixedIncl h)) (p + q)
          ≫ groupCohomology.map (MonoidHom.id (G ⧸ V)) (tensorCoeff A B V) (p + q)
        = groupCohomology.map (MonoidHom.id (G ⧸ U)) (tensorCoeff A B U) (p + q)
          ≫ groupCohomology.map φ (fixedIncl (A := (A ⊗ B : Rep k G)) h) (p + q) := by
    rw [← groupCohomology.map_comp φ (MonoidHom.id (G ⧸ V))
        (cupCoeff φ (Rep.quotientToInvariants A U) (Rep.quotientToInvariants B U)
            (Rep.quotientToInvariants A V) (Rep.quotientToInvariants B V)
          (fixedIncl h) (fixedIncl h)) (tensorCoeff A B V),
      ← groupCohomology.map_comp
          (A := (Rep.quotientToInvariants A U ⊗ Rep.quotientToInvariants B U))
        (MonoidHom.id (G ⧸ U)) φ (tensorCoeff A B U)
        (fixedIncl (A := (A ⊗ B : Rep k G)) h)]
    refine groupCohomology.map_congr (by ext g; rfl) ?_ (p + q)
    rw [tensorCoeff_comp_fixedIncl, Rep.hom_comp_toLinearMap, Rep.hom_comp_toLinearMap,
      Rep.resMap_hom_toLinearMap, groupCohomology.cupCoeff_hom_toLinearMap,
      fixedIncl_hom_toLinearMap,
      fixedIncl_hom_toLinearMap, tensorFixedIncl_hom_toLinearMap]
  -- Apply the morphism identity to `C`.
  have h2 := congrArg (fun m : _ ⟶ _ => (ModuleCat.Hom.hom m) C) key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  exact h2

variable (A B) [TopologicalSpace G]

/-- The **diagonal cup system** (clause (d)): the finite-layer cups `finiteLayerCup`
form a bilinear morphism of direct systems from the diagonal factor system
`U ↦ Hᵖ(G/U,A^U) × Hᵍ(G/U,B^U)` (the pair of inflation systems
`finiteLayerSystem A p`, `finiteLayerSystem B q`) into the target inflation system
`finiteLayerSystem (A ⊗ B) (p+q)`. This packages `finiteLayerCup_inflation` in the
language of the `finiteLayerSystem` transition maps: cupping first and then
inflating (RHS) equals inflating both factors and then cupping (LHS). It is this
compatibility that lets the layer cups descend to the colimit as the profinite cup
product of clause (d). -/
-- blueprint.tex profinite-cohom:functor-limit (d)
-- (diagonal cup system: layer cups are a morphism of direct systems)
theorem finiteLayerCup_naturality (p q : ℕ) {U V : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ V)
    (x : (finiteLayerSystem A p).obj U) (y : (finiteLayerSystem B q).obj U) :
    finiteLayerCup A B (V.unop : Subgroup G) p q
        (((finiteLayerSystem A p).map f).hom x) (((finiteLayerSystem B q).map f).hom y)
      = ((finiteLayerSystem (A ⊗ B : Rep k G) (p + q)).map f).hom
          (finiteLayerCup A B (U.unop : Subgroup G) p q x y) :=
  finiteLayerCup_inflation
    (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx) p q x y

end FiniteLayerCup

end ContinuousCohomology
