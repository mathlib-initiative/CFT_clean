/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Induced

public import CFT.RepresentationTheory.Homological.TateCohomology.LongExactSequence

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeOfGroup

public import CFT.RepresentationTheory.Homological.TateCohomology.DualStandardComplex

public import CFT.RepresentationTheory.Homological.TateCohomology.StandardResolution

public import CFT.RepresentationTheory.Homological.TateCohomology.IhomShortExact

public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.RepresentationTheory.Rep.Res
public import Mathlib.RepresentationTheory.Induced
public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.GroupTheory.Divisible
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Abelian.Injective.Basic
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Foundations: dimension shifting — the modules `A_p`, `A₋p`, `I_G`, `J_G`

This module formalises the dimension-shifting proposition, blueprint
`\label{foundations:dim-shift}` (blueprint.tex line 665): the objects `A_p`, `A₋p`,
`I_G`, `J_G`; the iterated connecting-map isomorphisms `Hⁿ(H, A_p) ≅ Hⁿ⁺ᵖ(H, A)`,
`n ≥ 1` (`shiftUpIter_δ`, over every subgroup `H`, and `shiftUpIter_δ_G` over `G`);
the two-sided Tate shift (`tateShiftUpIso` / `tateShiftDownIso` over finite subgroups,
and the primed whole-group forms); the tensor identifications `A_p ≅ A ⊗ J_G^{⊗p}`,
`A₋p ≅ A ⊗ I_G^{⊗p}` (`shiftUpIter_tensorIso`, `shiftDownIter_tensorIso`); the dual
clause `Hom(A, V)_p ≅ Hom(A₋p, V)`, `Hom(A, V)₋p ≅ Hom(A_p, V)` for any coefficient
`V` (`shiftUpIter_ihom_iso`, `shiftDownIter_ihom_iso`); and the `k`-linear duals
`D I_G ≅ J_G`, `D J_G ≅ I_G` (`dualAugmentationIdealIso`, `dualNormQuotientIso`).

For a `G`-module `A` (an object of `Rep k G`, built on `Ind_G(A)` from
`CFT/Foundations/Induced.lean`) the basic objects are:

* `shiftUpHom A : A ⟶ ind A` — the inclusion of constants `a ↦ (σ ↦ a)`;
* `A₁ = shiftUp A = coker(A ↪ Ind_G A)` and inductively `A_p = shiftUpIter A p`
  with `A_0 = A`, `A_{p+1} = (A_p)₁`;
* for finite `G`, `normHom A : ind A ⟶ A`, `x ↦ Σ_{σ∈G} x(σ)`, and
  `A₋₁ = shiftDown A = ker(Ind_G A →[ν] A)`, `A₋p = shiftDownIter A p`;
* the augmentation ideal `I_G = augmentationIdeal = ker(ε : k[G] → k)` and the
  norm cokernel `J_G = normQuotient = coker(k →[N_G] k[G])`.

## Reuse

`skeleton.md` tags `foundations:dim-shift` as `build`. Mathlib has no packaged
dimension-shift or augmentation-ideal API, so we build the objects directly on
top of the `Rep` (co)limit machinery (`Rep k G` is abelian,
`Mathlib.RepresentationTheory.Rep.Iso`) and on `Rep.leftRegular` / `Rep.trivial`.
The augmentation map is `Finsupp.linearCombination k (fun _ => 1)` on
`k[G] = Rep.leftRegular k G`; the norm map is `n ↦ Σ_{g} single g n`.

The blueprint uses `k = ℤ`; we work over a general coefficient ring `k`, with the
weakest assumptions each part needs:

* `Ind_G(A)`, `shiftUp`/`shiftDown` (and their iterates), the defining short exact
  sequences, `I_G` and `J_G` need only `[Ring k]`. Over any such `k`, `I_G` is free for
  any monoid `G` (basis `{[g] - [1] : g ≠ 1}`) and finite when `G` is finite; `J_G`
  (finite group `G`) is finite free, with basis the images of `[g]`, `g ≠ 1`.
* Everything touching group (co)homology, Tate cohomology, or the tensor product /
  internal Hom of `Rep k G` (Mathlib's monoidal closed structure) needs
  `[CommRing k]`. The tensor identifications hold for every `[CommRing k]` and finite
  `G`: `A_p` uses only right-exactness of `A ⊗ -`, and `A₋p` uses that the augmentation
  sequence is `k`-split (section `n ↦ single 1 n`). No freeness of `I_G`, `J_G` is used.

The only `ℤ`-specific content is the character module `ℚ/ℤ` (`QZMod`) and its
injectivity, and the `p`-torsion lemmas `pSMul_*`.
-/

@[expose] public section

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (the idiom of `CFT/Foundations/Shapiro.lean`).
noncomputable local instance
    instFintypeOfFiniteLocal_RepresentationTheory_Homological_TateCohomology_DimensionShift
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

open CategoryTheory CategoryTheory.Limits

attribute [local implicit_reducible] CategoryTheory.ihom
attribute [local implicit_reducible] Rep.ihom

namespace TateCohomology

section Up

universe u

variable {k : Type*} {G : Type u} [Ring k]

/-- The constants linear map `A → Map(G, A)`, `a ↦ (σ ↦ a)`. -/
noncomputable def constLinearMap [Monoid G] (A : Rep.{u} k G) : A →ₗ[k] (G → A) where
  toFun a := fun _ => a
  map_add' a b := by ext; simp
  map_smul' c a := by ext; simp

-- Transparent wrapper (PORT_STANDARD.md §5), tagged so consumers need not unfold it in a proof
-- (task port-foundations-tag-pass-1-1): a `LinearMap.mk` of the explicit formula `a ↦ fun _ => a`.
attribute [implicit_reducible] constLinearMap

variable [Group G]

/-- The inclusion of constants `A ↪ Ind_G(A)`, `a ↦ (σ ↦ a)`, as a morphism of
`G`-modules. It is `G`-equivariant: `(g • const a)(τ) = g · a = const (g·a)(τ)`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def shiftUpHom (A : Rep.{u} k G) : A ⟶ ind A :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap A.ρ (indRep A)
    (constLinearMap A) (by
      intro g a
      ext τ
      simp [constLinearMap])

-- Transparent wrapper (PORT_STANDARD.md §5), tagged so consumers need not unfold it in a proof
-- (task port-foundations-tag-pass-1-1): `Rep.ofHom` of the named map `constLinearMap A`.
attribute [implicit_reducible] shiftUpHom

/-- The inclusion of constants sends `a` to the constant function `τ ↦ a`. -/
@[simp] lemma shiftUpHom_hom_apply (A : Rep.{u} k G) (a : A) (τ : G) :
    (shiftUpHom A).hom a τ = a := rfl

/-- `A₁ = coker(A ↪ Ind_G(A))`, the first (positive) dimension shift of `A`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
@[implicit_reducible]
noncomputable def shiftUp (A : Rep.{u} k G) : Rep.{u} k G := cokernel (shiftUpHom A)

/-- Iterated positive dimension shift `A_p`: `A_0 = A`, `A_{p+1} = (A_p)₁`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def shiftUpIter (A : Rep.{u} k G) : ℕ → Rep.{u} k G
  | 0 => A
  | (p + 1) => shiftUp (shiftUpIter A p)

-- Tagged (task port-foundations-tag-pass-1-1) although it is a *recursive* definition
-- (TechDebt.md Part I §8 makes that a separate decision, not a default): the four `shiftUpIter_δ_*`
-- proofs below must see the recursion equation `A_{p+1} = shiftUp A_p` inside the *type* of the
-- iterated connecting map, which neither `shiftUpIter_succ` nor any other API lemma can supply
-- (the unfolding happens in an implicit argument, not in the goal). Measured with
-- `scripts/seamprobe.py … --assume TateCohomology.shiftUpIter`: the four go from FAIL to OK.
attribute [implicit_reducible] shiftUpIter

@[simp] lemma shiftUpIter_zero (A : Rep.{u} k G) : shiftUpIter A 0 = A := rfl

@[simp] lemma shiftUpIter_succ (A : Rep.{u} k G) (p : ℕ) :
    shiftUpIter A (p + 1) = shiftUp (shiftUpIter A p) := rfl

/-- **Naturality of the constant-inclusion** on morphisms: for `f : A ⟶ B`, the
square `shiftUpHom A ≫ Ind_G(f) = f ≫ shiftUpHom B` commutes, since both send
`a` to the constant function `τ ↦ f(a)`. -/
lemma shiftUpHom_naturality {A B : Rep.{u} k G} (f : A ⟶ B) :
    shiftUpHom A ≫ (indFunctor (k := k) (G := G)).map f
      = f ≫ shiftUpHom B := by
  apply Rep.hom_ext
  ext a
  funext τ
  simp only [indFunctor_map]
  rfl

/-- **Functoriality of the positive dimension shift on isomorphisms.** An iso
`f : A ≅ B` induces `shiftUp A ≅ shiftUp B`, via `cokernel.mapIso` and the
naturality of the constant-inclusion `shiftUpHom` (`shiftUpHom_naturality`). -/
noncomputable def shiftUpMapIso {A B : Rep.{u} k G} (f : A ≅ B) :
    shiftUp A ≅ shiftUp B :=
  cokernel.mapIso (shiftUpHom A) (shiftUpHom B) f
    ((indFunctor (k := k) (G := G)).mapIso f) (by
      rw [Functor.mapIso_hom]; exact shiftUpHom_naturality f.hom)

-- Transparent wrapper (PORT_STANDARD.md §5), tagged so consumers need not unfold it in a proof
-- (task port-foundations-tag-pass-1-1): a `cokernel.mapIso` relabel.
attribute [implicit_reducible] shiftUpMapIso

end Up

section Down

universe u

variable {k : Type*} {G : Type u} [Ring k] [Finite G]

/-- The norm linear map `Map(G, A) → A`, `x ↦ Σ_{σ∈G} x(σ)` (finite `G`). -/
noncomputable def normLinearMap [Monoid G] (A : Rep.{u} k G) : (G → A) →ₗ[k] A where
  toFun x := ∑ σ : G, x σ
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]

-- Transparent wrapper (PORT_STANDARD.md §5), tagged so consumers need not unfold it in a proof
-- (task port-foundations-tag-pass-1-1): a `LinearMap.mk` of the explicit formula `x ↦ ∑ σ, x σ`.
attribute [implicit_reducible] normLinearMap

variable [Group G]

/-- The norm map `ν : Ind_G(A) → A`, `x ↦ Σ_{σ∈G} x(σ)`, as a morphism of
`G`-modules (finite `G`). Equivariance uses the reindexing `τ ↦ g τ`:
`ν(g • x) = Σ_τ g · x(g⁻¹τ) = g · Σ_σ x(σ) = g · ν(x)`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def normHom (A : Rep.{u} k G) : ind A ⟶ A :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap (indRep A) A.ρ
    (normLinearMap A) (by
      intro g x
      simp only [normLinearMap, LinearMap.coe_mk, AddHom.coe_mk, indRep_apply, map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ (fun τ => by simp))

-- Transparent wrapper (PORT_STANDARD.md §5), tagged so consumers need not unfold it in a proof
-- (task port-foundations-tag-pass-1-1): `Rep.ofHom` of the named map `normLinearMap A`.
attribute [implicit_reducible] normHom

@[simp] lemma normHom_hom_apply (A : Rep.{u} k G) (x : G → A) :
    (normHom A).hom x = ∑ σ : G, x σ := rfl

open Classical in
/-- The norm map is a retraction of the coordinate inclusion at any `τ`:
`ν (single τ a) = ∑_σ (single τ a) σ = a`, since only the `σ = τ` summand survives.
Stated for the coordinate inclusion `LinearMap.single` so it matches the map
appearing after `ihomIndLeftIso`; used by `preShortComplex_shiftDown_shortExact` (via
`normHom_comp_single`) and by downstream consumers in the original (not yet ported)
development (`CFT/Cup/TateBase.lean` directly, `CFT/Cup/TateDualShiftBridge.lean` via
`normHom_comp_single`) to identify
`ν ∘ (coordinate inclusion) = id`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma normHom_hom_single (A : Rep.{u} k G) (τ : G) (a : A.V) :
    (normHom A).hom.toLinearMap (LinearMap.single k (fun _ : G => A.V) τ a) = a := by
  rw [Representation.IntertwiningMap.toLinearMap_apply, normHom_hom_apply]
  simp

open Classical in
/-- Map-level form of `normHom_hom_single`: `ν ∘ₗ (coordinate inclusion at τ) = id`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma normHom_comp_single (A : Rep.{u} k G) (τ : G) :
    (normHom A).hom.toLinearMap ∘ₗ LinearMap.single k (fun _ : G => A.V) τ
      = LinearMap.id := by
  ext a
  simp only [LinearMap.id_apply]
  exact normHom_hom_single A τ a

/-- `A₋₁ = ker(Ind_G(A) →[ν] A)`, the first negative dimension shift of `A`
(finite `G`).
-- blueprint.tex foundations:dim-shift (Prop.) -/
@[implicit_reducible]
noncomputable def shiftDown (A : Rep.{u} k G) : Rep.{u} k G := kernel (normHom A)

/-- Iterated negative dimension shift `A₋p`: `A₋0 = A`, `A₋(p+1) = (A₋p)₋₁`
(finite `G`).
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def shiftDownIter (A : Rep.{u} k G) : ℕ → Rep.{u} k G
  | 0 => A
  | (p + 1) => shiftDown (shiftDownIter A p)

@[simp] lemma shiftDownIter_zero (A : Rep.{u} k G) : shiftDownIter A 0 = A := rfl

@[simp] lemma shiftDownIter_succ (A : Rep.{u} k G) (p : ℕ) :
    shiftDownIter A (p + 1) = shiftDown (shiftDownIter A p) := rfl

/-- **Naturality of the norm map** on morphisms: for `f : A ⟶ B`, the square
`Ind_G(f) ≫ ν_B = ν_A ≫ f` commutes, since both send `x` to `f(Σ_σ x(σ))`. This
is the dual analogue of `shiftUpHom_naturality`. See `indMap_comp_normHom` for the
same statement spelled with `indMap f`. -/
lemma normHom_naturality {A B : Rep.{u} k G} (f : A ⟶ B) :
    (indFunctor (k := k) (G := G)).map f ≫ normHom B
      = normHom A ≫ f := by
  apply Rep.hom_ext
  ext x
  simp [normHom_hom_apply, map_sum]

/-- **Norm naturality**, `indMap` spelling of `normHom_naturality` (the two agree since
`indFunctor.map f = indMap f` by `rfl`): `Ind_G(f) ≫ ν = ν ≫ f`. The norm map `ν` sums a
function's values, and `Ind_G(f)` post-composes with `f`, so both sides send
`x` to `∑_σ f(x σ) = f(∑_σ x σ)` (`map_sum`).
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma indMap_comp_normHom {A B : Rep.{u} k G} (f : A ⟶ B) :
    indMap f ≫ normHom B = normHom A ≫ f := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  ext x
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
    LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap,
    normHom_hom_apply, indMap_hom_apply, map_sum]

/-- **Functoriality of the negative dimension shift on isomorphisms.** An iso
`f : A ≅ B` induces `shiftDown A ≅ shiftDown B`, via `kernel.mapIso` and the
naturality of the norm map `normHom` (`normHom_naturality`). Dual analogue of
`shiftUpMapIso`. -/
noncomputable def shiftDownMapIso {A B : Rep.{u} k G} (f : A ≅ B) :
    shiftDown A ≅ shiftDown B :=
  kernel.mapIso (normHom A) (normHom B) ((indFunctor (k := k) (G := G)).mapIso f) f
    (by rw [Functor.mapIso_hom]; exact (normHom_naturality f.hom).symm)

end Down

section Augmentation

universe u

variable (k G : Type u) [Ring k] [Monoid G]

/-- The augmentation map `ε : k[G] → k`, `Σ r_g · g ↦ Σ r_g`, as a morphism of
`G`-modules (`k[G] = Rep.leftRegular`, target the trivial module `k`). It is
`G`-equivariant because left translation permutes the basis and the augmentation
counts total coefficient mass, invariant under `mapDomain`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def augmentationHom : Rep.leftRegular k G ⟶ Rep.trivial k G k :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap
    (Representation.ofMulAction k G G) (Representation.trivial k G k)
    ((Finsupp.linearCombination k (fun _ : G => (1 : k))).comp
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) (by
      intro g x
      simp [Representation.ofMulAction_def, Finsupp.linearCombination_mapDomain,
        Function.comp_def])

-- Transparent wrapper (PORT_STANDARD.md §5), tagged so consumers need not unfold it in a proof
-- (task port-foundations-tag-pass-1-1): `Rep.ofHom` of a composite of two named linear maps.
attribute [implicit_reducible] augmentationHom

/-- The augmentation ideal `I_G = ker(ε : k[G] → k)` as a `G`-module. The
blueprint uses `k = ℤ`; we state it over any ring `k` and any monoid `G`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
@[implicit_reducible]
noncomputable def augmentationIdeal : Rep k G := kernel (augmentationHom k G)

end Augmentation

section AugmentationNorm

variable (k G : Type u) [Ring k] [Group G]

/-- The norm map `N_G : k → k[G]`, `n ↦ Σ_{g∈G} n · g`, as a morphism of
`G`-modules from the trivial module `k` to `k[G] = Rep.leftRegular` (finite `G`).
It is `G`-equivariant since left translation permutes the summands `single g n`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def normElementHom [Finite G] :
    Rep.trivial k G k ⟶ Rep.leftRegular k G :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap
    (Representation.trivial k G k) (Representation.ofMulAction k G G)
    ({ toFun := fun n => ∑ g : G, MonoidAlgebra.single g n
       map_add' := fun a b => by simp [Finset.sum_add_distrib]
       map_smul' := fun c a => by simp [MonoidAlgebra.smul_single, Finset.smul_sum] })
    (by
      intro g n
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Representation.trivial_apply]
      rw [map_sum]
      simp only [Representation.ofMulAction_single]
      exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ (fun h => by simp))

-- Transparent wrapper (PORT_STANDARD.md §5), tagged so consumers need not unfold it in a proof
-- (task port-foundations-tag-pass-1-1): `Rep.ofHom` of the explicit map `n ↦ ∑ g, single g n`.
attribute [implicit_reducible] normElementHom

/-- The norm cokernel `J_G = coker(k →[N_G] k[G])` as a `G`-module (finite `G`).
The blueprint uses `k = ℤ`; we state it over any ring `k`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
@[implicit_reducible]
noncomputable def normQuotient [Finite G] : Rep k G := cokernel (normElementHom k G)

end AugmentationNorm

section AugmentationAPI

universe u

variable {k G : Type u} [Ring k] [Monoid G]

/-- `ε (single g c) = c`: the augmentation reads off the coefficient of a basis vector.
-- blueprint.tex foundations:dim-shift (Prop.) -/
@[simp] lemma augmentationHom_single (g : G) (c : k) :
    DFunLike.coe (F := (Representation.ofMulAction k G G).IntertwiningMap
      (Representation.trivial k G k)) (augmentationHom k G).hom (MonoidAlgebra.single g c) = c := by
  simp [augmentationHom, LinearMap.toIntertwiningMap, Finsupp.linearCombination_single]

end AugmentationAPI

section AugmentationAPI2

variable {k G : Type u} [Ring k] [Group G]

/-- Every coefficient of `N_G c = ∑_g single g c` is `c` (finite `G`).
-- blueprint.tex foundations:dim-shift (Prop.) -/
@[simp] lemma normElementHom_apply_coeff [Finite G] (c : k) (g : G) :
    (DFunLike.coe (F := (Representation.trivial k G k).IntertwiningMap
      (Representation.ofMulAction k G G)) (normElementHom k G).hom c).coeff g = c := by
  classical
  simp [normElementHom, LinearMap.toIntertwiningMap,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]

end AugmentationAPI2

section AugmentationFree

/-!
### `I_G` and `J_G` are free over any ring (finite for finite `G`)

Both modules have explicit bases indexed by `G ∖ {1}`:

* `I_G = ker ε` has basis `{[g] - [1] : g ≠ 1}`, for *any* monoid `G`: an element of `I_G`
  is determined by its coefficients away from `1` (the coefficient at `1` is minus their
  sum), and every family of such coefficients occurs.
* `J_G = coker N_G` has basis the images of `[g]`, `g ≠ 1` (finite `G`): the coefficient
  of `N_G` at `1` is `1`, so `k[G] = k·N_G ⊕ (span of [g], g ≠ 1)`.

No PID or torsion-freeness argument is needed. Over a domain, torsion-freeness of `I_G`
follows from freeness (`Module.Free` implies `Module.IsTorsionFree`).
-/

universe u

section LinearAlgebra

variable {k G : Type*} [Semiring k] [One G]

/-- Restriction of `x ∈ k[G]` to its coefficients away from `1`. -/
noncomputable def restrictNeOne : MonoidAlgebra k G →ₗ[k] ((({1}ᶜ : Set G)) →₀ k) :=
  Finsupp.lsubtypeDomain _ ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

-- Transparent wrapper (PORT_STANDARD.md §5), tagged so consumers need not unfold it in a proof
-- (task port-foundations-tag-pass-1-1): a composite of two Mathlib linear maps.
attribute [implicit_reducible] restrictNeOne

/-- Extension by zero at `1` of a coefficient family on `G ∖ {1}`. -/
noncomputable def extendNeOne : ((({1}ᶜ : Set G)) →₀ k) →ₗ[k] MonoidAlgebra k G :=
  (MonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap ∘ₗ Finsupp.lmapDomain k k Subtype.val

-- Transparent wrapper (PORT_STANDARD.md §5), tagged so consumers need not unfold it in a proof
-- (task port-foundations-tag-pass-1-1): a composite of two Mathlib linear maps.
attribute [implicit_reducible] extendNeOne

@[simp] lemma restrictNeOne_extendNeOne (c : ({1}ᶜ : Set G) →₀ k) :
    restrictNeOne (extendNeOne c) = c := by
  ext i
  simp [restrictNeOne, extendNeOne, Finsupp.lsubtypeDomain_apply,
    Finsupp.mapDomain_apply_of_injective Subtype.val_injective]

@[simp] lemma coeff_extendNeOne_one (c : ({1}ᶜ : Set G) →₀ k) :
    (extendNeOne c).coeff 1 = 0 := by
  simp [extendNeOne, Finsupp.mapDomain_of_notMem_range]

@[simp] lemma restrictNeOne_single_one (a : k) :
    restrictNeOne (MonoidAlgebra.single (1 : G) a) = 0 := by
  ext i
  simp [restrictNeOne, Finsupp.lsubtypeDomain_apply, MonoidAlgebra.coeff_single, Ne.symm i.2]

@[simp] lemma extendNeOne_single (i : ({1}ᶜ : Set G)) (a : k) :
    extendNeOne (Finsupp.single i a) = MonoidAlgebra.single (i : G) a := by
  simp [extendNeOne]

/-- `x = (x away from 1) + x(1)·[1]`. -/
lemma extendNeOne_restrictNeOne_add (x : MonoidAlgebra k G) :
    extendNeOne (restrictNeOne x) + MonoidAlgebra.single 1 (x.coeff 1) = x := by
  classical
  ext g
  by_cases hg : g = 1
  · subst hg; simp [MonoidAlgebra.coeff_single]
  · simpa [extendNeOne, restrictNeOne, MonoidAlgebra.coeff_single, Ne.symm hg,
      Finsupp.lsubtypeDomain_apply] using
      Finsupp.mapDomain_apply_of_injective Subtype.val_injective
        (Finsupp.subtypeDomain (· ∈ ({1}ᶜ : Set G)) x.coeff) ⟨g, hg⟩

end LinearAlgebra

/-- `x` away from `1` is `x - x(1)·[1]`. -/
lemma extendNeOne_restrictNeOne {k G : Type*} [Ring k] [One G] (x : MonoidAlgebra k G) :
    extendNeOne (restrictNeOne x) = x - MonoidAlgebra.single 1 (x.coeff 1) :=
  eq_sub_of_add_eq (extendNeOne_restrictNeOne_add x)

section AugmentationIdeal

variable {k G : Type u} [Ring k] [Monoid G]

/-- The underlying `k`-linear inclusion `I_G ↪ k[G]` of the augmentation ideal: the
underlying linear map of the categorical kernel inclusion `kernel.ι`. The codomain is
spelled `MonoidAlgebra k G` (the reduced carrier of `Rep.leftRegular k G`), which is the
form `simp` sees. -/
noncomputable def augmentationIdealIncl :
    (augmentationIdeal k G).V →ₗ[k] MonoidAlgebra k G :=
  (kernel.ι (augmentationHom k G)).hom.toLinearMap

/-- The inclusion `I_G ↪ k[G]` is injective (`kernel.ι` is a monomorphism, and a
monomorphism of `G`-modules is an injective underlying map). -/
lemma augmentationIdealIncl_injective :
    Function.Injective (augmentationIdealIncl (k := k) (G := G)) :=
  (Rep.mono_iff_injective (kernel.ι (augmentationHom k G))).1 inferInstance

/-- `I_G ↪ k[G] →[ε] k` is exact on underlying modules. -/
lemma augmentationIdealIncl_exact :
    Function.Exact (augmentationIdealIncl (k := k) (G := G)) (augmentationHom k G).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((ShortComplex.exact_kernel (augmentationHom k G)).map (forget₂ (Rep k G) (ModuleCat k)))

lemma restrictNeOne_comp_augmentationIdealIncl_bijective :
    Function.Bijective (restrictNeOne ∘ₗ augmentationIdealIncl (k := k) (G := G)) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [LinearMap.comp_apply] at hx
    apply augmentationIdealIncl_injective
    set y := augmentationIdealIncl x
    have hy : y = MonoidAlgebra.single 1 (y.coeff 1) := by
      simpa [hx] using (extendNeOne_restrictNeOne_add y).symm
    have hε : (augmentationHom k G).hom y = 0 := augmentationIdealIncl_exact.apply_apply_eq_zero x
    rw [hy, augmentationHom_single] at hε
    rw [map_zero, hy, hε, MonoidAlgebra.single_zero]
  · intro c
    set y := extendNeOne c - MonoidAlgebra.single 1 ((augmentationHom k G).hom (extendNeOne c))
    obtain ⟨x, hx⟩ := (augmentationIdealIncl_exact y).1 (by simp [y])
    exact ⟨x, by simp [hx, y]⟩

/-- `I_G ≃ₗ[k] (G ∖ {1} →₀ k)`: the coefficients away from `1` of an element of the
augmentation ideal determine it (its coefficient at `1` is minus their sum). -/
noncomputable def augmentationIdealEquiv :
    (augmentationIdeal k G).V ≃ₗ[k] ((({1}ᶜ : Set G)) →₀ k) :=
  LinearEquiv.ofBijective _ restrictNeOne_comp_augmentationIdealIncl_bijective

@[simp] lemma augmentationIdealEquiv_apply (x : (augmentationIdeal k G).V) :
    augmentationIdealEquiv x = restrictNeOne (augmentationIdealIncl x) :=
  LinearEquiv.ofBijective_apply _ _

/-- The basis `{[g] - [1] : g ≠ 1}` of the augmentation ideal, for any monoid `G`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
noncomputable def augmentationIdealBasis :
    Module.Basis ({1}ᶜ : Set G) k (augmentationIdeal k G).V :=
  Finsupp.basisSingleOne.map augmentationIdealEquiv.symm

-- Transparent wrapper (PORT_STANDARD.md §5), tagged so consumers need not unfold it in a proof
-- (task port-foundations-tag-pass-1-1): `Basis.map` of `Finsupp.basisSingleOne`.
attribute [implicit_reducible] augmentationIdealBasis

lemma augmentationIdealIncl_augmentationIdealBasis (i : ({1}ᶜ : Set G)) :
    augmentationIdealIncl (augmentationIdealBasis (k := k) i)
      = MonoidAlgebra.single (i : G) 1 - MonoidAlgebra.single 1 1 := by
  set x := augmentationIdealBasis (k := k) i
  have hr : restrictNeOne (augmentationIdealIncl x) = Finsupp.single i 1 := by
    rw [← augmentationIdealEquiv_apply]
    simp [x, augmentationIdealBasis]
  have hd := extendNeOne_restrictNeOne_add (augmentationIdealIncl x)
  have hε := augmentationIdealIncl_exact.apply_apply_eq_zero x
  rw [hr, extendNeOne_single] at hd
  rw [← hd, map_add, augmentationHom_single, augmentationHom_single] at hε
  rw [← hd, eq_neg_of_add_eq_zero_right hε, MonoidAlgebra.single_neg, sub_eq_add_neg]

/-- `I_G = augmentationIdeal k G` is a free `k`-module, with basis
`augmentationIdealBasis` (any monoid `G`, any ring `k`).
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
instance instFreeAugmentationIdealV : Module.Free k (augmentationIdeal k G).V :=
  .of_basis augmentationIdealBasis

/-- `I_G = augmentationIdeal k G` is a finite `k`-module (finite `G`).
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
instance instFiniteAugmentationIdealV [Finite G] : Module.Finite k (augmentationIdeal k G).V :=
  Module.Finite.equiv augmentationIdealEquiv.symm

end AugmentationIdeal

section NormQuotient

variable {k G : Type u} [Ring k] [Group G] [Finite G]

lemma normQuotientπ_surjective :
    Function.Surjective (cokernel.π (normElementHom k G)).hom :=
  (Rep.epi_iff_surjective (cokernel.π (normElementHom k G))).1 inferInstance

/-- `k →[N_G] k[G] →[π] J_G` is exact on underlying modules. -/
lemma normQuotientπ_exact :
    Function.Exact (normElementHom k G).hom (cokernel.π (normElementHom k G)).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((ShortComplex.exact_cokernel (normElementHom k G)).map (forget₂ (Rep k G) (ModuleCat k)))

lemma normQuotientπ_comp_extendNeOne_bijective :
    Function.Bijective
      ((cokernel.π (normElementHom k G)).hom.toLinearMap ∘ₗ extendNeOne (k := k) (G := G)) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    rw [LinearMap.comp_apply] at hc
    obtain ⟨a, ha⟩ := (normQuotientπ_exact (extendNeOne c)).1 hc
    have ha0 : a = 0 := by simpa using congr_arg (MonoidAlgebra.coeff · 1) ha
    rw [← restrictNeOne_extendNeOne c, ← ha, ha0, map_zero, map_zero]
  · intro j
    obtain ⟨y, rfl⟩ := normQuotientπ_surjective j
    refine ⟨restrictNeOne y - restrictNeOne ((normElementHom k G).hom (y.coeff 1)), ?_⟩
    simp [extendNeOne_restrictNeOne, normQuotientπ_exact.apply_apply_eq_zero]

/-- `(G ∖ {1} →₀ k) ≃ₗ[k] J_G`: the images of `single g 1`, `g ≠ 1`, form a basis of
`J_G = k[G] / k·N_G` (the coefficient at `1` of `N_G` is `1`). -/
noncomputable def normQuotientEquiv :
    ((({1}ᶜ : Set G)) →₀ k) ≃ₗ[k] (normQuotient k G).V :=
  LinearEquiv.ofBijective _ normQuotientπ_comp_extendNeOne_bijective

@[simp] lemma normQuotientEquiv_apply (c : ({1}ᶜ : Set G) →₀ k) :
    normQuotientEquiv c = (cokernel.π (normElementHom k G)).hom (extendNeOne c) :=
  LinearEquiv.ofBijective_apply _ _

/-- The basis `{π [g] : g ≠ 1}` of `J_G = coker N_G`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
noncomputable def normQuotientBasis :
    Module.Basis ({1}ᶜ : Set G) k (normQuotient k G).V :=
  Finsupp.basisSingleOne.map normQuotientEquiv

/-- Not `@[simp]`: after `simp` rewrites with it, the two sides of a goal stated in the
same spelling differ in the `AddCommMonoid` instance on `MonoidAlgebra k G` (`Rep.hV1` of
`Rep.leftRegular` vs `MonoidAlgebra.instAddCommMonoid`), which `simp`'s closing `rfl`
does not see through; use it with `rw`. -/
lemma normQuotientBasis_apply (i : ({1}ᶜ : Set G)) :
    normQuotientBasis (k := k) i
      = (cokernel.π (normElementHom k G)).hom (MonoidAlgebra.single (i : G) 1) := by
  rw [normQuotientBasis, Module.Basis.map_apply, Finsupp.coe_basisSingleOne,
    normQuotientEquiv_apply, extendNeOne_single]

/-- **`J_G` is a free `k`-module**, with basis `normQuotientBasis` (finite `G`, any
ring `k`).
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
instance normQuotientV_free : Module.Free k (normQuotient k G).V :=
  .of_basis normQuotientBasis

/-- **`J_G` is a finite `k`-module** (finite `G`).
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
instance normQuotientV_finite : Module.Finite k (normQuotient k G).V :=
  Module.Finite.equiv normQuotientEquiv

end NormQuotient

end AugmentationFree


section ShortExact

universe u

variable {k : Type*} {G : Type u} [Ring k] [Group G]

/-- The inclusion of constants `A ↪ Ind_G(A)` is a monomorphism: on underlying
`k`-modules it is `constLinearMap A : a ↦ (σ ↦ a)`, which is injective because
`G` is inhabited (evaluate a constant function at `1`).
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma mono_shiftUpHom (A : Rep.{u} k G) : Mono (shiftUpHom A) := by
  rw [Rep.mono_iff_injective]
  intro a b h
  have h1 : ((shiftUpHom A).hom a) (1 : G) = ((shiftUpHom A).hom b) (1 : G) :=
    congrFun h 1
  simpa using h1

/-- The defining short exact sequence `0 → A → Ind_G(A) → A₁ → 0` of `G`-modules,
realised as the cokernel sequence of the inclusion of constants (`shiftUp A` is
`cokernel (shiftUpHom A)` by definition).
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def shiftUpShortComplex (A : Rep.{u} k G) : ShortComplex (Rep.{u} k G) :=
  ShortComplex.mk (shiftUpHom A) (cokernel.π (shiftUpHom A)) (cokernel.condition _)

-- Transparent wrapper (PORT_STANDARD.md §5): a `ShortComplex.mk` of two already-defined maps,
-- with no data of its own. Tagging it lets consumers see `X₁`/`X₂`/`X₃`/`f`/`g` at `.implicit`
-- transparency instead of unfolding the definition in a proof (task port-foundations-tag-pass-1).
attribute [implicit_reducible] shiftUpShortComplex

/-- The sequence `0 → A → Ind_G(A) → A₁ → 0` is short exact: exactness is the
cokernel-sequence exactness, `mono_f` is `mono_shiftUpHom`, and `epi_g` is the
built-in epi of the cokernel projection.
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma shiftUpShortComplex_shortExact (A : Rep.{u} k G) :
    (shiftUpShortComplex A).ShortExact where
  exact := ShortComplex.cokernelSequence_exact _
  mono_f := mono_shiftUpHom A
  epi_g := by dsimp [shiftUpShortComplex]; infer_instance

/-! ### Functoriality of `shiftUp` and the whnf-safe `TateCohomology.δ` shift-up bridge
(`cup-12-5-4-1-2`)

These pieces expose the positive dimension shift as a functor of the coefficient
module at the level of the defining short exact sequence, and package the
naturality of the Tate connecting map `TateCohomology.δ` across the two shift-up short exact
sequences related by a `G`-module map `f : A ⟶ B`. Keeping this bridge in the
Foundations layer — where `shiftUp`/`shiftUpShortComplex` are fixed by the
definitions in scope — lets downstream callers (e.g. the slot-C associativity
shift in `CFT/Cup/TateAssocShiftRight.lean` of the original, not yet ported, development)
close the SES bridge with a plain `rw`/`exact` on
already-fixed objects, avoiding the ModuleCat/cokernel `whnf` defeq blowup that
arises when the same specialisation of `TateCohomology.δ_naturality` is elaborated inline
against the associator-transported objects. -/

/-- **Functoriality of the positive dimension shift.** A `G`-module map
`f : A ⟶ B` induces `shiftUp A ⟶ shiftUp B` on the cokernels of the
constant-inclusions, using naturality of `shiftUpHom` (`shiftUpHom_naturality`).
Generalises `shiftUpMapIso` (which handles isomorphisms) to arbitrary maps. -/
-- blueprint.tex foundations:dim-shift (Prop.)
noncomputable def shiftUpMap {A B : Rep.{u} k G} (f : A ⟶ B) : shiftUp A ⟶ shiftUp B :=
  cokernel.map (shiftUpHom A) (shiftUpHom B) f (indMap f) (shiftUpHom_naturality f)

/-- The `shiftUp`-projection ladder for `shiftUpMap f`:
`cokernel.π (shiftUpHom A) ≫ shiftUpMap f = Ind_G(f) ≫ cokernel.π (shiftUpHom B)`. -/
-- blueprint.tex foundations:dim-shift (Prop.)
@[reassoc]
theorem cokernelπ_shiftUpMap {A B : Rep.{u} k G} (f : A ⟶ B) :
    cokernel.π (shiftUpHom A) ≫ shiftUpMap f
      = indMap f ≫ cokernel.π (shiftUpHom B) := by
  rw [shiftUpMap, cokernel.π_desc]

/-- The morphism of shift-up short complexes
`shiftUpShortComplex A ⟶ shiftUpShortComplex B` induced by a `G`-module map
`f : A ⟶ B`, with `X₁`-component `f`, `X₂`-component `Ind_G(f)` and
`X₃`-component `shiftUpMap f` (functoriality of `shiftUp`). Feeding this to
`TateCohomology.δ_naturality` transports the connecting map `TateCohomology.δ` of
`shiftUpShortComplex A`
to that of `shiftUpShortComplex B`. -/
-- blueprint.tex foundations:dim-shift (Prop.); foundations:tate-les (Thm. 1.12)
-- Transparent wrapper (PORT_STANDARD.md §5): a `ShortComplex.Hom` record of the already-defined
-- maps `f`, `indMap f`, `shiftUpMap f` (with their two ladder proofs), no data of its own.
-- Tagged so consumers see `τ₁`/`τ₂`/`τ₃` at `.implicit` transparency (task port-cup-l13-1).
@[implicit_reducible]
noncomputable def shiftUpShortComplexHom {A B : Rep.{u} k G} (f : A ⟶ B) :
    shiftUpShortComplex A ⟶ shiftUpShortComplex B where
  τ₁ := f
  τ₂ := indMap f
  τ₃ := shiftUpMap f
  comm₁₂ := (shiftUpHom_naturality f).symm
  comm₂₃ := (cokernelπ_shiftUpMap f).symm

@[simp] theorem shiftUpShortComplexHom_τ₁ {A B : Rep.{u} k G} (f : A ⟶ B) :
    (shiftUpShortComplexHom f).τ₁ = f := rfl

@[simp] theorem shiftUpShortComplexHom_τ₃ {A B : Rep.{u} k G} (f : A ⟶ B) :
    (shiftUpShortComplexHom f).τ₃ = shiftUpMap f := rfl

section Res

/-- The restriction of the defining sequence `0 → A → Ind_G(A) → A₁ → 0` to a
subgroup `H ⊆ G` is again short exact. The blueprint's "closed `H`" is the
general subgroup here: the topology enters only through the acyclicity input, not
the short-exactness of this sequence. Uses that `Rep.resFunctor H.subtype` is
exact (Mathlib's `Rep.instPreservesLimitsResFunctor` /
`Rep.instPreservesColimitsResFunctor`).
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma shiftUpShortComplex_res_shortExact (A : Rep.{u} k G) (H : Subgroup G) :
    ((shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).ShortExact :=
  (shiftUpShortComplex_shortExact A).map_of_exact _

end Res

end ShortExact

section DeltaShift

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- **Single-step dimension shift, `n = 0`** (blueprint `foundations:dim-shift`,
tex line 665): the connecting map `δ : H⁰(H, A₁) → H¹(H, A)` of the restricted
defining sequence `0 → A → Ind_G(A) → A₁ → 0` is surjective (an epimorphism),
over every subgroup `H ⊆ G`. From exactness of the long exact sequence at
`H¹(H, A)` (`H⁰(H, A₁) →[δ] H¹(H, A) → H¹(H, Ind_G A)`) with `H¹(H, Ind_G A) = 0`
(`isZero_groupCohomology_ind`, degree `1 ≥ 1`), `δ` is epi.
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma shiftUp_δ_surjective (A : Rep k G) (H : Subgroup G) :
    Epi (groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) 0 1 rfl) :=
  groupCohomology.epi_δ_of_isZero (shiftUpShortComplex_res_shortExact A H) 0
    (isZero_groupCohomology_ind A H 1 one_pos)

/-- **Single-step dimension shift, `n > 0`** (blueprint `foundations:dim-shift`,
tex line 665): the connecting map `δ : Hⁿ(H, A₁) → Hⁿ⁺¹(H, A)` of the restricted
defining sequence `0 → A → Ind_G(A) → A₁ → 0` is an isomorphism, over every
subgroup `H ⊆ G` and every `n ≥ 1`. From exactness of the long exact sequence at
`Hⁿ(H, A₁)` (`Hⁿ(Ind) → Hⁿ(A₁) →[δ] Hⁿ⁺¹(A)`) and at `Hⁿ⁺¹(H, A)`
(`Hⁿ(A₁) →[δ] Hⁿ⁺¹(A) → Hⁿ⁺¹(Ind)`) with both `Hⁿ(H, Ind_G A) = 0` and
`Hⁿ⁺¹(H, Ind_G A) = 0` (`isZero_groupCohomology_ind`, degrees `n, n+1 ≥ 1`),
`δ` is both mono and epi, hence iso in the abelian category `Rep k H`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma shiftUp_δ_iso (A : Rep k G) (H : Subgroup G) (n : ℕ) (hn : 0 < n) :
    IsIso (groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) n (n + 1) rfl) :=
  groupCohomology.isIso_δ_of_isZero (shiftUpShortComplex_res_shortExact A H) n
    (isZero_groupCohomology_ind A H n hn)
    (isZero_groupCohomology_ind A H (n + 1) n.succ_pos)

/-- **Iterated dimension shift** (blueprint `foundations:dim-shift`, tex line
665): the `p`-fold connecting map `δ^p : Hⁿ(H, A_p) → Hⁿ⁺ᵖ(H, A)` over a subgroup
`H ⊆ G`, where `A_p = shiftUpIter A p`. Defined by recursion on `p`: `δ^0` is the
identity (up to `n + 0 = n`), and `δ^{p+1}` composes the single-step connecting
map `Hⁿ(H, A_{p+1}) = Hⁿ(H, (A_p)₁) →[δ] Hⁿ⁺¹(H, A_p)` with the iterate
`δ^p : Hⁿ⁺¹(H, A_p) → H^{(n+1)+p}(H, A)` (degree bookkeeping `(n+1)+p = n+(p+1)`).
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def shiftUpIter_δ (A : Rep k G) (H : Subgroup G) :
    (n p : ℕ) → (groupCohomology ((Rep.resFunctor H.subtype).obj (shiftUpIter A p)) n ⟶
      groupCohomology ((Rep.resFunctor H.subtype).obj A) (n + p))
  | n, 0 => eqToHom (by rw [shiftUpIter_zero, Nat.add_zero])
  | n, (p + 1) =>
      groupCohomology.δ (shiftUpShortComplex_res_shortExact (shiftUpIter A p) H) n (n + 1) rfl ≫
        shiftUpIter_δ A H (n + 1) p ≫ eqToHom (by congr 1; omega)

/-- **Iterated dimension shift, `n > 0`** (blueprint `foundations:dim-shift`, tex
line 665): `δ^p : Hⁿ(H, A_p) → Hⁿ⁺ᵖ(H, A)` is an isomorphism (`IsIso`) over every
subgroup `H ⊆ G` and every `n ≥ 1`. By induction on `p` (generalising `n`): the
base is `eqToHom` (iso), and the step composes the single-step iso
`shiftUp_δ_iso` (at `n > 0`) with the iterate `δ^p` at degree `n + 1 > 0`, which
is an isomorphism by the induction hypothesis; a composite of isomorphisms is an
isomorphism.
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma shiftUpIter_δ_iso (A : Rep k G) (H : Subgroup G) (n p : ℕ) (hn : 0 < n) :
    IsIso (shiftUpIter_δ A H n p) := by
  induction p generalizing n with
  | zero => rw [shiftUpIter_δ]; infer_instance
  | succ p ih =>
    rw [shiftUpIter_δ]
    have h1 : IsIso (groupCohomology.δ (shiftUpShortComplex_res_shortExact (shiftUpIter A p) H)
        n (n + 1) rfl) := shiftUp_δ_iso _ H n hn
    have h2 : IsIso (shiftUpIter_δ A H (n + 1) p) := ih (n + 1) (Nat.succ_pos n)
    exact IsIso.comp_isIso' h1 (IsIso.comp_isIso' h2 inferInstance)

/-- **Iterated dimension shift, `n = 0`** (blueprint `foundations:dim-shift`, tex
line 665): `δ^p : H⁰(H, A_p) → Hᵖ(H, A)` is surjective (`Epi`) over every
subgroup `H ⊆ G`. By induction on `p`: the base is `eqToHom` (iso), and the step
composes the single-step epi `shiftUp_δ_surjective` (at `n = 0`) with the iterate
`δ^p` at degree `1`, which is an isomorphism by `shiftUpIter_δ_iso`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma shiftUpIter_δ_surjective (A : Rep k G) (H : Subgroup G) (p : ℕ) :
    Epi (shiftUpIter_δ A H 0 p) := by
  induction p with
  | zero => rw [shiftUpIter_δ]; infer_instance
  | succ p _ =>
    rw [shiftUpIter_δ]
    have h1 : Epi (groupCohomology.δ (shiftUpShortComplex_res_shortExact (shiftUpIter A p) H)
        0 (0 + 1) rfl) := shiftUp_δ_surjective _ H
    have h2 : IsIso (shiftUpIter_δ A H (0 + 1) p) := shiftUpIter_δ_iso A H 1 p Nat.one_pos
    exact epi_comp' h1 (epi_comp' (IsSplitEpi.epi (f := shiftUpIter_δ A H (0 + 1) p))
      (IsSplitEpi.epi (f := eqToHom (by congr 1; omega))))

/-! The naturality of the dimension-shift connecting map `δ` (single-step
`conj_shiftUp_δ_naturality`, iterated `conj_shiftUpIter_δ_naturality`, blueprint
`foundations:conj`, Prop. 1.18) is stated and proved in `ChangeCompat.lean`: it
consumes the general change-of-group δ-naturality `conj_comm_δ` from that file,
and ChangeCompat imports DimensionShift, so the lemmas must live downstream of
both to avoid an import cycle. -/

/-! ### Whole-group iterated dimension shift `δ^p` over `G`

The subgroup-level `shiftUpIter_δ` above is stated over `Rep.resFunctor H.subtype`.
For the `res∘cor = [G:H]` transfer (`foundations:cor-res`) we also need the
defining sequence's iterated connecting map over the *whole group* `G` — i.e. the
special case `H = G` — built directly from `shiftUpShortComplex_shortExact` and
the whole-group acyclicity `isZero_groupCohomology_ind_top`. It is the exact
analogue of the subgroup version and shares the same recursion/degree bookkeeping. -/

/-- **Single-step whole-group dimension shift, `n = 0`**: the connecting map
`δ : H⁰(G, A₁) → H¹(G, A)` of the defining sequence `0 → A → Ind_G(A) → A₁ → 0`
is surjective, from `H¹(G, Ind_G A) = 0` (`isZero_groupCohomology_ind_top`).
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma shiftUp_δ_G_surjective (A : Rep k G) :
    Epi (groupCohomology.δ (shiftUpShortComplex_shortExact A) 0 1 rfl) :=
  groupCohomology.epi_δ_of_isZero (shiftUpShortComplex_shortExact A) 0
    (isZero_groupCohomology_ind_top A 0)

/-- **Single-step whole-group dimension shift, `n > 0`**: the connecting map
`δ : Hⁿ(G, A₁) → Hⁿ⁺¹(G, A)` is an isomorphism for `n ≥ 1`, from
`Hⁿ(G, Ind_G A) = Hⁿ⁺¹(G, Ind_G A) = 0` (`isZero_groupCohomology_ind_top`).
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma shiftUp_δ_G_iso (A : Rep k G) (n : ℕ) (hn : 0 < n) :
    IsIso (groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact groupCohomology.isIso_δ_of_isZero (shiftUpShortComplex_shortExact A) (m + 1)
    (isZero_groupCohomology_ind_top A m) (isZero_groupCohomology_ind_top A (m + 1))

/-- **Iterated whole-group dimension shift** `δ^p : Hⁿ(G, A_p) → Hⁿ⁺ᵖ(G, A)`,
the `H = G` analogue of `shiftUpIter_δ`. Same recursion: `δ^0` is the identity
(up to `n + 0 = n`), and `δ^{p+1}` composes the single-step connecting map
`Hⁿ(G, A_{p+1}) →[δ] Hⁿ⁺¹(G, A_p)` with the iterate `δ^p` (degree bookkeeping
`(n+1)+p = n+(p+1)`).
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def shiftUpIter_δ_G (A : Rep.{u} k G) :
    (n p : ℕ) → (@groupCohomology k G _ _ (shiftUpIter A p) n ⟶ @groupCohomology k G _ _ A (n + p))
  | n, 0 => eqToHom (by rw [shiftUpIter_zero, Nat.add_zero])
  | n, (p + 1) =>
      groupCohomology.δ (X := shiftUpShortComplex (shiftUpIter A p))
          (shiftUpShortComplex_shortExact (shiftUpIter A p)) n (n + 1) rfl ≫
        shiftUpIter_δ_G A (n + 1) p ≫ eqToHom (by congr 1; omega)

/-- **Iterated whole-group dimension shift, `n > 0`**: `δ^p : Hⁿ(G, A_p) →
Hⁿ⁺ᵖ(G, A)` is an isomorphism for `n ≥ 1` (analogue of `shiftUpIter_δ_iso`).
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma shiftUpIter_δ_G_iso (A : Rep k G) (n p : ℕ) (hn : 0 < n) :
    IsIso (shiftUpIter_δ_G A n p) := by
  induction p generalizing n with
  | zero => rw [shiftUpIter_δ_G]; infer_instance
  | succ p ih =>
    rw [shiftUpIter_δ_G]
    have h1 : IsIso (groupCohomology.δ (shiftUpShortComplex_shortExact (shiftUpIter A p))
        n (n + 1) rfl) := shiftUp_δ_G_iso _ n hn
    have h2 : IsIso (shiftUpIter_δ_G A (n + 1) p) := ih (n + 1) (Nat.succ_pos n)
    exact IsIso.comp_isIso' h1 (IsIso.comp_isIso' h2 inferInstance)

/-- **Iterated whole-group dimension shift, `n = 0`**: `δ^p : H⁰(G, A_p) →
Hᵖ(G, A)` is surjective (analogue of `shiftUpIter_δ_surjective`). This is the
degree-0 surjectivity the `res∘cor = [G:H]` transfer needs.
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma shiftUpIter_δ_G_surjective (A : Rep k G) (p : ℕ) :
    Epi (shiftUpIter_δ_G A 0 p) := by
  induction p with
  | zero => rw [shiftUpIter_δ_G]; infer_instance
  | succ p _ =>
    rw [shiftUpIter_δ_G]
    have h1 : Epi (groupCohomology.δ (shiftUpShortComplex_shortExact (shiftUpIter A p))
        0 (0 + 1) rfl) := shiftUp_δ_G_surjective _
    have h2 : IsIso (shiftUpIter_δ_G A (0 + 1) p) := shiftUpIter_δ_G_iso A 1 p Nat.one_pos
    exact epi_comp' h1 (epi_comp' (IsSplitEpi.epi (f := shiftUpIter_δ_G A (0 + 1) p))
      (IsSplitEpi.epi (f := eqToHom (by congr 1; omega))))

end DeltaShift

section TateShift

universe u

variable {k G : Type u} [CommRing k] [Group G]

variable [Finite G]

/-- **Whnf-safe shift-up SES bridge for `TateCohomology.δ` naturality** (`cup-12-5-4-1-2`).
The Tate connecting map `TateCohomology.δ` is natural across the two shift-up short exact
sequences `0 → A → Ind_G A → shiftUp A → 0` and `0 → B → Ind_G B → shiftUp B → 0`
related by a `G`-module map `f : A ⟶ B`. This is the specialisation of
`TateCohomology.δ_naturality` to `F := shiftUpShortComplexHom f` (whose `τ₁ = f` and
`τ₃ = shiftUpMap f`), stated and proven here in the Foundations layer.

The statement is phrased in terms of the `ShortComplex`-morphism projections
`(shiftUpShortComplexHom f).τ₁` / `.τ₃` (rather than `f` / `shiftUpMap f`
directly) so that BOTH `TateCohomology.δ` occurrences and BOTH `tateCohomologyFunctor.map`
occurrences land on the *same syntactic* `shiftUpShortComplex _` component
objects. This keeps elaboration of the statement a syntactic match against
`TateCohomology.δ_naturality` and avoids the ModuleCat/cokernel `whnf`/`isDefEq` blowup
triggered when `shiftUp _ = cokernel (shiftUpHom _)` and
`(shiftUpShortComplex _).X₃` must be reconciled by defeq (as happens for the
inline specialisation against associator-transported objects, documented in
cup-12-5-4-1 runs 6–7). Downstream callers recover the `f` / `shiftUpMap f`
form via the `@[simp]` projection lemmas `shiftUpShortComplexHom_τ₁` /
`shiftUpShortComplexHom_τ₃`, whose rewrites only touch the shallow
`X₁ = A` / `X₃ = shiftUp _` reductions, not the deep cokernel defeq. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12): `δ` is natural.
theorem tateδ_shiftUpShortComplex_naturality {A B : Rep k G} (f : A ⟶ B) (n : ℤ) :
    TateCohomology.δ (shiftUpShortComplex_shortExact A) n
        ≫ (tateCohomologyFunctor (n + 1)).map (shiftUpShortComplexHom f).τ₁
      = (tateCohomologyFunctor n).map (shiftUpShortComplexHom f).τ₃
          ≫ TateCohomology.δ (shiftUpShortComplex_shortExact B) n :=
  TateCohomology.δ_naturality (shiftUpShortComplex_shortExact A)
    (shiftUpShortComplex_shortExact B) (shiftUpShortComplexHom f) n

end TateShift

section ShiftDownShortExact

universe u

variable {k G : Type u} [Ring k] [Group G] [Finite G]

/-- The defining short complex `0 → A₋₁ → Ind_G(A) → A → 0` (finite `G`), with
`A₋₁ = ker(Ind_G(A) →[ν] A)` and `Ind_G(A) → A` the norm map `ν`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def shiftDownShortComplex (A : Rep k G) : ShortComplex (Rep k G) :=
  ShortComplex.mk (kernel.ι (normHom A)) (normHom A) (kernel.condition _)

-- Transparent wrapper (PORT_STANDARD.md §5): a `ShortComplex.mk` of two already-defined maps,
-- with no data of its own (task port-foundations-tag-pass-1).
attribute [implicit_reducible] shiftDownShortComplex

/-- The defining sequence `0 → A₋₁ → Ind_G(A) → A → 0` is short exact (finite
`G`): `A₋₁ = ker(ν)` and the norm map `ν : Ind_G(A) → A` is an epimorphism.
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma shiftDownShortComplex_shortExact (A : Rep k G) :
    (shiftDownShortComplex A).ShortExact := by
  have hepi : Epi (normHom A) := by
    rw [Rep.epi_iff_surjective]
    intro a
    -- The map `x ↦ Σ_{σ} x(σ)` is surjective: send `a` to the function supported
    -- at the identity, `σ ↦ if σ = 1 then a else 0`, whose sum is `a`.
    classical
    refine ⟨fun σ => if σ = 1 then a else 0, ?_⟩
    simp
  exact
    { exact := ShortComplex.kernelSequence_exact (normHom A)
      mono_f := by dsimp [shiftDownShortComplex]; infer_instance
      epi_g := hepi }

end ShiftDownShortExact

section TateShiftIso

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-- **One-step positive Tate shift** (finite `G`): for every subgroup `H ⊆ G`,
`Ĥⁿ(H, A) ≅ Ĥⁿ⁻¹(H, A₁)`. This is the connecting isomorphism of the Tate long
exact sequence attached to `0 → A → Ind_G(A) → A₁ → 0`: since `Ind_G(A)` is
Tate-acyclic over `H` (`isZero_tateCohomology_ind`), the connecting map
`δ : Ĥⁿ⁻¹(H, A₁) → Ĥⁿ(H, A)` is an isomorphism in every degree.
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def tateShiftUpStepIso (A : Rep k G) (H : Subgroup G) [Finite H]
    (n : ℤ) :
    tateCohomology (Rep.res H.subtype A) n ≅
      tateCohomology (Rep.res H.subtype (shiftUp A)) (n - 1) := by
  -- Restrict the defining short exact sequence `0 → A → Ind_G A → A₁ → 0` to `H`.
  -- `Rep.resFunctor H.subtype` is exact (Mathlib's `PreservesLimits`/`PreservesColimits`
  -- instances for `Rep.resFunctor`), so it preserves short exactness.
  have hSE :
      ((shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).ShortExact :=
    (shiftUpShortComplex_shortExact A).map_of_exact (Rep.resFunctor H.subtype)
  -- The middle term `Res^G_H Ind_G(A)` is Tate-acyclic in every degree.
  have hz1 : IsZero (tateCohomology (Rep.res H.subtype (ind A)) (n - 1)) :=
    isZero_tateCohomology_ind A H (n - 1)
  have hz2 : IsZero (tateCohomology (Rep.res H.subtype (ind A)) (n - 1 + 1)) :=
    isZero_tateCohomology_ind A H (n - 1 + 1)
  -- With both neighbours zero the connecting map at degree `n-1` is mono+epi.
  have hmono : Mono (TateCohomology.δ hSE (n - 1)) :=
    (TateCohomology.exact₃ hSE (n - 1)).mono_g (hz1.eq_of_src _ _)
  have hepi : Epi (TateCohomology.δ hSE (n - 1)) :=
    (TateCohomology.exact₁ hSE (n - 1)).epi_f (hz2.eq_of_tgt _ _)
  haveI : IsIso (TateCohomology.δ hSE (n - 1)) := isIso_of_mono_of_epi _
  -- Invert the connecting iso and correct the degree `(n-1)+1 = n`.
  refine (eqToIso ?_).trans (asIso (TateCohomology.δ hSE (n - 1))).symm
  congr 1
  ring

/-- API for `tateShiftUpStepIso` (its intended unfolding point, `rfl`): the one-step positive
shift is the degree correction followed by the inverse of the connecting iso
`TateCohomology.δ hSE (n - 1)`, for any witnesses of short exactness and invertibility.
Consumers rewrite with this instead of unfolding the tactic-built definition. -/
lemma tateShiftUpStepIso_hom_eq (A : Rep k G) (H : Subgroup G) [Finite H] (n : ℤ)
    (hSE : ((shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).ShortExact)
    (hpf : tateCohomology (Rep.res H.subtype A) n
      = tateCohomology (Rep.res H.subtype A) (n - 1 + 1))
    (hiso : IsIso (TateCohomology.δ hSE (n - 1))) :
    (tateShiftUpStepIso A H n).hom
      = (eqToIso hpf).hom ≫
        (show tateCohomology (Rep.res H.subtype (shiftUp A)) (n - 1)
            ≅ tateCohomology (Rep.res H.subtype A) (n - 1 + 1) from
          @asIso _ _ _ _ (TateCohomology.δ hSE (n - 1)) hiso).inv :=
  rfl

/-- **One-step negative Tate shift** (finite `G`): for every subgroup `H ⊆ G`,
`Ĥⁿ(H, A) ≅ Ĥⁿ⁺¹(H, A₋₁)`. This is the connecting isomorphism of the Tate long
exact sequence attached to `0 → A₋₁ → Ind_G(A) → A → 0`, using Tate-acyclicity
of `Ind_G(A)` over `H`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def tateShiftDownStepIso (A : Rep k G) (H : Subgroup G) [Finite H]
    (n : ℤ) :
    tateCohomology (Rep.res H.subtype A) n ≅
      tateCohomology (Rep.res H.subtype (shiftDown A)) (n + 1) := by
  -- Restrict the short exact sequence `0 → A₋₁ → Ind_G(A) → A → 0` to `H`.
  have hSE := (Rep.shortExact_res H.subtype).2 (shiftDownShortComplex_shortExact A)
  -- The restricted middle term `Res^G_H Ind_G(A)` is Tate-acyclic in every degree.
  have hmidn : IsZero (tateCohomology (Rep.res H.subtype (ind A)) n) :=
    isZero_tateCohomology_ind A H n
  have hmidn1 : IsZero (tateCohomology (Rep.res H.subtype (ind A)) (n + 1)) :=
    isZero_tateCohomology_ind A H (n + 1)
  -- The connecting map `δ : Ĥⁿ(H, A) → Ĥⁿ⁺¹(H, A₋₁)` is both mono and epi.
  -- Its (co)domain Tate groups sit at reducibility-sensitive definitional depth,
  -- so we thread the `Mono`/`Epi`/`IsIso` witnesses explicitly rather than via
  -- typeclass synthesis (which normalises only at reducible transparency).
  have hmono : Mono (TateCohomology.δ hSE n) :=
    (TateCohomology.exact₃ hSE n).mono_g (hmidn.eq_zero_of_src _)
  have hepi : Epi (TateCohomology.δ hSE n) :=
    (TateCohomology.exact₁ hSE n).epi_f (hmidn1.eq_zero_of_tgt _)
  have hiso : IsIso (TateCohomology.δ hSE n) :=
    @isIso_of_mono_of_epi (ModuleCat k) _ _ _ _ (TateCohomology.δ hSE n) hmono hepi
  exact @asIso _ _ _ _ (TateCohomology.δ hSE n) hiso

/-- API for `tateShiftDownStepIso` (its intended unfolding point, `rfl`): the one-step negative
shift is the connecting map `TateCohomology.δ hSE n`, for any witness of short exactness.
Consumers rewrite with this instead of unfolding the tactic-built definition. -/
lemma tateShiftDownStepIso_hom_eq (A : Rep k G) (H : Subgroup G) [Finite H] (n : ℤ)
    (hSE : ((shiftDownShortComplex A).map (Rep.resFunctor H.subtype)).ShortExact) :
    (tateShiftDownStepIso A H n).hom = TateCohomology.δ hSE n :=
  rfl

/-- **Two-sided Tate dimension shift, positive direction** (finite `G`): for
every subgroup `H ⊆ G` and all `n ∈ ℤ`, `p ∈ ℕ`,
`Ĥⁿ(H, A) ≅ Ĥⁿ⁻ᵖ(H, A_p)`. Obtained by iterating the one-step shift.
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def tateShiftUpIso (A : Rep k G) (H : Subgroup G) [Finite H]
    (n : ℤ) : (p : ℕ) →
    tateCohomology (Rep.res H.subtype A) n ≅
      tateCohomology (Rep.res H.subtype (shiftUpIter A p)) (n - p)
  | 0 => eqToIso (by simp)
  | (p + 1) =>
      (tateShiftUpIso A H n p).trans <|
        (tateShiftUpStepIso (shiftUpIter A p) H (n - p)).trans <|
          eqToIso (by rw [shiftUpIter_succ]; push_cast; ring_nf)

/-- **Two-sided Tate dimension shift, negative direction** (finite `G`): for
every subgroup `H ⊆ G` and all `n ∈ ℤ`, `p ∈ ℕ`,
`Ĥⁿ(H, A) ≅ Ĥⁿ⁺ᵖ(H, A₋p)`. Together with `tateShiftUpIso` this realises the
blueprint clause `Ĥⁿ(H, A) ≅ Ĥⁿ⁻ᵖ(H, A_p)` for all `n, p ∈ ℤ` (positive `p`
via the up-shift, negative `p` via the down-shift `A₋|p|`).
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def tateShiftDownIso (A : Rep k G) (H : Subgroup G) [Finite H]
    (n : ℤ) : (p : ℕ) →
    tateCohomology (Rep.res H.subtype A) n ≅
      tateCohomology (Rep.res H.subtype (shiftDownIter A p)) (n + p)
  | 0 => eqToIso (by simp)
  | (p + 1) =>
      (tateShiftDownIso A H n p).trans <|
        (tateShiftDownStepIso (shiftDownIter A p) H (n + p)).trans <|
          eqToIso (by rw [shiftDownIter_succ]; push_cast; ring_nf)

end TateShiftIso

section TensorIdentifications

open MonoidalCategory

universe u v

/-- Iterated tensor power `M^{⊗p}` of a `G`-module `M`: `M^{⊗0} = 𝟙_ (Rep k G)`
(the monoidal unit, the trivial module `k`) and `M^{⊗(p+1)} = M^{⊗p} ⊗ M`.
Used to state the dimension-shift tensor identifications `A_p ≅ A ⊗ J_G^{⊗p}`,
`A₋p ≅ A ⊗ I_G^{⊗p}` of blueprint `foundations:dim-shift`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def tensorPow {k G : Type*} [CommRing k] [Group G] (M : Rep k G) :
    ℕ → Rep k G
  | 0 => 𝟙_ (Rep k G)
  | (p + 1) => tensorPow M p ⊗ M

@[simp] lemma tensorPow_zero {k G : Type*} [CommRing k] [Group G] (M : Rep k G) :
    tensorPow M 0 = 𝟙_ (Rep k G) := rfl

@[simp] lemma tensorPow_succ {k G : Type*} [CommRing k] [Group G] (M : Rep k G)
    (p : ℕ) : tensorPow M (p + 1) = tensorPow M p ⊗ M := rfl

/-- **Base isomorphism `Ind_G(k) ≅ k[G]`** (finite `G`, any ring `k`): the
induced module of the trivial `G`-module `k` is the group ring `k[G] = Rep.leftRegular k G`.
On underlying modules this is `(G → k) ≅ (G →₀ k)` (finite `G`), `x ↦ Σ_τ single τ (x τ)`,
which intertwines the `ind` action `(σ x)(τ) = x(σ⁻¹ τ)` (trivial values) with the
left-regular action `σ • single g n = single (σg) n`. The blueprint uses `k = ℤ`.
-- blueprint.tex foundations:dim-shift (Prop.), base lemma (tex line 665) -/
noncomputable def indTrivialIso {k : Type u} {G : Type v} [Ring k] [Group G] [Finite G] :
    ind (Rep.trivial k G k) ≅ Rep.leftRegular k G :=
  (Rep.mkIso <| Representation.Equiv.mk
    (MonoidAlgebra.coeffLinearEquiv k ≪≫ₗ Finsupp.linearEquivFunOnFinite k k G) (by
      intro g
      ext x τ
      simpa using Finsupp.single_apply_left (mul_right_injective g) x (g⁻¹ * τ) (1 : k))).symm

/-- **An additive functor preserves the kernel of a split epimorphism.** The
splitting lemma (`binaryBiconeOfIsSplitEpiOfKernel`) exhibits `ker f ⊕ Y ≅ X` as
a binary biproduct with `ker f → X` as its inclusion and `f` as its projection;
any additive functor preserves finite biproducts, so it sends this biproduct to a
biproduct whose corresponding inclusion `F(ker f → X)` is a kernel of `F f`. -/
theorem preservesLimit_parallelPair_of_isSplitEpi
    {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    {X Y : C} (f : X ⟶ Y) [IsSplitEpi f] [HasKernel f]
    (F : C ⥤ D) [F.Additive] :
    PreservesLimit (parallelPair f 0) F := by
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  let c : KernelFork f := KernelFork.ofι (kernel.ι f) (kernel.condition f)
  have i : IsLimit c := kernelIsKernel f
  have hb := isBilimitBinaryBiconeOfIsSplitEpiOfKernel i
  have hFb := isBinaryBilimitOfPreserves F hb
  have hker :=
    (F.mapBinaryBicone (binaryBiconeOfIsSplitEpiOfKernel i)).isLimitSndKernelFork
      hFb.isLimit
  apply preservesLimit_of_preserves_limit_cone i
  exact (KernelFork.isLimitMapConeEquiv c F).symm hker

section TensorIsoMonoid

variable {k G : Type u} [Monoid G]

/-- The underlying augmentation map `ε : k[G] → k` is a split epimorphism of
`k`-modules: `n ↦ single 1 n` is a `k`-linear (not `G`-equivariant) section,
since `ε(single 1 n) = n`. No finiteness of `G` is needed. -/
instance isSplitEpi_forget_augmentationHom [Ring k] :
    IsSplitEpi ((forget₂ (Rep k G) (ModuleCat k)).map (augmentationHom k G)) :=
  IsSplitEpi.mk' ⟨ModuleCat.ofHom (MonoidAlgebra.lsingle (R := k) (1 : G)), by
    rw [Rep.forget₂_moduleCat_map]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro n
    simp⟩

/-- **Left tensoring preserves the augmentation kernel**: for every `G`-module `B`, the
functor `tensorLeft B` preserves the kernel of the augmentation `ε = augmentationHom k G`.
Mathematically this holds because the augmentation sequence `0 → I_G → k[G] →[ε] k → 0`
splits as a sequence of `k`-modules (`k`-section `n ↦ single 1 n`), so `B ⊗ -` keeps
it exact; the underlying-module tensor computed in `Rep k G` therefore preserves
the kernel. This is the load-bearing exactness fact behind the negative-shift
base lemma `shiftDown_tensorIso`. No finiteness of `G` is needed.
-- blueprint.tex foundations:dim-shift (Prop.), base lemma (tex line 665) -/
noncomputable instance tensorLeft_preservesKernel_augmentationHom [CommRing k] (B : Rep k G) :
    PreservesLimit (parallelPair (augmentationHom k G) 0) (tensorLeft B) := by
  -- `tensorLeft B ⋙ forget₂ ≅ forget₂ ⋙ tensorLeft B.V` (tensor computed on modules).
  have e : tensorLeft B ⋙ forget₂ (Rep k G) (ModuleCat k) ≅
      forget₂ (Rep k G) (ModuleCat k) ⋙ MonoidalCategory.tensorLeft (ModuleCat.of k B) :=
    NatIso.ofComponents (fun X => Iso.refl _) (by
      intro X Y f
      ext : 1
      simp [ModuleCat.hom_whiskerLeft, Rep.forget₂_moduleCat_map])
  -- Underlying augmentation is split epi ⇒ additive `tensorLeft B.V` preserves its kernel.
  have hmod : PreservesLimit
      (parallelPair ((forget₂ (Rep k G) (ModuleCat k)).map (augmentationHom k G)) 0)
      (MonoidalCategory.tensorLeft (ModuleCat.of k B)) :=
    preservesLimit_parallelPair_of_isSplitEpi _ _
  have hdiag : PreservesLimit
      (parallelPair (augmentationHom k G) 0 ⋙ forget₂ (Rep k G) (ModuleCat k))
      (MonoidalCategory.tensorLeft (ModuleCat.of k B)) :=
    preservesLimit_of_iso_diagram (MonoidalCategory.tensorLeft (ModuleCat.of k B))
      (K₁ := parallelPair ((forget₂ (Rep k G) (ModuleCat k)).map (augmentationHom k G)) 0)
      (parallelPairIsoMk (Iso.refl _) (Iso.refl _))
  -- Compose (`forget₂` preserves the finite kernel), transport back along `e`,
  -- and reflect through the faithful exact `forget₂`.
  have : PreservesLimit (parallelPair (augmentationHom k G) 0)
      (tensorLeft B ⋙ forget₂ (Rep k G) (ModuleCat k)) :=
    preservesLimit_of_natIso _ e.symm
  exact preservesLimit_of_reflects_of_preserves (tensorLeft B)
    (forget₂ (Rep k G) (ModuleCat k))

end TensorIsoMonoid

section TensorIso

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-- The underlying `G`-module equivalence `B ⊗ k[G] ≃ Ind_G(B)` (finite `G`),
sending `b ⊗ single σ 1 ↦ (τ ↦ if τ = σ then b else 0)` with inverse
`x ↦ Σ_σ x(σ) ⊗ single σ 1`. Built from the standard tensor identification
`B ⊗ (G →₀ k) ≃ (G →₀ B) ≃ (G → B)`, checked `G`-equivariant against the
diagonal action on `B ⊗ k[G]` and the `Ind_G` action on `Map(G, B)`.
Stated over a general `CommRing k`; the blueprint uses `k = ℤ`.
-- blueprint.tex foundations:ind (Def. 1.9, finite-`G` clause `Ind_G(A) ≅ A ⊗ ℤ[G]`) -/
noncomputable def indTensorRepEquiv (B : Rep k G) :
    (B.ρ.tprod (Representation.ofMulAction k G G)).Equiv (indRep B) := by
  classical
  refine Representation.Equiv.mk
    (TensorProduct.congr (LinearEquiv.refl k B) (MonoidAlgebra.coeffLinearEquiv k) ≪≫ₗ
      TensorProduct.finsuppScalarRight k k B G ≪≫ₗ Finsupp.linearEquivFunOnFinite k B G) ?_
  intro g
  apply TensorProduct.ext'
  intro b p
  funext τ
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    Representation.tprod_apply, TensorProduct.map_tmul,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    MonoidAlgebra.coeffLinearEquiv_apply,
    Finsupp.linearEquivFunOnFinite_apply,
    TensorProduct.finsuppScalarRight_apply_tmul_apply, indRep_apply,
    Representation.coeff_ofMulAction, map_smul, smul_eq_mul]

/-- **For finite `G` there is a `G`-isomorphism `Ind_G(B) ≅ B ⊗ k[G]`**
(blueprint `foundations:ind`, the finite-`G` clause `Ind_G(A) ≅ A ⊗ ℤ[G]`). On
underlying modules the map is `x ↦ Σ_σ x(σ) ⊗ single σ 1`, with inverse
determined on `b ⊗ single σ 1` by `τ ↦ if τ = σ then b else 0`. This is the
prerequisite `G`-module isomorphism used by the negative-shift tensor
identification `foundations:dim-shift`. Stated over a general `CommRing k`.
-- blueprint.tex foundations:ind (Def. 1.9, finite-`G` clause) -/
noncomputable def indTensorIso (B : Rep k G) :
    ind B ≅ B ⊗ Rep.leftRegular k G :=
  (Rep.mkIso (indTensorRepEquiv B)).symm

/-- Value of the inverse of the projection formula on a pure tensor. Not `@[simp]`:
`simp` normalises the carrier `↑(B ⊗ Rep.leftRegular k G)` of the left-hand side
first (`types_congr_hom`), after which the lemma no longer matches. -/
lemma indTensorIso_inv_hom_tmul (B : Rep k G)
    (b : B) (w : MonoidAlgebra k G) (τ : G) :
    ((indTensorIso B).inv.hom (b ⊗ₜ w)) τ = w.coeff τ • b := by
  classical
  simp [indTensorIso, indTensorRepEquiv]

/-- **Compatibility `ν ↔ id_B ⊗ ε`** (blueprint `foundations:dim-shift`): the
composite `Ind_G(B) ≅ B ⊗ k[G] --(𝟙_B ⊗ ε)--> B ⊗ 𝟙_ ≅ B` equals the norm map
`ν = normHom B`. Here `ε = augmentationHom` and the final `B ⊗ 𝟙_ ≅ B` is the
right unitor. This is the identity the negative-shift base lemma needs, since it
identifies `A₋₁ = ker ν` with `B ⊗ I_G` under `indTensorIso`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
theorem indTensorIso_hom_augmentation (B : Rep k G) :
    (indTensorIso B).hom ≫ (B ◁ augmentationHom k G) ≫ (ρ_ B).hom = normHom B := by
  classical
  rw [← Iso.eq_inv_comp]
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply TensorProduct.ext'
  intro b w
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | add w₁ w₂ h₁ h₂ =>
      simp only [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
  | single σ r =>
      -- LHS: `ε(single σ r) • b = r • b`; RHS: `ν(e(b ⊗ single σ r)) = Σ_τ (single σ r)(τ) • b`.
      simp only [Representation.IntertwiningMap.coe_toLinearMap, Rep.hom_comp,
        Representation.IntertwiningMap.comp_apply, Rep.hom_whiskerLeft, Rep.hom_hom_rightUnitor]
      rw [Representation.IntertwiningMap.lTensor_apply, augmentationHom_single,
        normHom_hom_apply]
      rw [Finset.sum_congr rfl fun x _ =>
        indTensorIso_inv_hom_tmul B b (MonoidAlgebra.single σ r) x]
      simp [Finsupp.single_apply]

/-- **Compatibility square** for the base dimension-shift iso: under the
projection-formula iso `indTensorIso : Ind_G(A) ≅ A ⊗ k[G]` and the right unitor,
the inclusion of constants `shiftUpHom A : A ⟶ Ind_G(A)` corresponds to
`A ◁ N_G : A ⊗ 𝟙_ ⟶ A ⊗ k[G]`, where `N_G = normElementHom`. Concretely, both
composites send `a` to `(τ ↦ a) ∈ Map(G, A)` (the constant function), since
`Θ(a ⊗ Σ_g single g 1)(τ) = Σ_g [τ = g]·a = a`.
-- blueprint.tex foundations:dim-shift (Prop.), base lemma (tex line 665) -/
lemma shiftUpHom_indTensorIso_compat (B : Rep k G) :
    shiftUpHom B ≫ (indTensorIso B).hom
      = (ρ_ B).symm.hom ≫ (tensorLeft B).map (normElementHom k G) := by
  rw [← Iso.eq_comp_inv, curriedTensor_obj_map]
  apply Rep.hom_ext
  ext b
  funext τ
  simp only [Representation.IntertwiningMap.coe_toLinearMap, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply, Iso.symm_hom,
    Rep.hom_inv_rightUnitor, Rep.hom_whiskerLeft, Representation.Equiv.coe_toIntertwiningMap,
    Representation.TensorProduct.rid_symm_apply, shiftUpHom_hom_apply]
  rw [Representation.IntertwiningMap.lTensor_apply, indTensorIso_inv_hom_tmul,
    normElementHom_apply_coeff, one_smul]

/-- **Base dimension-shift tensor iso** `A₁ ≅ A ⊗ J_G` (finite `G`, any commutative
ring `k`): the first positive shift of `A` is `A` tensored with the norm cokernel
`J_G = normQuotient`.

Proof route (blueprint, tex line 665): `A₁ = coker(A ↪ Ind_G(A))`. Identify
`Ind_G(A) ≅ A ⊗ k[G]` via `indTensorIso`; under this iso the inclusion of
constants `shiftUpHom A` becomes `(ρ_ A).inv ≫ (A ◁ N_G)`
(`shiftUpHom_indTensorIso_compat`). Since `A ⊗ -` is right exact — `tensorLeft A`
preserves colimits because `Rep k G` is monoidal closed — it preserves the cokernel:
`coker(A ◁ N_G) ≅ A ⊗ coker(N_G) = A ⊗ J_G`. No freeness of `J_G` is used.
-- blueprint.tex foundations:dim-shift (Prop.), base lemma (tex line 665) -/
noncomputable def shiftUpBaseIso (B : Rep k G) :
    shiftUp B ≅ B ⊗ normQuotient k G :=
  cokernel.mapIso (shiftUpHom B) ((tensorLeft B).map (normElementHom k G))
    (ρ_ B).symm (indTensorIso B) (shiftUpHom_indTensorIso_compat B) ≪≫
    (PreservesCokernel.iso (tensorLeft B) (normElementHom k G)).symm

/-- **Tensor identification, positive shift**: `A_p ≅ A ⊗ J_G^{⊗p}` for `p ≥ 0`
(finite `G`, any commutative ring `k`), as a `G`-module isomorphism, where
`J_G = normQuotient` is the norm cokernel.
Proof: induction on `p`, applying the base lemma `shiftUpBaseIso` (`B₁ ≅ B ⊗ J_G`) to
`B = A_p`, then the inductive hypothesis tensored with `J_G`, then the associator.
(Blueprint route: `Ind_G(k) ≅ k[G]` and the sequence `0 → k →[N_G] k[G] → J_G → 0`
tensored with `A`, iterated.)
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def shiftUpIter_tensorIso (A : Rep k G) :
    (p : ℕ) → shiftUpIter A p ≅ A ⊗ tensorPow (normQuotient k G) p
  -- `p = 0`: `shiftUpIter A 0 = A` and `tensorPow _ 0 = 𝟙_`, so the right
  -- unitor `A ⊗ 𝟙_ ≅ A` (inverted) gives the iso.
  | 0 => (ρ_ A).symm
  -- `p+1`: `shiftUpIter A (p+1) = shiftUp (shiftUpIter A p)`; apply the base
  -- lemma, then the IH tensored on the right by `J_G`, then the associator
  -- (with `tensorPow_succ : tensorPow _ p ⊗ J_G = tensorPow _ (p+1)`, defeq).
  | (p + 1) =>
    shiftUpBaseIso (shiftUpIter A p) ≪≫
      tensorIso (shiftUpIter_tensorIso A p) (Iso.refl (normQuotient k G)) ≪≫
      α_ A (tensorPow (normQuotient k G) p) (normQuotient k G)

/-- **Negative-shift base lemma** `A₋₁ ≅ A ⊗ I_G` (finite `G`, any commutative ring `k`):
the first negative dimension shift `shiftDown B = ker(ν : Ind_G(B) → B)` is `B` tensored
with the augmentation ideal `I_G = augmentationIdeal k G`.

Proof route (blueprint, tex line 665): the compatibility
`indTensorIso_hom_augmentation` writes `ν = normHom B` as
`(indTensorIso B).hom ≫ (B ◁ ε) ≫ (ρ_ B).hom` with the two outer maps
isomorphisms, so `ker ν ≅ ker(B ◁ ε)`. Since the augmentation sequence splits
over `k`, `tensorLeft B` preserves the kernel of `ε`
(`tensorLeft_preservesKernel_augmentationHom`), giving
`ker(B ◁ ε) ≅ B ⊗ ker ε = B ⊗ I_G`. No freeness of `I_G` is used.
-- blueprint.tex foundations:dim-shift (Prop.), base lemma (tex line 665) -/
noncomputable def shiftDown_tensorIso (B : Rep k G) :
    shiftDown B ≅ B ⊗ augmentationIdeal k G :=
  kernelIsoOfEq (indTensorIso_hom_augmentation B).symm ≪≫
    kernelIsIsoComp (indTensorIso B).hom
      ((B ◁ augmentationHom k G) ≫ (ρ_ B).hom) ≪≫
    kernelCompMono (B ◁ augmentationHom k G) (ρ_ B).hom ≪≫
    (PreservesKernel.iso (tensorLeft B) (augmentationHom k G)).symm

/-- **Tensor identification, negative shift**: `A₋p ≅ A ⊗ I_G^{⊗p}` for `p ≥ 0`
(finite `G`, any commutative ring `k`), as a `G`-module isomorphism, where
`I_G = augmentationIdeal`.
Proof: induction on `p`, applying the base lemma `shiftDown_tensorIso`
(`B₋₁ ≅ B ⊗ I_G`) to `B = A₋p`, then the inductive hypothesis tensored with `I_G`, then
the associator. (Blueprint route: `Ind_G(k) ≅ k[G]` and the sequence
`0 → I_G → k[G] →[ε] k → 0` tensored with `A`, iterated.)
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def shiftDownIter_tensorIso (A : Rep k G) :
    (p : ℕ) → shiftDownIter A p ≅ A ⊗ tensorPow (augmentationIdeal k G) p
  -- `p = 0`: `shiftDownIter A 0 = A` and `tensorPow _ 0 = 𝟙_`, so the right
  -- unitor `A ⊗ 𝟙_ ≅ A` (inverted) gives the iso.
  | 0 => (ρ_ A).symm
  -- `p+1`: `shiftDownIter A (p+1) = shiftDown (shiftDownIter A p)`; apply the
  -- base lemma `shiftDown_tensorIso`, then the IH tensored on the right by
  -- `I_G`, then the associator (with `tensorPow_succ`, defeq).
  | (p + 1) =>
    shiftDown_tensorIso (shiftDownIter A p) ≪≫
      tensorIso (shiftDownIter_tensorIso A p) (Iso.refl (augmentationIdeal k G)) ≪≫
      α_ A (tensorPow (augmentationIdeal k G) p) (augmentationIdeal k G)

end TensorIso

section IhomElementApply

variable {k : Type u} {G : Type v} [CommRing k] [Group G]

/-- **Element-apply for `MonoidalClosed.curry` in `Rep k G`.** Currying a morphism
`g : A ⊗ Y ⟶ X` gives, evaluated on an element `y : Y`, the `k`-linear map
`a ↦ g (a ⊗ₜ y)`. This is `Rep.tensorHomEquiv` (`Rep.homEquiv_def`) read off on
elements. The internal-hom carrier `((ihom A).obj X).V` is `A.V →ₗ[k] X.V` only up to
unfolding, so the coercion to a function is spelled with an explicit
`DFunLike.coe (F := A.V →ₗ[k] X.V)` (the device Mathlib uses in `Rep.ihom_obj_ρ_apply`).
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
lemma curry_hom_apply {A Y X : Rep k G} (g : A ⊗ Y ⟶ X) (y : Y) (a : A) :
    DFunLike.coe (F := A.V →ₗ[k] X.V) ((MonoidalClosed.curry g).hom y) a
      = g.hom (a ⊗ₜ[k] y) := by
  rw [← MonoidalClosed.homEquiv_apply_eq, Rep.homEquiv_def]
  rfl

/-- Underlying-map description of `MonoidalClosed.pre f` in `Rep k G`:
precomposition with `f`. For `f : B ⟶ A` and `φ : Hom_k(A, X)`,
`(pre f).app X` sends `φ` to `φ ∘ f`. -/
lemma pre_app_hom_apply {A B X : Rep k G} (f : B ⟶ A)
    (φ : ↑((ihom A).obj X)) :
    ((MonoidalClosed.pre f).app X).hom.toLinearMap φ
      = (((φ : ↑A →ₗ[k] ↑X).comp f.hom.toLinearMap : ↑B →ₗ[k] ↑X) :
          ↑((Rep.ihom B).obj X)) := by
  refine LinearMap.ext fun b => ?_
  have key := MonoidalClosed.id_tensor_pre_app_comp_ev f X
  have h := congrArg
    (fun m => (Rep.Hom.hom m).toLinearMap (TensorProduct.tmul k b φ)) key
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply,
    Rep.hom_whiskerLeft, Rep.hom_whiskerRight] at h
  -- Evaluate the two evaluation pairings: `ev(a ⊗ ψ) = ψ a`.
  rw [Rep.ihom_ev_app_hom, Rep.ihom_ev_app_hom] at h
  exact h

end IhomElementApply

/-- **Reflection helper: the contravariant `k`-linear dual keeps a `k`-split short
complex short exact.**

If the underlying `k`-module sequence of a short complex `S` in `Rep k G` admits a
`k`-splitting `sM`, then applying the contravariant `k`-linear dual
`kLinearDualFunctor k G = Hom_k(-, k)` to `S.op` yields a *short exact* sequence.

Proof route (mirrors `tensorRight_shortExact_of_forgetSplitting`, which the original,
not yet ported, development has in `CFT/Cyclic/Periodicity.lean` and
`CFT/Cup/GradedCommShift.lean`, dualised): reflect
short-exactness through the faithful exact `forget₂ (Rep k G) (ModuleCat k)`; on
underlying modules the dual functor is identified with the `ModuleCat` contravariant internal-hom
`Hom_k(-, forget₂ (trivial))` via `TateCohomology.ihomInto_forget₂_natIso`, an
additive functor (`internalHomFlip_additive`), so it maps the (opposite of the)
`k`-splitting `sM.op` to a splitting — hence a short exact sequence. No finiteness
of `G` is needed.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
theorem kLinearDual_shortExact_of_forgetSplitting {k : Type u} {G : Type v} [CommRing k] [Group G]
    {S : ShortComplex (Rep k G)}
    (sM : (S.map (forget₂ (Rep k G) (ModuleCat k))).Splitting) :
    (S.op.map (Rep.kLinearDualFunctor k G)).ShortExact := by
  apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
    (forget₂ (Rep k G) (ModuleCat k))
  -- `((S.op.map F).map forget₂) = S.op.map (F ⋙ forget₂)`
  rw [← ShortComplex.map_comp]
  -- Transport along the natural iso `F ⋙ forget₂ ≅ forget₂.op ⋙ Hom_k(-, forget₂ trivial)`.
  refine ShortComplex.shortExact_of_iso
    (S.op.mapNatIso (ihomInto_forget₂_natIso (Rep.trivial k G k))).symm ?_
  -- The `ModuleCat` dual functor is additive, so it maps the split complex
  -- `(S.map forget₂).op` to a split (hence short exact) complex.
  exact ((sM.op).map
    ((MonoidalClosed.internalHom (C := ModuleCat k)).flip.obj
      ((forget₂ (Rep k G) (ModuleCat k)).obj (Rep.trivial k G k)))).shortExact

section FiniteFree

variable {k : Type u} {G : Type v} [CommRing k] [Group G]

/-- **General dualizability of a finitely generated projective `G`-module.**
For `N M : Rep k G` (any `CommRing k`) with `N` **finitely generated projective** as a
`k`-module (e.g. finite free),
the canonical dualizability map is an isomorphism `Hom_k(N, k) ⊗ M ≅ Hom_k(N, M)`,
i.e. `(Rep.ihom N).obj (Rep.trivial k G k) ⊗ M ≅ (Rep.ihom N).obj M`.

On underlying `k`-modules this is the classical `dualTensorHomEquiv`
`Hom_k(N, k) ⊗ M ≅ Hom_k(N, M)` (valid because `N` is finitely generated projective).
The underlying map
sends `φ ⊗ m` to `n ↦ φ(n) • m`; `G`-equivariance holds because the diagonal action on
the tensor and the conjugation action on `Hom_k(N, M)` both twist by `M.ρ g` on
the value and by `N.ρ g⁻¹` on the argument, which match.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
noncomputable def ihomTrivialTensorFiniteFree_iso (M N : Rep k G)
    [Module.Projective k N.V] [Module.Finite k N.V] :
    (Rep.ihom N).obj (Rep.trivial k G k) ⊗ M ≅ (Rep.ihom N).obj M :=
  Rep.mkIso <| Representation.Equiv.mk (dualTensorHomEquiv k N.V M.V)
    (fun g => by
      simp only [Representation.tprod_apply]
      exact Representation.dualTensorHom_comm N.ρ M.ρ g)

/-- **General dualizability of a finitely generated projective `G`-module**
(`M`-first form).
Braiding the `Hom_k(N, k)`-first identification `ihomTrivialTensorFiniteFree_iso` gives
`M ⊗ Hom_k(N, k) ≅ Hom_k(N, M)`, i.e.
`M ⊗ (Rep.ihom N).obj (Rep.trivial k G k) ≅ (Rep.ihom N).obj M`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
noncomputable def tensorIhomTrivialFiniteFree_iso (M N : Rep k G)
    [Module.Projective k N.V] [Module.Finite k N.V] :
    M ⊗ (Rep.ihom N).obj (Rep.trivial k G k) ≅ (Rep.ihom N).obj M :=
  β_ M ((Rep.ihom N).obj (Rep.trivial k G k)) ≪≫ ihomTrivialTensorFiniteFree_iso M N

/-- **Underlying linear map of `ihomTrivialTensorFiniteFree_iso`**. The forward map
is the classical `dualTensorHom` (`φ ⊗ m ↦ (n ↦ φ(n) • m)`).
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
lemma ihomTrivialTensorFiniteFree_iso_hom_hom_toLinearMap (M N : Rep k G)
    [Module.Projective k N.V] [Module.Finite k N.V] :
    (ihomTrivialTensorFiniteFree_iso M N).hom.hom.toLinearMap = dualTensorHom k N.V M.V :=
  rfl

/-- **Underlying linear map of `tensorIhomTrivialFiniteFree_iso`**. Braiding
`ihomTrivialTensorFiniteFree_iso`, the forward map sends `m ⊗ φ ↦ (n ↦ φ(n) • m)`,
i.e. it is `dualTensorHom` precomposed with the tensor braiding
`M ⊗ Hom_k(N,k) ≅ Hom_k(N,k) ⊗ M`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
lemma tensorIhomTrivialFiniteFree_iso_hom_hom_toLinearMap (M N : Rep k G)
    [Module.Projective k N.V] [Module.Finite k N.V] :
    (tensorIhomTrivialFiniteFree_iso M N).hom.hom.toLinearMap
      = (dualTensorHom k N.V M.V) ∘ₗ
        (TensorProduct.comm k M.V ((Rep.ihom N).obj (Rep.trivial k G k)).V).toLinearMap := by
  rw [tensorIhomTrivialFiniteFree_iso, Iso.trans_hom, Rep.hom_comp,
    Representation.IntertwiningMap.comp_toLinearMap,
    ihomTrivialTensorFiniteFree_iso_hom_hom_toLinearMap, Rep.hom_braiding,
    Representation.TensorProduct.toLinearMap_comm]

end FiniteFree

/-- **The `ModuleCat` contravariant internal hom into an injective object preserves
epimorphisms.** For an injective object `Q` of `ModuleCat R`, the functor
`Hom_R(-, Q) = internalHom.flip.obj Q : (ModuleCat R)ᵒᵖ ⥤ ModuleCat R` sends an
epimorphism of `(ModuleCat R)ᵒᵖ` (equivalently, a mono `f.unop` of `ModuleCat R`)
to an epimorphism: on carriers the map is precomposition `g ↦ f.unop ≫ g`, whose
surjectivity is the extension property `Injective.factorThru` of `Q`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
instance moduleCat_internalHomFlip_preservesEpimorphisms
    {R : Type u} [CommRing R] (Q : ModuleCat.{u} R) [Injective Q] :
    ((MonoidalClosed.internalHom (C := ModuleCat.{u} R)).flip.obj Q).PreservesEpimorphisms where
  preserves {X Y} f hf := by
    have hmono : Mono f.unop := inferInstance
    rw [ModuleCat.epi_iff_surjective]
    intro φ
    refine ⟨Injective.factorThru (φ : Y.unop ⟶ Q) f.unop, ?_⟩
    -- On carriers, `(pre f.unop).app Q` is precomposition `g ↦ f.unop ≫ g`.
    exact Injective.comp_factorThru (φ : Y.unop ⟶ Q) f.unop

/-- The contravariant internal hom into an injective `ModuleCat R` object preserves
finite colimits: it preserves zero morphisms and epimorphisms (previous instance),
and preserves kernels (`internalHom.flip.obj Q` preserves all limits in a braided
monoidal closed category), hence preserves homology, hence finite colimits.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
noncomputable instance moduleCat_internalHomFlip_preservesFiniteColimits
    {R : Type u} [CommRing R] (Q : ModuleCat.{u} R) [Injective Q] :
    PreservesFiniteColimits
      ((MonoidalClosed.internalHom (C := ModuleCat.{u} R)).flip.obj Q) := by
  have : ∀ {X Y : (ModuleCat.{u} R)ᵒᵖ} (g : X ⟶ Y),
      PreservesLimit (parallelPair g 0)
        ((MonoidalClosed.internalHom (C := ModuleCat.{u} R)).flip.obj Q) :=
    fun {_ _} _ => inferInstance
  have : ((MonoidalClosed.internalHom (C := ModuleCat.{u} R)).flip.obj Q).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  exact Functor.preservesFiniteColimits_of_preservesHomology _

/-- The contravariant internal hom on `ModuleCat R` preserves finite limits
(a right-adjoint-in-the-second-variable statement, from the braided monoidal
closed structure). -/
noncomputable instance moduleCat_internalHomFlip_preservesFiniteLimits
    {R : Type u} [CommRing R] (Q : ModuleCat.{u} R) :
    PreservesFiniteLimits
      ((MonoidalClosed.internalHom (C := ModuleCat.{u} R)).flip.obj Q) :=
  ⟨fun _ _ _ => inferInstance⟩

/-- **`Hom(-, V)` is exact for a `k`-injective coefficient.** If the underlying
`k`-module of `V : Rep k G` is injective, the contravariant internal hom
`Hom_k(-, V) = MonoidalClosed.internalHom.flip.obj V : (Rep k G)ᵒᵖ ⥤ Rep k G` sends every
short exact sequence of `Rep k G` to a short exact sequence. Injectivity of `V` as an
object of `Rep k G` is *not* needed (and is usually false): the forgetful functor
`Rep k G ⥤ ModuleCat k` is exact, faithful, and reflects exactness, and the underlying
map of `Hom(X, V)` is the contravariant `Hom_k(X_underlying, V)`, which is exact by
injectivity of the `k`-module `V`. No finiteness of `G` is needed.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695) -/
lemma ihom_op_map_shortExact_of_injective {k : Type u} {G : Type v} [CommRing k] [Group G]
    {S : ShortComplex (Rep k G)} (hS : S.ShortExact) (V : Rep k G) [Module.Injective k V.V] :
    (S.op.map (MonoidalClosed.internalHom.flip.obj V)).ShortExact := by
  -- Reflect short-exactness through the faithful exact forgetful functor.
  apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
    (forget₂ (Rep k G) (ModuleCat k))
  -- `((S.op.map D).map forget₂) = S.op.map (D ⋙ forget₂)`, with `D = ihomInto V`.
  rw [← ShortComplex.map_comp]
  -- Transport along `ihomInto V ⋙ forget₂ ≅ forget₂.op ⋙ Hom_k(-, forget₂ V)`.
  refine ShortComplex.shortExact_of_iso
    (S.op.mapNatIso (ihomInto_forget₂_natIso V)).symm ?_
  -- On underlying modules this is `Hom_k(-, V)` into an injective `k`-module, which is exact.
  have : Injective ((forget₂ (Rep k G) (ModuleCat k)).obj V) :=
    Module.injective_object_of_injective_module k V.V
  exact (hS.map_of_exact (forget₂ (Rep k G) (ModuleCat k))).op.map_of_exact
    ((MonoidalClosed.internalHom (C := ModuleCat k)).flip.obj
      ((forget₂ (Rep k G) (ModuleCat k)).obj V))

section QZ

/-!
### The character module `ℚ/ℤ`

The blueprint's dualizing module. Everything here is intrinsically about `ℚ/ℤ`; the
general-coefficient statements it specialises are above.
-/

/-- `ℚ/ℤ` as the trivial `G`-module, the dualizing module of the blueprint's
dual clause. Here `ℚ/ℤ = ℚ ⧸ (ℤ·1)` with `Submodule.span ℤ {(1 : ℚ)}` the copy of
`ℤ` inside `ℚ`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
noncomputable abbrev QZMod {G : Type u} [Monoid G] : Rep ℤ G :=
  Rep.trivial ℤ G (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})

/-- **`ℚ/ℤ` is `ℤ`-divisible.** `ℚ ⧸ ℤ·1` is a quotient of the divisible group
`ℚ` by the surjective quotient map, so it inherits divisibility
(`Function.Surjective.divisibleBy`). This is the concrete divisibility fact
behind injectivity of the character coefficient module.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
noncomputable instance : DivisibleBy (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) ℤ :=
  Function.Surjective.divisibleBy
    (f := ⇑(Submodule.span ℤ {(1 : ℚ)}).mkQ)
    (Submodule.mkQ_surjective _)
    (fun a n => map_zsmul (Submodule.span ℤ {(1 : ℚ)}).mkQ n a)

/-- **`ℚ/ℤ` is an injective `ℤ`-module.** Divisible `⇒` Baer `⇒` injective
(`Module.Baer.of_divisible`, `Module.Baer.injective`). This — NOT object
injectivity of `QZMod = trivial ℚ/ℤ` in `Rep ℤ G`, which is false for finite
nontrivial `G` (`H¹(G, ℚ/ℤ) = Hom(G, ℚ/ℤ) ≠ 0`) — is the true ingredient behind
exactness of the character functor `D`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
theorem qzmod_injective_module :
    Module.Injective ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) :=
  (Module.Baer.of_divisible _).injective

/-- **`ℚ/ℤ` is an injective object of `ModuleCat ℤ`.** Categorical repackaging of
`qzmod_injective_module` via `Module.injective_object_of_injective_module`. The
underlying `ℤ`-module of `QZMod` is exactly this injective module, which is why
the contravariant `Hom_ℤ(-, ℚ/ℤ)` — and hence the character functor `D` after the
exact, faithful, exactness-reflecting forgetful functor `Rep ℤ G ⥤ ModuleCat ℤ`
— is exact.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
instance qzmod_injective_moduleCat :
    Injective (ModuleCat.of ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})) :=
  haveI := qzmod_injective_module
  Module.injective_object_of_injective_module ℤ _

/-- **Exactness of the character functor `D`** (blueprint `foundations:dim-shift`,
dual clause, tex ~695). The contravariant character functor
`D = MonoidalClosed.internalHom.flip.obj QZMod : (Rep ℤ G)ᵒᵖ ⥤ Rep ℤ G` into
`ℚ/ℤ` sends every short exact sequence `S` of `Rep ℤ G` to a short exact
sequence: `(S.op.map D).ShortExact`. This is the case `k = ℤ`, `V = ℚ/ℤ` of
`ihom_op_map_shortExact_of_injective`: `ℚ/ℤ` is an injective `ℤ`-MODULE
(`qzmod_injective_module`), although `QZMod` is *not* injective as an object of
`Rep ℤ G`. Applied to `shiftDownShortComplex_shortExact B` this yields the SES
`0 → D B →[D ν] D(ind B) →[D(kernel.ι ν)] D(shiftDown B) → 0`. (The dual base
lemmas `shiftUpBaseIhomIso` / `shiftDownBaseIhomIso` get this exactness for every
coefficient `V` from the `k`-splitting of the shift sequences instead, see
`preShortComplex_shiftDown_shortExact`.)
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695) -/
lemma ihomQZMod_op_map_shortExact {G : Type u} [Group G] {S : ShortComplex (Rep ℤ G)}
    (hS : S.ShortExact) :
    (S.op.map (MonoidalClosed.internalHom.flip.obj QZMod)).ShortExact :=
  have := qzmod_injective_module
  ihom_op_map_shortExact_of_injective hS QZMod

end QZ

end TensorIdentifications

section IhomShift

/-!
### The dual clause of dimension shifting, for any coefficient `V`

For any `CommRing k` and any `V : Rep k G` (finite `G` for the `shiftDown` sequence and
for everything using `ihomIndLeftIso`), the contravariant internal hom
`Hom_k(-, V) = (Rep.ihom -).obj V` keeps the two defining sequences

  `0 → B →[shiftUpHom B] ind B → shiftUp B → 0`,
  `0 → shiftDown B → ind B →[normHom B] B → 0`

short exact, because both are `k`-linearly split (evaluation at `1` retracts
`shiftUpHom B`, `Pi.single 1` is a section of `normHom B`). Together with
`ihomIndLeftIso B V : Hom(ind B, V) ≅ ind Hom(B, V)` this gives
`shiftUp Hom(B, V) ≅ Hom(shiftDown B, V)` and `shiftDown Hom(B, V) ≅ Hom(shiftUp B, V)`,
and by iteration the dual clause of blueprint `foundations:dim-shift`. The blueprint's
case is `k = ℤ`, `V = QZMod = ℚ/ℤ`; nothing here needs it.

Maps are spelled `(MonoidalClosed.pre f).app V`, objects `(Rep.ihom X).obj V`.
-/

open MonoidalCategory MonoidalClosed

universe u v

section Pre

variable {k : Type u} {G : Type v} [CommRing k] [Group G]

/-- Underlying action of `(pre i).app V`: precomposition with `i`. -/
lemma pre_app_hom_toLinearMap {N M : Rep k G} (i : N ⟶ M) (V : Rep k G)
    (φ : M.V →ₗ[k] V.V) :
    ((pre i).app V).hom.toLinearMap φ = φ ∘ₗ i.hom.toLinearMap :=
  ihomPrecomp_hom i V φ

/-- The reversed complex `Hom(X₃, V) → Hom(X₂, V) → Hom(X₁, V)` of a short complex
`X`, spelled with `(MonoidalClosed.pre _).app V`. -/
noncomputable abbrev preShortComplex (X : ShortComplex (Rep k G)) (V : Rep k G) :
    ShortComplex (Rep k G) :=
  ShortComplex.mk ((pre X.g).app V) ((pre X.f).app V) (by
    rw [← NatTrans.comp_app, ← pre_map, X.zero, pre_zero, NatTrans.app_zero])

/-- The `(pre _).app V` spelling of the reversed complex **is** `ihomShortComplex X V`: the
intended unfolding point of `ihomShortComplex` (whose `f`/`g` are `ihomPrecomp _ V`, i.e.
`(pre _).app V` by definition), so that the consumers below never unfold either definition
inside a proof. -/
lemma preShortComplex_eq_ihomShortComplex (X : ShortComplex (Rep k G)) (V : Rep k G) :
    preShortComplex X V = ihomShortComplex X V := rfl

/-- `Hom(-, V)` of a short exact sequence whose first map has a `k`-linear
retraction is short exact. -/
theorem preShortComplex_shortExact_of_retraction {X : ShortComplex (Rep k G)}
    (hX : X.ShortExact) (V : Rep k G) (r : X.X₂ →ₗ[k] X.X₁)
    (hr : r ∘ₗ X.f.hom.toLinearMap = LinearMap.id) :
    (preShortComplex X V).ShortExact := by
  rw [preShortComplex_eq_ihomShortComplex]
  exact ihomShortComplex_shortExact hX V r hr

/-- `Hom(-, V)` of a short exact sequence whose second map has a `k`-linear
section is short exact. -/
theorem preShortComplex_shortExact_of_section {X : ShortComplex (Rep k G)}
    (hX : X.ShortExact) (V : Rep k G) (s : X.X₃ →ₗ[k] X.X₂)
    (hs : X.g.hom.toLinearMap ∘ₗ s = LinearMap.id) :
    (preShortComplex X V).ShortExact := by
  have hXm := hX.map_of_exact (forget₂ (Rep k G) (ModuleCat k))
  let sM := ShortComplex.Splitting.ofExactOfSection _ hXm.exact (ModuleCat.ofHom s)
    (ModuleCat.hom_ext hs) hXm.mono_f
  exact preShortComplex_shortExact_of_retraction hX V sM.r.hom
    (congrArg ModuleCat.Hom.hom sM.f_r)

end Pre

-- `ind B = Map(G, B)` lives in `G`'s universe, and the monoidal structure on `Rep k G`
-- lives in `k`'s, so from here on `k` and `G` share a universe.
variable {k G : Type u} [CommRing k] [Group G]

/-- `Hom(-, V)` of `0 → B → ind B → shiftUp B → 0` is short exact: evaluation at `1`
retracts the inclusion of constants.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
theorem preShortComplex_shiftUp_shortExact (B V : Rep k G) :
    (preShortComplex (shiftUpShortComplex B) V).ShortExact :=
  preShortComplex_shortExact_of_retraction (shiftUpShortComplex_shortExact B) V
    (LinearMap.proj (φ := fun _ : G => B.V) 1)
    (LinearMap.ext fun b => shiftUpHom_hom_apply B b 1)

open Classical in
/-- `Hom(-, V)` of `0 → shiftDown B → ind B → B → 0` is short exact (finite `G`):
`Pi.single 1` is a section of the norm map.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
theorem preShortComplex_shiftDown_shortExact [Finite G] (B V : Rep k G) :
    (preShortComplex (shiftDownShortComplex B) V).ShortExact :=
  preShortComplex_shortExact_of_section (shiftDownShortComplex_shortExact B) V
    (LinearMap.single k (fun _ : G => B.V) 1) (normHom_comp_single B 1)

/-- **Cokernel presentation of `Hom(shiftDown B, V)`** (finite `G`): applying
`Hom(-, V)` to `0 → shiftDown B → ind B →[ν] B → 0` gives the short exact sequence
`0 → Hom(B, V) →[Hom(ν, V)] Hom(ind B, V) → Hom(shiftDown B, V) → 0`
(`preShortComplex_shiftDown_shortExact`), so `Hom(shiftDown B, V)` is the cokernel of
`Hom(ν, V) = (pre ν).app V`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695) -/
noncomputable def ihomShiftDownIsCokernel [Finite G] (B V : Rep k G) :
    IsColimit (CokernelCofork.ofπ (preShortComplex (shiftDownShortComplex B) V).g
      (preShortComplex (shiftDownShortComplex B) V).zero) :=
  have hSE := preShortComplex_shiftDown_shortExact B V
  have := hSE.epi_g
  hSE.exact.gIsCokernel

/-- `Hom(shiftDown B, V) ≅ coker (Hom(ν, V))` (finite `G`), from
`ihomShiftDownIsCokernel`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695) -/
noncomputable def ihomShiftDownCokernelIso [Finite G] (B V : Rep k G) :
    (Rep.ihom (shiftDown B)).obj V ≅ cokernel ((pre (normHom B)).app V) :=
  (ihomShiftDownIsCokernel B V).coconePointUniqueUpToIso (colimit.isColimit _)

/-- **Characterizing property of `ihomShiftDownCokernelIso`**: it carries the dual
`Hom(kernel.ι ν, V)` of the shiftDown inclusion to the cokernel projection of
`Hom(ν, V)`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695) -/
@[reassoc]
lemma ihomShiftDownCokernelIso_hom [Finite G] (B V : Rep k G) :
    (pre (kernel.ι (normHom B))).app V ≫ (ihomShiftDownCokernelIso B V).hom
      = cokernel.π ((pre (normHom B)).app V) :=
  (ihomShiftDownIsCokernel B V).comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit _) WalkingParallelPair.one

/-- **Kernel presentation of `Hom(shiftUp B, V)`**: applying `Hom(-, V)` to
`0 → B → ind B → shiftUp B → 0` gives the short exact sequence
`0 → Hom(shiftUp B, V) → Hom(ind B, V) →[Hom(shiftUpHom B, V)] Hom(B, V) → 0`
(`preShortComplex_shiftUp_shortExact`), so `Hom(shiftUp B, V)` is the kernel of
`Hom(shiftUpHom B, V) = (pre (shiftUpHom B)).app V`. No finiteness of `G` is needed.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695) -/
noncomputable def ihomShiftUpIsKernel (B V : Rep k G) :
    IsLimit (KernelFork.ofι (preShortComplex (shiftUpShortComplex B) V).f
      (preShortComplex (shiftUpShortComplex B) V).zero) :=
  have hSE := preShortComplex_shiftUp_shortExact B V
  have := hSE.mono_f
  hSE.exact.fIsKernel

/-- `Hom(shiftUp B, V) ≅ ker (Hom(shiftUpHom B, V))`, from `ihomShiftUpIsKernel`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695) -/
noncomputable def ihomShiftUpKernelIso (B V : Rep k G) :
    (Rep.ihom (shiftUp B)).obj V ≅ kernel ((pre (shiftUpHom B)).app V) :=
  (ihomShiftUpIsKernel B V).conePointUniqueUpToIso (limit.isLimit _)

/-- **Characterizing property of `ihomShiftUpKernelIso`**: it carries the kernel
inclusion of `Hom(shiftUpHom B, V)` to the dual `Hom(cokernel.π (shiftUpHom B), V)`
of the shiftUp projection.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695) -/
@[reassoc]
lemma ihomShiftUpKernelIso_hom (B V : Rep k G) :
    (ihomShiftUpKernelIso B V).hom ≫ kernel.ι ((pre (shiftUpHom B)).app V)
      = (pre (cokernel.π (shiftUpHom B))).app V :=
  (ihomShiftUpIsKernel B V).conePointUniqueUpToIso_hom_comp
    (limit.isLimit _) WalkingParallelPair.zero

variable [Finite G]

/-- Under `ihomIndLeftIso B V : Hom(ind B, V) ≅ ind Hom(B, V)`, the dual `Hom(ν, V)` of
the norm map is the inclusion of constants of `Hom(B, V)`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695) -/
lemma ihomIndLeftIso_normHom_compat (B V : Rep k G) :
    (pre (normHom B)).app V ≫ (ihomIndLeftIso B V).hom = shiftUpHom ((Rep.ihom B).obj V) := by
  classical
  refine Rep.hom_ext (Representation.IntertwiningMap.ext
    (LinearMap.ext fun φ => funext fun τ => ?_))
  rw [Rep.hom_comp_toLinearMap, LinearMap.comp_apply, ihomIndLeftIso_hom_hom_apply,
    pre_app_hom_toLinearMap, LinearMap.comp_assoc, normHom_comp_single, LinearMap.comp_id,
    Representation.IntertwiningMap.toLinearMap_apply,
    shiftUpHom_hom_apply ((Rep.ihom B).obj V) φ τ]

-- Declared defeq seam (PORT_STANDARD.md rule 2; annotation
-- key `TateCohomology.DimensionShift::backward.isDefEq.respectTransparency=false::
-- ihomIndLeftIso_shiftUpHom_compat`).
-- The load-bearing set is `{ihomIndLeftIso, Rep.ihom, CategoryTheory.ihom, Rep.mkIso,
-- LinearEquiv.ofLinearMap, LinearMap.single, Representation.Equiv.mk,
-- LinearMap.intertwiningMap_of_isIntertwiningMap}` and is minimal: the `Hom(ind B, V)` end of
-- `(pre (shiftUpHom B)).app V` is spelled with Mathlib's `CategoryTheory.ihom`, the iso's with
-- `Rep.ihom`, and neither is `implicit_reducible` upstream (the file's two
-- `attribute [local implicit_reducible]` lines do not survive into a stored proof term).
-- Tagging our `ihomIndLeftIso` alone does not remove it -- measured, see
-- dashboard/definitions/TateCohomology.ihomIndLeftIso.json.
/-- Under `ihomIndLeftIso B V`, the dual `Hom(shiftUpHom B, V)` of the inclusion of
constants is the norm map of `Hom(B, V)`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695) -/
lemma ihomIndLeftIso_shiftUpHom_compat (B V : Rep k G) :
    (ihomIndLeftIso B V).inv ≫ (pre (shiftUpHom B)).app V = normHom ((Rep.ihom B).obj V) := by
  classical
  rw [Iso.inv_comp_eq]
  refine Rep.hom_ext (Representation.IntertwiningMap.ext
    (LinearMap.ext fun φ => LinearMap.ext fun b => ?_))
  rw [Rep.hom_comp_toLinearMap, LinearMap.comp_apply, pre_app_hom_toLinearMap,
    LinearMap.comp_apply]
  conv_rhs => rw [Representation.IntertwiningMap.toLinearMap_apply]
  rw [normHom_hom_apply ((Rep.ihom B).obj V) ((ihomIndLeftIso B V).hom.hom.toLinearMap φ),
    LinearMap.sum_apply]
  simp only [ihomIndLeftIso_hom_hom_apply, LinearMap.comp_apply]
  rw [← map_sum]
  congr 1
  -- The seam marker (see the comment above the docstring) sits on this closing step rather than
  -- on the declaration: the option is declarative -- the proof elaborates with or without it, the
  -- defeq dependence lives in the *stored proof term* -- while at declaration level (or on the
  -- opening `rw [Iso.inv_comp_eq]`) it re-routes the `Semiring k` instance of the goal
  -- (`Ring.toSemiring` vs `CommSemiring.toSemiring`), after which `rw [normHom_hom_apply]` no
  -- longer matches syntactically.
  set_option backward.isDefEq.respectTransparency false in
  exact (Finset.univ_sum_single (fun _ : G => b)).symm

/-- **Dual base lemma** `shiftUp Hom(B, V) ≅ Hom(shiftDown B, V)` (finite `G`), the
dual analogue of `shiftUpBaseIso` / `shiftDown_tensorIso`.

Proof route: `Hom(shiftDown B, V) ≅ coker(Hom(ν, V))` (`ihomShiftDownCokernelIso`);
under `ihomIndLeftIso B V : Hom(ind B, V) ≅ ind Hom(B, V)` the map `Hom(ν, V)` becomes
the inclusion of constants `shiftUpHom Hom(B, V)` (`ihomIndLeftIso_normHom_compat`),
whose cokernel is `shiftUp Hom(B, V)`. With `k = ℤ`, `V = QZMod` this is the
character-module (`ℚ/ℤ`) form used by the Tate–Nakayama duality.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695) -/
noncomputable def shiftUpBaseIhomIso (B V : Rep k G) :
    shiftUp ((Rep.ihom B).obj V) ≅ (Rep.ihom (shiftDown B)).obj V :=
  cokernel.mapIso (shiftUpHom ((Rep.ihom B).obj V)) ((pre (normHom B)).app V)
      (Iso.refl _) (ihomIndLeftIso B V).symm (by
        rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, Iso.comp_inv_eq]
        exact (ihomIndLeftIso_normHom_compat B V).symm) ≪≫
    (ihomShiftDownCokernelIso B V).symm

-- Transparent wrapper (PORT_STANDARD.md §5), tagged so consumers need not unfold it in a proof
-- (task port-foundations-tag-pass-1-1): a `cokernel.mapIso` relabel composed with a named iso.
attribute [implicit_reducible] shiftUpBaseIhomIso

/-- `shiftUpBaseIhomIso` on the cokernel projection: the projection of
`shiftUpHom Hom(B, V)` goes to `Hom(kernel.ι ν, V)` through `ihomIndLeftIso`. -/
@[reassoc]
lemma cokernelπ_shiftUpBaseIhomIso_hom (B V : Rep k G) :
    cokernel.π (shiftUpHom ((Rep.ihom B).obj V)) ≫ (shiftUpBaseIhomIso B V).hom
      = (ihomIndLeftIso B V).inv ≫ (pre (kernel.ι (normHom B))).app V := by
  simp only [shiftUpBaseIhomIso, Iso.trans_hom, cokernel.mapIso_hom, Iso.refl_hom,
    Iso.symm_hom, cokernel.π_desc_assoc, ← ihomShiftDownCokernelIso_hom, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- **Compatibility of `shiftUpBaseIhomIso` with the cokernel projection**: through
`ihomIndLeftIso`, the projection of `shiftUpHom Hom(A, V)` is the dual
`Hom(kernel.ι ν, V)` followed by `(shiftUpBaseIhomIso A V).inv`. The `shiftUp`/`shiftDown`
spelling of `shiftUpIter_ihom_iso_one_cokernel_comm`, used for the `comm₂₃` square of
`groupCohomology.dualShiftBridgeIso`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695) -/
lemma shiftUpBaseIhomIso_cokernelπ_compat (A V : Rep k G) :
    (ihomIndLeftIso A V).hom ≫ cokernel.π (shiftUpHom ((Rep.ihom A).obj V))
      = (pre (kernel.ι (normHom A))).app V ≫ (shiftUpBaseIhomIso A V).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, cokernelπ_shiftUpBaseIhomIso_hom, Iso.hom_inv_id_assoc]

/-- **Dual clause**: `Hom(A, V)_p ≅ Hom(A₋p, V)` for all `p ≥ 0` (finite `G`), as a
`G`-module isomorphism: `(-)_p = shiftUpIter` on the left, `(-)₋p = shiftDownIter`
inside `Hom(-, V) = (Rep.ihom -).obj V`. Built by iterating `shiftUpBaseIhomIso`
through `shiftUpMapIso`. The blueprint's statement is the case `k = ℤ`, `V = QZMod`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
noncomputable def shiftUpIter_ihom_iso (A V : Rep k G) :
    (p : ℕ) → shiftUpIter ((Rep.ihom A).obj V) p ≅ (Rep.ihom (shiftDownIter A p)).obj V
  | 0 => Iso.refl _
  | (p + 1) =>
    shiftUpMapIso (shiftUpIter_ihom_iso A V p) ≪≫ shiftUpBaseIhomIso (shiftDownIter A p) V

/-- **Degree-1 commuting square for `shiftUpIter_ihom_iso`**: through `ihomIndLeftIso`,
the cokernel projection of `shiftUpHom Hom(A, V)` matches `Hom(kernel.ι ν, V)` followed
by `(shiftUpIter_ihom_iso A V 1).inv`. This is the `comm₂₃` square of
`groupCohomology.dualShiftBridgeIso` (at `k = ℤ`, `V = QZMod`).
-- blueprint.tex foundations:dim-shift (Prop., dual clause) / tn:duality-QZ -/
lemma shiftUpIter_ihom_iso_one_cokernel_comm (A V : Rep k G) :
    (ihomIndLeftIso A V).hom ≫ cokernel.π (shiftUpHom ((Rep.ihom A).obj V))
      = (pre (kernel.ι (normHom A))).app V ≫ (shiftUpIter_ihom_iso A V 1).inv := by
  -- `shiftUpIter_ihom_iso A V 1` is `shiftUpMapIso (Iso.refl _) ≪≫ shiftUpBaseIhomIso A V`
  -- only after unfolding the plain recursive defs `shiftUpIter`/`shiftDownIter` at `1`,
  -- which `rw` cannot see; prove the unfolded form and close by defeq.
  have h1 : cokernel.π (shiftUpHom ((Rep.ihom A).obj V))
        ≫ (shiftUpMapIso (Iso.refl ((Rep.ihom A).obj V))).hom
      = cokernel.π (shiftUpHom ((Rep.ihom A).obj V)) := by
    simp [shiftUpMapIso]
  have key : (ihomIndLeftIso A V).hom ≫ cokernel.π (shiftUpHom ((Rep.ihom A).obj V))
      = (pre (kernel.ι (normHom A))).app V
          ≫ (shiftUpMapIso (Iso.refl _) ≪≫ shiftUpBaseIhomIso A V).inv := by
    rw [Iso.eq_comp_inv, Iso.trans_hom, Category.assoc, reassoc_of% h1,
      cokernelπ_shiftUpBaseIhomIso_hom, Iso.hom_inv_id_assoc]
  exact key

/-- **Dual base lemma, negative direction** `shiftDown Hom(B, V) ≅ Hom(shiftUp B, V)`
(finite `G`), mirror of `shiftUpBaseIhomIso`: `Hom(shiftUp B, V) ≅
ker(Hom(shiftUpHom B, V))` (`ihomShiftUpKernelIso`), and under `ihomIndLeftIso B V`
the map `Hom(shiftUpHom B, V)` is the norm map of `Hom(B, V)`
(`ihomIndLeftIso_shiftUpHom_compat`), whose kernel is `shiftDown Hom(B, V)`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695) -/
noncomputable def shiftDownBaseIhomIso (B V : Rep k G) :
    shiftDown ((Rep.ihom B).obj V) ≅ (Rep.ihom (shiftUp B)).obj V :=
  kernel.mapIso (normHom ((Rep.ihom B).obj V)) ((pre (shiftUpHom B)).app V)
      (ihomIndLeftIso B V).symm (Iso.refl _) (by
        rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
        exact (ihomIndLeftIso_shiftUpHom_compat B V).symm) ≪≫
    (ihomShiftUpKernelIso B V).symm

-- Transparent wrapper (PORT_STANDARD.md §5), tagged so consumers need not unfold it in a proof
-- (task port-foundations-tag-pass-1-1): a `kernel.mapIso` relabel composed with a named iso.
attribute [implicit_reducible] shiftDownBaseIhomIso

/-- **Compatibility of `shiftDownBaseIhomIso` with the kernel inclusion**: through
`ihomIndLeftIso`, the inclusion `kernel.ι (normHom Hom(B, V))` is the dual
`Hom(cokernel.π (shiftUpHom B), V)` of the shiftUp projection. This discharges the
internal-hom dual short-complex squares of `CFT/Cup/TateDualShiftBridge.lean`
(`dualShiftBridgeIsoUp.comm₁₂` / `dualShiftBridgeIso.comm₂₃`, in the original, not yet
ported, development).
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695) -/
lemma shiftDownBaseIhomIso_kernelι_compat (B V : Rep k G) :
    (shiftDownBaseIhomIso B V).inv ≫ kernel.ι (normHom ((Rep.ihom B).obj V))
      = (pre (cokernel.π (shiftUpHom B))).app V ≫ (ihomIndLeftIso B V).hom := by
  simp only [shiftDownBaseIhomIso, Iso.trans_inv, Iso.symm_inv, kernel.mapIso_inv,
    Iso.refl_inv, Category.assoc, kernel.lift_ι, ihomShiftUpKernelIso_hom_assoc]

/-- **Dual clause, negative direction**: `Hom(A, V)₋p ≅ Hom(A_p, V)` for all `p ≥ 0`
(finite `G`), iterating `shiftDownBaseIhomIso` through `shiftDownMapIso`. The
blueprint's statement is the case `k = ℤ`, `V = QZMod`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
noncomputable def shiftDownIter_ihom_iso (A V : Rep k G) :
    (p : ℕ) → shiftDownIter ((Rep.ihom A).obj V) p ≅ (Rep.ihom (shiftUpIter A p)).obj V
  | 0 => Iso.refl _
  | (p + 1) =>
    shiftDownMapIso (shiftDownIter_ihom_iso A V p) ≪≫ shiftDownBaseIhomIso (shiftUpIter A p) V

end IhomShift

section KLinearDual

/-!
### `k`-linear duals of `k[G]`, `k`, `I_G`, `J_G`

For a commutative ring `k` and a finite group `G`, write
`D X = (Rep.ihom X).obj (Rep.trivial k G k)` for the `k`-linear dual. We prove
`D k[G] ≅ k[G]` (`dualLeftRegularIso`), `D k ≅ k` (`dualUnitIso`), that under these
`D ε = N_G` and `D N_G = ε`, that `Hom(-, V)` keeps the augmentation and norm sequences
short exact for every coefficient `V` (both are `k`-split: `ε` has the section
`c ↦ single 1 c`, `N_G` the retraction "coefficient at `1`"), and hence
`D I_G ≅ J_G` (`dualAugmentationIdealIso`) and `D J_G ≅ I_G` (`dualNormQuotientIso`).
Since `I_G` and `J_G` are finite free, hence finitely generated projective
(`instFreeAugmentationIdealV`, `instFiniteAugmentationIdealV`, `normQuotientV_free`,
`normQuotientV_finite`), `tensorIhomTrivialFiniteFree_iso` gives
`M ⊗ D I_G ≅ Hom(I_G, M)` and `M ⊗ D J_G ≅ Hom(J_G, M)`. Nothing here needs `k` to be a
PID; the blueprint's case is `k = ℤ`.

Maps are spelled `(MonoidalClosed.pre f).app V`, objects `(Rep.ihom X).obj V`.
-/

open MonoidalCategory

universe u v

section LinearAlgebra

variable {k : Type u} {G : Type v} [CommSemiring k] [Finite G]

/-- The regular pairing `k[G] ≃ Hom_k(k[G], k)`, `v ↦ (w ↦ Σ_h w(h)·v(h))` (finite `G`). -/
noncomputable def leftRegularDualEquiv :
    MonoidAlgebra k G ≃ₗ[k] Module.Dual k (MonoidAlgebra k G) :=
  (MonoidAlgebra.coeffLinearEquiv k) ≪≫ₗ
    (Finsupp.linearEquivFunOnFinite k k G) ≪≫ₗ
    (LinearEquiv.piCongrRight (fun _ : G => (LinearMap.ringLmapEquivSelf k k k).symm)) ≪≫ₗ
    (Finsupp.lsum k) ≪≫ₗ (MonoidAlgebra.coeffLinearEquiv k).dualMap

-- Transparent wrapper (PORT_STANDARD.md §5), tagged so consumers need not unfold it in a proof
-- (task port-foundations-tag-pass-1-1): a composite of Mathlib linear equivalences.
attribute [implicit_reducible] leftRegularDualEquiv

/-- The regular pairing: `⟨v, w⟩ = Σ_h w(h) · v(h)`. -/
@[simp] lemma leftRegularDualEquiv_apply (v w : MonoidAlgebra k G) :
    leftRegularDualEquiv v w = Finsupp.sum w.coeff (fun h c => c * v.coeff h) := by
  simp [leftRegularDualEquiv, Finsupp.sum, mul_comm]

/-- The inverse of the regular pairing is the dual-basis expansion. -/
@[simp] lemma leftRegularDualEquiv_symm_apply_coeff
    (x : Module.Dual k (MonoidAlgebra k G)) (g : G) :
    (leftRegularDualEquiv.symm x).coeff g = x (MonoidAlgebra.single g 1) := by
  classical
  obtain ⟨v, rfl⟩ := leftRegularDualEquiv.surjective x
  simp [MonoidAlgebra.coeff_single, Finsupp.sum_single_index]

/-- The regular pairing against a basis vector reads off a coefficient. -/
lemma leftRegularDualEquiv_single_apply (a : G) (r : k) (w : MonoidAlgebra k G) :
    leftRegularDualEquiv (MonoidAlgebra.single a r) w = w.coeff a * r := by
  classical
  rw [leftRegularDualEquiv_apply]
  simp +contextual [MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.sum]

end LinearAlgebra

section SelfDual

variable {k : Type u} {G : Type v} [CommRing k] [Group G] [Finite G]

/-- **Self-duality of the regular representation**, `Hom_k(k[G], k) ≅ k[G]` (finite `G`,
any commutative ring `k`): the regular pairing `leftRegularDualEquiv` is `G`-equivariant
for the conjugation action on `Hom_k(k[G], k)`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
noncomputable def dualLeftRegularIso :
    (Rep.ihom (Rep.leftRegular k G)).obj (Rep.trivial k G k) ≅ Rep.leftRegular k G :=
  (Rep.mkIso <| Representation.Equiv.mk leftRegularDualEquiv (fun g => by
    classical
    refine (MonoidAlgebra.basis G k).ext fun i => (MonoidAlgebra.basis G k).ext fun j => ?_
    simp [MonoidAlgebra.basis_apply, Representation.linHom_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, inv_mul_eq_iff_eq_mul])).symm

/-- The inverse of `dualLeftRegularIso` is the regular pairing. -/
lemma dualLeftRegularIso_inv_hom_apply (v : MonoidAlgebra k G) :
    dualLeftRegularIso.inv.hom v = leftRegularDualEquiv v := rfl

/-- The forward map of `dualLeftRegularIso` is the inverse regular pairing. -/
lemma dualLeftRegularIso_hom_hom_apply (x : Module.Dual k (MonoidAlgebra k G)) :
    dualLeftRegularIso.hom.hom x = leftRegularDualEquiv.symm x := rfl

/-- The forward map of `dualLeftRegularIso`, coefficientwise. -/
@[simp] lemma dualLeftRegularIso_hom_apply_coeff (x : Module.Dual k (MonoidAlgebra k G))
    (g : G) :
    (dualLeftRegularIso.hom.hom x).coeff g = x (MonoidAlgebra.single g 1) := by
  rw [dualLeftRegularIso_hom_hom_apply, leftRegularDualEquiv_symm_apply_coeff]

end SelfDual

section Unit

variable {k : Type u} {G : Type v} [CommRing k] [Group G]

/-- **Unit self-duality** `Hom_k(k, k) ≅ k`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
noncomputable def dualUnitIso :
    (Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G k) ≅ Rep.trivial k G k :=
  Rep.mkIso <| Representation.Equiv.mk (LinearMap.ringLmapEquivSelf k k k) (fun g => by
    ext ψ
    simp [Representation.linHom_apply])

/-- `dualUnitIso` is evaluation at `1`. -/
lemma dualUnitIso_hom_hom_apply (ψ : k →ₗ[k] k) :
    (dualUnitIso (k := k) (G := G)).hom.hom ψ = ψ 1 := rfl

end Unit

section Compat

/-- `(pre i).app V` is precomposition with `i` (function-coercion form of
`pre_app_hom_apply`). -/
lemma pre_app_hom_apply_eq_comp {k : Type u} {G : Type v} [CommRing k] [Group G]
    {N M : Rep k G} (i : N ⟶ M) (V : Rep k G)
    (φ : M.V →ₗ[k] V.V) :
    ((MonoidalClosed.pre i).app V).hom φ = φ ∘ₗ i.hom.toLinearMap := by
  rw [← Representation.IntertwiningMap.toLinearMap_apply, pre_app_hom_apply]

/-- Morphisms out of `k[G]` agree once they agree on `single 1 1`. -/
lemma leftRegular_hom_ext {k : Type u} {G : Type v} [Ring k] [Monoid G]
    {A : Rep k G} {f f' : Rep.leftRegular k G ⟶ A}
    (h : f.hom (MonoidAlgebra.single 1 1) = f'.hom (MonoidAlgebra.single 1 1)) : f = f' := by
  have key : ∀ (φ : Rep.leftRegular k G ⟶ A) (g : G) (c : k),
      φ.hom (MonoidAlgebra.single g c) = c • A.ρ g (φ.hom (MonoidAlgebra.single 1 1)) := by
    intro φ g c
    rw [← Rep.hom_comm_apply, ← map_smul]
    simp [Representation.ofMulAction_single, MonoidAlgebra.smul_single]
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine MonoidAlgebra.lhom_ext' fun g => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply,
    Representation.IntertwiningMap.coe_toLinearMap]
  rw [key f, key f', h]

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-- Square form of `dual_augmentationHom_eq_normElementHom`. -/
lemma pre_augmentationHom_comp_dualLeftRegularIso_hom :
    (MonoidalClosed.pre (augmentationHom k G)).app (Rep.trivial k G k) ≫
      dualLeftRegularIso.hom = dualUnitIso.hom ≫ normElementHom k G := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine LinearMap.ext fun ψ => ?_
  rw [Rep.hom_comp, Rep.hom_comp,
    Representation.IntertwiningMap.comp_toLinearMap,
    Representation.IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply, LinearMap.comp_apply,
    pre_app_hom_toLinearMap]
  refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  simp only [Representation.IntertwiningMap.coe_toLinearMap]
  rw [dualLeftRegularIso_hom_apply_coeff, normElementHom_apply_coeff, dualUnitIso_hom_hom_apply,
    LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply,
    augmentationHom_single]

/-- **Image of the augmentation functional** under `dualLeftRegularIso`: the
augmentation `ε : k[G] → k` (with `ε(single g c) = c`), viewed as a `k`-linear functional
on `k[G]`, corresponds to the norm element `N_G = Σ_g single g 1 = normElementHom(1)`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
lemma dualLeftRegularIso_hom_augmentation :
    dualLeftRegularIso.hom.hom (augmentationHom k G).hom.toLinearMap =
      (normElementHom k G).hom 1 := by
  refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  rw [dualLeftRegularIso_hom_apply_coeff, normElementHom_apply_coeff,
    Representation.IntertwiningMap.toLinearMap_apply, augmentationHom_single]

/-- Square form of `dual_normElementHom_eq_augmentationHom`. -/
lemma pre_normElementHom_comp_dualUnitIso_hom :
    (MonoidalClosed.pre (normElementHom k G)).app (Rep.trivial k G k) ≫ dualUnitIso.hom =
      dualLeftRegularIso.hom ≫ augmentationHom k G := by
  rw [← Iso.inv_comp_eq]
  refine leftRegular_hom_ext ?_
  rw [Rep.hom_comp, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.comp_apply, pre_app_hom_apply_eq_comp,
    dualUnitIso_hom_hom_apply, LinearMap.comp_apply,
    Representation.IntertwiningMap.toLinearMap_apply,
    dualLeftRegularIso_inv_hom_apply,
    leftRegularDualEquiv_single_apply, normElementHom_apply_coeff, augmentationHom_single,
    mul_one]

/-- **The dual of the augmentation is the norm map**: under the self-dualities
`D k ≅ k` and `D k[G] ≅ k[G]`, `D ε = N_G` (finite `G`, any commutative ring `k`).
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
lemma dual_augmentationHom_eq_normElementHom :
    dualUnitIso.inv ≫ (MonoidalClosed.pre (augmentationHom k G)).app (Rep.trivial k G k) ≫
      dualLeftRegularIso.hom = normElementHom k G :=
  (Iso.inv_comp_eq _).2 pre_augmentationHom_comp_dualLeftRegularIso_hom

/-- **The dual of the norm map is the augmentation**: under the self-dualities
`D k[G] ≅ k[G]` and `D k ≅ k`, `D N_G = ε` (finite `G`, any commutative ring `k`).
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
lemma dual_normElementHom_eq_augmentationHom :
    dualLeftRegularIso.inv ≫
      (MonoidalClosed.pre (normElementHom k G)).app (Rep.trivial k G k) ≫
        dualUnitIso.hom = augmentationHom k G :=
  (Iso.inv_comp_eq _).2 pre_normElementHom_comp_dualUnitIso_hom

end Compat

section SESMonoid

variable {k G : Type u} [Ring k] [Monoid G]

/-- The augmentation sequence `0 → I_G → k[G] →[ε] k → 0` is short exact.
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma augmentation_shortExact :
    (ShortComplex.mk (kernel.ι (augmentationHom k G)) (augmentationHom k G)
      (kernel.condition _)).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
  epi_g := (Rep.epi_iff_surjective _).2 fun c =>
    ⟨MonoidAlgebra.single 1 c, augmentationHom_single 1 c⟩

end SESMonoid

section SESNorm

variable {k G : Type u} [Ring k] [Group G] [Finite G]

/-- The norm sequence `0 → k →[N_G] k[G] → J_G → 0` is short exact (finite `G`).
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma norm_shortExact :
    (ShortComplex.mk (normElementHom k G) (cokernel.π (normElementHom k G))
      (cokernel.condition _)).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  mono_f := (Rep.mono_iff_injective _).2 fun a b h => by
    have h1 := congrArg (fun x : MonoidAlgebra k G => x.coeff 1) h
    rwa [normElementHom_apply_coeff, normElementHom_apply_coeff] at h1

end SESNorm

section ShortExactDual

variable {k G : Type u} [CommRing k] [Group G]

/-- `Hom(-, V)` of the augmentation sequence is short exact, for any coefficient `V`:
`ε` has the `k`-linear section `c ↦ single 1 c`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
theorem pre_augmentation_shortExact (V : Rep k G) :
    (preShortComplex (ShortComplex.mk (kernel.ι (augmentationHom k G)) (augmentationHom k G)
      (kernel.condition _)) V).ShortExact :=
  preShortComplex_shortExact_of_section augmentation_shortExact V (MonoidAlgebra.lsingle 1)
    (LinearMap.ext fun c => augmentationHom_single 1 c)

/-- **Dual of the augmentation short exact sequence.**
Applying the contravariant `k`-linear dual `Hom_k(-, k)` to the augmentation short
exact sequence `0 → I_G → k[G] →[ε] k → 0` yields a short exact sequence: the case
`V = k` of `pre_augmentation_shortExact`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
theorem kLinearDual_augmentation_shortExact :
    ((ShortComplex.mk (kernel.ι (augmentationHom k G)) (augmentationHom k G)
      (kernel.condition _)).op.map (Rep.kLinearDualFunctor k G)).ShortExact :=
  pre_augmentation_shortExact (Rep.trivial k G k)

variable [Finite G]

/-- `Hom(-, V)` of the norm sequence is short exact, for any coefficient `V` (finite `G`):
`N_G` has the `k`-linear retraction "coefficient at `1`".
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
theorem pre_norm_shortExact (V : Rep k G) :
    (preShortComplex (ShortComplex.mk (normElementHom k G) (cokernel.π (normElementHom k G))
      (cokernel.condition _)) V).ShortExact :=
  preShortComplex_shortExact_of_retraction norm_shortExact V
    ((Finsupp.lapply 1).comp (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
    (LinearMap.ext fun c => normElementHom_apply_coeff c 1)

/-- **Dual of the norm short exact sequence** (finite `G`).
Applying the contravariant `k`-linear dual `D = Hom_k(-, k)` (`Rep.kLinearDualFunctor k G`)
to the norm short exact sequence `0 → k →[N_G] k[G] →[π] J_G → 0` yields a short exact
sequence `0 → D J_G → D k[G] → D k → 0`: the case `V = k` of `pre_norm_shortExact`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
theorem kLinearDual_norm_shortExact :
    ((ShortComplex.mk (normElementHom k G) (cokernel.π (normElementHom k G))
      (cokernel.condition _)).op.map (Rep.kLinearDualFunctor k G)).ShortExact :=
  pre_norm_shortExact (Rep.trivial k G k)

end ShortExactDual

section Isos

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-- **`Hom_k(I_G, k) ≅ J_G`** (finite `G`, any commutative ring `k`): dualising the
augmentation sequence gives `D I_G ≅ coker(D ε) ≅ coker N_G = J_G`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
noncomputable def dualAugmentationIdealIso :
    (Rep.ihom (augmentationIdeal k G)).obj (Rep.trivial k G k) ≅ normQuotient k G :=
  IsColimit.coconePointUniqueUpToIso (pre_augmentation_shortExact _).gIsCokernel
      (cokernelIsCokernel _) ≪≫
    cokernel.mapIso _ (normElementHom k G) dualUnitIso dualLeftRegularIso
      pre_augmentationHom_comp_dualLeftRegularIso_hom

/-- `dualAugmentationIdealIso` turns `D(ι)` into the projection `k[G] → J_G`. -/
lemma pre_kernelι_comp_dualAugmentationIdealIso_hom :
    (MonoidalClosed.pre (kernel.ι (augmentationHom k G))).app (Rep.trivial k G k) ≫
      dualAugmentationIdealIso.hom =
        dualLeftRegularIso.hom ≫ cokernel.π (normElementHom k G) := by
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    (pre_augmentation_shortExact (Rep.trivial k G k)).gIsCokernel (cokernelIsCokernel _)
    WalkingParallelPair.one
  simp only [Cofork.app_one_eq_π, CokernelCofork.π_ofπ, Cofork.π_ofπ] at h
  rw [dualAugmentationIdealIso, Iso.trans_hom, ← Category.assoc, h, cokernel.mapIso_hom,
    cokernel.π_desc]

/-- **`Hom_k(J_G, k) ≅ I_G`** (finite `G`, any commutative ring `k`): dualising the
norm sequence gives `D J_G ≅ ker(D N_G) ≅ ker ε = I_G`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
noncomputable def dualNormQuotientIso :
    (Rep.ihom (normQuotient k G)).obj (Rep.trivial k G k) ≅ augmentationIdeal k G :=
  IsLimit.conePointUniqueUpToIso (pre_norm_shortExact _).fIsKernel (kernelIsKernel _) ≪≫
    kernel.mapIso _ (augmentationHom k G) dualLeftRegularIso dualUnitIso
      pre_normElementHom_comp_dualUnitIso_hom

/-- `dualNormQuotientIso` turns `D(π)` into the inclusion `I_G → k[G]`. -/
lemma dualNormQuotientIso_hom_comp_kernelι :
    dualNormQuotientIso.hom ≫ kernel.ι (augmentationHom k G) =
      (MonoidalClosed.pre (cokernel.π (normElementHom k G))).app (Rep.trivial k G k) ≫
        dualLeftRegularIso.hom := by
  have h := IsLimit.conePointUniqueUpToIso_hom_comp
    (pre_norm_shortExact (Rep.trivial k G k)).fIsKernel (kernelIsKernel _)
    WalkingParallelPair.zero
  simp only [Fork.app_zero_eq_ι, KernelFork.ι_ofι, Fork.ι_ofι] at h
  rw [dualNormQuotientIso, Iso.trans_hom, Category.assoc, kernel.mapIso_hom, kernel.lift_ι,
    ← Category.assoc, h]

end Isos

section Tensor

variable {k G : Type u} [CommRing k] [Group G]

/-- **`M ⊗ Hom_k(I_G, k) ≅ Hom_k(I_G, M)`**: `I_G` is finite free over `k`, hence
finitely generated projective (`instFreeAugmentationIdealV`,
`instFiniteAugmentationIdealV`), so `tensorIhomTrivialFiniteFree_iso` applies (finite
`G`, any commutative ring `k`).
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
noncomputable def tensorDualAugmentationIdealIso [Finite G] (M : Rep k G) :
    M ⊗ (Rep.ihom (augmentationIdeal k G)).obj (Rep.trivial k G k) ≅
      (Rep.ihom (augmentationIdeal k G)).obj M :=
  tensorIhomTrivialFiniteFree_iso M (augmentationIdeal k G)

/-- **`M ⊗ Hom_k(J_G, k) ≅ Hom_k(J_G, M)`**: `J_G` is finite free over `k`, hence
finitely generated projective (`normQuotientV_free`, `normQuotientV_finite`), so
`tensorIhomTrivialFiniteFree_iso` applies (finite `G`, any commutative ring `k`).
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
noncomputable def tensorDualNormQuotientIso [Finite G] (M : Rep k G) :
    M ⊗ (Rep.ihom (normQuotient k G)).obj (Rep.trivial k G k) ≅
      (Rep.ihom (normQuotient k G)).obj M :=
  tensorIhomTrivialFiniteFree_iso M (normQuotient k G)

end Tensor

end KLinearDual

section WholeGroupShift

/-!
### Whole-group dimension-shift isomorphisms and `p`-torsion transport

The isomorphisms `tateShiftUpStepIso` / `tateShiftUpIso` above are stated over an
arbitrary subgroup `H ⊆ G` (via `Rep.res H.subtype`). Several downstream (unported)
chapters (e.g. Triviality's `p`-elementary criterion, and the Duality part) need the
*whole-group* form instead, so we record the restriction-free one-step and
iterated Tate shift isomorphisms here, built from the same short exact sequences
`0 → A → Ind_G(A) → A₁ → 0` and `0 → A₋₁ → Ind_G(A) → A → 0` and the whole-group
Tate-acyclicity of induced modules (`isZero_tateCohomology_ind_full`). We also
record that the shift preserves the property of being killed by `p`.
-/

variable {k : Type} [CommRing k] {G : Type} [Group G] [Finite G]

/-- **Whole-group one-step positive Tate shift**: `Ĥⁿ(G, A) ≅ Ĥⁿ⁻¹(G, A₁)`, the
connecting isomorphism of the Tate long exact sequence of
`0 → A → Ind_G(A) → A₁ → 0`. Restriction-free analogue of `tateShiftUpStepIso`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def tateShiftUpStepIso' (A : Rep k G) (n : ℤ) :
    tateCohomology A n ≅ tateCohomology (shiftUp A) (n - 1) := by
  have hSE := shiftUpShortComplex_shortExact A
  have hz1 : IsZero (tateCohomology (ind A) (n - 1)) :=
    isZero_tateCohomology_ind_full A (n - 1)
  have hz2 : IsZero (tateCohomology (ind A) (n - 1 + 1)) :=
    isZero_tateCohomology_ind_full A (n - 1 + 1)
  have hmono : Mono (TateCohomology.δ hSE (n - 1)) :=
    (TateCohomology.exact₃ hSE (n - 1)).mono_g (hz1.eq_of_src _ _)
  have hepi : Epi (TateCohomology.δ hSE (n - 1)) :=
    (TateCohomology.exact₁ hSE (n - 1)).epi_f (hz2.eq_of_tgt _ _)
  haveI : IsIso (TateCohomology.δ hSE (n - 1)) := isIso_of_mono_of_epi _
  refine (eqToIso ?_).trans (asIso (TateCohomology.δ hSE (n - 1))).symm
  congr 1
  ring

/-- The inverse of `tateShiftUpStepIso'` is the Tate connecting map of
`0 → A → Ind_G(A) → A₁ → 0` followed by the degree `eqToHom` (the API consumers use
instead of unfolding the definition). -/
lemma tateShiftUpStepIso'_inv (A : Rep k G) (n : ℤ) :
    (tateShiftUpStepIso' A n).inv =
      TateCohomology.δ (shiftUpShortComplex_shortExact A) (n - 1) ≫
        eqToHom (by congr 1; ring) :=
  rfl

/-- **Whole-group one-step negative Tate shift**: `Ĥⁿ(G, A) ≅ Ĥⁿ⁺¹(G, A₋₁)`, the
connecting isomorphism of the Tate long exact sequence of
`0 → A₋₁ → Ind_G(A) → A → 0`. Restriction-free analogue of `tateShiftDownStepIso`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def tateShiftDownStepIso' (A : Rep k G) (n : ℤ) :
    tateCohomology A n ≅ tateCohomology (shiftDown A) (n + 1) := by
  have hSE := shiftDownShortComplex_shortExact A
  have hmidn : IsZero (tateCohomology (ind A) n) := isZero_tateCohomology_ind_full A n
  have hmidn1 : IsZero (tateCohomology (ind A) (n + 1)) :=
    isZero_tateCohomology_ind_full A (n + 1)
  have hmono : Mono (TateCohomology.δ hSE n) :=
    (TateCohomology.exact₃ hSE n).mono_g (hmidn.eq_zero_of_src _)
  have hepi : Epi (TateCohomology.δ hSE n) :=
    (TateCohomology.exact₁ hSE n).epi_f (hmidn1.eq_zero_of_tgt _)
  have hiso : IsIso (TateCohomology.δ hSE n) :=
    @isIso_of_mono_of_epi (ModuleCat k) _ _ _ _ (TateCohomology.δ hSE n) hmono hepi
  exact @asIso _ _ _ _ (TateCohomology.δ hSE n) hiso

/-- The hom of `tateShiftDownStepIso'` is the Tate connecting map of
`0 → A₋₁ → Ind_G(A) → A → 0` (the API consumers use instead of unfolding the definition). -/
lemma tateShiftDownStepIso'_hom (A : Rep k G) (n : ℤ) :
    (tateShiftDownStepIso' A n).hom =
      TateCohomology.δ (shiftDownShortComplex_shortExact A) n :=
  rfl

/-- **Whole-group iterated positive Tate shift**: `Ĥⁿ(G, A) ≅ Ĥⁿ⁻ᵐ(G, A_m)` for
`m ≥ 0`. Restriction-free analogue of `tateShiftUpIso`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def tateShiftUpIso' (A : Rep k G) (n : ℤ) : (m : ℕ) →
    tateCohomology A n ≅ tateCohomology (shiftUpIter A m) (n - m)
  | 0 => eqToIso (by simp)
  | (m + 1) =>
      (tateShiftUpIso' A n m).trans <|
        (tateShiftUpStepIso' (shiftUpIter A m) (n - m)).trans <|
          eqToIso (by rw [shiftUpIter_succ]; push_cast; ring_nf)

/-- **Whole-group iterated negative Tate shift**: `Ĥⁿ(G, A) ≅ Ĥⁿ⁺ᵐ(G, A₋m)` for
`m ≥ 0`. Restriction-free analogue of `tateShiftDownIso`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def tateShiftDownIso' (A : Rep k G) (n : ℤ) : (m : ℕ) →
    tateCohomology A n ≅ tateCohomology (shiftDownIter A m) (n + m)
  | 0 => eqToIso (by simp)
  | (m + 1) =>
      (tateShiftDownIso' A n m).trans <|
        (tateShiftDownStepIso' (shiftDownIter A m) (n + m)).trans <|
          eqToIso (by rw [shiftDownIter_succ]; push_cast; ring_nf)

/-!
### `p`-torsion is preserved by the dimension shift

The shifted modules `A_m` and `A₋m` are again killed by `p` when `A` is
(blueprint `triviality:p-elementary`, Step 1: "the induced modules used in the
shift are `p`-primary and killed by `p`"). Concretely `Ind_G(A) = Map(G, A)` is
killed by `p` coordinatewise, a submodule/quotient of a `p`-killed module is
`p`-killed, and `A_m` / `A₋m` are iterated cokernels/kernels against induced
modules.
-/

variable (p : ℕ)

omit [Finite G] in
/-- If `p · M = 0` and `f : M ⟶ N` is (underlying-)surjective then `p · N = 0`. -/
lemma pSMul_of_surjective {M N : Rep ℤ G} (f : M ⟶ N)
    (hf : Function.Surjective f.hom) (hM : ∀ x : M.V, (p : ℤ) • x = 0) :
    ∀ y : N.V, (p : ℤ) • y = 0 := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  rw [← map_zsmul f.hom, hM, map_zero]

omit [Finite G] in
/-- If `p · N = 0` and `f : M ⟶ N` is (underlying-)injective then `p · M = 0`. -/
lemma pSMul_of_injective {M N : Rep ℤ G} (f : M ⟶ N)
    (hf : Function.Injective f.hom) (hN : ∀ y : N.V, (p : ℤ) • y = 0) :
    ∀ x : M.V, (p : ℤ) • x = 0 := by
  intro x
  apply hf
  rw [map_zsmul, hN, map_zero]

omit [Finite G] in
/-- `Ind_G(A) = Map(G, A)` is killed by `p` coordinatewise. -/
lemma pSMul_ind {A : Rep ℤ G} (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    ∀ x : (ind A).V, (p : ℤ) • x = 0 := by
  intro x
  have h : ((p : ℤ) • x : G → A.V) = 0 := by
    funext g
    exact hpA _
  exact h

omit [Finite G] in
/-- The positive shift `A₁` is killed by `p` if `A` is (quotient of `Ind_G(A)`). -/
lemma pSMul_shiftUp {B : Rep ℤ G} (hB : ∀ b : B.V, (p : ℤ) • b = 0) :
    ∀ y : (shiftUp B).V, (p : ℤ) • y = 0 :=
  pSMul_of_surjective p (shiftUpShortComplex B).g
    ((Rep.epi_iff_surjective _).1 (shiftUpShortComplex_shortExact B).epi_g)
    (pSMul_ind p hB)

/-- The negative shift `A₋₁` is killed by `p` if `A` is (submodule of
`Ind_G(A)`). -/
lemma pSMul_shiftDown {B : Rep ℤ G} (hB : ∀ b : B.V, (p : ℤ) • b = 0) :
    ∀ y : (shiftDown B).V, (p : ℤ) • y = 0 :=
  pSMul_of_injective p (shiftDownShortComplex B).f
    ((Rep.mono_iff_injective _).1 (shiftDownShortComplex_shortExact B).mono_f)
    (pSMul_ind p hB)

omit [Finite G] in
/-- Iterated positive shift `A_m` is killed by `p` if `A` is. -/
lemma pSMul_shiftUpIter {A : Rep ℤ G} (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    ∀ (m : ℕ) (a : (shiftUpIter A m).V), (p : ℤ) • a = 0
  | 0 => hpA
  | (m + 1) => pSMul_shiftUp p (pSMul_shiftUpIter hpA m)

/-- Iterated negative shift `A₋m` is killed by `p` if `A` is. -/
lemma pSMul_shiftDownIter {A : Rep ℤ G} (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    ∀ (m : ℕ) (a : (shiftDownIter A m).V), (p : ℤ) • a = 0
  | 0 => hpA
  | (m + 1) => pSMul_shiftDown p (pSMul_shiftDownIter hpA m)

end WholeGroupShift

section IndTensorRight

open MonoidalCategory

universe v

variable {k G : Type v} [CommRing k] [Group G] [Finite G]

/-- `TensorProduct.piLeft` on a pure tensor, coordinatewise:
`(x ⊗ b)(τ) = x(τ) ⊗ b`. -/
lemma piLeft_tmul_apply [DecidableEq G] (A B : Rep.{v} k G) (x : G → A.V) (b : B.V) (τ : G) :
    TensorProduct.piLeft k B.V (fun _ : G => A.V) (x ⊗ₜ[k] b) τ = x τ ⊗ₜ[k] b := by
  simp only [TensorProduct.piLeft, LinearEquiv.trans_apply, TensorProduct.comm_tmul,
    TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, LinearEquiv.piCongrRight_apply]

/-- **Projection-formula strength isomorphism** `Ind_G(A) ⊗ B ≅ Ind_G(A ⊗ B)`
(finite `G`), the untwisted natural map `(x ⊗ b)(σ) = x(σ) ⊗ b`, i.e. Mathlib's
`TensorProduct.piLeft`, checked `G`-equivariant. Same iso as `indTensorFirstIso`
(`CFT/Foundations/Induced.lean`, the equivalence underlying `isInduced_ind_tensor`),
re-exposed with the `@[simp]` pointwise lemma `indTensorRightIso_hom_tmul` and its
interaction with the norm map (`indTensorRightIso_hom_comp_normHom`).
-- blueprint.tex foundations:ind-tensor-finite (Remark) / tn:duality-QZ (Case i=0) -/
noncomputable def indTensorRightIso (A B : Rep.{v} k G) : ind A ⊗ B ≅ ind (A ⊗ B) := by
  classical
  let E : TensorProduct k (G → A.V) B.V ≃ₗ[k] (G → TensorProduct k A.V B.V) :=
    TensorProduct.piLeft k B.V (fun _ : G => A.V)
  have hE : ∀ (x : G → A.V) (b : B.V) (τ : G), E (x ⊗ₜ[k] b) τ = x τ ⊗ₜ[k] b := by
    intro x b τ
    exact piLeft_tmul_apply A B x b τ
  have he : ∀ g : G,
      (E : TensorProduct k (G → A.V) B.V →ₗ[k] _) ∘ₗ ((indRep A).tprod B.ρ) g =
        (indRep (A ⊗ B) g) ∘ₗ (E : TensorProduct k (G → A.V) B.V →ₗ[k] _) := by
    intro g
    refine TensorProduct.ext' fun x b => ?_
    funext τ
    simp only [LinearMap.comp_apply]
    rw [Representation.tprod_apply, TensorProduct.map_tmul]
    -- `↑E` and `E` print alike but are not syntactically equal; `LinearEquiv.coe_coe`
    -- rewrites to the spelling `hE` is stated in.
    simp only [LinearEquiv.coe_coe]
    rw [hE (indRep A g x) (B.ρ g b) τ, indRep_apply, indRep_apply, hE x b (g⁻¹ * τ),
      Rep.tensor_ρ]
    simp [Representation.tprod_apply, TensorProduct.map_tmul]
  exact Rep.mkIso (Representation.Equiv.mk E he)

@[simp] lemma indTensorRightIso_hom_tmul (A B : Rep.{v} k G) (x : G → A.V) (b : B.V)
    (τ : G) :
    ((indTensorRightIso A B).hom.hom (x ⊗ₜ[k] b)) τ = x τ ⊗ₜ[k] b := by
  classical
  exact piLeft_tmul_apply A B x b τ

/-- **Strength/norm square**: descending the norm along the strength iso gives the
whiskered norm, `(indTensorRightIso A B).hom ≫ ν_{A⊗B} = ν_A ▷ B`. On `x ⊗ b`
both sides are `(∑_σ x σ) ⊗ b`.
-- blueprint.tex foundations:dim-shift (Prop.) / tn:duality-QZ (Case i=0) -/
lemma indTensorRightIso_hom_comp_normHom (A B : Rep.{v} k G) :
    (indTensorRightIso A B).hom ≫ normHom (A ⊗ B) = normHom A ▷ B := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine TensorProduct.ext' fun x b => ?_
  rw [Representation.IntertwiningMap.coe_toLinearMap,
    Representation.IntertwiningMap.coe_toLinearMap]
  have hlhs : ((indTensorRightIso A B).hom ≫ normHom (A ⊗ B)).hom (x ⊗ₜ[k] b)
      = ∑ σ : G, x σ ⊗ₜ[k] b := by
    rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, normHom_hom_apply]
    exact Finset.sum_congr rfl (fun σ _ => indTensorRightIso_hom_tmul A B x b σ)
  have hrhs : (normHom A ▷ B).hom (x ⊗ₜ[k] b) = (∑ σ : G, x σ) ⊗ₜ[k] b := by
    rw [Rep.hom_whiskerRight]
    exact congrArg (fun z => z ⊗ₜ[k] b) (normHom_hom_apply A x)
  exact hlhs.trans ((TensorProduct.sum_tmul _ _ _).symm.trans hrhs.symm)

end IndTensorRight

end TateCohomology
