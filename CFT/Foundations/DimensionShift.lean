/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.Induced
import CFT.Foundations.LongExactSequence
import CFT.Foundations.Tate
import CFT.Foundations.ChangeOfGroup
import CFT.Foundations.DualStandardComplex
import CFT.Foundations.StandardResolution
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.RepresentationTheory.Rep.Res
import Mathlib.RepresentationTheory.Induced
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.GroupTheory.Divisible
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Abelian.Injective.Basic
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

attribute [local instance] Fintype.ofFinite

/-!
# Foundations: dimension shifting — the modules `A_p`, `A₋p`, `I_G`, `J_G`

This module supplies the **faithful definitions only** for the dimension-shifting
proposition, blueprint `\label{foundations:dim-shift}` (blueprint.tex line 665).
The shift theorems themselves (the iterated connecting-map isomorphisms, the
two-sided Tate shift, and the tensor identifications) are *stated and proved* in
the sibling scaffold/proof tasks `foundations-6-2`, `foundations-6-3`,
`foundations-6-4`; nothing here is a stub or a `True`-proxy.

For a `G`-module `A` (an object of `Rep k G`, built on `Ind_G(A)` from
`CFT/Foundations/Induced.lean`) we define:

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

We state `I_G`, `J_G` over a general `CommRing k`; the blueprint uses `k = ℤ`,
which is the intended specialisation for the tensor identifications
(`A_p ≅ A ⊗ J_G^{⊗p}`, `A₋p ≅ A ⊗ I_G^{⊗p}`), where `ℤ`-freeness is load-bearing.
-/

open CategoryTheory CategoryTheory.Limits

namespace CFT.Foundations

section Up

variable {k G : Type*} [CommRing k] [Group G]

/-- The constants linear map `A → Map(G, A)`, `a ↦ (σ ↦ a)`. -/
noncomputable def constLinearMap (A : Rep k G) : A →ₗ[k] (G → A) where
  toFun a := fun _ => a
  map_add' a b := by ext; simp
  map_smul' c a := by ext; simp

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion of constants `A ↪ Ind_G(A)`, `a ↦ (σ ↦ a)`, as a morphism of
`G`-modules. It is `G`-equivariant: `(g • const a)(τ) = g · a = const (g·a)(τ)`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def shiftUpHom (A : Rep k G) : A ⟶ ind A :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap A.ρ (indRep A)
    (constLinearMap A) (by
      intro g a
      ext τ
      simp [constLinearMap])

set_option backward.isDefEq.respectTransparency false in
/-- `A₁ = coker(A ↪ Ind_G(A))`, the first (positive) dimension shift of `A`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def shiftUp (A : Rep k G) : Rep k G := cokernel (shiftUpHom A)

/-- Iterated positive dimension shift `A_p`: `A_0 = A`, `A_{p+1} = (A_p)₁`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def shiftUpIter (A : Rep k G) : ℕ → Rep k G
  | 0 => A
  | (p + 1) => shiftUp (shiftUpIter A p)

@[simp] lemma shiftUpIter_zero (A : Rep k G) : shiftUpIter A 0 = A := rfl

@[simp] lemma shiftUpIter_succ (A : Rep k G) (p : ℕ) :
    shiftUpIter A (p + 1) = shiftUp (shiftUpIter A p) := rfl

/-- **Naturality of the constant-inclusion** on morphisms: for `f : A ⟶ B`, the
square `shiftUpHom A ≫ Ind_G(f) = f ≫ shiftUpHom B` commutes, since both send
`a` to the constant function `τ ↦ f(a)`. -/
lemma shiftUpHom_naturality {A B : Rep k G} (f : A ⟶ B) :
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
noncomputable def shiftUpMapIso {A B : Rep k G} (f : A ≅ B) :
    shiftUp A ≅ shiftUp B :=
  cokernel.mapIso (shiftUpHom A) (shiftUpHom B) f
    ((indFunctor (k := k) (G := G)).mapIso f) (by
      rw [Functor.mapIso_hom]; exact shiftUpHom_naturality f.hom)

end Up

section Down

variable {k G : Type*} [CommRing k] [Group G] [Finite G]

/-- The norm linear map `Map(G, A) → A`, `x ↦ Σ_{σ∈G} x(σ)` (finite `G`). -/
noncomputable def normLinearMap (A : Rep k G) : (G → A) →ₗ[k] A where
  toFun x := ∑ σ : G, x σ
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]

/-- The norm map `ν : Ind_G(A) → A`, `x ↦ Σ_{σ∈G} x(σ)`, as a morphism of
`G`-modules (finite `G`). Equivariance uses the reindexing `τ ↦ g τ`:
`ν(g • x) = Σ_τ g · x(g⁻¹τ) = g · Σ_σ x(σ) = g · ν(x)`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def normHom (A : Rep k G) : ind A ⟶ A :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap (indRep A) A.ρ
    (normLinearMap A) (by
      intro g x
      change ∑ τ : G, (indRep A g x) τ = A.ρ g (∑ σ : G, x σ)
      simp only [indRep_apply, map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ (fun τ => by simp))

@[simp] lemma normHom_hom_apply (A : Rep k G) (x : G → A) :
    (normHom A).hom x = ∑ σ : G, x σ := rfl

open Classical in
/-- The norm map is a retraction of the coordinate inclusion at any `τ`:
`ν (single τ a) = ∑_σ (single τ a) σ = a`, since only the `σ = τ` summand survives.
Stated for the coordinate inclusion `LinearMap.single` so it matches the map
appearing after `ihomIndLeftIso`; used in the dual dimension-shift bridge
(`CFT/Cup/Tate.lean`) to identify `ν ∘ (coordinate inclusion) = id`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma normHom_hom_single (A : Rep k G) (τ : G) (a : A.V) :
    (normHom A).hom.toLinearMap (LinearMap.single k (fun _ : G => A.V) τ a) = a := by
  change ∑ σ : G, (Pi.single τ a) σ = a
  rw [Finset.sum_eq_single τ]
  · exact Pi.single_eq_same _ _
  · intro b _ hb; exact Pi.single_eq_of_ne hb _
  · simp

open Classical in
/-- Map-level form of `normHom_hom_single`: `ν ∘ₗ (coordinate inclusion at τ) = id`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma normHom_comp_single (A : Rep k G) (τ : G) :
    (normHom A).hom.toLinearMap ∘ₗ LinearMap.single k (fun _ : G => A.V) τ
      = LinearMap.id := by
  ext a
  simp only [LinearMap.id_apply]
  exact normHom_hom_single A τ a

/-- `A₋₁ = ker(Ind_G(A) →[ν] A)`, the first negative dimension shift of `A`
(finite `G`).
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def shiftDown (A : Rep k G) : Rep k G := kernel (normHom A)

/-- Iterated negative dimension shift `A₋p`: `A₋0 = A`, `A₋(p+1) = (A₋p)₋₁`
(finite `G`).
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def shiftDownIter (A : Rep k G) : ℕ → Rep k G
  | 0 => A
  | (p + 1) => shiftDown (shiftDownIter A p)

@[simp] lemma shiftDownIter_zero (A : Rep k G) : shiftDownIter A 0 = A := rfl

@[simp] lemma shiftDownIter_succ (A : Rep k G) (p : ℕ) :
    shiftDownIter A (p + 1) = shiftDown (shiftDownIter A p) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Naturality of the norm map** on morphisms: for `f : A ⟶ B`, the square
`Ind_G(f) ≫ ν_B = ν_A ≫ f` commutes, since both send `x` to `f(Σ_σ x(σ))`. This
is the dual analogue of `shiftUpHom_naturality`. -/
lemma normHom_naturality {A B : Rep k G} (f : A ⟶ B) :
    (indFunctor (k := k) (G := G)).map f ≫ normHom B
      = normHom A ≫ f := by
  apply Rep.hom_ext
  ext x
  change ∑ σ : G, f.hom (x σ) = f.hom (∑ σ : G, x σ)
  rw [← map_sum]

/-- **Functoriality of the negative dimension shift on isomorphisms.** An iso
`f : A ≅ B` induces `shiftDown A ≅ shiftDown B`, via `kernel.mapIso` and the
naturality of the norm map `normHom` (`normHom_naturality`). Dual analogue of
`shiftUpMapIso`. -/
noncomputable def shiftDownMapIso {A B : Rep k G} (f : A ≅ B) :
    shiftDown A ≅ shiftDown B :=
  kernel.mapIso (normHom A) (normHom B) ((indFunctor (k := k) (G := G)).mapIso f) f
    (by rw [Functor.mapIso_hom]; exact (normHom_naturality f.hom).symm)

end Down

section Augmentation

universe u

variable (k G : Type u) [CommRing k] [Group G]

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
      change (Finsupp.linearCombination k fun _ : G => (1 : k))
          ((MonoidAlgebra.coeffLinearEquiv k)
            (Representation.ofMulAction k G G g x)) = _
      simp [Representation.ofMulAction_def, Finsupp.linearCombination_mapDomain,
        Function.comp_def])

/-- The augmentation ideal `I_G = ker(ε : k[G] → k)` as a `G`-module. The
blueprint uses `k = ℤ`; we state it over a general `CommRing k`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def augmentationIdeal : Rep k G := kernel (augmentationHom k G)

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
      change (∑ h : G, MonoidAlgebra.single h n)
          = Representation.ofMulAction k G G g (∑ h : G, MonoidAlgebra.single h n)
      rw [map_sum]
      simp only [Representation.ofMulAction_single]
      exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ (fun h => by simp))

/-- The norm cokernel `J_G = coker(k →[N_G] k[G])` as a `G`-module (finite `G`).
The blueprint uses `k = ℤ`; we state it over a general `CommRing k`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def normQuotient [Finite G] : Rep k G := cokernel (normElementHom k G)

end Augmentation

section ShortExact

variable {k G : Type*} [CommRing k] [Group G]

/-- The inclusion of constants `A ↪ Ind_G(A)` is a monomorphism: on underlying
`k`-modules it is `constLinearMap A : a ↦ (σ ↦ a)`, which is injective because
`G` is inhabited (evaluate a constant function at `1`).
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma mono_shiftUpHom (A : Rep k G) : Mono (shiftUpHom A) := by
  rw [Rep.mono_iff_injective]
  intro a b h
  have h1 : ((shiftUpHom A).hom a) (1 : G) = ((shiftUpHom A).hom b) (1 : G) :=
    congrFun h 1
  exact h1

/-- The defining short exact sequence `0 → A → Ind_G(A) → A₁ → 0` of `G`-modules,
realised as the cokernel sequence of the inclusion of constants (`shiftUp A` is
`cokernel (shiftUpHom A)` by definition).
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def shiftUpShortComplex (A : Rep k G) : ShortComplex (Rep k G) :=
  ShortComplex.mk (shiftUpHom A) (cokernel.π (shiftUpHom A)) (cokernel.condition _)

/-- The sequence `0 → A → Ind_G(A) → A₁ → 0` is short exact: exactness is the
cokernel-sequence exactness, `mono_f` is `mono_shiftUpHom`, and `epi_g` is the
built-in epi of the cokernel projection.
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma shiftUpShortComplex_shortExact (A : Rep k G) :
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
shift in `CFT/Cup/Tate.lean`) close the SES bridge with a plain `rw`/`exact` on
already-fixed objects, avoiding the ModuleCat/cokernel `whnf` defeq blowup that
arises when the same specialisation of `TateCohomology.δ_naturality` is elaborated inline
against the associator-transported objects. -/

set_option backward.isDefEq.respectTransparency false in
/-- **Functoriality of the positive dimension shift.** A `G`-module map
`f : A ⟶ B` induces `shiftUp A ⟶ shiftUp B` on the cokernels of the
constant-inclusions, using naturality of `shiftUpHom` (`shiftUpHom_naturality`).
Generalises `shiftUpMapIso` (which handles isomorphisms) to arbitrary maps. -/
-- blueprint.tex foundations:dim-shift (Prop.)
noncomputable def shiftUpMap {A B : Rep k G} (f : A ⟶ B) : shiftUp A ⟶ shiftUp B :=
  cokernel.map (shiftUpHom A) (shiftUpHom B) f (indMap f) (shiftUpHom_naturality f)

set_option backward.isDefEq.respectTransparency false in
/-- The `shiftUp`-projection ladder for `shiftUpMap f`:
`cokernel.π (shiftUpHom A) ≫ shiftUpMap f = Ind_G(f) ≫ cokernel.π (shiftUpHom B)`. -/
-- blueprint.tex foundations:dim-shift (Prop.)
@[reassoc]
theorem cokernelπ_shiftUpMap {A B : Rep k G} (f : A ⟶ B) :
    cokernel.π (shiftUpHom A) ≫ shiftUpMap f
      = indMap f ≫ cokernel.π (shiftUpHom B) := by
  rw [shiftUpMap]
  exact cokernel.π_desc (f := shiftUpHom A) (indMap f ≫ cokernel.π (shiftUpHom B)) _

/-- The morphism of shift-up short complexes
`shiftUpShortComplex A ⟶ shiftUpShortComplex B` induced by a `G`-module map
`f : A ⟶ B`, with `X₁`-component `f`, `X₂`-component `Ind_G(f)` and
`X₃`-component `shiftUpMap f` (functoriality of `shiftUp`). Feeding this to
`TateCohomology.δ_naturality` transports the connecting map `TateCohomology.δ` of
`shiftUpShortComplex A`
to that of `shiftUpShortComplex B`. -/
-- blueprint.tex foundations:dim-shift (Prop.); foundations:tate-les (Thm. 1.12)
noncomputable def shiftUpShortComplexHom {A B : Rep k G} (f : A ⟶ B) :
    shiftUpShortComplex A ⟶ shiftUpShortComplex B where
  τ₁ := f
  τ₂ := indMap f
  τ₃ := shiftUpMap f
  comm₁₂ := (shiftUpHom_naturality f).symm
  comm₂₃ := (cokernelπ_shiftUpMap f).symm

@[simp] theorem shiftUpShortComplexHom_τ₁ {A B : Rep k G} (f : A ⟶ B) :
    (shiftUpShortComplexHom f).τ₁ = f := rfl

@[simp] theorem shiftUpShortComplexHom_τ₃ {A B : Rep k G} (f : A ⟶ B) :
    (shiftUpShortComplexHom f).τ₃ = shiftUpMap f := rfl

section Res

variable {H : Type*} [Group H]

/-- Restriction along `f : H →* G` preserves finite limits. The restriction
functor is the identity on underlying `k`-modules, so post-composing with the
(limit-preserving) forgetful functor `Rep k H ⥤ ModuleCat k` recovers the
forgetful functor `Rep k G ⥤ ModuleCat k`; that forgetful functor reflects
isomorphisms and hence finite limits, so restriction preserves them.
-- blueprint.tex foundations:dim-shift (Prop.) -/
instance preservesFiniteLimits_resFunctor (f : H →* G) :
    Limits.PreservesFiniteLimits (Rep.resFunctor (k := k) f) := by
  have h : Limits.PreservesFiniteLimits
      (Rep.resFunctor (k := k) f ⋙ forget₂ (Rep k H) (ModuleCat k)) :=
    inferInstanceAs (Limits.PreservesFiniteLimits (forget₂ (Rep k G) (ModuleCat k)))
  exact Limits.preservesFiniteLimits_of_reflects_of_preserves _
    (forget₂ (Rep k H) (ModuleCat k))

/-- Restriction along `f : H →* G` preserves finite colimits (same argument as
`preservesFiniteLimits_resFunctor`, with colimits).
-- blueprint.tex foundations:dim-shift (Prop.) -/
instance preservesFiniteColimits_resFunctor (f : H →* G) :
    Limits.PreservesFiniteColimits (Rep.resFunctor (k := k) f) := by
  have h : Limits.PreservesFiniteColimits
      (Rep.resFunctor (k := k) f ⋙ forget₂ (Rep k H) (ModuleCat k)) :=
    inferInstanceAs (Limits.PreservesFiniteColimits (forget₂ (Rep k G) (ModuleCat k)))
  exact Limits.preservesFiniteColimits_of_reflects_of_preserves _
    (forget₂ (Rep k H) (ModuleCat k))

/-- The restriction of the defining sequence `0 → A → Ind_G(A) → A₁ → 0` to a
subgroup `H ⊆ G` is again short exact. The blueprint's "closed `H`" is the
general subgroup here: the topology enters only through the acyclicity input, not
the short-exactness of this sequence. Uses that `Rep.resFunctor H.subtype` is
exact (preserves finite limits and colimits).
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma shiftUpShortComplex_res_shortExact (A : Rep k G) (H : Subgroup G) :
    ((shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).ShortExact :=
  (shiftUpShortComplex_shortExact A).map_of_exact _

end Res

section DeltaShift

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- **Single-step dimension shift, `n = 0`** (blueprint `foundations:dim-shift`,
tex line 665): the connecting map `δ : H⁰(H, A₁) → H¹(H, A)` of the restricted
defining sequence `0 → A → Ind_G(A) → A₁ → 0` is surjective (an epimorphism),
over every subgroup `H ⊆ G`. From exactness of the long exact sequence at
`H¹(H, A)` (`Hⁱ(A₁) →[δ] H¹(A) → H¹(Ind)`) with `H¹(H, Ind_G A) = 0`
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

end ShortExact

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

/-- The defining short complex `0 → A₋₁ → Ind_G(A) → A → 0` (finite `G`), with
`A₋₁ = ker(Ind_G(A) →[ν] A)` and `Ind_G(A) → A` the norm map `ν`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def shiftDownShortComplex (A : Rep k G) : ShortComplex (Rep k G) :=
  ShortComplex.mk (kernel.ι (normHom A)) (normHom A) (kernel.condition _)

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
    change (∑ σ : G, if σ = 1 then a else 0) = a
    simp
  exact
    { exact := ShortComplex.kernelSequence_exact (normHom A)
      mono_f := by dsimp [shiftDownShortComplex]; infer_instance
      epi_g := hepi }

omit [Finite G] in
/-- **Restriction preserves short exactness.** For a group homomorphism
`f : H →* G`, the restriction functor `Rep.resFunctor f` sends a short exact
sequence of `G`-modules to a short exact sequence of `H`-modules. Restriction
does not change the underlying `k`-module or the underlying `k`-linear maps, so
monos/epis and exactness are all inherited from the underlying module category
(the forgetful functor `Rep k H ⥤ ModuleCat k` is faithful and reflects
exactness, and it factors the restriction). -/
lemma resFunctor_map_shortExact {H : Type u} [Group H] (f : H →* G)
    {S : ShortComplex (Rep k G)} (hS : S.ShortExact) :
    (S.map (Rep.resFunctor f)).ShortExact := by
  have hmono : Mono ((Rep.resFunctor f).map S.f) := by
    rw [Rep.mono_iff_injective]
    exact (Rep.mono_iff_injective S.f).mp hS.mono_f
  have hepi : Epi ((Rep.resFunctor f).map S.g) := by
    rw [Rep.epi_iff_surjective]
    exact (Rep.epi_iff_surjective S.g).mp hS.epi_g
  refine { mono_f := hmono, epi_g := hepi, exact := ?_ }
  -- Exactness is reflected through the faithful forgetful functor to modules,
  -- which factors the restriction: `resFunctor f ⋙ forget₂ = forget₂`.
  apply Functor.reflects_exact_of_faithful (forget₂ (Rep k H) (ModuleCat k))
  rw [← ShortComplex.map_comp]
  -- `resFunctor f ⋙ forget₂ (Rep k H) = forget₂ (Rep k G)` definitionally, so the
  -- exactness of `S` pushed through the (exact) forgetful functor closes this.
  exact hS.exact.map (forget₂ (Rep k G) (ModuleCat k))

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
  -- `Rep.resFunctor H.subtype` is exact (simultaneously a left adjoint of
  -- `coind`/`ind` and a right adjoint of `ind`), so it preserves short exactness.
  haveI := (Rep.indResAdjunction k H.subtype).rightAdjoint_preservesLimits
  haveI := (Rep.resCoindAdjunction k H.subtype).leftAdjoint_preservesColimits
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
  have hSE := resFunctor_map_shortExact (k := k) H.subtype
    (shiftDownShortComplex_shortExact A)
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

end TateShift

section TensorIdentifications

open MonoidalCategory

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

variable {G : Type} [Group G] [Finite G]

/-- `ℚ/ℤ` as the trivial `G`-module, the dualizing module of the blueprint's
dual clause. Here `ℚ/ℤ = ℚ ⧸ (ℤ·1)` with `Submodule.span ℤ {(1 : ℚ)}` the copy of
`ℤ` inside `ℚ`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
noncomputable abbrev QZMod : Rep ℤ G :=
  Rep.trivial ℤ G (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})

/-- The underlying `G`-module equivalence `B ⊗ k[G] ≃ Ind_G(B)` (finite `G`),
sending `b ⊗ single σ 1 ↦ (τ ↦ if τ = σ then b else 0)` with inverse
`x ↦ Σ_σ x(σ) ⊗ single σ 1`. Built from the standard tensor identification
`B ⊗ (G →₀ k) ≃ (G →₀ B) ≃ (G → B)`, checked `G`-equivariant against the
diagonal action on `B ⊗ k[G]` and the `Ind_G` action on `Map(G, B)`.

Stated over a general `CommRing k`; the blueprint uses `k = ℤ`.
-- blueprint.tex foundations:ind (Def. 1.9, finite-`G` clause `Ind_G(A) ≅ A ⊗ ℤ[G]`) -/
noncomputable def indTensorRepEquiv {k : Type} [CommRing k] (B : Rep k G) :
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
noncomputable def indTensorIso {k : Type} [CommRing k] (B : Rep k G) :
    ind B ≅ B ⊗ Rep.leftRegular k G :=
  (Rep.mkIso (indTensorRepEquiv B)).symm

@[simp] lemma indTensorIso_inv_hom_tmul {k : Type} [CommRing k] (B : Rep k G)
    (b : B) (w : MonoidAlgebra k G) (τ : G) :
    ((indTensorIso B).inv.hom (b ⊗ₜ w)) τ = w.coeff τ • b := by
  classical
  have h1 : (indTensorIso B).inv.hom (b ⊗ₜ w)
      = (TensorProduct.congr (LinearEquiv.refl k B) (MonoidAlgebra.coeffLinearEquiv k) ≪≫ₗ
          TensorProduct.finsuppScalarRight k k B G ≪≫ₗ
          Finsupp.linearEquivFunOnFinite k B G) (b ⊗ₜ w) := by
    rw [indTensorIso]
    simp only [Iso.symm_inv]
    rfl
  rw [h1]
  simp only [LinearEquiv.trans_apply, Finsupp.linearEquivFunOnFinite_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, MonoidAlgebra.coeffLinearEquiv_apply,
    TensorProduct.finsuppScalarRight_apply_tmul_apply]

/-- **Compatibility `ν ↔ id_B ⊗ ε`** (blueprint `foundations:dim-shift`): the
composite `Ind_G(B) ≅ B ⊗ k[G] --(𝟙_B ⊗ ε)--> B ⊗ 𝟙_ ≅ B` equals the norm map
`ν = normHom B`. Here `ε = augmentationHom` and the final `B ⊗ 𝟙_ ≅ B` is the
right unitor. This is the identity the negative-shift base lemma needs, since it
identifies `A₋₁ = ker ν` with `B ⊗ I_G` under `indTensorIso`.
-- blueprint.tex foundations:dim-shift (Prop.) -/
theorem indTensorIso_hom_augmentation {k : Type} [CommRing k] (B : Rep k G) :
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
      simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
        LinearMap.comp_apply, Rep.hom_whiskerLeft, Rep.hom_hom_rightUnitor,
        Representation.IntertwiningMap.coe_toLinearMap,
        augmentationHom, Rep.hom_ofHom]
      refine Eq.trans ?_ (Finset.sum_congr rfl fun x _ =>
        indTensorIso_inv_hom_tmul B b (MonoidAlgebra.single σ r) x).symm
      simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_smul, Finset.sum_ite_eq]

/-- **Base isomorphism `Ind_G(ℤ) ≅ ℤ[G]`** (finite `G`): the induced module of
the trivial `G`-module `ℤ` is the group ring `ℤ[G] = Rep.leftRegular ℤ G`. On
underlying modules this is `(G → ℤ) ≅ (G →₀ ℤ)` (finite `G`), `x ↦ Σ_τ single τ (x τ)`,
which intertwines the `ind` action `(σ x)(τ) = x(σ⁻¹ τ)` (trivial values) with the
left-regular action `σ • single g n = single (σg) n`.
-- blueprint.tex foundations:dim-shift (Prop.), base lemma (tex line 665) -/
noncomputable def indTrivialIso :
    ind (Rep.trivial ℤ G ℤ) ≅ Rep.leftRegular ℤ G :=
  (Rep.mkIso <| Representation.Equiv.mk
    (MonoidAlgebra.coeffLinearEquiv ℤ ≪≫ₗ Finsupp.linearEquivFunOnFinite ℤ ℤ G) (by
      intro g
      ext x τ
      simpa using Finsupp.single_apply_left (mul_right_injective g) x (g⁻¹ * τ) (1 : ℤ))).symm

/- Note (superseded): the projection-formula iso `Ind_G(B) ≅ B ⊗ ℤ[G]` is
provided above by `indTensorIso` (task foundations-6-4-3-1). Original description:
**Projection formula `Ind_G(B) ≅ B ⊗ ℤ[G]`** (finite `G`): for every
`G`-module `B`, the induced module `Ind_G(B) = Map(G, B)` is `G`-isomorphic to
`B ⊗ ℤ[G] = B ⊗ Rep.leftRegular ℤ G` (diagonal action on the tensor product).
On underlying modules the iso is `Θ : B ⊗ (G →₀ ℤ) ≅ (G → B)`,
`b ⊗ single g n ↦ (τ ↦ n·[τ=g]·b)` (built from `TensorProduct.finsuppScalarRight`
and `Finsupp.linearEquivFunOnFinite`, valid for finite `G`). It intertwines the
diagonal action `σ•(b⊗q) = (σ·b) ⊗ (σ•q)` with the `ind` action
`(σ x)(τ) = σ·x(σ⁻¹ τ)`; the value-twist `B.ρ σ` produced by moving `x(σ⁻¹τ)`
across `σ` is exactly matched by the diagonal `B.ρ σ` on the first tensor factor.
-- blueprint.tex foundations:dim-shift (Prop.), base iso (tex line 665) -/

omit [Finite G] in
/-- **Base dimension-shift tensor iso** `A₁ ≅ A ⊗ J_G` (finite `G`): the first
positive shift of `A` is `A` tensored with the norm cokernel `J_G = normQuotient`.

Proof route (blueprint, tex line 665): `A₁ = coker(A ↪ Ind_G(A))`. Identify
`Ind_G(A) ≅ A ⊗ ℤ[G]` via `indTensorIso`; under this iso the inclusion of
constants `shiftUpHom A` becomes `(ρ_ A).inv ≫ (A ◁ N_G)` where
`N_G = normElementHom : ℤ ⟶ ℤ[G]` (the unit `𝟙_ (Rep ℤ G)` is `Rep.trivial ℤ G ℤ`
by `Rep.tensorUnit`). Since `A ⊗ -` is right exact — `tensorLeft A` preserves
colimits because `Rep ℤ G` is monoidal closed
(`CategoryTheory.instPreservesColimitsTensorLeft`) — it preserves the cokernel:
`coker(A ◁ N_G) ≅ A ⊗ coker(N_G) = A ⊗ J_G`.
-- blueprint.tex foundations:dim-shift (Prop.), base lemma (tex line 665) -/
@[simp] lemma shiftUpHom_hom_apply {k : Type} [CommRing k] (A : Rep k G) (a : A) (τ : G) :
    (shiftUpHom A).hom a τ = a := rfl

/-- **Compatibility square** for the base dimension-shift iso: under the
projection-formula iso `indTensorIso : Ind_G(A) ≅ A ⊗ ℤ[G]` and the right unitor,
the inclusion of constants `shiftUpHom A : A ⟶ Ind_G(A)` corresponds to
`A ◁ N_G : A ⊗ 𝟙_ ⟶ A ⊗ ℤ[G]`, where `N_G = normElementHom`. Concretely, both
composites send `a` to `(τ ↦ a) ∈ Map(G, A)` (the constant function), since
`Θ(a ⊗ Σ_g single g 1)(τ) = Σ_g [τ = g]·a = a`.

This is the load-bearing equivariance identity of the base lemma; it is a
concrete linear-algebra computation on `A ⊗ (G →₀ k)` complicated by the
`Rep.of A.ρ = A` coercions in `shiftUpHom`/`indTensorIso` and the `DecidableEq G`
instance baked into `indTensorIso` (defined via `by classical`).
-- blueprint.tex foundations:dim-shift (Prop.), base lemma (tex line 665) -/
lemma shiftUpHom_indTensorIso_compat {k : Type} [CommRing k] (B : Rep k G) :
    shiftUpHom B ≫ (indTensorIso B).hom
      = (ρ_ B).symm.hom ≫ (tensorLeft B).map (normElementHom k G) := by
  classical
  -- Cancel the iso on the right: it suffices to show the two composites into
  -- `Ind_G(B)` agree, i.e. `shiftUpHom B = ((ρ_ B).symm.hom ≫ B ◁ N_G) ≫ Θ⁻¹`.
  rw [← Iso.eq_comp_inv, curriedTensor_obj_map]
  apply Rep.hom_ext
  ext b
  funext τ
  -- LHS is the constant function `τ ↦ b` (`shiftUpHom_hom_apply`, definitional).
  -- RHS: `(ρ_ B).symm : b ↦ b ⊗ 1`, then `B ◁ N_G : b ⊗ 1 ↦ b ⊗ ∑_g single g 1`,
  -- then `Θ⁻¹ = (indTensorIso B).inv` maps `b ⊗ ∑_g single g 1` to
  -- `τ ↦ (∑_g single g b) τ = b` via `finsuppScalarRight`.
  simp only [Rep.hom_comp, Iso.symm_hom]
  -- Evaluate `(indTensorIso B).inv` on the element (rfl through the `Rep.of` coercion).
  change b = ((TensorProduct.congr (LinearEquiv.refl k B.V)
        (MonoidAlgebra.coeffLinearEquiv k) ≪≫ₗ
      TensorProduct.finsuppScalarRight k k B.V G ≪≫ₗ
      Finsupp.linearEquivFunOnFinite k B.V G)
      (LinearMap.lTensor B.V (normElementHom k G).hom.toLinearMap
        ((Representation.TensorProduct.rid k B.ρ).symm.toIntertwiningMap b))) τ
  have hrid : (Representation.TensorProduct.rid k B.ρ).symm.toIntertwiningMap b
      = b ⊗ₜ[k] (1 : k) := rfl
  rw [hrid, LinearMap.lTensor_tmul]
  change b = ((TensorProduct.congr (LinearEquiv.refl k B.V)
        (MonoidAlgebra.coeffLinearEquiv k) ≪≫ₗ
      TensorProduct.finsuppScalarRight k k B.V G ≪≫ₗ
      Finsupp.linearEquivFunOnFinite k B.V G)
      (b ⊗ₜ[k] (∑ g : G, MonoidAlgebra.single g (1 : k)))) τ
  rw [TensorProduct.tmul_sum, map_sum]
  simp only [Finset.sum_apply, LinearEquiv.trans_apply,
    Finsupp.linearEquivFunOnFinite_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, MonoidAlgebra.coeffLinearEquiv_apply,
    MonoidAlgebra.coeff_single,
    TensorProduct.finsuppScalarRight_apply_tmul_apply,
    Finsupp.single_apply, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq' Finset.univ τ (fun _ => b)]
  simp

-- Stated over a general `CommRing k` (the blueprint uses `k = ℤ`) to sidestep the
-- `Module ℤ` diamond in the element-level equivariance check; specialises to
-- `A₁ ≅ A ⊗ J_G` at `k = ℤ` for downstream consumers.
noncomputable def shiftUpBaseIso {k : Type} [CommRing k] (B : Rep k G) :
    shiftUp B ≅ B ⊗ normQuotient k G :=
  -- `shiftUp B = coker(shiftUpHom B)`; the compatibility square identifies this
  -- cokernel with `coker(A ◁ N_G)`, and right-exactness of `tensorLeft B`
  -- (`Rep k G` is monoidal closed) identifies the latter with `B ⊗ coker(N_G)`.
  cokernel.mapIso (shiftUpHom B) ((tensorLeft B).map (normElementHom k G))
    (ρ_ B).symm (indTensorIso B) (shiftUpHom_indTensorIso_compat B) ≪≫
    (PreservesCokernel.iso (tensorLeft B) (normElementHom k G)).symm

/-- **Tensor identification, positive shift**: `A_p ≅ A ⊗ J_G^{⊗p}` for `p ≥ 0`,
as a `G`-module isomorphism, where `J_G = normQuotient` is the norm cokernel.
Proof route (blueprint): from `Ind_G(ℤ) ≅ ℤ[G]` and the sequence
`0 → ℤ →[N_G] ℤ[G] → J_G → 0` tensored with `A`, iterated.
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def shiftUpIter_tensorIso (A : Rep ℤ G) :
    (p : ℕ) → shiftUpIter A p ≅ A ⊗ tensorPow (normQuotient ℤ G) p
  -- `p = 0`: `shiftUpIter A 0 = A` and `tensorPow _ 0 = 𝟙_`, so the right
  -- unitor `A ⊗ 𝟙_ ≅ A` (inverted) gives the iso.
  | 0 => (ρ_ A).symm
  -- `p+1`: `shiftUpIter A (p+1) = shiftUp (shiftUpIter A p)`; apply the base
  -- lemma, then the IH tensored on the right by `J_G`, then the associator
  -- (with `tensorPow_succ : tensorPow _ p ⊗ J_G = tensorPow _ (p+1)`, defeq).
  | (p + 1) =>
    shiftUpBaseIso (shiftUpIter A p) ≪≫
      tensorIso (shiftUpIter_tensorIso A p) (Iso.refl (normQuotient ℤ G)) ≪≫
      α_ A (tensorPow (normQuotient ℤ G) p) (normQuotient ℤ G)

/-- **An additive functor preserves the kernel of a split epimorphism.** The
splitting lemma (`binaryBiconeOfIsSplitEpiOfKernel`) exhibits `ker f ⊕ Y ≅ X` as
a binary biproduct with `ker f → X` as its inclusion and `f` as its projection;
any additive functor preserves finite biproducts, so it sends this biproduct to a
biproduct whose corresponding inclusion `F(ker f → X)` is a kernel of `F f`. -/
theorem preservesLimit_parallelPair_of_isSplitEpi
    {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    [HasBinaryBiproducts C] [HasBinaryBiproducts D]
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

/-- The underlying augmentation map `ε : ℤ[G] → ℤ` is a split epimorphism of
`ℤ`-modules: `n ↦ single 1 n` is a `ℤ`-linear (not `G`-equivariant) section,
since `ε(single 1 n) = n`. -/
instance isSplitEpi_forget_augmentationHom {k : Type} [CommRing k] :
    IsSplitEpi ((forget₂ (Rep k G) (ModuleCat k)).map (augmentationHom k G)) :=
  IsSplitEpi.mk' ⟨ModuleCat.ofHom (MonoidAlgebra.lsingle (R := k) (1 : G)), by
    rw [Rep.forget₂_moduleCat_map]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro n
    change (augmentationHom k G).hom.toLinearMap (MonoidAlgebra.single (1 : G) n) = n
    simp [augmentationHom, LinearMap.toIntertwiningMap,
      Finsupp.linearCombination_single]⟩

/-- **Left tensoring preserves the augmentation kernel** (finite `G`): for every
`G`-module `B`, the functor `tensorLeft B` preserves the kernel of the
augmentation `ε = augmentationHom ℤ G`. Mathematically this holds because the
augmentation sequence `0 → I_G → ℤ[G] →[ε] ℤ → 0` splits as a sequence of
`ℤ`-modules (`ℤ` is projective, `ℤ`-section `n ↦ single 1 n`), so `B ⊗ -` keeps
it exact; the underlying-module tensor computed in `Rep ℤ G` therefore preserves
the kernel. This is the load-bearing exactness fact behind the negative-shift
base lemma `shiftDown_tensorIso`.
-- blueprint.tex foundations:dim-shift (Prop.), base lemma (tex line 665) -/
noncomputable instance tensorLeft_preservesKernel_augmentationHom {k : Type} [CommRing k]
    (B : Rep k G) :
    PreservesLimit (parallelPair (augmentationHom k G) 0) (tensorLeft B) := by
  -- `tensorLeft B ⋙ forget₂ ≅ forget₂ ⋙ tensorLeft B.V` (tensor computed on modules).
  have e : tensorLeft B ⋙ forget₂ (Rep k G) (ModuleCat k) ≅
      forget₂ (Rep k G) (ModuleCat k) ⋙ MonoidalCategory.tensorLeft (ModuleCat.of k B) :=
    NatIso.ofComponents (fun X => Iso.refl _) (by
      intro X Y f
      simp only [Iso.refl_hom]
      rfl)
  -- Underlying augmentation is split epi ⇒ additive `tensorLeft B.V` preserves its kernel.
  have hmod : PreservesLimit
      (parallelPair ((forget₂ (Rep k G) (ModuleCat k)).map (augmentationHom k G)) 0)
      (MonoidalCategory.tensorLeft (ModuleCat.of k B)) :=
    preservesLimit_parallelPair_of_isSplitEpi _ _
  have hdiag : PreservesLimit
      (parallelPair (augmentationHom k G) 0 ⋙ forget₂ (Rep k G) (ModuleCat k))
      (MonoidalCategory.tensorLeft (ModuleCat.of k B)) :=
    preservesLimit_of_iso_diagram (MonoidalCategory.tensorLeft (ModuleCat.of k B))
      (show parallelPair ((forget₂ (Rep k G) (ModuleCat k)).map (augmentationHom k G)) 0 ≅
          parallelPair (augmentationHom k G) 0 ⋙ forget₂ (Rep k G) (ModuleCat k) from
        parallelPairIsoMk (Iso.refl _) (Iso.refl _))
  -- Compose (`forget₂` preserves the finite kernel), transport back along `e`,
  -- and reflect through the faithful exact `forget₂`.
  have : PreservesLimit (parallelPair (augmentationHom k G) 0)
      (tensorLeft B ⋙ forget₂ (Rep k G) (ModuleCat k)) :=
    preservesLimit_of_natIso _ e.symm
  exact preservesLimit_of_reflects_of_preserves (tensorLeft B)
    (forget₂ (Rep k G) (ModuleCat k))

/-- **Negative-shift base lemma** `A₋₁ ≅ A ⊗ I_G` (finite `G`): the first
negative dimension shift `shiftDown B = ker(ν : Ind_G(B) → B)` is `B` tensored
with the augmentation ideal `I_G = augmentationIdeal ℤ G`.

Proof route (blueprint, tex line 665): the compatibility
`indTensorIso_hom_augmentation` writes `ν = normHom B` as
`(indTensorIso B).hom ≫ (B ◁ ε) ≫ (ρ_ B).hom` with the two outer maps
isomorphisms, so `ker ν ≅ ker(B ◁ ε)`. Since the augmentation sequence splits
over `ℤ`, `tensorLeft B` preserves the kernel of `ε`
(`tensorLeft_preservesKernel_augmentationHom`), giving
`ker(B ◁ ε) ≅ B ⊗ ker ε = B ⊗ I_G`.
-- blueprint.tex foundations:dim-shift (Prop.), base lemma (tex line 665) -/
noncomputable def shiftDown_tensorIso (B : Rep ℤ G) :
    shiftDown B ≅ B ⊗ augmentationIdeal ℤ G := by
  refine eqToIso (show kernel (normHom B)
      = kernel ((indTensorIso B).hom ≫ (B ◁ augmentationHom ℤ G) ≫ (ρ_ B).hom) by
        rw [← indTensorIso_hom_augmentation B]) ≪≫ ?_
  exact kernelIsIsoComp (indTensorIso B).hom
      ((B ◁ augmentationHom ℤ G) ≫ (ρ_ B).hom) ≪≫
    kernelCompMono (B ◁ augmentationHom ℤ G) (ρ_ B).hom ≪≫
    (PreservesKernel.iso (tensorLeft B) (augmentationHom ℤ G)).symm

/-- **Tensor identification, negative shift**: `A₋p ≅ A ⊗ I_G^{⊗p}` for `p ≥ 0`
(finite `G`), as a `G`-module isomorphism, where `I_G = augmentationIdeal`.
Proof route (blueprint): from `Ind_G(ℤ) ≅ ℤ[G]` and the sequence
`0 → I_G → ℤ[G] →[ε] ℤ → 0` tensored with `A`, iterated.
-- blueprint.tex foundations:dim-shift (Prop.) -/
noncomputable def shiftDownIter_tensorIso (A : Rep ℤ G) :
    (p : ℕ) → shiftDownIter A p ≅ A ⊗ tensorPow (augmentationIdeal ℤ G) p
  -- `p = 0`: `shiftDownIter A 0 = A` and `tensorPow _ 0 = 𝟙_`, so the right
  -- unitor `A ⊗ 𝟙_ ≅ A` (inverted) gives the iso.
  | 0 => (ρ_ A).symm
  -- `p+1`: `shiftDownIter A (p+1) = shiftDown (shiftDownIter A p)`; apply the
  -- base lemma `shiftDown_tensorIso`, then the IH tensored on the right by
  -- `I_G`, then the associator (with `tensorPow_succ`, defeq).
  | (p + 1) =>
    shiftDown_tensorIso (shiftDownIter A p) ≪≫
      tensorIso (shiftDownIter_tensorIso A p) (Iso.refl (augmentationIdeal ℤ G)) ≪≫
      α_ A (tensorPow (augmentationIdeal ℤ G) p) (augmentationIdeal ℤ G)

/-- **Tensor–hom adjunction / exponential iso**: in the monoidal-closed category
`Rep ℤ G`, `Hom(X ⊗ Y, Z) ≅ Hom(X, Hom(Y, Z))` as `G`-modules, i.e.
`(Rep.ihom (X ⊗ Y)).obj Z ≅ (Rep.ihom X).obj ((Rep.ihom Y).obj Z)`.
This is the standard exponential/associativity iso available in any monoidal
closed category; we reuse Mathlib's `MonoidalClosed.ihomCurryIso` (which yields
`Hom(X ⊗ Y, Z) ≅ Hom(Y, Hom(X, Z))`) and precompose with the braiding
`X ⊗ Y ≅ Y ⊗ X` (via `internalHom`, contravariant in the first argument) to
put the two inner homs in the order needed downstream by the dual clause.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
noncomputable def ihomTensorIso (X Y Z : Rep ℤ G) :
    (Rep.ihom (X ⊗ Y)).obj Z ≅ (Rep.ihom X).obj ((Rep.ihom Y).obj Z) :=
  (MonoidalClosed.internalHom.flip.obj Z).mapIso (β_ X Y).symm.op ≪≫
    MonoidalClosed.ihomCurryIso Y X Z

section IhomElementApply
-- The element-apply helpers below evaluate internal-hom (`Rep.ihom`) elements as
-- `ℤ`-linear maps. Disable the ambient `AddCommGroup.toIntModule` instance so the
-- `Module ℤ` diamond on `(Rep.ihom _).obj _` collapses to the single `ModuleCat`
-- branch and the `A →ₗ[ℤ] X` coercion fires (cf. the diamond reconciled in
-- `ihomIndIso` / the `AugmentationIdealFinFree` section below).
attribute [-instance] AddCommGroup.toIntModule

omit [Finite G] in
/-- **Element-apply for `MonoidalClosed.curry` in `Rep ℤ G`.** Currying a morphism
`g : A ⊗ Y ⟶ X` gives, evaluated on an element `y : Y`, the `ℤ`-linear map
`a ↦ g (a ⊗ₜ y)`. This is `Rep.tensorHomEquiv` (`Rep.homEquiv_def`) read off on
elements; it is the workhorse for the element-level identities below.

The internal-hom value `(MonoidalClosed.curry g).hom y : ↑((ihom A).obj X)` is
viewed as the `ℤ`-linear map `↑A →ₗ[ℤ] ↑X` it definitionally is (`show … from`)
so that function application is available; this is needed because the `ihom`
carrier is not *syntactically* a `LinearMap` type.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
lemma curry_hom_apply {A Y X : Rep ℤ G} (g : A ⊗ Y ⟶ X) (y : Y) (a : A) :
    (show ↑A →ₗ[ℤ] ↑X from (MonoidalClosed.curry g).hom y) a = g.hom (a ⊗ₜ[ℤ] y) := by
  have h : MonoidalClosed.curry g = Rep.tensorHomEquiv A Y X g := by
    rw [← Rep.homEquiv_def]; rfl
  rw [h]; rfl

omit [Finite G] in
/-- **Element-apply for `MonoidalClosed.ihomCurryIso` in `Rep ℤ G`.** The internal
currying iso `Hom(X ⊗ Y, Z) ≅ Hom(Y, Hom(X, Z))` sends a functional `w` to
`b ↦ (a ↦ w (a ⊗ₜ b))`, i.e. on elements
`(ihomCurryIso X Y Z).hom w b a = w (a ⊗ₜ b)`. Everything on the left is the
double currying of `(α ⁻¹ ≫ ev)`, which reduces definitionally to the pairing
`w (a ⊗ₜ b)`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
lemma ihomCurryIso_hom_apply (X Y Z : Rep ℤ G)
    (w : (Rep.ihom (X ⊗ Y)).obj Z) (b : Y) (a : X) :
    (show ↑X →ₗ[ℤ] ↑Z from
      (show ↑Y →ₗ[ℤ] ↑((Rep.ihom X).obj Z) from
        (MonoidalClosed.ihomCurryIso X Y Z).hom.hom w) b) a
      = (show ↑(X ⊗ Y) →ₗ[ℤ] ↑Z from w) (a ⊗ₜ[ℤ] b) :=
  rfl

omit [Finite G] in
/-- **Step B element-apply for `ihomIndIso_normHom_compat`** (blueprint
`foundations:dim-shift`, dual clause). The composite
`g₁ := D(ε-side collapse) ≫ ihomCurryIso.hom`, where the first factor is the
contravariant internal hom applied to `(B ◁ ε) ≫ ρ_B : B ⊗ ℤ[G] ⟶ B`, sends a
character `ψ ∈ D B = Hom_ℤ(B, ℚ/ℤ)` to the map `q ↦ (b ↦ ε(q) • ψ(b))` on
`ℤ[G] = Rep.leftRegular ℤ G`:

  `g₁ ψ q b = augmentationHom(q) • ψ(b)`.

This is exactly Step B of the categorical collapse recorded in
`ihomIndIso_normHom_compat`'s plan (see task `foundations-6-4-4-3-1-2`), obtained
by chaining `ihomCurryIso_hom_apply` (the pairing `w (a ⊗ₜ b)`) with the
precomposition action `pre_app_hom_apply` and the value
`((B ◁ ε) ≫ ρ_B)(b ⊗ₜ q) = ε(q) • b` (`Representation.TensorProduct.rid`). It is
provided as a reusable lemma so the assembly task can `rw`/`simp` with it.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695) -/
lemma ihomCurryIso_precomp_apply (B : Rep ℤ G) (ψ : (Rep.ihom B).obj QZMod)
    (q : Rep.leftRegular ℤ G) (b : B) :
    (show ↑B →ₗ[ℤ] ↑QZMod from
      (show ↑(Rep.leftRegular ℤ G) →ₗ[ℤ] ↑((Rep.ihom B).obj QZMod) from
        ((MonoidalClosed.internalHom.flip.obj QZMod).map
            (((B ◁ augmentationHom ℤ G) ≫ (ρ_ B).hom)).op
          ≫ (MonoidalClosed.ihomCurryIso B (Rep.leftRegular ℤ G) QZMod).hom).hom ψ) q) b
      = (augmentationHom ℤ G).hom q • (show ↑B →ₗ[ℤ] ↑QZMod from ψ) b := by
  -- Steps `ihomCurryIso_hom_apply` (pairing) and `pre_app_hom_apply` (precomposition)
  -- reduce the LHS *definitionally* to `ψ (m (b ⊗ₜ q))` with `m = (B ◁ ε) ≫ ρ_B`;
  -- this `show` performs that collapse.
  change (show ↑B →ₗ[ℤ] ↑QZMod from ψ)
        (((B ◁ augmentationHom ℤ G) ≫ (ρ_ B).hom).hom (b ⊗ₜ[ℤ] q))
      = (augmentationHom ℤ G).hom q • (show ↑B →ₗ[ℤ] ↑QZMod from ψ) b
  -- `m (b ⊗ₜ q) = ε(q) • b` (whisker + right unitor, i.e. `Representation.TensorProduct.rid`);
  -- reduces definitionally to the module action, converted to `zsmul` by `int_smul_eq_zsmul`.
  have hm : ((B ◁ augmentationHom ℤ G) ≫ (ρ_ B).hom).hom (b ⊗ₜ[ℤ] q)
      = (augmentationHom ℤ G).hom q • b :=
    int_smul_eq_zsmul _ ((augmentationHom ℤ G).hom q) b
  rw [hm]
  exact map_zsmul (show ↑B →ₗ[ℤ] ↑QZMod from ψ) ((augmentationHom ℤ G).hom q) b

end IhomElementApply

/-- The **ℤ-linear dual** `Hom_ℤ(-, ℤ)` on `Rep ℤ G`: the internal hom into the
trivial module `ℤ` (`= 𝟙_ (Rep ℤ G)` by `Rep.tensorUnit`). On underlying modules
it is `Hom_ℤ(M, ℤ)` with the induced `G`-action. This is the *correct*
self-dualizing functor for the finite **free** ℤ-modules `ℤ[G]`, `I_G`, `J_G`; the
earlier `Hom_ℤ(-, ℚ/ℤ)` route was mathematically false (a free ℤ-module cannot be
isomorphic to a torsion divisible group — e.g. for `G = ℤ/2`, `Hom_ℤ(I_G, ℚ/ℤ) ≅
ℚ/ℤ` but `J_G ≅ ℤ`).
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
noncomputable abbrev ZDual (M : Rep ℤ G) : Rep ℤ G :=
  (Rep.ihom M).obj (Rep.trivial ℤ G ℤ)


/-- **Prerequisite (a): self-duality of the regular representation**
`Hom_ℤ(ℤ[G], ℤ) ≅ ℤ[G]` as a `G`-module isomorphism (finite `G`), i.e.
`ZDual (Rep.leftRegular ℤ G) ≅ Rep.leftRegular ℤ G`.

Proof route (blueprint, dual clause, tex line 665): `ℤ[G]` is a finite **free**
ℤ-module with basis `{single g 1}_{g ∈ G}`; the regular pairing `⟨single g 1,
single h 1⟩ = [g = h]` identifies `Hom_ℤ(ℤ[G], ℤ)` with the free module on the
dual basis `{single g 1 ↦ (single h 1 ↦ [g = h])}`. The induced `G`-action on the
dual sends the dual basis vector at `g` to the one at `σg`, matching the
left-regular action, so the identification is `G`-equivariant. (Equivalently
`Hom_ℤ(ℤ[G], ℤ) ≅ Map(G, ℤ)` with the coinduced action, and for finite `G` the
coinduced and induced modules coincide, `Map(G, ℤ) ≅ ℤ[G]`.)
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
noncomputable def zdualLeftRegular_iso :
    ZDual (Rep.leftRegular ℤ G) ≅ Rep.leftRegular ℤ G :=
  -- The regular pairing identifies the ℤ-linear dual `Hom_ℤ(ℤ[G], ℤ)` with `ℤ[G]`
  -- via the dual basis `{single g 1}`: a functional `x` is sent to the finitely
  -- supported function `g ↦ x (single g 1)` (finite `G`). We build the iso the
  -- other way (`ℤ[G] ≅ Hom_ℤ(ℤ[G], ℤ)`, `v ↦ (w ↦ ⟨w, v⟩)`) and invert it,
  -- because equivariance is easiest to check on the basis `single a 1` of `ℤ[G]`.
  letI e : (Rep.leftRegular ℤ G).V ≃ₗ[ℤ]
      ((Rep.leftRegular ℤ G).V →ₗ[ℤ] (Rep.trivial ℤ G ℤ).V) :=
    (MonoidAlgebra.coeffLinearEquiv ℤ) ≪≫ₗ
      (Finsupp.linearEquivFunOnFinite ℤ ℤ G) ≪≫ₗ
      (LinearEquiv.piCongrRight (fun _ : G => (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ).symm)) ≪≫ₗ
      (Finsupp.lsum ℤ) ≪≫ₗ (MonoidAlgebra.coeffLinearEquiv ℤ).dualMap
  (Rep.mkIso <| Representation.Equiv.mk e (fun g => by
    -- `e (single a 1) = (w ↦ w a)` and both sides send `single a 1 ↦ (w ↦ w (g a))`.
    refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
    -- unfold `e` on both sides
    have he : ∀ (u x : ↑(Rep.leftRegular ℤ G)),
        e u x = Finsupp.sum x.coeff (fun h c => c * u.coeff h) := by
      intro u x
      simp only [e, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
        MonoidAlgebra.coeffLinearEquiv_apply, Finsupp.lsum_apply,
        LinearEquiv.piCongrRight_apply, LinearMap.ringLmapEquivSelf_symm_apply,
        Finsupp.linearEquivFunOnFinite_apply]
      simp [Finsupp.sum, mul_comm]
    simp only [LinearMap.coe_comp, Function.comp_apply, Representation.linHom_apply,
      Representation.trivial_apply, LinearEquiv.coe_coe]
    simp only [he]
    -- both sides are sums of coefficient products; compare after re-indexing by `g`.
    rw [show ((Rep.leftRegular ℤ G).ρ g⁻¹ w).coeff
          = Finsupp.mapDomain (fun x : G => g⁻¹ * x) w.coeff from rfl,
      Finsupp.sum_mapDomain_index_inj (by exact fun a b => by simp [mul_right_inj])]
    refine Finsupp.sum_congr fun h _ => ?_
    simp [Representation.coeff_ofMulAction])).symm

/-- **Forward pairing of `zdualLeftRegular_iso`** (Step C helper).
The inverse map `ℤ[G] → Hom_ℤ(ℤ[G], ℤ)` of `zdualLeftRegular_iso` is the regular
pairing `v ↦ (w ↦ ⟨w, v⟩ = Σ_h w(h)·v(h))`. The functional value is exposed via
the `id`-coercion into `Module.Dual` so it can be applied to `w`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
lemma zdualLeftRegular_iso_inv_hom_apply (v w : (Rep.leftRegular ℤ G).V) :
    (id (α := Module.Dual ℤ (Rep.leftRegular ℤ G).V)
        (zdualLeftRegular_iso.inv.hom v)) w
      = Finsupp.sum w.coeff (fun h c => c * v.coeff h) := by
  change (((MonoidAlgebra.coeffLinearEquiv ℤ) ≪≫ₗ
          (Finsupp.linearEquivFunOnFinite ℤ ℤ G) ≪≫ₗ
          (LinearEquiv.piCongrRight
            (fun _ : G => (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ).symm)) ≪≫ₗ
          (Finsupp.lsum ℤ) ≪≫ₗ (MonoidAlgebra.coeffLinearEquiv ℤ).dualMap) v) w = _
  simp only [LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    MonoidAlgebra.coeffLinearEquiv_apply, Finsupp.lsum_apply,
    LinearEquiv.piCongrRight_apply, LinearMap.ringLmapEquivSelf_symm_apply,
    Finsupp.linearEquivFunOnFinite_apply]
  simp [Finsupp.sum, mul_comm]

set_option backward.isDefEq.respectTransparency false in
/-- **Element-apply for `zdualLeftRegular_iso`** (Step C helper for `ihomIndIso`).
The forward map `Hom_ℤ(ℤ[G], ℤ) → ℤ[G]` (the dual basis identification) sends a
functional `x` to `Σ_g x(single g 1) · single g 1`; pointwise, its coefficient
at `g` is `x(single g 1)`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
@[simp] lemma zdualLeftRegular_iso_hom_apply
    (x : Module.Dual ℤ (Rep.leftRegular ℤ G).V) (g : G) :
    (zdualLeftRegular_iso.hom.hom x).coeff g = x (MonoidAlgebra.single g 1) := by
  have h1 := zdualLeftRegular_iso_inv_hom_apply (G := G)
      (zdualLeftRegular_iso.hom.hom x) (MonoidAlgebra.single g 1)
  rw [Rep.inv_hom_apply] at h1
  simp only [id_eq] at h1
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)] at h1
  simpa using h1.symm

/-- **Image of the augmentation functional** under `zdualLeftRegular_iso`
(Step C helper). The augmentation functional `ε` (with `ε(single g 1) = 1` for all
`g`) maps to the norm element `Σ_g single g 1 = normElementHom(1)`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
lemma zdualLeftRegular_iso_hom_augmentation :
    zdualLeftRegular_iso.hom.hom ((augmentationHom ℤ G).hom.toLinearMap)
      = ∑ g : G, MonoidAlgebra.single g (1 : ℤ) := by
  ext g
  rw [zdualLeftRegular_iso_hom_apply]
  have hε : (augmentationHom ℤ G).hom.toLinearMap (MonoidAlgebra.single g (1 : ℤ)) = 1 := by
    change (Finsupp.linearCombination ℤ (fun _ : G => (1 : ℤ)))
        ((MonoidAlgebra.coeffLinearEquiv ℤ) (MonoidAlgebra.single g 1)) = 1
    rw [MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
      Finsupp.linearCombination_single]
    simp
  rw [hε]
  simp [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]

/-- **Unit self-duality**: `Hom_ℤ(ℤ, ℤ) ≅ ℤ` as a `G`-module isomorphism,
i.e. `ZDual (Rep.trivial ℤ G ℤ) ≅ Rep.trivial ℤ G ℤ`.

Since `Rep.trivial ℤ G ℤ = 𝟙_ (Rep ℤ G)` (`Rep.tensorUnit`), this is the
monoidal-closed identity `(ihom 𝟙_).obj 𝟙_ ≅ 𝟙_`, packaged in Mathlib as
`MonoidalClosed.unitIsoSelf`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
noncomputable def zdualUnit_iso :
    ZDual (Rep.trivial ℤ G ℤ) ≅ Rep.trivial ℤ G ℤ :=
  MonoidalClosed.unitIsoSelf (Rep.trivial ℤ G ℤ)

/-- **Reflection helper: the contravariant `k`-linear dual keeps a `k`-split short
complex short exact.**

If the underlying `k`-module sequence of a short complex `S` in `Rep k G` admits a
`k`-splitting `sM`, then applying the contravariant `k`-linear dual
`kLinearDualFunctor k G = Hom_k(-, k)` to `S.op` yields a *short exact* sequence.

Proof route (mirrors `tensorRight_shortExact_of_forgetSplitting` in
`CFT/Cyclic/Periodicity.lean`, dualised): reflect short-exactness through the
faithful exact `forget₂ (Rep k G) (ModuleCat k)`; on underlying modules the dual
functor is identified with the `ModuleCat` contravariant internal-hom
`Hom_k(-, forget₂ (trivial))` via `CFT.Foundations.ihomInto_forget₂_natIso`, an
additive functor (`internalHomFlip_additive`), so it maps the (opposite of the)
`k`-splitting `sM.op` to a splitting — hence a short exact sequence. No finiteness
of `G` is needed; kept generic in `k` to avoid the `Module ℤ` diamond.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
theorem zdual_shortExact_of_forgetSplitting {k G : Type u} [CommRing k] [Group G]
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

/-- **Dual of the augmentation short exact sequence, generic coefficients.**
Applying the contravariant `k`-linear dual `Hom_k(-, k)` to the augmentation short
exact sequence `0 → I_G → k[G] →[ε] k → 0` yields a short exact sequence. The
underlying `k`-module sequence splits over `k` via the section `n ↦ single 1 n` of
`ε` (`isSplitEpi_forget_augmentationHom`); `zdual_shortExact_of_forgetSplitting`
then keeps it short exact under the additive contravariant dual. Kept generic in
`k` to avoid the `Module ℤ` diamond at the concrete `k = ℤ`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
theorem zdualAugmentation_shortExact_generic {k : Type} [CommRing k] {G : Type} [Group G] :
    ((ShortComplex.mk (kernel.ι (augmentationHom k G)) (augmentationHom k G)
      (kernel.condition _)).op.map (Rep.kLinearDualFunctor k G)).ShortExact := by
  -- The augmentation short complex `0 → I_G → k[G] →[ε] k → 0` in `Rep k G`.
  have hSaug : (ShortComplex.mk (kernel.ι (augmentationHom k G)) (augmentationHom k G)
      (kernel.condition _)).ShortExact := by
    have hepi : Epi (augmentationHom k G) :=
      (forget₂ (Rep k G) (ModuleCat k)).epi_of_epi_map
        (by have := isSplitEpi_forget_augmentationHom (k := k) (G := G); infer_instance)
    exact
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel (augmentationHom k G))
        mono_f := inferInstance
        epi_g := hepi }
  -- Its underlying `k`-module sequence splits via the section `n ↦ single 1 n` of `ε`.
  have hSaugM := hSaug.map_of_exact (forget₂ (Rep k G) (ModuleCat k))
  have sM : ((ShortComplex.mk (kernel.ι (augmentationHom k G)) (augmentationHom k G)
      (kernel.condition _)).map (forget₂ (Rep k G) (ModuleCat k))).Splitting :=
    ShortComplex.Splitting.ofExactOfSection _ hSaugM.exact
      (ModuleCat.ofHom (MonoidAlgebra.lsingle (R := k) (1 : G)))
      (by
        change ModuleCat.ofHom (MonoidAlgebra.lsingle (R := k) (1 : G)) ≫
          (forget₂ (Rep k G) (ModuleCat k)).map (augmentationHom k G) = 𝟙 _
        rw [Rep.forget₂_moduleCat_map]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro n
        change (augmentationHom k G).hom.toLinearMap (MonoidAlgebra.single (1 : G) n) = n
        simp [augmentationHom, LinearMap.toIntertwiningMap,
          Finsupp.linearCombination_single])
      hSaugM.mono_f
  exact zdual_shortExact_of_forgetSplitting sM

omit [Finite G] in
/-- **Dual of the augmentation short exact sequence** (finite `G`).

Note: the contravariant `ℤ`-linear dual functor `internalHom.flip.obj (trivial ℤ G ℤ)`
is definitionally `Rep.kLinearDualFunctor ℤ G` (see `CFT.Foundations.DualStandardComplex`),
which already carries a `PreservesZeroMorphisms` instance. We phrase the sequence via
that named functor so the single-source-of-truth instance fires (no parallel instance).

Applying the contravariant `ℤ`-linear dual `ZDual = Hom_ℤ(-, ℤ)` to the
augmentation short exact sequence `0 → I_G → ℤ[G] →[ε] ℤ → 0` yields a short
exact sequence `0 → ZDual ℤ → ZDual ℤ[G] → ZDual I_G → 0`.

The two nonzero maps are the dualized augmentation `ZDual(ε)` and the dualized
inclusion `ZDual(ι)` of the augmentation ideal `I_G = augmentationIdeal ℤ G`
into `ℤ[G]`. Exactness holds because the augmentation sequence is a sequence of
finite **free** ℤ-modules split as ℤ-modules (`ℤ` projective, ℤ-section
`n ↦ single 1 n`, cf. `isSplitEpi_forget_augmentationHom`), so the additive
contravariant functor `Hom_ℤ(-, ℤ)` keeps it exact.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
lemma zdualAugmentation_shortExact :
    (ShortComplex.mk
      ((Rep.kLinearDualFunctor ℤ G).map
        (augmentationHom ℤ G).op)
      ((Rep.kLinearDualFunctor ℤ G).map
        (kernel.ι (augmentationHom ℤ G)).op)
      (by
        -- `f ≫ g = F.map ((ι ≫ ε).op) = F.map 0 = 0`; the contravariant ℤ-linear dual
        -- functor is additive, so it preserves the zero morphism.
        rw [← Functor.map_comp, ← op_comp, kernel.condition, op_zero]
        exact Functor.map_zero _ _ _
        )).ShortExact :=
  -- Instantiate the generic-coefficient version at `k = ℤ` (avoids the `Module ℤ`
  -- diamond that arises from elaborating `augmentationHom ℤ G` directly).
  zdualAugmentation_shortExact_generic (k := ℤ) (G := G)

section ZDualNorm

-- Work with the `Rep`-carried `ℤ`-module structure (`.hV2`) rather than the
-- `AddCommGroup.toIntModule` diamond branch, matching the module structure used by
-- the monoidal/internal-hom instances on `Rep ℤ G`.
attribute [-instance] AddCommGroup.toIntModule

omit [Finite G] in
/-- Underlying-map description of `MonoidalClosed.pre f` in `Rep ℤ G`:
precomposition with `f`. For `f : B ⟶ A` and `φ : Hom_ℤ(A, X)`,
`(pre f).app X` sends `φ` to `φ ∘ f`. -/
lemma pre_app_hom_apply {A B X : Rep ℤ G} (f : B ⟶ A)
    (φ : ↑((ihom A).obj X)) :
    ((MonoidalClosed.pre f).app X).hom.toLinearMap φ
      = (((φ : ↑A →ₗ[ℤ] ↑X).comp f.hom.toLinearMap : ↑B →ₗ[ℤ] ↑X) : ↑((Rep.ihom B).obj X)) := by
  refine LinearMap.ext fun b => ?_
  have key := MonoidalClosed.id_tensor_pre_app_comp_ev f X
  have h := congrArg
    (fun m => (Rep.Hom.hom m).toLinearMap (TensorProduct.tmul ℤ b φ)) key
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply,
    Rep.hom_whiskerLeft, Rep.hom_whiskerRight] at h
  -- Evaluate the two evaluation pairings: `ev(a ⊗ ψ) = ψ a`.
  erw [Rep.ihom_ev_app_hom, Rep.ihom_ev_app_hom] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- **Norm identification of the dualized augmentation** (finite `G`).
Under the self-dualities `zdualUnit_iso` (`ZDual ℤ ≅ ℤ`) and
`zdualLeftRegular_iso` (`ZDual ℤ[G] ≅ ℤ[G]`), the dualized augmentation map
`ZDual(ε) : ZDual ℤ → ZDual ℤ[G]` corresponds to the norm map
`N_G = normElementHom ℤ G : ℤ → ℤ[G]`.

Recorded as a commuting square: the dual of the augmentation, conjugated by the
two self-dualities, equals `normElementHom`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
lemma zdualAugmentationHom_eq_normElementHom :
    (zdualUnit_iso (G := G)).inv ≫
        (Rep.kLinearDualFunctor ℤ G).map
          (augmentationHom ℤ G).op ≫
        (zdualLeftRegular_iso (G := G)).hom
      = normElementHom ℤ G := by
  -- Step 1: identify `zdualUnit_iso.inv 1` with the identity functional `ℤ → ℤ`.
  -- `zdualUnit_iso = MonoidalClosed.unitIsoSelf (𝟙_)`, whose inverse is the mate
  -- (`conjugateEquiv`) of the left unitor; via `unit_conjugateEquiv` this is the
  -- coevaluation followed by the internal-hom of the left unitor, i.e.
  -- `MonoidalClosed.curry (λ_ _).hom` (`MonoidalClosed.curry_eq`).
  have e1 : (zdualUnit_iso (G := G)).inv
      = (CategoryTheory.conjugateEquiv (Adjunction.id (C := Rep ℤ G))
          (ihom.adjunction (𝟙_ (Rep ℤ G))) (leftUnitorNatIso (Rep ℤ G)).hom).app
            (Rep.trivial ℤ G ℤ) := by
    simp only [zdualUnit_iso, MonoidalClosed.unitIsoSelf, Iso.symm_inv,
      MonoidalClosed.unitNatIso, Iso.app_hom, conjugateIsoEquiv_apply_hom]
  have hinv_coev : (zdualUnit_iso (G := G)).inv
      = (ihom.coev (𝟙_ (Rep ℤ G))).app (Rep.trivial ℤ G ℤ) ≫
          (ihom (𝟙_ (Rep ℤ G))).map (λ_ (Rep.trivial ℤ G ℤ)).hom := by
    rw [e1, conjugateEquiv_apply_app]
    simp only [ihom.ihom_adjunction_unit, leftUnitorNatIso_hom_app, Adjunction.id_counit,
      NatTrans.id_app, Functor.id_obj]
    change (ihom.coev (𝟙_ (Rep ℤ G))).app (Rep.trivial ℤ G ℤ) ≫
        (ihom (𝟙_ (Rep ℤ G))).map (λ_ (Rep.trivial ℤ G ℤ)).hom ≫
          (ihom (𝟙_ (Rep ℤ G))).map (𝟙 (Rep.trivial ℤ G ℤ)) =
      (ihom.coev (𝟙_ (Rep ℤ G))).app (Rep.trivial ℤ G ℤ) ≫
        (ihom (𝟙_ (Rep ℤ G))).map (λ_ (Rep.trivial ℤ G ℤ)).hom
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  have hcurry : (zdualUnit_iso (G := G)).inv
      = MonoidalClosed.curry (λ_ (Rep.trivial ℤ G ℤ)).hom := by
    rw [hinv_coev, MonoidalClosed.curry_eq]
  -- underlying `ℤ`-linear map of `zdualUnit_iso.inv` at `1` is the identity.
  have hunit : (zdualUnit_iso (G := G)).inv.hom.toLinearMap (1 : ℤ) = LinearMap.id := by
    rw [hcurry, ← MonoidalClosed.homEquiv_apply_eq, Rep.homEquiv_def]
    refine LinearMap.ext fun u => ?_
    simp only [LinearMap.id_coe, id_eq]
    change (Representation.TensorProduct.lid ℤ (Rep.trivial ℤ G ℤ).ρ) (u ⊗ₜ[ℤ] (1 : ℤ)) = u
    rw [Representation.TensorProduct.lid_apply]; simp
  -- Step 2: move the outer self-duality to the right, and rewrite the dual functor.
  rw [← Category.assoc, ← Iso.eq_comp_inv, Rep.kLinearDualFunctor_map, Quiver.Hom.unop_op]
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext_ring
  rw [Rep.hom_comp, Rep.hom_comp]
  simp only [Representation.IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply]
  erw [pre_app_hom_apply]
  rw [hunit]
  -- Both sides are now functionals `ℤ[G] → ℤ`; compare on `w`.
  refine LinearMap.ext fun w => ?_
  -- LHS: `φ0 (ε w)` with `φ0 = id`, i.e. `ε w = Σ w_h`.
  -- RHS: `e (Σ_g single g 1) w = Σ_h w_h`.
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
  -- The RHS is the forward regular pairing `e0` applied to the norm element `Σ_g single g 1`.
  -- Its underlying `ℤ`-linear map is definitionally the `ℤ`-linear equivalence `e0`.
  have hE : ∀ v : (Rep.leftRegular ℤ G).V,
      (zdualLeftRegular_iso (G := G)).inv.hom.toLinearMap v =
      ((MonoidAlgebra.coeffLinearEquiv ℤ) ≪≫ₗ (Finsupp.linearEquivFunOnFinite ℤ ℤ G) ≪≫ₗ
          (LinearEquiv.piCongrRight fun _ : G => (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ).symm) ≪≫ₗ
        (Finsupp.lsum ℤ) ≪≫ₗ (MonoidAlgebra.coeffLinearEquiv ℤ).dualMap :
          (Rep.leftRegular ℤ G).V ≃ₗ[ℤ]
            ((Rep.leftRegular ℤ G).V →ₗ[ℤ] (Rep.trivial ℤ G ℤ).V)) v := fun _ => rfl
  erw [hE]
  -- Unfold both explicit maps and evaluate: both sides are the total coefficient sum of `w`.
  simp only [LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    MonoidAlgebra.coeffLinearEquiv_apply, Finsupp.lsum_apply, LinearEquiv.piCongrRight_apply,
    LinearMap.ringLmapEquivSelf_symm_apply, Finsupp.linearEquivFunOnFinite_apply,
    normElementHom, Rep.hom_ofHom]
  simp [augmentationHom, LinearMap.toIntertwiningMap, Finsupp.linearCombination_apply,
    Finsupp.sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, mul_comm]

/-- **ℤ-linear self-duality, first pairing**: `Hom_ℤ(I_G, ℤ) ≅ J_G` as a
`G`-module isomorphism (finite `G`), where `I_G = augmentationIdeal ℤ G`,
`J_G = normQuotient ℤ G`.
Proof route (blueprint): the ℤ-linear-dual functor `Hom_ℤ(-, ℤ)` is exact on the
finite **free** ℤ-modules of the augmentation sequence
`0 → I_G → ℤ[G] →[ε] ℤ → 0`; using self-duality of `ℤ[G]`
(`Hom_ℤ(ℤ[G], ℤ) ≅ ℤ[G]` via the regular pairing on the free module) it becomes
`0 → ℤ →[N_G] ℤ[G] → J_G → 0`, exchanging `ε` with `N_G`, identifying the
cokernel `J_G` with `Hom_ℤ(I_G, ℤ)`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
noncomputable def zdualAugmentationIdeal_iso :
    ZDual (augmentationIdeal ℤ G) ≅ normQuotient ℤ G :=
  -- `ZDual I_G = S.X₃` is the cokernel of `S.f = ZDual(ε)` (dualized SES,
  -- `zdualAugmentation_shortExact.gIsCokernel`), and under `zdualUnit_iso` /
  -- `zdualLeftRegular_iso` that map is `N_G = normElementHom ℤ G`
  -- (`zdualAugmentationHom_eq_normElementHom`), so its cokernel is
  -- `normQuotient ℤ G = cokernel (normElementHom ℤ G)` via `cokernel.mapIso`.
  IsColimit.coconePointUniqueUpToIso
      (zdualAugmentation_shortExact (G := G)).gIsCokernel
      (cokernelIsCokernel _) ≪≫
    cokernel.mapIso _ (normElementHom ℤ G) (zdualUnit_iso (G := G))
      (zdualLeftRegular_iso (G := G))
      (by
        -- `ZDual(ε) ≫ leftReg.hom = unit.hom ≫ N_G`, from the identification
        -- `unit.inv ≫ ZDual(ε) ≫ leftReg.hom = N_G` via `Iso.inv_comp_eq`.
        exact (Iso.inv_comp_eq _).mp (zdualAugmentationHom_eq_normElementHom (G := G)))

/-- **Dual of the norm short exact sequence** (finite `G`).
Applying the contravariant `ℤ`-linear dual `ZDual = Hom_ℤ(-, ℤ)` to the norm
short exact sequence `0 → ℤ →[N_G] ℤ[G] →[π] J_G → 0` yields a short exact
sequence `0 → ZDual J_G → ZDual ℤ[G] → ZDual ℤ → 0`.

The two nonzero maps are the dualized projection `ZDual(π)` of the norm cokernel
`J_G = normQuotient ℤ G` and the dualized norm map `ZDual(N_G)`. Exactness holds
because the norm sequence is a sequence of finite **free** ℤ-modules split as
ℤ-modules (`ℤ` projective), so the additive contravariant functor `Hom_ℤ(-, ℤ)`
keeps it exact — the same split-exactness argument used for
`zdualAugmentation_shortExact`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
theorem zdualNorm_shortExact_aux :
    ((ShortComplex.mk (normElementHom ℤ G) (cokernel.π (normElementHom ℤ G))
      (cokernel.condition _)).op.map (Rep.kLinearDualFunctor ℤ G)).ShortExact := by
  classical
  set F := forget₂ (Rep.{0} ℤ G) (ModuleCat.{0} ℤ) with hF
  -- The norm short complex `0 → ℤ →[N_G] ℤ[G] →[π] J_G → 0` in `Rep ℤ G`.
  set S := ShortComplex.mk (normElementHom ℤ G) (cokernel.π (normElementHom ℤ G))
      (cokernel.condition _) with hS
  -- Module-level coefficient retraction `r = coeff at 1` of the norm map.
  set r : F.obj (Rep.leftRegular ℤ G) ⟶ F.obj (Rep.trivial ℤ G ℤ) :=
    ModuleCat.ofHom
      ((Finsupp.lapply (1 : G)).comp (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap) with hr
  have hfr : F.map (normElementHom ℤ G) ≫ r = 𝟙 _ := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun c => ?_
    change (Finsupp.lapply (1 : G) : (G →₀ ℤ) →ₗ[ℤ] ℤ)
        ((MonoidAlgebra.coeffLinearEquiv ℤ) ((F.map (normElementHom ℤ G)).hom c)) = c
    have hval : (F.map (normElementHom ℤ G)).hom c
        = (∑ g : G, MonoidAlgebra.single g (c : ℤ) : MonoidAlgebra ℤ G) := by
      simp [F, Rep.forget₂_moduleCat_map, normElementHom,
        LinearMap.intertwiningMap_of_isIntertwiningMap]
    rw [hval]
    simp [Finsupp.single_apply,
      Finset.sum_ite_eq']
  -- `N_G` is a split mono on underlying modules, hence mono in `Rep ℤ G`.
  have hmono : Mono (normElementHom ℤ G) := by
    apply F.mono_of_mono_map (f := normElementHom ℤ G)
    have : IsSplitMono (F.map (normElementHom ℤ G)) := IsSplitMono.mk' ⟨r, hfr⟩
    infer_instance
  -- The norm short complex is short exact (cokernel presentation of `π`).
  have hSnorm : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
      mono_f := hmono
      epi_g := inferInstance }
  -- Its underlying `ℤ`-module sequence splits via the retraction `r` of `N_G`.
  have hSnormM := hSnorm.map_of_exact F
  have sM : (S.map F).Splitting :=
    ShortComplex.Splitting.ofExactOfRetraction _ hSnormM.exact r hfr hSnormM.epi_g
  -- The additive contravariant `ℤ`-linear dual keeps the split sequence exact.
  exact zdual_shortExact_of_forgetSplitting sM

/-- **Dual of the norm short exact sequence** (finite `G`) — stated form. -/
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665)
lemma zdualNorm_shortExact :
    (ShortComplex.mk
      ((Rep.kLinearDualFunctor ℤ G).map
        (cokernel.π (normElementHom ℤ G)).op)
      ((Rep.kLinearDualFunctor ℤ G).map
        (normElementHom ℤ G).op)
      (by
        -- `f ≫ g = F.map ((N_G ≫ π).op) = F.map 0 = 0`; the contravariant ℤ-linear
        -- dual functor is additive (`Rep.kLinearDualFunctor` carries a
        -- `PreservesZeroMorphisms` instance), so it preserves the zero morphism.
        rw [← Functor.map_comp, ← op_comp, cokernel.condition, op_zero]
        exact Functor.map_zero _ _ _
        )).ShortExact :=
  zdualNorm_shortExact_aux (G := G)

set_option backward.isDefEq.respectTransparency false in
/-- **Augmentation identification of the dualized norm map** (finite `G`).
Under the self-dualities `zdualLeftRegular_iso` (`ZDual ℤ[G] ≅ ℤ[G]`) and
`zdualUnit_iso` (`ZDual ℤ ≅ ℤ`), the dualized norm map
`ZDual(N_G) : ZDual ℤ[G] → ZDual ℤ` corresponds to the augmentation map
`ε = augmentationHom ℤ G : ℤ[G] → ℤ`.

Recorded as a commuting square: the dual of the norm map, conjugated by the two
self-dualities, equals `augmentationHom`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
lemma zdualNormElementHom_eq_augmentationHom :
    (zdualLeftRegular_iso (G := G)).inv ≫
        (MonoidalClosed.internalHom.flip.obj (Rep.trivial ℤ G ℤ)).map
          (normElementHom ℤ G).op ≫
        (zdualUnit_iso (G := G)).hom
      = augmentationHom ℤ G := by
  classical
  -- Precomposition description of the dualized norm map (`preApp_apply`): the
  -- underlying map of `ZDual(N_G)` sends a functional `φ` to `φ ∘ N_G`.
  have hpre : ∀ φ : (Rep.leftRegular ℤ G).V →ₗ[ℤ] (Rep.trivial ℤ G ℤ).V,
      ((MonoidalClosed.internalHom.flip.obj (Rep.trivial ℤ G ℤ)).map
            (normElementHom ℤ G).op).hom.toLinearMap φ
        = φ ∘ₗ (normElementHom ℤ G).hom.toLinearMap :=
    fun φ => CFT.Foundations.preApp_apply (normElementHom ℤ G) (Rep.trivial ℤ G ℤ) φ
  -- The unit self-duality is evaluation at `1 ∈ ℤ = 𝟙_`.
  have hunit : ∀ ψ : (Rep.trivial ℤ G ℤ).V →ₗ[ℤ] (Rep.trivial ℤ G ℤ).V,
      (zdualUnit_iso (G := G)).hom.hom.toLinearMap ψ = ψ 1 := by
    intro ψ
    simp only [zdualUnit_iso, MonoidalClosed.unitIsoSelf, MonoidalClosed.unitNatIso]
    rfl
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine LinearMap.ext fun x => ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single a r =>
      have hstep : (Rep.Hom.hom ((zdualLeftRegular_iso (G := G)).inv ≫
            (MonoidalClosed.internalHom.flip.obj (Rep.trivial ℤ G ℤ)).map
                (normElementHom ℤ G).op ≫
            (zdualUnit_iso (G := G)).hom)).toLinearMap (MonoidAlgebra.single a r)
          = ((normElementHom ℤ G).hom.toLinearMap 1).coeff a * r := by
        simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
          LinearMap.comp_apply]
        erw [hunit]
        rw [show ((MonoidalClosed.internalHom.flip.obj (Rep.trivial ℤ G ℤ)).map
                (normElementHom ℤ G).op)
              = (MonoidalClosed.pre (normElementHom ℤ G)).app (Rep.trivial ℤ G ℤ) from rfl]
        erw [preApp_apply]
        rw [LinearMap.comp_apply]
        -- Evaluate the concrete regular self-duality on `single a r`: the functional
        -- `w ↦ ∑_h w_h · (single a r)_h = w a · r`.
        generalize (normElementHom ℤ G).hom.toLinearMap 1 = w
        simp only [zdualLeftRegular_iso, Iso.symm_inv]
        change ((MonoidAlgebra.coeffLinearEquiv ℤ ≪≫ₗ
                Finsupp.linearEquivFunOnFinite ℤ ℤ G ≪≫ₗ
                  LinearEquiv.piCongrRight (fun _ : G =>
                    (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ).symm) ≪≫ₗ
                Finsupp.lsum ℤ ≪≫ₗ (MonoidAlgebra.coeffLinearEquiv ℤ).dualMap)
                (MonoidAlgebra.single a r)) w = w.coeff a * r
        simp only [LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
          MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
          Finsupp.lsum_apply, LinearEquiv.piCongrRight_apply,
          LinearMap.ringLmapEquivSelf_symm_apply, Finsupp.linearEquivFunOnFinite_apply]
        simp [Finsupp.sum, Finsupp.single_apply, Finset.sum_ite_eq, mul_comm]
        tauto
      rw [hstep,
        show (normElementHom ℤ G).hom.toLinearMap 1
          = ∑ g : G, MonoidAlgebra.single g (1:ℤ) from rfl]
      rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      rw [Finset.sum_ite_eq' Finset.univ a (fun _ => (1:ℤ))]
      simp only [Finset.mem_univ, ite_true, one_mul]
      -- RHS: augmentation of `single a r` is `r`.
      simp [augmentationHom, LinearMap.toIntertwiningMap,
        Finsupp.linearCombination_single]

/-- **ℤ-linear self-duality, second pairing**: `Hom_ℤ(J_G, ℤ) ≅ I_G` as a
`G`-module isomorphism (finite `G`), where `I_G = augmentationIdeal ℤ G` and
`J_G = normQuotient ℤ G`.
Proof route (blueprint): apply the ℤ-linear-dual functor `Hom_ℤ(-, ℤ)` (exact on
the finite free ℤ-modules) to the defining sequence
`0 → ℤ →[N_G] ℤ[G] → J_G → 0`; using self-duality `Hom_ℤ(ℤ[G], ℤ) ≅ ℤ[G]`
it becomes `0 → I_G → ℤ[G] →[ε] ℤ → 0`, exchanging `N_G` with `ε`, identifying
the kernel `I_G = ker ε` with `Hom_ℤ(J_G, ℤ)`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
noncomputable def zdualNormQuotient_iso :
    ZDual (normQuotient ℤ G) ≅ augmentationIdeal ℤ G :=
  -- `ZDual J_G = S.X₁` is the kernel of `S.g = ZDual(N_G)` (dualized norm SES,
  -- `zdualNorm_shortExact.fIsKernel`), and under `zdualLeftRegular_iso` /
  -- `zdualUnit_iso` that map is `ε = augmentationHom ℤ G`
  -- (`zdualNormElementHom_eq_augmentationHom`), so its kernel is
  -- `augmentationIdeal ℤ G = kernel (augmentationHom ℤ G)` via `kernel.mapIso`.
  IsLimit.conePointUniqueUpToIso
      (zdualNorm_shortExact (G := G)).fIsKernel
      (kernelIsKernel _) ≪≫
    kernel.mapIso _ (augmentationHom ℤ G) (zdualLeftRegular_iso (G := G))
      (zdualUnit_iso (G := G))
      (by
        -- `ZDual(N_G) ≫ unit.hom = leftReg.hom ≫ ε`, from the identification
        -- `leftReg.inv ≫ ZDual(N_G) ≫ unit.hom = ε` via `Iso.inv_comp_eq`.
        exact (Iso.inv_comp_eq _).mp (zdualNormElementHom_eq_augmentationHom (G := G)))

end ZDualNorm

/-- **General dualizability of a finite free `G`-module.**
For `N M : Rep k G` (any `CommRing k`) with `N` **finite free** as a `k`-module,
the canonical dualizability map is an isomorphism `M ⊗ Hom_k(N, k) ≅ Hom_k(N, M)`,
i.e. `M ⊗ (Rep.ihom N).obj (Rep.trivial k G k) ≅ (Rep.ihom N).obj M`.

On underlying `k`-modules this is the classical `dualTensorHomEquiv`
`Hom_k(N, k) ⊗ M ≅ Hom_k(N, M)` (valid because `N` is finite free), precomposed
with the braiding `M ⊗ Hom_k(N, k) ≅ Hom_k(N, k) ⊗ M`. The underlying map sends
`m ⊗ φ` to `n ↦ φ(n) • m`; `G`-equivariance holds because the diagonal action on
the tensor and the conjugation action on `Hom_k(N, M)` both twist by `M.ρ g` on
the value and by `N.ρ g⁻¹` on the argument, which match.

This is the reusable finite-free dualizability lemma consumed (at `k = ℤ`) by
`tensorZDualAugmentationIdeal_iso` and `tensorZDualNormQuotient_iso`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
noncomputable def zdualTensorIhom_iso {k : Type} [CommRing k]
    {G : Type} [Group G] (M N : Rep k G)
    [Module.Free k N.V] [Module.Finite k N.V] :
    (Rep.ihom N).obj (Rep.trivial k G k) ⊗ M ≅ (Rep.ihom N).obj M :=
  Rep.mkIso <| Representation.Equiv.mk (dualTensorHomEquiv k N.V M.V)
    (fun g => by
      simp only [dualTensorHomEquiv, 
        Representation.tprod_apply]
      exact Representation.dualTensorHom_comm N.ρ M.ρ g)

/-- **General dualizability of a finite free `G`-module** (`M`-first form).
Braiding the `Hom_k(N, k)`-first identification `zdualTensorIhom_iso` gives
`M ⊗ Hom_k(N, k) ≅ Hom_k(N, M)`, i.e. `M ⊗ ZDual N ≅ (Rep.ihom N).obj M` at
`k = ℤ`.  This is the reusable finite-free dualizability lemma consumed (at
`k = ℤ`) by `tensorZDualAugmentationIdeal_iso` and `tensorZDualNormQuotient_iso`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
noncomputable def tensorIhomTrivialFiniteFree_iso {k : Type} [CommRing k]
    {G : Type} [Group G] (M N : Rep k G)
    [Module.Free k N.V] [Module.Finite k N.V] :
    M ⊗ (Rep.ihom N).obj (Rep.trivial k G k) ≅ (Rep.ihom N).obj M :=
  β_ M ((Rep.ihom N).obj (Rep.trivial k G k)) ≪≫ zdualTensorIhom_iso M N

/-- **Underlying linear map of `zdualTensorIhom_iso`** (Step C helper for
`ihomIndIso`). The forward map is the classical `dualTensorHom`
(`φ ⊗ m ↦ (n ↦ φ(n) • m)`).
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
lemma zdualTensorIhom_iso_hom_hom_toLinearMap {k : Type} [CommRing k]
    {G : Type} [Group G] (M N : Rep k G)
    [Module.Free k N.V] [Module.Finite k N.V] :
    (zdualTensorIhom_iso M N).hom.hom.toLinearMap = dualTensorHom k N.V M.V :=
  dualTensorHomEquivOfBasis_toLinearMap (Module.Free.chooseBasis k N.V)

set_option backward.isDefEq.respectTransparency false in
/-- **Underlying linear map of `tensorIhomTrivialFiniteFree_iso`** (Step C helper
for `ihomIndIso`). Braiding `zdualTensorIhom_iso`, the forward map sends
`m ⊗ φ ↦ (n ↦ φ(n) • m)`, i.e. it is `dualTensorHom` precomposed with the
tensor braiding `M ⊗ Hom_k(N,k) ≅ Hom_k(N,k) ⊗ M`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
lemma tensorIhomTrivialFiniteFree_iso_hom_hom_toLinearMap {k : Type} [CommRing k]
    {G : Type} [Group G] (M N : Rep k G)
    [Module.Free k N.V] [Module.Finite k N.V] :
    (tensorIhomTrivialFiniteFree_iso M N).hom.hom.toLinearMap
      = (dualTensorHom k N.V M.V) ∘ₗ
        (TensorProduct.comm k M.V ((Rep.ihom N).obj (Rep.trivial k G k)).V).toLinearMap := by
  rw [tensorIhomTrivialFiniteFree_iso, Iso.trans_hom, Rep.hom_comp,
    Representation.IntertwiningMap.comp_toLinearMap, zdualTensorIhom_iso_hom_hom_toLinearMap,
    Rep.hom_braiding, Representation.TensorProduct.toLinearMap_comm]

section AugmentationIdealFinFree

-- Inside this section we disable the ambient `AddCommGroup.toIntModule` instance so
-- that `Module ℤ (augmentationIdeal ℤ G).V` resolves to the `ℤ`-module structure
-- carried by the `Rep` object (`.hV2`). That is the structure to which every
-- downstream `Module.Free`/`Module.Finite` hypothesis of `tensorIhomTrivialFiniteFree_iso`
-- refers, so these instances must be stated for it rather than for the
-- (defeq-but-not-syntactically-equal) `AddCommGroup.toIntModule` diamond branch.
attribute [-instance] AddCommGroup.toIntModule

/-- The underlying `ℤ`-linear inclusion `I_G ↪ ℤ[G]` of the augmentation ideal:
the underlying linear map of the categorical kernel inclusion `kernel.ι`. -/
noncomputable def augmentationIdealIncl :
    (augmentationIdeal ℤ G).V →ₗ[ℤ] (Rep.leftRegular ℤ G).V :=
  (kernel.ι (augmentationHom ℤ G)).hom.toLinearMap

omit [Finite G] in
/-- The inclusion `I_G ↪ ℤ[G]` is injective (`kernel.ι` is a monomorphism, and a
monomorphism of `G`-modules is an injective underlying map). -/
lemma augmentationIdealIncl_injective :
    Function.Injective (augmentationIdealIncl (G := G)) :=
  (Rep.mono_iff_injective (kernel.ι (augmentationHom ℤ G))).1 inferInstance

/-- `I_G = augmentationIdeal ℤ G` has a finite underlying `ℤ`-module: it embeds
into the finitely generated (hence Noetherian) free module `ℤ[G]`. -/
instance instFiniteAugmentationIdealV : Module.Finite ℤ (augmentationIdeal ℤ G).V :=
  Module.Finite.of_injective augmentationIdealIncl augmentationIdealIncl_injective

/-- `I_G` is torsion-free: it embeds `ℤ`-linearly into the torsion-free module
`ℤ[G]`. -/
instance instTorsionFreeAugmentationIdealV :
    Module.IsTorsionFree ℤ (augmentationIdeal ℤ G).V :=
  Function.Injective.moduleIsTorsionFree augmentationIdealIncl
    augmentationIdealIncl_injective (fun r m => augmentationIdealIncl.map_smul r m)

/-- `I_G = augmentationIdeal ℤ G` has a free underlying `ℤ`-module: a finite,
torsion-free module over the PID `ℤ` (a submodule of the free module `ℤ[G]`). -/
instance instFreeAugmentationIdealV : Module.Free ℤ (augmentationIdeal ℤ G).V :=
  Module.free_of_finite_type_torsion_free'

end AugmentationIdealFinFree

/-- **Prerequisite (b): dualizability of the finite free module `I_G`**
`M ⊗ Hom_ℤ(I_G, ℤ) ≅ Hom_ℤ(I_G, M)` for every `G`-module `M`
(`I_G = augmentationIdeal ℤ G`), natural in `M`.

Since `I_G` is a finite free ℤ-module (rank `|G|-1`) it is a dualizable object of
the monoidal-closed category `Rep ℤ G`, so the canonical map
`M ⊗ ZDual I_G → (Rep.ihom I_G).obj M` is an isomorphism. This is what lets the
dual clause move the dualizing module `ℚ/ℤ` across the tensor in
`shiftUpIter_ihom_iso` (foundations-6-4-4-3). This is a direct instance of the
reusable finite-free dualizability engine
`tensorIhomTrivialFiniteFree_iso M (augmentationIdeal ℤ G)` (which already braids
and identifies `ZDual N = (Rep.ihom N).obj (Rep.trivial ℤ G ℤ)`); it applies since
`I_G` is a finite free ℤ-module (the instances proved just above).
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
noncomputable def tensorZDualAugmentationIdeal_iso (M : Rep ℤ G) :
    M ⊗ ZDual (augmentationIdeal ℤ G) ≅ (Rep.ihom (augmentationIdeal ℤ G)).obj M :=
  tensorIhomTrivialFiniteFree_iso M (augmentationIdeal ℤ G)

section NormQuotientFiniteFree

/-
`J_G = normQuotient ℤ G` is a finite free ℤ-module (rank `|G|-1`). We record this
as typeclass instances on the underlying module `(normQuotient ℤ G).V`.

ℤ-module diamond: `(normQuotient ℤ G).V` carries two `Module ℤ` instances, the
`Rep`-structure field `Rep.hV2` (the `ModuleCat`-carried one that
`tensorIhomTrivialFiniteFree_iso` consumes) and the generic
`AddCommGroup.toIntModule`. Default synthesis prefers `toIntModule`, so we boost
`Rep.hV2` locally while *stating and proving* these instances, which forces both
the instance heads and all intermediate linear maps onto the `hV2` structure.
The resulting instances are registered over `hV2`, exactly what the finite-free
dualizability engine needs. -/
attribute [local instance 100000] Rep.hV2

/-- **`J_G` is a finite ℤ-module.** `J_G = normQuotient ℤ G = coker(N_G)` is a
quotient of the free finite ℤ-module `ℤ[G] = Rep.leftRegular ℤ G`, hence finite.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
noncomputable instance normQuotientV_finite :
    Module.Finite ℤ (normQuotient ℤ G).V :=
  Module.Finite.of_surjective (cokernel.π (normElementHom ℤ G)).hom.toLinearMap
    ((Rep.epi_iff_surjective (cokernel.π (normElementHom ℤ G))).mp inferInstance)

set_option backward.isDefEq.respectTransparency false in
/-- **`J_G` is a free ℤ-module.** The norm element `N_G = ∑_g single g 1` is a
*unimodular* vector of `ℤ[G]` (its coefficient at `1` is `1`), so the coefficient
functional `r = coeff at 1` is a retraction `r ∘ N_G = id`. Hence the
projection `P = id - N_G ∘ r` on `ℤ[G]` has `ker P = range N_G`, giving an
injective ℤ-linear section `s : ℤ[G]/range N_G → ℤ[G]`. Thus
`J_G ≅ ℤ[G]/range N_G` (via `PreservesCokernel.iso` of the forgetful functor and
`ModuleCat.cokernelIsoRangeQuotient`) is finite and torsion-free, hence free over
the PID ℤ.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
noncomputable instance normQuotientV_free : Module.Free ℤ (normQuotient ℤ G).V := by
  classical
  set F := forget₂ (Rep.{0} ℤ G) (ModuleCat.{0} ℤ) with hF
  -- underlying norm map `NZ : ℤ → ℤ[G]` and coefficient retraction `r : ℤ[G] → ℤ`
  set NZ : ↑(F.obj (Rep.trivial ℤ G ℤ)) →ₗ[ℤ] (↑(F.obj (Rep.leftRegular ℤ G))) :=
    (F.map (normElementHom ℤ G)).hom with hNZ
  set r : (↑(F.obj (Rep.leftRegular ℤ G))) →ₗ[ℤ] ℤ :=
    (Finsupp.lapply (1 : G)).comp (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap with hr
  have hrNZ : ∀ c, r (NZ c) = c := by
    intro c
    have hval : NZ c = (∑ g : G, MonoidAlgebra.single g (c : ℤ) : MonoidAlgebra ℤ G) := by
      simp [hNZ, F, Rep.forget₂_moduleCat_map, normElementHom,
        LinearMap.intertwiningMap_of_isIntertwiningMap]
    rw [hr, hval]
    simp [Finsupp.single_apply,
      Finset.sum_ite_eq', MonoidAlgebra.coeffLinearEquiv, MonoidAlgebra.coeffAddEquiv,
      MonoidAlgebra.coeffEquiv, MonoidAlgebra.coeff_single]
  -- projection `P = id - NZ ∘ r`; its kernel is exactly `range NZ`
  set P : (↑(F.obj (Rep.leftRegular ℤ G))) →ₗ[ℤ] (↑(F.obj (Rep.leftRegular ℤ G))) :=
    LinearMap.id - NZ ∘ₗ r with hP
  set S : Submodule ℤ (↑(F.obj (Rep.leftRegular ℤ G))) := LinearMap.range NZ with hS
  have hSkerP : S = LinearMap.ker P := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker]
      -- `show` installs a spelling we control; `P` is let-bound so this is defeq.
      change NZ c - NZ (r (NZ c)) = 0
      rw [hrNZ, sub_self]
    · intro x hx
      rw [LinearMap.mem_ker, hP, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.comp_apply, sub_eq_zero] at hx
      exact ⟨r x, hx.symm⟩
  -- injective section `s : (ℤ[G]/S) → ℤ[G]`
  set s := S.liftQ P hSkerP.le with hs
  have hs_inj : Function.Injective s :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' S P hSkerP)
  -- the explicit quotient is finite and torsion-free, hence free over the PID ℤ
  have hbF : Module.Finite ℤ ↑(F.obj (Rep.leftRegular ℤ G)) :=
    inferInstanceAs (Module.Finite ℤ ↑(Rep.leftRegular ℤ G))
  have hbTF : Module.IsTorsionFree ℤ ↑(F.obj (Rep.leftRegular ℤ G)) :=
    inferInstanceAs (Module.IsTorsionFree ℤ ↑(Rep.leftRegular ℤ G))
  have hfinQ : Module.Finite ℤ ((↑(F.obj (Rep.leftRegular ℤ G))) ⧸ S) :=
    Module.Finite.of_surjective S.mkQ S.mkQ_surjective
  have htfQ : Module.IsTorsionFree ℤ ((↑(F.obj (Rep.leftRegular ℤ G))) ⧸ S) :=
    hs_inj.moduleIsTorsionFree s (fun r x => by simp)
  have hfreeQ : Module.Free ℤ ((↑(F.obj (Rep.leftRegular ℤ G))) ⧸ S) := inferInstance
  -- transport freeness back along the carrier equivalence `J_G ≅ ℤ[G]/S`
  let e_cat := (PreservesCokernel.iso F (normElementHom ℤ G)) ≪≫
    ModuleCat.cokernelIsoRangeQuotient (F.map (normElementHom ℤ G))
  have hSeq : (F.map (normElementHom ℤ G)).hom.range = S := rfl
  let e : ↑(normQuotient ℤ G) ≃ₗ[ℤ] ((↑(F.obj (Rep.leftRegular ℤ G))) ⧸ S) :=
    e_cat.toLinearEquiv ≪≫ₗ Submodule.quotEquivOfEq _ S hSeq
  exact Module.Free.of_equiv e.symm

end NormQuotientFiniteFree

/-- **Prerequisite (b): dualizability of the finite free module `J_G`**
`M ⊗ Hom_ℤ(J_G, ℤ) ≅ Hom_ℤ(J_G, M)` for every `G`-module `M`
(`J_G = normQuotient ℤ G`), natural in `M`.

Since `J_G` is a finite free ℤ-module (rank `|G|-1`) it is a dualizable object of
`Rep ℤ G`, so the canonical map `M ⊗ ZDual J_G → (Rep.ihom J_G).obj M` is an
isomorphism.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 665) -/
noncomputable def tensorZDualNormQuotient_iso (M : Rep ℤ G) :
    M ⊗ ZDual (normQuotient ℤ G) ≅ (Rep.ihom (normQuotient ℤ G)).obj M :=
  tensorIhomTrivialFiniteFree_iso M (normQuotient ℤ G)

/-- **Hom–Ind stability (finite `G`)**: the load-bearing bridge for the dual
clause of `foundations:dim-shift`. As `G`-modules,
`Hom(Ind_G B, ℚ/ℤ) ≅ Ind_G(Hom(B, ℚ/ℤ))`, i.e.
`(Rep.ihom (ind B)).obj QZMod ≅ ind ((Rep.ihom B).obj QZMod)`.

Construction route (avoids the mathematically false `ℚ/ℤ` self-duality
pairings, cf. foundations-6-4-4-3-4): using `indTensorIso B : ind B ≅ B ⊗ ℤ[G]`
contravariantly through `Rep.ihom`, the exponential iso `ihomTensorIso`, the
finite-free dualizability of `ℤ[G]` (`tensorIhomTrivialFiniteFree_iso` +
`zdualLeftRegular_iso`, giving `Hom(ℤ[G], ℚ/ℤ) ≅ ℚ/ℤ ⊗ ℤ[G]`), the projection
formula `Hom(B, Z ⊗ ℤ[G]) ≅ Hom(B, Z) ⊗ ℤ[G]` for the finite-free `ℤ[G]`, and
finally `indTensorIso ((Rep.ihom B).obj QZMod)` backwards.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695;
-- cf. foundations:ind-tensor-finite) -/
noncomputable def ihomIndIso (B : Rep ℤ G) :
    (Rep.ihom (ind B)).obj QZMod ≅ ind ((Rep.ihom B).obj QZMod) := by
  classical
  -- `L = ℤ[G]` is a finite free ℤ-module, so `tensorIhomTrivialFiniteFree_iso`
  -- applies to it. Reconcile the ModuleCat ℤ-module structure on `L.V` with the
  -- standard `G →₀ ℤ` structure (they agree definitionally).
  haveI hfree : Module.Free ℤ (Rep.leftRegular ℤ G).V :=
    inferInstanceAs (Module.Free ℤ (MonoidAlgebra ℤ G))
  haveI hfin : Module.Finite ℤ (Rep.leftRegular ℤ G).V :=
    inferInstanceAs (Module.Finite ℤ (MonoidAlgebra ℤ G))
  refine
    -- `Hom(Ind_G B, D) ≅ Hom(B ⊗ ℤ[G], D)` (contravariant `ihom(-,D)` on `indTensorIso`)
    ((MonoidalClosed.internalHom.flip.obj QZMod).mapIso (indTensorIso B).op).symm ≪≫
    -- `≅ Hom(ℤ[G] ⊗ B, D)` (braiding, contravariantly)
    (MonoidalClosed.internalHom.flip.obj QZMod).mapIso
        (β_ (Rep.leftRegular ℤ G) B).op ≪≫
    -- `≅ Hom(ℤ[G], Hom(B, D))` (exponential iso)
    ihomTensorIso (Rep.leftRegular ℤ G) B QZMod ≪≫
    -- `≅ Hom(B, D) ⊗ ZDual ℤ[G]` (finite-free dualizability of `ℤ[G]`)
    (tensorIhomTrivialFiniteFree_iso ((Rep.ihom B).obj QZMod)
        (Rep.leftRegular ℤ G)).symm ≪≫
    -- `≅ Hom(B, D) ⊗ ℤ[G]` (self-duality `ZDual ℤ[G] ≅ ℤ[G]`)
    whiskerLeftIso ((Rep.ihom B).obj QZMod) zdualLeftRegular_iso ≪≫
    -- `≅ Ind_G(Hom(B, D))`
    (indTensorIso ((Rep.ihom B).obj QZMod)).symm

section IhomIndIsoNormHom
-- Disable the ambient `AddCommGroup.toIntModule` instance while assembling
-- `ihomIndIso_normHom_compat`, so the `Module ℤ` diamond on the `Rep.ihom`
-- carriers collapses and the element-apply helpers (`ihomCurryIso_precomp_apply`,
-- etc.) fire (same reconciliation as the `IhomElementApply` section).
attribute [-instance] AddCommGroup.toIntModule

set_option backward.isDefEq.respectTransparency false in
/-- **Compatibility of `ihomIndIso` with the norm map** (blueprint
`foundations:dim-shift`, dual clause). Under the stability iso `ihomIndIso B`,
the dual of the norm map `ν = normHom B : ind B ⟶ B` corresponds to the
constant-inclusion `shiftUpHom (D B) : D B ⟶ ind (D B)`, where
`D X = (Rep.ihom X).obj QZMod`. Concretely, applying the contravariant internal
hom into `ℚ/ℤ` to `ν` and postcomposing with the stability iso gives exactly the
inclusion of constants:

  `D(ν) ≫ (ihomIndIso B).hom = shiftUpHom (D B)`.

This is the dual analogue of `shiftUpHom_indTensorIso_compat` /
`indTensorIso_hom_augmentation`, and is what lets the cokernel identification in
the dual base lemma (foundations-6-4-4-3-2) go through: `coker(D ν)` is then
identified with `coker(shiftUpHom (D B)) = shiftUp (D B)`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695) -/
lemma ihomIndIso_normHom_compat (B : Rep ℤ G) :
    (MonoidalClosed.internalHom.flip.obj QZMod).map (normHom B).op ≫ (ihomIndIso B).hom
      = shiftUpHom ((Rep.ihom B).obj QZMod) := by
  classical
  have hfree : Module.Free ℤ (Rep.leftRegular ℤ G).V :=
    inferInstanceAs (Module.Free ℤ (MonoidAlgebra ℤ G))
  have hfin : Module.Finite ℤ (Rep.leftRegular ℤ G).V :=
    inferInstanceAs (Module.Finite ℤ (MonoidAlgebra ℤ G))
  -- STEP A. Unfold `ihomIndIso` and collapse the functorial (contravariant `F`)
  -- prefix `D(ν) ≫ i1 ≫ i2 ≫ i3(inner braiding)` into `g1`, using
  -- `Functor.map_comp`, op-reversal, braiding cancellation, and
  -- `indTensorIso_hom_augmentation`.
  simp only [ihomIndIso, ihomTensorIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.mapIso_inv, whiskerLeftIso_hom, Iso.op_hom, Iso.op_inv]
  -- Re-elaborate the unfolded goal so every intermediate object is spelled with the
  -- contravariant `internalHom` functor `F` (defeq to `Rep.ihom` but not syntactically
  -- equal); this repairs the `CategoryStruct.comp` middle-type args so the
  -- `Functor.map_comp` / `op_comp` collapse below can fire.
  change (MonoidalClosed.internalHom.flip.obj QZMod).map (normHom B).op
        ≫ (MonoidalClosed.internalHom.flip.obj QZMod).map (indTensorIso B).inv.op
        ≫ (MonoidalClosed.internalHom.flip.obj QZMod).map (β_ (Rep.leftRegular ℤ G) B).hom.op
        ≫ ((MonoidalClosed.internalHom.flip.obj QZMod).map (β_ (Rep.leftRegular ℤ G) B).inv.op
            ≫ (MonoidalClosed.ihomCurryIso B (Rep.leftRegular ℤ G) QZMod).hom)
        ≫ (tensorIhomTrivialFiniteFree_iso ((Rep.ihom B).obj QZMod) (Rep.leftRegular ℤ G)).inv
        ≫ ((Rep.ihom B).obj QZMod ◁ zdualLeftRegular_iso.hom)
        ≫ (indTensorIso ((Rep.ihom B).obj QZMod)).inv
      = shiftUpHom ((Rep.ihom B).obj QZMod)
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    ← op_comp, ← op_comp, ← op_comp, Iso.inv_hom_id_assoc,
    ← indTensorIso_hom_augmentation B, Iso.inv_hom_id_assoc, ← Category.assoc]
  -- Now the goal is `g1 ≫ i4 ≫ i5 ≫ i6 = shiftUpHom (D B)` with
  --   `g1 = F.map (((B ◁ ε) ≫ ρ_B).op) ≫ ihomCurryIso.hom`,
  --   `i4 = (tensorIhomTrivialFiniteFree_iso (D B) ℤ[G]).inv`,
  --   `i5 = D B ◁ zdualLeftRegular_iso.hom`, `i6 = (indTensorIso (D B)).inv`.
  -- STEP C prep: `shiftUpHom (D B)` as `((ρ⁻¹ ≫ (D B ◁ N_G)) ≫ i6)`.
  have hshift : shiftUpHom ((Rep.ihom B).obj QZMod)
      = ((ρ_ ((Rep.ihom B).obj QZMod)).symm.hom
            ≫ ((Rep.ihom B).obj QZMod ◁ normElementHom ℤ G))
          ≫ (indTensorIso ((Rep.ihom B).obj QZMod)).inv := by
    have h := shiftUpHom_indTensorIso_compat ((Rep.ihom B).obj QZMod)
    rw [curriedTensor_obj_map] at h
    exact (Iso.eq_comp_inv (indTensorIso ((Rep.ihom B).obj QZMod))).2 h
  rw [hshift, ← Category.assoc, ← Category.assoc]
  -- Cancel the shared final iso `i6 = (indTensorIso (D B)).inv`, leaving the
  -- pure-tensor tail identity `g1 ≫ i4 ≫ i5 = ρ⁻¹ ≫ (D B ◁ N_G)` (Step C).
  congr 1
  -- STEP C — the element-level tensor tail (task foundations-6-4-4-3-1-2-3-1).
  -- Assembled from the Step B helper `ihomCurryIso_precomp_apply`, the forward
  -- finite-free dualizability `tensorIhomTrivialFiniteFree_iso_hom_hom_toLinearMap`,
  -- and `zdualLeftRegular_iso_hom_augmentation`.  The
  -- `internalHom` / `ihom` / `Rep.ihom` triple defeq-diamond:
  -- the composite `g1 ≫ i4 ≫ i5` fixes the internal-hom junctions to the
  -- `internalHom`/`ihom` spelling coming from `g1`/`ihomCurryIso`, while `i4`
  -- (`tensorIhomTrivialFiniteFree_iso`) is spelled with `Rep.ihom`; these agree
  -- by defeq but not at the `instances` transparency `rw` uses, so every
  -- element-apply rewrite through the junction fails.  We therefore cross the
  -- junction only with `congrArg`/`Rep.inv_hom_apply` and default-transparency
  -- `show`s, never with a `rw` whose motive descends into it.
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine LinearMap.ext fun ψ => ?_
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply,
    Representation.IntertwiningMap.coe_toLinearMap]
  set εZ : Module.Dual ℤ (Rep.leftRegular ℤ G).V := (augmentationHom ℤ G).hom.toLinearMap with hεZ
  -- STEP C.1: the forward `i4`-image of `ψ ⊗ εZ` equals `g1 ψ`, hence `i4.inv (g1 ψ) = ψ ⊗ εZ`.
  have hi4hom : (Rep.Hom.hom
        (tensorIhomTrivialFiniteFree_iso (B.ihom.obj QZMod) (Rep.leftRegular ℤ G)).hom)
        (ψ ⊗ₜ[ℤ] εZ)
      = (Rep.Hom.hom (MonoidalClosed.ihomCurryIso B (Rep.leftRegular ℤ G) QZMod).hom)
          ((Rep.Hom.hom ((MonoidalClosed.internalHom.flip.obj QZMod).map
              (B ◁ augmentationHom ℤ G ≫ (ρ_ B).hom).op)) ψ) := by
    refine LinearMap.ext fun q => LinearMap.ext fun b => ?_
    -- LHS via the forward finite-free dualizability linear map `dualTensorHom ∘ comm`.
    rw [show (Rep.Hom.hom
          (tensorIhomTrivialFiniteFree_iso (B.ihom.obj QZMod) (Rep.leftRegular ℤ G)).hom)
          (ψ ⊗ₜ[ℤ] εZ)
        = (tensorIhomTrivialFiniteFree_iso (B.ihom.obj QZMod)
            (Rep.leftRegular ℤ G)).hom.hom.toLinearMap (ψ ⊗ₜ[ℤ] εZ) from rfl,
      tensorIhomTrivialFiniteFree_iso_hom_hom_toLinearMap]
    simp only [hεZ]
    -- RHS is `g1 ψ q b = ε(q) • ψ b` (Step B helper); defeq handles the internalHom/ihom junction.
    exact (ihomCurryIso_precomp_apply B ψ q b).symm
  -- STEP C.2: `i4.inv (g1 ψ) = ψ ⊗ εZ`, proved off-junction via `congrArg`/`inv_hom_apply`.
  have key : (Rep.Hom.hom
        (tensorIhomTrivialFiniteFree_iso (B.ihom.obj QZMod) (Rep.leftRegular ℤ G)).inv)
        ((Rep.Hom.hom (MonoidalClosed.ihomCurryIso B (Rep.leftRegular ℤ G) QZMod).hom)
          ((Rep.Hom.hom ((MonoidalClosed.internalHom.flip.obj QZMod).map
              (B ◁ augmentationHom ℤ G ≫ (ρ_ B).hom).op)) ψ))
      = ψ ⊗ₜ[ℤ] εZ := by
    refine (congrArg (fun x => (Rep.Hom.hom
      (tensorIhomTrivialFiniteFree_iso (B.ihom.obj QZMod) (Rep.leftRegular ℤ G)).inv) x)
      hi4hom.symm).trans ?_
    rw [Rep.inv_hom_apply]
  -- Apply `i5` to `key` via `congrArg` (avoids the junction-motive `rw` failure).
  refine (congrArg (fun x => (Rep.Hom.hom
    (B.ihom.obj QZMod ◁ zdualLeftRegular_iso.hom)) x) key).trans ?_
  -- Ascribe `ψ ⊗ εZ` to the `Rep.ihom` tensor spelling so the whiskering lemmas fire.
  change (Rep.Hom.hom (B.ihom.obj QZMod ◁ zdualLeftRegular_iso.hom))
      ((ψ : (B.ihom.obj QZMod : Rep ℤ G)) ⊗ₜ[ℤ] εZ) = _
  rw [Rep.hom_whiskerLeft]
  -- `lTensor_apply` is `rfl`, but its pattern will not match here; cross it with `show`.
  change (ψ : (B.ihom.obj QZMod : Rep ℤ G)) ⊗ₜ[ℤ]
      (Rep.Hom.hom zdualLeftRegular_iso.hom) εZ = _
  rw [hεZ, zdualLeftRegular_iso_hom_augmentation]
  -- RHS: `((ρ_ D).symm.hom ≫ D ◁ N_G) ψ = ψ ⊗ N_G(1) = ψ ⊗ ∑ single g 1`.
  -- Ascribe `ψ` to `D` so the composite `Rep.hom_comp` rewrites fire off the junction.
  have hR : (Rep.Hom.hom
        ((ρ_ (B.ihom.obj QZMod)).symm.hom ≫ B.ihom.obj QZMod ◁ normElementHom ℤ G))
        (ψ : ↑(B.ihom.obj QZMod))
      = (ψ : ↑(B.ihom.obj QZMod)) ⊗ₜ[ℤ] (∑ g : G, MonoidAlgebra.single g (1 : ℤ)) := by
    rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Iso.symm_hom,
      Rep.hom_inv_rightUnitor, Rep.hom_whiskerLeft]
    -- `lTensor`/`rid.symm` are `rfl`, so `show` collapses the junction at default transparency.
    change (ψ : ↑(B.ihom.obj QZMod)) ⊗ₜ[ℤ] (normElementHom ℤ G).hom (1 : ℤ)
        = (ψ : ↑(B.ihom.obj QZMod)) ⊗ₜ[ℤ] (∑ g : G, MonoidAlgebra.single g (1 : ℤ))
    congr 1
  exact hR.symm

end IhomIndIsoNormHom

section IhomIndIsoReconcile
-- Reconcile `ihomIndIso A` with `ihomIndLeftIso A QZMod` (task foundations-6-4-4-3-4-1).
-- Disable the ambient `AddCommGroup.toIntModule` instance while assembling this
-- reconciliation (same diamond reconciliation as the `IhomIndIsoNormHom` section).
attribute [-instance] AddCommGroup.toIntModule

set_option backward.isDefEq.respectTransparency false in
/-- **Braiding-collapse of `(ihomIndIso A).hom`** (Step A of the reconciliation
task foundations-6-4-4-3-4-1). The two braidings in the definition of
`ihomIndIso` (the explicit `F.map (β).hom.op` factor and the `F.map (β).inv.op`
factor inside `ihomTensorIso`) are adjacent and cancel, so `(ihomIndIso A).hom`
equals the clean 5-factor composite `c1 ≫ c2 ≫ c3 ≫ c4 ≫ c5` with
`c1 = F.map (indTensorIso A).inv.op`, `c2 = ihomCurryIso A ℤ[G] QZMod .hom`,
`c3 = (tensorIhomTrivialFiniteFree_iso (D A) ℤ[G]).inv`,
`c4 = D A ◁ zdualLeftRegular_iso.hom`, `c5 = (indTensorIso (D A)).inv`.
This is the entry point for the element-level computation reconciling with
`ihomIndLeftIso A QZMod`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) / foundations:ind-acyclic(iii) -/
lemma ihomIndIso_hom_eq (A : Rep ℤ G) :
    (ihomIndIso A).hom
      = (MonoidalClosed.internalHom.flip.obj QZMod).map (indTensorIso A).inv.op
          ≫ (MonoidalClosed.ihomCurryIso A (Rep.leftRegular ℤ G) QZMod).hom
          ≫ (tensorIhomTrivialFiniteFree_iso ((Rep.ihom A).obj QZMod)
              (Rep.leftRegular ℤ G)).inv
          ≫ ((Rep.ihom A).obj QZMod ◁ zdualLeftRegular_iso.hom)
          ≫ (indTensorIso ((Rep.ihom A).obj QZMod)).inv := by
  have hb : (MonoidalClosed.internalHom.flip.obj QZMod).map
            (β_ (Rep.leftRegular ℤ G) A).hom.op
        ≫ (MonoidalClosed.internalHom.flip.obj QZMod).map
            (β_ (Rep.leftRegular ℤ G) A).inv.op
      = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, Iso.inv_hom_id, op_id, CategoryTheory.Functor.map_id]
  simp only [ihomIndIso, ihomTensorIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.mapIso_inv, whiskerLeftIso_hom, Iso.op_hom, Iso.op_inv]
  -- Re-elaborate with every intermediate spelled via the contravariant `internalHom`
  -- functor `F` (defeq to `Rep.ihom`), so the braiding cancellation `slice`/`hb` fires.
  change (MonoidalClosed.internalHom.flip.obj QZMod).map (indTensorIso A).inv.op
        ≫ (MonoidalClosed.internalHom.flip.obj QZMod).map (β_ (Rep.leftRegular ℤ G) A).hom.op
        ≫ (MonoidalClosed.internalHom.flip.obj QZMod).map (β_ (Rep.leftRegular ℤ G) A).inv.op
        ≫ (MonoidalClosed.ihomCurryIso A (Rep.leftRegular ℤ G) QZMod).hom
        ≫ (tensorIhomTrivialFiniteFree_iso ((Rep.ihom A).obj QZMod) (Rep.leftRegular ℤ G)).inv
        ≫ ((Rep.ihom A).obj QZMod ◁ zdualLeftRegular_iso.hom)
        ≫ (indTensorIso ((Rep.ihom A).obj QZMod)).inv
      = _
  slice_lhs 2 3 => rw [hb]
  rw [Category.id_comp]
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- **Reconciliation of the two `D(ind A) ≅ ind (D A)` isomorphisms** (task
foundations-6-4-4-3-4-1).  The abstractly-built `ihomIndIso A` (via
`indTensorIso`, braiding, `ihomTensorIso`, finite-free dualizability of `ℤ[G]`)
coincides with the explicit `ihomIndLeftIso A QZMod` (the restriction map
`φ ↦ (τ ↦ φ ∘ₗ single τ)`).  Proved by computing the underlying action of
`(ihomIndIso A).hom` element-by-element via `ihomIndIso_hom_eq` and matching it
against `ihomIndLeftIso_hom_hom_apply`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) /
-- foundations:ind-acyclic (Prop. 1.10)(iii) -/
lemma ihomIndIso_eq_ihomIndLeftIso (A : Rep ℤ G) :
    ihomIndIso A = ihomIndLeftIso A QZMod := by
  classical
  apply Iso.ext
  rw [ihomIndIso_hom_eq]
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine LinearMap.ext fun φ => ?_
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply,
    Representation.IntertwiningMap.coe_toLinearMap]
  -- `φ` as a genuine linear map `ind A →ₗ QZMod`.
  set φL : ↑(ind A) →ₗ[ℤ] ↑(QZMod : Rep ℤ G) := (φ : ↑(ind A) →ₗ[ℤ] ↑(QZMod : Rep ℤ G))
    with hφL
  -- Rewrite the leading `internalHom`-spelled precomposition factor `c1` into the
  -- `Rep.ihom`-spelled precomposition `φ ∘ₗ (indTensorIso A).inv`, so every
  -- downstream `show ↑A →ₗ ↑QZMod from …` coercion across the ihom carrier fires.
  rw [show (MonoidalClosed.internalHom.flip.obj QZMod).map (indTensorIso A).inv.op
      = (MonoidalClosed.pre (indTensorIso A).inv).app QZMod from rfl]
  erw [pre_app_hom_apply (indTensorIso A).inv φL]
  -- Target component `m g = φ ∘ₗ single g : D A`.
  set m : G → ↑((Rep.ihom A).obj QZMod) := fun g =>
    ((φL ∘ₗ LinearMap.single ℤ (fun _ : G => (A : Rep ℤ G).V) g : ↑A →ₗ[ℤ] ↑(QZMod : Rep ℤ G)) :
      ↑((Rep.ihom A).obj QZMod)) with hm
  -- The tensor `S = ∑ g, m g ⊗ lapply g ∈ D A ⊗ ZDual ℤ[G]`.
  set S : ↑(((Rep.ihom A).obj QZMod) ⊗
      (Rep.ihom (Rep.leftRegular ℤ G)).obj (Rep.trivial ℤ G ℤ)) :=
    ∑ g : G, (m g ⊗ₜ[ℤ]
      ((Finsupp.lapply g).comp (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap :
        Module.Dual ℤ (Rep.leftRegular ℤ G).V)) with hS
  -- The `Rep.ihom`-spelled leading factor `pc = φ ∘ₗ (indTensorIso A).inv`.
  set pc : ↑((Rep.ihom (A ⊗ Rep.leftRegular ℤ G)).obj QZMod) :=
    ((φL ∘ₗ (indTensorIso A).inv.hom.toLinearMap :
        ↑(A ⊗ Rep.leftRegular ℤ G) →ₗ[ℤ] ↑(QZMod : Rep ℤ G)) :
      ↑((Rep.ihom (A ⊗ Rep.leftRegular ℤ G)).obj QZMod)) with hpc
  -- `w = c2 (c1 φ) : (ihom ℤ[G]).obj (D A)` (Rep.ihom-spelled type, matching the goal).
  set w : ↑((Rep.ihom (Rep.leftRegular ℤ G)).obj ((Rep.ihom A).obj QZMod)) :=
      (Rep.Hom.hom (MonoidalClosed.ihomCurryIso A (Rep.leftRegular ℤ G) QZMod).hom) pc
    with hwdef
  -- `w q a = φ (indTensorIso.inv (a ⊗ q))`.  `ihomCurryIso_hom_apply` (which is `rfl`)
  -- gives the pairing `pc (a ⊗ q)`, and `pc = φ ∘ₗ (indTensorIso A).inv`.
  have hwval : ∀ (q : ↑(Rep.leftRegular ℤ G)) (a : ↑A),
      (show ↑A →ₗ[ℤ] ↑(QZMod : Rep ℤ G) from
        (show ↑(Rep.leftRegular ℤ G) →ₗ[ℤ] ↑((Rep.ihom A).obj QZMod) from w) q) a
      = φL ((indTensorIso A).inv.hom (a ⊗ₜ[ℤ] q)) := fun q a => rfl
  -- STEP 1: forward image of `S` under the finite-free dualizability iso is `w`
  -- (task foundations-6-4-4-3-4-1-1).  Distributing the composite finite-free iso
  -- over the sum `S` directly makes the summands `dualTensorHom (comm (m g ⊗ lapply g))`
  -- un-simplifiable at `instances` transparency (the `comm` codomain is spelled via
  -- `(Rep.ihom ℤ[G]).obj trivial` while `dualTensorHom` wants `Module.Dual ℤ ℤ[G].V`).
  -- We therefore push the two evaluations `q`, `a` through the sum with an explicit
  -- linear evaluation map `ev = applyₗ a ∘ applyₗ q ∘ (iso.hom.hom.toLinearMap)` (so
  -- `map_sum` acts on a single fixed linear map, not on the junction), then evaluate
  -- each single summand with the single-`⊗ₜ` simp set.
  -- The one remaining obstruction of STEP 1: the forward finite-free image of the
  -- `G`-indexed sum `S`, evaluated at `(q, a)`.  Distributing over the sum is blocked by
  -- the ihom-carrier junction (its coercion / `AddCommMonoid` are not syntactically the
  -- `LinearMap` ones, and the `dualTensorHom ∘ comm` composite is not type-correct under
  -- `instances` transparency once distributed).  See task notes for the recommended route.
  have hkey_sum : ∀ q : ↑(Rep.leftRegular ℤ G), ∀ a : ↑A,
      (show ↑A →ₗ[ℤ] ↑(QZMod : Rep ℤ G) from
        (show ↑(Rep.leftRegular ℤ G) →ₗ[ℤ] ↑((Rep.ihom A).obj QZMod) from
          (Rep.Hom.hom (tensorIhomTrivialFiniteFree_iso ((Rep.ihom A).obj QZMod)
            (Rep.leftRegular ℤ G)).hom) S) q) a
        = ∑ g : G, φL (LinearMap.single ℤ (fun _ : G => (A : Rep ℤ G).V) g (q.coeff g • a)) := by
    intro q a
    classical
    -- STEP A: compute the cast forward image `iso.hom S`, as a genuine linear map
    -- `↑lR →ₗ ↑M`, into the LinearMap-sum of single `dualTensorHom` summands.  The cast
    -- `show ↑lR →ₗ ↑M from iso.hom S` is defeq to `iso.hom.hom.toLinearMap S` (h1), whose
    -- underlying linear map is `dualTensorHom ∘ comm` (the finite-free dualizability
    -- lemma); `map_sum` distributes it over `S` and `comm_tmul` evaluates each summand.
    have hfull : (show ↑(Rep.leftRegular ℤ G) →ₗ[ℤ] ↑((Rep.ihom A).obj QZMod) from
          (Rep.Hom.hom (tensorIhomTrivialFiniteFree_iso ((Rep.ihom A).obj QZMod)
            (Rep.leftRegular ℤ G)).hom) S)
        = ∑ g : G, dualTensorHom ℤ (Rep.leftRegular ℤ G).V ((Rep.ihom A).obj QZMod).V
            (((Finsupp.lapply g).comp (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap :
                Module.Dual ℤ (Rep.leftRegular ℤ G).V) ⊗ₜ[ℤ] m g) := by
      have h1 : (show ↑(Rep.leftRegular ℤ G) →ₗ[ℤ] ↑((Rep.ihom A).obj QZMod) from
            (Rep.Hom.hom (tensorIhomTrivialFiniteFree_iso ((Rep.ihom A).obj QZMod)
              (Rep.leftRegular ℤ G)).hom) S)
          = (tensorIhomTrivialFiniteFree_iso ((Rep.ihom A).obj QZMod)
              (Rep.leftRegular ℤ G)).hom.hom.toLinearMap S := rfl
      rw [h1, tensorIhomTrivialFiniteFree_iso_hom_hom_toLinearMap, hS, map_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rfl
    -- STEP B: as a *concrete* linear map `↑A →ₗ ↑QZMod`, the `q`-evaluation of the cast
    -- forward image is `∑ g, q g • (φL ∘ₗ single g)`.  We rewrite the cast image by `hfull`,
    -- push `q` through the honest `↑lR →ₗ ↑M` LinearMap sum (`sum_apply`), and identify the
    -- resulting `↑M`-sum cast with the concrete LinearMap sum by `rfl` (defeq of the two
    -- `AddCommMonoid`s / of `dth_g q = q g • m g` and `m g = φL ∘ₗ single g`).
    have hstep : (show ↑A →ₗ[ℤ] ↑(QZMod : Rep ℤ G) from
          (show ↑(Rep.leftRegular ℤ G) →ₗ[ℤ] ↑((Rep.ihom A).obj QZMod) from
            (Rep.Hom.hom (tensorIhomTrivialFiniteFree_iso ((Rep.ihom A).obj QZMod)
              (Rep.leftRegular ℤ G)).hom) S) q)
        = ∑ g : G, (q.coeff g) • (φL ∘ₗ LinearMap.single ℤ (fun _ : G => (A : Rep ℤ G).V) g) := by
      rw [hfull, LinearMap.sum_apply]
      rfl
    -- STEP C: apply `a` through the concrete LinearMap sum (`sum_apply` fires) and
    -- evaluate each summand via `single`/`φL` linearity.
    rw [hstep, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    -- Per summand: `(q g • (φL ∘ₗ single g)) a = (φL ∘ₗ single g) (q g • a)`, i.e. the
    -- `ℤ`-linearity of `L = φL ∘ₗ single g` (`map_smul`); both spellings of the RHS/LHS
    -- (`smul_apply`, `comp_apply`) are defeq, so `exact` bridges them.
    -- `(q g • (φL ∘ₗ single g)) a = q g • φL (single g a)` (`smul_apply`/`comp_apply`, via
    -- `erw` to cross the section's `Module ℤ` diamond on the LinearMap smul); then both
    -- sides reduce to `q g • φL (single g a)` by `ℤ`-linearity of `single`/`φL`.
    erw [LinearMap.smul_apply, LinearMap.comp_apply]
    simp only [map_zsmul]
    rfl
  have hkey : (Rep.Hom.hom
        (tensorIhomTrivialFiniteFree_iso ((Rep.ihom A).obj QZMod)
          (Rep.leftRegular ℤ G)).hom) S = w := by
    refine LinearMap.ext fun q => LinearMap.ext fun a => ?_
    -- `hind`: the ind-side element `(indTensorIso A).inv (a ⊗ q)` is the finite sum
    -- `∑ g, single g (q g • a)` (from `indTensorIso_inv_hom_tmul`, evaluated at each `τ`).
    have hind : (indTensorIso A).inv.hom (a ⊗ₜ[ℤ] q)
        = ∑ g : G, LinearMap.single ℤ (fun _ : G => (A : Rep ℤ G).V) g (q.coeff g • a) := by
      funext τ
      rw [indTensorIso_inv_hom_tmul, Finset.sum_apply]
      simp only [LinearMap.single_apply, Pi.single_apply, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      -- The two `ℤ`-module structures on `↑A` (`AddCommGroup.toIntModule` baked into
      -- `indTensorIso_inv_hom_tmul`, vs `A.hV2` in this `toIntModule`-disabled section)
      -- are equal (`Module ℤ` is a subsingleton); bridge the `A.hV2`-`•` through the
      -- canonical group `zsmul` via `int_smul_eq_zsmul`.
      exact int_smul_eq_zsmul _ (q.coeff τ) a
    -- RHS: `(w q) a = φL ((indTensorIso A).inv (a ⊗ q))` holds by `rfl` (`hwval`).  The
    -- ihom carrier of `w` has no surface `CoeFun`, so cross that junction with `hwval`
    -- via `Eq.trans` (defeq) rather than a surface `rw`/`show`.
    refine Eq.trans ?_ (hwval q a).symm
    -- `L3`: `φL` re-typed on the (defeq) Pi carrier `G → ↑A` of `ind A`, so `map_sum` fires
    -- without the `ind A` vs `G → ↑A` junction.
    let L3 : (G → (A : Rep ℤ G).V) →ₗ[ℤ] ↑(QZMod : Rep ℤ G) := φL
    -- RHS: expand `(indTensorIso A).inv (a ⊗ q)` and push `φL` through the sum.
    have hR : φL ((indTensorIso A).inv.hom (a ⊗ₜ[ℤ] q))
        = ∑ g : G, φL (LinearMap.single ℤ (fun _ : G => (A : Rep ℤ G).V) g (q.coeff g • a)) := by
      rw [hind]; exact map_sum L3 _ _
    rw [hR]
    -- LHS: the remaining obstruction is to push the two evaluations `q`, `a` through the
    -- `G`-indexed sum `S` and evaluate each single summand `m g ⊗ lapply g`.  The single
    -- summand computes to `q g • φL (single g a)` by the finite-free dualizability iso (the
    -- `hi4hom` single-tensor recipe: `..._hom_hom_toLinearMap`, `comm_tmul`,
    -- `dualTensorHom_apply`); the difficulty is *purely* the sum-distribution across the
    -- ihom-carrier junction — see the `hkey_sum` obstruction (task foundations-6-4-4-3-4-1-1).
    exact hkey_sum q a
  -- STEP 2: `c3 w = S`.
  have hSinv : (Rep.Hom.hom
        (tensorIhomTrivialFiniteFree_iso ((Rep.ihom A).obj QZMod)
          (Rep.leftRegular ℤ G)).inv) w = S := by
    refine (congrArg (fun x => (Rep.Hom.hom
      (tensorIhomTrivialFiniteFree_iso ((Rep.ihom A).obj QZMod)
        (Rep.leftRegular ℤ G)).inv) x) hkey.symm).trans ?_
    rw [Rep.inv_hom_apply]
  -- Rewrite the goal's `c3` application with `hSinv` via `congrArg` (defeq bridges
  -- the `ihom`/`Rep.ihom` junction that blocks a direct `rw`).
  refine (congrArg (fun x =>
      (Rep.Hom.hom (indTensorIso ((Rep.ihom A).obj QZMod)).inv)
        ((Rep.Hom.hom (((Rep.ihom A).obj QZMod) ◁ zdualLeftRegular_iso.hom)) x)) hSinv).trans ?_
  -- STEP 3+4: apply `c4 = D A ◁ zdual.hom` and `c5 = (indTensorIso (D A)).inv`
  -- termwise, then compare components at `τ`.
  rw [hS, map_sum, map_sum]
  funext τ
  rw [show (∑ x : G, (Rep.Hom.hom (indTensorIso ((Rep.ihom A).obj QZMod)).inv)
          ((Rep.Hom.hom (((Rep.ihom A).obj QZMod) ◁ zdualLeftRegular_iso.hom))
            (m x ⊗ₜ[ℤ] ((Finsupp.lapply x).comp (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap :
              Module.Dual ℤ (Rep.leftRegular ℤ G).V)))) τ
        = ∑ x : G, ((Rep.Hom.hom (indTensorIso ((Rep.ihom A).obj QZMod)).inv)
          ((Rep.Hom.hom (((Rep.ihom A).obj QZMod) ◁ zdualLeftRegular_iso.hom))
            (m x ⊗ₜ[ℤ] ((Finsupp.lapply x).comp (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap :
              Module.Dual ℤ (Rep.leftRegular ℤ G).V)))) τ
      from map_sum (Pi.evalAddMonoidHom (fun _ : G => ↑((Rep.ihom A).obj QZMod)) τ) _ _]
  rw [Finset.sum_eq_single τ]
  · simp only [Rep.hom_whiskerLeft]
    erw [Representation.IntertwiningMap.lTensor_apply]
    rw [indTensorIso_inv_hom_tmul, zdualLeftRegular_iso_hom_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply,
      MonoidAlgebra.coeff_single, Finsupp.lapply_apply]
    have hcoef : (Finsupp.single τ (1 : ℤ)) τ • m τ
        = φL ∘ₗ LinearMap.single ℤ (fun _ : G => (A : Rep ℤ G).V) τ := by
      simp [hm]
    exact hcoef.trans (ihomIndLeftIso_hom_hom_apply A QZMod φL τ).symm
  · intro g _ hg
    simp only [Rep.hom_whiskerLeft]
    erw [Representation.IntertwiningMap.lTensor_apply]
    rw [indTensorIso_inv_hom_tmul, zdualLeftRegular_iso_hom_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply,
      MonoidAlgebra.coeff_single, Finsupp.lapply_apply]
    rw [Finsupp.single_apply, ite_eq_right (Ne.symm hg)]
    exact zero_smul ℤ (m g)
  · exact fun h => absurd (Finset.mem_univ τ) h


end IhomIndIsoReconcile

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

section CharacterFunctorExactness
-- Work with the `Rep`-carried `ℤ`-module structure (`.hV2`) rather than the
-- `AddCommGroup.toIntModule` diamond branch, matching the module structure used by
-- the monoidal/internal-hom instances on `Rep ℤ G` (mirrors `ZDualNorm`).
attribute [-instance] AddCommGroup.toIntModule

omit [Finite G] in
/-- **Exactness of the character functor `D`** (blueprint `foundations:dim-shift`,
dual clause, tex ~695). The contravariant character functor
`D = MonoidalClosed.internalHom.flip.obj QZMod : (Rep ℤ G)ᵒᵖ ⥤ Rep ℤ G` into
`ℚ/ℤ` sends every short exact sequence `S` of `Rep ℤ G` to a short exact
sequence: `(S.op.map D).ShortExact`.

This is the load-bearing exactness ingredient of the dual base lemma, and it
supersedes the mistaken "`Injective QZMod`" phrasing (`QZMod = trivial ℚ/ℤ` is
*not* injective as an object of `Rep ℤ G`). The correct source of exactness is
that `ℚ/ℤ` is an injective `ℤ`-MODULE (`qzmod_injective_moduleCat`): the
forgetful functor `Rep ℤ G ⥤ ModuleCat ℤ` is exact, faithful, and reflects
exactness, and the underlying map of `D X` is the contravariant
`Hom_ℤ(X_underlying, ℚ/ℤ)`, which is exact by injectivity of the `ℤ`-module
`ℚ/ℤ`. Applied to `shiftDownShortComplex_shortExact B` this yields the SES
`0 → D B →[D ν] D(ind B) →[D(kernel.ι ν)] D(shiftDown B) → 0` consumed by
foundations-6-4-4-3-2-1-2 / -3.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695) -/
lemma ihomQZMod_op_map_shortExact {S : ShortComplex (Rep ℤ G)}
    (hS : S.ShortExact) :
    (S.op.map (MonoidalClosed.internalHom.flip.obj QZMod)).ShortExact := by
  -- Reflect short-exactness through the faithful exact forgetful functor.
  apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
    (forget₂ (Rep ℤ G) (ModuleCat ℤ))
  -- `((S.op.map D).map forget₂) = S.op.map (D ⋙ forget₂)`, with `D = ihomInto QZMod`.
  rw [← ShortComplex.map_comp]
  -- Transport along `ihomInto QZMod ⋙ forget₂ ≅ forget₂.op ⋙ Hom_ℤ(-, forget₂ QZMod)`.
  refine ShortComplex.shortExact_of_iso
    (S.op.mapNatIso (ihomInto_forget₂_natIso QZMod)).symm ?_
  -- On underlying modules the character functor is the contravariant internal hom
  -- `Hom_ℤ(-, Q)` into the injective ℤ-module object `Q = forget₂ QZMod`, which is
  -- exact; hence it maps the short exact `(S.map forget₂).op` to a short exact sequence.
  have : Injective ((forget₂ (Rep ℤ G) (ModuleCat ℤ)).obj QZMod) := qzmod_injective_moduleCat
  have hSM : (S.map (forget₂ (Rep ℤ G) (ModuleCat ℤ))).ShortExact :=
    hS.map_of_exact (forget₂ (Rep ℤ G) (ModuleCat ℤ))
  exact hSM.op.map_of_exact
    ((MonoidalClosed.internalHom (C := ModuleCat ℤ)).flip.obj
      ((forget₂ (Rep ℤ G) (ModuleCat ℤ)).obj QZMod))

end CharacterFunctorExactness

/-- **Cokernel presentation for the character functor on the shiftDown SES**
(blueprint `foundations:dim-shift`, dual clause, tex line ~695). Applying the
contravariant EXACT character functor `D = MonoidalClosed.internalHom.flip.obj
QZMod` to the shiftDown short exact sequence

  `0 → shiftDown B →[kernel.ι ν] ind B →[ν = normHom B] B → 0`
  (`shiftDownShortComplex_shortExact B`)

yields the short exact sequence

  `0 → D B →[D ν] D(ind B) →[D(kernel.ι ν)] D(shiftDown B) → 0`,

so the mapped short complex `(shiftDownShortComplex B).op.map D` is exact with epi
`g`, and its `X₃ = D(shiftDown B)` is the cokernel of its `f = D ν`
(`(internalHom.flip.obj QZMod).map (normHom B).op`, definitionally). We package
this as the cokernel cofork colimit; `ihomShiftDownCokernelIso`
(foundations-6-4-4-3-2-1-3) turns it into the iso
`D(shiftDown B) ≅ cokernel (D ν)`.

The exactness of `D` is `ihomQZMod_op_map_shortExact` (from `ℚ/ℤ` being an
injective `ℤ`-module, NOT from the false object-injectivity of `QZMod` in
`Rep ℤ G`). The cokernel-of-the-last-map fact is `ShortComplex.Exact.gIsCokernel`
for the (exact, epi-`g`) mapped complex.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695) -/
noncomputable def ihomShiftDownIsCokernel (B : Rep ℤ G) :
    IsColimit (CokernelCofork.ofπ
        ((shiftDownShortComplex B).op.map
          (MonoidalClosed.internalHom.flip.obj QZMod)).g
        ((shiftDownShortComplex B).op.map
          (MonoidalClosed.internalHom.flip.obj QZMod)).zero) :=
  haveI hSE := ihomQZMod_op_map_shortExact (shiftDownShortComplex_shortExact B)
  haveI := hSE.epi_g
  hSE.exact.gIsCokernel

/-- **Character-functor exactness ingredient** for the dual base lemma
(blueprint `foundations:dim-shift`, dual clause, tex line ~695). The
contravariant character functor `D X = (Rep.ihom X).obj QZMod =
(MonoidalClosed.internalHom.flip.obj QZMod).obj X` into `ℚ/ℤ` is EXACT (because
`QZMod = trivial ℚ/ℤ` is injective in `Rep ℤ G` for finite `G`: `ℚ/ℤ` is a
divisible, hence injective, `ℤ`-module and injectivity transports to the trivial
`G`-module). Applying `D` to the shiftDown SES

  `0 → shiftDown B → ind B →[ν = normHom B] B → 0`
  (`shiftDownShortComplex_shortExact B`)

therefore yields the SES

  `0 → D B →[D ν] D(ind B) →[D(kernel.ι ν)] D(shiftDown B) → 0`,

exhibiting `D(shiftDown B)` (equipped with the map `D(shiftDown B → ind B)`) as a
cokernel of `D ν`. We package this as the iso

  `D(shiftDown B) ≅ coker(D ν : D B → D(ind B))`.

Proof route (foundations-6-4-4-3-2-1-3): from injectivity of `QZMod`
(foundations-6-4-4-3-2-1-1) and the fact that the contravariant
`internalHom.flip.obj (injective)` sends a short exact sequence to a short exact
sequence — turning the epi `ν` into the cokernel presentation of
`D(kernel.ι ν)` (foundations-6-4-4-3-2-1-2).
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695) -/
noncomputable def ihomShiftDownCokernelIso (B : Rep ℤ G) :
    (Rep.ihom (shiftDown B)).obj QZMod
      ≅ cokernel ((MonoidalClosed.internalHom.flip.obj QZMod).map (normHom B).op) :=
  -- `ihomShiftDownIsCokernel B` exhibits `D(shiftDown B)` (= `X₃` of the mapped
  -- complex `(shiftDownShortComplex B).op.map D`, definitionally
  -- `(Rep.ihom (shiftDown B)).obj QZMod`) as the cokernel of the mapped
  -- complex's `f = D ν = (internalHom.flip.obj QZMod).map (normHom B).op`.
  -- `cokernelIsCokernel` is the canonical cokernel of that same map, so the two
  -- colimit cocones have canonically isomorphic points.
  (ihomShiftDownIsCokernel B).coconePointUniqueUpToIso (colimit.isColimit _)

/-- **Characterizing property of `ihomShiftDownCokernelIso`** (blueprint
`foundations:dim-shift`, dual clause). Under the cokernel comparison iso
`ihomShiftDownCokernelIso B`, the dual of the shiftDown inclusion
`D(kernel.ι ν) = (internalHom.flip.obj QZMod).map (kernel.ι ν).op` is carried to
the canonical cokernel projection of `D ν`. This is the reusable equation
consumed by `shiftUpIter_ihom_iso_one_cokernel_comm` (`foundations-6-4-4-3-4`).
It is `IsColimit.comp_coconePointUniqueUpToIso_hom` for the two cokernel
presentations of `D ν` (`ihomShiftDownIsCokernel B` and `colimit.isColimit _`),
since the mapped complex `(shiftDownShortComplex B).op.map D` has `g = D(kernel.ι ν)`
and `f = D ν` definitionally. -/
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695)
lemma ihomShiftDownCokernelIso_hom (B : Rep ℤ G) :
    (MonoidalClosed.internalHom.flip.obj QZMod).map (kernel.ι (normHom B)).op
        ≫ (ihomShiftDownCokernelIso B).hom
      = cokernel.π ((MonoidalClosed.internalHom.flip.obj QZMod).map (normHom B).op) :=
  (ihomShiftDownIsCokernel B).comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit _) WalkingParallelPair.one

-- The character objects `D(ind B) = (Rep.ihom (ind B)).obj QZMod` and
-- `(internalHom.flip.obj QZMod).obj (op (ind B))` are definitionally equal; the
-- `set_option` below lets `cokernel.mapIso` see this through `Rep.ihom`'s bundling
-- so that `Iso.refl`/`ihomIndIso` bridge the two presentations directly.
set_option backward.isDefEq.respectTransparency false in
/-- **Dual base lemma** `shiftUp (Hom(B, ℚ/ℤ)) ≅ Hom(shiftDown B, ℚ/ℤ)`
(finite `G`), the dual analogue of `shiftUpBaseIso` / `shiftDown_tensorIso`. Here
`D X = (Rep.ihom X).obj QZMod` is the character functor into `ℚ/ℤ`.

Proof route (blueprint `foundations:dim-shift`, dual clause, tex line ~695;
avoids the mathematically false `ℚ/ℤ` self-duality pairings, cf.
foundations-6-4-4-3-4):
  - start from `shiftDownShortComplex_shortExact B`, the SES
    `0 → shiftDown B → ind B →[ν = normHom B] B → 0`;
  - apply the contravariant EXACT character functor `D = (Rep.ihom -).obj QZMod`
    (`ℚ/ℤ` is injective, so `Hom(-, ℚ/ℤ)` is exact) to obtain
    `0 → D B →[D ν] D(ind B) → D(shiftDown B) → 0`, giving
    `D(shiftDown B) ≅ coker(D ν)` (foundations-6-4-4-3-2-1);
  - rewrite `D(ind B) ≅ ind (D B)` via `ihomIndIso B`
    (foundations-6-4-4-3-1), under which `D ν` becomes the constant inclusion
    `shiftUpHom (D B)` (`ihomIndIso_normHom_compat`);
  - hence `coker(D ν) ≅ coker(shiftUpHom (D B)) = shiftUp (D B)` via
    `cokernel.mapIso` (foundations-6-4-4-3-2-2, which assembles this def).
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695) -/
noncomputable def shiftUpBaseIhomIso (B : Rep ℤ G) :
    shiftUp ((Rep.ihom B).obj QZMod) ≅ (Rep.ihom (shiftDown B)).obj QZMod :=
  -- `shiftUp (D B) = coker(shiftUpHom (D B))` by definition. The compatibility
  -- `ihomIndIso_normHom_compat` identifies this cokernel with `coker(D ν)`
  -- (via `q = (ihomIndIso B).symm : ind (D B) ≅ D(ind B)`), and
  -- `ihomShiftDownCokernelIso` identifies `coker(D ν)` with `D(shiftDown B)`.
  by
  refine cokernel.mapIso (shiftUpHom ((Rep.ihom B).obj QZMod))
      ((MonoidalClosed.internalHom.flip.obj QZMod).map (normHom B).op)
      (Iso.refl _) (ihomIndIso B).symm ?_ ≪≫
    (ihomShiftDownCokernelIso B).symm
  -- `w : shiftUpHom (D B) ≫ (ihomIndIso B).inv = 𝟙 ≫ (D ν)`; use
  -- `ihomIndIso_normHom_compat : D ν ≫ (ihomIndIso B).hom = shiftUpHom (D B)`.
  rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, Iso.comp_inv_eq]
  exact (ihomIndIso_normHom_compat B).symm

/-- **Dual clause**: `Hom(A, ℚ/ℤ)_p ≅ Hom(A₋p, ℚ/ℤ)` for all `p ≥ 0`
(finite `G`), as a `G`-module isomorphism. Here `Hom(-, ℚ/ℤ) = (Rep.ihom -).obj`
applied to `QZMod`, and `(-)_p` is the positive dimension shift `shiftUpIter`.
Proof route (blueprint): duality exchanges `I_G` and `J_G` and the two shift
towers, combining the positive and negative tensor identifications.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
noncomputable def shiftUpIter_ihom_iso (A : Rep ℤ G) :
    (p : ℕ) → shiftUpIter ((Rep.ihom A).obj QZMod) p ≅
      (Rep.ihom (shiftDownIter A p)).obj QZMod
  -- `p = 0`: `shiftUpIter _ 0` and `shiftDownIter _ 0` are defeq to identity.
  | 0 => Iso.refl _
  -- `p+1`: `shiftUpIter (D A) (p+1) = shiftUp (shiftUpIter (D A) p)`; transport
  -- the IH through `shiftUp` (`shiftUpMapIso`), then apply the dual base lemma
  -- `shiftUpBaseIhomIso` to land on `D (shiftDown (shiftDownIter A p))
  -- = D (shiftDownIter A (p+1))`.
  | (p + 1) =>
    shiftUpMapIso (shiftUpIter_ihom_iso A p) ≪≫
      shiftUpBaseIhomIso (shiftDownIter A p)

-- `respectTransparency false` lets the cokernel/`Rep.ihom` bundling defeqs
-- (`shiftDown A = kernel (normHom A)`, `Rep.ihom = MonoidalClosed.ihom`) be seen
-- through `rw` motive checks, as elsewhere in this file (`shiftUpBaseIhomIso`).
set_option backward.isDefEq.respectTransparency false in
/-- **Degree-1 commuting-square compatibility for `shiftUpIter_ihom_iso`**
(blueprint `foundations:dim-shift`, dual clause; consumed by `tn:duality-QZ`).
The reusable foundations equation identifying `(shiftUpIter_ihom_iso A 1).inv`
with the dual of `kernel.ι (normHom A)` and the cokernel projection of
`shiftUpHom (D A)` (`D X = (Rep.ihom X).obj QZMod`). This is the `comm₂₃`
commuting square of `CFT.Cup.dualShiftBridgeIso`; its proof lives here because
it is entirely a statement about foundations isos.

Proof: `shiftUpIter_ihom_iso A 1` is defeq to
`shiftUpMapIso (Iso.refl (D A)) ≪≫ shiftUpBaseIhomIso A`; the `shiftUpMapIso`
factor collapses to the identity on the cokernel projection (`h1`), unfolding
`shiftUpBaseIhomIso` turns the projection into `(ihomIndIso A).inv ≫ D(kernel.ι ν)`
via `cokernel.π_desc` and `ihomShiftDownCokernelIso_hom` (`h2`/`h3`), and the
reconciliation `ihomIndIso A = ihomIndLeftIso A QZMod` cancels the two
`D(ind A) ≅ ind (D A)` isos. -/
-- blueprint.tex foundations:dim-shift (Prop., dual clause) / tn:duality-QZ
lemma shiftUpIter_ihom_iso_one_cokernel_comm (A : Rep ℤ G) :
    (ihomIndLeftIso A QZMod).hom ≫ cokernel.π (shiftUpHom ((Rep.ihom A).obj QZMod))
      = (MonoidalClosed.pre (kernel.ι (normHom A))).app QZMod
          ≫ (shiftUpIter_ihom_iso A 1).inv := by
  -- Degree-1 unfolding (defeq: `shiftUpIter_ihom_iso A 0 = Iso.refl`,
  -- `shiftDownIter A 0 = A`). We move the inverse to the `.hom` side first
  -- (`Iso.eq_comp_inv`) and unfold the `.hom` (defeq) to avoid ill-typed motives.
  have hh : (shiftUpIter_ihom_iso A 1).hom
      = (shiftUpMapIso (Iso.refl ((Rep.ihom A).obj QZMod)) ≪≫ shiftUpBaseIhomIso A).hom := rfl
  -- The `shiftUpMapIso (Iso.refl _)` factor is the identity on the projection.
  have h1 : cokernel.π (shiftUpHom ((Rep.ihom A).obj QZMod))
        ≫ (shiftUpMapIso (Iso.refl ((Rep.ihom A).obj QZMod))).hom
      = cokernel.π (shiftUpHom ((Rep.ihom A).obj QZMod)) := by
    simp [shiftUpMapIso, cokernel.mapIso_hom]
  -- `cokernel.π (D ν) ≫ (ihomShiftDownCokernelIso A).inv = D(kernel.ι ν)`
  -- (from the characterizing lemma `ihomShiftDownCokernelIso_hom`).
  have h3 : cokernel.π ((MonoidalClosed.internalHom.flip.obj QZMod).map (normHom A).op)
        ≫ (ihomShiftDownCokernelIso A).inv
      = (MonoidalClosed.internalHom.flip.obj QZMod).map (kernel.ι (normHom A)).op := by
    rw [← ihomShiftDownCokernelIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- `cokernel.π (shiftUpHom (D A)) ≫ (shiftUpBaseIhomIso A).hom`.
  have h2 : cokernel.π (shiftUpHom ((Rep.ihom A).obj QZMod)) ≫ (shiftUpBaseIhomIso A).hom
      = (ihomIndIso A).inv
          ≫ (MonoidalClosed.internalHom.flip.obj QZMod).map (kernel.ι (normHom A)).op := by
    unfold shiftUpBaseIhomIso
    simp only [Iso.trans_hom, Iso.symm_hom, cokernel.mapIso_hom, Iso.refl_hom]
    rw [← Category.assoc, cokernel.π_desc, Category.assoc, h3]
  -- `(pre f).app QZMod = (internalHom.flip.obj QZMod).map f.op` definitionally, so
  -- the RHS stays in `pre` form and the final `internalHom.flip` LHS matches by rfl.
  refine (Iso.eq_comp_inv _).mpr ?_
  rw [hh, Iso.trans_hom, Category.assoc,
    ← Category.assoc (cokernel.π (shiftUpHom ((Rep.ihom A).obj QZMod))),
    h1, h2, ← ihomIndIso_eq_ihomIndLeftIso, Iso.hom_inv_id_assoc]
  rfl

attribute [-instance] AddCommGroup.toIntModule in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4000 in
/-- **Compatibility of `ihomIndIso` with the constant-inclusion `shiftUpHom`**
(blueprint `foundations:dim-shift`, dual clause, tex line ~695). Dual analogue of
`ihomIndIso_normHom_compat`. Under the stability iso `ihomIndIso B :
D(ind B) ≅ ind (D B)`, the dual of the constant-inclusion
`shiftUpHom B : B ⟶ ind B` corresponds to the norm map
`normHom (D B) : ind (D B) ⟶ D B`, where `D X = (Rep.ihom X).obj QZMod`.
Concretely (matching types: `D(shiftUpHom B) : D(ind B) ⟶ D B` and
`normHom (D B) : ind (D B) ⟶ D B`, bridged on the domain by `(ihomIndIso B).inv`):

  `(ihomIndIso B).inv ≫ D(shiftUpHom B) = normHom (D B)`.

This is what lets the kernel identification in the dual base lemma
(negative-shift direction) go through: `ker(D(shiftUpHom B))` is then identified
with `ker(normHom (D B)) = shiftDown (D B)`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695) -/
lemma ihomIndIso_shiftUpHom_compat (B : Rep ℤ G) :
    (ihomIndIso B).inv ≫ (MonoidalClosed.internalHom.flip.obj QZMod).map (shiftUpHom B).op
      = normHom ((Rep.ihom B).obj QZMod) := by
  classical
  have hfree : Module.Free ℤ (Rep.leftRegular ℤ G).V :=
    inferInstanceAs (Module.Free ℤ (MonoidAlgebra ℤ G))
  have hfin : Module.Finite ℤ (Rep.leftRegular ℤ G).V :=
    inferInstanceAs (Module.Finite ℤ (MonoidAlgebra ℤ G))
  rw [Iso.inv_comp_eq, ← indTensorIso_hom_augmentation ((Rep.ihom B).obj QZMod)]
  simp only [ihomIndIso, ihomTensorIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.mapIso_inv, whiskerLeftIso_hom, Iso.op_hom, Iso.op_inv, Category.assoc]
  -- Re-elaborate the unfolded goal with every intermediate object spelled through the
  -- contravariant `internalHom` functor `F` (defeq to `Rep.ihom` but not syntactically
  -- equal); repairs the `CategoryStruct.comp` middle-type args so the collapse below fires.
  change (MonoidalClosed.internalHom.flip.obj QZMod).map (shiftUpHom B).op
      = (MonoidalClosed.internalHom.flip.obj QZMod).map (indTensorIso B).inv.op
        ≫ (MonoidalClosed.internalHom.flip.obj QZMod).map (β_ (Rep.leftRegular ℤ G) B).hom.op
        ≫ ((MonoidalClosed.internalHom.flip.obj QZMod).map (β_ (Rep.leftRegular ℤ G) B).inv.op
            ≫ (MonoidalClosed.ihomCurryIso B (Rep.leftRegular ℤ G) QZMod).hom)
        ≫ (tensorIhomTrivialFiniteFree_iso ((Rep.ihom B).obj QZMod) (Rep.leftRegular ℤ G)).inv
        ≫ ((Rep.ihom B).obj QZMod ◁ zdualLeftRegular_iso.hom)
        ≫ (indTensorIso ((Rep.ihom B).obj QZMod)).inv
        ≫ (indTensorIso ((Rep.ihom B).obj QZMod)).hom
        ≫ ((Rep.ihom B).obj QZMod ◁ augmentationHom ℤ G)
        ≫ (ρ_ ((Rep.ihom B).obj QZMod)).hom
  simp only [Category.assoc]
  -- RHS: cancel the `(indTensorIso (D B)).inv ≫ (indTensorIso (D B)).hom` pair and
  -- collapse the inner braiding `β.hom.op ≫ β.inv.op`, folding the leading contravariant
  -- `F`-prefix into a single `F.map (indTensorIso B).inv.op`.
  rw [Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    ← op_comp, ← op_comp, Iso.inv_hom_id_assoc]
  -- LHS: rewrite `shiftUpHom B` via `shiftUpHom_indTensorIso_compat`, so both sides
  -- share the leading `F.map (indTensorIso B).inv.op`.
  have hshiftup : shiftUpHom B
      = ((ρ_ B).symm.hom ≫ (B ◁ normElementHom ℤ G)) ≫ (indTensorIso B).inv := by
    have h := shiftUpHom_indTensorIso_compat B
    rw [curriedTensor_obj_map] at h
    exact (Iso.eq_comp_inv (indTensorIso B)).2 h
  rw [hshiftup, op_comp, Functor.map_comp]
  congr 1
  -- Bracketed identity `LHSbr = RHSbr` of maps `D(B ⊗ ℤ[G]) ⟶ D B`.  Move the two
  -- internal-hom isos to the left so the target becomes a map out of the tensor
  -- `D B ⊗ ZDual ℤ[G]`, checkable on pure tensors `ψ ⊗ φ`.
  refine (Iso.inv_comp_eq (MonoidalClosed.ihomCurryIso B (Rep.leftRegular ℤ G) QZMod)).mp ?_
  refine (Iso.eq_inv_comp
    (tensorIhomTrivialFiniteFree_iso ((Rep.ihom B).obj QZMod) (Rep.leftRegular ℤ G))).mpr ?_
  -- Element-level tensor-tail identity: a map out of `D B ⊗ ZDual ℤ[G]`, checked on
  -- pure tensors `ψ ⊗ φ`.
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply TensorProduct.ext'
  intro ψ φ
  refine LinearMap.ext fun b => ?_
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply,
    Representation.IntertwiningMap.coe_toLinearMap]
  -- Remaining (child task foundations-6-4-4-4-1-1-1-1): the element-level tensor-tail
  -- identity on pure tensors `ψ ⊗ φ`.  Both sides evaluate to `∑_g φ(single g 1) • ψ b`:
  --  * RHS `(D B ◁ zdualLeftRegular_iso.hom ≫ D B ◁ ε ≫ ρ)(ψ ⊗ φ) b`
  --      = (∑_g (zdual φ) g) • ψ b = (∑_g φ(single g 1)) • ψ b  (augmentation = coeff sum;
  --        `zdualLeftRegular_iso_hom_apply`);
  --  * LHS `(ihomCurryIso.inv ≫ D(m'))(tensorIhom.hom (ψ ⊗ φ)) b` where
  --      `m' = (ρ_B)⁻¹ ≫ (B ◁ N_G)`; unfolds via `pre_app_hom_apply` to
  --      `w (b ⊗ ∑_g single g 1) = ∑_g w(b ⊗ single g 1)` with `w = ihomCurryIso.inv U`,
  --      and `w(b ⊗ q) = U(q)(b) = φ(q) • ψ b` (`ihomCurryIso_hom_apply` + `dualTensorHom`).
  -- Blocked on the `ihom`/`Rep.ihom` defeq-diamond on `B ⊗ ℤ[G]`: the `show ↑(B ⊗ ℤ[G]) →ₗ ↑ℚ/ℤ`
  -- coercion of `ihomCurryIso.inv`-images fails at `instances` transparency (same class of
  -- diamond as foundations-6-4-4-3-1-2-3-1), so the element-apply `rw`s through the junction
  -- abort.  Everything up to this residual (the full categorical reduction) is complete.
  -- Target common value: `∑_g φ(single g 1) • ψ b`.
  -- RHS reduction.
  have haugsum : ∀ x : (Rep.leftRegular ℤ G),
      (Rep.Hom.hom (augmentationHom ℤ G)) x = ∑ g : G, x.coeff g := by
    intro x
    change Finsupp.linearCombination ℤ (fun _ : G => (1 : ℤ)) x.coeff = ∑ g : G, x.coeff g
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by intro; simp)]
    simp
  -- RHS as a `DB`-element: `(∑_g φ(single g 1)) • ψ`.
  have hRHSelt : (Rep.Hom.hom
        (B.ihom.obj QZMod ◁ zdualLeftRegular_iso.hom ≫
          B.ihom.obj QZMod ◁ augmentationHom ℤ G ≫ (ρ_ (B.ihom.obj QZMod)).hom))
        (ψ ⊗ₜ[ℤ] φ)
      = (∑ g : G, (show ↑(Rep.leftRegular ℤ G) →ₗ[ℤ] ↑(Rep.trivial ℤ G ℤ) from φ)
            (MonoidAlgebra.single g 1)) • ψ := by
    -- The whisker / `lTensor` / right-unitor collapse is definitional; cross the
    -- `ZDual`/`DB` `ihom` junctions with a single default-transparency `show`.
    rw [show (Rep.Hom.hom
          (B.ihom.obj QZMod ◁ zdualLeftRegular_iso.hom ≫
            B.ihom.obj QZMod ◁ augmentationHom ℤ G ≫ (ρ_ (B.ihom.obj QZMod)).hom))
          ((ψ : ↑(B.ihom.obj QZMod)) ⊗ₜ[ℤ] φ)
        = ((Rep.Hom.hom (augmentationHom ℤ G))
            (zdualLeftRegular_iso.hom.hom
              (show Module.Dual ℤ (Rep.leftRegular ℤ G).V from φ))) • ψ from rfl]
    rw [haugsum]
    -- `aug (zdual φ) = ∑_g (zdual φ) g = ∑_g φ(single g 1)`.
    have hz : ∀ g : G, (zdualLeftRegular_iso.hom.hom
          (show Module.Dual ℤ (Rep.leftRegular ℤ G).V from φ)).coeff g
        = (show ↑(Rep.leftRegular ℤ G) →ₗ[ℤ] ↑(Rep.trivial ℤ G ℤ) from φ)
            (MonoidAlgebra.single g 1) :=
      fun g => zdualLeftRegular_iso_hom_apply _ g
    rw [show (∑ g : G, (zdualLeftRegular_iso.hom.hom
            (show Module.Dual ℤ (Rep.leftRegular ℤ G).V from φ)).coeff g)
          = ∑ g : G, (show ↑(Rep.leftRegular ℤ G) →ₗ[ℤ] ↑(Rep.trivial ℤ G ℤ) from φ)
              (MonoidAlgebra.single g 1) from Finset.sum_congr rfl (fun g _ => hz g)]
  -- LHS reduction.  Abbreviate `w0 := tensorIhom.hom (ψ ⊗ φ) : Hom_ℤ(ℤ[G], D B)`.
  set w0 := (Rep.Hom.hom (tensorIhomTrivialFiniteFree_iso (B.ihom.obj QZMod)
    (Rep.leftRegular ℤ G)).hom) (ψ ⊗ₜ[ℤ] φ) with hw0
  -- Value of `w0` at `q`: the dualizability linear map `dualTensorHom ∘ comm`.
  have hw : ∀ q : (Rep.leftRegular ℤ G),
      (show ↑(Rep.leftRegular ℤ G) →ₗ[ℤ] ↑(B.ihom.obj QZMod) from w0) q
        = (show ↑(Rep.leftRegular ℤ G) →ₗ[ℤ] ↑(Rep.trivial ℤ G ℤ) from φ) q • ψ := by
    intro q
    rw [hw0, show (Rep.Hom.hom (tensorIhomTrivialFiniteFree_iso (B.ihom.obj QZMod)
          (Rep.leftRegular ℤ G)).hom) (ψ ⊗ₜ[ℤ] φ)
        = (tensorIhomTrivialFiniteFree_iso (B.ihom.obj QZMod)
            (Rep.leftRegular ℤ G)).hom.hom.toLinearMap (ψ ⊗ₜ[ℤ] φ) from rfl,
      tensorIhomTrivialFiniteFree_iso_hom_hom_toLinearMap]
    rfl
  -- `m'(b) = b ⊗ ∑_g single g 1` with `m' = (ρ_B)⁻¹ ≫ (B ◁ N_G)`.
  have hmb : ∀ x : ↑B, (Rep.Hom.hom ((ρ_ B).symm.hom ≫ B ◁ normElementHom ℤ G)) x
      = x ⊗ₜ[ℤ] (∑ g : G, MonoidAlgebra.single g (1 : ℤ)) := by
    intro x
    rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Iso.symm_hom,
      Rep.hom_inv_rightUnitor, Rep.hom_whiskerLeft]
    change x ⊗ₜ[ℤ] (normElementHom ℤ G).hom (1 : ℤ)
        = x ⊗ₜ[ℤ] (∑ g : G, MonoidAlgebra.single g (1 : ℤ))
    congr 1
  -- `pre` action: `D(m').hom u = u ∘ m'` (`pre_app_hom_apply`); the `↑(B ⊗ ℤ[G]) →ₗ ℚ/ℤ`
  -- coercion of the compound `u = ihomCurryIso.inv w0` is performed *inside* the lemma
  -- (a clean variable there), avoiding the tensor-`ihom` diamond in fresh `show`s.
  have hpre := pre_app_hom_apply ((ρ_ B).symm.hom ≫ B ◁ normElementHom ℤ G)
    ((MonoidalClosed.ihomCurryIso B (Rep.leftRegular ℤ G) QZMod).inv.hom w0)
  -- Prove the underlying `D B`-element equation off the `b`-application (so the
  -- `MonoidalClosed.ihom B` codomain — which has no direct `FunLike` — never needs to be
  -- applied), re-spelling `D(m')` as `pre m'` (defeq) so `rw [hpre]` fires; then transport
  -- to the `b`-level via `DFunLike.congr_fun` (defeq matches the goal's spellings).
  have hDB : (Rep.Hom.hom ((MonoidalClosed.ihomCurryIso B (Rep.leftRegular ℤ G) QZMod).inv ≫
        (MonoidalClosed.internalHom.flip.obj QZMod).map
          ((ρ_ B).symm.hom ≫ B ◁ normElementHom ℤ G).op)) w0
      = (Rep.Hom.hom (B.ihom.obj QZMod ◁ zdualLeftRegular_iso.hom ≫
          B.ihom.obj QZMod ◁ augmentationHom ℤ G ≫ (ρ_ (B.ihom.obj QZMod)).hom))
          (ψ ⊗ₜ[ℤ] φ) := by
    -- Decompose `C` and re-spell `D(m') = pre m'` at default transparency, so the goal has
    -- consistent `MonoidalClosed.ihom` spelling and `rw [hpre]` fires (no `b` applied here).
    change ((MonoidalClosed.pre
        ((ρ_ B).symm.hom ≫ B ◁ normElementHom ℤ G)).app QZMod).hom.toLinearMap
        ((MonoidalClosed.ihomCurryIso B (Rep.leftRegular ℤ G) QZMod).inv.hom w0) = _
    rw [hpre, hRHSelt]
    refine LinearMap.ext fun b' => ?_
    rw [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap, hmb,
      TensorProduct.tmul_sum, map_sum]
    erw [LinearMap.smul_apply]
    rw [Finset.sum_smul]
    -- Per-`g` pairing: `u (b' ⊗ single g) = (w0 (single g)) b' = φ(single g) • ψ b'`.
    refine Finset.sum_congr rfl (fun g _ => ?_)
    have hc := ihomCurryIso_hom_apply B (Rep.leftRegular ℤ G) QZMod
      ((MonoidalClosed.ihomCurryIso B (Rep.leftRegular ℤ G) QZMod).inv.hom w0)
      (MonoidAlgebra.single g 1) b'
    rw [Rep.hom_inv_apply] at hc
    rw [← hc, hw]
    rfl
  -- Transport the `D B`-element equality to the `b`-level (the composite's junction blocks
  -- `rw` on the goal, but `congrArg` builds the application at default transparency).
  exact congrArg
    (fun z : ↑((MonoidalClosed.internalHom.flip.obj QZMod).obj (Opposite.op B)) =>
      (show ↑B →ₗ[ℤ] ↑QZMod from z) b) hDB

set_option backward.isDefEq.respectTransparency false in
/-- **Character-functor exactness ingredient (kernel presentation)** for the dual
base lemma, negative-shift direction (blueprint `foundations:dim-shift`, dual
clause, tex line ~695). Dual of `ihomShiftDownCokernelIso`. The contravariant
character functor `D X = (Rep.ihom X).obj QZMod` into `ℚ/ℤ` is EXACT (`QZMod`
injective). Applying `D` to the shiftUp SES

  `0 → B →[shiftUpHom B] ind B → shiftUp B → 0`
  (`shiftUpShortComplex_shortExact B`)

therefore yields the SES

  `0 → D(shiftUp B) → D(ind B) →[D(shiftUpHom B)] D B → 0`,

exhibiting `D(shiftUp B)` as a kernel of `D(shiftUpHom B)`. We package this as
the iso `D(shiftUp B) ≅ ker(D(shiftUpHom B))`.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695) -/
noncomputable def ihomShiftUpKernelIso (B : Rep ℤ G) :
    (Rep.ihom (shiftUp B)).obj QZMod
      ≅ kernel ((MonoidalClosed.internalHom.flip.obj QZMod).map (shiftUpHom B).op) :=
  -- The mapped short complex `(shiftUpShortComplex B).op.map D` is short exact
  -- (`ihomQZMod_op_map_shortExact`); its `f` is mono and its `X₁ = D(shiftUp B)`
  -- is the kernel of its `g = D(shiftUpHom B)` (`ShortComplex.Exact.fIsKernel`).
  -- Comparing that limit cone with the canonical `kernel` limit cone gives the
  -- iso; the mapped `g` is definitionally the stated map `D(shiftUpHom B)`
  -- (bridged under the reduced-transparency `isDefEq` option above).
  haveI hSE := ihomQZMod_op_map_shortExact (shiftUpShortComplex_shortExact B)
  haveI := hSE.mono_f
  IsLimit.conePointUniqueUpToIso hSE.exact.fIsKernel
    (limit.isLimit (parallelPair
      ((MonoidalClosed.internalHom.flip.obj QZMod).map (shiftUpHom B).op) 0))

omit [Finite G] in
/-- **Characterizing property of `ihomShiftUpKernelIso`** (blueprint
`foundations:dim-shift`, dual clause, tex line ~695). Dual of
`ihomShiftDownCokernelIso_hom`. Under the kernel comparison iso
`ihomShiftUpKernelIso B`, the canonical kernel inclusion
`kernel.ι (D(shiftUpHom B))` is identified with the dual of the cokernel
projection `cokernel.π (shiftUpHom B) : ind B ⟶ shiftUp B`, i.e. with
`D(cokernel.π (shiftUpHom B)) = (internalHom.flip.obj QZMod).map
(cokernel.π (shiftUpHom B)).op`, which is the `f` of the mapped short complex
`(shiftUpShortComplex B).op.map D`. It is
`IsLimit.conePointUniqueUpToIso_hom_comp` for the two kernel presentations of
`D(shiftUpHom B)` (`hSE.exact.fIsKernel` and the canonical `kernel` limit cone),
since the mapped complex has `f = D(cokernel.π (shiftUpHom B))` and
`g = D(shiftUpHom B)` definitionally. -/
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695)
lemma ihomShiftUpKernelIso_hom (B : Rep ℤ G) :
    (ihomShiftUpKernelIso B).hom
        ≫ kernel.ι ((MonoidalClosed.internalHom.flip.obj QZMod).map (shiftUpHom B).op)
      = (MonoidalClosed.internalHom.flip.obj QZMod).map (cokernel.π (shiftUpHom B)).op := by
  have hSE := ihomQZMod_op_map_shortExact (shiftUpShortComplex_shortExact B)
  have := hSE.mono_f
  exact IsLimit.conePointUniqueUpToIso_hom_comp hSE.exact.fIsKernel
    (limit.isLimit (parallelPair
      ((MonoidalClosed.internalHom.flip.obj QZMod).map (shiftUpHom B).op) 0))
    WalkingParallelPair.zero

-- The character objects `D(ind B)` and `(internalHom.flip.obj QZMod).obj
-- (op (ind B))` are definitionally equal; the `set_option` below lets
-- `kernel.mapIso` see this through `Rep.ihom`'s bundling so that
-- `Iso.refl`/`ihomIndIso` bridge the two presentations directly.
set_option backward.isDefEq.respectTransparency false in
/-- **Dual base lemma (negative-shift direction)**
`shiftDown (Hom(B, ℚ/ℤ)) ≅ Hom(shiftUp B, ℚ/ℤ)` (finite `G`), the shift-down
analogue of `shiftUpBaseIhomIso`. Here `D X = (Rep.ihom X).obj QZMod` is the
character functor into `ℚ/ℤ`.

Proof route (blueprint `foundations:dim-shift`, dual clause, tex line ~695;
mirror of `shiftUpBaseIhomIso`, avoiding the mathematically false `ℚ/ℤ`
self-duality pairings, cf. foundations-6-4-4-3-4):
  - start from the shiftUp SES `0 → B →[shiftUpHom B] ind B → shiftUp B → 0`
    (`shiftUpShortComplex_shortExact B`);
  - apply the contravariant EXACT character functor `D = (Rep.ihom -).obj QZMod`
    (`ℚ/ℤ` is injective, so `Hom(-, ℚ/ℤ)` is exact) to obtain
    `0 → D(shiftUp B) → D(ind B) →[D(shiftUpHom B)] D B → 0`, giving
    `D(shiftUp B) ≅ ker(D(shiftUpHom B))`;
  - rewrite `D(ind B) ≅ ind (D B)` via `ihomIndIso B`, under which
    `D(shiftUpHom B)` becomes the norm map `normHom (D B)` (dual analogue of
    `ihomIndIso_normHom_compat`);
  - hence `ker(D(shiftUpHom B)) ≅ ker(normHom (D B)) = shiftDown (D B)` via
    `kernel.mapIso`.
Proof deferred to foundations-6-4-4-4-1-1.
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695) -/
noncomputable def shiftDownBaseIhomIso (B : Rep ℤ G) :
    shiftDown ((Rep.ihom B).obj QZMod) ≅ (Rep.ihom (shiftUp B)).obj QZMod := by
  -- `shiftDown (D B) = ker(normHom (D B))` by definition. The compatibility
  -- `ihomIndIso_shiftUpHom_compat` identifies this kernel with
  -- `ker(D(shiftUpHom B))` (via `p = (ihomIndIso B).symm : ind (D B) ≅ D(ind B)`),
  -- and `ihomShiftUpKernelIso` identifies `ker(D(shiftUpHom B))` with
  -- `D(shiftUp B)`.
  refine kernel.mapIso (normHom ((Rep.ihom B).obj QZMod))
      ((MonoidalClosed.internalHom.flip.obj QZMod).map (shiftUpHom B).op)
      (ihomIndIso B).symm (Iso.refl _) ?_ ≪≫
    (ihomShiftUpKernelIso B).symm
  -- `w : normHom (D B) ≫ 𝟙 = (ihomIndIso B).inv ≫ D(shiftUpHom B)`; this is
  -- exactly `ihomIndIso_shiftUpHom_compat` read backwards.
  rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
  exact (ihomIndIso_shiftUpHom_compat B).symm

set_option backward.isDefEq.respectTransparency false in
/-- **Compatibility of `shiftDownBaseIhomIso` with the kernel inclusion**
(blueprint `foundations:dim-shift`, dual clause, tex line ~695). Dual/negative-shift
analogue of `ihomShiftDownCokernelIso_hom`, and the base-iso-level fact that
discharges the internal-hom dual short-complex squares of `CFT/Cup/Tate.lean`
(`dualShiftBridgeIsoUp.comm₁₂` / `dualShiftBridgeIso.comm₂₃`).

Under `shiftDownBaseIhomIso B : shiftDown (D B) ≅ D(shiftUp B)`, the kernel
inclusion `kernel.ι (normHom (D B)) : shiftDown (D B) ⟶ ind (D B)` (recall
`shiftDown (D B) = kernel (normHom (D B))`) is identified — through the
stability iso `ihomIndIso B : D(ind B) ≅ ind (D B)` — with the dual of the
shiftUp cokernel projection `cokernel.π (shiftUpHom B) : ind B ⟶ shiftUp B`
(recall `shiftUp B = cokernel (shiftUpHom B)`), i.e. with
`(MonoidalClosed.pre (cokernel.π (shiftUpHom B))).app QZMod`:

  `(shiftDownBaseIhomIso B).inv ≫ kernel.ι (normHom (D B))`
    `= (MonoidalClosed.pre (cokernel.π (shiftUpHom B))).app QZMod ≫ (ihomIndIso B).hom`.

Proof: unfold `shiftDownBaseIhomIso` (`kernel.mapIso` + `.symm`), push through
`kernel.mapIso_inv`/`kernel.lift_ι` so the `kernel.ι` of `D(shiftUpHom B)`
appears, then apply the kernel-presentation compatibility
`ihomShiftUpKernelIso_hom` (which identifies
`(ihomShiftUpKernelIso B).hom ≫ kernel.ι (D(shiftUpHom B))` with
`D(cokernel.π (shiftUpHom B))`); the character functor `D X = (Rep.ihom X).obj
QZMod = (internalHom.flip.obj QZMod).obj X` sends `h.op` to `(pre h).app QZMod`
definitionally. -/
-- blueprint.tex foundations:dim-shift (Prop., dual clause, tex line 695)
lemma shiftDownBaseIhomIso_kernelι_compat (B : Rep ℤ G) :
    (shiftDownBaseIhomIso B).inv ≫ kernel.ι (normHom ((Rep.ihom B).obj QZMod))
      = (MonoidalClosed.pre (cokernel.π (shiftUpHom B))).app QZMod ≫ (ihomIndIso B).hom := by
  unfold shiftDownBaseIhomIso
  simp only [Iso.trans_inv, Iso.symm_inv, kernel.mapIso_inv, Category.assoc, kernel.lift_ι]
  rw [← Category.assoc, ihomShiftUpKernelIso_hom]
  rfl

/-- **Dual clause, negative-shift direction**: `Hom(A, ℚ/ℤ)₋p ≅ Hom(A_p, ℚ/ℤ)`
for all `p ≥ 0` (finite `G`), as a `G`-module isomorphism. Here
`Hom(-, ℚ/ℤ) = (Rep.ihom -).obj` applied to `QZMod`, `(-)₋p = shiftDownIter` is
the negative dimension shift and `(-)_p = shiftUpIter` the positive one. This is
the shift-down analogue of `shiftUpIter_ihom_iso`, obtained by reading the
blueprint's dual clause in the opposite shift direction.
Proof route (mirror of `shiftUpIter_ihom_iso`): duality exchanges `I_G` and `J_G`
and the two shift towers, combining `shiftDownIter_tensorIso` on `Hom(A,ℚ/ℤ)` with
`shiftUpIter_tensorIso` inside `Rep.ihom`, via the tensor–hom adjunction and the
`I_G`/`J_G` duality bridge.
-- blueprint.tex foundations:dim-shift (Prop., dual clause) -/
noncomputable def shiftDownIter_ihom_iso (A : Rep ℤ G) :
    (p : ℕ) → shiftDownIter ((Rep.ihom A).obj QZMod) p ≅
      (Rep.ihom (shiftUpIter A p)).obj QZMod
  -- `p = 0`: `shiftDownIter _ 0` and `shiftUpIter _ 0` are defeq to identity.
  | 0 => Iso.refl _
  -- `p+1`: `shiftDownIter (D A) (p+1) = shiftDown (shiftDownIter (D A) p)`;
  -- transport the IH through `shiftDown` (`shiftDownMapIso`), then apply the dual
  -- base lemma `shiftDownBaseIhomIso` to land on
  -- `D (shiftUp (shiftUpIter A p)) = D (shiftUpIter A (p+1))`.
  | (p + 1) =>
    shiftDownMapIso (shiftDownIter_ihom_iso A p) ≪≫
      shiftDownBaseIhomIso (shiftUpIter A p)

end TensorIdentifications

section WholeGroupShift

/-!
### Whole-group dimension-shift isomorphisms and `p`-torsion transport

The isomorphisms `tateShiftUpStepIso` / `tateShiftUpIso` above are stated over an
arbitrary subgroup `H ⊆ G` (via `Rep.res H.subtype`). Several chapters (e.g.
Triviality's `p`-elementary criterion, and the Duality part) need the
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
/-- If `p · N = 0` and `f : M ⟶ N` is (underlying-)surjective then `p · M`-image
covers `N`, so `p · N = 0` propagates from `M`. -/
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
    change (p : ℤ) • x g = 0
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

/-- **Projection-formula strength isomorphism** `Ind_G(A) ⊗ B ≅ Ind_G(A ⊗ B)`
(finite `G`), the untwisted natural map `(x ⊗ b)(σ) = x(σ) ⊗ b`, i.e. Mathlib's
`TensorProduct.piLeft`, checked `G`-equivariant. This is the same equivalence
underlying `isInduced_ind_tensor`, packaged as a named iso so its interaction
with the norm map can be recorded.
-- blueprint.tex foundations:ind-tensor-finite (Remark) / tn:duality-QZ (Case i=0) -/
lemma piLeft_tmul_apply [DecidableEq G] (A B : Rep.{v} k G) (x : G → A.V) (b : B.V) (τ : G) :
    TensorProduct.piLeft k B.V (fun _ : G => A.V) (x ⊗ₜ[k] b) τ = x τ ⊗ₜ[k] b := by
  simp only [TensorProduct.piLeft, LinearEquiv.trans_apply, TensorProduct.comm_tmul,
    TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, LinearEquiv.piCongrRight_apply]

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
    -- `↑E` and `E` print alike but are not syntactically equal; `show` installs the
    -- spelling `hE` is stated in.
    change E (((indRep A) g) x ⊗ₜ[k] (B.ρ g) b) τ = ((indRep (A ⊗ B)) g) (E (x ⊗ₜ[k] b)) τ
    rw [hE (indRep A g x) (B.ρ g b) τ, indRep_apply, indRep_apply, hE x b (g⁻¹ * τ),
      Rep.tensor_ρ]
    simp [Representation.tprod_apply, TensorProduct.map_tmul]
  exact Rep.mkIso (Representation.Equiv.mk E he)

@[simp] lemma indTensorRightIso_hom_tmul (A B : Rep.{v} k G) (x : G → A.V) (b : B.V)
    (τ : G) :
    ((indTensorRightIso A B).hom.hom (x ⊗ₜ[k] b)) τ = x τ ⊗ₜ[k] b := by
  classical
  change (TensorProduct.piLeft k B.V (fun _ : G => A.V) (x ⊗ₜ[k] b)) τ = x τ ⊗ₜ[k] b
  exact piLeft_tmul_apply A B x b τ

set_option backward.isDefEq.respectTransparency false in
/-- **Norm naturality**: `Ind_G(f) ≫ ν = ν ≫ f`. The norm map `ν` sums a
function's values, and `Ind_G(f)` post-composes with `f`, so both sides send
`x` to `∑_σ f(x σ) = f(∑_σ x σ)` (`map_sum`).
-- blueprint.tex foundations:dim-shift (Prop.) -/
lemma indMap_comp_normHom {A B : Rep.{v} k G} (f : A ⟶ B) :
    indMap f ≫ normHom B = normHom A ≫ f := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  ext x
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
    LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap,
    normHom_hom_apply, indMap_hom_apply, map_sum]

set_option backward.isDefEq.respectTransparency false in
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

end CFT.Foundations

