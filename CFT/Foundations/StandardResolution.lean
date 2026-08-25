/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.RepresentationTheory.Homological.Resolution
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.Additive
import Mathlib.RepresentationTheory.Homological.Resolution
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Foundations: the standard resolution `X^•(G, A)` as a cochain complex of `Rep k G`

For a group `G` and a `G`-module `A`, the *standard (bar) resolution*
`X^•(G, A)` is the cochain complex of `G`-modules with term
`X^n = Map(G^{n+1}, A)` carrying the diagonal `G`-action
`(σ · x)(τ₀,…,τₙ) = σ · x(σ⁻¹τ₀,…,σ⁻¹τₙ)` and coboundary
`(d x)(τ₀,…,τ_{n+1}) = Σ_i (-1)^i x(τ₀,…,τ̂_i,…,τ_{n+1})`.
-- blueprint.tex foundations:cor ("Build" remark) / foundations:ind-acyclic

Rather than re-deriving these differentials by hand, we obtain `X^•(G, A)` by
applying the contravariant internal-hom functor `(- ⟶ A)` (Mathlib's
`MonoidalClosed.internalHom` for `Rep k G`) to Mathlib's projective bar/standard
resolution `Rep.standardComplex k G` of the trivial module `k`
(`Mathlib/RepresentationTheory/Homological/Resolution.lean`): its degree-`n`
term is `k[G^{n+1}] = Rep.ofMulAction k G (Fin (n+1) → G)`, and
`X^n = (Rep.ihom (k[G^{n+1}])).obj A ≅ Map(G^{n+1}, A)` with the diagonal
action, the coboundary being the transpose of the bar differential.

## Contents

* `standardCochain A : CochainComplex (Rep k G) ℕ` — the complex `X^•(G, A)`
  (built here).
* `standardCochain_X` — the identification of the degree-`n` term with the
  diagonal-action internal hom `Map(G^{n+1}, A)`.

The remaining deliverables of `foundations-8-3-4-1-1-1` are split off into
dependent child tasks (definitions/constructions built on `standardCochain`):

* the augmentation `standardAug A : A ⟶ (standardCochain A).X 0` (the "constant
  map" `a ↦ (τ₀ ↦ a)`, transpose of the resolution's augmentation `ε : k[G] → k`)
  and exactness of `0 → A → X^0 → X^1 → ⋯` — child `foundations-8-3-4-1-1-1-1`;
* the load-bearing fixed-point identification `standardCochainInvariantsIso A` of
  `(X^•)^G` with `groupCohomology.inhomogeneousCochains A`, via the
  homogeneous↔inhomogeneous dictionary
  `y(σ₁,…,σₙ) = x(1, σ₁, σ₁σ₂, …, σ₁⋯σₙ)` — child `foundations-8-3-4-1-1-1-2`.

## Reuse

* `Rep.standardComplex` / `Rep.barResolution` (Mathlib) — the bar resolution.
* `MonoidalClosed.internalHom` / `Rep.ihom` (Mathlib) — the internal hom.
* `groupCohomology.inhomogeneousCochains` (Mathlib) — the target of the
  fixed-point identification.
* `Rep.invariantsFunctor k G` (Mathlib) — the `G`-invariants functor.
-/

open CategoryTheory MonoidalClosed MonoidalCategory CategoryTheory.Limits

namespace CFT.Foundations

universe u

/-- The underlying linear map of the internal-hom precomposition morphism
`(MonoidalClosed.pre f).app A : Map(X, A) ⟶ Map(Y, A)` (for `f : Y ⟶ X` in `Rep k G`)
is precomposition with `f`: it sends a linear map `x : X → A` to `x ∘ f`. This is the
`Rep`-level computation of `pre` extracted from `MonoidalClosed.uncurry_pre`. -/
theorem preApp_apply {k G : Type u} [CommRing k] [Group G]
    {X Y : Rep k G} (f : Y ⟶ X) (A : Rep k G) (x : X.V →ₗ[k] A.V) :
    ((MonoidalClosed.pre f).app A).hom.toLinearMap x = x ∘ₗ f.hom.toLinearMap := rfl

open Representation.linHom in
/-- Naturality of `invariantsEquivRepHom`: taking `G`-invariants of the internal-hom
precomposition morphism `(pre f).app A` corresponds, under `invariantsEquivRepHom`, to
precomposition of equivariant maps with `f`. This is the compatibility that makes the
termwise identifications `standardCochainInvariantsTermIso` intertwine the two differentials. -/
theorem invariantsEquivRepHom_naturality {k G : Type u} [CommRing k] [Group G]
    {X Y : Rep k G} (f : Y ⟶ X) (A : Rep k G)
    (v : (Representation.linHom X.ρ A.ρ).invariants) :
    invariantsEquivRepHom Y A
        (((Rep.invariantsFunctor k G).map ((MonoidalClosed.pre f).app A)).hom v)
      = f ≫ invariantsEquivRepHom X A v := by
  ext z
  simp only [invariantsEquivRepHom_apply]
  rfl

variable {k G : Type u} [CommRing k] [Group G]

/-- The contravariant internal-hom bifunctor on `Rep k G`, packaged concretely: on objects
it is Mathlib's `Rep.ihom`, on morphisms it is precomposition (`LinearMap.lcomp`).

This is *definitionally* `MonoidalClosed.internalHom` (`ihomFunctor_eq_internalHom` below is
`rfl`), so it is a drop-in replacement and every fact stated in terms of `MonoidalClosed.pre`
transfers unchanged. The point is the display form: `MonoidalClosed.pre` is defined as a
conjugate of adjunctions (`conjugateEquiv (ihom.adjunction _) (ihom.adjunction _) _`), which
`simp`/`rw` cannot see through, forcing `erw` and defeq flags at every differential. Here the
action on morphisms *is* precomposition syntactically.

TODO: this belongs upstream in the `Rep` namespace — Mathlib makes `Rep.ihom` functorial in
the target but offers no contravariant packaging in the source, and `ModuleCat` has the
analogous concrete bridge (`ModuleCat.monoidalClosed_pre_app`) while `Rep` has none. -/
@[implicit_reducible]
noncomputable def ihomFunctor : (Rep.{u} k G)ᵒᵖ ⥤ Rep.{u} k G ⥤ Rep.{u} k G where
  obj X := Rep.ihom X.unop
  map {X Y} f :=
    { app := fun A => Rep.ofHom ⟨LinearMap.lcomp k A.V f.unop.hom.toLinearMap, fun g => by
        ext x y
        simp [Representation.IntertwiningMap.toLinearMap_apply, ← Rep.hom_comm_apply]⟩
      naturality := fun A B g => by ext; rfl }
  map_id X := by ext; rfl
  map_comp f g := by ext; rfl

/-- The concrete packaging is definitionally Mathlib's abstract one. -/
theorem ihomFunctor_eq_internalHom :
    (ihomFunctor : (Rep.{u} k G)ᵒᵖ ⥤ _) = MonoidalClosed.internalHom (C := Rep.{u} k G) := rfl

/-- The contravariant internal-hom functor `(- ⟶ A) : (Rep k G)ᵒᵖ ⥤ Rep k G`,
sending `k[G^{n+1}]` to `Map(G^{n+1}, A)`. -/
noncomputable abbrev ihomInto (A : Rep k G) : (Rep k G)ᵒᵖ ⥤ Rep k G :=
  ihomFunctor.flip.obj A

attribute [local implicit_reducible] Rep.ihom

/-- The contravariant internal-hom functor preserves zero morphisms (precomposing
with the zero map gives the zero map), so it may be applied termwise to a
(co)chain complex. -/
noncomputable instance (A : Rep k G) : (ihomInto A).PreservesZeroMorphisms where
  map_zero X Y := by
    simp only [Functor.flip_obj_obj, ihomFunctor, Functor.flip_obj_map, unop_zero,
      Rep.zero_hom, Representation.IntertwiningMap.zero_toLinearMap]
    ext; simp

/-- The standard (bar) resolution `X^•(G, A) : CochainComplex (Rep k G) ℕ`
of a `G`-module `A`, with term `X^n = Map(G^{n+1}, A)` (the diagonal-action
internal hom `(Rep.ihom (k[G^{n+1}])).obj A`) and the standard alternating-sum
coboundary. Obtained as `Hom(barResolution, A)`: the contravariant internal-hom
functor applied to the opposite of Mathlib's `Rep.standardComplex k G`.
-- blueprint.tex foundations:cor ("Build" remark) -/
noncomputable def standardCochain (A : Rep k G) : CochainComplex (Rep k G) ℕ :=
  ((ihomInto A).mapHomologicalComplex _).obj (Rep.standardComplex k G).op

/-- The degree-`n` term of `X^•(G, A)` is the diagonal-action internal hom
`(Rep.ihom (k[G^{n+1}])).obj A ≅ Map(G^{n+1}, A)`, where
`k[G^{n+1}] = Rep.standardComplex.X n ≅ Rep.ofMulAction k G (Fin (n+1) → G)`.
-- blueprint.tex foundations:cor ("Build" remark) -/
theorem standardCochain_X (A : Rep k G) (n : ℕ) :
    (standardCochain A).X n = (Rep.ihom ((Rep.standardComplex k G).X n)).obj A :=
  rfl

@[simps]
def _root_.Representation.trivialLinHomSelf {M} [AddCommGroup M] [Module k M]
    (ρ : Representation k G M) :
    ((Representation.trivial k G k).linHom ρ).Equiv ρ where
  toFun f := f 1
  map_add' := by simp
  map_smul' := by simp
  isIntertwining' g := by ext; simp
  invFun a := {
    toFun k := k • a
    map_add' := by simp [add_smul]
    map_smul' := by simp [mul_smul]
  }
  left_inv x := by ext; simp
  right_inv _ := by simp

variable (A) in
abbrev _root_.Rep.unitIsoSelf : ((Rep.trivial k G k).ihom.obj A) ≅ A :=
  Rep.mkIso (Representation.trivialLinHomSelf A.ρ)

/-- The differential of `X^•(G, A)` is the transpose of the bar differential.

`standardCochain` is assembled by `mapHomologicalComplex` at shape `(ComplexShape.down ℕ).symm`,
which is definitionally but not syntactically `up ℕ`; this `rfl` bridge puts the differential in
the form `rw`/`simp` can match. -/
@[simp] theorem standardCochain_d (A : Rep k G) (i j : ℕ) :
    (standardCochain A).d i j = (ihomInto A).map ((Rep.standardComplex k G).d j i).op := rfl

/-- The augmentation `A ⟶ X^0(G, A)`, the "constant map" `a ↦ (τ₀ ↦ a)`.

It is the transpose of the bar resolution's augmentation
`ε : k[G] → k` (`Rep.standardComplex.ε`, whose codomain `Rep.trivial k G k`
is the monoidal unit `𝟙_ (Rep k G)`): we apply the contravariant internal-hom
functor `ihomInto A` to `ε.op`, landing in
`(ihomInto A).obj (op (𝟙_ (Rep k G))) = (ihom (𝟙_ (Rep k G))).obj A`, and
precompose with the unit isomorphism `MonoidalClosed.unitIsoSelf`.
The data is honest (no `sorry`).
-- blueprint.tex foundations:cor ("Build" remark) / foundations:ind-acyclic -/
noncomputable def standardAug (A : Rep k G) : A ⟶ (standardCochain A).X 0 :=
  (Rep.unitIsoSelf A).inv ≫ (ihomInto A).map (Rep.standardComplex.ε k G).op

/--
error: Tactic `rfl` failed: The left-hand side
  (Rep.standardComplex k G).X 0
is not definitionally equal to the right-hand side
  Rep.ofMulAction k G (Fin 1 → G)

k G : Type u
inst✝¹ : CommRing k
inst✝ : Group G
⊢ (Rep.standardComplex k G).X 0 = Rep.ofMulAction k G (Fin 1 → G)
-/
#guard_msgs in
example : HomologicalComplex.X (HomologicalComplex.op (Rep.standardComplex k G)) 0 =
    Opposite.op (Rep.ofMulAction k G (Fin 1 → G)) := by
  rw [HomologicalComplex.op_X, Opposite.op.injEq]
  with_implicit rfl

unif_hint where ⊢ HomologicalComplex.X (HomologicalComplex.op (Rep.standardComplex k G)) 0 ≟
  Opposite.op (Rep.ofMulAction k G (Fin 1 → G)) in
-- unif_hint (A : Rep k G) where ⊢ @CategoryTheory.Functor.map (Rep k G)ᵒᵖ Category.opposite (Rep k G) Rep.instCategory (ihomInto A)
--     ((HomologicalComplex.op (Rep.standardComplex k G)).X 0) ≟
--   @CategoryTheory.Functor.map (Rep k G)ᵒᵖ Category.opposite (Rep k G) Rep.instCategory (ihomInto A)
--     (Opposite.op (Rep.ofMulAction k G (Fin 1 → G))) in
-- unif_hint (A : Rep k G) where ⊢ @CategoryTheory.Functor.map (Rep k G)ᵒᵖ Category.opposite (Rep k G) Rep.instCategory (ihomInto A)
--   ((HomologicalComplex.op (Rep.standardComplex k G)).X 0) ((HomologicalComplex.op (Rep.standardComplex k G)).X 1) ≟
--   @CategoryTheory.Functor.map (Rep k G)ᵒᵖ Category.opposite (Rep k G) Rep.instCategory (ihomInto A)
--   (Opposite.op (Rep.ofMulAction k G (Fin 1 → G))) ((HomologicalComplex.op (Rep.standardComplex k G)).X 1) in
-- unif_hint (A : Rep k G) where ⊢ @CategoryTheory.Functor.map (Rep k G)ᵒᵖ Category.opposite (Rep k G) Rep.instCategory (ihomInto A)
--   ((HomologicalComplex.op (Rep.standardComplex k G)).X 0) ((HomologicalComplex.op (Rep.standardComplex k G)).X 1)
--   (HomologicalComplex.d (HomologicalComplex.op (Rep.standardComplex k G)) 0 1) ≟
--   @CategoryTheory.Functor.map (Rep k G)ᵒᵖ Category.opposite (Rep k G) Rep.instCategory (ihomInto A)
--   (Opposite.op (Rep.ofMulAction k G (Fin 1 → G))) ((HomologicalComplex.op (Rep.standardComplex k G)).X 1)
--   (HomologicalComplex.d (HomologicalComplex.op (Rep.standardComplex k G)) 0 1) in
-- Load-bearing: `h2` below holds by `rfl`, but only once these three unfold.  This replaces
-- the file-level `set_option backward.isDefEq.respectTransparency false` that used to guard
-- this proof: it names exactly which constants may unfold instead of disabling the
-- transparency discipline wholesale.
attribute [local implicit_reducible] HomologicalComplex.op Rep.standardComplex
  classifyingSpaceUniversalCover standardCochain standardAug in
/-- The augmentation composed with the first coboundary vanishes: this is the
transpose of `Rep.standardComplex.d_comp_ε` (`d 1 0 ≫ ε = 0`) under the
contravariant internal-hom functor.
-- blueprint.tex foundations:cor ("Build" remark) -/
theorem standardAug_comp_d (A : Rep k G) :
    standardAug A ≫ (standardCochain A).d 0 1 = 0 := by
  have hz : (Rep.standardComplex.ε k G).op ≫ ((Rep.standardComplex k G).d 1 0).op = 0 :=
    congrArg Quiver.Hom.op (Rep.standardComplex.d_comp_ε k G)
  have h2 : standardAug A ≫ (standardCochain A).d 0 1
      = (Rep.unitIsoSelf A).inv ≫ (ihomInto A).map ((Rep.standardComplex.ε k G).op ≫
        ((Rep.standardComplex k G).d 1 0).op) := rfl
  rw [h2, hz, Functor.map_zero, comp_zero]

  -- erw [key, Limits.comp_zero]

/-- The augmented short complex `A ⟶ X^0 ⟶ X^1` at the base of the augmented
standard resolution `0 → A → X^0 → X^1 → ⋯`. -/
noncomputable def standardAugShortComplex (A : Rep k G) :
    CategoryTheory.ShortComplex (Rep k G) :=
  CategoryTheory.ShortComplex.mk _ _ (standardAug_comp_d A)

-- The exactness assertions `standardAug_mono`, `standardAugShortComplex_exact` and
-- `standardCochain_exactAt` are proved in `section Exactness` below, after the
-- ModuleCat-level acyclicity infrastructure they reflect through `forget₂`.

open Representation.linHom in
/-- Termwise identification of the invariants of the standard cochain complex with the
degree-`n` module of the (bar-resolution) linear Yoneda complex `Hom_{Rep}(k[Gⁿ], A)`.

The invariants of the diagonal-action internal hom `Map(G^{n+1}, A) = (X^n)` are exactly the
`G`-equivariant maps `k[G^{n+1}] ⟶ A` (Mathlib's `invariantsEquivRepHom`); the bar↔standard
comparison `barComplex.isoStandardComplex` then transports these to `Hom_{Rep}(k[Gⁿ], A)`.
-- blueprint.tex foundations:cor (fixed-point identification, remark following `foundations:cor`) -/
noncomputable def standardCochainInvariantsTermIso (A : Rep k G) (n : ℕ) :
    (((Rep.invariantsFunctor k G).mapHomologicalComplex _).obj (standardCochain A)).X n ≅
      ((Rep.barComplex k G).linearYonedaObj k A).X n :=
  (Representation.linHom.invariantsEquivRepHom ((Rep.standardComplex k G).X n) A).toModuleIso ≪≫
    (Linear.homCongr k
      (((HomologicalComplex.eval (Rep k G) _ n).mapIso
        (Rep.barComplex.isoStandardComplex k G)).symm) (Iso.refl A)).toModuleIso

set_option backward.isDefEq.respectTransparency false in
/-- The load-bearing fixed-point identification: the `G`-invariants of the standard resolution
`X^•(G, A)` form the inhomogeneous cochain complex computing group cohomology,
`((X^•)^G ≅ groupCohomology.inhomogeneousCochains A`, via the homogeneous↔inhomogeneous
dictionary `y(σ₁,…,σₙ) = x(1, σ₁, σ₁σ₂, …, σ₁⋯σₙ)`.

Built by taking `G`-invariants of `X^•` termwise (`standardCochainInvariantsTermIso`, i.e. the
invariants of the diagonal internal hom are the equivariant maps out of the bar resolution) and
composing with Mathlib's `inhomogeneousCochainsIso`. The termwise maps are honest isomorphisms;
the compatibility of the differentials (a single naturality square) is deferred.
-- blueprint.tex foundations:cor (fixed-point identification, remark following `foundations:cor`) -/
noncomputable def standardCochainInvariantsIso (A : Rep k G) :
    ((Rep.invariantsFunctor k G).mapHomologicalComplex _).obj (standardCochain A) ≅
      groupCohomology.inhomogeneousCochains A :=
  HomologicalComplex.Hom.isoOfComponents (standardCochainInvariantsTermIso A)
    (fun i j _ => by
      refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
      -- have hd : (standardCochain A).d i j
      --     = (MonoidalClosed.pre ((Rep.standardComplex k G).d j i)).app A := rfl
      have comm := (Rep.barComplex.isoStandardComplex k G).hom.comm j i
      simp only [standardCochainInvariantsTermIso, ChainComplex.linearYonedaObj_d,
        Functor.mapHomologicalComplex_obj_d, Iso.trans_hom, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, LinearEquiv.coe_coe]
      -- `erw`: `Linear.leftComp_apply` is `rfl`, but the `Linear k (Rep k G)` instance path in
      -- the goal (produced by `ChainComplex.linearYonedaObj_d`) differs from the one the lemma
      -- statement elaborates to, so `rw`/`simp`/`dsimp` all fail to match. See TechDebt.md.
      erw [Linear.leftComp_apply]
      have key := invariantsEquivRepHom_naturality ((Rep.standardComplex k G).d j i) A v
      erw [key, LinearEquiv.coe_coe, LinearEquiv.coe_coe, Linear.homCongr_apply,
        Linear.homCongr_apply]
      simp only [Iso.refl_hom, Category.comp_id, Iso.symm_inv, Functor.mapIso_hom,
        HomologicalComplex.eval_map]
      conv_rhs => rw [← Category.assoc, comm]
      rw [Category.assoc]
      rfl) ≪≫
    (groupCohomology.inhomogeneousCochainsIso A).symm

section Exactness

/-- The `ModuleCat k` contravariant internal-hom functor `Hom_k(-, B)` preserves
zero morphisms, so it may be applied termwise to a (co)chain complex. -/
noncomputable instance (B : ModuleCat.{u} k) :
    ((MonoidalClosed.internalHom (C := ModuleCat.{u} k)).flip.obj B).PreservesZeroMorphisms where
  map_zero X Y := by
    change (MonoidalClosed.pre (0 : Y.unop ⟶ X.unop)).app B = 0
    simp only [MonoidalClosed.pre, Functor.map_zero]
    rfl

/-- Natural iso identifying `forget₂` of the contravariant internal-hom functor
`ihomInto A` on `(Rep k G)ᵒᵖ` with the `ModuleCat k` internal hom
`Hom_k(-, forget₂ A)` precomposed with `forget₂.op`.

Underlying observation: the underlying `k`-module of `(Rep.ihom X).obj A` is
`Representation.linHom X.ρ A.ρ = (X →ₗ[k] A)`, which is exactly the `ModuleCat`
internal hom `Hom_k(forget₂ X, forget₂ A) = ModuleCat.of k (forget₂ X ⟶ forget₂ A)`.
The component iso is `ModuleCat.homLinearEquiv` (bundled homs ≃ₗ linear maps); the
naturality square compares `preApp_apply` (`x ↦ x ∘ₗ f`) on the `Rep` side with
`ModuleCat.monoidalClosed_pre_app` on the `ModuleCat` side.
-- blueprint.tex foundations:cor ("Build" remark) / foundations:ind-acyclic -/
noncomputable def ihomInto_forget₂_natIso (A : Rep k G) :
    ihomInto A ⋙ forget₂ (Rep k G) (ModuleCat k) ≅
      (forget₂ (Rep k G) (ModuleCat k)).op ⋙
        (MonoidalClosed.internalHom (C := ModuleCat k)).flip.obj
          ((forget₂ (Rep k G) (ModuleCat k)).obj A) :=
  NatIso.ofComponents
    (fun X => (ModuleCat.homLinearEquiv
      (M := (forget₂ (Rep k G) (ModuleCat k)).obj X.unop)
      (N := (forget₂ (Rep k G) (ModuleCat k)).obj A)).toModuleIso.symm)
    (by
      intro X Y f
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      apply (ModuleCat.homLinearEquiv (R := k) (S := k)).injective
      ext y
      rfl)

/-- The induced iso of cochain complexes of `ModuleCat k` between `forget₂` of the
internal-hom cochain complex `standardCochain A` and the complex obtained by
applying `Hom_k(-, forget₂ A)` termwise to `forget₂ (Rep.standardComplex k G)`
(opposite-ified). Obtained from `ihomInto_forget₂_natIso` via
`NatIso.mapHomologicalComplex` and naturality of `mapHomologicalComplex`.
-- blueprint.tex foundations:cor ("Build" remark) / foundations:ind-acyclic -/
noncomputable def standardCochain_forget₂_iso (A : Rep k G) :
    ((forget₂ (Rep k G) (ModuleCat k)).mapHomologicalComplex _).obj (standardCochain A) ≅
      (((MonoidalClosed.internalHom (C := ModuleCat k)).flip.obj
            ((forget₂ (Rep k G) (ModuleCat k)).obj A)).mapHomologicalComplex _).obj
        (((forget₂ (Rep k G) (ModuleCat k)).mapHomologicalComplex _).obj
          (Rep.standardComplex k G)).op :=
  (NatIso.mapHomologicalComplex (ihomInto_forget₂_natIso A) _).app
    (Rep.standardComplex k G).op

/-- The contravariant internal-hom functor `Hom_k(-, B)` on `ModuleCat k` is
additive: precomposition is additive in the map argument. This is what lets us
transport homotopies (and hence the bar resolution's contracting homotopy)
through it. -/
noncomputable instance internalHomFlip_additive (B : ModuleCat.{u} k) :
    ((MonoidalClosed.internalHom (C := ModuleCat.{u} k)).flip.obj B).Additive where
  map_add {X Y f g} := by
    change (MonoidalClosed.pre (f + g).unop).app B
        = (MonoidalClosed.pre f.unop).app B + (MonoidalClosed.pre g.unop).app B
    rw [ModuleCat.monoidalClosed_pre_app, ModuleCat.monoidalClosed_pre_app,
      ModuleCat.monoidalClosed_pre_app]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    simp only [ModuleCat.hom_ofHom, ModuleCat.hom_add,
      LinearMap.comp_apply, unop_add, ModuleCat.hom_add]
    change (ModuleCat.homLinearEquiv.symm) _ = (ModuleCat.homLinearEquiv.symm) _ +
      (ModuleCat.homLinearEquiv.symm) _
    rw [← map_add]
    congr 1
    ext y
    simp [LinearMap.lcomp]

/-- The opposite of a homotopy equivalence of homological complexes, valued in the
opposite category. Turns a `HomotopyEquiv C D` (in `V`) into a
`HomotopyEquiv C.op D.op` (in `Vᵒᵖ`, with the reversed complex shape). -/
noncomputable def homotopyEquivOp {V : Type*} [Category.{u} V] [Preadditive V]
    {ι : Type} {c : ComplexShape ι} {C D : HomologicalComplex V c}
    (e : HomotopyEquiv C D) : HomotopyEquiv C.op D.op where
  hom := (HomologicalComplex.opFunctor V c).map e.inv.op
  inv := (HomologicalComplex.opFunctor V c).map e.hom.op
  homotopyHomInvId := Homotopy.op e.homotopyHomInvId
  homotopyInvHomId := Homotopy.op e.homotopyInvHomId

/-- Abbreviation for the contravariant `ModuleCat k` internal-hom functor
`Hom_k(-, forget₂ A)` used to transport the bar resolution's homotopy. -/
noncomputable abbrev homInto (A : Rep k G) : (ModuleCat.{u} k)ᵒᵖ ⥤ ModuleCat.{u} k :=
  (MonoidalClosed.internalHom (C := ModuleCat.{u} k)).flip.obj
    ((forget₂ (Rep k G) (ModuleCat k)).obj A)

/-- Transport of Mathlib's `Rep.standardComplex.forget₂ToModuleCatHomotopyEquiv`
through the additive contravariant functor `Hom_k(-, forget₂ A)`, precomposed with
`standardCochain_forget₂_iso` on the left. This exhibits `forget₂(standardCochain A)`
as homotopy-equivalent to `Hom_k((forget₂ (Rep.trivial k G k))[0], forget₂ A)`, i.e.
the single complex `Hom_k(k, forget₂ A)` in degree 0 — the pre-unit-iso form of the
augmented acyclicity. -/
noncomputable def standardCochain_forget₂_homotopyEquivRaw (A : Rep k G) :
    HomotopyEquiv
      (((forget₂ (Rep k G) (ModuleCat k)).mapHomologicalComplex _).obj (standardCochain A))
      (((homInto A).mapHomologicalComplex (ComplexShape.down ℕ).symm).obj
        (((ChainComplex.single₀ (ModuleCat k)).obj
          ((forget₂ (Rep k G) (ModuleCat k)).obj (Rep.trivial k G k))).op)) :=
  let e := Rep.standardComplex.forget₂ToModuleCatHomotopyEquiv k G
  let em := (homInto A).mapHomotopyEquiv (homotopyEquivOp e)
  (HomotopyEquiv.ofIso (standardCochain_forget₂_iso A)).trans em

/-- The unit identification `Hom_k(forget₂ (Rep.trivial k G k), forget₂ A) ≅ forget₂ A`
in `ModuleCat k`: the underlying `k`-module of the degree-0 term of the transported
complex is `k →ₗ[k] forget₂ A`, canonically `forget₂ A` (`LinearMap.ringLmapEquivSelf`). -/
noncomputable def homIntoTrivialIso (A : Rep k G) :
    (homInto A).obj (Opposite.op ((forget₂ (Rep k G) (ModuleCat k)).obj (Rep.trivial k G k)))
      ≅ (forget₂ (Rep k G) (ModuleCat k)).obj A :=
  (ModuleCat.homLinearEquiv (R := k) (S := k)
    (M := (forget₂ (Rep k G) (ModuleCat k)).obj (Rep.trivial k G k))
    (N := (forget₂ (Rep k G) (ModuleCat k)).obj A)).toModuleIso ≪≫
    (LinearMap.ringLmapEquivSelf k k
      ((forget₂ (Rep k G) (ModuleCat k)).obj A)).toModuleIso

/-- The transported single complex `Hom_k((forget₂ trivial)[0], forget₂ A)` is the
single complex `(forget₂ A)[0]`: componentwise `homIntoTrivialIso` at degree 0 and
the zero object elsewhere. -/
noncomputable def transportedSingleIso (A : Rep k G) :
    ((homInto A).mapHomologicalComplex (ComplexShape.down ℕ).symm).obj
        (((ChainComplex.single₀ (ModuleCat k)).obj
          ((forget₂ (Rep k G) (ModuleCat k)).obj (Rep.trivial k G k))).op)
      ≅ (CochainComplex.single₀ (ModuleCat k)).obj ((forget₂ (Rep k G) (ModuleCat k)).obj A) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => match i with
      | 0 => homIntoTrivialIso A
      | (n+1) =>
          IsZero.iso
            ((homInto A).map_isZero
              (IsZero.op (HomologicalComplex.isZero_single_obj_X (c := ComplexShape.down ℕ)
                0 _ (n+1) (by simp))))
            (HomologicalComplex.isZero_single_obj_X (c := ComplexShape.up ℕ) 0 _ (n+1) (by simp)))
    (by
      rintro i j hij
      have hj : j ≠ 0 := by
        simp only [ComplexShape.symm_Rel, ComplexShape.down_Rel] at hij; omega
      exact (HomologicalComplex.isZero_single_obj_X (c := ComplexShape.up ℕ) 0
        ((forget₂ (Rep k G) (ModuleCat k)).obj A) j hj).eq_of_tgt _ _)

/-- **Transported acyclicity of the augmented standard resolution (ModuleCat level).**
Applying the additive contravariant internal-hom functor `Hom_k(-, forget₂ A)` to the
bar resolution's `k`-linear contracting homotopy equivalence
(`Rep.standardComplex.forget₂ToModuleCatHomotopyEquiv`) exhibits `forget₂(standardCochain A)`
as homotopy-equivalent to the single complex `(forget₂ A)[0]`. This is the ModuleCat-level
homotopy equivalence underlying the exactness of `0 → A → X⁰ → X¹ → ⋯`.
-- blueprint.tex foundations:cor ("Build" remark) / foundations:ind-acyclic -/
noncomputable def standardCochain_forget₂_homotopyEquiv (A : Rep k G) :
    HomotopyEquiv
      (((forget₂ (Rep k G) (ModuleCat k)).mapHomologicalComplex _).obj (standardCochain A))
      ((CochainComplex.single₀ (ModuleCat k)).obj ((forget₂ (Rep k G) (ModuleCat k)).obj A)) :=
  (standardCochain_forget₂_homotopyEquivRaw A).trans
    (HomotopyEquiv.ofIso (transportedSingleIso A))

set_option backward.isDefEq.respectTransparency false in
/-- Degree-0 compatibility: the degree-0 component of the transported homotopy
equivalence's inverse (the single-complex-into-complex direction) is `forget₂` of
the augmentation `standardAug A`. This is the ModuleCat transpose of Mathlib's
`Rep.standardComplex.forget₂ToModuleCatHomotopyEquiv_f_0_eq`.
-- blueprint.tex foundations:cor ("Build" remark) / foundations:ind-acyclic -/
theorem standardCochain_forget₂_homotopyEquiv_inv_f_zero (A : Rep k G) :
    (standardCochain_forget₂_homotopyEquiv A).inv.f 0
      = (forget₂ (Rep k G) (ModuleCat k)).map (standardAug A) := by
  simp only [standardCochain_forget₂_homotopyEquiv, HomotopyEquiv.trans,
    standardCochain_forget₂_homotopyEquivRaw, HomotopyEquiv.ofIso,
    Functor.mapHomotopyEquiv_inv, HomologicalComplex.comp_f]
  rw [transportedSingleIso]
  simp only [HomologicalComplex.Hom.isoOfComponents_inv_f]
  rw [Functor.mapHomologicalComplex_map_f]
  simp only [homotopyEquivOp, HomologicalComplex.opFunctor_map_f, Quiver.Hom.unop_op]
  rw [Rep.standardComplex.forget₂ToModuleCatHomotopyEquiv_f_0_eq]
  rw [standardCochain_forget₂_iso]
  simp only [Iso.app_inv, NatIso.mapHomologicalComplex, NatTrans.mapHomologicalComplex]
  rw [standardAug, Functor.map_comp]
  simp only [homIntoTrivialIso, homInto, ihomInto_forget₂_natIso, ihomInto,
    NatIso.ofComponents_inv_app, Iso.trans_inv, Iso.symm_inv]
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Functor.flip_obj_map,
    MonoidalClosed.internalHom_map, ModuleCat.monoidalClosed_pre_app]
  rfl

/-- (a) The degree-0 augmentation `forget₂ (standardAug A)` is a split mono in
`ModuleCat k`: it is the degree-0 component of the inverse of the transported
homotopy equivalence, and the homotopy `inv ≫ hom ~ 𝟙` gives (in degree 0, where
both the differentials and the previous term vanish) an actual retraction
`hom.f 0`.
-- blueprint.tex foundations:cor ("Build" remark) / foundations:ind-acyclic -/
theorem standardAug_forget₂_mono (A : Rep k G) :
    Mono ((forget₂ (Rep k G) (ModuleCat k)).map (standardAug A)) := by
  rw [← standardCochain_forget₂_homotopyEquiv_inv_f_zero]
  have hc := (standardCochain_forget₂_homotopyEquiv A).homotopyInvHomId.comm 0
  have hsplit : (standardCochain_forget₂_homotopyEquiv A).inv.f 0 ≫
      (standardCochain_forget₂_homotopyEquiv A).hom.f 0 = 𝟙 _ := by
    have hd : (dNext 0)
        (standardCochain_forget₂_homotopyEquiv A).homotopyInvHomId.hom = 0 := by
      rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 0 1 by simp),
        HomologicalComplex.single_obj_d, zero_comp]
    have hp : (prevD 0)
        (standardCochain_forget₂_homotopyEquiv A).homotopyInvHomId.hom = 0 :=
      prevD_eq_zero _ 0 (by simp)
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f, hd, hp,
      zero_add, zero_add] at hc
    exact hc
  have hsm : IsSplitMono ((standardCochain_forget₂_homotopyEquiv A).inv.f 0) :=
    ⟨⟨(standardCochain_forget₂_homotopyEquiv A).hom.f 0, hsplit⟩⟩
  exact hsm.mono

/-- (b) Exactness at degree 0: `ker d⁰ = im (forget₂ standardAug)`. The
augmented short complex `A → X⁰ → X¹` becomes exact after applying
`forget₂ (Rep k G) (ModuleCat k)`.
-- blueprint.tex foundations:cor ("Build" remark) / foundations:ind-acyclic -/
theorem standardAugShortComplex_forget₂_exact (A : Rep k G) :
    ((standardAugShortComplex A).map (forget₂ (Rep k G) (ModuleCat k))).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x₂ hx₂
  -- Work with the cocycle typed as a degree-0 element of the transported complex
  -- `C := forget₂ (standardCochain A)`, so the homotopy morphisms apply cleanly.
  -- `C.X 0 = forget₂ (X⁰) = S.X₂` and `C.d 0 1 = forget₂ (d⁰) = S.g` definitionally.
  suffices key : ∀ (y : (((forget₂ (Rep k G) (ModuleCat k)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (standardCochain A)).X 0),
      (((forget₂ (Rep k G) (ModuleCat k)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (standardCochain A)).d 0 1 y = 0 →
      (forget₂ (Rep k G) (ModuleCat k)).map (standardAug A)
        ((standardCochain_forget₂_homotopyEquiv A).hom.f 0 y) = y by
    exact ⟨(standardCochain_forget₂_homotopyEquiv A).hom.f 0 x₂, key x₂ hx₂⟩
  intro y hy
  -- The retraction `hom.f 0` sends a cocycle back to a preimage under the
  -- augmentation: from the contracting homotopy `hom ≫ inv ~ 𝟙` in degree 0, with
  -- `inv.f 0 = forget₂ (standardAug A)`.
  have hcomm := (standardCochain_forget₂_homotopyEquiv A).homotopyHomInvId.comm 0
  have hp : (prevD 0) (standardCochain_forget₂_homotopyEquiv A).homotopyHomInvId.hom = 0 :=
    prevD_eq_zero _ 0 (by simp)
  rw [hp, add_zero, HomologicalComplex.id_f, HomologicalComplex.comp_f,
    standardCochain_forget₂_homotopyEquiv_inv_f_zero A] at hcomm
  -- The goal is the degree-0 composite `hom.f 0 ≫ forget₂ (standardAug A)` applied
  -- to `y`, which `hcomm` rewrites to `dNext 0 hom + 𝟙`.
  refine (ConcreteCategory.congr_hom hcomm y).trans ?_
  -- goal: `(dNext 0 hom + 𝟙) y = y`; the `dNext` term vanishes on the cocycle `y`.
  have hdn : (dNext 0 (standardCochain_forget₂_homotopyEquiv A).homotopyHomInvId.hom) y = 0 := by
    rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 0 1 by simp), ModuleCat.comp_apply, hy, map_zero]
  simp only [ModuleCat.hom_add, LinearMap.add_apply, hdn, zero_add, ModuleCat.id_apply]

/-- (c) Exactness in positive degrees: the transported complex
`forget₂ (standardCochain A)` is exact at every `n ≥ 1`, since it is
homotopy-equivalent (hence quasi-isomorphic) to the complex `(forget₂ A)[0]`
concentrated in degree 0.
-- blueprint.tex foundations:cor ("Build" remark) / foundations:ind-acyclic -/
theorem standardCochain_forget₂_exactAt (A : Rep k G) (n : ℕ) (hn : 1 ≤ n) :
    (((forget₂ (Rep k G) (ModuleCat k)).mapHomologicalComplex _).obj
      (standardCochain A)).ExactAt n := by
  have := (standardCochain_forget₂_homotopyEquiv A).quasiIsoAt_hom n
  rw [exactAt_iff_of_quasiIsoAt (standardCochain_forget₂_homotopyEquiv A).hom n]
  exact HomologicalComplex.exactAt_single_obj _ 0 _ n (by omega)

/-- The augmentation is a monomorphism: `A` embeds into `X^0 = Map(G, A)` as the
constant maps, i.e. `0 → A → X^0` is exact.
-- blueprint.tex foundations:cor ("Build" remark) / foundations:ind-acyclic -/
theorem standardAug_mono (A : Rep k G) : Mono (standardAug A) := by
  -- `forget₂ (Rep k G) (ModuleCat k)` is faithful, hence reflects monos (instance
  -- `reflectsMonomorphisms_of_faithful`); apply it to the ModuleCat-level (split)
  -- mono `forget₂ (standardAug A)`.
  exact (forget₂ (Rep k G) (ModuleCat k)).mono_of_mono_map (standardAug_forget₂_mono A)

/-- Exactness at `X^0`: `ker (d⁰) = im (standardAug)`, the first exactness
assertion of the augmented resolution `0 → A → X^0 → X^1 → ⋯`. Obtained by
transporting the `k`-linear contracting homotopy of the bar resolution through
the internal-hom functor.
-- blueprint.tex foundations:cor ("Build" remark) / foundations:ind-acyclic -/
theorem standardAugShortComplex_exact (A : Rep k G) :
    (standardAugShortComplex A).Exact := by
  -- `forget₂ (Rep k G) (ModuleCat k)` is an exact faithful functor, so it reflects
  -- `ShortComplex.Exact`; reflect the ModuleCat-level degree-0 exactness back.
  rw [← ShortComplex.exact_map_iff_of_faithful (standardAugShortComplex A)
    (forget₂ (Rep k G) (ModuleCat k))]
  exact standardAugShortComplex_forget₂_exact A

/-- Exactness of the augmented standard resolution in positive degrees:
`ker (dⁿ) = im (dⁿ⁻¹)` for `n ≥ 1`. Together with `standardAug_mono` and
`standardAugShortComplex_exact` this expresses that `0 → A → X^0 → X^1 → ⋯` is
exact, i.e. `X^•(G, A)` is a resolution of `A`. Obtained by transporting the
`k`-linear contracting homotopy of Mathlib's bar/standard resolution
(`Rep.standardResolution` / `Rep.barResolution`) through `ihomInto A`.
-- blueprint.tex foundations:cor ("Build" remark) / foundations:ind-acyclic -/
theorem standardCochain_exactAt (A : Rep k G) (n : ℕ) (hn : 1 ≤ n) :
    (standardCochain A).ExactAt n := by
  -- Reflect the ModuleCat-level positive-degree exactness through the exact faithful
  -- functor `forget₂`, using that `ExactAt` unfolds to `Exact` of the short complex
  -- `sc n`, and that `sc n` of the transported complex is `(sc n).map forget₂`.
  rw [HomologicalComplex.exactAt_iff,
    ← ShortComplex.exact_map_iff_of_faithful ((standardCochain A).sc n)
      (forget₂ (Rep k G) (ModuleCat k))]
  have h := standardCochain_forget₂_exactAt A n hn
  rw [HomologicalComplex.exactAt_iff] at h
  exact h

end Exactness

end CFT.Foundations
