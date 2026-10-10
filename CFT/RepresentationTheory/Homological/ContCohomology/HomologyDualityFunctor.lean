/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.CharacterDual

public import CFT.RepresentationTheory.Homological.ContCohomology.Homology

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.Additive

/-!
# Part 7: `Hom(-, ℚ/ℤ)` commutes with homology (`Hⁱ(dual C) ≅ (Hᵢ C)*`)

This module formalises the *last step* of the proof of the cohomology–homology
duality proposition `profinite-cohom:homology-duality` of the blueprint
(`\label{profinite-cohom:homology-duality}`):

> Since `ℚ/ℤ` is injective (`ContinuousCohomology.baer_addCircle`), the exact
> contravariant functor `Hom(-, ℚ/ℤ)` commutes with homology.

Concretely, for a chain complex `C` of `ℤ`-modules we produce a natural
isomorphism
\[ H^i\bigl(\mathrm{Hom}(C_\bullet, \mathbb{Q}/\mathbb{Z})\bigr)
      \;\cong\; \bigl(H_i(C_\bullet)\bigr)^\ast
      = \mathrm{CharacterModule}\,(H_i(C_\bullet)). \]

## Contents

* `ContinuousCohomology.charModuleFunctor` — the contravariant
  character-module functor `Hom(-, ℚ/ℤ) : (ModuleCat ℤ)ᵒᵖ ⥤ ModuleCat ℤ`,
  `M ↦ CharacterModule M`, built from Mathlib's `CharacterModule.dual`.
* `ContinuousCohomology.homDualHomologyIso` — for a chain complex `C` of
  `ℤ`-modules, the natural isomorphism
  `Hⁱ(charModuleFunctor-dual of C) ≅ CharacterModule (Hᵢ C)`.
* `ContinuousCohomology.groupHomologyDualIso` — the specialisation to the
  (inhomogeneous chains) complex of `A : Rep ℤ G`, so the right-hand side is
  `CharacterModule (groupHomology A i)`.

## Proof strategy (blueprint)

`Hom(-, ℚ/ℤ) = CharacterModule` is exact because `ℚ/ℤ = AddCircle (1 : ℚ)` is an
injective (divisible) `ℤ`-module (`ContinuousCohomology.baer_addCircle`;
Mathlib's `CharacterModule.dual_surjective_of_injective`). An exact functor
`preserves homology`, hence commutes with taking homology of a complex; combined
with `HomologicalComplex.homologyOp` (`Hⁱ(C.op) ≅ op(Hᵢ(C))`) this yields the
displayed isomorphism. The exactness/`PreservesHomology` input and the homology
commutation are deferred to the proof child `profinite-cohom-1-5-3-1-3-1`.

## Reuse

`CharacterModule` and `CharacterModule.dual` (Mathlib), the injectivity of
`ℚ/ℤ` (`baer_addCircle` from `profinite-cohom-1-5-1`), `HomologicalComplex.op`
and `HomologicalComplex.homologyOp` (Mathlib `Algebra.Homology.Opposite`), and
`Functor.mapHomologicalComplex`.
-/

@[expose] public section

open CategoryTheory Limits

namespace ContinuousCohomology

/-- The contravariant **character-module functor** `Hom(-, ℚ/ℤ)`, sending a
`ℤ`-module `M` to its character module `CharacterModule M = Hom_ℤ(M, ℚ/ℤ)` and a
map `f` to Mathlib's `CharacterModule.dual f` (`L ↦ L ∘ f`). This is the exact
contravariant functor applied to the tensored standard resolution in the
proof of `profinite-cohom:homology-duality`. -/
-- blueprint.tex profinite-cohom:homology-duality (the functor `Hom(-, ℚ/ℤ)`)
noncomputable def charModuleFunctor : (ModuleCat ℤ)ᵒᵖ ⥤ ModuleCat ℤ where
  obj M := ModuleCat.of ℤ (CharacterModule (M.unop : Type))
  map {_ _} f := ModuleCat.ofHom (CharacterModule.dual f.unop.hom)
  map_id M := by
    apply ModuleCat.hom_ext
    ext φ a
    rfl
  map_comp {M N O} f g := by
    apply ModuleCat.hom_ext
    ext φ a
    rfl

-- Transparent wrapper (functor literal: `obj = ModuleCat.of ∘ CharacterModule`,
-- `map = CharacterModule.dual`), tagged rather than declared at each consumer.
attribute [implicit_reducible] charModuleFunctor

/-- `charModuleFunctor` preserves zero morphisms (`dual 0 = 0`), so it can be
applied levelwise to homological complexes via `Functor.mapHomologicalComplex`. -/
instance : charModuleFunctor.PreservesZeroMorphisms where
  map_zero M N := by
    apply ModuleCat.hom_ext
    ext φ
    change CharacterModule.dual ((0 : M ⟶ N).unop).hom φ = 0
    simp only [unop_zero, ModuleCat.hom_zero, CharacterModule.dual_zero]
    -- The remaining goal `0 φ = 0` lives on the functor's carrier
    -- `↑(charModuleFunctor.obj M)`, where `LinearMap.zero_apply` no longer fires
    -- (post-bump `backward.isDefEq.respectTransparency`); it is definitional.
    rfl

/-- `charModuleFunctor` is **additive**: `dual (f + g) = dual f + dual g`. This is
needed to apply it levelwise to homological complexes and to talk about the
homology of the dualized complex. -/
instance : charModuleFunctor.Additive where
  map_add := by
    intro M N f g
    apply ModuleCat.hom_ext
    dsimp only [charModuleFunctor, ModuleCat.hom_ofHom, ModuleCat.hom_add]
    refine LinearMap.ext fun φ => AddMonoidHom.ext fun a => ?_
    exact map_add φ (f.unop.hom a) (g.unop.hom a)

/-- **Contravariant exactness of `Hom(-, ℚ/ℤ)` at the module level.** If
`A --f--> B --g--> C` is exact (`Function.Exact f g`), then the dual sequence
`C⋆ --dual g--> B⋆ --dual f--> A⋆` is exact. The only non-formal step is the
middle exactness, which uses that `ℚ/ℤ = AddCircle (1 : ℚ)` is an injective
(`Module.Baer`) `ℤ`-module (`baer_addCircle`): a character `φ : B⋆` killed by
`f` vanishes on `range f = ker g`, hence factors through `range g ⊆ C`, and the
resulting character on `range g` extends to `C` by injectivity of `ℚ/ℤ`. -/
-- blueprint.tex profinite-cohom:homology-duality ("ℚ/ℤ injective ⇒ Hom(-,ℚ/ℤ) exact")
-- Long proof (~50 lines; rule 7). Necessary? Yes: it is the two inclusions of an exactness
-- statement, and the hard direction is a Baer/injectivity extension argument (`Module.Baer`
-- for `ℚ/ℤ`) that has to build the extension by hand from `Function.Exact f g`. Lemma to
-- extract? The general fact — `Hom(-, ℚ/ℤ)` is exact — is Mathlib's `CharacterModule` theory
-- (`baer_addCircle`), used here; only its `Function.Exact`-to-`Function.Exact` packaging is
-- local, and it is used by the `preservesHomology` instance below. No circularity.
theorem characterModule_dual_exact {A B C : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module ℤ A] [Module ℤ B] [Module ℤ C]
    {f : A →ₗ[ℤ] B} {g : B →ₗ[ℤ] C} (h : Function.Exact f g) :
    Function.Exact (CharacterModule.dual g) (CharacterModule.dual f) := by
  -- `φ` regarded as a `ℤ`-linear map into `ℚ/ℤ` (over the ambient `Module ℤ B`)
  intro φ
  constructor
  · -- `dual f φ = 0` ⇒ `φ = dual g ψ` for some `ψ : C⋆`
    intro hφ
    let φL : B →ₗ[ℤ] AddCircle (1 : ℚ) :=
      { toFun := φ
        map_add' := map_add φ
        map_smul' := fun r x => by simpa using map_intCast_smul φ ℤ ℤ r x }
    -- `φ` vanishes on `ker g = range f`
    have hker : LinearMap.ker g ≤ LinearMap.ker φL := by
      rw [h.linearMap_ker_eq]
      rintro _ ⟨a, rfl⟩
      change φL (f a) = 0
      have := DFunLike.congr_fun hφ a
      simp only [CharacterModule.dual_apply] at this
      exact this
    -- factor `φ` through `B ⧸ ker g`, which embeds `ℤ`-linearly into `C` via `g`
    let φbar := (LinearMap.ker g).liftQ φL hker
    let ι := (LinearMap.ker g).liftQ g le_rfl
    have hιapp : ∀ x, ι ((LinearMap.ker g).mkQ x) = g x := fun x => by
      change (LinearMap.ker g).liftQ g le_rfl ((LinearMap.ker g).mkQ x) = g x
      rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
    have hι : Function.Injective ι := by
      intro a b hab
      obtain ⟨x, rfl⟩ := (LinearMap.ker g).mkQ_surjective a
      obtain ⟨y, rfl⟩ := (LinearMap.ker g).mkQ_surjective b
      have hgxy : g x = g y := by rw [← hιapp x, ← hιapp y]; exact hab
      simp only [Submodule.mkQ_apply, Submodule.Quotient.eq, LinearMap.mem_ker, map_sub,
        sub_eq_zero, hgxy]
    -- extend `φbar` along the injection `ι` (injectivity of `ℚ/ℤ`); the
    -- `AddMonoidHom` form of Baer extension avoids `ℤ`-module diamonds on `B ⧸ ker g`
    obtain ⟨ψ, hψ⟩ := baer_addCircle.extension_property_addMonoidHom
      ι.toAddMonoidHom hι φbar.toAddMonoidHom
    refine ⟨ψ, ?_⟩
    ext b
    change ψ (g b) = φ b
    have hιb := hιapp b
    have h1 := DFunLike.congr_fun hψ ((LinearMap.ker g).mkQ b)
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
      hιb] at h1
    rw [h1]
    change (LinearMap.ker g).liftQ φL hker ((LinearMap.ker g).mkQ b) = φ b
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
    rfl
  · -- `φ = dual g ψ` ⇒ `dual f φ = 0`
    rintro ⟨ψ, rfl⟩
    ext a
    change ψ (g (f a)) = 0
    rw [h.apply_apply_eq_zero a, map_zero]

/-- **Exactness of `Hom(-, ℚ/ℤ)`** (`profinite-cohom:homology-duality`): since
`ℚ/ℤ` is an injective `ℤ`-module (`baer_addCircle`), the contravariant functor
`Hom(-, ℚ/ℤ) = charModuleFunctor` preserves homology. Proof: a functor that
sends short exact-at-the-middle sequences to exact sequences preserves homology
(`Functor.preservesHomology_of_map_exact`); the exactness of the image is the
module-level statement `characterModule_dual_exact` transported through
`ShortComplex.unop` and `ShortComplex.moduleCat_exact_iff`. -/
-- blueprint.tex profinite-cohom:homology-duality ("since ℚ/ℤ is injective, Hom(-, ℚ/ℤ) is exact")
instance charModuleFunctor_preservesHomology : charModuleFunctor.PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (fun S hS => by
    have hunop : Function.Exact (S.g.unop.hom) (S.f.unop.hom) := by
      have h1 := hS.unop
      rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at h1
      simp only [ShortComplex.unop_f, ShortComplex.unop_g] at h1
      rw [LinearMap.exact_iff]
      exact h1.symm
    have hdual := characterModule_dual_exact hunop
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    exact (hdual x).mp hx)

/-- **`Hom(-, ℚ/ℤ)` commutes with homology** (last step of the proof of
`profinite-cohom:homology-duality`): for a chain complex `C` of `ℤ`-modules and
`i : ℕ`, the `i`-th cohomology of the dualized complex
`Hom(C_\bullet, ℚ/ℤ)` is naturally isomorphic to the character-module dual of
the `i`-th homology of `C`.

Faithful to the blueprint step "the exact contravariant functor `Hom(-, ℚ/ℤ)`
commutes with homology". The dualized complex is
`(charModuleFunctor.mapHomologicalComplex _).obj C.op` — apply `Hom(-, ℚ/ℤ)`
levelwise to the opposite complex `C.op`, turning the chain complex `C` into a
cochain complex. -/
-- blueprint.tex profinite-cohom:homology-duality
noncomputable def homDualHomologyIso (C : ChainComplex (ModuleCat ℤ) ℕ) (i : ℕ) :
    ((charModuleFunctor.mapHomologicalComplex _).obj C.op).homology i ≅
      ModuleCat.of ℤ (CharacterModule (C.homology i : Type)) :=
  -- `Hⁱ(F(C.op))` is computed by the `i`-th short complex `(C.op.sc i).map F`,
  -- whose homology is `F(homology of C.op.sc i) = F(C.op.homology i)` since `F`
  -- preserves homology (`ShortComplex.mapHomologyIso`); then `homologyOp`
  -- identifies `C.op.homology i` with `op (C.homology i)`, and
  -- `F.obj (op (C.homology i))` is definitionally `CharacterModule (C.homology i)`.
  (C.op.sc i).mapHomologyIso charModuleFunctor ≪≫
    charModuleFunctor.mapIso (C.homologyOp i) ≪≫ Iso.refl _

/-- Specialisation of `homDualHomologyIso` to group homology: for a finite group
`G`, `A : Rep ℤ G` and `i : ℕ`, the `i`-th cohomology of the dualized complex of
inhomogeneous chains of `A` is naturally isomorphic to
`CharacterModule (groupHomology A i)`.

This is the shape used to assemble `cohomologyHomologyDuality`
(`profinite-cohom-1-5-3-1-4`): applied to the coinvariant/inhomogeneous-chains
complex `((P•⊗A)_G)`, the right-hand side becomes the character-module dual of
`groupHomology A i`. Since `groupHomology A i` is *definitionally*
`(groupHomology.inhomogeneousChains A).homology i`, the isomorphism is exactly
`homDualHomologyIso` at that complex. -/
-- blueprint.tex profinite-cohom:homology-duality
noncomputable def groupHomologyDualIso {G : Type} [Group G] (A : Rep ℤ G) (i : ℕ) :
    ((charModuleFunctor.mapHomologicalComplex _).obj
        (groupHomology.inhomogeneousChains A).op).homology i ≅
      ModuleCat.of ℤ (CharacterModule (groupHomology A i : Type)) :=
  homDualHomologyIso (groupHomology.inhomogeneousChains A) i

end ContinuousCohomology
