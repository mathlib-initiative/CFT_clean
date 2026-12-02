/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.HMinusTwo

public import CFT.RepresentationTheory.Homological.TateCohomology.Transfer


/-!
# Foundations: naturality of the finite-level duality `H²(G, ℤ)* ≅ Gᵃᵇ`

This module scaffolds the naturality (in the finite group) of the finite-level
Pontryagin duality
`TateCohomology.hTwoZDualIsoAbelianization`
(`CFT/Foundations/HMinusTwo.lean`). It states the main naturality square and the
intermediate squares its assembly needs, leaving every proof as `sorry`
(discharged by the sibling tasks `foundations-14-3-4-3-1-1-2 … -5`).

## Hom shape

We fix an **arbitrary group homomorphism `φ : A →* B` between finite groups** (not
a specialization to quotient projections). Mathlib's `groupCohomology.map` /
`cochainsMap` are defined for any `f : G →* H` together with a representation
morphism `res f A ⟶ B`, and the quotient projection `G/U ↠ G/K` that the
downstream task `foundations-14-3-4-3-2` needs is the special case
`φ = QuotientGroup.map …`. Working with a general `φ` keeps functoriality
(`groupCohomology.map_comp`, `CharacterModule.dual_comp`,
`Group.Abelianization.map_comp`) directly available.

## Variance

`groupCohomology.map φ ψ n : Hⁿ(B, ·) ⟶ Hⁿ(A, ·)` is **contravariant** in the
group (`A →* B` induces `H²(B) → H²(A)`), so:

* the induced map on `H²(-, ℤ)` and on `H¹(-, ℚ/ℤ)` runs `B → A` (inflation);
* the induced map on `CharacterModule (H²(-))` runs `A → B` (dual of the above,
  `CharacterModule.dual`, is contravariant, so `dual ∘ (B→A) : A → B`);
* `Additive (Group.Abelianization.map φ)` runs `A → B`.

Thus both routes of the main square go from `CharacterModule (H²(A))` /
`Additive (Ab A)` on the left to the `B` versions on the right.

## Reuse

`build` node. Consumes `groupCohomology.map` / `cochainsMap`
(Mathlib `RepresentationTheory/Homological/GroupCohomology/Functoriality.lean`),
`CharacterModule.dual` / `.congr` (Mathlib `Algebra/Module/CharacterModule.lean`),
`Group.Abelianization.map` / `MonoidHom.toAdditive`, and the finite-level isos
`hTwoZIsoHOneQModZ`, `hOneQModZIsoHom`, `characterModuleReflexive`,
`qModAddCircleEquiv`, `hTwoZDualIsoAbelianization` from
`TateCohomology.HMinusTwo`. No object is redefined.
-/

@[expose] public section

open CategoryTheory

namespace TateCohomology

universe u

-- Route P (p15-finite-refactor-1): hypothesis-binder [Fintype _]->[Finite _];
-- any enumeration required by a Mathlib API is supplied locally via
-- Fintype.ofFinite (proof-irrelevance defeq).

variable {A B : Type} [Group A] [Group B] [Finite A] [Finite B] (φ : A →* B)

/-! ## Coefficient morphisms for inflation along `φ`

For a trivial `B`-module `M`, its restriction `res φ (Rep.trivial ℤ B M)` along
`φ : A →* B` is again the trivial `A`-module on `M` (the action factors through the
constant `1`), so the identity linear map is a representation morphism
`res φ (Rep.trivial ℤ B M) ⟶ Rep.trivial ℤ A M`. This is the coefficient datum
required by `groupCohomology.map` to build inflation for the *trivial* modules
`ℤ` and `ℚ/ℤ`. -/

/-- The identity-on-`M` coefficient morphism `res φ (trivial B M) ⟶ trivial A M`
for a trivial module `M`, used to build inflation along `φ`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), naturality — inflation coefficient
-- `@[implicit_reducible]`: transparent wrapper, `Rep.ofHom` of the identity linear map.
@[implicit_reducible]
noncomputable def trivialResHom (M : Type) [AddCommGroup M] [Module ℤ M] :
    Rep.res φ (Rep.trivial ℤ B M) ⟶ Rep.trivial ℤ A M :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩

/-! ## Induced maps (making the squares typecheck) -/

/-- Inflation `H²(B, ℤ) → H²(A, ℤ)` along `φ` (contravariant), `groupCohomology.map`
for the trivial module `ℤ`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), naturality — H²(-,ℤ) inflation
-- `@[implicit_reducible]`: transparent wrapper, a single `groupCohomology.map` application.
@[implicit_reducible]
noncomputable def hTwoZInduced :
    groupCohomology (Rep.trivial ℤ B ℤ) 2 ⟶ groupCohomology (Rep.trivial ℤ A ℤ) 2 :=
  groupCohomology.map φ (trivialResHom φ ℤ) 2

/-- Inflation `H¹(B, ℚ/ℤ) → H¹(A, ℚ/ℤ)` along `φ` (contravariant), `groupCohomology.map`
for the trivial module `ℚ/ℤ = QZMod`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), naturality — H¹(-,ℚ/ℤ) inflation
-- `@[implicit_reducible]`: transparent wrapper, a single `groupCohomology.map` application.
@[implicit_reducible]
noncomputable def hOneQZInduced :
    groupCohomology (QZMod (G := B)) 1 ⟶ groupCohomology (QZMod (G := A)) 1 :=
  groupCohomology.map φ (trivialResHom φ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})) 1

/-- The `ℤ`-linear map `Additive (Ab A) → Additive (Ab B)` induced by
`Group.Abelianization.map φ` (covariant). -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), naturality — abelianization
-- `@[implicit_reducible]`: transparent wrapper,
-- `(MonoidHom.toAdditive (Group.Abelianization.map φ)).toIntLinearMap`.
@[implicit_reducible]
noncomputable def abMapLin :
    Additive (Group.Abelianization A) →ₗ[ℤ] Additive (Group.Abelianization B) :=
  (MonoidHom.toAdditive (Group.Abelianization.map φ)).toIntLinearMap

/-- The abelianization map as a `ModuleCat ℤ` morphism (the bottom edge of the main
square). -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), naturality — abelianization (ModuleCat)
-- `@[implicit_reducible]`: transparent wrapper, `ModuleCat.ofHom (abMapLin φ)`.
@[implicit_reducible]
noncomputable def abMap :
    ModuleCat.of ℤ (Additive (Group.Abelianization A)) ⟶
      ModuleCat.of ℤ (Additive (Group.Abelianization B)) :=
  ModuleCat.ofHom (abMapLin φ)

/-- The induced map on the character modules of `H²(-,ℤ)`, `CharacterModule.dual`
of `hTwoZInduced` (covariant: `A → B`); the top edge of the main square. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), naturality — dual of H²
-- `@[implicit_reducible]`: transparent wrapper,
-- `ModuleCat.ofHom (CharacterModule.dual (hTwoZInduced φ).hom)`.
@[implicit_reducible]
noncomputable def charDualInduced :
    ModuleCat.of ℤ (CharacterModule (groupCohomology (Rep.trivial ℤ A ℤ) 2)) ⟶
      ModuleCat.of ℤ (CharacterModule (groupCohomology (Rep.trivial ℤ B ℤ) 2)) :=
  ModuleCat.ofHom (CharacterModule.dual (hTwoZInduced φ).hom)

/-- Precomposition `Hom(Ab B, ℚ/ℤ) → Hom(Ab A, ℚ/ℤ)` with `abMapLin φ`
(contravariant), the induced map on the `Hom`-presentation `hOneQModZIsoHom` lands
in. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), naturality — Hom(Ab -, ℚ/ℤ)
-- `@[implicit_reducible]`: transparent wrapper,
-- `ModuleCat.ofHom (LinearMap.lcomp ℤ _ (abMapLin φ))`.
@[implicit_reducible]
noncomputable def homQZInduced :
    ModuleCat.of ℤ (Additive (Group.Abelianization B) →ₗ[ℤ] (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})) ⟶
      ModuleCat.of ℤ (Additive (Group.Abelianization A) →ₗ[ℤ] (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})) :=
  ModuleCat.ofHom (LinearMap.lcomp ℤ _ (abMapLin φ))

/-- The induced map on the character modules of the abelianizations,
`CharacterModule.dual` of `abMapLin φ` (contravariant: `CM(Ab B) → CM(Ab A)`). -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), naturality — dual of abelianization
-- `@[implicit_reducible]`: transparent wrapper, `CharacterModule.dual (abMapLin φ)`.
@[implicit_reducible]
noncomputable def charAbInduced :
    CharacterModule (Additive (Group.Abelianization B)) →ₗ[ℤ]
      CharacterModule (Additive (Group.Abelianization A)) :=
  CharacterModule.dual (abMapLin φ)

/-! ## The `toChar` reshuffle (coefficient bookkeeping)

Re-exposes the `let`-bound isomorphism used inside `hTwoZDualIsoAbelianization`:
`(Ab G →ₗ[ℤ] ℚ/ℤ) ≃ₗ CharacterModule (Ab G)`, transporting `ℚ/ℤ` to
`AddCircle (1 : ℚ)` (`qModAddCircleEquiv`) and identifying `→ₗ[ℤ]` with `→+`
(`addMonoidHomLequivInt`). -/

/-- The `ℤ`-linear reshuffle `(Ab G →ₗ[ℤ] ℚ/ℤ) ≃ₗ CharacterModule (Ab G)` used in
`hTwoZDualIsoAbelianization`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), naturality — ℚ/ℤ coefficient reshuffle
-- `@[implicit_reducible]`: transparent wrapper, a `LinearEquiv.trans` of two named Mathlib
-- equivalences (`LinearEquiv.congrRight qModAddCircleEquiv`, `(addMonoidHomLequivInt ℤ).symm`).
@[implicit_reducible]
noncomputable def toCharEquiv (G : Type) [Group G] [Finite G] :
    (Additive (Group.Abelianization G) →ₗ[ℤ] (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})) ≃ₗ[ℤ]
      CharacterModule (Additive (Group.Abelianization G)) :=
  (LinearEquiv.congrRight qModAddCircleEquiv).trans (addMonoidHomLequivInt ℤ).symm

omit [Finite A] [Finite B] in
/-- `abMap φ` applied to an element is `abMapLin φ` applied to it. -/
theorem abMap_apply (y : ModuleCat.of ℤ (Additive (Group.Abelianization A))) :
    abMap φ y = abMapLin φ y := rfl

omit [Finite A] [Finite B] in
/-- `charDualInduced φ` applied to a character is its `CharacterModule.dual`
along `hTwoZInduced φ`. -/
theorem charDualInduced_apply
    (x : ModuleCat.of ℤ (CharacterModule (groupCohomology (Rep.trivial ℤ A ℤ) 2))) :
    charDualInduced φ x = CharacterModule.dual (hTwoZInduced φ).hom x := rfl

omit [Finite A] [Finite B] in
/-- `charAbInduced φ` is `CharacterModule.dual (abMapLin φ)` pointwise. -/
theorem charAbInduced_apply (c : CharacterModule (Additive (Group.Abelianization B))) :
    charAbInduced φ c = CharacterModule.dual (abMapLin φ) c := rfl

/-! ## Intermediate naturality squares (proofs deferred)

Each square below is stated so its two composites have matching source and target,
and each proof is deferred to the sibling task that discharges it. The assembly
task `foundations-14-3-4-3-1-1-5` glues these into the main square. -/

/-- The morphism of short complexes of cochain complexes
`(qSES B).map (cochainsFunctor ℤ B) ⟶ (qSES A).map (cochainsFunctor ℤ A)`
induced by the group homomorphism `φ : A →* B` and the identity coefficient
morphisms `trivialResHom φ`. Its three components are `cochainsMap φ (trivialResHom φ M)`
for `M = ℤ, ℚ, ℚ/ℤ`. This realises the change-of-group map on the whole SES
`0 → ℤ → ℚ → ℚ/ℤ → 0`, so that `groupCohomology.δ` is natural along it. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), SES change-of-group morphism
noncomputable def qSESCochainsMap :
    (qSES B).map (groupCohomology.cochainsFunctor ℤ B) ⟶
      (qSES A).map (groupCohomology.cochainsFunctor ℤ A) where
  τ₁ := groupCohomology.cochainsMap φ (trivialResHom φ ℤ)
  τ₂ := groupCohomology.cochainsMap φ (trivialResHom φ ℚ)
  τ₃ := groupCohomology.cochainsMap φ (trivialResHom φ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}))
  comm₁₂ := rfl
  comm₂₃ := rfl

omit [Finite A] [Finite B] in
/-- The first component of `qSESCochainsMap φ` is the cochain map on `ℤ`. -/
theorem qSESCochainsMap_τ₁ :
    (qSESCochainsMap φ).τ₁ = groupCohomology.cochainsMap φ (trivialResHom φ ℤ) := rfl

omit [Finite A] [Finite B] in
/-- The third component of `qSESCochainsMap φ` is the cochain map on `ℚ/ℤ`. -/
theorem qSESCochainsMap_τ₃ :
    (qSESCochainsMap φ).τ₃ =
      groupCohomology.cochainsMap φ (trivialResHom φ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})) := rfl

/-- **Naturality of `hTwoZIsoHOneQModZ` in the group.** The connecting-map iso
`H²(-,ℤ) ≅ H¹(-,ℚ/ℤ)` commutes with inflation along `φ`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), naturality of δ (hTwoZIsoHOneQModZ)
theorem hTwoZIsoHOneQModZ_naturality :
    (hTwoZIsoHOneQModZ B).hom ≫ hOneQZInduced φ =
      hTwoZInduced φ ≫ (hTwoZIsoHOneQModZ A).hom := by
  -- Change-of-group naturality of the connecting map `δ` along `qSESCochainsMap φ`:
  --   `δ_B ≫ hTwoZInduced = hOneQZInduced ≫ δ_A`.
  -- `(hTwoZIsoHOneQModZ G).inv` is `δ_G := δ (qSES_shortExact G) 1 2 rfl`
  -- (`hTwoZIsoHOneQModZ_inv`), so `δ_naturality` gives `key`.
  have hδ := HomologicalComplex.HomologySequence.δ_naturality (qSESCochainsMap φ)
    (groupCohomology.map_cochainsFunctor_shortExact (qSES_shortExact B))
    (groupCohomology.map_cochainsFunctor_shortExact (qSES_shortExact A)) 1 2 rfl
  rw [qSESCochainsMap_τ₁, qSESCochainsMap_τ₃] at hδ
  have key : (hTwoZIsoHOneQModZ B).inv ≫ hTwoZInduced φ
      = hOneQZInduced φ ≫ (hTwoZIsoHOneQModZ A).inv := by
    rw [hTwoZIsoHOneQModZ_inv, hTwoZIsoHOneQModZ_inv]
    exact hδ
  -- Cancel the isos, then rearrange to the goal.
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv] at key
  exact key.symm

open groupCohomology in
omit [Finite A] [Finite B] in
/-- **Degree-1 bridge for inflation along `φ`.**  The induced map
`hOneQZInduced φ = groupCohomology.map φ (trivialResHom φ ℚ/ℤ) 1` acts on a 1-cocycle
class `H1π f` of the trivial `B`-module `ℚ/ℤ`, read off through `groupCohomology.H1IsoOfIsTrivial`,
by precomposition with `φ`: `s ↦ f (φ s)`.  This is the `map φ` analogue of the
restriction bridge `res_apply_H1IsoOfIsTrivial` (`CFT/Foundations/Transfer.lean`);
it is the `H1π`/`map` naturality square `H1π_comp_map_apply` together with
`coe_mapCocycles₁` (the degree-1 induced map is `s ↦ φ.hom (f (φ s))`, and
`φ.hom = trivialResHom` is the identity on `ℚ/ℤ`). -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), naturality — degree-1 inflation bridge
theorem map_apply_H1IsoOfIsTrivial
    (f : cocycles₁ (QZMod (G := B))) (g : A) :
    (groupCohomology.H1IsoOfIsTrivial (QZMod (G := A))).hom
        (hOneQZInduced φ (H1π (QZMod (G := B)) f)) (Additive.ofMul g)
      = (f : B → (QZMod (G := B)).V) (φ g) := by
  change (groupCohomology.H1IsoOfIsTrivial (QZMod (G := A))).hom
      (groupCohomology.map φ (trivialResHom φ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})) 1
        (H1π (QZMod (G := B)) f)) (Additive.ofMul g) = _
  rw [H1π_comp_map_apply]
  exact H1IsoOfIsTrivial_H1π_apply_apply (A := QZMod (G := A))
    (mapCocycles₁ φ (trivialResHom φ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})) f) (Additive.ofMul g)

omit [Finite A] [Finite B] in
/-- `abMapLin φ` on a generator: the class of `g` maps to the class of `φ g`
(`Group.Abelianization.map_of` under the additive type-tag). -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), naturality — abelianization on generators
theorem abMapLin_ofMul_of (g : A) :
    abMapLin φ (Additive.ofMul (Group.Abelianization.of g))
      = Additive.ofMul (Group.Abelianization.of (φ g)) := by
  change Additive.ofMul (Group.Abelianization.map φ (Group.Abelianization.of g)) = _
  rw [Group.Abelianization.map_of]

open groupCohomology in
omit [Finite A] [Finite B] in
/-- **Naturality of `hOneQModZIsoHom` in the group.** The identification
`H¹(-,ℚ/ℤ) ≅ Hom(Ab -, ℚ/ℤ)` commutes with inflation along `φ` and precomposition
with `abMapLin φ`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), naturality of hOneQModZIsoHom
theorem hOneQModZIsoHom_naturality :
    (hOneQModZIsoHom B).hom ≫ homQZInduced φ =
      hOneQZInduced φ ≫ (hOneQModZIsoHom A).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  -- Represent the class `z` by a 1-cocycle `f` (`H1π` is epi, hence onto).
  obtain ⟨f, rfl⟩ :=
    (ModuleCat.epi_iff_surjective (H1π (QZMod (G := B)))).1 inferInstance z
  -- Both sides are characters of `Aᵃᵇ`; compare them on generators `of g`.
  refine LinearMap.toAddMonoidHom_injective
    (additive_abelianization_hom_ext A _ _ fun g => ?_)
  change (homQZInduced φ).hom
        ((hOneQModZIsoHom B).toLinearEquiv.toLinearMap (H1π (QZMod (G := B)) f))
        (Additive.ofMul (Group.Abelianization.of g))
      = (hOneQModZIsoHom A).toLinearEquiv.toLinearMap
          (hOneQZInduced φ (H1π (QZMod (G := B)) f))
          (Additive.ofMul (Group.Abelianization.of g))
  -- LHS: `homQZInduced` is precomposition with `abMapLin φ`; evaluate on the generator.
  change (hOneQModZIsoHom B).toLinearEquiv.toLinearMap (H1π (QZMod (G := B)) f)
        (abMapLin φ (Additive.ofMul (Group.Abelianization.of g)))
      = _
  rw [abMapLin_ofMul_of, hOneQModZIsoHom_apply, homAbelianizationAddEquiv_apply_of,
    H1IsoOfIsTrivial_H1π_apply_apply]
  -- RHS: unfold the `A`-side presentation and apply the degree-1 inflation bridge.
  rw [hOneQModZIsoHom_apply, homAbelianizationAddEquiv_apply_of, map_apply_H1IsoOfIsTrivial]
  rfl

/-- **Naturality of the `toChar` reshuffle.** Transporting `ℚ/ℤ` to
`AddCircle (1 : ℚ)` and identifying `→ₗ[ℤ]` with `→+` commutes with the induced
maps `homQZInduced φ` (precomposition) and `charAbInduced φ` (dual). -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), naturality of ℚ/ℤ coefficient reshuffle
theorem toCharEquiv_naturality :
    (charAbInduced φ).comp (toCharEquiv B).toLinearMap =
      (toCharEquiv A).toLinearMap.comp (homQZInduced φ).hom := by
  ext f a
  rfl

/-- `CharacterModule.dual f L` evaluated at `a` is `L (f a)`. -/
private theorem dual_apply_apply {M N : Type} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] (f : M →ₗ[ℤ] N) (L : CharacterModule N) (a : M) :
    CharacterModule.dual f L a = L (f a) := rfl

/-- **Naturality of Pontryagin reflexivity on finite abelian groups.** For a
`ℤ`-linear map `g : M →ₗ N` between finite abelian groups, evaluation into the
double character module is natural: the double dual of `g` intertwines the
reflexivity isos. (Stated generically; the instance used downstream is
`g = abMapLin φ`.) -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), naturality of characterModuleReflexive
theorem characterModuleReflexive_naturality
    (M N : Type) [AddCommGroup M] [AddCommGroup N] [Finite M] [Finite N]
    (g : M →ₗ[ℤ] N) (a : M) (c : CharacterModule N) :
    characterModuleReflexive N (g a) c =
      characterModuleReflexive M a (CharacterModule.dual g c) := by
  rw [characterModuleReflexive_apply, characterModuleReflexive_apply, dual_apply_apply]

/-! ## Main naturality square (proof assembled by `-5`) -/

/-- An `eqToHom` between two `ModuleCat` objects with the same carrier (differing
only by a `Subsingleton` `Module ℤ` instance) is the identity on underlying
elements. -/
private theorem eqToHom_moduleCat_apply {T : Type} [AddCommGroup T]
    {m₁ m₂ : Module ℤ T}
    (h : @ModuleCat.of ℤ _ T _ m₁ = @ModuleCat.of ℤ _ T _ m₂) (x : T) :
    (ModuleCat.Hom.hom (eqToHom h)) x = x := by
  have hm : m₁ = m₂ := Subsingleton.elim _ _
  subst hm
  rfl

/-- The composite linear equivalence `H²(G,ℤ) ≃ CharacterModule (Ab G)` underlying
`hTwoZDualIsoAbelianization` (before the final reflexivity step). -/
-- `@[implicit_reducible]`: transparent wrapper, `Iso.toLinearEquiv` of an iso composite
-- followed by `LinearEquiv.trans` with `toCharEquiv`.
@[implicit_reducible]
noncomputable def hTwoZCharEquiv (G : Type) [Group G] [Finite G] :
    (groupCohomology (Rep.trivial ℤ G ℤ) 2 : Type) ≃ₗ[ℤ]
      CharacterModule (Additive (Group.Abelianization G)) :=
  ((hTwoZIsoHOneQModZ G ≪≫ hOneQModZIsoHom G).toLinearEquiv).trans (toCharEquiv G)

theorem hTwoZDualIsoAbelianization_hom_apply (G : Type) [Group G] [Finite G]
    [Finite (Group.Abelianization G)]
    (x : CharacterModule (groupCohomology (Rep.trivial ℤ G ℤ) 2)) :
    (hTwoZDualIsoAbelianization G).hom x =
      (characterModuleReflexive (Additive (Group.Abelianization G))).symm
        (CharacterModule.congr (hTwoZCharEquiv G) x) := by
  rw [hTwoZDualIsoAbelianization]
  simp only [Iso.trans_hom, eqToIso.hom, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    LinearEquiv.toModuleIso_hom, hTwoZCharEquiv]
  congr 2
  exact eqToHom_moduleCat_apply _ x

/-- `CharacterModule.congr e y` evaluated at `d` is `y (e.symm d)`. -/
private theorem congr_apply_apply {M N : Type} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] (e : M ≃ₗ[ℤ] N) (y : CharacterModule M) (d : N) :
    (CharacterModule.congr e y) d = y (e.symm d) := rfl

/-- **Key equation for the assembly.** The composite iso `hTwoZCharEquiv` is
natural: its inverse intertwines the dual `charAbInduced φ` with inflation
`hTwoZInduced φ`. Proved by pasting the three intermediate squares. -/
theorem hTwoZCharEquiv_symm_naturality
    (c : CharacterModule (Additive (Group.Abelianization B))) :
    (hTwoZCharEquiv A).symm (charAbInduced φ c)
      = (hTwoZInduced φ) ((hTwoZCharEquiv B).symm c) := by
  -- Pointwise form of the top square (δ iso).
  have sα : ∀ w, (hOneQZInduced φ) ((hTwoZIsoHOneQModZ B).hom w)
      = (hTwoZIsoHOneQModZ A).hom ((hTwoZInduced φ) w) := fun w => by
    have h := congrArg (fun m => (ModuleCat.Hom.hom m) w) (hTwoZIsoHOneQModZ_naturality φ)
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h
  -- Pointwise form of the middle square (Hom iso).
  have sβ : ∀ w, (homQZInduced φ) ((hOneQModZIsoHom B).hom w)
      = (hOneQModZIsoHom A).hom ((hOneQZInduced φ) w) := fun w => by
    have h := congrArg (fun m => (ModuleCat.Hom.hom m) w) (hOneQModZIsoHom_naturality φ)
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h
  -- Naturality of the composite `chain` iso `H² ≃ Hom(Ab, ℚ/ℤ)`.
  have hChain : ∀ z : (groupCohomology (Rep.trivial ℤ B ℤ) 2 : Type),
      (hTwoZIsoHOneQModZ A ≪≫ hOneQModZIsoHom A).toLinearEquiv ((hTwoZInduced φ) z)
        = (homQZInduced φ) ((hTwoZIsoHOneQModZ B ≪≫ hOneQModZIsoHom B).toLinearEquiv z) := by
    intro z
    rw [Iso.toLinearEquiv_apply, Iso.toLinearEquiv_apply, Iso.trans_hom, Iso.trans_hom,
      ModuleCat.comp_apply, ModuleCat.comp_apply, ← sα z, sβ ((hTwoZIsoHOneQModZ B).hom z)]
  -- The bottom square (`toCharEquiv`) in inverse form.
  have hT : (toCharEquiv A).symm (charAbInduced φ c)
      = (homQZInduced φ).hom ((toCharEquiv B).symm c) := by
    apply (toCharEquiv A).injective
    have e2 := LinearMap.congr_fun (toCharEquiv_naturality φ) ((toCharEquiv B).symm c)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] at e2
    rw [LinearEquiv.apply_symm_apply]
    exact e2
  -- Assemble.
  rw [hTwoZCharEquiv, hTwoZCharEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, hT]
  apply (hTwoZIsoHOneQModZ A ≪≫ hOneQModZIsoHom A).toLinearEquiv.injective
  rw [LinearEquiv.apply_symm_apply, hChain, LinearEquiv.apply_symm_apply]

/-- **Pointwise form of the main square**, stated on the underlying linear maps:
`abMapLin φ` intertwines the two composite equivalences
`CharacterModule (H²(-,ℤ)) ≃ₗ Additive (Ab -)` (`hTwoZCharEquiv` followed by inverse
reflexivity) with the dual of inflation. -/
theorem abMapLin_reflexive_symm_naturality
    (x : CharacterModule (groupCohomology (Rep.trivial ℤ A ℤ) 2)) :
    abMapLin φ ((characterModuleReflexive (Additive (Group.Abelianization A))).symm
        (CharacterModule.congr (hTwoZCharEquiv A) x))
      = (characterModuleReflexive (Additive (Group.Abelianization B))).symm
          (CharacterModule.congr (hTwoZCharEquiv B)
            (CharacterModule.dual (hTwoZInduced φ).hom x)) := by
  -- Compare in the double dual via reflexivity (injective).
  rw [LinearEquiv.eq_symm_apply]
  ext c
  -- LHS: naturality of reflexivity, then cancel the inner symm.
  rw [characterModuleReflexive_naturality (Additive (Group.Abelianization A))
      (Additive (Group.Abelianization B)) (abMapLin φ) _ c,
    LinearEquiv.apply_symm_apply]
  -- Both sides are `congr _ _` evaluated at a character; unfold to `x (…)`.
  -- `dual (abMapLin φ) c = charAbInduced φ c`; then the key square.
  rw [congr_apply_apply, congr_apply_apply, ← charAbInduced_apply,
    hTwoZCharEquiv_symm_naturality, dual_apply_apply]

/-- **Naturality of `hTwoZDualIsoAbelianization` in the group.** For a group
homomorphism `φ : A →* B` between finite groups, the finite-level Pontryagin
duality `CharacterModule (H²(-,ℤ)) ≅ Additive (Ab -)` is natural: the square

```
CharacterModule(H²(A)) --charDualInduced φ--> CharacterModule(H²(B))
        | iso A                                        | iso B
   Additive(Ab A)      ---- abMap φ ---->         Additive(Ab B)
```

commutes. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), naturality of hTwoZDualIsoAbelianization
theorem hTwoZDualIsoAbelianization_naturality :
    (hTwoZDualIsoAbelianization A).hom ≫ abMap φ =
      charDualInduced φ ≫ (hTwoZDualIsoAbelianization B).hom := by
  -- Not `ext x`: it would keep applying `Additive.ext` on the codomain `Additive (Ab B)`,
  -- burying the goal under a deep `Additive.toMul` tower (the old `maxRecDepth` cause).
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
  -- Reduce the two induced ModuleCat morphisms to their underlying linear maps.
  rw [abMap_apply, charDualInduced_apply, hTwoZDualIsoAbelianization_hom_apply A x,
    hTwoZDualIsoAbelianization_hom_apply B (CharacterModule.dual (hTwoZInduced φ).hom x)]
  exact abMapLin_reflexive_symm_naturality φ x

end TateCohomology
