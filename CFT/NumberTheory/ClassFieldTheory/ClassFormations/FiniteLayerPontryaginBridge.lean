/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerPontryaginDual


/-!
# Finite-layer PontryaginDual bridge for the degree-1 A-side layer

For a **finite** additive abelian group `M` (the A-side finite layer
`H¹(G/U₀, A^{U₀}) = groupCohomology (Rep.quotientToInvariants A U₀) 1` in the degree-1 regime of
`cf:nakayama-tate-profinite`), the algebraic character-module dual and Mathlib's
topological Pontryagin dual agree.  This module records that reconciliation in
the exact **additive** form consumed by the finite-layer Tate–Nakayama packaging
`class-formations-8-2-3`:
```
  CharacterModule M ≃+ Additive (PontryaginDual (Multiplicative M))
```
with the discrete topology `⊥` on `Multiplicative M` supplied by `letI` (as in
`NakayamaTateProfiniteTarget`, whose A-side target carrier is
`Additive (PontryaginDual (Multiplicative ↥(Ĥ^{2-i}(G, A))))`).

The underlying group isomorphism is the finite-group reconciliation
`ContinuousCohomology.characterModulePontryaginDualEquiv`
(built on `characterModuleToPontryaginDualHom`); this module only performs the
`Multiplicative`/`Additive` transport (`MulEquiv.toAdditiveRight`,
`Multiplicative G ≃* H ≃ (G ≃+ Additive H)`) that turns the bundled `MulEquiv`
into the required `AddEquiv`.  Nothing here assumes a topology on `M`: it is
finite, so the discrete `⊥` topology is the correct (and only) profinite-layer
convention.
-/

@[expose] public section

open CategoryTheory

namespace ClassFieldTheory

open ContinuousCohomology

/-- **Finite-layer PontryaginDual bridge** (degree-1 A-side layer, additive form).
For a finite additive abelian group `M`, the algebraic character module
`CharacterModule M = M →+ ℚ/ℤ` is `AddEquiv` to the additive form of Mathlib's
topological Pontryagin dual `PontryaginDual (Multiplicative M)`, with the discrete
topology `⊥` on `Multiplicative M` (via `letI`, matching
`NakayamaTateProfiniteTarget`'s A-side target).

This is the `Multiplicative`/`Additive` transport (`MulEquiv.toAdditiveRight`) of
the finite-group reconciliation `characterModulePontryaginDualEquiv`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i = 1 A-side layer, CharacterModule → PontryaginDual)
@[implicit_reducible]
noncomputable def characterModulePontryaginDualAddEquiv (M : Type)
    [AddCommGroup M] [Finite M] :
    letI : TopologicalSpace M := ⊥
    CharacterModule M ≃+ Additive (PontryaginDual (Multiplicative M)) :=
  letI : TopologicalSpace M := ⊥
  haveI : DiscreteTopology M := ⟨rfl⟩
  MulEquiv.toAdditiveRight (characterModulePontryaginDualEquiv M)

end ClassFieldTheory
