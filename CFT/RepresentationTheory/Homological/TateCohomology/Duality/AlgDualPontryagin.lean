/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerPontryaginDual

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.AxiomsSubstrate


/-!
# Finite-`M` algebraic `ℚ/ℤ`-dual ↔ Pontryagin-dual bridge

Support lemma for `dual-4-3-2` (bijectivity of the degree-`1` adjoint pairing
`θ₁`).  Blueprint `foundations:H-2-ab` (Prop. 1.20) / `cf:nakayama-tate-profinite`
(`i = 1`).

For a **finite** discrete abelian group `M`, the two notions of dual used in the
blueprint agree:

* the **algebraic** `ℚ/ℤ`-dual `M →+ QModZ` where
  `QModZ = ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)`
  (`ClassFieldTheory.QModZ`, `CFT/ClassFormations/AxiomsSubstrate.lean`); and
* the **topological** Pontryagin dual
  `PontryaginDual (Multiplicative M) = Multiplicative M →ₜ* Circle`.

The reconciliation is already assembled at the character-module level by
`ContinuousCohomology.characterModulePontryaginDualEquiv`
(`CFT/ProfiniteCohomology/LayerPontryaginDual.lean`) as a *multiplicative* group
isomorphism
`Multiplicative (CharacterModule M) ≃* PontryaginDual (Multiplicative M)`.  Here we
peel the `Multiplicative`/`Additive` type-tag wrappers to obtain the *additive*
isomorphism `algDualPontryaginEquiv` consumed by `dual-4-3-2-2` / `dual-4-3-2-3`.

The two `ℚ/ℤ` presentations coincide **definitionally**: Mathlib's
`CharacterModule M = M →+ AddCircle (1 : ℚ)` and `AddCircle (1 : ℚ)` unfolds to
`ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) = QModZ`, so no explicit coefficient bridge is
needed — `M →+ QModZ` *is* `CharacterModule M`.
-/

@[expose] public section

open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable (M : Type) [AddCommGroup M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]

/-- **Finite-`M` algebraic `ℚ/ℤ`-dual ↔ Pontryagin-dual bridge.**  For a finite
discrete abelian group `M`, the algebraic `ℚ/ℤ`-dual `M →+ QModZ` is additively
isomorphic to the (additive underlying type of the) topological Pontryagin dual
`PontryaginDual (Multiplicative M)`.

This is obtained from the multiplicative reconciliation
`characterModulePontryaginDualEquiv M`
(`Multiplicative (CharacterModule M) ≃* PontryaginDual (Multiplicative M)`) by
peeling the `Multiplicative`/`Additive` type-tag wrappers with
`MulEquiv.toAdditiveRight`.  Note `M →+ QModZ` is definitionally
`CharacterModule M = M →+ AddCircle (1 : ℚ)`, since
`AddCircle (1 : ℚ) = ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) = QModZ`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20) / cf:nakayama-tate-profinite (i=1)
@[implicit_reducible]
noncomputable def algDualPontryaginEquiv :
    (M →+ QModZ) ≃+ Additive (PontryaginDual (Multiplicative M)) :=
  MulEquiv.toAdditiveRight (characterModulePontryaginDualEquiv M)

end TateCohomology
