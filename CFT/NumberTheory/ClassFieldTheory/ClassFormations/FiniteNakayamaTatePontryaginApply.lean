/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryaginNat

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualNakayamaTatePontryagin


/-!
# Applied form of the residual finite Nakayama–Tate Pontryagin pairing

The finite-group Nakayama–Tate Pontryagin equivalence
`ClassFieldTheory.nakayamaTatePontryaginEquiv` induces, applied to a pair of
classes `(z, y)`, the `Circle`-valued pairing `(z, y) ↦ inv(z ∪ y)`: cup the two
classes into `Ĥ²(G, D)` via `nakayamaPairing` (blueprint `tn:nakayama-tate` cup
form, `= groupCohomology.tateCup` of the evaluation pairing), apply the invariant map
`invTop` (`tn:cup-delta-gamma`), and read the result into `ℚ/ℤ ↪ Circle` through
the finite `CharacterModule`/`PontryaginDual` reconciliation (`foundations:H-2-ab`).
The full-group applied form is `nakayamaTatePontryaginEquiv_apply`
(`FiniteNakayamaTatePontryaginNat.lean`).

This module records the **residual-quotient corollary**: over `Q = Γ ⧸ N`, the
residual equivalence `residualNakayamaTatePontryaginEquiv` — which is
*definitionally* the full-group equivalence over `Q` for the residual data
`Rep.quotientToInvariants D N`, `Rep.quotientToInvariants A N`
(`residualNakayamaTatePontryaginEquiv_eq`) — has the same applied `inv ∘ cup` form.
This is the NT-side incarnation of `inv ∘ tateCup(evalPairing)` consumed by the
finite-layer pairing reconciliation crux `cf:nakayama-tate-profinite` (`i ≤ 0`).

Cycle-safe: `ClassFormations`-local, no `CFT/Duality/` import.  No new axioms.
-/

@[expose] public section

open CategoryTheory MonoidalCategory groupCohomology
open TateCohomology TateCohomology ClassFieldTheory ContinuousCohomology

namespace ClassFieldTheory

-- Finite refactor (p15-finite-refactor-1-1-1, FACT-1): uniform Fintype.ofFinite

variable {Γ : Type} [Group Γ] [Finite Γ] [DecidableEq Γ]

omit [DecidableEq Γ] in
/-- **Applied form of the residual finite Nakayama–Tate Pontryagin equivalence**
(`cf:nakayama-tate-profinite`, residual quotient layer `Q = Γ ⧸ N`; the NT-side
incarnation of `inv ∘ tateCup(evalPairing)`).  The character
`residualNakayamaTatePontryaginEquiv N A hD c hγ i z`, evaluated at `y`, is the
`Circle`-valued pairing `(z, y) ↦ inv(z ∪ y)` over `Q`: cup the two classes to
`Ĥ²(Q, D^N)` via `nakayamaPairing` for the residual data `D^N = Rep.quotientToInvariants D N`,
`A^N = Rep.quotientToInvariants A N`, apply the invariant map `invTop` (`tn:cup-delta-gamma`), and
transport the resulting `ℚ/ℤ`-character into `Circle` by `qCircleHom`.

Immediate corollary of the full-group applied form
`nakayamaTatePontryaginEquiv_apply` together with the definitional factorization
`residualNakayamaTatePontryaginEquiv_eq`. -/
-- blueprint.tex cf:nakayama-tate-profinite (residual layer: NT = inv ∘ tateCup(evalPairing))
theorem residualNakayamaTatePontryaginEquiv_apply
    (N : Subgroup Γ) [N.Normal]
    [Finite (Γ ⧸ N)] [DecidableEq (Γ ⧸ N)]
    (A : Rep ℤ Γ) [Module.Finite ℤ A] [Module.Free ℤ A]
    {D : Rep ℤ Γ} (hD : IsClassModule D)
    (c : cocycles₂ (Rep.quotientToInvariants D N))
    (hγ : IsFundamentalClass (Rep.quotientToInvariants D N)
      (tateClassOfCocycle (Rep.quotientToInvariants D N) c))
    (i : ℤ)
    [Module.Finite ℤ (Rep.quotientToInvariants A N)]
    [Module.Free ℤ (Rep.quotientToInvariants A N)]
    (z : Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        ((Rep.ihom (Rep.quotientToInvariants A N)).obj (Rep.quotientToInvariants D N))))
    (y : Multiplicative ↥((_root_.tateCohomologyFunctor (2 - i)).obj
        (Rep.quotientToInvariants A N))) :
    (residualNakayamaTatePontryaginEquiv N A hD c hγ i z) y
      = ContinuousCohomology.qCircleHom (Multiplicative.ofAdd
          (qModAddCircleEquiv (zmodQZ (G := Γ ⧸ N)
            (invTop (Rep.quotientToInvariants D N) c (isClassModule_fixedRep N D hD) hγ
              ((eqToHom (show tateCohomology (Rep.quotientToInvariants D N) (i + (2 - i)) =
                  tateCohomology (Rep.quotientToInvariants D N) 2 from by norm_num)).hom
                ((nakayamaPairing (Rep.quotientToInvariants D N)
                    (Rep.quotientToInvariants A N) i).hom
                  (z.toAdd ⊗ₜ[ℤ] y.toAdd))))))) := by
  rw [residualNakayamaTatePontryaginEquiv_eq, nakayamaTatePontryaginEquiv_apply]

end ClassFieldTheory
