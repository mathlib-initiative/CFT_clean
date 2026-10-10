/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryagin

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualClassModule

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeTateNakayama

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteLayerHomTN


/-!
# Residual full-group Nakayama–Tate Pontryagin duality over `Q = Γ/N`

For a **finite** group `Γ`, a normal subgroup `N ⊴ Γ`, a class module
`D : Rep ℤ Γ` (`TateCohomology.IsClassModule`), and a finitely generated
`ℤ`-free `Γ`-module `A`, the `N`-invariants layers
`A^N = Rep.quotientToInvariants A N` and `D^N = Rep.quotientToInvariants D N` are, respectively,
a finitely generated `ℤ`-free module and a class module for the **quotient** group
`Q = Γ ⧸ N` (the latter is `ClassFieldTheory.isClassModule_fixedRep`).

Applying the **complete** full-group finite Nakayama–Tate Pontryagin duality
`ClassFieldTheory.nakayamaTatePontryaginEquiv` directly over `Q` with class
module `D^N` and module `A^N` therefore yields, for every `i : ℤ`, the group
isomorphism
```
Multiplicative Ĥⁱ(Q, Hom(A^N, D^N)) ≃* PontryaginDual (Multiplicative Ĥ²⁻ⁱ(Q, A^N)).
```

This is the **residual cup-product duality instance** feeding the corrected
faithful relative Nakayama–Tate route
(`class-formations-8-1-1-1-2-1-1-1-1-1`).  Its right-hand side matches that
parent's target RHS `PD Ĥ²⁻ⁱ(Q, A^N)` exactly; its left-hand-side coefficient is
`Hom(A^N, D^N)`, reconciled with the parent's `Hom(A, D)^N` by the sibling
coefficient Tate iso `class-formations-8-1-1-1-2-1-1-1-1-1-3`.

## Route / reuse

* The residual class module `IsClassModule (Rep.quotientToInvariants D N)` over `Q` is
  `ClassFieldTheory.isClassModule_fixedRep`
  (`class-formations-8-1-1-1-2-1-1-1-1-1-1`).
* The residual fundamental cocycle for `D^N` over `Q` is supplied by
  `RelativeTateNakayama.exists_fundamentalCocycle_of_isClassModule` on `Q`.
* `A^N = Rep.quotientToInvariants A N` is finitely generated (`A^N` is a submodule of the f.g.
  `ℤ`-module `A`, so f.g. over the Noetherian ring `ℤ`) and `ℤ`-free (a f.g.
  torsion-free module over the PID `ℤ`; torsion-freeness is inherited from the
  free — hence torsion-free — `A` through the injective inclusion `A^N ↪ A`).
  These are exactly the `[Module.Finite ℤ]`/`[Module.Free ℤ]` inputs
  `nakayamaTatePontryaginEquiv` requires, established with the same diamond
  bridge used across `CFT/ClassFormations/` (`FiniteLayerHomTN`,
  `RelativeTNFgDualBase`).

Cycle-safe: `ClassFormations`-local, no `CFT/Duality/` import.  No new axioms.
-/

@[expose] public section

open CategoryTheory

namespace ClassFieldTheory

universe u

variable {Γ : Type} [Group Γ] [Finite Γ] [DecidableEq Γ]

/-- **Residual cup-product duality instance** over `Q = Γ ⧸ N`
(`class-formations-8-1-1-1-2-1-1-1-1-1-2`).  For a finite group `Γ`, a normal
subgroup `N ⊴ Γ`, a class module `D : Rep ℤ Γ`, and a finitely generated
`ℤ`-free `Γ`-module `A`, the group isomorphism
```
Multiplicative Ĥⁱ(Q, Hom(A^N, D^N)) ≃* PontryaginDual (Multiplicative Ĥ²⁻ⁱ(Q, A^N))
```
with `A^N = Rep.quotientToInvariants A N`, `D^N = Rep.quotientToInvariants D N`, `Q = Γ ⧸ N`.

This is a **direct instance** of the complete full-group finite Nakayama–Tate
Pontryagin duality `nakayamaTatePontryaginEquiv` applied over the finite group
`Q`, with the residual class module `IsClassModule (Rep.quotientToInvariants D N)`
(`isClassModule_fixedRep`), its fundamental cocycle
(`exists_fundamentalCocycle_of_isClassModule` on `Q`), and the finitely
generated `ℤ`-free residual module `Rep.quotientToInvariants A N`. -/
-- blueprint.tex tn:nakayama-tate (Pontryagin-dual form, residual quotient layer `Γ/N`)
noncomputable def residualNakayamaTatePontryaginEquiv
    (N : Subgroup Γ) [N.Normal]
    [Finite (Γ ⧸ N)] [DecidableEq (Γ ⧸ N)]
    (A : Rep ℤ Γ) [Module.Finite ℤ A] [Module.Free ℤ A]
    {D : Rep ℤ Γ} (hD : TateCohomology.IsClassModule D)
    (c : groupCohomology.cocycles₂ (Rep.quotientToInvariants D N))
    (hγ : TateCohomology.IsFundamentalClass (Rep.quotientToInvariants D N)
      (TateCohomology.tateClassOfCocycle (Rep.quotientToInvariants D N) c))
    (i : ℤ) :
    Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        ((Rep.ihom (Rep.quotientToInvariants A N)).obj (Rep.quotientToInvariants D N)))
      ≃* PontryaginDual (Multiplicative ↥((_root_.tateCohomologyFunctor (2 - i)).obj
        (Rep.quotientToInvariants A N))) := by
  classical
  -- The quotient `Q = Γ ⧸ N` carries the caller-supplied `Fintype`/`DecidableEq`
  -- so the finite-group NT Pontryagin duality applies.
  -- **Residual class module** `D^N = Rep.quotientToInvariants D N` over `Q`
  -- (`class-formations-8-1-1-1-2-1-1-1-1-1-1`).
  have hDN : TateCohomology.IsClassModule (Rep.quotientToInvariants D N) :=
    isClassModule_fixedRep N D hD
  -- The **supplied** fundamental cocycle `c` (with `hγ`) replaces the former
  -- internal `Classical.choose`, so callers can thread the CANONICAL layer
  -- fundamental cocycle (`fundamentalCocycleLayer`) rather than an arbitrary one
  -- (`class-formations-10-1-2-2-1`).
  -- **`A^N = Rep.quotientToInvariants A N` is finitely generated and `ℤ`-free**
  -- (`finite_quotientToInvariants`, `free_quotientToInvariants`: a submodule of the f.g.
  -- free `A` over the PID `ℤ`).
  haveI := finite_quotientToInvariants A N
  haveI := free_quotientToInvariants A N
  -- **Direct instance** of the complete full-group NT Pontryagin duality over `Q`.
  exact nakayamaTatePontryaginEquiv (Rep.quotientToInvariants D N) c hDN hγ
    (Rep.quotientToInvariants A N) i

omit [DecidableEq Γ] in
/-- **Factorization accessor** (`class-formations-8-1-1-1-2-1-3-1-2-1-1-1-3-1`,
DELIVERABLE 1).  `residualNakayamaTatePontryaginEquiv` is *definitionally* the
direct instance of the full-group finite Nakayama–Tate Pontryagin duality
`nakayamaTatePontryaginEquiv` over `Q = Γ ⧸ N`, with the residual class module
`Rep.quotientToInvariants D N` (class module by `isClassModule_fixedRep`), the supplied
fundamental cocycle `c` (`hγ`), and the finitely generated `ℤ`-free residual
module `Rep.quotientToInvariants A N`.  Exposing the equality as a stated lemma lets downstream
naturality glue cite `nakayamaTatePontryaginEquiv`-level lemmas (e.g. the
inflation naturality `nakayamaTatePontryaginEquiv_inflation_naturality`) against
the residual equiv.  Proved by `rfl` (all instance factors are `Prop`, so
proof-irrelevant). -/
-- blueprint.tex tn:nakayama-tate (residual quotient layer factorization accessor)
theorem residualNakayamaTatePontryaginEquiv_eq
    (N : Subgroup Γ) [N.Normal]
    [Finite (Γ ⧸ N)] [DecidableEq (Γ ⧸ N)]
    (A : Rep ℤ Γ) [Module.Finite ℤ A] [Module.Free ℤ A]
    {D : Rep ℤ Γ} (hD : TateCohomology.IsClassModule D)
    (c : groupCohomology.cocycles₂ (Rep.quotientToInvariants D N))
    (hγ : TateCohomology.IsFundamentalClass (Rep.quotientToInvariants D N)
      (TateCohomology.tateClassOfCocycle (Rep.quotientToInvariants D N) c))
    (i : ℤ)
    [Module.Finite ℤ (Rep.quotientToInvariants A N)]
    [Module.Free ℤ (Rep.quotientToInvariants A N)] :
    residualNakayamaTatePontryaginEquiv N A hD c hγ i
      = nakayamaTatePontryaginEquiv (Rep.quotientToInvariants D N) c
          (isClassModule_fixedRep N D hD) hγ (Rep.quotientToInvariants A N) i :=
  rfl

end ClassFieldTheory
