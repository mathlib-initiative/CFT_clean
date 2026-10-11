/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualNakayamaTatePontryagin

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteLayerHomTN


/-!
# Cofinal-layer Nakayama–Tate Pontryagin duality (trivial `N`-action layers)

This module supplies the **corrected** layer-duality building block for the
profinite finite Nakayama–Tate Pontryagin duality
`cf:nakayama-tate-profinite` (blueprint.tex
`\label{cf:nakayama-tate-profinite}`).  The profinite iso is assembled as a limit
over the **cofinal subsystem of open normal `U` with `A^U = A`** — i.e. layers on
which `N` acts *trivially* on `A`.  On that subsystem the Hom-side coefficient
identity
```
Hom(A, C)^U = Hom(A, C^U) = Hom(A^U, C^U)
```
holds by a genuine iso of `Rep`-objects (`homFixedRepIso`, valid precisely under
the trivial-`N`-action hypothesis), so the layer duality is a *direct* instance of
the residual full-group Nakayama–Tate Pontryagin duality
`residualNakayamaTatePontryaginEquiv` over `Q = Γ/N` composed with that
coefficient iso.

This is the blueprint-faithful replacement for the refuted "per-layer relative NT
duality for ALL normal `N`" (`class-formations-8-1-1-1-2-1`), whose
non-trivial-`N`-action `MulEquiv` is FALSE (verified refutation,
`class-formations-8-1-1-1-2-1-1-1-3`).  **No layer with a non-trivial `N`-action on
`A` ever appears in the blueprint proof**, so the trivial-action hypothesis here
loses no coverage.

`[Module.Finite ℤ A]` and `[Module.Free ℤ A]` are carried exactly.  Cycle-safe:
`ClassFormations`-local, no `CFT/Duality/` import.  No new axioms.
-/

@[expose] public section

open CategoryTheory Rep TateCohomology TateCohomology

namespace ClassFieldTheory


variable {Γ : Type} [Group Γ] [Finite Γ] [DecidableEq Γ]

/-- **Cofinal-layer coefficient iso** `Hom(A,D)^N ≅ Hom(A^N,D^N)` transported to
the Tate layer (`class-formations-8-1-1-1-2-1-3-1-2-1-1-1-3-1`, DELIVERABLE 2).
For a normal subgroup `N ⭊ Γ` acting **trivially** on `A` (`htriv`), this is the
`homFixedRepIso`-transported group isomorphism
```
Multiplicative Ĥⁱ(Q, Hom(A,D)^N) ≃* Multiplicative Ĥⁱ(Q, Hom(A^N,D^N))
```
over `Q = Γ ⧸ N`.  It is the `eL` factor internal to
`cofinalLayerNakayamaTatePontryaginEquiv`, lifted to a named top-level def so the
coefficient clause of the naturality glue (`-3-2`) can state its square against
it.  The trivial-`N`-action hypothesis is exactly what makes `homFixedRepIso`
valid (it is FALSE for general `N`). -/
-- blueprint.tex cf:nakayama-tate-profinite (cofinal trivial-action coefficient iso `eL`).
-- `@[implicit_reducible]`: a transparent relabel (`homFixedRepIso` under
-- `tateCohomologyFunctor.mapIso`, repackaged as a `MulEquiv`); consumers evaluate it against
-- morphism-level squares.
@[implicit_reducible]
noncomputable def cofinalLayerCoeffEquiv
    (N : Subgroup Γ) [N.Normal]
    [Finite (Γ ⧸ N)] [DecidableEq (Γ ⧸ N)]
    (A : Rep ℤ Γ) (D : Rep ℤ Γ)
    (htriv : ∀ (u : (N : Subgroup Γ)) (a : A), A.ρ (u : Γ) a = a)
    (i : ℤ) :
    Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom A).obj D) (N : Subgroup Γ)))
      ≃* Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        ((Rep.ihom (Rep.quotientToInvariants A (N : Subgroup Γ))).obj
          (Rep.quotientToInvariants D (N : Subgroup Γ)))) := by
  classical
  -- Put the discrete topology on the finite `Γ` so `homFixedRepIso`
  -- (stated for an `OpenNormalSubgroup` of a profinite group) applies; every
  -- subgroup of the discrete finite `Γ` is open.
  letI : TopologicalSpace Γ := ⊥
  haveI : DiscreteTopology Γ := ⟨rfl⟩
  haveI : IsTopologicalGroup Γ := inferInstance
  haveI : CompactSpace Γ := Finite.compactSpace
  haveI : TotallyDisconnectedSpace Γ := inferInstance
  let Uof : OpenNormalSubgroup Γ :=
    { toOpenSubgroup := { toSubgroup := N, isOpen' := isOpen_discrete _ }
      isNormal' := inferInstance }
  exact AddEquiv.toMultiplicative
    (((_root_.tateCohomologyFunctor i).mapIso
      (homFixedRepIso A D Uof htriv)).toLinearEquiv.toAddEquiv)

/-- **Cofinal-layer Nakayama–Tate Pontryagin duality.**  For a finite group `Γ`, a
normal subgroup `N ⊴ Γ` acting **trivially** on the finitely generated `ℤ`-free
`Γ`-module `A` (`htriv`: `A^N = A`), a class module `D` over `Γ`
(`hD : IsClassModule D`), and any `i : ℤ`, the group isomorphism
```
Multiplicative Ĥⁱ(Γ/N, Hom(A,D)^N) ≃* PontryaginDual (Multiplicative Ĥ²⁻ⁱ(Γ/N, A^N)).
```

This is the layer building block of the profinite duality
`cf:nakayama-tate-profinite`, restricted to the cofinal `A^N = A` subsystem the
blueprint actually uses.  The `Hom`-side coefficient iso `Hom(A,D)^N ≅ Hom(A^N,D^N)`
(`homFixedRepIso`, which holds precisely under `htriv`) reduces the deliverable to
the residual full-group duality `residualNakayamaTatePontryaginEquiv` over
`Q = Γ/N`.  In contrast to the refuted all-`N` formulation, no non-trivial
`N`-action layer occurs. -/
-- blueprint.tex cf:nakayama-tate-profinite (cofinal `A^U=A` layer; via residual
-- full-group NT `tn:nakayama-tate` over `Γ/N` + trivial-action coefficient iso).
noncomputable def cofinalLayerNakayamaTatePontryaginEquiv
    (N : Subgroup Γ) [N.Normal]
    [Finite (Γ ⧸ N)] [DecidableEq (Γ ⧸ N)]
    (A : Rep ℤ Γ) [Module.Finite ℤ A] [Module.Free ℤ A]
    {D : Rep ℤ Γ} (hD : TateCohomology.IsClassModule D)
    (c : groupCohomology.cocycles₂ (Rep.quotientToInvariants D N))
    (hγ : TateCohomology.IsFundamentalClass (Rep.quotientToInvariants D N)
      (TateCohomology.tateClassOfCocycle (Rep.quotientToInvariants D N) c))
    (htriv : ∀ (u : (N : Subgroup Γ)) (a : A), A.ρ (u : Γ) a = a)
    (i : ℤ) :
    Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom A).obj D) (N : Subgroup Γ)))
      ≃* PontryaginDual (Multiplicative ↥((_root_.tateCohomologyFunctor (2 - i)).obj
        (Rep.quotientToInvariants A (N : Subgroup Γ)))) := by
  classical
  -- **Coefficient iso** `Hom(A,D)^N ≅ Hom(A^N,D^N)` (`cofinalLayerCoeffEquiv`, the
  -- `homFixedRepIso`-transport valid under the trivial-`N`-action hypothesis),
  -- composed with the residual full-group NT Pontryagin duality over `Q = Γ/N`.
  exact (cofinalLayerCoeffEquiv N A D htriv i).trans
    (residualNakayamaTatePontryaginEquiv N A hD c hγ i)

omit [DecidableEq Γ] in
/-- **Factorization accessor** (`class-formations-8-1-1-1-2-1-3-1-2-1-1-1-3-1`,
DELIVERABLE 2).  `cofinalLayerNakayamaTatePontryaginEquiv` is *definitionally* the
composite of the coefficient iso `cofinalLayerCoeffEquiv` (`eL`) with the residual
full-group NT Pontryagin duality `residualNakayamaTatePontryaginEquiv` over
`Q = Γ/N`.  Exposing the equality as a stated lemma lets the coefficient clause of
the naturality glue (`-3-2`) name `eL` and the residual equiv separately and state
its square against each.  Proved by `rfl`. -/
-- blueprint.tex cf:nakayama-tate-profinite (cofinal layer factorization accessor)
theorem cofinalLayerNakayamaTatePontryaginEquiv_eq
    (N : Subgroup Γ) [N.Normal]
    [Finite (Γ ⧸ N)] [DecidableEq (Γ ⧸ N)]
    (A : Rep ℤ Γ) [Module.Finite ℤ A] [Module.Free ℤ A]
    {D : Rep ℤ Γ} (hD : TateCohomology.IsClassModule D)
    (c : groupCohomology.cocycles₂ (Rep.quotientToInvariants D N))
    (hγ : TateCohomology.IsFundamentalClass (Rep.quotientToInvariants D N)
      (TateCohomology.tateClassOfCocycle (Rep.quotientToInvariants D N) c))
    (htriv : ∀ (u : (N : Subgroup Γ)) (a : A), A.ρ (u : Γ) a = a)
    (i : ℤ) :
    cofinalLayerNakayamaTatePontryaginEquiv N A hD c hγ htriv i
      = (cofinalLayerCoeffEquiv N A D htriv i).trans
          (residualNakayamaTatePontryaginEquiv N A hD c hγ i) :=
  rfl

end ClassFieldTheory
