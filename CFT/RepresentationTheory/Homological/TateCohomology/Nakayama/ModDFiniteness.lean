/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.TensorSes


/-!
# Class-module periodicity finiteness anchor (Tate–Nakayama at `A = ℤ`)

For a **finite** group `G` and a class module `C : Rep ℤ G`
(`TateCohomology.IsClassModule C`) with a fundamental class
`γ = [c] ∈ Ĥ²(G, C)`, the Tate cohomology `Ĥⁿ(G, C)` is **finite** in every
degree:

    Finite (Ĥⁿ(G, C))                                       for every `n : ℤ`.

This is proved directly from the existing `ℤ`-free tensor Tate–Nakayama
isomorphism `TateCohomology.gammaCupTensor_isIso` at the monoidal unit
`A = 𝟙 = Rep.trivial ℤ G ℤ` (`ℤ`-free and finite):

    Ĥⁿ⁻²(G, 𝟙) ≅ Ĥⁿ(G, 𝟙 ⊗ C)                              (`gammaCupTensor` at `A = ℤ`),

whose *left* side is the Tate cohomology of the **finite** module `ℤ` over the
finite group `G`, hence finite (`TateCohomology.finite_tateCohomology`), and
`𝟙 ⊗ C ≅ C` via the left unitor.

## Scope note (torsion coefficients intentionally out of scope)

The torsion-coefficient (`ℤ/d`) tensor Tate–Nakayama finiteness route is
**intentionally not** developed here.  The blueprint restricts tensor
Tate–Nakayama to `ℤ`-free coefficients (`tn:nakayama-tate-tensor`, "Suppose now
`A` is `ℤ`-free") and obtains finiteness via `foundations:annihilation` plus
finite generation, so the mod-`d` route is not a blueprint node; it also has no
consumer in the codebase, and its crux would need a modular-representation-theory
substrate absent from both Mathlib and the blueprint.  See decision gate
`dual-…-1-2-3-1-1-1-1-1-2-1`, Option B.

## Main declarations

* `TateCohomology.finite_tateCohomology_classModule` — the class-module
  periodicity anchor: `Ĥⁿ(G, C)` is finite for every `n`, proved in full from the
  `ℤ`-free tensor engine at the monoidal unit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TateCohomology groupCohomology

namespace TateCohomology

-- Enumerations obtained from `[Finite _]` via the proof-irrelevant `Fintype.ofFinite` local
-- instance (Route-P idiom). The source carried a file-level `attribute [local instance]
-- Fintype.ofFinite`, which the port standard (rule 1) forbids; a named `local instance` is
-- `instanceReducible`, so the statements below stay defeq-interchangeable with the
-- `Fintype.ofFinite _` spelling (TechDebt.md §21; idiom of `CFT/TateNakayama/Theorem.lean`).
noncomputable local instance instFintypeOfFiniteModDFiniteness (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {G : Type} [Group G] [Finite G] [DecidableEq G]
variable (C : Rep ℤ G) (c : cocycles₂ C)

omit [DecidableEq G] in
/-- **Class-module periodicity finiteness anchor.**  For a finite group `G` and a
class module `C` with fundamental class `γ = [c]`, the Tate cohomology `Ĥⁿ(G, C)`
is finite in every degree `n`.

Proof: apply the `ℤ`-free tensor Tate–Nakayama isomorphism `gammaCupTensor_isIso`
at the monoidal unit `A = 𝟙 = Rep.trivial ℤ G ℤ` (`ℤ`-free and finite):
`Ĥⁿ⁻²(G, 𝟙) ≅ Ĥⁿ(G, 𝟙 ⊗ C)`.  The source is finite (`𝟙` is `Module.Finite ℤ`),
so `Ĥⁿ(G, 𝟙 ⊗ C)` is finite, and `𝟙 ⊗ C ≅ C` via the left unitor `λ_ C`. -/
-- blueprint.tex tn:nakayama-tate (tensor form, `A = ℤ`): class-module periodicity anchor
theorem finite_tateCohomology_classModule
    (hC : IsClassModule C) (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (n : ℤ) :
    Finite (tateCohomology C n) := by
  rw [show n = (n - 2) + 2 from by ring]
  have : Module.Free ℤ (Zrep (G := G)).V := inferInstance
  have : IsIso (gammaCupTensor C c (Zrep (G := G)) (n - 2)) :=
    gammaCupTensor_isIso C c (Zrep (G := G)) hC hγ (n - 2)
  have : Finite (tateCohomology (Zrep (G := G)) (n - 2)) :=
    finite_tateCohomology (Zrep (G := G)) (n - 2)
  -- transport finiteness across the iso `Ĥⁿ⁻²(𝟙) ≅ Ĥⁿ(𝟙 ⊗ C)`
  have : Finite (tateCohomology (Zrep (G := G) ⊗ C) ((n - 2) + 2)) :=
    Finite.of_equiv _
      (asIso (gammaCupTensor C c (Zrep (G := G)) (n - 2))).toLinearEquiv.toEquiv
  -- `𝟙 ⊗ C ≅ C` via the left unitor
  exact Finite.of_equiv _
    (asIso ((tateCohomologyFunctor ((n - 2) + 2)).map
      (λ_ C).hom)).toLinearEquiv.toEquiv

end TateCohomology
