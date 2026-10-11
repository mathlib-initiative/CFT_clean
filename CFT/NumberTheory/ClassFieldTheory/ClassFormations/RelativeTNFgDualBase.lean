/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteLayerHomTN


/-!
# Finitely-generated-coefficient base of the relative dimension shift (route B', g1)

This module proves the **finitely-generated-coefficient base case** of the
route-(B') relative dimension shift used by the faithful base case
`ClassFieldTheory.finite_relativeHomFixedLayer_faithful_ne_bot`
(`CFT/ClassFormations/RelativeTNFaithful.lean`,
task `foundations-tate-hs-invariants-dimshift-3-1`).

For a finite group `Γ`, a normal subgroup `N ⊴ Γ`, and a finitely generated
`ℤ`-free `Γ`-representation `A`, the `N`-fixed layer of the `ℤ`-linear dual
`A* = Hom_ℤ(A, ℤ)` (with `ℤ` carrying the trivial `Γ`-action) gives a **finite**
Tate cohomology group `Θⁱ(Γ/N, (A*)^N)` in every degree `i : ℤ`.

Unlike the parent, whose coefficient `Hom_ℤ(A, D)^N` is *not* finitely generated
over `ℤ` (the class module `D` is not f.g.), here the coefficient is the
`N`-invariants of `A* = Hom_ℤ(A, ℤ)`.  Since `A` is f.g. `ℤ`-free, `A*` is
finitely generated (indeed free) over the Noetherian ring `ℤ`
(`Module.Finite.linearMap`), and `(A*)^N` is a submodule of `A*`, hence again
f.g. over `ℤ` (the Noetherian/diamond-bridge argument used in
`finite_homFixedLayer`, `CFT/ClassFormations/FiniteLayerHomTN.lean`).  The
generic finite-coefficient Tate finiteness
`TateCohomology.finite_tateCohomology` then applies directly to
`Q = Γ ⧸ N` and `X = (A*)^N`.  There is no residual-action obstruction: the
whole difficulty of the parent comes from the non-f.g. coefficient `D`, which is
absent here.
-/

@[expose] public section

open CategoryTheory Rep TateCohomology

namespace ClassFieldTheory

/-- **Finitely-generated-coefficient base of the relative dimension shift**
(route B', g1).  For a finite group `Γ`, a normal subgroup `N ⊴ Γ`, and a
finitely generated `ℤ`-free `Γ`-representation `A`, the `N`-fixed layer of the
`ℤ`-linear dual `Hom_ℤ(A, ℤ)` (with `ℤ` carrying the trivial `Γ`-action) has a
**finite** Tate cohomology group `Θⁱ(Γ/N, Hom_ℤ(A,ℤ)^N)` in every degree
`i : ℤ`.

Route: the coefficient `Hom_ℤ(A,ℤ)^N` is a submodule of `Hom_ℤ(A,ℤ)`, which is
finitely generated over the Noetherian ring `ℤ` (`Module.Finite.linearMap`,
`A` being f.g. `ℤ`-free), hence itself f.g. over `ℤ`.  The generic
finite-coefficient Tate finiteness `TateCohomology.finite_tateCohomology`
applied to the finite quotient `Γ ⧸ N` then finishes.  There is no
residual-action obstruction, so no `i ≤ 0` restriction is needed. -/
-- blueprint.tex tn:nakayama-tate (finite/Hom form) — f.g.-coefficient base of
-- the route-B' relative dimension shift (foundations-tate-hs-invariants-dimshift-3-1-2).
theorem finite_relativeHomDualFixedLayer
    {Γ : Type} [Group Γ] [Finite Γ]
    (N : Subgroup Γ) [N.Normal]
    (A : Rep ℤ Γ) [Module.Finite ℤ A] [Module.Free ℤ A]
    (i : ℤ) :
    Finite ((_root_.tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants ((Rep.ihom A).obj (Rep.trivial ℤ Γ ℤ)) (N : Subgroup Γ))) := by
  -- `M := Hom_ℤ(A, ℤ)` is f.g. over `ℤ` (`A` is f.g. `ℤ`-free), hence so is its
  -- submodule `M^N` (`ℤ` is Noetherian); then the generic finite-coefficient
  -- Tate finiteness on the finite quotient `Γ ⧸ N` applies.
  set M : Rep ℤ Γ := (Rep.ihom A).obj (Rep.trivial ℤ Γ ℤ)
  have : Module.Finite ℤ M := Module.Finite.linearMap ℤ ℤ A (Rep.trivial ℤ Γ ℤ)
  have : Module.Finite ℤ (Rep.quotientToInvariants M (N : Subgroup Γ)) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  exact finite_tateCohomology (Rep.quotientToInvariants M (N : Subgroup Γ)) i

end ClassFieldTheory
