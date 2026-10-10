/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Topology.Homology
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Homology of a degreewise-discrete complex in `TopModuleCat` is discrete

We prove the purely topological fact that the `n`-th homology object of a
cochain complex `C` in `TopModuleCat R` carries the discrete topology whenever
its degree-`n` term `C.X n` is discrete.

The reason is that in `TopModuleCat R` homology at `n` is a *subquotient* of the
middle term `C.X n`: the `CategoryWithHomology (TopModuleCat R)` instance
(`Mathlib/Algebra/Category/ModuleCat/Topology/Homology.lean`) builds homology
from `TopModuleCat.ker` (subspace topology) and `TopModuleCat.coker` (quotient
topology). A subspace of a discrete space is discrete, and a quotient of a
discrete space is discrete; hence the homology object is discrete.

This is the "Fact 3" step behind discreteness of the continuous cohomology of a
discrete model over a profinite group.

-- blueprint.tex profinite-cohom:colim (homology of a discrete complex is discrete)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace TopModuleCat

variable {R : Type u} [Ring R] [TopologicalSpace R]

/-- Discreteness transports across an isomorphism in `TopModuleCat R`: an iso
gives a homeomorphism of the underlying spaces (via `forget₂ … TopCat`). -/
theorem discreteTopology_of_iso {A B : TopModuleCat.{v} R} (e : A ≅ B)
    [DiscreteTopology B] : DiscreteTopology A :=
  (TopCat.homeoOfIso ((forget₂ (TopModuleCat R) TopCat).mapIso e)).symm.discreteTopology

/-- The kernel object `TopModuleCat.ker φ` is discrete when its ambient module is
discrete: it carries the subspace topology of `M`. -/
instance discreteTopology_ker {M N : TopModuleCat.{v} R} (φ : M ⟶ N)
    [DiscreteTopology M] : DiscreteTopology (ker φ) :=
  (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ φ.hom.ker)).discreteTopology

/-- The cokernel object `TopModuleCat.coker φ` is discrete when its ambient module
is discrete: it carries the quotient (coinduced) topology of `N`. -/
instance discreteTopology_coker {M N : TopModuleCat.{v} R} (φ : M ⟶ N)
    [DiscreteTopology N] : DiscreteTopology (coker φ) := by
  -- `coker φ = .of R (N ⧸ φ.hom.range)`, with the quotient topology `coinduced mkQ`.
  -- `mkQ` is a surjective open map, so it carries `{x}` (open in discrete `N`) to the
  -- singleton `{mkQ x}`, making every singleton of the quotient open.
  have hopen : IsOpenMap (Submodule.mkQ φ.hom.range) := Submodule.isOpenMap_mkQ _
  refine discreteTopology_iff_isOpen_singleton.2 fun y => ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective φ.hom.range y
  simpa [Set.image_singleton] using hopen {x} (isOpen_discrete _)

/-- **Homology of a discrete short complex is discrete.**

For a short complex `S` in `TopModuleCat R` with `S.X₂` discrete, the homology
`S.homology` is discrete: it is isomorphic to the left-homology object `D.H`,
which is `coker` (quotient topology) of the induced map into `ker S.g`
(subspace topology of `S.X₂`) — a subquotient of `S.X₂`. -/
theorem discreteTopology_shortComplex_homology
    (S : ShortComplex (TopModuleCat.{v} R)) [S.HasHomology]
    [DiscreteTopology S.X₂] : DiscreteTopology S.homology := by
  -- The explicit left homology data used by the `CategoryWithHomology` instance:
  -- `K = ker S.g`, `H = coker (induced map `S.X₁ ⟶ ker S.g`)`.
  let D : S.LeftHomologyData :=
    ⟨_, _, _, _, _, isLimitKer _, by simp, isColimitCoker _⟩
  have : DiscreteTopology D.H := by
    have : DiscreteTopology (ker S.g) := TopModuleCat.discreteTopology_ker S.g
    apply TopModuleCat.discreteTopology_coker
  exact discreteTopology_of_iso (B := D.H) D.homologyIso

end TopModuleCat

namespace ContinuousCohomology

/-- **Homology of a degreewise-discrete complex is discrete.**

In `TopModuleCat R` the homology object at `n` is a subquotient of the middle
term `C.X n`; when `C.X n` is discrete the homology object is discrete. -/
-- blueprint.tex profinite-cohom:colim (homology of a discrete complex is discrete)
theorem discreteTopology_homology_of_discrete
    {R : Type u} [Ring R] [TopologicalSpace R]
    {ι : Type*} {c : ComplexShape ι}
    (C : HomologicalComplex (TopModuleCat.{v} R) c) (n : ι)
    [DiscreteTopology (C.X n)] :
    DiscreteTopology ((HomologicalComplex.homologyFunctor (TopModuleCat.{v} R) c n).obj C) := by
  -- `homologyFunctor.obj C = (C.sc n).homology`.
  have : DiscreteTopology (C.sc n).X₂ := ‹DiscreteTopology (C.X n)›
  exact TopModuleCat.discreteTopology_shortComplex_homology (C.sc n)

end ContinuousCohomology
