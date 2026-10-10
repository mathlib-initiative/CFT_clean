/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.RingTheory.Int.Basic
public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.SubmoduleFreePID


/-!
# Triviality: a submodule of a free `ℤ`-module is free (arbitrary rank)

This module records the load-bearing algebraic fact used throughout the
`triviality` part: **every submodule of a free `ℤ`-module is free**, at
*arbitrary* (possibly infinite) rank.

-- blueprint.tex triviality:submodule-free (Lemma, "Submodule of a free ℤ-module is ℤ-free")

Concretely, if `F` is a free `ℤ[G]`-module `F = ℤ[G]^{(A)}` (of arbitrary,
possibly infinite rank), then any `ℤ[G]`-submodule `R ⊆ F` is free as a
`ℤ`-module: `F` is `ℤ`-free (a direct sum of copies of `ℤ[G] = ℤ^{(G)}`) and a
`ℤ[G]`-submodule is in particular a `ℤ`-submodule. This supplies the
`ℤ`-freeness of the kernel `R ⊆ F = ℤ[G]^{(A)}` in the short exact sequence
`0 → R → F → A → 0` used in `triviality:two-degree` and
`triviality:hom-tensor`.

## Reuse audit

Per `skeleton.md` this node is tagged `build`. Mathlib's
`Mathlib/LinearAlgebra/FreeModule/PID.lean` proves the *finite-rank* structure
theorem (`Submodule.smithNormalForm`, `Submodule.basisOfPid`,
`Module.free_of_finite_type_torsion_free`), and there are instances such as
`Module.free_of_finite_type_torsion_free'` requiring `[Module.Finite R M]`.
There is, at the time of writing, **no** arbitrary-rank version in Mathlib: the
infinite-rank statement (a submodule of a free module over a PID is free)
requires the transfinite / well-ordering argument and is genuinely greenfield.
See `#print axioms` discipline in `tasks/sources/SOURCE.md`.

The blueprint is explicit that the *arbitrary-rank* form is required: the
ambient `F = ℤ[G]^{(A)}` has rank indexed by the (possibly infinite) underlying
set of `A`, so a finite-rank-only PID-submodule result does not suffice.
-/

@[expose] public section

namespace groupCohomology

variable {M : Type*} [AddCommGroup M]

/-- **A submodule of a free `ℤ`-module is free** (arbitrary, possibly infinite
rank). This is the statement that a submodule of a free module over the PID `ℤ`
is free, in its arbitrary-rank form — Mathlib currently only provides the
finite-rank case (`Submodule.basisOfPid` and friends).

-- blueprint.tex triviality:submodule-free -/
theorem free_submodule_of_free [Module.Free ℤ M] (N : Submodule ℤ M) :
    Module.Free ℤ N :=
  SubmoduleFreePID.free_submodule_of_free_pid N

/-- A `ℤ[G]`-submodule `R` of a free `ℤ`-module `F` is `ℤ`-free.  Restated for
the concrete downstream use: `R` is regarded here purely as a `ℤ`-submodule of
the underlying free `ℤ`-module `F`, which is the form consumed by
`triviality:two-degree` (the kernel `R ⊆ F = ℤ[G]^{(A)}`).

-- blueprint.tex triviality:submodule-free -/
instance instFreeSubmodule [Module.Free ℤ M] (N : Submodule ℤ M) : Module.Free ℤ N :=
  free_submodule_of_free N

end groupCohomology
