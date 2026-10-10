/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Induced


/-!
# The forgetful functor `Rep ℤ G ⥤ ModuleCat ℤ` is exact (clean environment)

This is a *deliberately minimal* helper module for
`CFT/ProfiniteCohomology/HomologyDuality.lean`. The lemma `repForget_exact`
states that the forgetful functor `forget₂ (Rep ℤ G) (ModuleCat ℤ)` sends exact
short complexes to exact short complexes.

It is separated out because `ShortComplex.Exact.map` requires synthesising the
`Functor.PreservesLeftHomologyOf`/`PreservesRightHomologyOf` instances for
`forget₂ (Rep ℤ G) (ModuleCat ℤ)`, and that synthesis *fails* once the heavy
`Mathlib.Algebra.Module.CharacterModule` / `Mathlib.Topology.Instances.AddCircle`
import chain (pulled in by `CharacterDual.lean`) is present — the search that
finds `PreservesFiniteLimits (forget₂ …)` gets derailed in that environment (see
the `notes:` of task `profinite-cohom-1-5-3-1-1-2-6`). Proving the fact here, in a
clean import environment, and importing it as a bare `Prop` sidesteps the fragile
instance synthesis entirely at the use site.
-/

@[expose] public section

open CategoryTheory

namespace ContinuousCohomology

universe u

variable {k : Type u} [CommRing k] {G : Type u} [Group G]

/-- **The forgetful functor `Rep ℤ G ⥤ ModuleCat ℤ` is exact.** It sends an exact
short complex of `ℤ`-linear `G`-representations to an exact short complex of
`ℤ`-modules. Proved in a clean import environment so that the required
`PreservesHomology` instance for `forget₂` synthesises correctly; the result is
consumed as a plain `Prop` by `charDualFunctor_map_exact`. -/
-- blueprint.tex profinite-cohom:homology-duality (exactness checked on underlying ℤ-modules)
theorem repForget_exact {S : ShortComplex (Rep.{u} k G)} (h : S.Exact) :
    (S.map (forget₂ (Rep k G) (ModuleCat k))).Exact :=
  h.map _

/-- **The forgetful functor `Rep ℤ G ⥤ ModuleCat ℤ` reflects exactness.** Since it
is faithful and (in this clean import environment) preserves homology, a short
complex of representations is exact as soon as its underlying short complex of
`ℤ`-modules is. This is `ShortComplex.exact_map_iff_of_faithful` for `forget₂`,
stated here so the fragile `PreservesLeftHomologyOf`/`PreservesRightHomologyOf`
instance synthesis happens in the clean environment rather than at the poisoned
use site in `HomologyDuality.lean`. -/
-- blueprint.tex profinite-cohom:homology-duality (exactness reflected from underlying ℤ-modules)
theorem repForget_reflects_exact {S : ShortComplex (Rep.{u} k G)}
    (h : (S.map (forget₂ (Rep k G) (ModuleCat k))).Exact) : S.Exact :=
  (S.exact_map_iff_of_faithful _).mp h

end ContinuousCohomology
