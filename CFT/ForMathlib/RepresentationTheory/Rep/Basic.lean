/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.RepresentationTheory.Rep.Basic

/-!
# For Mathlib: the `Rep` module structure wins over `AddCommGroup.toIntModule`

Staged for a Mathlib PR (not yet opened; see `TechDebt.md` Part II §16 and Part III §C17).
Target: `Mathlib/RepresentationTheory/Rep/Basic.lean`, where `attribute [instance] hV1 hV2`
becomes `attribute [instance] hV1` plus `attribute [instance 1100] hV2`, exactly as
`Mathlib/Algebra/Category/ModuleCat/Basic.lean` does for `ModuleCat.isModule`.

A `Rep k G` bundles its own module structure `hV2 : Module k V`. For `k = ℤ` the carrier
also has `AddCommGroup.toIntModule V`; the two are equal (`Module ℤ` is a subsingleton) but
not definitionally equal for an abstract `A : Rep ℤ G`. At the default priority, instance
search tries `toIntModule` first, so a hand-written `[Module.Finite ℤ A]` or
`A →ₗ[ℤ] B` over a `Rep ℤ` carrier elaborates with `toIntModule` and no longer matches the
`Rep` API, which is stated with `hV2`. Raising the priority of `hV2` makes both agree.

This file must be imported by every module that elaborates statements about `Rep`, so it is
imported by each root module of the `Rep` part of the import graph.

**Delete this file when the bump containing the PR lands.**
-/

attribute [instance 1100] Rep.hV2
