/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# For Mathlib: the coercion of an anonymous-constructor continuous monoid hom

Mathlib states `coe_toMonoidHom` but no `coe_mk` for `ContinuousMonoidHom` (unlike
`MonoidHom.coe_mk`, `ContinuousMulEquiv.coe_mk`), so `(⟨f, hf⟩ : A →ₜ* B) a = f a` can only be
closed by a defeq step.  Candidate for a Mathlib PR; target
`Mathlib/Topology/Algebra/ContinuousMonoidHom.lean`, after `coe_toContinuousMap`.

**Delete this file when the bump containing the lemma lands.**
-/

@[expose] public section

namespace ContinuousMonoidHom

variable {A B : Type*} [Monoid A] [Monoid B] [TopologicalSpace A] [TopologicalSpace B]

@[to_additive (attr := simp)]
theorem coe_mk (f : A →* B) (hf : Continuous f) : ⇑(⟨f, hf⟩ : A →ₜ* B) = f := rfl

end ContinuousMonoidHom
