/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# For Mathlib: `simp` lemmas for Noether's third isomorphism theorem

Staged copy of the two lemmas added by Mathlib PR #43221
(`chore(QuotientGroup/Basic): remove set_options and add some simp lemmas`,
https://github.com/leanprover-community/mathlib4/pull/43221).  Both are `rfl`:
`quotientQuotientEquivQuotient` is `MonoidHom.toMulEquiv _ (QuotientGroup.map …)`, and
`map`/`lift` reduce on `mk`.  Without them every consumer has to unfold the `def` by name
(`simp [QuotientGroup.quotientQuotientEquivQuotient]`), which is the one step of the
inflation-transitivity proofs (`CFT.Foundations.infTransCoeffIso`) that no Mathlib lemma
guarded — see `TechDebt.md` Part III §C9.

**Delete this file when the bump that contains #43221 lands**; the names are Mathlib's, so
nothing downstream changes.
-/

namespace QuotientGroup

variable {G : Type*} [Group G] (N M : Subgroup G) [N.Normal] [M.Normal] (h : N ≤ M)

@[to_additive (attr := simp)]
lemma quotientQuotientEquivQuotient_symm_mk (x : G) :
    (quotientQuotientEquivQuotient N M h).symm (x : G ⧸ M) = (x : G ⧸ N) :=
  rfl

@[to_additive (attr := simp)]
lemma quotientQuotientEquivQuotient_apply_mk (x : G) :
    quotientQuotientEquivQuotient N M h (x : G ⧸ N) = (x : G ⧸ M) :=
  rfl

end QuotientGroup
