/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ProfinitePSylow


/-!
# Part 10: `p`-primary vanishing for groups killed by an integer prime to `p`

Reusable algebraic helpers for the `A ⧸ T_{p'}` reduction of Step 3 of the
abstract duality theorem (blueprint.tex `\label{dual:abstract}` (ii) Step 3, lines
~8522–8541).  The `T_{p'}`-terms of the Tate long exact sequence,
`Ĥ*(G, T_{p'})`, are killed by the integer `n` (prime to `p`) annihilating the
prime-to-`p` torsion module `T_{p'}` (`primeToPTorsion_exists_killedBy`,
`CFT/Duality/PrimeToPTorsion.lean`), and functoriality carries that annihilation
onto their Tate groups.  This module records the purely group-theoretic
consequence needed by the A-side of the reduction: **a group killed by `n` with
`¬ p ∣ n` has trivial `p`-part**, for both notions of `p`-part appearing in
`dual:abstract`(ii):

* the **profinite `p`-Sylow** `abelianProfinitePSylow p X` (used in degrees
  `≤ 0`, where the Tate groups are profinite); and
* the **discrete `p`-primary component** `AddCommGroup.primaryComponent X p`
  (used in degrees `≥ 1`, where the Tate groups are discrete torsion).

Both are then annihilated on the `T_{p'}`-terms, which is exactly what makes
`q_*` a `p`-primary isomorphism in the Tate LES.

## Reuse

* `abelianProfinitePSylow` / `mem_abelianProfinitePSylow` /
  `primaryComponent_le_abelianProfinitePSylow`
  (`CFT/ClassFormations/ProfinitePSylow.lean`) — the `p`-Sylow of an abelian
  profinite group as `⋂_{p ∤ m} m • X`, and the universal inclusion
  `primaryComponent ≤ abelianProfinitePSylow`.
* `AddCommGroup.primaryComponent` / `AddCommGroup.mem_primaryComponent`
  (Mathlib) — the discrete `p`-primary component.
-/

@[expose] public section

open ClassFieldTheory

namespace TateCohomology

/-- **Profinite `p`-Sylow vanishes for a group killed by `n` prime to `p`.**
If every element of an abelian group `X` is killed by a fixed positive integer
`n` with `¬ p ∣ n`, then the profinite `p`-Sylow subgroup
`abelianProfinitePSylow p X = ⋂_{p ∤ m} m • X` is trivial: any `x` in it is
`n`-divisible, say `x = n • y`, but `n • y = 0`, so `x = 0`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (Ĥ*(G,T_{p'})(p) = 0, profinite p-Sylow half)
theorem abelianProfinitePSylow_eq_bot_of_killedBy {p : ℕ} {X : Type*} [AddCommGroup X]
    {n : ℕ} (hn : 0 < n) (hpn : ¬ p ∣ n) (hkill : ∀ x : X, n • x = 0) :
    abelianProfinitePSylow p X = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [mem_abelianProfinitePSylow] at hx
  obtain ⟨y, hy⟩ := hx n hn hpn
  rw [AddSubgroup.mem_bot, ← hy, hkill]

/-- **Discrete `p`-primary component vanishes for a group killed by `n` prime to
`p`.**  For a prime `p`, `AddCommGroup.primaryComponent X p ≤ abelianProfinitePSylow p X`
universally (`primaryComponent_le_abelianProfinitePSylow`), so it too is trivial
whenever `X` is killed by an `n` prime to `p`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (Ĥ*(G,T_{p'})(p) = 0, discrete p-primary half)
theorem primaryComponent_eq_bot_of_killedBy {p : ℕ} (hp : p.Prime) {X : Type*} [AddCommGroup X]
    {n : ℕ} (hn : 0 < n) (hpn : ¬ p ∣ n) (hkill : ∀ x : X, n • x = 0) :
    AddCommGroup.primaryComponent X p = ⊥ :=
  le_bot_iff.mp <| le_trans (primaryComponent_le_abelianProfinitePSylow hp X)
    (le_of_eq (abelianProfinitePSylow_eq_bot_of_killedBy hn hpn hkill))

end TateCohomology
