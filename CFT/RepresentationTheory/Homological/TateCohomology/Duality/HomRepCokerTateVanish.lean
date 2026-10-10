/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.HomRepPrimeToPTorsion

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimeToPTorsionTateVanish


/-!
# Part 10: the `p`-part of `Ĥ*(G, coker q*)` vanishes (Step 3 of `dual:abstract`)

Coefficient-side companion of `CFT/Duality/PrimeToPTorsionTateVanish.lean`
(`dual-5-1-2-2-1`).  This module carries out the **flanking-vanishing** half of
Step 3 of the abstract duality theorem on the *coefficient* side
(blueprint.tex `\label{dual:abstract}` (ii) Step 3, lines ~8574–8580).

The coefficient map `q* : Hom(A ⧸ T_{p'}, C) ⟶ Hom(A,C)`
(`TateCohomology.qStar`) is a monomorphism whose cokernel `coker q*`
(`TateCohomology.cokerQStar`) is killed by an integer `n` prime to `p`
(`TateCohomology.cokerQStar_exists_killedBy`, already proved on `main`): its
image under `i* : Hom(A,C) ⟶ Hom(T_{p'},C)` lands in `Hom(T_{p'},C)`, which is
killed by `n` because `T_{p'}` is.  Hence, by functoriality of the profinite
Tate object, every Tate group `Ĥⁱ(G, coker q*)` is killed by `n`, so its
`p`-part vanishes in both incarnations:

* `abelianProfinitePSylow p ↥(tateProfinite (coker q*) i) = ⊥` (the `i ≤ 0`,
  profinite regime), and
* `AddCommGroup.primaryComponent (TateDisc (coker q*) i) p = ⊥` (the `i ≥ 1`,
  discrete-torsion regime).

These are exactly the flanking terms of the coefficient short exact sequence
`0 → Hom(A ⧸ T_{p'}, C) --q*--> Hom(A,C) --coker q*--> 0` whose vanishing makes
`q*` induce the `p`-primary isomorphisms
`Ĥⁱ(G, Hom(A ⧸ T_{p'}, C))(p) ≅ Ĥⁱ(G, Hom(A,C))(p)` for all `i`
(the capstone `dual-5-1-2-3-3`, delivered per regime by its two children).

## Reuse

* `cokerQStar` / `cokerQStar_exists_killedBy`
  (`CFT/Duality/HomRepPrimeToPTorsion.lean`) — the coefficient cokernel and its
  `killed by n prime to p` bound.
* `tateProfinite_nsmul_eq_zero_of_killedBy`
  (`CFT/Duality/PrimeToPTorsionTateVanish.lean`) — a Tate group of a rep killed
  by `n` is killed by `n`.
* `abelianProfinitePSylow_eq_bot_of_killedBy` /
  `primaryComponent_eq_bot_of_killedBy`
  (`CFT/Duality/PrimeToPTorsionVanish.lean`).
* `TateDisc` (`CFT/Duality/TopologicalDual.lean`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology

namespace TateCohomology

universe u

-- Pin the `Rep`-carried `ℤ`-module structure `Rep.hV2` (matching
-- `CFT/Duality/HomRepPrimeToPTorsion.lean`) so the `Module.Finite ℤ A.V`
-- hypothesis synthesized here uses the same `Module ℤ` instance as the upstream
-- `cokerQStar_exists_killedBy` (avoids the ℤ-module diamond).

section Vanishing

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (p : ℕ) (hp : p.Prime) (A C : Rep ℤ G)

omit [TotallyDisconnectedSpace G] in
/-- **The Tate groups `Ĥⁱ(G, coker q*)` are killed by `n` (prime to `p`).**
`coker q*` is killed by an integer `n` prime to `p`
(`cokerQStar_exists_killedBy`), so by functoriality of the profinite Tate object
every Tate group `Ĥⁱ(G, coker q*)` is killed by `n` too. -/
-- blueprint.tex dual:abstract (ii) Step 3 (coker q* Tate terms killed by n prime to p)
theorem cokerQStar_tate_killedBy [Module.Finite ℤ A.V] :
    ∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧
      ∀ (i : ℤ) (ξ : ↥(tateProfinite (cokerQStar p hp A C) i)), n • ξ = 0 := by
  obtain ⟨n, hn0, hnp, hkill⟩ := cokerQStar_exists_killedBy p hp A C
  exact ⟨n, hn0, hnp, fun i ξ =>
    tateProfinite_nsmul_eq_zero_of_killedBy (cokerQStar p hp A C) hkill i ξ⟩

omit [TotallyDisconnectedSpace G] in
/-- **The profinite `p`-Sylow of `Ĥⁱ(G, coker q*)` vanishes** (`i ≤ 0` regime).
`Ĥⁱ(G, coker q*)` is killed by `n` prime to `p`, so its profinite `p`-Sylow is
trivial (`abelianProfinitePSylow_eq_bot_of_killedBy`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (Ĥⁱ(G, coker q*)(p) = 0, profinite p-Sylow half)
theorem cokerQStar_tate_abelianProfinitePSylow_eq_bot [Module.Finite ℤ A.V] (i : ℤ) :
    ClassFieldTheory.abelianProfinitePSylow p
        ↥(tateProfinite (cokerQStar p hp A C) i) = ⊥ := by
  obtain ⟨n, hn0, hnp, hkill⟩ := cokerQStar_tate_killedBy p hp A C
  exact abelianProfinitePSylow_eq_bot_of_killedBy hn0 hnp (hkill i)

omit [TotallyDisconnectedSpace G] in
/-- **The discrete `p`-primary component of `Ĥⁱ(G, coker q*)` vanishes** (`i ≥ 1`
regime).  Same input `killed by n prime to p`, fed through
`primaryComponent_eq_bot_of_killedBy`.  Stated on the discrete incarnation
`TateDisc _ i` (definitionally `↥(tateProfinite _ i)`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (Ĥⁱ(G, coker q*)(p) = 0, discrete p-primary half)
theorem cokerQStar_tate_primaryComponent_eq_bot [Module.Finite ℤ A.V] (i : ℤ) :
    AddCommGroup.primaryComponent (TateDisc (cokerQStar p hp A C) i) p = ⊥ := by
  obtain ⟨n, hn0, hnp, hkill⟩ := cokerQStar_tate_killedBy p hp A C
  exact primaryComponent_eq_bot_of_killedBy hp hn0 hnp (hkill i)

end Vanishing

end TateCohomology
