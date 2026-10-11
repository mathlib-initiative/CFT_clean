/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.Theorem


/-!
# Finite ℤ-free Tate–Nakayama cup adjoint iso

For a **finite** group `G` (`[Finite G] [DecidableEq G]`), a class module
`C : Rep ℤ G` with fundamental cocycle `c`
(`IsClassModule C`, `IsFundamentalClass C (tateClassOfCocycle C c)`), and a
**`ℤ`-free** `G`-module `B : Rep ℤ G` (`[Module.Free ℤ B]`), the Tate–Nakayama
cup adjoint

    `nakayamaAdjoint C B i : Ĥⁱ(G, Hom(B,C)) ⟶ (Ĥ²⁻ⁱ(G, B))ᵛ`

is an isomorphism for every `i : ℤ`.  This is the finite-group case of the
blueprint's dual-form Tate–Nakayama theorem (`blueprint.tex tn:nakayama-tate`),
and it follows directly from `TateCohomology.tn_nakayama_tate`.

## SPEC CORRECTION — the `[Module.Free ℤ B]` hypothesis is load-bearing (do not drop)

An earlier version of this file advertised a **torsion-coefficient extension** of
`tn_nakayama_tate` in which the `[Module.Free ℤ A]` hypothesis was replaced by mere
finiteness `[Module.Finite ℤ B]` of a (possibly torsion) `B`, together with an
elaborate `Ext¹_ℤ(B,C)`-dévissage scaffold reducing the claim to a supposed
Tate-acyclicity of the finite `Ext¹` seam.  **That extension is mathematically FALSE
and is NOT what the blueprint states.**  `blueprint.tex tn:nakayama-tate` (lines
~3933–3960) states the dual form ONLY for a `ℤ`-free `A`, and its proof explicitly
uses `ℤ`-freeness ("Since `A` is `ℤ`-free, `Hom(A,-)` is exact …"); for torsion `A`
the functor `Hom(A,-)` is not exact — its failure IS `Ext¹_ℤ(A,C)` — so the
dévissage argument breaks and there is no blueprint statement of a finite/torsion-`B`
dual-form iso.

**Verified refutation (exact, by hand).**  Take `G = ℤ/2` (cyclic),
`C = Rep.trivial ℤ G ℤ`, `B = Rep.trivial ℤ G (ZMod 2)`.  The hypotheses are
satisfiable (`ℤ/2` cyclic ⇒ `IsClassModule C`; `Ĥ²(ℤ/2,ℤ) ≅ ℤ/2` has a fundamental
cocycle; `B` is `Module.Finite ℤ`).  But `Hom_ℤ(ℤ/2, ℤ) = 0`, so the SOURCE
`Ĥⁱ(G, Hom(B,C)) = Ĥⁱ(G, 0) = 0` in every degree, while at `i = 2` the TARGET is
`Hom_ℤ(Ĥ⁰(ℤ/2, ℤ/2), Ĥ²(ℤ/2, ℤ)) = Hom_ℤ(ℤ/2, ℤ/2) = ℤ/2 ≠ 0`.  Hence
`nakayamaAdjoint C B 2 : 0 ⟶ ℤ/2` is not surjective, so not an iso: the naive
`Hom(-,ℤ)` dual pairing loses all torsion information.  (A correct torsion dual needs
a *divisible/injective* dualizing coefficient `ℚ/ℤ`, i.e. an `Ext`-corrected pairing,
not `Hom(-,C)`.)

The whole dévissage scaffold existed only to prove the false claim, so it has been
removed; the file now states the blueprint-faithful `ℤ`-free case, which reduces to
`tn_nakayama_tate` in one line.  See task
`dual-5-3-1-1-6-1-1-2-3-2-4-2-2-3-1-4-2-2-2-2-1-1-2-4-1-1-1-2-4-6-1` for the full
refutation and correction record.
-/

@[expose] public section

open CategoryTheory MonoidalCategory TateCohomology groupCohomology
open TateCohomology

namespace ClassFieldTheory.FiniteNakayamaTateCupIso

variable {G : Type} [Group G] [Finite G] [DecidableEq G]
variable (C : Rep ℤ G) (c : cocycles₂ C) (B : Rep ℤ G) [Module.Free ℤ B]

omit [DecidableEq G] in
include c in
/-- **Tate–Nakayama cup adjoint is an isomorphism for a `ℤ`-free coefficient `B`.**
The finite-group case of the blueprint's dual-form Tate–Nakayama theorem: for `B`
`ℤ`-free, `nakayamaAdjoint C B i` is an iso for every `i`.  Immediate from
`tn_nakayama_tate` (whose `[Module.Free ℤ A]` hypothesis is
exactly what makes `Hom(B,-)` exact; it CANNOT be dropped for torsion `B` — see the
module docstring's verified counterexample `G = ℤ/2`, `C = ℤ`, `B = ℤ/2`). -/
-- blueprint.tex tn:nakayama-tate (dual form; ℤ-free A, finitely-generated clause).
theorem isIso_nakayamaAdjoint_finite
    (hC : IsClassModule C) (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) (i : ℤ) :
    IsIso (nakayamaAdjoint C B i) :=
  tn_nakayama_tate C c hC hγ B i

end ClassFieldTheory.FiniteNakayamaTateCupIso
