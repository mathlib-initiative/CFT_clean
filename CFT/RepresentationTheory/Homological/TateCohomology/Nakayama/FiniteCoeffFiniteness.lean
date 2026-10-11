/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.Theorem


/-!
# Finite-coefficient finiteness corollary of Tate–Nakayama

For a **finite** group `G`, a class module `C : Rep ℤ G` with a chosen
fundamental class, and a **finite** `G`-module `B : Rep ℤ G`
(`[Module.Finite ℤ B]`, i.e. finitely generated over `ℤ` — the case that is *not*
covered by the `ℤ`-free engine `tn_nakayama_tate_finite`), the Tate cohomology of
the internal-hom coefficient `Hom_ℤ(B, C)` is finite in every degree:

    Finite (Ĥⁱ(G, Hom_ℤ(B, C)))                        for every `i : ℤ`.

This is `tn_nakayama_tate_finite_of_finite`, the named deliverable of the
finite-coefficient TN finiteness kernel.

## Route

The Tate–Nakayama cup adjoint `nakayamaAdjoint C B i` has domain `Ĥⁱ(G, Hom(B,C))`
and codomain

    (ihom Ĥ²⁻ⁱ(G, B)).obj Ĥ²(G, C)     ( = `(ihom (Ĥ²⁻ⁱ(G,B))).obj (Ĥ^{i+(2-i)}(G,C))` )

which is **finite** because:

* `Ĥ²⁻ⁱ(G, B)` is finite — `B` is finitely generated over `ℤ`, so
  `TateCohomology.finite_tateCohomology B (2 - i)` applies (no `ℤ`-freeness needed);
* `Ĥ²(G, C)` is finite — `#Ĥ²(G,C) = #G` for a class module
  (`natCard_tateCohomology_two`), so its cardinality is nonzero;
* an internal hom `(ihom X).obj Y = (X ⟶ Y)` between two finite abelian groups is
  finite (finitely many `ℤ`-linear maps between finite sets), transported across
  `ModuleCat.homLinearEquiv : ((ihom X).obj Y) ≃ₗ (X →ₗ[ℤ] Y)`.

`nakayamaAdjoint C B i` is an isomorphism for a `ℤ`-free `B` by `tn_nakayama_tate`;
transporting finiteness of the codomain across that iso gives finiteness of the
domain, exactly as in `tn_nakayama_tate_finite`.

## SPEC CORRECTION — `[Module.Free ℤ B]` is required (do not drop it)

An earlier version of `tn_nakayama_tate_finite_of_finite` claimed finiteness for a
**torsion** coefficient `B` by deferring `IsIso (nakayamaAdjoint C B i)` for torsion
`B` to a `sorry -- proof: …-2-4`.  **That `IsIso` fact is FALSE**: `blueprint.tex`
`tn:nakayama-tate` states the dual-form iso only for a `ℤ`-free `A`, and the naive
`Hom(-,C)` dual loses torsion information — verified counterexample `G = ℤ/2`,
`C = ℤ` trivial, `B = ℤ/2` trivial, where `Hom(B,C) = 0` (so the source is `0`) but
the codomain at `i = 2` is `ℤ/2 ≠ 0`.  The corollary is therefore restricted to a
`ℤ`-free `B` (matching the blueprint's finiteness clause) and the false-iso sorry is
removed.  See task
`dual-5-3-1-1-6-1-1-2-3-2-4-2-2-3-1-4-2-2-2-2-1-1-2-4-1-1-1-2-4-6-1` for the full
refutation and correction record.  (The codomain-finiteness lemma
`finite_nakayamaAdjoint_codomain` below is true and reusable for any
`[Module.Finite ℤ B]`; only the transport through the iso needs `ℤ`-freeness.)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TateCohomology groupCohomology

namespace TateCohomology

-- Enumerations obtained from `[Finite _]` via the proof-irrelevant `Fintype.ofFinite` local
-- instance (Route-P idiom). The source carried a file-level `attribute [local instance]
-- Fintype.ofFinite`, which the port standard (rule 1) forbids; a named `local instance` is
-- `instanceReducible`, so the statements below stay defeq-interchangeable with the
-- `Fintype.ofFinite _` spelling (TechDebt.md §21; idiom of `CFT/TateNakayama/Theorem.lean`).
noncomputable local instance instFintypeOfFiniteFiniteCoeffFiniteness (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {G : Type} [Group G] [Finite G] [DecidableEq G]
variable (C : Rep ℤ G) (c : cocycles₂ C)

omit [DecidableEq G] in
/-- **Finiteness of the `nakayamaAdjoint` codomain for a finitely generated `B`.**
The internal-hom target `(ihom Ĥ²⁻ⁱ(G,B)).obj Ĥ²(G,C)` of `nakayamaAdjoint C B i`
is a finite abelian group: `Ĥ²⁻ⁱ(G,B)` is finite (`B` f.g. over `ℤ`,
`foundations:annihilation`) and `Ĥ²(G,C)` is finite (class module,
`#Ĥ²(G,C) = #G`); `ℤ`-linear maps between finite groups form a finite set. -/
-- blueprint.tex tn:nakayama-tate (Hom form, finiteness clause): codomain finiteness
theorem finite_nakayamaAdjoint_codomain (hC : IsClassModule C) (B : Rep ℤ G)
    [Module.Finite ℤ B] (i : ℤ) :
    Finite ((ihom (tateCohomology B (2 - i))).obj
      (tateCohomology C (i + (2 - i)))) := by
  have hidx : i + (2 - i) = 2 := by ring
  rw [hidx]
  -- `Ĥ²⁻ⁱ(G,B)` finite: `B` is finitely generated over `ℤ`.
  have : Finite (tateCohomology B (2 - i)) :=
    finite_tateCohomology B (2 - i)
  -- `Ĥ²(G,C)` finite: `#Ĥ²(G,C) = #G ≠ 0` for a class module.
  have : Finite (tateCohomology C 2) := by
    have hcard := natCard_tateCohomology_two C hC
    exact Nat.finite_of_card_ne_zero (by rw [hcard]; exact Nat.card_pos.ne')
  -- `ℤ`-linear maps between finite groups form a finite set.
  have : Finite (↥(tateCohomology B (2 - i)) →ₗ[ℤ]
      ↥(tateCohomology C 2)) :=
    Finite.of_injective (DFunLike.coe) DFunLike.coe_injective
  -- `(ihom X).obj Y` is the morphism object `X ⟶ Y`; its carrier injects into the
  -- finite set of `ℤ`-linear maps `X →ₗ Y` via `ModuleCat.Hom.hom`.  (We route
  -- through the injective bridge rather than `homLinearEquiv` to avoid the
  -- `SMulCommClass ℤ ℤ` ℤ-module diamond on `Ĥ²(G,C)`.)
  exact Finite.of_injective
    (ModuleCat.Hom.hom :
      ((ihom (tateCohomology B (2 - i))).obj
          (tateCohomology C 2)) →
        (↥(tateCohomology B (2 - i)) →ₗ[ℤ]
          ↥(tateCohomology C 2)))
    ModuleCat.hom_injective

omit [DecidableEq G] in
/-- **Finite-coefficient finiteness corollary of Tate–Nakayama.**  For a finite
group `G`, a class module `C` with fundamental class `γ = [c]`, and a finite-rank
**`ℤ`-free** `G`-module `B` (`[Module.Free ℤ B] [Module.Finite ℤ B]`), the Tate
cohomology `Ĥⁱ(G, Hom_ℤ(B,C))` is finite in every degree `i`.

Proof: `nakayamaAdjoint C B i : Ĥⁱ(G, Hom(B,C)) ⟶ (ihom Ĥ²⁻ⁱ(G,B)).obj Ĥ²(G,C)`
is an isomorphism for the `ℤ`-free coefficient `B` (`tn_nakayama_tate`); its codomain
is finite (`finite_nakayamaAdjoint_codomain`), so the domain is finite by transport
across the iso.  Note we do **not** claim `Module.Finite ℤ (Hom(B,C))` (false for
general `C`); finiteness comes only through the Tate–Nakayama iso.  The `[Module.Free
ℤ B]` hypothesis is load-bearing — for torsion `B` the iso, and hence this transport,
fails (see the module docstring's verified counterexample). -/
-- blueprint.tex tn:nakayama-tate (Hom form, finiteness clause; ℤ-free A)
theorem tn_nakayama_tate_finite_of_finite (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (B : Rep ℤ G) [Module.Free ℤ B] [Module.Finite ℤ B] (i : ℤ) :
    Finite (tateCohomology ((Rep.ihom B).obj C) i) := by
  -- The TN cup adjoint is an iso for the `ℤ`-free coefficient `B`.
  have : IsIso (nakayamaAdjoint C B i) := tn_nakayama_tate C c hC hγ B i
  -- Its codomain is a finite abelian group.
  have : Finite ((ihom (tateCohomology B (2 - i))).obj
      (tateCohomology C (i + (2 - i)))) :=
    finite_nakayamaAdjoint_codomain C hC B i
  -- Transport finiteness across the iso, from codomain to domain.
  exact Finite.of_equiv _ (asIso (nakayamaAdjoint C B i)).toLinearEquiv.symm.toEquiv

end TateCohomology
