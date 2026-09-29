/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.Homology
import CFT.Foundations.Shapiro
import CFT.Foundations.TateChangeOfGroup
import CFT.Foundations.TateGroupHomologyDelta

/-!
# δ-square for the RHS Shapiro composite (complete-resolution side)

This file records the single-step δ-compatibility of the **RHS Shapiro composite**
with the dimension-shift short exact sequence, i.e. part (a.1) of the
uniqueness/dimension-shift engine (task
`profinite-cohom-18-2-4-1-1-1-3-1-2-1-3-2-1-1`).

The RHS composite is already naturally a functor of a `K`-representation
`M : Rep k ↥K` (both factors take a `K`-rep directly):

  `RHS(M, n) : Ĥ^{-(n+1)}(G, Coind_K^G M) ⟶ Hₙ(K, M)`
            := `(tateSh K M i).hom ≫ (tateNegIsoHomology M i n hmn).hom`,  `i = -(n+1)`.

The main result `tateSh_comp_tateNegIsoHomology_delta_square` proves the commuting
square (degree step `n+1 → n`, Tate degree `-(n+2) → -(n+1)`):

  `TateCohomology.δ hcoind (-(n+2)) ≫ RHS(S.X₁, n)`
    `= RHS(S.X₃, n+1) ≫ groupHomology.δ hS (n+1) n rfl`.

All mathematical content lives in the two cited δ-squares (both already proven on
main); the glue here is `Category.assoc` plus the two rewrites, exactly as
`groupHomology.indIso_naturality_δ` (`ShapiroHomologyDelta.lean`) tiles its two
factor δ-squares:

* the tateSh δ-square (`= tateCohomologyCoindIso` as a morphism of Tate
  δ-functors) `CFT.Foundations.tateCohomologyCoindIso_naturality_δ`
  (`CFT/Foundations/TateChangeOfGroup.lean`); recall
  `tateSh K M i = tateCohomologyCoindIso M i` (`CFT/Foundations/Shapiro.lean`).
* the tateNegIsoHomology δ-square (Tate↔homology δ intertwining)
  `CFT.Foundations.tateδ_comp_isoGroupHomology`
  (`CFT/Foundations/TateGroupHomologyDelta.lean`), applied over the group `K`;
  recall `tateNegIsoHomology M i n hmn = tateCohomologyIsoGroupHomology M i n hmn`
  (`CFT/ProfiniteCohomology/Homology.lean`).

-- blueprint.tex foundations:shapiro (Prop 1.13); foundations:restr-complete (Lemma 1.19);
--   foundations:tate-les (Thm 1.12)
-/

open CategoryTheory Rep Representation CFT.Foundations

namespace CFT.ProfiniteCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules.
noncomputable local instance instFintypeOfFiniteLocal (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-- The `Foundations.tateSh` wrapper spelled out: `tateSh H B n` *is*
`tateCohomologyCoindIso B n` (`CFT/Foundations/Shapiro.lean`).  This is the API lemma the
proof below rewrites with, instead of unfolding the definition inside the proof term
(PORT_STANDARD §2); its proper home is beside the definition in `Foundations.Shapiro`. -/
lemma tateSh_eq_tateCohomologyCoindIso (H : Subgroup G) [Finite ↥H] (B : Rep k ↥H) (n : ℤ) :
    tateSh H B n = tateCohomologyCoindIso B n := rfl

-- **RHS-composite δ-square (complete-resolution side).**
--
-- For a short exact sequence `S : ShortComplex (Rep k ↥K)` (the intended model is
-- `Foundations.shiftDownShortComplex M` with `S.X₃ = M`) together with its coinduced
-- short exact sequence over `G`
-- (`hcoind : (S.map (Rep.coindFunctor k K.subtype)).ShortExact`), the RHS Shapiro
-- composite `RHS(M, m) = (tateSh K M i).hom ≫ (tateNegIsoHomology M i m _).hom`
-- (`i = -(m+1)`) intertwines the Tate connecting map `TateCohomology.δ hcoind (-(n+2))` over
-- `G` of the coinduced sequence with the ordinary group-homology connecting map
-- `groupHomology.δ hS (n+1) n` over `K`:
--
--   `TateCohomology.δ hcoind (-(n+2)) ≫ RHS(S.X₁, n)`
--   `  = RHS(S.X₃, n+1) ≫ groupHomology.δ hS (n+1) n rfl`
--
-- (degree-(n+1) instance of RHS uses `i = -(n+2)`, degree-`n` instance uses
-- `i = -(n+1)`).
--
-- Tiled from the two cited δ-squares by `Category.assoc` + two rewrites, exactly as
-- `groupHomology.indIso_naturality_δ`.
--
-- blueprint.tex foundations:shapiro (Prop 1.13); foundations:restr-complete (Lemma 1.19);
--   foundations:tate-les (Thm 1.12) — RHS Shapiro composite intertwines δ
--
-- Length (50 lines, PORT_STANDARD rule 6): necessary and already minimal. (1) yes, but only
-- because the seven morphisms of the square are spelled out by `set` so that the closing
-- `Eq.trans` chain is purely formal; (2) nothing to extract — both mathematical inputs are cited
-- lemmas (`tateCohomologyCoindIso_naturality_δ`, `tateδ_comp_isoGroupHomology`); (3) the strategy
-- is the tiling idiom of `groupHomology.indIso_naturality_δ`, and it is not circular.
-- Declared seam (PORT_STANDARD §2; annotation key: this module ::
-- backward.isDefEq.respectTransparency=false :: tateSh_comp_tateNegIsoHomology_delta_square):
-- the *statement* composes `(tateSh K M i).hom ≫ (tateNegIsoHomology M i n _).hom`, whose two
-- Tate objects are interchangeable only after the transparent wrappers `Foundations.tateSh` and
-- `Foundations.tateCohomologyIsoGroupHomology` unfold.  The proof itself no longer unfolds them
-- (it rewrites with `tateSh_eq_tateCohomologyCoindIso` above); the residual seam is statement-level
-- and can only be removed by tagging the two wrappers at their definitions -- see
-- `dashboard/definitions/CFT.Foundations.tateSh.json`.
-- The docstring below is deliberately short: the seam marker must sit within three lines of the
-- declaration for `dashboard/tools/seamcheck.py` to see it, and Lean requires it above the
-- docstring.
set_option backward.isDefEq.respectTransparency false in
/-- **RHS-composite δ-square (complete-resolution side)**: the RHS Shapiro composite
intertwines the Tate connecting map with `groupHomology.δ` (details in the comment above). -/
theorem tateSh_comp_tateNegIsoHomology_delta_square (K : Subgroup G) [Finite ↥K]
    {S : ShortComplex (Rep k ↥K)} (hS : S.ShortExact)
    (hcoind : (S.map (Rep.coindFunctor k K.subtype)).ShortExact)
    (n : ℕ) [NeZero n] :
    -- The degree-`n` (X₁) instance is written at `(-(n+2))+1` — the same integer as
    -- `-(n+1)` — so that it composes *definitionally* with the codomain of
    -- `TateCohomology.δ hcoind (-(n+2))` (which lands in degree `(-(n+2))+1`); the `hmn` proof
    -- carries the `(-(n+2))+1 = -(n+1)` bookkeeping.
    TateCohomology.δ hcoind (-((n : ℤ) + 2)) ≫
        ((tateSh K S.X₁ ((-((n : ℤ) + 2)) + 1)).hom
          ≫ (tateNegIsoHomology S.X₁ ((-((n : ℤ) + 2)) + 1) n (by ring)).hom)
      = ((tateSh K S.X₃ (-((n : ℤ) + 2))).hom
            ≫ (tateNegIsoHomology S.X₃ (-((n : ℤ) + 2)) (n + 1) (by push_cast; ring)).hom)
        ≫ groupHomology.δ hS (n + 1) n rfl := by
  -- tateSh δ-square over the coinduced SES at Tate degree `-(n+2)` (lowering to `(-(n+2))+1`).
  have hSh := tateCohomologyCoindIso_naturality_δ hS hcoind (-((n : ℤ) + 2))
  -- hSh : TateCohomology.δ hcoind (-(n+2)) ≫ (tateCohomologyCoindIso S.X₁ ((-(n+2))+1)).hom
  --         = (tateCohomologyCoindIso S.X₃ (-(n+2))).hom ≫ TateCohomology.δ hS (-(n+2))
  -- tateNegIsoHomology δ-square over `K` at Tate degree `i = -(n+2)` (homology n+1 → n).
  have hNeg := tateδ_comp_isoGroupHomology hS n (-((n : ℤ) + 2)) (by ring)
  -- hNeg : (tateCohomologyIsoGroupHomology S.X₃ (-(n+2)) (n+1) _).hom ≫ δ hS (n+1) n rfl
  --          = TateCohomology.δ hS (-(n+2))
  --              ≫ (tateCohomologyIsoGroupHomology S.X₁ ((-(n+2))+1) n _).hom
  -- Put the goal and both squares into the same `tateCohomologyCoindIso` /
  -- `tateCohomologyIsoGroupHomology` normal form -- the spelling `hNeg` already has, so that
  -- the `set`s below abstract both syntactically and no definition has to be unfolded.
  simp only [tateSh_eq_tateCohomologyCoindIso, tateNegIsoHomology]
  -- Abbreviate every morphism to an opaque local, so the reassociation below is a
  -- purely formal computation and no heavy defeq/motive search is triggered (the
  -- idiom of `groupHomology.indIso_naturality_δ`).
  set a := TateCohomology.δ hcoind (-((n : ℤ) + 2)) with ha
  set t := TateCohomology.δ hS (-((n : ℤ) + 2)) with ht
  set c1 := (tateCohomologyCoindIso S.X₁ ((-((n : ℤ) + 2)) + 1)).hom with hc1
  set c3 := (tateCohomologyCoindIso S.X₃ (-((n : ℤ) + 2))).hom with hc3
  set d := groupHomology.δ hS (n + 1) n rfl with hd
  set h1 := (tateCohomologyIsoGroupHomology S.X₁ ((-((n : ℤ) + 2)) + 1) n
    (by ring)).hom with hh1
  set h3 := (tateCohomologyIsoGroupHomology S.X₃ (-((n : ℤ) + 2)) (n + 1)
    (by push_cast; ring)).hom with hh3
  -- Now `hSh : a ≫ c1 = c3 ≫ t`, `hNeg : h3 ≫ d = t ≫ h1`, and the goal is
  -- `a ≫ (c1 ≫ h1) = (c3 ≫ h3) ≫ d`.  Paste by an explicit `Eq.trans` chain
  -- (default transparency) of `Category.assoc` reassociations and the two squares.
  exact
    ((Category.assoc a c1 h1).symm).trans <|
      (congrArg (· ≫ h1) hSh).trans <|
        (Category.assoc c3 t h1).trans <|
          (congrArg (c3 ≫ ·) hNeg.symm).trans (Category.assoc c3 h3 d).symm

end CFT.ProfiniteCohomology
