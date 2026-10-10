/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeInflation

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeCompat

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupCohomologyDelta


/-!
# δ-naturality of the genuine-fine quotient inflation `RelativeInflation.tateInflation`

This module is the `RelativeInflation.tateInflation` analogue of
`ClassFieldTheory.tateSurjInflation_comp_tateδ`
(`CFT/ClassFormations/TateSurjInflationDelta.lean`): it establishes that the
genuine-fine inflation along a quotient `Γ' ↠ Γ'⧸N`
(`ClassFieldTheory.RelativeInflation.tateInflation N M n`,
`RelativeInflation.lean:112`) commutes with the Tate connecting homomorphism
`TateCohomology.δ` along a short exact sequence `S : ShortComplex (Rep ℤ Γ')`, read on the
source side through the `N`-invariants coefficient functor
`Rep.quotientToInvariantsFunctor ℤ N`.

Concretely, for a short exact sequence `S` of `Γ'`-modules whose `N`-invariants
short complex `S.map (Rep.quotientToInvariantsFunctor ℤ N)` is *also* short exact
(so the source-side `TateCohomology.δ` exists — this is the "appropriate `N`-invariants
behaviour" of a dimension-shift SES of ℤ-free ℤ-split modules), and a Tate degree
`n ≥ 1`, the square

```
Ĥⁿ(Γ'⧸N, S.X₃ᴺ)  --tateδ_inv-->  Ĥⁿ⁺¹(Γ'⧸N, S.X₁ᴺ)
      |                                 |
  inf_{X₃}                          inf_{X₁}
      v                                 v
Ĥⁿ(Γ', S.X₃)     --tateδ_S---->   Ĥⁿ⁺¹(Γ', S.X₁)
```

commutes (`tateInflation_comp_tateδ`):

```
tateInflation N S.X₃ n ≫ TateCohomology.δ hS n
  = TateCohomology.δ hSinv n ≫ tateInflation N S.X₁ (n+1).
```

Note on orientation: `tateInflation N · n` maps *from* the `Γ'⧸N`-side *to* the
`Γ'`-side, so the only type-correct square is the one above — the source-side
`TateCohomology.δ hSinv` sits on the `Γ'⧸N`-side (before inflation) and the target-side
`TateCohomology.δ hS` sits on the `Γ'`-side (after inflation).  (The deliverable prose in the
task file labels the two `TateCohomology.δ` occurrences the other way round; that labelling
does not typecheck, and the statement below is the faithful one.)

## Route

`tateInflation N M n` is (a positive-range Tate transport of) the ordinary
change-of-group inflation `RelativeInflation.inflation N M n`, which is by
definition `groupCohomology.map (QuotientGroup.mk' N) (Mᴺ ↪ M) n`.  We reduce the
Tate square to the group-cohomology δ-naturality of that inflation along the two
short exact sequences, which is the existing library lemma
`TateCohomology.inf_comm_δ` (ChangeCompat.lean) taken in `.symm` orientation
(that lemma is itself the instance of the general cross-group δ-naturality
`TateCohomology.map_comm_δ` along `f = QuotientGroup.mk' N`).
We then transport through the Tate ↔ group-cohomology δ comparison
`TateCohomology.tateδ_comp_isoGroupCohomology` at both endpoints.

Source anchors: `blueprint.tex foundations:inf-res` (Prop. 1.29, inflation across
a quotient), `blueprint.tex foundations:tate-les` (Thm. 1.12, the Tate connecting
map and its naturality).
-/

@[expose] public section

open CategoryTheory groupCohomology
open TateCohomology

namespace ClassFieldTheory.RelativeInflation

variable {Γ' : Type} [Group Γ'] (N : Subgroup Γ') [N.Normal]

-- Route P (p15-finite-refactor-8-1): Fintype hypothesis binders are generalized to
-- [Finite _]; the enumerations that Mathlib's Tate API binds (`[Fintype G]`) are supplied
-- locally from `Fintype.ofFinite` (proof-irrelevance defeq, Route-P idiom).  Declared as
-- narrow named instances rather than a file-level `attribute [local instance]`
-- (PORT_STANDARD.md rule 1), exactly as `CFT/ClassFormations/RelativeInflation.lean` does;
-- the instance *term* is the same `Fintype.ofFinite _` that `CFT/Foundations/Tate.lean`
-- pins into the statements consumed below.
noncomputable local instance instFintypeGammaRelInflΔ [Finite Γ'] : Fintype Γ' :=
  Fintype.ofFinite _

noncomputable local instance instFintypeQuotRelInflΔ [Finite (Γ' ⧸ N)] : Fintype (Γ' ⧸ N) :=
  Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
/-- **δ-naturality of `tateInflation N · n` across a dimension-shift SES.**
For a short exact sequence `S` of `Γ'`-modules whose `N`-invariants short complex
`S.map (Rep.quotientToInvariantsFunctor ℤ N)` is short exact (`hSinv`, e.g. the
`N`-invariants of a ℤ-split SES of ℤ-free modules), and a Tate degree `n ≥ 1`,
the genuine-fine quotient inflation `RelativeInflation.tateInflation N · n`
commutes with the Tate connecting homomorphism `TateCohomology.δ`:

```
tateInflation N S.X₃ n ≫ TateCohomology.δ hS n
  = TateCohomology.δ hSinv n ≫ tateInflation N S.X₁ (n+1).
```

The source-side `TateCohomology.δ hSinv` lives on the `Γ'⧸N`-side (`N`-invariants
coefficients), the target-side `TateCohomology.δ hS` on the `Γ'`-side.  This is the output
δ-naturality lemma required by the genuine deflation–cup diagonal step, the
`tateInflation` analogue of `tateSurjInflation_comp_tateδ`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) / foundations:tate-les (Thm. 1.12)
-- Long proof (≈85 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  The mathematical content is three lines: the ordinary
--   δ-naturality of inflation (`TateCohomology.inf_comm_δ`) plus the Tate↔ordinary δ comparison
--   (`tateδ_comp_isoGroupCohomology`) at each of the two ends.  The remaining length is the
--   category-theoretic reassociation of the resulting square, and the fact that the source
--   object appears in two presentations (`fixedRep N S.Xᵢ` versus the functor image
--   `(S.map (Rep.quotientToInvariantsFunctor ℤ N)).Xᵢ`), which `rw`/`simp` refuse to
--   associate through — hence the explicit term-mode `calc` at the end.
-- * General lemma to extract, or a construction to fix?  Nothing of ours is missing: the two
--   reusable facts are already lemmas (`inf_comm_δ`, `tateδ_comp_isoGroupCohomology`), and the
--   ported `erw`s disappeared once `RelativeInflation.inflation`/`tateInflation` were tagged
--   `@[implicit_reducible]` during this port.  What is left is an *upstream* construction
--   point: Mathlib's `Rep.quotientToInvariantsFunctor` is not `implicit_reducible`, so the two
--   presentations of `S.Xᵢᴺ` are not interchangeable at `.implicit` transparency.  That is the
--   declared seam of this declaration (`dashboard/annotations.json`, cause `upstream`).
-- * Strategy suboptimal or circular?  Not circular (it uses only the ordinary-cohomology
--   square and the comparison isos).  The `calc` block is the honest form of the last step:
--   the alternative, more `erw`, is exactly what the standard forbids.
theorem tateInflation_comp_tateδ [Finite Γ'] [Finite (Γ' ⧸ N)]
    {S : ShortComplex (Rep ℤ Γ')} (hS : S.ShortExact)
    (hSinv : (S.map (Rep.quotientToInvariantsFunctor ℤ N)).ShortExact)
    (n : ℕ) [NeZero n] :
    tateInflation N S.X₃ n ≫ TateCohomology.δ hS (n : ℤ)
      = TateCohomology.δ hSinv (n : ℤ) ≫ tateInflation N S.X₁ (n + 1) := by
  have : NeZero (n + 1) := ⟨by omega⟩
  -- Group-cohomology δ-naturality of the underlying inflation, reusing the existing
  -- library lemma `TateCohomology.inf_comm_δ` (ChangeCompat.lean).  That lemma is
  -- stated as `δ_Sinv ≫ inf X₁ = inf X₃ ≫ δ_S` over a general coefficient ring with
  -- `les_δ` (a reducible abbrev of `groupCohomology.δ`); its `.symm` is exactly this
  -- `GC`, re-presented via `inflation N · = inf · N` (definitional).
  have GC : inflation N S.X₃ n ≫ groupCohomology.δ hS n (n + 1) rfl
      = groupCohomology.δ hSinv n (n + 1) rfl ≫ inflation N S.X₁ (n + 1) :=
    (TateCohomology.inf_comm_δ hS N hSinv n (n + 1) rfl).symm
  -- Tate ↔ group-cohomology δ comparison on the `Γ'`-side (target of inflation);
  -- clean objects (plain `S.Xᵢ`).  The comparison's degree-relabel `eqToHom`
  -- (`(n:ℤ)+1 = ((n+1:ℕ):ℤ)`) drops out against the `eqToHom`-free form by defeq.
  have cmpS : (tateCohomologyIsoGroupCohomology S.X₃ n).hom
        ≫ groupCohomology.δ hS n (n + 1) rfl
      = TateCohomology.δ hS (n : ℤ) ≫ (tateCohomologyIsoGroupCohomology S.X₁ (n + 1)).hom :=
    tateδ_comp_isoGroupCohomology hS n
  -- Tate ↔ group-cohomology δ comparison on the `Γ'⧸N`-side (source of inflation),
  -- re-typed from the natural functor-image form `(S.map …).Xᵢ` to the `fixedRep`
  -- form used by the unfolded `tateInflation` (the objects are defeq; this is the
  -- `eY := eY_nat` re-typing trick from `tateSurjInflation_comp_tateδ`).
  have cmpInv : (tateCohomologyIsoGroupCohomology (fixedRep N S.X₃) n).hom
        ≫ groupCohomology.δ hSinv n (n + 1) rfl
      = TateCohomology.δ hSinv (n : ℤ)
          ≫ (tateCohomologyIsoGroupCohomology (fixedRep N S.X₁) (n + 1)).hom :=
    tateδ_comp_isoGroupCohomology hSinv n
  -- Target-side comparison solved for `δ hS` in the `Iso.inv`-conjugated shape.
  have eS : (tateCohomologyIsoGroupCohomology S.X₃ n).inv ≫ TateCohomology.δ hS (n : ℤ)
        ≫ (tateCohomologyIsoGroupCohomology S.X₁ (n + 1)).hom
      = groupCohomology.δ hS n (n + 1) rfl := by
    rw [← cmpS, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  -- Target-side comparison solved for `TateCohomology.δ hS` in the `Iso.inv` shape.  Clean
  -- objects (plain `S.Xᵢ`); only the degree relabel remains, and plain `rw` now matches
  -- through it (the port's `erw` here became unnecessary once `inflation`/`tateInflation`
  -- were tagged `implicit_reducible`).
  have hFin : (tateCohomologyIsoGroupCohomology S.X₃ n).inv ≫ TateCohomology.δ hS (n : ℤ)
      = groupCohomology.δ hS n (n + 1) rfl
          ≫ (tateCohomologyIsoGroupCohomology S.X₁ (n + 1)).inv := by
    rw [Iso.eq_comp_inv, Category.assoc]
    exact eS
  -- Unfold both `tateInflation`s and right-associate.  Then, working on the LHS (whose
  -- Tate connecting map `TateCohomology.δ hS` is `fixedRep`-free): rewrite the target-side Tate
  -- δ to group-cohomology δ (`hFin`), transport across the δ-naturality square (`GC`,
  -- searched on its clean `inf ≫ δ hS` side), and close against the RHS with the
  -- source-side comparison `cmpInv` whiskered by the remaining inflation (`exact`
  -- uses default transparency, absorbing the `fixedRep = (S.map …)` object bridge and
  -- the `↑n+1 = ↑(n+1)` degree cast).
  simp only [tateInflation, Category.assoc]
  rw [hFin, reassoc_of% GC]
  -- Goal:
  --   `I₃.h ≫ (δ hSinv ≫ inf₁) ≫ IM₁.i = TateCohomology.δ hSinv ≫ I₁.h ≫ inf₁ ≫ IM₁.i`.
  -- The `δ hSinv ≫ inf₁` composite glues the `S.map …` presentation of `δ hSinv` to the
  -- `fixedRep` presentation of `inf₁` (defeq objects); this glued composite is not
  -- type-correct at `instances` transparency, so `rw`/`simp` associativity normalisers
  -- refuse it.  We close by an explicit term-mode `calc` (elaborated at default
  -- transparency) using the whisker/`Category.assoc` combinators and the source-side
  -- comparison `cmpInv`.
  calc (tateCohomologyIsoGroupCohomology (fixedRep N S.X₃) n).hom
          ≫ (groupCohomology.δ hSinv n (n + 1) rfl ≫ inflation N S.X₁ (n + 1))
          ≫ (tateCohomologyIsoGroupCohomology S.X₁ (n + 1)).inv
      = (tateCohomologyIsoGroupCohomology (fixedRep N S.X₃) n).hom
          ≫ groupCohomology.δ hSinv n (n + 1) rfl
          ≫ inflation N S.X₁ (n + 1)
          ≫ (tateCohomologyIsoGroupCohomology S.X₁ (n + 1)).inv :=
        (tateCohomologyIsoGroupCohomology (fixedRep N S.X₃) n).hom ≫=
          Category.assoc (groupCohomology.δ hSinv n (n + 1) rfl) (inflation N S.X₁ (n + 1))
            (tateCohomologyIsoGroupCohomology S.X₁ (n + 1)).inv
    _ = ((tateCohomologyIsoGroupCohomology (fixedRep N S.X₃) n).hom
          ≫ groupCohomology.δ hSinv n (n + 1) rfl)
          ≫ inflation N S.X₁ (n + 1)
          ≫ (tateCohomologyIsoGroupCohomology S.X₁ (n + 1)).inv :=
        (Category.assoc (tateCohomologyIsoGroupCohomology (fixedRep N S.X₃) n).hom
          (groupCohomology.δ hSinv n (n + 1) rfl)
          (inflation N S.X₁ (n + 1) ≫ (tateCohomologyIsoGroupCohomology S.X₁ (n + 1)).inv)).symm
    _ = (TateCohomology.δ hSinv (n : ℤ)
          ≫ (tateCohomologyIsoGroupCohomology (fixedRep N S.X₁) (n + 1)).hom)
          ≫ inflation N S.X₁ (n + 1)
          ≫ (tateCohomologyIsoGroupCohomology S.X₁ (n + 1)).inv :=
        cmpInv =≫ (inflation N S.X₁ (n + 1) ≫ (tateCohomologyIsoGroupCohomology S.X₁ (n + 1)).inv)
    _ = TateCohomology.δ hSinv (n : ℤ)
          ≫ (tateCohomologyIsoGroupCohomology (fixedRep N S.X₁) (n + 1)).hom
          ≫ inflation N S.X₁ (n + 1)
          ≫ (tateCohomologyIsoGroupCohomology S.X₁ (n + 1)).inv :=
        Category.assoc (TateCohomology.δ hSinv (n : ℤ))
          (tateCohomologyIsoGroupCohomology (fixedRep N S.X₁) (n + 1)).hom
          (inflation N S.X₁ (n + 1) ≫ (tateCohomologyIsoGroupCohomology S.X₁ (n + 1)).inv)

end ClassFieldTheory.RelativeInflation
