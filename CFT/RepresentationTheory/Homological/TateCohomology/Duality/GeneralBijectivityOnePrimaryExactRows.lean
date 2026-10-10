/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityOnePrimaryRows

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimaryRows


/-!
# The exact rows of the `i = 1` seam `p`-primary five-lemma ladder (`dual-5-3-1-1-2`)

Task `dual-5-3-1-1-2`.  Seam-degree, `p`-primary analog of `GeneralBijectivityRows`
(`dual-4-4-rows`) and its pos sibling `GeneralBijectivityPosPrimaryRows`
(`dual-5-2-2-2`): the horizontal `Function.Exact` facts of the two rows of the
`i = 1` five-lemma ladder for the bijectivity of `thetaOnePrimaryMap`
(`CFT/Duality/PrimaryComponentOneIso.lean`, blueprint `dual:abstract`(ii) /
`dual:ii-content` Step 3, degree `i = 1`).

## The seam subtlety

The five columns of the middle-degree-`1` five lemma straddle the seam
`Ĥ⁰ → Ĥ¹`.  As explained in `GeneralBijectivityOnePrimaryRows`, the outer degree-`0`
nodes are **profinite** (`p`-Sylow comap subgroups of `tateProfinite _ 0`), while
the inner degree-`1` nodes are **discrete torsion** (`AddCommGroup.primaryComponent`
of `tateProfinite _ 1`).  The connecting rung `f₂ = ladderMapF2One` crosses the
seam, and it is well-defined precisely because — with `C` `p`-divisible — the dual
sequence is SHORT exact (threaded as the parameter `hSE`, the `Ext¹ = 0` datum
established in `dual-5-3-1-1-1`) and the level-compact `\UN`-surjectivity reaches
`Ĥ⁰`.

## This module (upper row)

The three upper-row exactness nodes of the `p`-part level-compact Tate LES
(`cf:tate-les-lc`(iii), `CFT/ClassFormations/TateLESStatementPPart.lean`) of the
dual sequence `0 → Hom(A,C) → Hom(F,C) → Hom(R,C) → 0`, re-exposed as
`Function.Exact` of the seam upper ladder maps
`ladderMapF1One`/`ladderMapF2One`/`ladderMapF3One`/`ladderMapF4One`
(`CFT/Duality/GeneralBijectivityOnePrimaryRows.lean`):

* **`exactU₄One`** — node `Θ¹(B₂)(p)`, `Function.Exact f₃ f₄` (both degree-`1`
  discrete `primaryComponent` maps; the underlying exactness is `cf:tate-les-lc`(iii)
  degree-`1` `A`-node, `tateLES_pPart`(b1⁺) at degree `1`).  Seam re-exports of
  `ladderMapF3Pos`/`ladderMapF4Pos` at `i = 1`.
* **`exactU₃One`** — node `Θ¹(B₁)(p)`, `Function.Exact f₂ f₃`; the connecting rung
  `f₂` lands in the discrete degree-`1` `primaryComponent`.
* **`exactU₂One`** — node `Θ⁰(B₃)(p)`, `Function.Exact f₁ f₂`; the seam-crossing
  node where the profinite degree-`0` `p`-Sylow source meets the connecting map.

Proofs are **landed here** (proof task `dual-5-3-1-1-2-1`): `exactU₄One` consumes
the degree-`1` `A`-node clause of `tateLES_pPart`; `exactU₃One`/`exactU₂One`
transport the concrete seam boundary node exactness `tateδ0pGen_exact_at_A'` /
`tateδ0pGen_exact_at_A''` onto the incarnation `p`-Sylow comap subgroups through
the `seamSrcEquiv` ladder.  The **lower row** (the
`ℚ/ℤ`-Pontryagin dual of the A-side `p`-part Tate LES of `0 → R → F → A → 0`) is
carried by the sibling task `dual-5-3-1-1-2-2`, which also needs the seam lower
connecting rung `ladderMapG2One` (`dual-5-3-1-1-1-3-1`).

All exactness facts are carried faithfully from `cf:tate-les-lc` (no added
hypotheses beyond the short-exactness datum `hSE`).

Blueprint `dual:abstract`(ii) / `dual:ii-content` Step 3 (five-lemma ladder rows,
`i = 1` seam; upper row); `cf:tate-les-lc`(iii) (`p`-part level-compact Tate LES).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Incarnation transport of the degree-`0` profinite `p`-Sylow.** For an
incarnation equivalence `e : H ≃+ Θ⁰(B)` the profinite `p`-Sylow
`abelianProfinitePSylow p (Θ⁰(B))` transports (via `e.symm`) to its comap
subgroup `(abelianProfinitePSylow p (Θ⁰(B))).comap e`, the `p`-part carrier the
seam degree-`0` ladder maps `ladderMapF1One`/`ladderMapF2One` live on.  Its
underlying map sends `a ↦ e.symm ↑a`. -/
noncomputable def seamSrcEquiv {H : Type} [AddCommGroup H] (B : Rep ℤ G) (p : ℕ)
    (e : H ≃+ ↥(tateProfinite B 0)) :
    abelianProfinitePSylow p (↥(tateProfinite B 0)) ≃+
      ↥((abelianProfinitePSylow p (↥(tateProfinite B 0))).comap e.toAddMonoidHom) :=
  (AddEquiv.addSubgroupMap e.symm (abelianProfinitePSylow p (↥(tateProfinite B 0)))).trans
    (AddEquiv.addSubgroupCongr
      (AddSubgroup.comap_equiv_eq_map_symm' e
        (abelianProfinitePSylow p (↥(tateProfinite B 0)))).symm)

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem seamSrcEquiv_coe {H : Type} [AddCommGroup H] (B : Rep ℤ G) (p : ℕ)
    (e : H ≃+ ↥(tateProfinite B 0))
    (a : abelianProfinitePSylow p (↥(tateProfinite B 0))) :
    ((seamSrcEquiv B p e a : ↥((abelianProfinitePSylow p (↥(tateProfinite B 0))).comap
        e.toAddMonoidHom)) : H) = e.symm (a : ↥(tateProfinite B 0)) := rfl

section UpperRow

variable {B₁ B₂ B₃ : Rep ℤ G} (S : LevelCompactSES B₁ B₂ B₃)
  (hSE : (ShortComplex.mk S.i S.j S.hij).ShortExact) (p : ℕ) [Fact p.Prime]
  {H₂ H₃ : Type} [AddCommGroup H₂] [AddCommGroup H₃]
  (eSrc₂ : H₂ ≃+ ↥(tateProfinite B₂ 0)) (eSrc₃ : H₃ ≃+ ↥(tateProfinite B₃ 0))

include hSE in
-- blueprint.tex dual:abstract (ii) Step 3 / cf:tate-les-lc (iii) (upper row, node Θ¹(B₂)(p), i = 1)
/-- **`exactU₄One`** (`cf:tate-les-lc`(iii)(b1⁺), node `Θ¹(B₂)(p)`, `i = 1`):
`Function.Exact f₃ f₄`, exactness at the discrete degree-`1` `A`-node of the
`p`-part level-compact Tate LES.  Both maps are `primaryComponent` restrictions
(the seam re-exports `ladderMapF3One`/`ladderMapF4One` of the generic pos maps at
`i = 1`); the underlying exactness is the degree-`1` `A`-node clause of
`tateLES_pPart`. -/
theorem exactU₄One :
    Function.Exact (ladderMapF3One S p) (ladderMapF4One S p) := by
  obtain ⟨δ, δ₀p, _hagree, _hcoh, _hb1neg, hb1pos, _hb2neg, _hb2pos, _hb2zero,
    _hb3neg, _hb3pos, _hb3zero⟩ :=
    tateLES_pPart S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA''
      S.hi S.hj S.hUN hSE p
  exact hb1pos 1 (by omega)

-- blueprint.tex dual:abstract (ii) Step 3 / cf:tate-les-lc (iii) (upper row, node Θ¹(B₁)(p), i = 1)
/-- **`exactU₃One`** (`cf:tate-les-lc`(iii)(b3⁺), node `Θ¹(B₁)(p)`, `i = 1`):
`Function.Exact f₂ f₃`, exactness at the discrete degree-`1` `A'`-node, where the
seam connecting rung `f₂ = ladderMapF2One` (`Ĥ⁰ → Ĥ¹`) meets the same-degree map
`f₃ = ladderMapF3One`.  The underlying exactness is the `A'`-node clause of the
seam connecting map `tateδUnbounded … 0` (recast to degree `1`), restricted to the
`p`-primary component. -/
theorem exactU₃One :
    Function.Exact (ladderMapF2One S p hSE eSrc₃) (ladderMapF3One S p) := by
  have hp : p.Prime := Fact.out
  -- The concrete degree-`0 → 1` boundary node exactness (`cf:tate-les-lc`(iii)(b3⁰)).
  have hEx := tateδ0pGen_exact_at_A' S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA''
    S.hi S.hj S.hUN hSE p hp
  -- Transport onto the incarnation `p`-Sylow comap subgroup via `seamSrcEquiv`.
  refine (Function.Exact.iff_of_ladder_addEquiv (seamSrcEquiv B₃ p eSrc₃)
    (AddEquiv.refl _) (AddEquiv.refl _) ?_ ?_).mpr hEx
  · ext a
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_ofClass, AddEquiv.refl_apply]
    -- `rw`, not `simp only`: the `rfl` lemmas below would be applied as `dsimp` steps,
    -- i.e. by unfolding `seamSrcEquiv` / `tateδ0pGen` at default transparency.
    rw [ladderMapF2One_coe_eq_tateδ0Gen, seamSrcEquiv_coe, AddEquiv.apply_symm_apply,
      tateδ0pGen_coe]
  · ext a; rfl

-- blueprint.tex dual:abstract (ii) Step 3 / cf:tate-les-lc (iii) (upper row, node Θ⁰(B₃)(p), i = 1)
/-- **`exactU₂One`** (`cf:tate-les-lc`(iii)(b2⁺), node `Θ⁰(B₃)(p)`, `i = 1`):
`Function.Exact f₁ f₂`, exactness at the profinite degree-`0` `A''`-node, the
seam-crossing node where the profinite `p`-Sylow source map `f₁ = ladderMapF1One`
(degree `0`) meets the connecting rung `f₂ = ladderMapF2One` into the discrete
degree-`1` `primaryComponent`.  The underlying exactness is the level-compact
degree-`0` `A''`-node clause of `cf:tate-les-lc`(iii) (which reaches `Ĥ⁰` through
the `\UN`-surjectivity `hUN` and the short-exactness `hSE`). -/
theorem exactU₂One :
    Function.Exact (ladderMapF1One S p eSrc₂ eSrc₃) (ladderMapF2One S p hSE eSrc₃) := by
  have hp : p.Prime := Fact.out
  -- The concrete degree-`0` boundary node exactness (`cf:tate-les-lc`(iii)(b2⁰)).
  have hEx := tateδ0pGen_exact_at_A'' S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA''
    S.hi S.hj S.hUN hSE p hp
  -- Transport onto the incarnation `p`-Sylow comap subgroups via `seamSrcEquiv`.
  refine (Function.Exact.iff_of_ladder_addEquiv (seamSrcEquiv B₂ p eSrc₂)
    (seamSrcEquiv B₃ p eSrc₃) (AddEquiv.refl _) ?_ ?_).mpr hEx
  · ext a
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_ofClass]
    rw [ladderMapF1One_coe, seamSrcEquiv_coe, seamSrcEquiv_coe, AddEquiv.apply_symm_apply,
      pPrimaryMap_coe, LevelCompactSES.mapj]
  · ext a
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_ofClass, AddEquiv.refl_apply]
    -- `rw`, not `simp only`: the `rfl` lemmas below would be applied as `dsimp` steps,
    -- i.e. by unfolding `seamSrcEquiv` / `tateδ0pGen` at default transparency.
    rw [ladderMapF2One_coe_eq_tateδ0Gen, seamSrcEquiv_coe, AddEquiv.apply_symm_apply,
      tateδ0pGen_coe]

end UpperRow

end TateCohomology
