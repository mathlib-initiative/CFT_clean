/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimary

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PSylowDualFunctionExactRows

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESExactA'Unbounded

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESExactA''Unbounded


/-!
# The six exact-row lemmas of the pos `p`-primary five-lemma ladder (`dual-5-2-2-2`)

Task `dual-5-2-2-2`.  Pos, `p`-primary analog of `GeneralBijectivityRows`
(`dual-4-4-rows`).  Building on the extracted ladder maps
(`CFT/Duality/GeneralBijectivityPosPrimary.lean`, task `dual-5-2-2-1`), we prove
the `Function.Exact` facts consumed as `FiveLemmaLadder` row fields by the
`dual-5-2-2` final assembly.

## Status of this module

* **Upper row** — `exactU₂Pos`/`exactU₃Pos`/`exactU₄Pos`, the three exactness
  nodes of the `p`-part level-compact Tate LES of `groupCohomology.dualSC SA C`
  (`cf:tate-les-lc`(iii), degree-`≥ 1` discrete-torsion half, `primaryComponent`),
  re-exposed as `Function.Exact` of the upper ladder `AddMonoidHom`s
  `ladderMapF1Pos…F4Pos` (analog of `exactU₂/U₃/U₄`).  **LANDED here.**
* **Lower row** — the three exactness nodes of the `ℚ/ℤ`-dual of the A-side
  `p`-part positive Tate LES (analog of `exactL₂/L₃/L₄`), re-exposed as
  `Function.Exact` of the lower ladder `AddMonoidHom`s
  `ladderMapGrhoPos`/`ladderMapGpiPos`/`ladderMapG2Pos`.  **LANDED here** (task
  `dual-5-2-2-2-lower`), proved by consuming the packaged A-side negative-degree
  `p`-Sylow `ℚ/ℤ`-dual rows `pSylowDualRow_exact_at_DF/_at_DA/_at_DR`
  (`CFT/Duality/PSylowDualFunctionExactRows.lean`, task
  `dual-5-2-2-2-lowerexact-3`).

## Upper-row content

Exactly as in `dual-4-4-rows`, the content is reconciling the `eqToHom` degree
cast baked into `ladderMapF2Pos` (`(i-1)+1` vs `i`) — but now everything is
wrapped by the discrete-torsion `p`-primary-component functor
`primaryComponentMap`, so the reconciliation runs through the primary-component
degree cast `ppCast` (functorial image of the `tateProfinite` degree cast).  The
underlying degree-`≥ 1` exactness is `tateLES_pPart`(b1⁺) for the same-degree
`A`-node and `exact_primaryComponentMap` applied to
`tateδUnbounded_exact_at_A'/''_nonneg` for the connecting-map nodes.

Blueprint `dual:abstract`(ii) / `dual:ii-content` Step 3 (the five-lemma ladder
rows, `i ≥ 2`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## `p`-primary-component functoriality and the primary-component degree cast -/

section PrimaryCast

/-- **`p`-primary-component functor respects composition.** -/
theorem primaryComponentMap_comp {X Y Z : Type*}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (f : X →+ Y) (g : Y →+ Z) (p : ℕ) :
    primaryComponentMap (g.comp f) p
      = (primaryComponentMap g p).comp (primaryComponentMap f p) := by
  ext x; rfl

/-- **`primaryComponentMap` preserves injectivity.** -/
theorem primaryComponentMap_injective {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {f : X →+ Y} (hf : Function.Injective f) (p : ℕ) :
    Function.Injective (primaryComponentMap f p) := by
  intro a b hab
  exact Subtype.ext (hf (congrArg Subtype.val hab))

/-- **The additive degree-cast bijection** on `p`-primary components of
`tateProfinite`, `primaryComponent (tateProfinite B m) p ≃+
primaryComponent (tateProfinite B n) p`, from a degree equality `m = n`.  The
`p`-primary analog of `tpCast` (`GeneralBijectivityRows`). -/
noncomputable def ppCast (B : Rep ℤ G) (p : ℕ) {m n : ℤ} (h : m = n) :
    (AddCommGroup.primaryComponent (↥(tateProfinite B m)) p) ≃+
      (AddCommGroup.primaryComponent (↥(tateProfinite B n)) p) := by
  subst h; exact AddEquiv.refl _

omit [TotallyDisconnectedSpace G] in
/-- `ppCast` at a reflexive degree equality is the identity (the unfolding point of `ppCast`). -/
theorem ppCast_rfl (B : Rep ℤ G) (p : ℕ) (m : ℤ) :
    ppCast B p (rfl : m = m) = AddEquiv.refl _ := rfl

omit [TotallyDisconnectedSpace G] in
/-- The `p`-primary-component functor image of a `tateProfinite` degree-cast
`eqToHom` is the `ppCast` bijection. -/
theorem primaryComponentMap_eqToHom_eq_ppCast {B : Rep ℤ G} {m n : ℤ} (h : m = n)
    (hc : tateProfinite B m = tateProfinite B n) (p : ℕ) :
    primaryComponentMap ((eqToHom hc).hom.toAddMonoidHom) p
      = (ppCast B p h).toAddMonoidHom := by
  subst h
  rw [ppCast_rfl]
  ext x
  simp [eqToHom_refl, primaryComponentMap]

omit [TotallyDisconnectedSpace G] in
/-- **Naturality of the `p`-primary degree cast** for any degree-parametrised
family of `tateProfinite` maps. -/
theorem ppCast_comp_natural {X Y : Rep ℤ G} (p : ℕ)
    (Φ : (k : ℤ) → (tateProfinite X k ⟶ tateProfinite Y k)) {m n : ℤ} (h : m = n) :
    (primaryComponentMap (Φ n).hom.toAddMonoidHom p).comp (ppCast X p h).toAddMonoidHom
      = (ppCast Y p h).toAddMonoidHom.comp
          (primaryComponentMap (Φ m).hom.toAddMonoidHom p) := by
  subst h
  rw [ppCast_rfl, ppCast_rfl]
  ext x
  rfl

end PrimaryCast

/-! ## Upper-row exactness (`p`-part level-compact Tate LES, degree-`≥ 1` half) -/

section Upper

variable {B₁ B₂ B₃ : Rep ℤ G} (S : LevelCompactSES B₁ B₂ B₃)
  (hSE : (ShortComplex.mk S.i S.j S.hij).ShortExact) (p : ℕ) [Fact p.Prime]
  (i : ℤ) (hi : 2 ≤ i)

omit [Fact (Nat.Prime p)] in
/-- The `ladderMapF2Pos` connecting rung factors as the `p`-primary degree cast
after the `p`-primary restriction of the positive connecting map
`tateδUnbounded … (i-1)` (the pos analog of `ladderMapF2_eq`). -/
theorem ladderMapF2Pos_eq :
    ladderMapF2Pos S p hSE i
      = (ppCast B₁ p (show (i - 1) + 1 = i from by ring)).toAddMonoidHom.comp
          (primaryComponentMap
            (tateδUnbounded S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA''
              S.hi S.hj S.hUN hSE (i - 1)).hom.toAddMonoidHom p) := by
  have hc : tateProfinite B₁ ((i - 1) + 1) = tateProfinite B₁ i := by
    rw [show (i - 1) + 1 = i from by ring]
  have hmap : (tateδUnbounded S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA''
        S.hi S.hj S.hUN hSE (i - 1) ≫ eqToHom hc).hom.toAddMonoidHom
      = ((eqToHom hc).hom.toAddMonoidHom).comp
          (tateδUnbounded S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA''
            S.hi S.hj S.hUN hSE (i - 1)).hom.toAddMonoidHom := by
    ext x; rfl
  simp only [ladderMapF2Pos]
  rw [hmap, primaryComponentMap_comp,
    primaryComponentMap_eqToHom_eq_ppCast (show (i - 1) + 1 = i from by ring) hc]

include hSE hi in
/-- **`exactU₄Pos`** (`cf:tate-les-lc`(iii)(b1⁺), node `Θⁱ(B₂)(p)`):
`Function.Exact f₃ f₄`, exactness at the `A`-node of the `p`-part level-compact
Tate LES at degree `i ≥ 1` (discrete-torsion `p`-primary component). -/
-- blueprint.tex dual:abstract (ii) Step 3 / cf:tate-les-lc (iii) (upper row, node Θⁱ(A)(p))
theorem exactU₄Pos : Function.Exact (ladderMapF3Pos S p i) (ladderMapF4Pos S p i) := by
  obtain ⟨δ, δ₀p, _hagree, _hcoh, _hb1neg, hb1pos, _hb2neg, _hb2pos, _hb2zero,
    _hb3neg, _hb3pos, _hb3zero⟩ :=
    tateLES_pPart S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA''
      S.hi S.hj S.hUN hSE p
  exact hb1pos i (by omega)

include hi in
/-- **`exactU₃Pos`** (`cf:tate-les-lc`(iii)(b3⁺), node `Θⁱ(B₁)(p)`):
`Function.Exact f₂ f₃`, exactness at the `A'`-node at degree `i = (i-1)+1`,
reconciled with the `ladderMapF2Pos` degree cast by the primary-component
ladder-of-`AddEquiv`s lemma. -/
-- blueprint.tex dual:abstract (ii) Step 3 / cf:tate-les-lc (iii) (upper row, node Θⁱ(A')(p))
theorem exactU₃Pos : Function.Exact (ladderMapF2Pos S p hSE i) (ladderMapF3Pos S p i) := by
  have hp : p.Prime := Fact.out
  have hdeg : (i - 1) + 1 = i := by ring
  have hEx := tateδUnbounded_exact_at_A'_nonneg S.i S.j S.hij S.hexact S.hmono
    S.hA' S.hA S.hA'' S.hi S.hj S.hUN hSE (i - 1) (by omega)
  have hfe : Function.Exact
      (tateδUnbounded S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA''
        S.hi S.hj S.hUN hSE (i - 1)).hom.toAddMonoidHom
      (tateLESMapι B₁ B₂ S.i ((i - 1) + 1)).hom.toAddMonoidHom :=
    (LinearMap.exact_iff).mpr (ShortComplex.Exact.moduleCat_range_eq_ker hEx).symm
  have hpe := exact_primaryComponentMap
    (isTorsion_tateProfinite_general B₃ (show (1 : ℤ) ≤ i - 1 by omega)) hp
    (tateδUnbounded S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA''
      S.hi S.hj S.hUN hSE (i - 1)).hom.toAddMonoidHom
    (tateLESMapι B₁ B₂ S.i ((i - 1) + 1)).hom.toAddMonoidHom hfe
  rw [ladderMapF2Pos_eq]
  refine (Function.Exact.iff_of_ladder_addEquiv (AddEquiv.refl _)
    (ppCast B₁ p hdeg) (ppCast B₂ p hdeg) ?_ ?_).mpr hpe
  · ext x; rfl
  · exact ppCast_comp_natural p (fun k => tateLESMapι B₁ B₂ S.i k) hdeg

include hi in
/-- **`exactU₂Pos`** (`cf:tate-les-lc`(iii)(b2⁺), node `Θⁱ⁻¹(B₃)(p)`):
`Function.Exact f₁ f₂`, exactness at the `A''`-node at degree `i-1 ≥ 1`.  `f₂`
post-composes the `p`-primary connecting map with the injective degree cast, so
exactness is preserved (`comp_injective`). -/
-- blueprint.tex dual:abstract (ii) Step 3 / cf:tate-les-lc (iii) (upper row, node Θⁱ⁻¹(A'')(p))
theorem exactU₂Pos : Function.Exact (ladderMapF1Pos S p i) (ladderMapF2Pos S p hSE i) := by
  have hp : p.Prime := Fact.out
  have hdeg : (i - 1) + 1 = i := by ring
  have hEx := tateδUnbounded_exact_at_A''_nonneg S.i S.j S.hij S.hexact S.hmono
    S.hA' S.hA S.hA'' S.hi S.hj S.hUN hSE (i - 1) (by omega)
  have hfe : Function.Exact
      (tateLESMapj B₂ B₃ S.j (i - 1)).hom.toAddMonoidHom
      (tateδUnbounded S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA''
        S.hi S.hj S.hUN hSE (i - 1)).hom.toAddMonoidHom :=
    (LinearMap.exact_iff).mpr (ShortComplex.Exact.moduleCat_range_eq_ker hEx).symm
  have hpe := exact_primaryComponentMap
    (isTorsion_tateProfinite_general B₂ (show (1 : ℤ) ≤ i - 1 by omega)) hp
    (tateLESMapj B₂ B₃ S.j (i - 1)).hom.toAddMonoidHom
    (tateδUnbounded S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA''
      S.hi S.hj S.hUN hSE (i - 1)).hom.toAddMonoidHom hfe
  rw [ladderMapF2Pos_eq, AddMonoidHom.coe_comp]
  exact hpe.comp_injective (g' := (ppCast B₁ p hdeg).toAddMonoidHom)
    (ppCast B₁ p hdeg).injective (by simp)

end Upper

/-! ## Lower-row exactness (`ℚ/ℤ`-dual of the A-side `p`-part positive Tate LES)

The `p`-Sylow / compact-group analog of the `GeneralBijectivityRows` `Lower`
section (`exactL₂/L₃/L₄`).  The three lower ladder maps
`ladderMapGrhoPos`/`ladderMapGpiPos`/`ladderMapG2Pos`
(`CFT/Duality/GeneralBijectivityPosPrimary.lean`, task `dual-5-2-2-1`) are the
topological `ℚ/ℤ`-duals of the A-side row maps, restricted to the `p`-Sylow comap
subgroups.  Their exactness is the `ℚ/ℤ`-dual of the A-side negative-degree
(`2-i, 3-i ≤ 0`, profinite) `p`-Sylow Tate LES rows — the deliverable of the
prerequisite `dual-5-2-2-2-lowerexact` (packaged rows: child
`dual-5-2-2-2-lowerexact-3`), obtained by transporting the compact Pontryagin-dual
exactness `compLeftQModZd_exact` (`CFT/Duality/PSylowDualExactRow.lean`) across the
negative-degree `p`-Sylow node exactness `exact_pSylowMap`.

**Status.**  All three lower lemmas are proved (task `dual-5-2-2-2-lower`) by
delegating to the packaged A-side negative-degree `p`-Sylow `ℚ/ℤ`-dual rows
`pSylowDualRow_exact_at_DF/_at_DA/_at_DR`
(`CFT/Duality/PSylowDualFunctionExactRows.lean`, task `dual-5-2-2-2-lowerexact-3`).
`exactL₂Pos` is the `D(R,3-i)(p)` node: its incoming map is the `ρ`-dual read at
the raised degree `3-i`, written explicitly over the `R@3-i`/`F@3-i` incarnation
data `eTgtR3`/`eTgtF3` (rather than the degree-`2-i` structure field
`ladderMapGrhoPos`). -/

section Lower

variable {C : Rep ℤ G} {fmC : FormationModule C} {hCd : IsDiscrete C}
  {p : ℕ} {i : ℤ} {hi : 2 ≤ i} {hj : (2 - i : ℤ) ≤ 0}
  {A F R : Rep ℤ G} [Module.Finite ℤ A]
  [Module.Finite ℤ F] [Module.Free ℤ F] [Module.Finite ℤ R] [Module.Free ℤ R]
  (V : ThetaResolutionVerticalsPos C fmC hCd p i hi hj A F R)

/-- **`exactL₄Pos`** (`dual:abstract`(ii) Step 3, dual node `D(F,2-i)(p)`):
`Function.Exact g₃ g₄`, exactness at the `D(F)`-node of the `ℚ/ℤ`-dual lower row
at degree `2-i`.  Purely functorial (only the `π`- and `ρ`-duals; no connecting
rung, no degree cast).  The underlying exactness is the `D(F,2-i)(p)` node clause
of the A-side negative-degree `p`-Sylow dual rows (`dual-5-2-2-2-lowerexact-3`,
read at `n = 2-i`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (lower row, dual node D(F,2-i)(p))
theorem exactL₄Pos (hp : p.Prime) :
    Function.Exact V.ladderMapGpiPos V.ladderMapGrhoPos :=
  V.pSylowDualRow_exact_at_DF hp

omit [TotallyDisconnectedSpace G] in
/-- **`exactL₃Pos`** (`dual:abstract`(ii) Step 3, dual node `D(A,2-i)(p)`):
`Function.Exact g₂ g₃`, exactness at the `D(A)`-node of the `ℚ/ℤ`-dual lower row.
The connecting rung `g₂ = ladderMapG2Pos` carries the connecting-rung unit sign
`(-1)^{|i-1|+1}` times the swapped-pairing graded sign `(-1)^{|i(2-i)|}` (peeled by
`exact_zsmul_left`) and a `(2-i)+1 = 3-i` degree cast on its `D(R)`-domain (which
does not affect exactness at the `D(A,2-i)` node); the underlying exactness is the
`D(A,2-i)(p)` node clause of the A-side negative-degree `p`-Sylow dual rows
(`dual-5-2-2-2-lowerexact-3`, `n = 2-i`).  Requires `3 ≤ i` (the `R`-corner lives
at the raised profinite degree `3-i ≤ 0`) and the `R@3-i` incarnation datum
`eTgtR3`/`hTgtπR3` plus the trivializing `U₀`/`IsFixedBy` data of `ladderMapG2Pos`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (lower row, dual node D(A,2-i)(p))
-- blueprint.tex cor:profinite-cup-pairing-swapped (swapped-pairing graded sign (-1)^{i(2-i)})
theorem exactL₃Pos (hp : p.Prime) (hi3 : 3 ≤ i) (U₀ : OpenNormalSubgroup G)
    (hFixR : IsFixedBy R (U₀ : Subgroup G)) (hFixF : IsFixedBy F (U₀ : Subgroup G))
    (hFixA : IsFixedBy A (U₀ : Subgroup G))
    (eTgtR3 : Additive ↥(tateProfiniteProfiniteGrp R (3 - i) (by omega))
        ≃+ ↥(tateProfinite R (3 - i)))
    (hTgtπR3 : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp R (3 - i) (by omega))),
        (tateProfiniteπ R (3 - i) (by omega) U) (eTgtR3 (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram R (3 - i) (by omega)
                ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    Function.Exact
      (V.ladderMapG2Pos hi3 U₀ hFixR hFixF hFixA eTgtR3 hTgtπR3)
      V.ladderMapGpiPos :=
  V.pSylowDualRow_exact_at_DA hp hi3 U₀ hFixR hFixF hFixA eTgtR3 hTgtπR3

omit [TotallyDisconnectedSpace G] in
/-- **`exactL₂Pos`** (`dual:abstract`(ii) Step 3, dual node `D(R,3-i)(p)`):
`Function.Exact g₁ g₂`, exactness at the `D(R)`-node of the `ℚ/ℤ`-dual lower row.
This is the third lower lemma.  Its incoming map is the `ρ`-dual
`D(F,3-i)(p) → D(R,3-i)(p)` read at the **raised** degree `3-i = 2-(i-1)` (the
`D(R)`-node here lives one degree above the `2-i` at which `ladderMapGrhoPos V` is
baked), written explicitly as `compLeft QModZd (pSylowComapCtsMap V.ρ p (3-i) …)`
over the `R@3-i`/`F@3-i` incarnation data `eTgtR3`/`eTgtF3`.  The connecting rung
`g₂ = ladderMapG2Pos` carries the connecting-rung unit sign `(-1)^{|i-1|+1}` times
the swapped-pairing graded sign `(-1)^{|i(2-i)|}` (peeled by `exact_zsmul_right`);
the underlying exactness is the `D(R,3-i)(p)` node clause of the A-side
negative-degree `p`-Sylow dual rows (`dual-5-2-2-2-lowerexact-3`, `n = 2-i`,
`m = 3-i`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (lower row, dual node D(R,3-i)(p))
-- blueprint.tex cor:profinite-cup-pairing-swapped (swapped-pairing graded sign (-1)^{i(2-i)})
theorem exactL₂Pos (hp : p.Prime) (hi3 : 3 ≤ i) (U₀ : OpenNormalSubgroup G)
    (hFixR : IsFixedBy R (U₀ : Subgroup G)) (hFixF : IsFixedBy F (U₀ : Subgroup G))
    (hFixA : IsFixedBy A (U₀ : Subgroup G))
    (eTgtR3 : Additive ↥(tateProfiniteProfiniteGrp R (3 - i) (by omega))
        ≃+ ↥(tateProfinite R (3 - i)))
    (hTgtπR3 : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp R (3 - i) (by omega))),
        (tateProfiniteπ R (3 - i) (by omega) U) (eTgtR3 (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram R (3 - i) (by omega)
                ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (eTgtF3 : Additive ↥(tateProfiniteProfiniteGrp F (3 - i) (by omega))
        ≃+ ↥(tateProfinite F (3 - i)))
    (hTgtπF3 : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp F (3 - i) (by omega))),
        (tateProfiniteπ F (3 - i) (by omega) U) (eTgtF3 (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram F (3 - i) (by omega)
                ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    Function.Exact
      (ContinuousAddMonoidHom.compLeft QModZd
        (pSylowComapCtsMap V.ρ p (3 - i) (by omega)
          eTgtR3 hTgtπR3 eTgtF3 hTgtπF3)).toAddMonoidHom
      (V.ladderMapG2Pos hi3 U₀ hFixR hFixF hFixA eTgtR3 hTgtπR3) :=
  V.pSylowDualRow_exact_at_DR hp hi3 U₀ hFixR hFixF hFixA eTgtR3 hTgtπR3 eTgtF3 hTgtπF3

end Lower

end TateCohomology
