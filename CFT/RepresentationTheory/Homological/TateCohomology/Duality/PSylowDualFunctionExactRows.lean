/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimary

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PSylowDualExactRow

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PSylowANegExactRow

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityRows


/-!
# Packaged A-side negative-degree `ℚ/ℤ`-dual `p`-Sylow rows (`dual-5-2-2-2-lowerexact-3`)

Task `dual-5-2-2-2-lowerexact`, Deliverable 3.  Combining Deliverable 1
(`compLeftQModZd_exact`, `CFT/Duality/PSylowDualExactRow.lean`) with Deliverable 2
(the three A-side negative-degree `p`-Sylow exactness nodes
`exact_pSylowComapCtsMap_at_F`/`_at_A`, `exact_pSylowComapConnectingCtsMap_at_R`,
`CFT/Duality/PSylowANegExactRow.lean`), we produce the three `Function.Exact` rows
over the dual objects `(…comap eTgt…) →ₜ+ QModZd` — the profinite `p`-Sylow analog
of `aSidePositiveTateLES_dual_functionExact_rows`
(`CFT/ClassFormations/TateLESFiveLemmaPackage.lean`).

The rows are phrased so `dual-5-2-2-2`
(`CFT/Duality/GeneralBijectivityPosPrimaryRows.lean`) can consume them directly for
the lower-row exactness lemmas `exactL₂Pos`/`exactL₃Pos`/`exactL₄Pos`, i.e. in
terms of the ladder maps `ladderMapGpiPos`/`ladderMapGrhoPos`/`ladderMapG2Pos`
(built as `compLeft QModZd (pSylowComapCtsMap …)`,
`CFT/Duality/GeneralBijectivityPosPrimary.lean`):

* dual at `D(F,2-i)(p)` : `Exact ladderMapGpiPos ladderMapGrhoPos` (`_at_DF`);
* dual at `D(A,2-i)(p)` : `Exact ladderMapG2Pos ladderMapGpiPos` (`_at_DA`);
* dual at `D(R,3-i)(p)` : `Exact ladderMapGrhoPos' ladderMapG2Pos` (`_at_DR`), where
  `ladderMapGrhoPos'` is the `ρ`-rung read at the raised degree `3-i`.

## Route

Apply `compLeftQModZd_exact` to the underlying `→ₜ+` maps of `pSylowComapCtsMap`
(whose `Function.Exact` inputs are exactly the Deliverable 2 nodes).  Since the
comap subtypes of `Additive ↥(tateProfiniteProfiniteGrp M n hn)` carry only
`[AddGroup]` (a `ProfiniteGrp` is a bare `Group`), `compLeftQModZd_exact` was
generalized (child `-1-2`) to take commutativity as `Prop` hypotheses rather than
an `[AddCommGroup]` instance; those are discharged here from the ambient
`CommGroup` structure `tateProfiniteProfiniteGrpCommGroup`.  The only missing
topological instance on the comap subtypes is `CompactSpace`, supplied by the
helper `compactSpace_comap_pSylow`.  The `ladderMapG2Pos` graded-unit sign is
peeled with `exact_zsmul_left`/`exact_zsmul_right`.

## Reuse

* `compLeftQModZd_exact` (`CFT/Duality/PSylowDualExactRow.lean`).
* `exact_pSylowComapCtsMap_at_F`/`_at_A`, `exact_pSylowComapConnectingCtsMap_at_R`
  (`CFT/Duality/PSylowANegExactRow.lean`).
* `exact_zsmul_left`/`exact_zsmul_right`, `IsUnit.*`
  (`CFT/Duality/GeneralBijectivityRows.lean`).
* `abelianProfinitePSylow`, `mem_abelianProfinitePSylow`
  (`CFT/ClassFormations/ProfinitePSylow.lean`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **The `p`-Sylow comap subgroup of a compact profinite abelian group is compact.**
For an `AddEquiv` `e : X ≃+ Y` from a compact `T2` topological additive group `X`
onto an abelian group `Y`, the comap `(Y(p)).comap e` is a closed subset of `X`
(intersection of the closed ranges `⋂_{p∤m} m • X`, each closed as a continuous
image of the compact `X`), hence compact.  Needs neither `AddCommGroup X` nor
continuity of `e`. -/
theorem compactSpace_comap_pSylow {X Y : Type*} [AddGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X] [AddCommGroup Y]
    (p : ℕ) (e : X ≃+ Y) :
    CompactSpace ↥((abelianProfinitePSylow p Y).comap e.toAddMonoidHom) := by
  have hset : ((abelianProfinitePSylow p Y).comap e.toAddMonoidHom : Set X)
      = ⋂ m : {m : ℕ // 0 < m ∧ ¬ p ∣ m}, Set.range (fun x : X => m.val • x) := by
    ext x
    simp only [SetLike.mem_coe, AddSubgroup.mem_comap, mem_abelianProfinitePSylow,
      AddEquiv.coe_toAddMonoidHom, Set.mem_iInter, Set.mem_range]
    constructor
    · intro h m
      obtain ⟨y, hy⟩ := h m.val m.property.1 m.property.2
      refine ⟨e.symm y, ?_⟩
      apply e.injective
      rw [map_nsmul, e.apply_symm_apply, hy]
    · intro h m hm hpm
      obtain ⟨x', hx'⟩ := h ⟨m, hm, hpm⟩
      exact ⟨e x', by rw [← map_nsmul, hx']⟩
  have hclosed : IsClosed ((abelianProfinitePSylow p Y).comap e.toAddMonoidHom : Set X) := by
    rw [hset]
    exact isClosed_iInter (fun m => (isCompact_range (continuous_nsmul m.val)).isClosed)
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

namespace ThetaResolutionVerticalsPos

variable {C : Rep ℤ G} {fmC : FormationModule C} {hCd : IsDiscrete C}
  {p : ℕ} {i : ℤ} {hi : 2 ≤ i} {hj : (2 - i : ℤ) ≤ 0}
  {A F R : Rep ℤ G} [Module.Finite ℤ A]
  [Module.Finite ℤ F] [Module.Free ℤ F] [Module.Finite ℤ R] [Module.Free ℤ R]
  (V : ThetaResolutionVerticalsPos C fmC hCd p i hi hj A F R)

omit [TotallyDisconnectedSpace G] in
/-- Commutativity of a `p`-Sylow comap subtype of `Additive ↥(tateProfiniteProfiniteGrp M n hn)`,
read off the ambient `CommGroup` structure `tateProfiniteProfiniteGrpCommGroup`. -/
theorem comap_pSylow_add_comm (M : Rep ℤ G) [Module.Finite ℤ M] (n : ℤ) (hn : n ≤ 0)
    (eTgtM : Additive ↥(tateProfiniteProfiniteGrp M n hn) ≃+ ↥(tateProfinite M n))
    (a b : ↥((abelianProfinitePSylow p ↥(tateProfinite M n)).comap eTgtM.toAddMonoidHom)) :
    a + b = b + a :=
  Subtype.ext (add_comm (a : Additive ↥(tateProfiniteProfiniteGrp M n hn)) (b : _))

/-- **`exactL₄Pos` (dual node `D(F,2-i)(p)`)** —
`Function.Exact ladderMapGpiPos ladderMapGrhoPos`.
The `ℚ/ℤ`-dual of the A-side `p`-Sylow exactness at `Ĥ²⁻ⁱ(F)(p)`
(`exact_pSylowComapCtsMap_at_F`, read at `n = 2-i`), via `compLeftQModZd_exact`.
Purely functorial: only the `π`- and `ρ`-duals, no connecting rung, no sign, no
degree cast. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (lower dual node D(F,2-i)(p))
theorem pSylowDualRow_exact_at_DF (hp : p.Prime) :
    Function.Exact V.ladderMapGpiPos V.ladderMapGrhoPos := by
  have := compactSpace_comap_pSylow (X := Additive ↥(tateProfiniteProfiniteGrp R (2 - i) hj)) p
    V.eTgtR
  have := compactSpace_comap_pSylow (X := Additive ↥(tateProfiniteProfiniteGrp F (2 - i) hj)) p
    V.eTgtF
  have := compactSpace_comap_pSylow (X := Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj)) p
    V.eTgtA
  simp only [ladderMapGrhoPos, ladderMapGpiPos]
  exact compLeftQModZd_exact
    (comap_pSylow_add_comm R (2 - i) hj V.eTgtR)
    (comap_pSylow_add_comm F (2 - i) hj V.eTgtF)
    (comap_pSylow_add_comm A (2 - i) hj V.eTgtA)
    (pSylowComapCtsMap V.ρ p (2 - i) hj V.eTgtR V.hTgtπR V.eTgtF V.hTgtπF)
    (pSylowComapCtsMap V.π p (2 - i) hj V.eTgtF V.hTgtπF V.eTgtA V.hTgtπA)
    (exact_pSylowComapCtsMap_at_F (ShortComplex.mk V.ρ V.π V.hρπ) V.hSE V.hRd V.hFd V.hAd
      p hp (2 - i) hj V.eTgtR V.hTgtπR V.eTgtF V.hTgtπF V.eTgtA V.hTgtπA)

omit [TotallyDisconnectedSpace G] in
/-- **`exactL₃Pos` (dual node `D(A,2-i)(p)`)** —
`Function.Exact ladderMapG2Pos ladderMapGpiPos`.
The `ℚ/ℤ`-dual of the A-side `p`-Sylow exactness at `Ĥ²⁻ⁱ(A)(p)`
(`exact_pSylowComapCtsMap_at_A`, read at `n = 2-i`, `m = 3-i`), via
`compLeftQModZd_exact`.  The connecting rung `ladderMapG2Pos` carries the
connecting-rung unit sign `(-1)^{|i-1|+1}` (the swapped-pairing graded sign
`(-1)^{|i(2-i)|}` is already baked into the swapped-cup θ-verticals, so it is not
carried here — see `ladderMapG2Pos`), peeled by `exact_zsmul_left`.  Requires `3 ≤ i`
(the `R`-corner lives at the raised profinite degree `3-i ≤ 0`) and the `R@3-i` incarnation datum
`eTgtR3`/`hTgtπR3` plus the trivializing `U₀`/`IsFixedBy` data of `ladderMapG2Pos`. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (lower dual node D(A,2-i)(p))
-- blueprint.tex cor:profinite-cup-pairing-swapped (swapped-pairing graded sign (-1)^{i(2-i)})
theorem pSylowDualRow_exact_at_DA (hp : p.Prime) (hi3 : 3 ≤ i) (U₀ : OpenNormalSubgroup G)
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
      V.ladderMapGpiPos := by
  have := compactSpace_comap_pSylow p eTgtR3
    (X := Additive ↥(tateProfiniteProfiniteGrp R (3 - i) (by omega)))
  have := compactSpace_comap_pSylow p V.eTgtA
    (X := Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj))
  have := compactSpace_comap_pSylow p V.eTgtF
    (X := Additive ↥(tateProfiniteProfiniteGrp F (2 - i) hj))
  rw [ladderMapG2Pos, ladderMapGpiPos]
  refine exact_zsmul_left ((isUnit_one.neg).pow _) ?_
  exact compLeftQModZd_exact
    (comap_pSylow_add_comm F (2 - i) hj V.eTgtF)
    (comap_pSylow_add_comm A (2 - i) hj V.eTgtA)
    (comap_pSylow_add_comm R (3 - i) _ eTgtR3)
    (pSylowComapCtsMap V.π p (2 - i) hj V.eTgtF V.hTgtπF V.eTgtA V.hTgtπA)
    (pSylowComapConnectingCtsMap (ShortComplex.mk V.ρ V.π V.hρπ) V.hSE U₀ hFixR hFixF hFixA
      p (2 - i) (3 - i) _ _ V.eTgtA V.hTgtπA eTgtR3 hTgtπR3)
    (exact_pSylowComapCtsMap_at_A (ShortComplex.mk V.ρ V.π V.hρπ) V.hSE U₀ hFixR hFixF hFixA
      p hp (2 - i) (3 - i) (by omega) (by ring) V.eTgtF V.hTgtπF V.eTgtA V.hTgtπA eTgtR3 hTgtπR3)

omit [TotallyDisconnectedSpace G] in
/-- **`exactL₂Pos` (dual node `D(R,3-i)(p)`)** —
`Function.Exact ladderMapGrhoPos' ladderMapG2Pos`.
The `ℚ/ℤ`-dual of the A-side `p`-Sylow exactness at `Ĥ³⁻ⁱ(R)(p)`
(`exact_pSylowComapConnectingCtsMap_at_R`, read at `n = 2-i`, `m = 3-i`), via
`compLeftQModZd_exact`.  The first map `ladderMapGrhoPos'` is the `ρ`-rung read at
the **raised** degree `3-i` (not a structure field: it consumes the `R@3-i` and
`F@3-i` incarnation data `eTgtR3`/`eTgtF3` as parameters).  The connecting rung
`ladderMapG2Pos` sign is peeled by `exact_zsmul_right`. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (lower dual node D(R,3-i)(p))
-- blueprint.tex cor:profinite-cup-pairing-swapped (swapped-pairing graded sign (-1)^{i(2-i)})
theorem pSylowDualRow_exact_at_DR (hp : p.Prime) (hi3 : 3 ≤ i) (U₀ : OpenNormalSubgroup G)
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
      (V.ladderMapG2Pos hi3 U₀ hFixR hFixF hFixA eTgtR3 hTgtπR3) := by
  have := compactSpace_comap_pSylow p V.eTgtA
    (X := Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj))
  have := compactSpace_comap_pSylow p eTgtR3
    (X := Additive ↥(tateProfiniteProfiniteGrp R (3 - i) (by omega)))
  have := compactSpace_comap_pSylow p eTgtF3
    (X := Additive ↥(tateProfiniteProfiniteGrp F (3 - i) (by omega)))
  rw [ladderMapG2Pos]
  refine exact_zsmul_right ((isUnit_one.neg).pow _) ?_
  exact compLeftQModZd_exact
    (comap_pSylow_add_comm A (2 - i) hj V.eTgtA)
    (comap_pSylow_add_comm R (3 - i) _ eTgtR3)
    (comap_pSylow_add_comm F (3 - i) _ eTgtF3)
    (pSylowComapConnectingCtsMap (ShortComplex.mk V.ρ V.π V.hρπ) V.hSE U₀ hFixR hFixF hFixA
      p (2 - i) (3 - i) _ _ V.eTgtA V.hTgtπA eTgtR3 hTgtπR3)
    (pSylowComapCtsMap V.ρ p (3 - i) _ eTgtR3 hTgtπR3 eTgtF3 hTgtπF3)
    (exact_pSylowComapConnectingCtsMap_at_R (ShortComplex.mk V.ρ V.π V.hρπ) V.hSE U₀
      hFixR hFixF hFixA p hp (2 - i) (3 - i) (by omega) (by ring) (by omega)
      V.eTgtA V.hTgtπA eTgtR3 hTgtπR3 eTgtF3 hTgtπF3)

end ThetaResolutionVerticalsPos

end TateCohomology
