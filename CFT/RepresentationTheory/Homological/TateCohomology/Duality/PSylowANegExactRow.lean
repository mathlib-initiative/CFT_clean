/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimary


/-!
# A-side negative-degree `p`-Sylow exactness nodes (`dual-5-2-2-2-lowerexact-2`)

Task `dual-5-2-2-2-lowerexact`, Deliverable 2.  The **pre-dual** `Function.Exact`
facts of the A-side Tate long exact sequence of the discrete `ℤ`-free presentation
`0 → R → F → A → 0` at the target degrees `n ≤ 0`
(`n = 2-i, 3-i` for the pos, `p`-primary five lemma, `i ≥ 2`), **restricted to the
`p`-Sylow comap subgroups** that the pos `p`-primary ladder maps
`ladderMapGrhoPos`/`GpiPos`/`G2Pos` (`GeneralBijectivityPosPrimary.lean`) are the
`ℚ/ℤ`-duals of.

These are the profinite `p`-Sylow analog of `aSidePositiveTateLES_functionExact_rows`
(`CFT/ClassFormations/TateLESFiveLemmaPackage.lean`, the positive-degree discrete
A-side rows): where that package uses the discrete continuous-cohomology LES at
`n ≥ 1`, here the target degrees `n = 2-i, 3-i ≤ 0` are *profinite*, so the row maps
are the restrictions `pSylowComapCtsMap`/`pSylowComapConnectingCtsMap` of the
`ProfiniteGrp` functoriality/connecting morphisms to the `p`-Sylow comap subgroups
`(abelianProfinitePSylow p ↥(tateProfinite M n)).comap eTgt.toAddMonoidHom`.

## The three nodes

For the presentation `S = 0 → S.X₁ → S.X₂ → S.X₃ → 0` (`ρ = S.f`, `π = S.g`):

1. **at `Ĥⁿ(F)(p)`** (`n ≤ 0`) : `Exact (pSylowComapCtsMap ρ …) (pSylowComapCtsMap π …)`;
2. **at `Ĥⁿ(A)(p)`** (`n ≤ -1`) : `Exact (pSylowComapCtsMap π …) (pSylowComapConnectingCtsMap …)`,
   where the second map is the negative-degree A-side connecting map `δ` at
   `n ≤ -1` (a different regime from the positive `tateProfiniteδPosDisc`);
3. **at `Ĥⁿ⁺¹(R)(p)`** (`n ≤ -1`, target degree `m = n+1`) :
   `Exact (pSylowComapConnectingCtsMap …) (pSylowComapCtsMap ρ …)`.

## Route

The underlying `ModuleCat`-level exactness of the A-side Tate LES at every degree
`≤ 0` is the integral non-positive Tate sequence
(`CFT/ProfiniteCohomology/TateLES.lean`):
`tateProfiniteLES_exact₂` (node 1, middle spot at `S.X₂`, `n ≤ 0`, no `U₀`),
`tateProfiniteLES_exact₃` (node 2, at `S.X₃`, `n ≤ -1`, needs `U₀`/`IsFixedBy`),
`tateProfiniteLES_exact₁` (node 3, at `S.X₁`, `n ≤ -1`).  These need **only**
discreteness + `Module.Finite ℤ` of `S.X₁/S.X₂/S.X₃` and a trivializing
`U₀`/`IsFixedBy` — **no `IsLevelCompact`** (RUN-4 refutation: a nonzero `ℤ`-free
layer is countably infinite, hence not level-compact; so we route through the
integral non-positive LES, never level-compact hypotheses on `R`, `F`).

The passage to the `p`-Sylow comap subgroups is:
* transport each `ShortComplex.Exact` in `ModuleCat` to `Function.Exact` of the
  underlying `ProfiniteGrp` incarnation maps `tateProfiniteProfiniteGrpMap` /
  `tateProfiniteConnectingProfiniteGrpMap`, via the carrier compatibilities
  `eTgt_tateProfiniteProfiniteGrpMap` / `eTgt_tateProfiniteConnectingProfiniteGrpMap`
  (`GeneralBijectivityPosPrimary.lean`) and `moduleCat_exact_iff_function_exact`;
* apply `exact_pSylowMap` (`CFT/ClassFormations/ProfinitePSylowExact.lean`) — each
  incarnation map is continuous (a genuine `ProfiniteGrp` morphism), and its
  source/target are compact profinite abelian groups;
* transport across the `p`-Sylow-comap identification
  `comap_abelianProfinitePSylow_addEquiv` (`CFT/ClassFormations/ProfinitePSylow.lean`)
  via `Function.Exact.iff_of_ladder_addEquiv`.

All three nodes are proved (proof children `dual-5-2-2-2-lowerexact-2-1`, `-2`, `-3`);
the statements are faithful and directly consumable by
`dual-5-2-2-2-lowerexact-3` (the packaged `ℚ/ℤ`-dual rows) through
`compLeftQModZd_exact`.

## Reuse

* `pSylowComapCtsMap`, `pSylowComapConnectingCtsMap`, `tateProfiniteProfiniteGrp`,
  `eTgt_tateProfiniteProfiniteGrpMap`, `eTgt_tateProfiniteConnectingProfiniteGrpMap`
  (`CFT/Duality/GeneralBijectivityPosPrimary.lean`).
* `exact_pSylowMap`, `pSylowMap`, `abelianProfinitePSylow`,
  `comap_abelianProfinitePSylow_addEquiv` (`CFT/ClassFormations`).
* `tateProfiniteLES_exact₁/₂/₃` (`CFT/ProfiniteCohomology/TateLES.lean`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The Tate profinite incarnation `Ĥⁱ(G,A)` (`i ≤ 0`) is **commutative**: it is the
cofiltered limit of the finite abelian layers `Ĥⁱ(G/U, A^U)` (taken multiplicatively
via `Multiplicative`), so its group law is coordinatewise-abelian.  We read the
commutativity off the faithfulness `AddEquiv` `tateProfinite_addEquiv_profiniteGrp`
onto the abelian `tateProfinite A i`.  The instance is built by extending the
*canonical* `ProfiniteGrp` `Group` instance with `mul_comm` (via `inferInstance`),
so `.toGroup` stays the canonical one and the `Additive`-transport instances
(`IsTopologicalAddGroup`, `AddZeroClass`, `MonoidHom.toAdditive`) remain coherent
— no `Additive` add/zero diamond. -/
-- blueprint.tex profinite-cohom:topology (i) (`Ĥⁱ(G,A)` (i≤0) is abelian)
noncomputable instance tateProfiniteProfiniteGrpCommGroup
    (A : Rep ℤ G) [Module.Finite ℤ A] (i : ℤ) (hi : i ≤ 0) :
    CommGroup ↥(tateProfiniteProfiniteGrp A i hi) :=
  { (inferInstance : Group _) with
    mul_comm := fun x y => by
      obtain ⟨e⟩ := tateProfinite_addEquiv_profiniteGrp A i hi
      apply Additive.ofMul.injective
      apply e.injective
      change e (Additive.ofMul x + Additive.ofMul y) = e (Additive.ofMul y + Additive.ofMul x)
      rw [map_add, map_add, add_comm] }

/-- **A-side `p`-Sylow exactness at `Ĥⁿ(F)(p)`** (`dual:abstract`(ii) /
`dual:ii-content` Step 3, node at the middle corner `F = S.X₂`, `n ≤ 0`).  The
underlying (pre-dual) `Function.Exact` fact of the A-side Tate LES of the
presentation `S = 0 → R → F → A → 0` at degree `n ≤ 0`, restricted to the
`p`-Sylow comap subgroups: `ρ_* = pSylowComapCtsMap S.f …`,
`π_* = pSylowComapCtsMap S.g …`.

Route (deferred to `dual-5-2-2-2-lowerexact-2-1`): `tateProfiniteLES_exact₂` (no
`U₀`, only discreteness + `Module.Finite`), transported through
`eTgt_tateProfiniteProfiniteGrpMap`, `exact_pSylowMap`, and
`comap_abelianProfinitePSylow_addEquiv`. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (A-side p-Sylow exactness at Ĥⁿ(F))
theorem exact_pSylowComapCtsMap_at_F (S : ShortComplex (Rep ℤ G)) (hSE : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (hd₁ : IsDiscrete S.X₁) (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃)
    (p : ℕ) (hp : p.Prime) (n : ℤ) (hn : n ≤ 0)
    (eTgt₁ : Additive ↥(tateProfiniteProfiniteGrp S.X₁ n hn) ≃+ ↥(tateProfinite S.X₁ n))
    (hTgtπ₁ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp S.X₁ n hn)),
        (tateProfiniteπ S.X₁ n hn U) (eTgt₁ (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram S.X₁ n hn ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (eTgt₂ : Additive ↥(tateProfiniteProfiniteGrp S.X₂ n hn) ≃+ ↥(tateProfinite S.X₂ n))
    (hTgtπ₂ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp S.X₂ n hn)),
        (tateProfiniteπ S.X₂ n hn U) (eTgt₂ (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram S.X₂ n hn ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (eTgt₃ : Additive ↥(tateProfiniteProfiniteGrp S.X₃ n hn) ≃+ ↥(tateProfinite S.X₃ n))
    (hTgtπ₃ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp S.X₃ n hn)),
        (tateProfiniteπ S.X₃ n hn U) (eTgt₃ (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram S.X₃ n hn ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    Function.Exact
      ⇑(pSylowComapCtsMap S.f p n hn eTgt₁ hTgtπ₁ eTgt₂ hTgtπ₂)
      ⇑(pSylowComapCtsMap S.g p n hn eTgt₂ hTgtπ₂ eTgt₃ hTgtπ₃) := by
  -- Length (47 lines): necessary — four transport steps (integral LES exactness, carrier
  -- squares `eq_f`/`eq_g`, `exact_pSylowMap`, the comap ladder), each one call to an existing
  -- lemma plus its statement. The by-hand transport `hbot` replaces `of_ladder_addEquiv`
  -- because of the `Additive` zero/add diamond noted below. The shared tail (the comap ladder,
  -- 8 lines) recurs in `exact_pSylowComapCtsMap_at_A`/`…_at_R`, but its general form would
  -- have to abstract the comap-restricted maps and costs more than it saves at 3 sites. Not
  -- circular: no step uses a `pSylowComap` exactness fact.
  classical
  have hEx := tateProfiniteLES_exact₂ S hSE hd₁ hd₂ hd₃ n hn
  have hfe : Function.Exact
      ⇑(tateProfiniteMap S.X₁ S.X₂ S.f n).hom
      ⇑(tateProfiniteMap S.X₂ S.X₃ S.g n).hom :=
    (LinearMap.exact_iff).mpr (ShortComplex.Exact.moduleCat_range_eq_ker hEx).symm
  set gf := MonoidHom.toAdditive (tateProfiniteProfiniteGrpMap S.f n hn).hom.toMonoidHom with hgf
  set gg := MonoidHom.toAdditive (tateProfiniteProfiniteGrpMap S.g n hn).hom.toMonoidHom with hgg
  have eq_f : ∀ a, (tateProfiniteMap S.X₁ S.X₂ S.f n).hom (eTgt₁ a) = eTgt₂ (gf a) := fun a =>
    (eTgt_tateProfiniteProfiniteGrpMap S.f n hn eTgt₁ hTgtπ₁ eTgt₂ hTgtπ₂ a).symm
  have eq_g : ∀ a, (tateProfiniteMap S.X₂ S.X₃ S.g n).hom (eTgt₂ a) = eTgt₃ (gg a) := fun a =>
    (eTgt_tateProfiniteProfiniteGrpMap S.g n hn eTgt₂ hTgtπ₂ eTgt₃ hTgtπ₃ a).symm
  -- `eTgt₃ 0 = 0` via `map_add` (avoids `map_zero`, whose `ZeroHomClass` synthesis
  -- hits the `Additive` zero diamond `instZeroAdditiveOfOne` vs `AddZeroClass.toZero`).
  have hz₃ : eTgt₃ (0 : Additive ↥(tateProfiniteProfiniteGrp S.X₃ n hn)) = 0 :=
    map_zero eTgt₃
  -- Transport `Function.Exact` by hand (not `of_ladder_addEquiv`, whose `≃+` argument
  -- carries the `AddCommGroup.toAdd` structure and will not unify with the eTgt maps,
  -- built over the canonical `Additive.add`).
  have hbot : Function.Exact gf gg := by
    intro b
    have key : gg b = 0
        ↔ eTgt₂ b ∈ Set.range ⇑(tateProfiniteMap S.X₁ S.X₂ S.f n).hom := by
      rw [← hfe (eTgt₂ b), eq_g b]
      exact ⟨fun h => by rw [h, hz₃],
        fun h => eTgt₃.injective (by rw [hz₃]; exact h)⟩
    rw [key]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨eTgt₁.symm y, eTgt₂.injective ?_⟩
      rw [← eq_f (eTgt₁.symm y), AddEquiv.apply_symm_apply, hy]
    · rintro ⟨a, rfl⟩
      exact ⟨eTgt₁ a, eq_f a⟩
  have hcontf : Continuous gf :=
    (tateProfiniteProfiniteGrpMap S.f n hn).hom.continuous_toFun
  have hpsy := exact_pSylowMap (X := Additive ↥(tateProfiniteProfiniteGrp S.X₁ n hn))
    (Y := Additive ↥(tateProfiniteProfiniteGrp S.X₂ n hn))
    (Z := Additive ↥(tateProfiniteProfiniteGrp S.X₃ n hn)) hp gf gg hcontf hbot
  have hEq₁ := comap_abelianProfinitePSylow_addEquiv eTgt₁ p
  have hEq₂ := comap_abelianProfinitePSylow_addEquiv eTgt₂ p
  have hEq₃ := comap_abelianProfinitePSylow_addEquiv eTgt₃ p
  refine (Function.Exact.iff_of_ladder_addEquiv
    (AddEquiv.addSubgroupCongr hEq₁) (AddEquiv.addSubgroupCongr hEq₂)
    (AddEquiv.addSubgroupCongr hEq₃) ?_ ?_).mp hpsy
  · ext x; rfl
  · ext x; rfl

-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (A-side p-Sylow exactness at Ĥⁿ(A))
omit [TotallyDisconnectedSpace G] in
/-- **A-side `p`-Sylow exactness at `Ĥⁿ(A)(p)`** (`dual:abstract`(ii) /
`dual:ii-content` Step 3, node at the target corner `A = S.X₃`, `n ≤ -1`).  The
`Function.Exact` fact at the connecting node: `π_* = pSylowComapCtsMap S.g …`,
followed by the negative-degree A-side connecting map
`δ = pSylowComapConnectingCtsMap …` (target degree `m = n + 1`).

Proof route: `tateProfiniteLES_exact₃` (integral non-positive Tate LES, needs
`U₀`/`IsFixedBy`, `n ≤ -1`), transported through
`eTgt_tateProfiniteProfiniteGrpMap` / `eTgt_tateProfiniteConnectingProfiniteGrpMap`,
`exact_pSylowMap`, and `comap_abelianProfinitePSylow_addEquiv`. -/
theorem exact_pSylowComapCtsMap_at_A (S : ShortComplex (Rep ℤ G)) (hSE : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (p : ℕ) (hp : p.Prime) (n m : ℤ) (hn : n ≤ -1) (hm : n + 1 = m)
    (eTgt₂ : Additive ↥(tateProfiniteProfiniteGrp S.X₂ n (by omega)) ≃+ ↥(tateProfinite S.X₂ n))
    (hTgtπ₂ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp S.X₂ n (by omega))),
        (tateProfiniteπ S.X₂ n (by omega) U) (eTgt₂ (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram S.X₂ n (by omega) ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (eTgt₃ : Additive ↥(tateProfiniteProfiniteGrp S.X₃ n (by omega)) ≃+ ↥(tateProfinite S.X₃ n))
    (hTgtπ₃ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp S.X₃ n (by omega))),
        (tateProfiniteπ S.X₃ n (by omega) U) (eTgt₃ (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram S.X₃ n (by omega) ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (eTgt₁' : Additive ↥(tateProfiniteProfiniteGrp S.X₁ m (by omega)) ≃+ ↥(tateProfinite S.X₁ m))
    (hTgtπ₁' : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp S.X₁ m (by omega))),
        (tateProfiniteπ S.X₁ m (by omega) U) (eTgt₁' (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram S.X₁ m (by omega) ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    Function.Exact
      ⇑(pSylowComapCtsMap S.g p n (by omega) eTgt₂ hTgtπ₂ eTgt₃ hTgtπ₃)
      ⇑(pSylowComapConnectingCtsMap S hSE U₀ h₁ h₂ h₃ p n m hn hm eTgt₃ hTgtπ₃ eTgt₁' hTgtπ₁') := by
  -- Length (57 lines): necessary — the four steps (1)-(4) below, each one call to an
  -- existing lemma plus the statement of its carrier square; the ladder statement
  -- (`comm₁₂`/`comm₂₃`) is node-specific (connecting map with an `eqToHom` recast), so it is
  -- not shared with `…_at_F`. No construction to fix (the maps are the tagged
  -- `pSylowComap(Connecting)CtsMap`); the shared 8-line tail is not worth a lemma (see
  -- `exact_pSylowComapCtsMap_at_F`). Not circular.
  subst hm
  have hn0 : n ≤ 0 := by omega
  -- The `ProfiniteGrp` incarnation additive maps `f_P`, `g_P` underlying the two
  -- comap-restricted continuous maps.
  set fP : Additive ↥(tateProfiniteProfiniteGrp S.X₂ n hn0) →+
      Additive ↥(tateProfiniteProfiniteGrp S.X₃ n hn0) :=
    MonoidHom.toAdditive (tateProfiniteProfiniteGrpMap S.g n hn0).hom.toMonoidHom with hfP
  set gP : Additive ↥(tateProfiniteProfiniteGrp S.X₃ n hn0) →+
      Additive ↥(tateProfiniteProfiniteGrp S.X₁ (n + 1) (by omega)) :=
    MonoidHom.toAdditive
      (tateProfiniteConnectingProfiniteGrpMap S hSE U₀ h₁ h₂ h₃ n (n + 1) hn rfl).hom.toMonoidHom
      with hgP
  -- (1) `ModuleCat`-level exactness at `S.X₃` of the integral non-positive Tate LES
  -- (`n ≤ -1`, needs `U₀`/`IsFixedBy`, no `IsLevelCompact`), as `Function.Exact` of the
  -- underlying additive maps `tateProfiniteMap S.g` / `tateProfiniteδNeg`.
  have hE := tateProfiniteLES_exact₃ S hSE U₀ h₁ h₂ h₃ n hn
  have hFE_M : Function.Exact (tateProfiniteMap S.X₂ S.X₃ S.g n).hom.toAddMonoidHom
      (tateProfiniteδNeg S hSE U₀ h₁ h₂ h₃ n hn).hom.toAddMonoidHom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hE
  -- (2) Transport to the `ProfiniteGrp` incarnation maps through the carrier
  -- compatibilities `eTgt_tateProfiniteProfiniteGrpMap` / `…Connecting…`.
  have comm₁₂ : (tateProfiniteMap S.X₂ S.X₃ S.g n).hom.toAddMonoidHom.comp eTgt₂.toAddMonoidHom
      = eTgt₃.toAddMonoidHom.comp fP := by
    refine AddMonoidHom.ext fun a => ?_
    change (tateProfiniteMap S.X₂ S.X₃ S.g n).hom (eTgt₂ a) = eTgt₃ (fP a)
    exact (eTgt_tateProfiniteProfiniteGrpMap S.g n hn0 eTgt₂ hTgtπ₂ eTgt₃ hTgtπ₃ a).symm
  have comm₂₃ :
      (tateProfiniteδNeg S hSE U₀ h₁ h₂ h₃ n hn).hom.toAddMonoidHom.comp eTgt₃.toAddMonoidHom
      = eTgt₁'.toAddMonoidHom.comp gP := by
    refine AddMonoidHom.ext fun a => ?_
    change (tateProfiniteδNeg S hSE U₀ h₁ h₂ h₃ n hn).hom (eTgt₃ a) = eTgt₁' (gP a)
    have h := eTgt_tateProfiniteConnectingProfiniteGrpMap S hSE U₀ h₁ h₂ h₃ n (n + 1) hn rfl
      eTgt₃ hTgtπ₃ eTgt₁' hTgtπ₁' a
    simp only [eqToHom_refl, Category.comp_id] at h
    exact h.symm
  have hExactP :=
    Function.Exact.of_ladder_addEquiv_of_exact' eTgt₂ eTgt₃ eTgt₁' comm₁₂ comm₂₃ hFE_M
  -- (3) `p`-Sylow node exactness: `f_P` is continuous (a genuine `ProfiniteGrp` morphism).
  have hcontfP : Continuous ⇑fP :=
    (tateProfiniteProfiniteGrpMap S.g n hn0).hom.continuous_toFun
  have hExactPSyl := exact_pSylowMap hp fP gP hcontfP hExactP
  -- (4) Transport the `p`-Sylow exactness onto the `p`-Sylow *comap* subgroups via the
  -- equality `comap_abelianProfinitePSylow_addEquiv` and `iff_of_ladder_addEquiv`.
  have hs₂ := comap_abelianProfinitePSylow_addEquiv eTgt₂ p
  have hs₃ := comap_abelianProfinitePSylow_addEquiv eTgt₃ p
  have hs₁ := comap_abelianProfinitePSylow_addEquiv eTgt₁' p
  change Function.Exact
    ⇑(pSylowComapCtsMap S.g p n hn0 eTgt₂ hTgtπ₂ eTgt₃ hTgtπ₃).toAddMonoidHom
    ⇑(pSylowComapConnectingCtsMap S hSE U₀ h₁ h₂ h₃ p n (n + 1) hn rfl eTgt₃ hTgtπ₃
        eTgt₁' hTgtπ₁').toAddMonoidHom
  refine (Function.Exact.iff_of_ladder_addEquiv
    (AddEquiv.addSubgroupCongr hs₂.symm) (AddEquiv.addSubgroupCongr hs₃.symm)
    (AddEquiv.addSubgroupCongr hs₁.symm)
    ?_ ?_).mpr hExactPSyl
  · ext x; rfl
  · ext x; rfl

-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (A-side p-Sylow exactness at Ĥⁿ⁺¹(R))
omit [TotallyDisconnectedSpace G] in
/-- **A-side `p`-Sylow exactness at `Ĥⁿ⁺¹(R)(p)`** (`dual:abstract`(ii) /
`dual:ii-content` Step 3, node at the raised source corner `R = S.X₁` at degree
`m = n + 1`, `n ≤ -1`).  The `Function.Exact` fact: the negative-degree A-side
connecting map `δ = pSylowComapConnectingCtsMap …` followed by
`ρ_* = pSylowComapCtsMap S.f …` at the raised degree `m`.

Proof route: `tateProfiniteLES_exact₁` (integral non-positive Tate LES, exactness
at `Ĥⁿ⁺¹(R)`, needs `U₀`/`IsFixedBy`, `n ≤ -1`), transported through
`eTgt_tateProfiniteConnectingProfiniteGrpMap` / `eTgt_tateProfiniteProfiniteGrpMap`,
`exact_pSylowMap`, and `comap_abelianProfinitePSylow_addEquiv`.  Mirrors the
corner-shifted structure of `exact_pSylowComapCtsMap_at_A` (node 2): here the first
ladder map is the connecting `δ` and the second is `ρ_* = S.f`. -/
theorem exact_pSylowComapConnectingCtsMap_at_R (S : ShortComplex (Rep ℤ G)) (hSE : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (p : ℕ) (hp : p.Prime) (n m : ℤ) (hn : n ≤ -1) (hm : n + 1 = m) (hm0 : m ≤ 0)
    (eTgt₃ : Additive ↥(tateProfiniteProfiniteGrp S.X₃ n (by omega)) ≃+ ↥(tateProfinite S.X₃ n))
    (hTgtπ₃ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp S.X₃ n (by omega))),
        (tateProfiniteπ S.X₃ n (by omega) U) (eTgt₃ (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram S.X₃ n (by omega) ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (eTgt₁' : Additive ↥(tateProfiniteProfiniteGrp S.X₁ m hm0) ≃+ ↥(tateProfinite S.X₁ m))
    (hTgtπ₁' : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp S.X₁ m hm0)),
        (tateProfiniteπ S.X₁ m hm0 U) (eTgt₁' (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram S.X₁ m hm0 ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (eTgt₂' : Additive ↥(tateProfiniteProfiniteGrp S.X₂ m hm0) ≃+ ↥(tateProfinite S.X₂ m))
    (hTgtπ₂' : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp S.X₂ m hm0)),
        (tateProfiniteπ S.X₂ m hm0 U) (eTgt₂' (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram S.X₂ m hm0 ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    Function.Exact
      ⇑(pSylowComapConnectingCtsMap S hSE U₀ h₁ h₂ h₃ p n m hn hm eTgt₃ hTgtπ₃ eTgt₁' hTgtπ₁')
      ⇑(pSylowComapCtsMap S.f p m hm0 eTgt₁' hTgtπ₁' eTgt₂' hTgtπ₂') := by
  -- Length (59 lines): as `exact_pSylowComapCtsMap_at_A` (same four steps, node at `R`):
  -- necessary, no extraction worth its statement, not circular.
  subst hm
  -- The `ProfiniteGrp` incarnation additive maps: the connecting `δ` (source corner
  -- `S.X₃` at `n`, target `S.X₁` at `n+1`) then `ρ_* = S.f` (`S.X₁ → S.X₂` at `n+1`).
  set fP : Additive ↥(tateProfiniteProfiniteGrp S.X₃ n (by omega)) →+
      Additive ↥(tateProfiniteProfiniteGrp S.X₁ (n + 1) hm0) :=
    MonoidHom.toAdditive
      (tateProfiniteConnectingProfiniteGrpMap S hSE U₀ h₁ h₂ h₃ n (n + 1) hn rfl).hom.toMonoidHom
      with hfP
  set gP : Additive ↥(tateProfiniteProfiniteGrp S.X₁ (n + 1) hm0) →+
      Additive ↥(tateProfiniteProfiniteGrp S.X₂ (n + 1) hm0) :=
    MonoidHom.toAdditive (tateProfiniteProfiniteGrpMap S.f (n + 1) hm0).hom.toMonoidHom with hgP
  -- (1) `ModuleCat`-level exactness at `S.X₁` (degree `n+1`) of the integral
  -- non-positive Tate LES (`tateProfiniteLES_exact₁`, `n ≤ -1`, needs `U₀`/`IsFixedBy`,
  -- no `IsLevelCompact`), as `Function.Exact` of the underlying additive maps
  -- `tateProfiniteδNeg` / `tateProfiniteMap S.f (n+1)`.
  have hE := tateProfiniteLES_exact₁ S hSE U₀ h₁ h₂ h₃ n hn
  have hFE_M : Function.Exact (tateProfiniteδNeg S hSE U₀ h₁ h₂ h₃ n hn).hom.toAddMonoidHom
      (tateProfiniteMap S.X₁ S.X₂ S.f (n + 1)).hom.toAddMonoidHom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hE
  -- (2) Transport to the `ProfiniteGrp` incarnation maps through the carrier
  -- compatibilities `eTgt_tateProfiniteConnectingProfiniteGrpMap` / `…ProfiniteGrpMap`.
  have comm₁₂ :
      (tateProfiniteδNeg S hSE U₀ h₁ h₂ h₃ n hn).hom.toAddMonoidHom.comp eTgt₃.toAddMonoidHom
      = eTgt₁'.toAddMonoidHom.comp fP := by
    refine AddMonoidHom.ext fun a => ?_
    change (tateProfiniteδNeg S hSE U₀ h₁ h₂ h₃ n hn).hom (eTgt₃ a) = eTgt₁' (fP a)
    have h := eTgt_tateProfiniteConnectingProfiniteGrpMap S hSE U₀ h₁ h₂ h₃ n (n + 1) hn rfl
      eTgt₃ hTgtπ₃ eTgt₁' hTgtπ₁' a
    simp only [eqToHom_refl, Category.comp_id] at h
    exact h.symm
  have comm₂₃ :
      (tateProfiniteMap S.X₁ S.X₂ S.f (n + 1)).hom.toAddMonoidHom.comp eTgt₁'.toAddMonoidHom
      = eTgt₂'.toAddMonoidHom.comp gP := by
    refine AddMonoidHom.ext fun a => ?_
    change (tateProfiniteMap S.X₁ S.X₂ S.f (n + 1)).hom (eTgt₁' a) = eTgt₂' (gP a)
    exact (eTgt_tateProfiniteProfiniteGrpMap S.f (n + 1) hm0 eTgt₁' hTgtπ₁' eTgt₂' hTgtπ₂' a).symm
  have hExactP :=
    Function.Exact.of_ladder_addEquiv_of_exact' eTgt₃ eTgt₁' eTgt₂' comm₁₂ comm₂₃ hFE_M
  -- (3) `p`-Sylow node exactness: the connecting incarnation map `fP` is continuous.
  have hcontfP : Continuous ⇑fP :=
    (tateProfiniteConnectingProfiniteGrpMap S hSE U₀ h₁ h₂ h₃ n (n + 1) hn
      rfl).hom.continuous_toFun
  have hExactPSyl := exact_pSylowMap hp fP gP hcontfP hExactP
  -- (4) Transport the `p`-Sylow exactness onto the `p`-Sylow *comap* subgroups via
  -- `comap_abelianProfinitePSylow_addEquiv` and `iff_of_ladder_addEquiv`.
  have hs₃ := comap_abelianProfinitePSylow_addEquiv eTgt₃ p
  have hs₁ := comap_abelianProfinitePSylow_addEquiv eTgt₁' p
  have hs₂ := comap_abelianProfinitePSylow_addEquiv eTgt₂' p
  change Function.Exact
    ⇑(pSylowComapConnectingCtsMap S hSE U₀ h₁ h₂ h₃ p n (n + 1) hn rfl eTgt₃ hTgtπ₃
        eTgt₁' hTgtπ₁').toAddMonoidHom
    ⇑(pSylowComapCtsMap S.f p (n + 1) hm0 eTgt₁' hTgtπ₁' eTgt₂' hTgtπ₂').toAddMonoidHom
  refine (Function.Exact.iff_of_ladder_addEquiv
    (AddEquiv.addSubgroupCongr hs₃.symm) (AddEquiv.addSubgroupCongr hs₁.symm)
    (AddEquiv.addSubgroupCongr hs₂.symm)
    ?_ ?_).mpr hExactPSyl
  · ext x; rfl
  · ext x; rfl

end TateCohomology
