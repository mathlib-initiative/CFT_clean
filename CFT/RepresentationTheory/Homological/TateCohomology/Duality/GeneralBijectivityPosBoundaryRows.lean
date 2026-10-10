/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosBoundary

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimaryRows

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PSylowDualFunctionExactRows

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.SeamZeroPSylowComapRange

public import CFT.RepresentationTheory.Homological.ContCohomology.SeamPSylowForward


/-!
# The exact rows of the `i = 2` boundary pos `p`-primary five-lemma ladder
(`dual-5-2-2-5-2`)

Task `dual-5-2-2-5-2`.  Pos, `p`-primary analog of the six `Function.Exact` rows of
`GeneralBijectivityPosPrimaryRows` (`dual-5-2-2-2`), specialized to the **`i = 2`
boundary**, where the general `i ≥ 3` lower rows do NOT apply (they thread
`hi3 : 3 ≤ i` and place the raised `R`-corner at the profinite degree `3-i ≤ 0`; at
`i = 2` that raised corner is the discrete degree `3-i = 1`).

Building on the boundary ladder maps and θ-verticals of
`GeneralBijectivityPosBoundary.lean` (`dual-5-2-2-5-1`), this module supplies the
lower rows of the degenerate `i = 2` ladder window

```
 Θ¹(F̃)(p) ─f₁→ Θ¹(R̃)(p) ─f₂→ Θ²(Ã)(p) ─f₃→ Θ²(F̃)(p) ─f₄→ Θ²(R̃)(p)   (upper)
   │θ₁            │θ₂            │θ₃             │θ₄            │θ₅
 D(F,1)(p) ─g₁→ D(R,1)(p) ─g₂→ D(A,0)(p) ─g₃→ D(F,0)(p) ─g₄→ D(R,0)(p)   (lower)
```

over the dual sequence of the `ℤ`-free presentation `0 → R → F → A → 0`.

## What this module supplies vs. what is reused

* **Upper rows `exactU₂/₃/₄`** — reuse the existing `exactU₂Pos`/`exactU₃Pos`/
  `exactU₄Pos` (`GeneralBijectivityPosPrimaryRows.lean`, `dual-5-2-2-2`) verbatim
  at `i = 2`: those are the level-compact Tate LES nodes (`cf:tate-les-lc`(iii)) of
  `groupCohomology.dualSC SA C` and are valid for all `2 ≤ i` (their `A`-node degree is `i ≥ 1`,
  the connecting-node degree is `i-1 ≥ 1`, both in the discrete-torsion half).  No
  new declaration is needed; the `dual-5-2-2-5-4` assembly cites
  `exactU₂Pos hSES hSEdS p 2 hi` etc directly.
* **Lower row at `D(F,0)(p)` (`exactL₄`)** — the purely-functorial degree-`0`
  node `Function.Exact g₃ g₄` (`g₃ = Vi.ladderMapGpiPos`,
  `g₄ = Vi.ladderMapGrhoPos`).  At `i = 2` both `π`- and `ρ`-duals live at degree
  `2-i = 0`, exactly the profinite regime.  This is the *same* purely-profinite
  degree-`0` node as the general `exactL₄Pos` (`GeneralBijectivityPosPrimaryRows.lean`,
  `dual-5-2-2-2`), which is stated over a general
  `V : ThetaResolutionVerticalsPos … p i hi hj …` with only `hi : 2 ≤ i` and
  `hj : 2-i ≤ 0` — both hold at `i = 2` (`hj : 2-2 = 0 ≤ 0`) — and whose body is
  `V.pSylowDualRow_exact_at_DF`.  So `exactL₄Pos Vi hp` already *is* the `i = 2`
  `D(F,0)` row; no boundary-specific declaration is needed and the
  `dual-5-2-2-5-4` assembly cites `exactL₄Pos Vi hp` directly (mirroring the upper
  rows).
* **Lower row at `D(A,0)(p)` (`exactL₃Boundary`)** — the *seam-crossing*
  connecting node `Function.Exact g₂ g₃` (`g₂ = ladderMapG2Boundary`,
  `g₃ = Vi.ladderMapGpiPos`).  Its underlying primal exactness is the target Tate
  LES exactness at `Ĥ⁰(G,A)(p)` between `π_* : Ĥ⁰(F)(p) → Ĥ⁰(A)(p)` and the seam
  connecting map `δ : Ĥ⁰(A)(p) → Ĥ¹(R)(p)` (the degree-`0 → 1` seam
  `seamZeroPSylowComapCtsMap`), `ℚ/ℤ`-dualized.  Because the `D(R,1)(p)` corner is
  the *discrete* (generally non-compact) degree-1 `p`-primary component, this dual
  exactness is NOT an instance of `compLeftQModZd_exact` (which needs all three
  corners compact): it needs the mixed compact/discrete Pontryagin-duality seam
  argument, packaged here as `compLeftQModZd_exact_discreteTarget` (proved).
  **Proved** (`dual-5-2-2-5-2-1`) by that lemma applied to the primal seam
  exactness `exact_seamZeroPSylowComapCtsMap_at_A` (proof `dual-5-2-2-5-2-1-1`).
* **Lower row at `D(R,1)(p)` (`exactL₂Boundary`)** — the *discrete degree-1*
  connecting node `Function.Exact g₁ g₂` (`g₁ = ladderMapGrhoBoundary`,
  `g₂ = ladderMapG2Boundary`).  Its underlying primal exactness is the discrete
  degree-1 Tate LES exactness at `Ĥ¹(G,R)(p)` between the seam connecting map
  `δ : Ĥ⁰(A)(p) → Ĥ¹(R)(p)` and `ρ_* : Ĥ¹(R)(p) → Ĥ¹(F)(p)`, `ℚ/ℤ`-dualized.
  Same mixed compact/discrete obstruction as `exactL₃Boundary`.  **Statement here;
  proof deferred** to `dual-5-2-2-5-2-2`.

Blueprint `dual:abstract`(ii) / `dual:ii-content` Step 3 (the five-lemma ladder
rows, `i = 2` boundary).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

/-- **Mixed compact/discrete Pontryagin (`ℚ/ℤ`) dual exactness**
(`dual:abstract`(ii) / `dual:ii-content` Step 3, seam analytic core).

The seam analog of `compLeftQModZd_exact` (`PSylowDualExactRow.lean`) for a
`ℚ/ℤ`-dualization whose *target* corner is **discrete** rather than compact.  Given
a continuous exact pair `φ₁ : X →ₜ+ Y`, `φ₂ : Y →ₜ+ Z` with `X`, `Y` compact
profinite (totally disconnected Hausdorff) abelian groups and `Z` a **discrete**
abelian group, the topological `ℚ/ℤ`-duals form an exact pair in reverse order.

Unlike `compLeftQModZd_exact` (which needs *all three* corners compact so the
character-extension step is the profinite injective-cogenerator argument
`qmodzd_extend_closed_subgroup`), here the extension into the discrete `Z` is the
purely algebraic injectivity of `ℚ/ℤ` (`CharacterModule.dual_surjective_of_injective`,
Baer): a character of the range subgroup `φ₂(Y) ⊆ Z` extends to `Z` and is
automatically continuous because `Z` is discrete.  The factorization of `ψ`
through `Y / ker φ₂ ≅ φ₂(Y)` is the same algebraic Noether step (continuity of the
transported character again automatic, `φ₂(Y) ⊆ Z` discrete).  Commutativity of
`X`, `Y` is `Prop`-typed (as in `compLeftQModZd_exact`) so the lemma feeds the
`p`-Sylow comap maps (whose carriers are `Additive`s of `ProfiniteGrp`s). -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3
-- (compact/discrete ℚ/ℤ-dual of an exact pair)
theorem compLeftQModZd_exact_discreteTarget {X Y Z : Type}
    [AddGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [AddGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]
    [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [DiscreteTopology Z]
    (hXcomm : ∀ a b : X, a + b = b + a) (hYcomm : ∀ a b : Y, a + b = b + a)
    (φ₁ : X →ₜ+ Y) (φ₂ : Y →ₜ+ Z)
    (h : Function.Exact φ₁ φ₂) :
    Function.Exact
      (ContinuousAddMonoidHom.compLeft QModZd φ₂).toAddMonoidHom
      (ContinuousAddMonoidHom.compLeft QModZd φ₁).toAddMonoidHom := by
  -- Length (41 lines): necessary — the surjectivity half extends a character from
  -- `range φ₂ ≅ Y ⧸ ker φ₂` by injectivity of `ℚ/ℤ` (`dual_surjective_of_injective`); the
  -- quotient/range bookkeeping is the bulk. No construction is at fault and the strategy
  -- is direct; a Mathlib-side `CharacterModule` lemma 'a character vanishing on `ker g`
  -- factors through `g`' would absorb it (not searched for during the port).
  let : AddCommGroup X := { (inferInstance : AddGroup X) with add_comm := hXcomm }
  let : AddCommGroup Y := { (inferInstance : AddGroup Y) with add_comm := hYcomm }
  refine Function.Exact.of_comp_of_mem_range ?_ ?_
  · funext χ
    apply ContinuousAddMonoidHom.ext
    intro y
    change χ (φ₂ (φ₁ y)) = 0
    rw [h.apply_apply_eq_zero y, map_zero]
  · intro ψ hψ
    have hker : ∀ y, φ₂ y = 0 → ψ y = 0 := by
      intro y hy
      obtain ⟨x, rfl⟩ := (h y).mp hy
      exact DFunLike.congr_fun hψ x
    set f := φ₂.toAddMonoidHom with hf
    let ψZ : Y →+ ClassFieldTheory.QModZ :=
      QModZd.equiv.toAddMonoidHom.comp ψ.toAddMonoidHom
    have hKψ : f.ker ≤ ψZ.ker := fun y hy => by
      simp only [AddMonoidHom.mem_ker] at hy ⊢
      change QModZd.equiv (ψ y) = 0
      rw [hker y hy]; rfl
    let ψbar : (Y ⧸ f.ker) →+ ClassFieldTheory.QModZ :=
      QuotientAddGroup.lift f.ker ψZ hKψ
    let e : (Y ⧸ f.ker) ≃+ f.range := QuotientAddGroup.quotientKerEquivRange f
    let ψ'alg : CharacterModule (f.range) :=
      ψbar.comp (e.symm : f.range →+ (Y ⧸ f.ker))
    obtain ⟨χq, hχq⟩ :=
      CharacterModule.dual_surjective_of_injective
        (f.range.subtype.toIntLinearMap) f.range.subtype_injective ψ'alg
    refine ⟨⟨QModZd.ofHom χq, continuous_of_discreteTopology⟩, ?_⟩
    apply ContinuousAddMonoidHom.ext
    intro y
    change χq (φ₂ y) = ψ y
    have hmem : φ₂ y ∈ f.range := ⟨y, rfl⟩
    have he : e.symm (⟨φ₂ y, hmem⟩ : f.range) = QuotientAddGroup.mk y := by
      rw [AddEquiv.symm_apply_eq]; rfl
    have h1 : χq (φ₂ y) = ψ'alg (⟨φ₂ y, hmem⟩ : f.range) :=
      DFunLike.congr_fun hχq (⟨φ₂ y, hmem⟩ : f.range)
    rw [h1]
    change ψbar (e.symm ⟨φ₂ y, hmem⟩) = ψ y
    rw [he]
    exact QuotientAddGroup.lift_mk _ _ y

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

set_option backward.isDefEq.respectTransparency false in
/-- **Primal `p`-part exactness at the seam node `Ĥ⁰(G, S.X₃)(p)`** (`dual:abstract`(ii)
Step 3, `i = 2` boundary / degree-`0 → 1` seam).  The seam-crossing analog of
`exact_pSylowComapCtsMap_at_A` (`PSylowANegExactRow.lean`, `n ≤ -1`, all-profinite):
the `p`-Sylow-restricted target Tate LES exactness at `Ĥ⁰(G, S.X₃)(p)` between
`π_* = pSylowComapCtsMap S.g …` (degree `0`, into the compact `p`-Sylow comap) and
the degree-`0 → 1` seam connecting map `δ = seamZeroPSylowComapCtsMap …` (into the
discrete degree-`1` `p`-primary component).  The underlying (pre-`p`-part) fact is
the target Tate LES seam exactness at `Ĥ⁰(A)` (deg `0 → 1`).

Proved by a machine-checked reduction (`dual-5-2-2-5-2-1-1`): the `π_* then δ⁰ = 0`
direction is discharged here from the integral morphism-level seam composite-zero
(`tateProfiniteMap_comp_π` naturality + the finite fixed-layer Tate composite-zero
`TateCohomology.map_δ`), and the `ker δ⁰ ⊆ range π_*` (absorption/lifting) direction
is the strictly smaller obligation `mem_range_seamZeroPSylowComapCtsMap_at_A`, proved
(`dual-5-2-2-5-2-1-1-1`) from the integral profinite `p`-Sylow seam forward inclusion
`tateProfiniteδSeam_pSylow_ker_le_range` transported to the `p`-Sylow comap subgroups. -/
-- blueprint.tex dual:abstract (ii) Step 3 (target seam exactness at Ĥ⁰(A), deg 0 → 1, p-part)
-- blueprint.tex cf:tate-les-lc (iii)
theorem mem_range_seamZeroPSylowComapCtsMap_at_A
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) (hp : p.Prime)
    (eTgtF : Additive ↥(tateProfiniteProfiniteGrp S.X₂ 0 (le_refl (0 : ℤ)))
        ≃+ ↥(tateProfinite S.X₂ 0))
    (hTgtπF : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp S.X₂ 0 (le_refl (0 : ℤ)))),
        (tateProfiniteπ S.X₂ 0 (le_refl (0 : ℤ)) U) (eTgtF (Additive.ofMul a))
          = limit.π (tateProfiniteFiniteDiagram S.X₂ 0 (le_refl (0 : ℤ))
              ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (eTgtA : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))
        ≃+ ↥(tateProfinite S.X₃ 0))
    (hTgtπA : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))),
        (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U) (eTgtA (Additive.ofMul a))
          = limit.π (tateProfiniteFiniteDiagram S.X₃ 0 (le_refl (0 : ℤ))
              ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (y : ↥((abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)).comap eTgtA.toAddMonoidHom))
    (hy : ⇑(seamZeroPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA) y = 0) :
    y ∈ Set.range ⇑(pSylowComapCtsMap S.g p 0 (le_refl (0 : ℤ)) eTgtF hTgtπF eTgtA hTgtπA) := by
  -- Length (51 lines): the mathematics is two lines (`δSeam` kills `x`, so `x` lifts by
  -- `tateProfiniteδSeam_pSylow_ker_le_range`); the rest transports along the incarnations
  -- `eTgtA`/`eTgtF` and the `p`-Sylow comaps. Not circular; the reusable piece is a
  -- 'range membership through comap incarnations' lemma shared with the `_at_R` proof,
  -- recorded in the task notes rather than extracted during the port.
  -- The underlying source element `x = eTgtA y ∈ Ĥ⁰(G, S.X₃)`, in the profinite `p`-Sylow.
  have hxmem : eTgtA (y : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ))))
      ∈ abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0) := by
    have h := y.2
    rw [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom] at h
    exact h
  -- Unfold `hy` through `seamZeroPSylowComapHom_coe` to `δ_fixed(π_{U₀}(eTgtA y)) = 0`.
  have hy0 : (seamZeroPSylowComapHom S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA y : TateDisc S.X₁ 1)
      = 0 := by
    have h := congrArg (Subtype.val)
      (show seamZeroPSylowComapHom S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA y = 0 from hy)
    simpa using h
  have hcoe := seamZeroPSylowComapHom_coe S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA y
  rw [hy0] at hcoe
  -- `tateProfiniteSeamZeroDeltaHom = tateProfiniteδSeam` definitionally, so `δSeam(eTgtA y) = 0`.
  have hδ : (tateProfiniteδSeam S hS U₀ h₁ h₂ h₃).hom
        (eTgtA (y : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ))))) = 0 := by
    have hkey : (tateProfiniteδSeam S hS U₀ h₁ h₂ h₃).hom
          (eTgtA (y : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))))
        = (tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃).hom.toAddMonoidHom
            ((tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀).hom.toAddMonoidHom
              (eTgtA (y : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))))) := rfl
    rw [hkey]
    exact hcoe.symm
  -- Integral profinite `p`-Sylow seam forward inclusion: lift `x` along `g` to `w ∈ Ĥ⁰(S.X₂)(p)`.
  obtain ⟨w, _hwmem, hw⟩ :=
    tateProfiniteδSeam_pSylow_ker_le_range S hS U₀ h₁ h₂ h₃ p hp hxmem hδ
  -- Transport `w` back to the `p`-Sylow comap subgroup via `eTgtF.symm`.
  have hvmem : eTgtF.symm w
      ∈ (abelianProfinitePSylow p ↥(tateProfinite S.X₂ 0)).comap eTgtF.toAddMonoidHom := by
    rw [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
    exact _hwmem
  refine ⟨⟨eTgtF.symm w, hvmem⟩, ?_⟩
  -- The comap preimage maps to `y`: check on `.val` through the injective `eTgtA`.
  apply Subtype.ext
  apply eTgtA.injective
  have hEv : eTgtA ((pSylowComapCtsMap S.g p 0 (le_refl (0 : ℤ)) eTgtF hTgtπF eTgtA hTgtπA
          ⟨eTgtF.symm w, hvmem⟩) : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ))))
      = tateProfiniteMap S.X₂ S.X₃ S.g 0
          (eTgtF ((⟨eTgtF.symm w, hvmem⟩ :
              ↥((abelianProfinitePSylow p ↥(tateProfinite S.X₂ 0)).comap eTgtF.toAddMonoidHom)) :
            Additive ↥(tateProfiniteProfiniteGrp S.X₂ 0 (le_refl (0 : ℤ))))) :=
    eTgt_tateProfiniteProfiniteGrpMap S.g 0 (le_refl (0 : ℤ)) eTgtF hTgtπF eTgtA hTgtπA
      ((⟨eTgtF.symm w, hvmem⟩ :
          ↥((abelianProfinitePSylow p ↥(tateProfinite S.X₂ 0)).comap eTgtF.toAddMonoidHom)) :
        Additive ↥(tateProfiniteProfiniteGrp S.X₂ 0 (le_refl (0 : ℤ))))
  rw [hEv]
  change tateProfiniteMap S.X₂ S.X₃ S.g 0 (eTgtF (eTgtF.symm w))
      = eTgtA (y : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ))))
  rw [AddEquiv.apply_symm_apply]
  exact hw

-- BUMP: `rw [← Category.assoc]` in `hfront` no longer matches across the `tateProfiniteπ`
-- codomain seam
-- (`(tateCohomologyFunctor 0).obj (fixedRep …)` vs the layer diagram object); BUMP.md A.1/5.
set_option backward.isDefEq.respectTransparency.types false in
-- blueprint.tex dual:abstract (ii) Step 3 (target seam exactness at Ĥ⁰(A), deg 0 → 1, p-part)
-- blueprint.tex cf:tate-les-lc (iii)
theorem exact_seamZeroPSylowComapCtsMap_at_A
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) (hp : p.Prime)
    (eTgtF : Additive ↥(tateProfiniteProfiniteGrp S.X₂ 0 (le_refl (0 : ℤ)))
        ≃+ ↥(tateProfinite S.X₂ 0))
    (hTgtπF : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp S.X₂ 0 (le_refl (0 : ℤ)))),
        (tateProfiniteπ S.X₂ 0 (le_refl (0 : ℤ)) U) (eTgtF (Additive.ofMul a))
          = limit.π (tateProfiniteFiniteDiagram S.X₂ 0 (le_refl (0 : ℤ))
              ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (eTgtA : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))
        ≃+ ↥(tateProfinite S.X₃ 0))
    (hTgtπA : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))),
        (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U) (eTgtA (Additive.ofMul a))
          = limit.π (tateProfiniteFiniteDiagram S.X₃ 0 (le_refl (0 : ℤ))
              ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    Function.Exact
      ⇑(pSylowComapCtsMap S.g p 0 (le_refl (0 : ℤ)) eTgtF hTgtπF eTgtA hTgtπA)
      ⇑(seamZeroPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA) := by
  -- Length (54 lines): composite-zero via the fixed-layer `TateCohomology.map_δ` plus the
  -- range half (`mem_range_seamZeroPSylowComapCtsMap_at_A`, already extracted). The
  -- remaining length is the incarnation transport of `hcompM`; strategy direct, not
  -- circular, no construction to fix beyond the declared `seamZeroPSylowComapCtsMap` seam.
  refine Function.Exact.of_comp_of_mem_range ?_ ?_
  · -- `π_* then δ⁰ = 0`: the integral morphism-level seam composite-zero, transported.
    -- The integral morphism-level seam composite-zero
    -- `tateProfiniteMap S.g 0 ≫ tateProfiniteSeamZeroDeltaHom = 0`
    -- (mirrors `tateProfinitePadicLES_comp_zero₃`'s seam branch, `⊗ℤ_p`-free):
    -- naturality `tateProfiniteMap_comp_π` reduces `π ∘ (tateProfiniteMap S.g 0)` to the
    -- fixed-layer map `g_layer`, and `g_layer ≫ tateδ = 0` is the finite Tate composite
    -- `TateCohomology.map_δ` at layer `U₀`.
    have hcompM : tateProfiniteMap S.X₂ S.X₃ S.g 0
          ≫ tateProfiniteSeamZeroDeltaHom S hS U₀ h₁ h₂ h₃ = 0 := by
      have hfront : tateProfiniteMap S.X₂ S.X₃ S.g 0
          ≫ tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀
          ≫ TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0 = 0 := by
        rw [← Category.assoc, tateProfiniteMap_comp_π S.X₂ S.X₃ S.g 0 (le_refl (0 : ℤ)) U₀,
          Category.assoc,
          show (_root_.tateCohomologyFunctor 0).map
                (fixedRepMap S.X₂ S.X₃ S.g (U₀ : Subgroup G))
                ≫ TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0 = 0 from
            TateCohomology.map_δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0,
          Limits.comp_zero]
      rw [tateProfiniteSeamZeroDeltaHom, tateProfiniteδPSeamFixedLayer]
      slice_lhs 1 3 => rw [hfront]
      simp only [Limits.zero_comp]
    funext x
    apply Subtype.ext
    change (seamZeroPSylowComapHom S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA
        (pSylowComapCtsMap S.g p 0 (le_refl (0 : ℤ)) eTgtF hTgtπF eTgtA hTgtπA x)
          : TateDisc S.X₁ 1) = 0
    rw [seamZeroPSylowComapHom_coe S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA]
    -- Rewrite `eTgtA ((π_* x).val)` to the `ModuleCat`-level `tateProfiniteMap S.g 0`.
    have hEv : eTgtA ((pSylowComapCtsMap S.g p 0 (le_refl (0 : ℤ)) eTgtF hTgtπF eTgtA hTgtπA x)
          : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ))))
        = tateProfiniteMap S.X₂ S.X₃ S.g 0
            (eTgtF (x : Additive ↥(tateProfiniteProfiniteGrp S.X₂ 0 (le_refl (0 : ℤ))))) :=
      eTgt_tateProfiniteProfiniteGrpMap S.g 0 (le_refl (0 : ℤ)) eTgtF hTgtπF eTgtA hTgtπA
        (x : Additive ↥(tateProfiniteProfiniteGrp S.X₂ 0 (le_refl (0 : ℤ))))
    rw [hEv]
    -- The seam value equals `tateProfiniteSeamZeroDeltaHom` of the transported element,
    -- which vanishes by the morphism-level composite-zero `hcompM`.
    have hfin0 : (tateProfiniteSeamZeroDeltaHom S hS U₀ h₁ h₂ h₃)
          (tateProfiniteMap S.X₂ S.X₃ S.g 0
            (eTgtF (x : Additive ↥(tateProfiniteProfiniteGrp S.X₂ 0 (le_refl (0 : ℤ)))))) = 0 := by
      have h : (tateProfiniteMap S.X₂ S.X₃ S.g 0
            ≫ tateProfiniteSeamZeroDeltaHom S hS U₀ h₁ h₂ h₃)
          (eTgtF (x : Additive ↥(tateProfiniteProfiniteGrp S.X₂ 0 (le_refl (0 : ℤ))))) = 0 := by
        rw [hcompM]; rfl
      rwa [ModuleCat.comp_apply] at h
    -- `δ_fixed(π(w)) = tateProfiniteSeamZeroDeltaHom w` by `ModuleCat` composition
    -- (`tateProfiniteSeamZeroDeltaHom = π ≫ δ_fixed`), matching `hfin0` up to defeq.
    exact hfin0
  · -- `ker δ⁰ ⊆ range π_*`: the strictly smaller absorption/lifting obligation.
    intro y hy
    exact mem_range_seamZeroPSylowComapCtsMap_at_A S hS U₀ h₁ h₂ h₃ p hp
      eTgtF hTgtπF eTgtA hTgtπA y hy

section BoundaryRows

variable {C : Rep ℤ G} {fmC : FormationModule C} {hCd : IsDiscrete C}
  {p : ℕ}
  {A F R : Rep ℤ G} [Module.Finite ℤ A]
  [Module.Finite ℤ F] [Module.Free ℤ F] [Module.Finite ℤ R] [Module.Free ℤ R]
  (Vi : ThetaResolutionVerticalsPos C fmC hCd p 2 (le_refl 2) (sub_nonpos.mpr (le_refl 2)) A F R)

-- The `D(F,0)(p)` lower row (`Function.Exact g₃ g₄`) is NOT restated here: it is
-- the general `exactL₄Pos Vi hp` (`GeneralBijectivityPosPrimaryRows.lean`) verbatim
-- at `i = 2` (its hypotheses `hi : 2 ≤ i`, `hj : 2-i ≤ 0` both hold), so the
-- `dual-5-2-2-5-4` assembly cites `exactL₄Pos Vi hp` directly.  See module docstring.

/-- **`exactL₃Boundary`** (`dual:abstract`(ii) Step 3, `i = 2` boundary, dual node
`D(A,0)(p)`): `Function.Exact g₂ g₃`, exactness at the `D(A)`-node of the `ℚ/ℤ`-dual
lower row, where `g₂ = ladderMapG2Boundary` is the seam-crossing connecting rung
(`ℚ/ℤ`-dual of the degree-`0 → 1` seam connecting map `δ : Ĥ⁰(A)(p) → Ĥ¹(R)(p)`,
`seamZeroPSylowComapCtsMap`) and `g₃ = Vi.ladderMapGpiPos` is the degree-`0`
`π`-dual.

The underlying primal exactness is the target Tate LES exactness at `Ĥ⁰(G,A)(p)`
between `π_*` (in) and `δ` (out), `ℚ/ℤ`-dualized.  Unlike the `i ≥ 3` node
`exactL₃Pos`, the `D(R,1)(p)` corner is the *discrete* (generally non-compact)
degree-1 `p`-primary component, so this dual row is NOT an instance of
`compLeftQModZd_exact` (which requires all three corners compact); it needs the
mixed compact/discrete Pontryagin-duality seam argument.

Proved (`dual-5-2-2-5-2-1`) by dualizing the primal `p`-part seam exactness at
`Ĥ⁰(A)(p)` (`exact_seamZeroPSylowComapCtsMap_at_A`, proof `dual-5-2-2-5-2-1-1`)
with the mixed compact/discrete Pontryagin lemma
`compLeftQModZd_exact_discreteTarget` (compact `D(F,0)`/`D(A,0)` corners, discrete
`D(R,1)` corner), after peeling the `+1` connecting-rung sign with
`exact_zsmul_left`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (i = 2 boundary lower dual node D(A,0)(p), seam-crossing)
-- blueprint.tex cf:tate-les-lc (iii) (target seam exactness at Ĥ⁰(A), deg 0 → 1)
theorem exactL₃Boundary (hp : p.Prime) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy R (U₀ : Subgroup G)) (h₂ : IsFixedBy F (U₀ : Subgroup G))
    (h₃ : IsFixedBy A (U₀ : Subgroup G)) :
    Function.Exact
      (ladderMapG2Boundary (ShortComplex.mk Vi.ρ Vi.π Vi.hρπ) Vi.hSE U₀ h₁ h₂ h₃ p hp
        Vi.eTgtA Vi.hTgtπA)
      Vi.ladderMapGpiPos := by
  -- Compactness of the `p`-Sylow comap corners `D(F,0)`, `D(A,0)` (`X`, `Y` of the
  -- mixed-duality lemma); the discrete degree-`1` `D(R,1)` corner (`Z`) is not compact.
  have := compactSpace_comap_pSylow
    (X := Additive ↥(tateProfiniteProfiniteGrp F (2 - 2) (by norm_num))) p Vi.eTgtF
  have := compactSpace_comap_pSylow
    (X := Additive ↥(tateProfiniteProfiniteGrp A (2 - 2) (by norm_num))) p Vi.eTgtA
  -- Expose the underlying `compLeft` maps and peel the `+1` connecting-rung sign
  -- (`(-1)^{|i-1|+1} = +1` at `i = 2`), then dualize the primal seam exactness with
  -- the mixed compact/discrete Pontryagin lemma.
  rw [ladderMapG2Boundary, ThetaResolutionVerticalsPos.ladderMapGpiPos]
  refine exact_zsmul_left ((isUnit_one.neg).pow _) ?_
  exact compLeftQModZd_exact_discreteTarget
    (ThetaResolutionVerticalsPos.comap_pSylow_add_comm F (2 - 2) _ Vi.eTgtF)
    (ThetaResolutionVerticalsPos.comap_pSylow_add_comm A (2 - 2) _ Vi.eTgtA)
    (pSylowComapCtsMap Vi.π p (2 - 2) _ Vi.eTgtF Vi.hTgtπF Vi.eTgtA Vi.hTgtπA)
    (seamZeroPSylowComapCtsMap (ShortComplex.mk Vi.ρ Vi.π Vi.hρπ) Vi.hSE U₀ h₁ h₂ h₃ p hp
      Vi.eTgtA Vi.hTgtπA)
    (exact_seamZeroPSylowComapCtsMap_at_A (ShortComplex.mk Vi.ρ Vi.π Vi.hρπ) Vi.hSE U₀
      h₁ h₂ h₃ p hp Vi.eTgtF Vi.hTgtπF Vi.eTgtA Vi.hTgtπA)

omit [TotallyDisconnectedSpace G] in
/-- **Primal seam `p`-part exactness at `Ĥ¹(G, R)(p)`** (`dual:abstract`(ii) Step 3,
the primal input to the `i = 2` boundary node `D(R,1)(p)`): the degree-`0 → 1` seam
connecting map `δ = seamZeroPSylowComapCtsMap` (from the compact `p`-Sylow comap
of `Ĥ⁰(A)`) followed by `ρ_* = primaryComponentMap (tateProfiniteMapDisc S.f)`
(the discrete degree-1 `p`-primary component map `Ĥ¹(R)(p) → Ĥ¹(F)(p)`) form a
`Function.Exact` pair.  This is the seam-crossing (degree `0 → 1`) analog of
`exact_pSylowComapConnectingCtsMap_at_R` (`PSylowANegExactRow.lean`, all-profinite,
`n ≤ -1`): the primal exactness of the target Tate LES at the degree-1 discrete
corner `Ĥ¹(R)`, restricted to `p`-parts (`exact_primaryComponentMap`).  Statement
here; **proof deferred** to `dual-5-2-2-5-2-2-1`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (primal seam exactness at Ĥ¹(R)(p), deg 0 → 1)
-- blueprint.tex cf:tate-les-lc (iii) (target seam exactness at Ĥ¹(R), deg 0 → 1)
theorem exact_seamZeroPSylowComapCtsMap_at_R
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (p : ℕ) (hp : p.Prime)
    (eTgtA : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ))) ≃+
        ↥(tateProfinite S.X₃ 0))
    (hTgtπA : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))),
        (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U) (eTgtA (Additive.ofMul a))
          = limit.π (tateProfiniteFiniteDiagram S.X₃ 0 (le_refl (0 : ℤ))
              ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    Function.Exact
      ⇑(seamZeroPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA)
      ⇑(primaryComponentMap (tateProfiniteMapDisc S.f) p) := by
  -- Length (47 lines): exactness is `tateProfinitePadicSeamColim_exact₁` transported along
  -- the padic ↔ primary bridge `tateProfinitePadicOnePrimary_addEquiv`; the length is that
  -- transport (range/ker as sets, then elementwise). Necessary at this API; strategy direct,
  -- not circular; shares the comap/image transport idiom noted at `_at_A`.
  have : Fact p.Prime := ⟨hp⟩
  -- Source-image half: `range(seam) = e₁ '' range(δ_p)` where
  -- `e₁ = tateProfinitePadicOnePrimary_addEquiv S.X₁ p` is the degree-1 padic ↔
  -- primary bridge (`dual-5-2-2-5-2-2-1-1`, `hp`-free).
  have hrange := seamZeroPSylowComapCtsMap_range_eq S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA
  -- `hp`-free `p`-adic seam exactness at the finite `Ĥ¹(R)(p)` corner:
  -- `range(δ_p) = ker(f(p))` (`tateProfinitePadicSeamColim_exact₁`), as submodules.
  have hrk : LinearMap.range (tateProfiniteδPSeam S hS U₀ h₁ h₂ h₃ p).hom
      = LinearMap.ker (tateProfinitePadicMap S.X₁ S.X₂ S.f p 1).hom :=
    (tateProfinitePadicSeamColim_exact₁ S hS U₀ h₁ h₂ h₃ p).moduleCat_range_eq_ker
  -- The seam-boundary preimage predicate, transported to `ker(f(p))`.
  have hrng : ∀ z, (∃ w, (tateProfiniteδPSeam S hS U₀ h₁ h₂ h₃ p).hom w = z)
      ↔ (tateProfinitePadicMap S.X₁ S.X₂ S.f p 1).hom z = 0 := by
    intro z
    rw [← LinearMap.mem_range, hrk, LinearMap.mem_ker]
  intro y
  rw [hrange]
  -- Every `y` is `e₁ z` (the bridge is an `AddEquiv`).
  obtain ⟨z, rfl⟩ :
      ∃ z, (tateProfinitePadicOnePrimary_addEquiv S.X₁ p) z = y :=
    ⟨(tateProfinitePadicOnePrimary_addEquiv S.X₁ p).symm y,
      (tateProfinitePadicOnePrimary_addEquiv S.X₁ p).apply_symm_apply y⟩
  -- Bridge naturality: `ρ_*` on the discrete primary side matches `f(p)` on the
  -- padic side (`tateProfiniteMapDisc = tateProfiniteMap` since `TateDisc.equiv` is
  -- the identity `AddEquiv`).
  have hnat : (primaryComponentMap (tateProfiniteMapDisc S.f) p)
        ((tateProfinitePadicOnePrimary_addEquiv S.X₁ p) z)
      = (tateProfinitePadicOnePrimary_addEquiv S.X₂ p)
          ((tateProfinitePadicMap S.X₁ S.X₂ S.f p 1).hom z) := by
    rw [← tateProfinitePadicOnePrimary_addEquiv_naturality S.X₁ S.X₂ p S.f z]
    rfl
  rw [hnat]
  -- Peel the injective bridge `e₂` on the target corner.
  rw [show ((tateProfinitePadicOnePrimary_addEquiv S.X₂ p)
        ((tateProfinitePadicMap S.X₁ S.X₂ S.f p 1).hom z) = 0)
        ↔ (tateProfinitePadicMap S.X₁ S.X₂ S.f p 1).hom z = 0 from by
      rw [← map_zero (tateProfinitePadicOnePrimary_addEquiv S.X₂ p)]
      exact (tateProfinitePadicOnePrimary_addEquiv S.X₂ p).injective.eq_iff]
  -- Match `ker(f(p))` with `e₁ '' range(δ_p)`.
  rw [Set.mem_image]
  constructor
  · intro h0
    exact ⟨z, (hrng z).mpr h0, rfl⟩
  · rintro ⟨x, hx, hxz⟩
    have hxeq : x = z := (tateProfinitePadicOnePrimary_addEquiv S.X₁ p).injective hxz
    rw [hxeq] at hx
    exact (hrng z).mp (Set.mem_range.mp hx)

/-- **`exactL₂Boundary`** (`dual:abstract`(ii) Step 3, `i = 2` boundary, dual node
`D(R,1)(p)`): `Function.Exact g₁ g₂`, exactness at the `D(R)`-node of the `ℚ/ℤ`-dual
lower row, where `g₁ = ladderMapGrhoBoundary` is the discrete degree-1 `ρ`-dual
(`D(F,1)(p) → D(R,1)(p)`) and `g₂ = ladderMapG2Boundary` is the seam-crossing
connecting rung.

The underlying primal exactness is the discrete degree-1 Tate LES exactness at
`Ĥ¹(G,R)(p)` between the seam connecting map `δ : Ĥ⁰(A)(p) → Ĥ¹(R)(p)` (in) and
`ρ_* : Ĥ¹(R)(p) → Ĥ¹(F)(p)` (out), `ℚ/ℤ`-dualized
(`exact_seamZeroPSylowComapCtsMap_at_R`, proof deferred to `dual-5-2-2-5-2-2-1`).
Unlike the `i ≥ 3` node `exactL₂Pos` (whose `R`-corner lives at the profinite
raised degree `3-i ≤ 0`), here the incoming `D(R,1)(p)` corner is the *discrete*
degree-1 `p`-primary component `Ĥ¹(R)(p)`.  But at the `i = 2` boundary the source
`R` is `ℤ`-free finite, so `Ĥ¹(R)` is **finite** (`finite_tateProfiniteOne`), hence
compact discrete: the seam thus *does* fall under the compact Pontryagin dual
exactness `compLeftQModZd_exact` (all three corners compact — the `D(F,1)`/`D(R,1)`
corners finite discrete, the `D(A,0)` corner the compact `p`-Sylow comap), applied
to the primal seam exactness above and peeled of the `+1` connecting sign by
`exact_zsmul_right`.  (The explicit `@compLeftQModZd_exact` spelling supplies the
`CompactSpace` of the `D(A,0)` comap corner via `compactSpace_comap_pSylow`,
bridging the `2-i = 0` degree cast that plain instance search does not reduce.) -/
-- blueprint.tex dual:abstract (ii) Step 3 (i = 2 boundary lower dual node D(R,1)(p), discrete)
-- blueprint.tex cf:tate-les-lc (iii) (target seam exactness at Ĥ¹(R), deg 0 → 1)
theorem exactL₂Boundary (hp : p.Prime) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy R (U₀ : Subgroup G)) (h₂ : IsFixedBy F (U₀ : Subgroup G))
    (h₃ : IsFixedBy A (U₀ : Subgroup G)) :
    Function.Exact
      (ladderMapGrhoBoundary Vi.ρ p)
      (ladderMapG2Boundary (ShortComplex.mk Vi.ρ Vi.π Vi.hρπ) Vi.hSE U₀ h₁ h₂ h₃ p hp
        Vi.eTgtA Vi.hTgtπA) := by
  have : Finite (TateDisc R 1) := finite_tateProfiniteOne R Vi.hRd
  have : Finite (TateDisc F 1) := finite_tateProfiniteOne F Vi.hFd
  have hex : Function.Exact
      (ContinuousAddMonoidHom.compLeft QModZd
        (⟨primaryComponentMap (tateProfiniteMapDisc Vi.ρ) p, continuous_of_discreteTopology⟩ :
          _ →ₜ+ _)).toAddMonoidHom
      (ContinuousAddMonoidHom.compLeft QModZd
        (seamZeroPSylowComapCtsMap (ShortComplex.mk Vi.ρ Vi.π Vi.hρπ) Vi.hSE U₀ h₁ h₂ h₃ p hp
          Vi.eTgtA Vi.hTgtπA)).toAddMonoidHom := by
    -- `@`-spelling: the `CompactSpace` of the `D(A,0)` `p`-Sylow comap corner is
    -- supplied explicitly (`compactSpace_comap_pSylow`) so full defeq bridges the
    -- `2 - i = 0` degree of `Vi.eTgtA`; the finite `D(F,1)`/`D(R,1)` corners get
    -- their `CompactSpace`/`T2`/`TotallyDisconnected` from the `Finite` instances.
    refine @compLeftQModZd_exact _ _ _
      _ _ _ (compactSpace_comap_pSylow p Vi.eTgtA) _ _
      _ _ _ _ _ _
      _ _ _ _ _ _
      ?_ ?_ ?_
      (seamZeroPSylowComapCtsMap (ShortComplex.mk Vi.ρ Vi.π Vi.hρπ) Vi.hSE U₀ h₁ h₂ h₃ p hp
        Vi.eTgtA Vi.hTgtπA)
      ⟨primaryComponentMap (tateProfiniteMapDisc Vi.ρ) p, continuous_of_discreteTopology⟩
      (exact_seamZeroPSylowComapCtsMap_at_R (ShortComplex.mk Vi.ρ Vi.π Vi.hρπ) Vi.hSE U₀
        h₁ h₂ h₃ p hp Vi.eTgtA Vi.hTgtπA)
    · exact fun a b => ThetaResolutionVerticalsPos.comap_pSylow_add_comm (p := p)
        (ShortComplex.mk Vi.ρ Vi.π Vi.hρπ).X₃ 0 (by norm_num) Vi.eTgtA a b
    · exact fun a b => add_comm a b
    · exact fun a b => add_comm a b
  rw [ladderMapGrhoBoundary, ladderMapG2Boundary]
  exact exact_zsmul_right ((isUnit_one.neg).pow _) hex

end BoundaryRows

end TateCohomology
