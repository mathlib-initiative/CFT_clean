/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteSeamZeroDeltaBridgeCompat

public import CFT.RepresentationTheory.Homological.ContCohomology.TateLES


/-!
# Degree-`0` seam `ker δ⁰ ⊆ range q_*` on the profinite `p`-Sylow

This module assembles the **degree-`0` seam exactness** `ker δ⁰ ⊆ range q_*` for
the profinite integral Tate long exact sequence, restricted to the `p`-Sylow of
`Ĥ⁰(G, S.X₃)` (Route A, step 3 of `dual-5-1-2-2-2-2-3-1`).

## The statement

For `y` in the `p`-Sylow `abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)` with
integral seam value `tateProfiniteSeamZeroDelta … y = 0`, there is a preimage
`x ∈ Ĥ⁰(G, S.X₂)` with `q_* x = ↑y` in `Ĥ⁰(G, S.X₃)`.

The literal *integral* statement (unrestricted `y`) is **false** — deeper norm
subgroups lie in `ker δ⁰` but not in `range q_*`; the `p`-Sylow restriction is the
true, downstream-usable form (see the parent task's Correction section).

## Route (Route A: transport the proved `p`-adic seam exactness)

`tateProfinitePadicLES_exact₃_seam` (`ProfiniteCohomology/TateLES.lean`, FULLY
PROVED) gives `.Exact` of `ShortComplex.mk (tateProfiniteMapPZero S.X₂ S.X₃ S.g p)
(tateProfiniteδPSeamZero …)`, hence `ker (tateProfiniteδPSeamZero) ⊆
range (tateProfiniteMapPZero)`. For `y` in the `p`-Sylow with `δ⁰ y = 0`:

1. **Bridge compat** (`tateProfiniteSeamZeroDelta_bridge_eq_zero`,
   `-3-1-2-1`): `δ⁰ y = 0 ⇒ tateProfiniteδPSeamZero (bridge y) = 0`.
2. **`p`-adic exactness** at the corrected degree-`0` object: `∃ x̄,
   tateProfiniteMapPZero x̄ = bridge y`.
3. **Back-transport**: `x' := (bridge S.X₂).symm x̄` lies in the `p`-Sylow of
   `Ĥ⁰(G, S.X₂)`; the `q_*` naturality square of the bridge
   (`tateProfiniteZeroPSylow_padic_bridge_naturality`, `-3-1-1`) plus injectivity
   of the `S.X₃` bridge give `q_* x' = y`, i.e. `q_* ↑x' = ↑y`.
-- blueprint.tex dual:abstract (ii) Step 3 (integral Tate LES exactness at Ĥ⁰, degree-0 seam)
-- blueprint.tex profinite-cohom:tate-les (seam i = 0)
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace ContinuousCohomology

open ClassFieldTheory TateCohomology

section SeamZeroKerRange

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Degree-`0` seam `ker δ⁰ ⊆ range q_*` on the profinite `p`-Sylow.** For `y`
in the `p`-Sylow of `Ĥ⁰(G, S.X₃)` with integral seam value
`tateProfiniteSeamZeroDelta … y = 0`, there is `x ∈ Ĥ⁰(G, S.X₂)` with
`q_* x = ↑y`. Assembled by transporting the proved `p`-adic seam exactness
`tateProfinitePadicLES_exact₃_seam` through the degree-`0` `p`-adic bridge iso and
its `q_*` naturality square. This is the true, downstream-usable form consumed by
`dual-5-1-2-2-2-2-3-2` Step 2 (`aSidePSylowQMap_surjective_seam`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (integral Tate LES exactness at Ĥ⁰, degree-0 seam)
theorem tateProfiniteSeamZero_pSylow_ker_le_range
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) [Fact p.Prime]
    (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃)
    (hp : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G))) :
    ∀ y : ↥(abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)),
      tateProfiniteSeamZeroDelta S hS U₀ h₁ h₂ h₃ p y = 0 →
      ∃ x : ↥(tateProfinite S.X₂ 0),
        (tateProfiniteMap S.X₂ S.X₃ S.g 0).hom.toAddMonoidHom x = (y : _) := by
  intro y hy
  -- Step 1: `δ⁰ y = 0 ⇒ tateProfiniteδPSeamZero (bridge y) = 0` (bridge compat).
  have hδ := tateProfiniteSeamZeroDelta_bridge_eq_zero S hS U₀ h₁ h₂ h₃ p hd₃ hp y hy
  -- Step 2: `p`-adic seam exactness gives a preimage `x̄`.
  have hExact := tateProfinitePadicLES_exact₃_seam S hS U₀ h₁ h₂ h₃ p hp
  obtain ⟨xbar, hxbar⟩ := (ShortComplex.moduleCat_exact_iff _).1 hExact
    (tateProfiniteZeroPSylow_padic_bridge S.X₃ hd₃ p hp y) hδ
  -- Step 3: pull `x̄` back through the `S.X₂` bridge and use `q_*` naturality.
  set x' := (tateProfiniteZeroPSylow_padic_bridge S.X₂ hd₂ p hp).symm xbar with hx'
  have hnat := DFunLike.congr_fun
    (tateProfiniteZeroPSylow_padic_bridge_naturality (A := S.X₂) (B := S.X₃) (f := S.g)
      (p := p) hd₂ hd₃ hp) x'
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.coe_toAddMonoidHom, LinearMap.toAddMonoidHom_coe] at hnat
  -- `hnat : bridge₃ (pSylowRestrict q_* p x') = tateProfiniteMapPZero.hom (bridge₂ x')`.
  rw [hx', AddEquiv.apply_symm_apply] at hnat
  -- `hnat : bridge₃ (pSylowRestrict q_* p x') = tateProfiniteMapPZero.hom xbar`.
  have hbridge : (tateProfiniteZeroPSylow_padic_bridge S.X₃ hd₃ p hp)
        ((pSylowRestrict (tateProfiniteMap S.X₂ S.X₃ S.g 0).hom.toAddMonoidHom p) x')
      = (tateProfiniteZeroPSylow_padic_bridge S.X₃ hd₃ p hp) y := by
    rw [hnat]; exact hxbar
  have hkey := (EquivLike.apply_eq_iff_eq _).mp hbridge
  -- `hkey : pSylowRestrict q_* p x' = y`; read off the value coordinate.
  refine ⟨(x' : ↥(tateProfinite S.X₂ 0)), ?_⟩
  have := congrArg Subtype.val hkey
  simpa [pSylowRestrict] using this

end SeamZeroKerRange

end ContinuousCohomology
