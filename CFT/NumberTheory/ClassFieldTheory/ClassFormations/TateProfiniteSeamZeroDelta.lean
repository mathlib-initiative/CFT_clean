/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteZeroPadicBridge


/-!
# The integral degree-`0` seam connecting map `δ⁰` on the profinite `p`-Sylow

This module defines the **integral degree-`0` seam connecting map** `δ⁰` (Route A,
step 2 of the degree-`0` seam exactness `dual-5-1-2-2-2-2-3-1`) and records that
its `p`-Sylow image lands in the `p`-Sylow of `Ĥ¹(G, A')`.

## The integral seam map

The integral (`⊗ℤ_p`-free) degree-`0` seam boundary is

    tateProfiniteSeamZeroDeltaHom :
      tateProfinite S.X₃ 0 ⟶ tateProfinite S.X₁ 1

built exactly like the `p`-primary seam `tateProfiniteδPSeam` (`TateConnecting`)
but **without** the final `⊗ℤ_p`: the profinite limit projection
`tateProfiniteπ S.X₃ 0 le_rfl U₀ : Ĥ⁰(G, S.X₃) ⟶ Ĥ⁰(G/U₀, S.X₃^{U₀})` onto the
fixed trivializing layer, followed by the fixed-layer boundary
`tateProfiniteδPSeamFixedLayer` (the finite-group ordinary Tate `δ` at layer
`U₀`, identified with `H¹(G, S.X₁) = tateProfinite S.X₁ 1`).

Restricted to the `p`-Sylow of the (profinite) source it is packaged as an
`AddMonoidHom`

    tateProfiniteSeamZeroDelta :
      ↥(abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)) →+ ↥(tateProfinite S.X₁ 1) .

## `p`-Sylow image vanishing

Since `tateProfiniteSeamZeroDelta` is an `AddMonoidHom`, its `p`-Sylow image lands
in the `p`-Sylow of the target `Ĥ¹(G, S.X₁)` (`map_mem_abelianProfinitePSylow`).
Downstream (`dual-5-1-2-2-2-2-3-2`) this is combined with `S.X₁` being the
prime-to-`p` torsion corner, where the `p`-Sylow of `Ĥ¹` is `⊥`; for the
general-`S` deliverable we only expose the landing fact and leave the `= ⊥` to the
caller.
-- blueprint.tex dual:abstract (ii) Step 3 (degree-0 seam connecting map, integral)
-- blueprint.tex profinite-cohom:tate-les (seam i = 0)
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace ContinuousCohomology

open ClassFieldTheory TateCohomology

section SeamZeroDelta

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **The integral degree-`0` seam connecting morphism** `δ⁰`
(`profinite-cohom:tate-les`, seam `i = 0`, `⊗ℤ_p`-free). Built like
`tateProfiniteδPSeam` but without the final `⊗ℤ_p`: project the degree-`0`
profinite Tate group onto the fixed trivializing layer `G/U₀`
(`tateProfiniteπ S.X₃ 0 le_rfl U₀`), then apply the fixed-layer boundary
`tateProfiniteδPSeamFixedLayer` (finite-group Tate `δ` at `U₀`, identified with
`H¹(G, S.X₁) = tateProfinite S.X₁ 1`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (degree-0 seam connecting map, integral)
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, integral)
-- `@[implicit_reducible]`: a transparent wrapper — the composite of the known maps
-- `tateProfiniteπ … U₀ ≫ tateProfiniteδPSeamFixedLayer …`.
@[implicit_reducible]
noncomputable def tateProfiniteSeamZeroDeltaHom (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) :
    tateProfinite S.X₃ 0 ⟶ tateProfinite S.X₁ 1 :=
  tateProfiniteπ (A := S.X₃) 0 (le_refl (0 : ℤ)) U₀
    ≫ tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃

/-- **The integral degree-`0` seam map `δ⁰` on the profinite `p`-Sylow**, as an
`AddMonoidHom`

    ↥(abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)) →+ ↥(tateProfinite S.X₁ 1) .

The restriction of the underlying additive map of `tateProfiniteSeamZeroDeltaHom`
to the prime-to-`p`-divisible subgroup of the (profinite) source. This is the
concrete `AddMonoidHom` the seam-exactness assembly `dual-5-1-2-2-2-2-3-1-3`
transports across the `p`-adic bridge. -/
-- blueprint.tex dual:abstract (ii) Step 3 (degree-0 seam connecting map, integral, p-Sylow)
noncomputable def tateProfiniteSeamZeroDelta (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) :
    ↥(abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)) →+ ↥(tateProfinite S.X₁ 1) :=
  (tateProfiniteSeamZeroDeltaHom S hS U₀ h₁ h₂ h₃).hom.toAddMonoidHom.comp
    (abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)).subtype

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem tateProfiniteSeamZeroDelta_apply (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ)
    (y : ↥(abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0))) :
    (tateProfiniteSeamZeroDelta S hS U₀ h₁ h₂ h₃ p y : ↥(tateProfinite S.X₁ 1))
      = (tateProfiniteSeamZeroDeltaHom S hS U₀ h₁ h₂ h₃).hom.toAddMonoidHom (y : _) :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **`p`-Sylow image vanishing (landing fact).** For `y` in the `p`-Sylow of the
degree-`0` profinite Tate group `Ĥ⁰(G, S.X₃)`, the seam value
`tateProfiniteSeamZeroDelta … y` lies in the `p`-Sylow of the target
`Ĥ¹(G, S.X₁) = tateProfinite S.X₁ 1` (functoriality of the `p`-Sylow under an
`AddMonoidHom`, `map_mem_abelianProfinitePSylow`).

Downstream, when `S.X₁` is the prime-to-`p` torsion corner, this `p`-Sylow is
`⊥` (`primeToPTorsion_tate_abelianProfinitePSylow_eq_bot`), forcing `δ⁰ y = 0`;
the `= ⊥` step is left to the caller for the general-`S` statement. -/
-- blueprint.tex dual:abstract (ii) Step 3 (δ⁰ lands in the p-Sylow of Ĥ¹)
theorem tateProfiniteSeamZeroDelta_mem_pSylow (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ)
    (y : ↥(abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0))) :
    (tateProfiniteSeamZeroDelta S hS U₀ h₁ h₂ h₃ p y : ↥(tateProfinite S.X₁ 1))
      ∈ abelianProfinitePSylow p ↥(tateProfinite S.X₁ 1) := by
  rw [tateProfiniteSeamZeroDelta_apply]
  exact map_mem_abelianProfinitePSylow
    (tateProfiniteSeamZeroDeltaHom S hS U₀ h₁ h₂ h₃).hom.toAddMonoidHom p y.property

end SeamZeroDelta

end ContinuousCohomology
