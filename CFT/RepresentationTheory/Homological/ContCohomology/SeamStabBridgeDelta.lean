/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.SeamStabBridge

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteSeamZeroDeltaLayerIndep


/-!
# The finite-regime δSeam-transport square through the stabilisation carrier
(`dual-5-3-1-1-2-2-1-1-1-2-2-2-2`)

This module proves the **δSeam-transport square** (the genuinely-new glue content
of the parent `dual-5-3-1-1-2-2-1-1-1-2-2-2`): through the finite-Sylow
stabilisation transport carrier `tateProfiniteZeroPSylow_stab_bridge`
(`CFT/ProfiniteCohomology/SeamStabBridge.lean`), instantiated at the *deeper*
stabilised layer `L`, the integral `p`-Sylow degree-`0` seam boundary
`tateProfiniteSeamZeroDelta` corresponds to the finite-layer Tate boundary at `L`
(`tateProfiniteδPSeamFixedLayer`, the finite-group ordinary Tate `δ` at layer `L`
identified into the colimit `Ĥ¹(G, S.X₁) = tateProfinite S.X₁ 1`).

## The square

For `y` in the `p`-Sylow of `Ĥ⁰(G, S.X₃)`, applying the finite-layer boundary at
`L` to the carrier value (transported back through the per-layer iso
`tateProfiniteLayerZeroIso S.X₃ L`) recovers exactly the integral seam value:

    tateProfiniteδPSeamFixedLayer S hS L (h₁.mono hL) (h₂.mono hL) (h₃.mono hL)
        ((tateProfiniteLayerZeroIso S.X₃ L).inv
          ↑(tateProfiniteZeroPSylow_stab_bridge S.X₃ hd₃ p L hL' y))
      = tateProfiniteSeamZeroDelta S hS U₀ h₁ h₂ h₃ p y .

Both sides live in the colimit `tateProfinite S.X₁ 1` (the target of
`tateProfiniteSeamZeroDelta`), so the square is stated *without* asserting any
`L`-layer-group injectivity (which inflation does not enjoy in general).

## Route (the KEY LEVER)

* The **source side** is *evaluation*, not a deep third iso: the stabilisation
  `AddEquiv` `invLimPrimaryStabEquiv` is `AddEquiv.ofBijective (evalPrimaryHom …)`
  `= (g ↦ g L)`, so the underlying value of the carrier at `L` is *definitionally*
  the `L`-component of the invLim image of `y`, which
  `tateProfiniteπ_layerZeroIso_hom_apply` identifies with
  `layerZeroIso.hom (π_L y)`.  Hence transporting the carrier value back through
  `(tateProfiniteLayerZeroIso S.X₃ L).inv` recovers precisely
  `tateProfiniteπ S.X₃ 0 le_rfl L y`.
* The **target side** collapses through the fixed-`L`-layer factorization
  `tateProfiniteSeamZeroDeltaHom = tateProfiniteπ … L ≫ tateProfiniteδPSeamFixedLayer`
  (`TateProfiniteSeamZeroDelta.lean`); the **seam layer-independence**
  `tateProfiniteSeamZeroDeltaHom_layer_indep`
  (`TateProfiniteSeamZeroDeltaLayerIndep.lean`, `L ≤ U₀`) then moves the boundary
  from the deeper layer `L` back to `U₀`, matching
  `tateProfiniteSeamZeroDelta S hS U₀ …`.

The **downstream-usable corollary** (implication form, mirroring
`tateProfiniteSeamZeroDelta_bridge_eq_zero`) is derived from the square:
`δ⁰ y = 0` ⟹ the finite-layer boundary value on the carrier vanishes.

-- blueprint.tex profinite-cohom:tate-les (seam i = 0, finite-regime δSeam-square)
-- blueprint.tex dual:abstract (ii) Step 3 (degree-0 seam, finite-Sylow bridge compat)
-/

@[expose] public section

open CategoryTheory

namespace ContinuousCohomology

open ClassFieldTheory TateCohomology

section SeamStabBridgeDelta

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Source-side identification of the finite-Sylow carrier at layer `L`.**  The
underlying value in `S.X₃^G / B_L` of the stabilisation transport carrier
`tateProfiniteZeroPSylow_stab_bridge S.X₃ hd₃ p L hL' y` equals
`layerZeroIso.hom (π_L y)` — i.e. transported back through the per-layer iso it is
exactly the limit projection `tateProfiniteπ S.X₃ 0 le_rfl L y`.

This is *definitional* on the carrier side (the stabilisation `AddEquiv` is
evaluation `g ↦ g L`, and the two forward equivs `abelianProfinitePSylow_congr` /
`invLimPSylow_addEquiv_invLimPrimary` are componentwise identities), matched to
`tateProfiniteπ_layerZeroIso_hom_apply` on the projection side. -/
-- blueprint.tex profinite-cohom:topology (ii) (source-side evaluation identity of the stab carrier)
theorem tateProfiniteZeroPSylow_stab_bridge_layerZeroIso_inv
    (S : ShortComplex (Rep ℤ G)) [Module.Finite ℤ S.X₃] (hd₃ : IsDiscrete S.X₃)
    (p : ℕ) [Fact p.Prime] (L : OpenNormalSubgroup G)
    (hL' : ∀ V : OpenNormalSubgroup G, (V : Subgroup G) ≤ (L : Subgroup G) →
      ¬ p ∣ (V : Subgroup G).relIndex (L : Subgroup G))
    (y : ↥(ClassFieldTheory.abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0))) :
    (tateProfiniteLayerZeroIso S.X₃ L).inv
        (↑(tateProfiniteZeroPSylow_stab_bridge S.X₃ hd₃ p L hL' y)
          : (↥((Rep.invariantsFunctor ℤ G).obj S.X₃) ⧸ normFiltration S.X₃ L))
      = (tateProfiniteπ (A := S.X₃) 0 (le_refl (0 : ℤ)) L)
          (y : ↥(tateProfinite S.X₃ 0)) := by
  -- The carrier value in `S.X₃^G / B_L` is definitionally the `L`-component of the
  -- invLim image of `y`, i.e. `invLimEval S.X₃ L (tateProfinite_zero_addEquiv_invLim S.X₃ y)`.
  have hval : (↑(tateProfiniteZeroPSylow_stab_bridge S.X₃ hd₃ p L hL' y)
        : (↥((Rep.invariantsFunctor ℤ G).obj S.X₃) ⧸ normFiltration S.X₃ L))
      = (tateProfinite_zero_addEquiv_invLim S.X₃ (y : _)).val L := rfl
  rw [hval, ← invLimEval_apply, ← tateProfiniteπ_layerZeroIso_hom_apply,
    (tateProfiniteLayerZeroIso S.X₃ L).hom_inv_id_apply]

omit [TotallyDisconnectedSpace G] in
/-- **The finite-regime δSeam-transport square** (`profinite-cohom:tate-les`,
seam `i = 0`, finite pro-`p`-Sylow regime).  Through the stabilisation transport
carrier `tateProfiniteZeroPSylow_stab_bridge` at the *deeper* stabilised layer `L`
(`L ≤ U₀`, `L` itself stabilising), the integral `p`-Sylow degree-`0` seam
boundary `tateProfiniteSeamZeroDelta S hS U₀ …` corresponds to the finite-layer
Tate boundary at `L` — the finite-group ordinary Tate `δ` at layer `L` identified
into the colimit `Ĥ¹(G, S.X₁) = tateProfinite S.X₁ 1`
(`tateProfiniteδPSeamFixedLayer`).

Finite-Sylow analogue of `tateProfiniteSeamZeroDelta_bridge_square`
(`TateProfiniteSeamZeroDeltaBridgeCompat.lean`), with the stabilisation carrier
replacing the `p`-adic bridge and the finite-layer boundary at `L` replacing the
`⊗ ℤ_p` seam map.  Assembled from the source-side evaluation identity
`tateProfiniteZeroPSylow_stab_bridge_layerZeroIso_inv`, the fixed-`L`-layer
factorization of `tateProfiniteSeamZeroDeltaHom`, and the seam layer-independence
`tateProfiniteSeamZeroDeltaHom_layer_indep` (`L ≤ U₀`). -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, finite-regime δSeam-square)
-- blueprint.tex dual:abstract (ii) Step 3 (degree-0 seam, finite-Sylow bridge compat)
theorem tateProfiniteSeamZeroDelta_stab_bridge_square
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    [Module.Finite ℤ S.X₃] (hd₃ : IsDiscrete S.X₃) (p : ℕ) [Fact p.Prime]
    (L : OpenNormalSubgroup G) (hL : (L : Subgroup G) ≤ (U₀ : Subgroup G))
    (hL' : ∀ V : OpenNormalSubgroup G, (V : Subgroup G) ≤ (L : Subgroup G) →
      ¬ p ∣ (V : Subgroup G).relIndex (L : Subgroup G))
    (y : ↥(ClassFieldTheory.abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0))) :
    (tateProfiniteδPSeamFixedLayer S hS L (h₁.mono hL) (h₂.mono hL) (h₃.mono hL))
        ((tateProfiniteLayerZeroIso S.X₃ L).inv
          (↑(tateProfiniteZeroPSylow_stab_bridge S.X₃ hd₃ p L hL' y)
            : (↥((Rep.invariantsFunctor ℤ G).obj S.X₃) ⧸ normFiltration S.X₃ L)))
      = (tateProfiniteSeamZeroDelta S hS U₀ h₁ h₂ h₃ p y
          : ↥(tateProfinite S.X₁ 1)) := by
  -- Source side: the carrier back-transported through the per-layer iso is `π_L y`.
  rw [tateProfiniteZeroPSylow_stab_bridge_layerZeroIso_inv S hd₃ p L hL' y]
  -- Reassemble `π_L ≫ δfixed_L = tateProfiniteSeamZeroDeltaHom S hS L …`.
  have hfix : (tateProfiniteδPSeamFixedLayer S hS L (h₁.mono hL) (h₂.mono hL) (h₃.mono hL))
        ((tateProfiniteπ (A := S.X₃) 0 (le_refl (0 : ℤ)) L) (y : ↥(tateProfinite S.X₃ 0)))
      = (tateProfiniteSeamZeroDeltaHom S hS L (h₁.mono hL) (h₂.mono hL) (h₃.mono hL)).hom
          (y : ↥(tateProfinite S.X₃ 0)) := by
    rw [tateProfiniteSeamZeroDeltaHom]
    rfl
  rw [hfix]
  -- Layer-independence moves the boundary from `L` back to `U₀`.
  rw [← tateProfiniteSeamZeroDeltaHom_layer_indep S hS U₀ h₁ h₂ h₃ L hL]
  -- Conclude by the definition of the `p`-Sylow seam map on `y`.
  rw [tateProfiniteSeamZeroDelta_apply]
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Downstream-usable corollary (implication form).**  If the integral degree-`0`
seam value `tateProfiniteSeamZeroDelta … y` vanishes, then the finite-layer
`p`-primary boundary value at the stabilised layer `L` on the carrier value
vanishes.

Immediate from the square `tateProfiniteSeamZeroDelta_stab_bridge_square`.
Mirror of `tateProfiniteSeamZeroDelta_bridge_eq_zero`
(`TateProfiniteSeamZeroDeltaBridgeCompat.lean`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (degree-0 seam, finite-Sylow bridge compat, ⇒ form)
theorem tateProfiniteSeamZeroDelta_stab_bridge_eq_zero
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    [Module.Finite ℤ S.X₃] (hd₃ : IsDiscrete S.X₃) (p : ℕ) [Fact p.Prime]
    (L : OpenNormalSubgroup G) (hL : (L : Subgroup G) ≤ (U₀ : Subgroup G))
    (hL' : ∀ V : OpenNormalSubgroup G, (V : Subgroup G) ≤ (L : Subgroup G) →
      ¬ p ∣ (V : Subgroup G).relIndex (L : Subgroup G))
    (y : ↥(ClassFieldTheory.abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)))
    (hy : tateProfiniteSeamZeroDelta S hS U₀ h₁ h₂ h₃ p y = 0) :
    (tateProfiniteδPSeamFixedLayer S hS L (h₁.mono hL) (h₂.mono hL) (h₃.mono hL))
        ((tateProfiniteLayerZeroIso S.X₃ L).inv
          (↑(tateProfiniteZeroPSylow_stab_bridge S.X₃ hd₃ p L hL' y)
            : (↥((Rep.invariantsFunctor ℤ G).obj S.X₃) ⧸ normFiltration S.X₃ L)))
      = 0 := by
  rw [tateProfiniteSeamZeroDelta_stab_bridge_square S hS U₀ h₁ h₂ h₃ hd₃ p L hL hL' y]
  exact hy

end SeamStabBridgeDelta

end ContinuousCohomology
