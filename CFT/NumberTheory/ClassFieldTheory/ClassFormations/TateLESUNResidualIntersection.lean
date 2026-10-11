/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNorms

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeLayer

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeTargetProjection


/-!
# The residual-norm denominator intersection `⋂_V N_{G/V}A'(V) = N_G A'`

Task `class-formations-6-2-2-2-2-2-1-3-3-2` (deliverable 2 — the LEFT / residual
term identification crux of the TRUE degree-`0` UN-norm-quotient ↔ layerTateZero
J-limit iso).

The degree-`0` UN-norm-quotient per-layer model has LEFT / leading residual
object `A'^G / N_{G/V}A'(V) = A'^G / range (unResidualNorm … V)`
(`unResidualTateZero`, `TateLESUNNormQuotZeroInput.lean`), numerator the full
`G`-invariants `A'^G` and denominator the residual-norm image `N_{G/V}A'(V)
= range (unResidualNorm A' A A'' i j hij hexact hmono V)`.  Its `J`-limit is
`A'^G / (⋂_V range (unResidualNorm … V))`.  For the identification with
`tateZeroLimitSub A' = A'^G / N_G A'` we need the **intersection of the residual
denominators to equal the universal norms**:

    `⋂_V range (unResidualNorm A' A A'' i j hij hexact hmono V)
       = N_G A' = ⋂_V N_{G/V}(A')^V`   (inside `A'^G`).

This is the LEFT-term analogue of the middle/right crux
`iInf_unLayerNorm_range_eq_universalNorms_comap`
(`TateLESUNNormQuotIntersection.lean`), and is the content of `cf:flexibility`
for the `A'(V)` family.  Both directions are available already:

* `⊆` (residual denominators shrink into the single-layer norm images):
  a residual norm `N_{G/V}(x)` for `x ∈ A'(V)` is `N_{G/V}(x')` for the unique
  `i`-preimage `x' ∈ (A')^V`, hence `range (unResidualNorm … V)
  ⊆ N_{G/V}(A')^V = normImage A' V`, so the intersection lands in
  `⋂_V normImage A' V = universalNorms A'`.
* `⊇` (universal norms are residual norms at every layer): this is
  `universalNorms_comap_le_unResidualNorm_range`
  (`TateLESBoundaryZeroSnakeTargetProjection.lean`), the residual König
  compact-fibre lift, and needs level-compactness (`IsLevelCompact A'`).

-- blueprint.tex cf:tate-les-lc(i) (`N_G A' = ⋂_V N_{G/V}A'(V) = ⋂_V N_{G/V}(A')^V`)
-- blueprint.tex cf:flexibility (residual König lift for the `A'(V)` family)
-/

@[expose] public section

open CategoryTheory Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **The residual-norm denominator lands in the single-layer norm image** (`⊆`
direction).  The residual norm leg `unResidualNorm … V` sends `x ∈ A'(V)` to
`N_{G/V}(x')` for the unique `i`-preimage `x' ∈ (A')^V`
(`unResidualNorm_coe`), which is a value of the finite-layer norm `layerNorm A' V`
on an element of `(A')^V`; hence its range is contained in the single-layer norm
image `N_{G/V}(A')^V = normImage A' V` (pulled back into `A'^G` along the
subtype).  LEFT-term analogue of `unLayerNorm_range_le_normImage_comap`. -/
-- blueprint.tex cf:tate-les-lc(i) (`N_{G/V}A'(V) ⊆ N_{G/V}(A')^V`)
theorem unResidualNorm_range_le_normImage_comap (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (V : OpenNormalSubgroup G) :
    LinearMap.range (unResidualNorm A' A A'' i j hij hexact hmono V)
      ≤ (normImage A' V).comap (invariants A'.ρ).subtype := by
  rintro _ ⟨x, rfl⟩
  rw [Submodule.mem_comap, Submodule.subtype_apply]
  rw [normImage, Submodule.mem_map]
  refine ⟨layerNorm A' V (unResidualPreimageFixed A' A A'' i j hexact hmono V x),
    LinearMap.mem_range_self _ _, ?_⟩
  rw [unResidualNorm_coe]
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **The residual-norm denominator intersection equals the universal norms**
(`cf:flexibility` for the `A'(V)` family).  Inside the full `G`-invariants
`A'^G = invariants A'.ρ`,

    `⋂_V range (unResidualNorm A' A A'' i j hij hexact hmono V) = N_G A'`

where the right side is `(universalNorms A').comap (invariants A'.ρ).subtype`,
the universal norms `N_G A' = ⋂_V N_{G/V}(A')^V` viewed inside `A'^G`.  The two
intersections agree: `⊆` is `unResidualNorm_range_le_normImage_comap`, and `⊇` is
the residual König lift `universalNorms_comap_le_unResidualNorm_range` (needs
level-compactness).  This is the LEFT-term identification enabling the residual /
leading term iso `unResidualQuotZeroTermIso`. -/
-- blueprint.tex cf:tate-les-lc(i) (`⋂_V N_{G/V}A'(V) = N_G A' = ⋂_V N_{G/V}(A')^V`)
-- blueprint.tex cf:flexibility (residual limit comparison, `A'(V)` family)
theorem iInf_unResidualNorm_range_eq_universalNorms_comap (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A') :
    ⨅ V : OpenNormalSubgroup G,
        LinearMap.range (unResidualNorm A' A A'' i j hij hexact hmono V)
      = (universalNorms A').comap (invariants A'.ρ).subtype := by
  apply le_antisymm
  · -- `⊆`: `⨅ range ≤ ⨅ (normImage.comap) = (⨅ normImage).comap = N_G A' ∩ (A')^G`.
    have h₁ : ⨅ V : OpenNormalSubgroup G,
          LinearMap.range (unResidualNorm A' A A'' i j hij hexact hmono V)
        ≤ ⨅ V : OpenNormalSubgroup G, (normImage A' V).comap (invariants A'.ρ).subtype :=
      iInf_mono fun V => unResidualNorm_range_le_normImage_comap A' A A'' i j hij hexact hmono V
    rw [← Submodule.comap_iInf] at h₁
    simpa only [universalNorms] using h₁
  · -- `⊇`: universal norms are residual norms at every layer (residual König lift).
    refine le_iInf fun V => ?_
    exact universalNorms_comap_le_unResidualNorm_range A' A A'' i j hij hexact hmono hA' V

end ClassFieldTheory
