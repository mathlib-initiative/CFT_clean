/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNorms

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeLayer

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteZeroLayerProjection


/-!
# The UN-norm denominator intersection `⋂_V N_{G/V}\UN_V(A) = N_G A`

Task `class-formations-6-2-2-2-2-2-1-3-3` (the middle-term identification crux
of the TRUE degree-`0` UN-norm-quotient ↔ layerTateZero J-limit iso).

The degree-`0` UN-norm-quotient per-layer model
(`TateLESUNNormQuotZeroInput.lean`) has middle object
`A^G / range (unLayerNorm A V)`, i.e. numerator the full `G`-invariants `A^G`
and denominator the norm-of-universal-norms `N_{G/V}\UN_V(A) = range (unLayerNorm A V)`.
Its J-limit is `A^G / (⋂_V range (unLayerNorm A V))`.  For the identification
with the `layerTateZero` limit `A^G / N_G A` we need the **intersection of the
UN-norm denominators to equal the universal norms**:

    `⋂_V range (unLayerNorm A V) = N_G A = ⋂_V N_{G/V}A^V`   (inside `A^G`).

This is the content of `cf:universal-norms-lc`: the norm of the universal norms
and the single-layer norm have the *same* infimum over `V`.  Both directions are
available already:

* `⊆` (UN-norm denominators shrink into the single-layer norm images):
  `\UN_V(A) ⊆ A^V`, so `range (unLayerNorm A V) ⊆ N_{G/V}A^V = normImage A V`,
  hence the intersection lands in `⋂_V normImage A V = universalNorms A`.
* `⊇` (universal norms are norms of universal norms at every layer): this is the
  honest-layer flexibility fact `universalNorms_le_unLayerNorm_range`
  (`TateProfiniteZeroLayerProjection.lean`), the König compact-fibre lift, and
  needs level-compactness (`IsLevelCompact A`).

-- blueprint.tex cf:universal-norms-lc (`N_G A = ⋂_V N_{G/V}\UN_V(A) = ⋂_V N_{G/V}A^V`)
-/

@[expose] public section

open Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Rep.{u} k G)

omit [TotallyDisconnectedSpace G] in
/-- **The UN-norm denominator lands in the single-layer norm image** (`⊆`
direction of `cf:universal-norms-lc`).  Since `\UN_V(A) ⊆ A^V`, the norm-of-
universal-norms image `N_{G/V}\UN_V(A) = range (unLayerNorm A V)` is contained
in the single-layer norm image `N_{G/V}A^V = normImage A V` (pulled back into the
invariants `A^G` along the subtype). -/
-- blueprint.tex cf:universal-norms-lc (`N_{G/V}\UN_V(A) ⊆ N_{G/V}A^V`)
theorem unLayerNorm_range_le_normImage_comap (V : OpenNormalSubgroup G) :
    LinearMap.range (unLayerNorm A V)
      ≤ (normImage A V).comap (invariants A.ρ).subtype := by
  rintro _ ⟨y, rfl⟩
  rw [Submodule.mem_comap, Submodule.subtype_apply]
  rw [normImage, Submodule.mem_map]
  refine ⟨layerNorm A V ((layerUniversalNorms A V).subtype y),
    LinearMap.mem_range_self _ _, ?_⟩
  rw [unLayerNorm_coe]
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **The UN-norm denominator intersection equals the universal norms**
(`cf:universal-norms-lc`).  Inside the full `G`-invariants `A^G = invariants A.ρ`,

    `⋂_V range (unLayerNorm A V) = N_G A`

where the right side is `(universalNorms A).comap (invariants A.ρ).subtype`, the
universal norms `N_G A = ⋂_V N_{G/V}A^V` viewed inside `A^G`.  The two
intersections agree: `⊆` is `unLayerNorm_range_le_normImage_comap`, and `⊇` is
the honest-layer flexibility lift `universalNorms_le_unLayerNorm_range` (needs
level-compactness).  This is the middle-term identification enabling the TRUE
degree-`0` UN-norm-quotient ↔ layerTateZero J-limit iso. -/
-- blueprint.tex cf:universal-norms-lc (`⋂_V N_{G/V}\UN_V(A) = N_G A = ⋂_V N_{G/V}A^V`)
theorem iInf_unLayerNorm_range_eq_universalNorms_comap (hlc : IsLevelCompact A) :
    ⨅ V : OpenNormalSubgroup G, LinearMap.range (unLayerNorm A V)
      = (universalNorms A).comap (invariants A.ρ).subtype := by
  apply le_antisymm
  · -- `⊆`: `⨅ range ≤ ⨅ (normImage.comap) = (⨅ normImage).comap = N_G A ∩ A^G`.
    have h₁ : ⨅ V : OpenNormalSubgroup G, LinearMap.range (unLayerNorm A V)
        ≤ ⨅ V : OpenNormalSubgroup G, (normImage A V).comap (invariants A.ρ).subtype :=
      iInf_mono fun V => unLayerNorm_range_le_normImage_comap A V
    rw [← Submodule.comap_iInf] at h₁
    simpa only [universalNorms] using h₁
  · -- `⊇`: universal norms are norms of universal norms at every layer.
    refine le_iInf fun V => ?_
    exact universalNorms_le_unLayerNorm_range A hlc V

end ClassFieldTheory
