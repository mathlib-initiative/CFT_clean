/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESConnectingPosGen


/-!
# Positive-range exactness at `Θⁿ(G,A'')` of the level-compact Tate LES (`n ≥ 1`)

This module proves the positive-range half of the **δ-dependent** deliverable
(b2⁺) of the unbounded two-sided level-compact Tate LES, blueprint
`\label{cf:tate-les-lc}`(ii): for a short exact sequence
`0 → A' →ⁱ A →ʲ A''` of level-compact `G`-modules and every degree `n ≥ 1`, the
node at the quotient term

```
Θⁿ(G,A) →ʲ Θⁿ(G,A'') →ᵟ Θⁿ⁺¹(G,A')
```

is exact, where `δ = tateδPosGen` is the positive-range connecting map of
`TateLESConnectingPosGen.lean`.

## Route (transport of the finiteness-free continuous-cochain LES)

For `n ≥ 1` the profinite Tate object is the *continuous* cohomology of the
discrete module, and `tateδPosGen` is *by definition* the continuous-cochain
connecting map `ContinuousCohomology.δ` conjugated by the endpoint bridges
`tateProfiniteForgottenContIso`.  Its exactness at the quotient node is then the
finiteness-free continuous-cochain LES exactness
`ContinuousCohomology.mapShortComplex₃_exact`
(`ContinuousDimensionShiftLES.lean`, blueprint `foundations:les`), which needs
only `ShortExact` and `IsDiscrete` of the middle term — **no finiteness** — and
transports across the endpoint bridges via `ShortComplex.exact_of_iso`.  This
mirrors the middle-node transport `tateProfiniteLES_exact₂_pos_general`
(`TatePositiveExact.lean`) used for the b1⁺ deliverable, but at the quotient node
where the second map is the connecting `δ`.

The discreteness data is supplied for free by the blueprint definition of a
level-compact module (`cf:level-compact`, accessor `IsLevelCompact.isDiscrete`),
so no separate `IsDiscrete` hypothesis is needed.

-- blueprint.tex cf:tate-les-lc (Prop. (ii), b2⁺: exactness at Θⁿ(G,A''), n ≥ 1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

variable {A' A A'' : Rep k G} (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
  (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
  (hSE : (ShortComplex.mk i j hij).ShortExact)

include hA' hA hA'' hSE in
/-- **Level-compact Tate LES, exactness at `Θⁿ(G,A'')` for `n ≥ 1`** (blueprint
`\label{cf:tate-les-lc}`(ii), the positive-range half of the δ-dependent node
b2⁺).

For a short exact sequence `0 → A' →ⁱ A →ʲ A''` of level-compact (hence discrete,
`cf:level-compact`) `G`-modules and every `n ≥ 1`, the three-term sequence
`Θⁿ(G,A) →ʲ Θⁿ(G,A'') →ᵟ Θⁿ⁺¹(G,A')` (with `δ = tateδPosGen`) is exact at the
quotient node `Θⁿ(G,A'')`.

Proved by transporting the finiteness-free continuous-cochain quotient-node
exactness `mapShortComplex₃_exact` (which needs only `ShortExact` +
`IsDiscrete A`) across the endpoint bridges `tateProfiniteForgottenContIso`.
`tateδPosGen` is definitionally `bridge_{A''} ≫ δ ≫ bridge_{A'}⁻¹`, so the two
bridge squares are the coefficient naturality of the bridge and the inverse
cancellation `bridge⁻¹ ≫ bridge = id`. -/
-- blueprint.tex cf:tate-les-lc (Prop. (ii), b2⁺): exactness at Θⁿ(A''), n ≥ 1
theorem tateLES_exact_at_A''_pos (n : ℤ) (hn : 1 ≤ n) :
    (ShortComplex.mk (tateLESMapj A A'' j n)
        (tateδPosGen i j hij hA' hA hA'' hSE n hn)
        (tateLESMapj_comp_tateδPosGen i j hij hA' hA hA'' hSE n hn)).Exact := by
  -- The continuous-cochain quotient-node exactness `Hⁿ(A) → Hⁿ(A'') → Hⁿ⁺¹(A')`,
  -- no finiteness hypothesis.
  have hsrc := mapShortComplex₃_exact hSE hA.isDiscrete
    (show n.toNat + 1 = (n + 1).toNat by omega)
  -- Endpoint bridges Θⁿ(·) ≅ Hⁿ(·).
  set e₁ := tateProfiniteForgottenContIso A hA.isDiscrete n hn with he₁
  set e₂ := tateProfiniteForgottenContIso A'' hA''.isDiscrete n hn with he₂
  set e₃ := tateProfiniteForgottenContIso A' hA'.isDiscrete (n + 1) (by omega) with he₃
  refine ShortComplex.exact_of_iso
    (ShortComplex.isoMk e₁ e₂ e₃ ?_ ?_).symm hsrc
  · -- coefficient naturality of the bridge at the map `j`
    exact (tateProfiniteForgottenContIso_naturality A A'' hA.isDiscrete hA''.isDiscrete j n hn).symm
  · -- `bridge_{A''} ≫ δ = (bridge_{A''} ≫ δ ≫ bridge_{A'}⁻¹) ≫ bridge_{A'}`.
    -- `tateδPosGen` unfolds to `e₂.hom ≫ δ ≫ e₃.inv` (the `set` isos are exactly the
    -- endpoint bridges in its body). We prove the square as a standalone morphism
    -- equality `hsq` (a clean, non-`ShortComplex` goal) and discharge the bullet with
    -- `exact hsq.symm`; rewriting directly on the `isoMk` bullet goal triggers a
    -- `motive is not type correct` failure because that goal's type still mentions the
    -- target `ShortComplex`.
    have hsq : tateδPosGen i j hij hA' hA hA'' hSE n hn ≫ e₃.hom
        = e₂.hom ≫ ContinuousCohomology.δ hSE hA.isDiscrete n.toNat (n + 1).toNat
            (by omega) := by
      rw [tateδPosGen, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hsq.symm
end ClassFieldTheory
