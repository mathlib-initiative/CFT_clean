/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnBoundaryCone


/-!
# Part 9: composite-zero facts for the finite-layer Tate LES boundary legs (`\UN`)

Task `class-formations-6-1-2-2`.  This module is the blueprint-faithful,
`\UN`-based (universal-norm) replacement for the deleted
`CFT/ClassFormations/SurjectivityColumnCompositeZero.lean` (removed by commit
`7ec926417`, which retired the whole-group `normImage` column and the
mathematically-FALSE `univNormSourceIso`).  For the *faithful* finite-layer
surjectivity short exact sequence

  `0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0`   (`unSurjColumn`,
  `UNSurjectivityColumn.lean`)

and its finite-group Tate connecting homomorphism
`unSurjColumnδ A A'' j U h n = tateδ (unSurjColumn_shortExact …) n`
(`UNSurjectivityColumnBoundary.lean`), we record the two **composite-zero halves**
of the finite-layer Tate long exact sequence at the connecting map:

* `g ≫ δ = 0` — the finite-layer map `N_U(j)` (the surjection `X₂ → X₃` of the
  SES) followed by the connecting map is zero (`TateCohomology.map_δ`), and
* `δ ≫ f = 0` — the connecting map followed by the inclusion `X₁ → X₂` of the SES
  is zero (`TateCohomology.δ_map`).

These are the finite-layer composite-zero facts that the composite-zero glue of
`class-formations-6-1` (`tateLESMapj ≫ tateδLES = 0`,
`tateδLES ≫ tateLESMapι = 0`, `TateLESStatement.lean`) reduces to layer-by-layer
in the negative range (`n ≤ -2`, the branch of `tateδLES` built on
`unSurjColumnδCone`, whose legs are `unSurjColumnδFlex'`, `TateLESBoundary.lean`).
We prove them for the base `unSurjColumnδ` and, by iso-cancellation, for the
retyped transported cone leg `unSurjColumnδFlex'`
(`UNSurjectivityColumnBoundaryCone.lean`).

## Degree-`0` (`n = -1`) branch: not needed here

The deleted `normImage` file also carried degree-`0` composite-zero variants over
`surjColumnδFlexZero`, feeding the `n = -1` branch of `tateδLES`.  In the current
route the `n = -1` branch of `tateδLES` is **`tateδZero`** — the snake
`δ⁻¹` (`tateδZeroSnake`, `TateLESBoundaryZeroSnake.lean`), *not* a finite-layer
`unSurjColumnδFlexZero` cone.  So the finite-layer degree-`0` composite-zero over
`unSurjColumnδFlexZero` is **not** the ingredient `class-formations-6-1` consumes
at `n = -1`; the `n = -1` composite-zero will follow from snake naturality in the
consumer, and this module deliberately does not re-provide the degree-`0`
finite-layer variants (sub-item 3 of the task dropped for that reason).

## Reuse

`unSurjColumn`, `unSurjColumn_shortExact` (`UNSurjectivityColumn.lean`);
`unSurjColumnδ` (`UNSurjectivityColumnBoundary.lean`); `unSurjColumnδFlex`
(`UNSurjectivityColumnBoundaryFlex.lean`); `unSurjColumnResidualLayerIso`
(`UNSurjectivityColumnLayerIso.lean`); `unSurjColumnδFlex'`
(`UNSurjectivityColumnBoundaryCone.lean`); `TateCohomology.map_δ` / `δ_map`
(via `TateCohomology.δ`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-! ## Base composite-zero facts for `unSurjColumnδ` -/

/-- **`N_U(j) ≫ δ = 0` (base finite-layer leg, `\UN`).**  The finite-layer
surjection `(unSurjColumn A A'' j U).g = N_U(j)` followed by the finite-layer Tate
connecting map `unSurjColumnδ` is zero.  Wrapper over `TateCohomology.map_δ` for
the faithful short exact sequence `unSurjColumn_shortExact`. -/
-- blueprint.tex cf:tate-les-lc(i) (finite-layer composite-zero: `N_U(j) ≫ δ = 0`)
theorem unSurjColumn_gmap_comp_unSurjColumnδ (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) (h : UNNormImageSurjAt A A'' j U) (n : ℤ) :
    (tateCohomologyFunctor n).map (unSurjColumn A A'' j U).g
        ≫ unSurjColumnδ A A'' j U h n = 0 :=
  TateCohomology.map_δ (unSurjColumn_shortExact A A'' j U h) n

/-- **`δ ≫ (X₁ → X₂) = 0` (base finite-layer leg, `\UN`).**  The finite-layer Tate
connecting map `unSurjColumnδ` followed by the SES inclusion
`(unSurjColumn A A'' j U).f = A'(U) ↪ \UN_U(A)` is zero.  Wrapper over
`TateCohomology.δ_map` for `unSurjColumn_shortExact`. -/
-- blueprint.tex cf:tate-les-lc(i) (finite-layer composite-zero: `δ ≫ (X₁→X₂) = 0`)
theorem unSurjColumnδ_comp_fmap (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) (h : UNNormImageSurjAt A A'' j U) (n : ℤ) :
    unSurjColumnδ A A'' j U h n
        ≫ (tateCohomologyFunctor (n + 1)).map (unSurjColumn A A'' j U).f = 0 :=
  TateCohomology.δ_map (unSurjColumn_shortExact A A'' j U h) n

/-! ## Transported composite-zero facts for the retyped cone leg `unSurjColumnδFlex'`

`unSurjColumnδFlex'` is (definitionally) `unSurjColumnδFlex`, which is
`unSurjColumnδ` post-composed with the target layer iso
`unSurjColumnResidualLayerIso` (the source layer iso is `Iso.refl`, see
`UNSurjectivityColumnBoundaryFlex.lean`).  The two composite-zero halves transport
by iso-cancellation.  Because the target iso is an isomorphism, post/pre-composing
with it does not affect the vanishing. -/

/-- **`N_U(j) ≫ δFlex' = 0` (retyped cone leg, `\UN`).**  Feeds Goal 1 of
`class-formations-6-1` (`tateLESMapj ≫ tateδLES = 0`) in the negative range.  The
finite-layer surjection `N_U(j) = (unSurjColumn A A'' j U).g`, followed by the
retyped transported boundary leg `unSurjColumnδFlex'`, is zero.  This is
exactness of the finite-layer Tate LES of `unSurjColumn` at `X₃`, composed with
the target layer iso `unSurjColumnResidualLayerIso.hom` (an iso, so it does not
affect the vanishing). -/
-- blueprint.tex cf:tate-les-lc(i) (transported finite-layer composite-zero, j side)
theorem unSurjColumnδFlex'_gmap_comp (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (h : UNNormImageSurjAt A A'' j U) (n : ℤ) :
    (tateCohomologyFunctor n).map (unSurjColumn A A'' j U).g
        ≫ unSurjColumnδFlex' A' A A'' i j hij hexact hmono U h n = 0 := by
  -- `unSurjColumnδFlex'` is (defeq) `unSurjColumnδ ≫ layerIso.hom`; expose it.
  change (tateCohomologyFunctor n).map (unSurjColumn A A'' j U).g
      ≫ (unSurjColumnδ A A'' j U h n
        ≫ (unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U (n + 1)).hom) = 0
  have hbase := unSurjColumn_gmap_comp_unSurjColumnδ A A'' j U h n
  rw [← Category.assoc, hbase, zero_comp]

/-- **`δFlex' ≫ (X₁ → X₂) = 0` (retyped cone leg, `\UN`).**  Feeds Goal 2 of
`class-formations-6-1` (`tateδLES ≫ tateLESMapι = 0`) in the negative range.  The
retyped transported boundary leg `unSurjColumnδFlex'`, followed by the SES
inclusion `X₁ → X₂ = A'(U) ↪ \UN_U(A)` pulled back into the faithful residual
flexibility coordinates through `unSurjColumnResidualLayerIso.inv`, is zero.  This
is exactness of the finite-layer Tate LES of `unSurjColumn` at `X₁`, transported
through `unSurjColumnResidualLayerIso`. -/
-- blueprint.tex cf:tate-les-lc(i) (transported finite-layer composite-zero, i side)
theorem unSurjColumnδFlex'_comp_fmap (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (h : UNNormImageSurjAt A A'' j U) (n : ℤ) :
    unSurjColumnδFlex' A' A A'' i j hij hexact hmono U h n
        ≫ ((unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U (n + 1)).inv
          ≫ (tateCohomologyFunctor (n + 1)).map
              (unSurjColumn A A'' j U).f) = 0 := by
  -- `unSurjColumnδFlex'` is (defeq) `unSurjColumnδ ≫ layerIso.hom`; expose it, then the
  -- `layerIso.hom ≫ layerIso.inv` cancels and the base `δ ≫ f = 0` finishes.
  change (unSurjColumnδ A A'' j U h n
        ≫ (unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U (n + 1)).hom)
      ≫ ((unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U (n + 1)).inv
          ≫ (tateCohomologyFunctor (n + 1)).map
              (unSurjColumn A A'' j U).f) = 0
  have hbase := unSurjColumnδ_comp_fmap A A'' j U h n
  rw [Category.assoc, Iso.hom_inv_id_assoc, hbase]

end ClassFieldTheory
