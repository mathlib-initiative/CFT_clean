/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateConnecting


/-!
# Part 7: finite-layer p-primary Tate exactness at H¹ over the trivializing subsystem

For a short exact sequence `S : 0 → A' → A → A'' → 0` of discrete `G`-modules with
`U₀` fixing all three modules, this module packages the **finite-layer** input to
the seam (degree `i = 0`) exactness of the `p`-primary profinite Tate long exact
sequence.

For every open normal `V ≤ U₀` the ordinary finite-group Tate long exact sequence
for the fixed-point SES `layerShortExact S hS U₀ h₁ h₂ h₃ V (…)` is exact at the
seam `Ĥ¹(G/V, A'^V)`:

  `Ĥ⁰(G/V, A''^V) --tateδ--> Ĥ¹(G/V, A'^V) --f--> Ĥ¹(G/V, A^V)`

(this is `TateCohomology.exact₁` at degree `0` for each layer; the single
`V = U₀` layer is the already-existing `seamLayerTate_exact₁`). Tensoring with
`ℤ_p` (`ModuleCat.extendScalars (Int.castRingHom ℤ_[p])`, exact by flatness via
`extendScalarsPadic_map_exact`) preserves exactness, giving exactness at
`Ĥ¹(G/V, A'^V)(p)` of

  `Ĥ⁰(G/V, A''^V)(p) --δ_V(p)--> Ĥ¹(G/V, A'^V)(p) --f_V(p)--> Ĥ¹(G/V, A^V)(p)`.

## Main statements

* `ContinuousCohomology.seamLayerTate_exact₁_all` — layerwise (every `V ≤ U₀`)
  ordinary Tate exactness at `Ĥ¹(G/V, A'^V)`; the seam short complex
  `ShortComplex.mk _ _ (TateCohomology.δ_map (layerShortExact … V) 0)` is `.Exact`.
* `ContinuousCohomology.seamLayerShortComplexPadic` — its `⊗ ℤ_p`
  base-change, a `ShortComplex (ModuleCat ℤ_[p])`.
* `ContinuousCohomology.seamLayerTatePadic_exact₁_all` — the base-changed
  layer short complex is `.Exact` (the finite-layer `p`-primary seam input).

These are the layerwise ingredients consumed by the functorial packaging and the
filtered-colimit assembly (`profinite-cohom-16-6-4-3`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep TateCohomology

namespace ContinuousCohomology

section

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Finite-layer ordinary Tate exactness at the seam `Ĥ¹(G/V, A'^V)`, for every
`V ≤ U₀`.**

The ordinary finite-group Tate long exact sequence at `Ĥ¹(G/V, A'^V)` for the
fixed-point SES `layerShortExact S hS U₀ h₁ h₂ h₃ V hV` on `Rep ℤ (G ⧸ V)`:
`Ĥ⁰(G/V, A''^V) --tateδ--> Ĥ¹(G/V, A'^V) --f--> Ĥ¹(G/V, A^V)` is exact.

This is `TateCohomology.exact₁` applied to each layer SES (degree `0`); the
single `V = U₀` layer is `seamLayerTate_exact₁`. It is the layerwise exactness
feeding the seam boundary `tateProfiniteδPSeam` at every trivializing layer. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12)
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, all V ≤ U₀)
theorem seamLayerTate_exact₁_all (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (V : OpenNormalSubgroup G) (hV : V ≤ U₀) :
    (ShortComplex.mk _ _ (TateCohomology.δ_map
      (layerShortExact S hS U₀ h₁ h₂ h₃ V hV) 0)).Exact :=
  TateCohomology.exact₁ (layerShortExact S hS U₀ h₁ h₂ h₃ V hV) 0

/-- **The `⊗ ℤ_p` base-change of the finite-layer seam short complex** at `V ≤ U₀`.

Its terms are the `p`-primary components `Ĥ⁰(G/V, A''^V)(p)`, `Ĥ¹(G/V, A'^V)(p)`,
`Ĥ¹(G/V, A^V)(p)` and its maps are `δ_V(p) = (⊗ ℤ_p)(tateδ …)` and
`f_V(p) = (⊗ ℤ_p)(Ĥ¹(G/V, S.f^V))`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, p-part = layer LES ⊗ ℤ_p)
noncomputable def seamLayerShortComplexPadic (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) [Fact p.Prime]
    (V : OpenNormalSubgroup G) (hV : V ≤ U₀) :
    ShortComplex (ModuleCat.{0} ℤ_[p]) :=
  (ShortComplex.mk _ _ (TateCohomology.δ_map
      (layerShortExact S hS U₀ h₁ h₂ h₃ V hV) 0)).map
    (ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℤ_[p]))

omit [TotallyDisconnectedSpace G] in
/-- **Finite-layer `p`-primary Tate exactness at the seam `Ĥ¹(G/V, A'^V)(p)`, for
every `V ≤ U₀`.**

The `⊗ ℤ_p` base-change `seamLayerShortComplexPadic` of the layerwise seam short
complex is exact:
`Ĥ⁰(G/V, A''^V)(p) --δ_V(p)--> Ĥ¹(G/V, A'^V)(p) --f_V(p)--> Ĥ¹(G/V, A^V)(p)`.

Faithfully the `ℤ_p`-base-change of the ordinary Tate LES exactness
`seamLayerTate_exact₁_all`: `⊗ ℤ_p` is exact (flatness,
`extendScalarsPadic_map_exact`), so it sends the exact layer short complex to an
exact one. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, p-part = layer LES ⊗ ℤ_p)
-- blueprint.tex foundations:tate-les (Thm. 1.12)
theorem seamLayerTatePadic_exact₁_all (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) [Fact p.Prime]
    (V : OpenNormalSubgroup G) (hV : V ≤ U₀) :
    (seamLayerShortComplexPadic S hS U₀ h₁ h₂ h₃ p V hV).Exact :=
  extendScalarsPadic_map_exact p (seamLayerTate_exact₁_all S hS U₀ h₁ h₂ h₃ V hV)

end

end ContinuousCohomology
