/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual (Cup whnf-defeq): see gate p15-finite-refactor-1-2-gate.
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Corestriction

public import CFT.RepresentationTheory.Homological.TateCohomology.DimensionShift


/-!
# Foundations: δ-compatibility of corestriction with the dimension-shift SES

For a `G`-module `A` and an open (finite-index) subgroup `H ⊆ G`, the corestriction
`cor^H_G : Hⁿ(H, A) → Hⁿ(G, A)` commutes with the connecting homomorphisms `δ` of
the dimension-shift short exact sequence
`0 → A → Ind_G(A) → A₁ → 0` (`shiftUpShortComplex`, `CFT/Foundations/DimensionShift.lean`).

This is the "`cor` is a morphism of δ-functors" ingredient of the blueprint "Build"
remark following `\label{foundations:cor}`: because `cor` is induced (in every
degree simultaneously) by the *cochain-level* morphism `corCochainMap`, which is
natural in the coefficient module (`corCochainMap_naturality`), it assembles into a
morphism of the short exact sequences of cochain complexes obtained by applying the
inhomogeneous-cochains functor to the dimension-shift SES (over `H`, resp. `G`).
The general naturality of the homology connecting map for a morphism of short exact
sequences of complexes (`HomologicalComplex.HomologySequence.δ_naturality`) then
gives the δ-compatibility square directly.

Together with the degree-0 agreement (`foundations-8-3-4-1-3-1`) this is what lets
the corestriction agreement propagate upward by dimension shifting
(`foundations-8-3-4-1-3`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ShortComplex groupCohomology

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

-- blueprint.tex foundations:cor ("Build" remark: `cor` is a morphism of δ-functors)
/-- The morphism of short exact sequences of cochain complexes assembled from the
coset-transfer cochain maps `corCochainMap`.  Its source is the dimension-shift SES
`0 → A → Ind_G(A) → A₁ → 0` restricted to `H` and passed through the `H`-cochains
functor; its target is the same SES passed through the `G`-cochains functor.  The
two commuting squares are exactly the module-naturality of `corCochainMap`
(`corCochainMap_naturality`) applied to the SES maps `A ↪ Ind_G(A)` and
`Ind_G(A) ↠ A₁`. -/
noncomputable def corShiftUpShortComplexHom (A : Rep k G) (H : Subgroup G)
    [Fintype (G ⧸ H)] :
    (((shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).map (cochainsFunctor k H)) ⟶
      ((shiftUpShortComplex A).map (cochainsFunctor k G)) where
  τ₁ := corCochainMap A H
  τ₂ := corCochainMap (ind A) H
  τ₃ := corCochainMap (shiftUp A) H
  comm₁₂ := (corCochainMap_naturality (shiftUpHom A) H).symm
  comm₂₃ := (corCochainMap_naturality (cokernel.π (shiftUpHom A)) H).symm

-- blueprint.tex foundations:cor ("Build" remark: `cor` commutes with δ of the SES)
/-- **δ-compatibility of corestriction with the dimension-shift SES.** The
corestriction `cor` commutes with the connecting homomorphisms `δ` of the
dimension-shift short exact sequence `0 → A → Ind_G(A) → A₁ → 0`
(`shiftUpShortComplex`): for every degree `n`, the square

```
Hⁿ(H, A₁) --δ_H--> Hⁿ⁺¹(H, A)
   |                    |
cor A₁ H n          cor A H (n+1)
   v                    v
Hⁿ(G, A₁) --δ_G--> Hⁿ⁺¹(G, A)
```

commutes.  This holds because `cor` is `homologyMap` of the cochain morphism
`corCochainMap`, which is natural in the coefficient module and hence assembles
into `corShiftUpShortComplexHom`; the claim is then the general
`HomologicalComplex.HomologySequence.δ_naturality` for that morphism. -/
theorem cor_les_δ_shiftUp (A : Rep k G) (H : Subgroup G) [Fintype (G ⧸ H)] (n : ℕ) :
    groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) n (n + 1) rfl ≫ cor A H (n + 1)
      = cor (shiftUp A) H n ≫ groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl :=
        by
  rw [cor, cor]
  exact HomologicalComplex.HomologySequence.δ_naturality
    (corShiftUpShortComplexHom A H)
    (map_cochainsFunctor_shortExact (shiftUpShortComplex_res_shortExact A H))
    (map_cochainsFunctor_shortExact (shiftUpShortComplex_shortExact A))
    n (n + 1) rfl

-- blueprint.tex foundations:cor ("Build" remark: `cor` is a morphism of δ-functors)
/-- The morphism of short exact sequences of cochain complexes assembled from the
coset-transfer cochain maps `corCochainMap`, for an *arbitrary* short exact
sequence `S` of `G`-modules (the general form of `corShiftUpShortComplexHom`).
Source: `S` restricted to `H` and passed through the `H`-cochains functor;
target: `S` through the `G`-cochains functor. The two commuting squares are the
module-naturality of `corCochainMap` (`corCochainMap_naturality`) applied to
`S.f` and `S.g`. -/
noncomputable def corShortComplexHom (S : ShortComplex (Rep k G)) (H : Subgroup G)
    [Fintype (G ⧸ H)] :
    ((S.map (Rep.resFunctor H.subtype)).map (cochainsFunctor k H)) ⟶
      (S.map (cochainsFunctor k G)) where
  τ₁ := corCochainMap S.X₁ H
  τ₂ := corCochainMap S.X₂ H
  τ₃ := corCochainMap S.X₃ H
  comm₁₂ := (corCochainMap_naturality S.f H).symm
  comm₂₃ := (corCochainMap_naturality S.g H).symm

-- blueprint.tex foundations:cor ("Build" remark: `cor` commutes with δ of any SES)
/-- **δ-compatibility of corestriction with an arbitrary short exact sequence.**
For a subgroup `H ⊆ G` of finite index and a short exact sequence
`0 → A → B → C → 0` of `G`-modules, `cor` commutes with the connecting maps `δ`:
`δ_H ≫ cor A H (n+1) = cor C H n ≫ δ_G`, where `δ_H` is the connecting map of the
sequence restricted to `H` and `δ_G` the connecting map over `G`. This is the
general form of `cor_les_δ_shiftUp`; the proof is again
`HomologicalComplex.HomologySequence.δ_naturality` for `corShortComplexHom`. -/
theorem cor_les_δ (S : ShortComplex (Rep k G)) (hS : S.ShortExact) (H : Subgroup G)
    [Fintype (G ⧸ H)] (n j : ℕ) (hij : n + 1 = j) :
    groupCohomology.δ (hS.map_of_exact (Rep.resFunctor H.subtype)) n j hij ≫ cor S.X₁ H j
      = cor S.X₃ H n ≫ groupCohomology.δ hS n j hij := by
  rw [cor, cor]
  exact HomologicalComplex.HomologySequence.δ_naturality
    (corShortComplexHom S H)
    (map_cochainsFunctor_shortExact (hS.map_of_exact (Rep.resFunctor H.subtype)))
    (map_cochainsFunctor_shortExact hS)
    n j hij

end TateCohomology
