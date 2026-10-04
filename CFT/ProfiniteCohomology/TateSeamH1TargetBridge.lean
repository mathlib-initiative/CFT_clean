/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.TateSeamH1System
import CFT.ProfiniteCohomology.TateSeamH1ChangeOfGroup

/-!
# Part 7a·iii-a·β₁ — the degree-1 Tate target bridge iso across `layerQuot`

This module supplies **deliverable 3** of `profinite-cohom-16-6-4-2-1-3-1-1-1-1-1-2-1-1`:
the degree-`1` Tate *target* bridge iso `β₁` and its identification with the
`τ₁`-leg of the change-of-group morphism `layerCogSESHom`, together with the
factorization of the Tate inflation `tateInflationMapH1` through `β₁`.

`β₁` identifies the two ways of writing the degree-`1` Tate cohomology of the
`X₁`-fixed points over `G ⧸ V`:

* `Ĥ¹(G ⧸ V, A'^V)` — the coefficient `Rep.quotientToInvariants S.X₁ V`, and
* `Ĥ¹(G ⧸ V, Res_{layerQuot}(A'^{U₀}))` — the inflated coefficient
  `Res (layerQuot h) (Rep.quotientToInvariants S.X₁ U₀)`,

which are isomorphic (as `G ⧸ V`-representations) via the fixed-point identification
`fixedInflIso S.X₁ h h₁` (both underlying modules are `A'^{U₀} = A'^V` because
`A'` is fixed by `U₀ ⊇ V`).  `β₁` is the image of that iso under
`tateCohomologyFunctor 1`, so by construction

  `β₁.hom = Ĥ¹((layerCogSESHom …).τ₁)`.

## Note on the task's stated leg identity

The child task's description states the leg identity as
`tateInflationMapH1 hVU₀ ≫ β₁.hom = Ĥ¹(Φ.τ₁)`.  Taken literally this does not
type-check: `tateInflationMapH1 hVU₀ : Ĥ¹(A'^{U₀}) ⟶ Ĥ¹(A'^V)` starts at the
`G ⧸ U₀`-object `Ĥ¹(A'^{U₀})`, whereas `Ĥ¹(Φ.τ₁) = β₁.hom : Ĥ¹(A'^V) ⟶
Ĥ¹(Res A'^{U₀})` starts at the `G ⧸ V`-object `Ĥ¹(A'^V)`; the two composites have
different sources, and `β₁.hom` **is** `Ĥ¹(Φ.τ₁)` on the nose (so an equation of
that shape would force `tateInflationMapH1 = 𝟙`).  The mathematically correct,
well-typed statement — the one the assembly parent actually consumes — is that
`tateInflationMapH1 hVU₀ ≫ β₁.hom` equals the **restriction-along-`layerQuot`**
degree-`1` map `Ĥ¹(A'^{U₀}) ⟶ Ĥ¹(Res A'^{U₀})` (conjugated by the `Ĥ¹ ≅ H¹`
comparison), i.e. the residual inflation across the layer quotient.  This is the
`groupCohomology.map (layerQuot h) 𝟙` restriction whose splitting via
`groupCohomology.map_comp` is described in the task reconnaissance:
`inflationMap = map (layerQuot) (fixedIncl)` factors as `map (layerQuot) 𝟙`
followed by `map id (fixedIncl)`, and `map id (fixedIncl) = β₁.inv` (as
`fixedIncl = fixedInflIso.inv`).

Cites `-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)`
and `-- blueprint.tex foundations:tate-les`.
-/

open CategoryTheory Rep Representation CFT.Foundations

namespace CFT.ProfiniteCohomology

-- Finite refactor (p15-finite-refactor-1-1-1, FACT-1): uniform Fintype.ofFinite
attribute [local instance] Fintype.ofFinite

section

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (S : ShortComplex (Rep ℤ G)) (U₀ : OpenNormalSubgroup G)
  (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G))

-- `tateCohFunctor_one_map_eq` (naturality of the `Ĥ¹ ≅ H¹` comparison as a
-- functor-map identity) lives upstream in `TateSeamH1System.lean` — the single
-- source of truth — and is reused here via the import; it is not redeclared.

/-- **The degree-1 Tate target bridge iso `β₁`.** Over `G ⧸ V`, the two coefficient
presentations of the degree-`1` Tate cohomology of the `X₁`-fixed points,
`Ĥ¹(G ⧸ V, A'^V)` and `Ĥ¹(G ⧸ V, Res_{layerQuot}(A'^{U₀}))`, are canonically
isomorphic: they are `tateCohomologyFunctor 1` applied to the fixed-point
identification `fixedInflIso S.X₁ h h₁ : A'^V ≅ Res_{layerQuot}(A'^{U₀})`. Its
forward direction is `Ĥ¹` of the `τ₁`-leg `fixedInflHom` of `layerCogSESHom`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)
-- blueprint.tex foundations:tate-les
noncomputable def layerTargetBridgeH1 {V : Subgroup G} [V.Normal] [Finite (G ⧸ V)]
    (h : V ≤ (U₀ : Subgroup G)) :
    (_root_.tateCohomologyFunctor (1 : ℤ)).obj (Rep.quotientToInvariants S.X₁ V) ≅
      (_root_.tateCohomologyFunctor (1 : ℤ)).obj
        (Rep.res (layerQuot h) (Rep.quotientToInvariants S.X₁ (U₀ : Subgroup G))) :=
  (_root_.tateCohomologyFunctor (1 : ℤ)).mapIso (fixedInflIso S.X₁ h h₁)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `β₁.hom = Ĥ¹(Φ.τ₁)`: the forward direction of the degree-1 target bridge iso is
`tateCohomologyFunctor 1` applied to the `τ₁`-leg of the change-of-group morphism
`layerCogSESHom` (definitionally, since `(layerCogSESHom …).τ₁ = fixedInflHom =
(fixedInflIso …).hom`). -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)
theorem layerTargetBridgeH1_hom {V : Subgroup G} [V.Normal] [Finite (G ⧸ V)]
    (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G)) (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (h : V ≤ (U₀ : Subgroup G)) :
    (layerTargetBridgeH1 S U₀ h₁ h).hom =
      (_root_.tateCohomologyFunctor (1 : ℤ)).map
        (layerCogSESHom S U₀ h₁ h₂ h₃ h).τ₁ :=
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `β₁.hom = Ĥ¹(fixedInflHom)`: the forward direction of `β₁` unfolds to the Tate
functor map of the fixed-point identification (definitional). -/
theorem layerTargetBridgeH1_hom_eq {V : Subgroup G} [V.Normal] [Finite (G ⧸ V)]
    (h : V ≤ (U₀ : Subgroup G)) :
    (layerTargetBridgeH1 S U₀ h₁ h).hom =
      (_root_.tateCohomologyFunctor (1 : ℤ)).map (fixedInflHom S.X₁ h h₁) :=
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `inflationMap h 1` is, definitionally, the change-of-group map
`groupCohomology.map (layerQuot h) (fixedIncl h) 1` (the same `QuotientGroup.map`
and the coefficient inclusion `A'^{U₀} ↪ A'^V`). -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)
theorem inflationMap_eq_map_layerQuot {V : Subgroup G} [V.Normal]
    (h : V ≤ (U₀ : Subgroup G)) :
    inflationMap (A := S.X₁) h 1 = groupCohomology.map (layerQuot h) (fixedIncl h) 1 :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **The Tate inflation `tateInflationMapH1` factors through the degree-1 target
bridge `β₁`.** Composing the Tate inflation `Ĥ¹(A'^{U₀}) ⟶ Ĥ¹(A'^V)` with `β₁.hom`
decomposes, after conjugating by the `Ĥ¹ ≅ H¹` comparison isos, into the ordinary
group-cohomology layer inflation `inflationMap h 1` followed by the `H¹`-functor
map of the fixed-point identification `τ₁ = fixedInflHom` — the residual
inflation-across-`layerQuot`. This is the well-typed leg identity feeding the
assembly of the degree-0/1 change-of-group `δ`-square (see the module docstring on
the task's literal — ill-typed — form). Since `fixedIncl h` and `fixedInflHom` are
mutually inverse coefficient identifications, the composite
`map (layerQuot) (fixedIncl) ≫ map id (fixedInflHom)` is the pure
restriction-along-`layerQuot` `map (layerQuot) 𝟙`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)
-- blueprint.tex foundations:tate-les
theorem tateInflationMapH1_comp_layerTargetBridgeH1 {V : Subgroup G} [V.Normal]
    [Finite (G ⧸ V)] (h : V ≤ (U₀ : Subgroup G)) :
    tateInflationMapH1 (A := S.X₁) h ≫ (layerTargetBridgeH1 S U₀ h₁ h).hom =
      (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₁ (U₀ : Subgroup G)) 1).hom ≫
        (inflationMap (A := S.X₁) h 1 ≫
          groupCohomology.map (MonoidHom.id (G ⧸ V)) (fixedInflHom S.X₁ h h₁) 1) ≫
        (tateCohomologyIsoGroupCohomology
          (Rep.res (layerQuot h) (Rep.quotientToInvariants S.X₁ (U₀ : Subgroup G))) 1).inv := by
  -- Reduce to the single upstream source of truth
  -- `tateInflationMapH1_comp_layerCogTauOne` (`TateSeamH1System.lean`); `β₁.hom =
  -- Ĥ¹(fixedInflHom …)` by `rfl` (`layerTargetBridgeH1_hom_eq`).
  rw [layerTargetBridgeH1_hom_eq S U₀ h₁ h]
  exact tateInflationMapH1_comp_layerCogTauOne S U₀ h₁ h

end

end CFT.ProfiniteCohomology
