/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateConnecting

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyColimit


/-!
# Part 7 helper: the integral filtered-colimit Tate short complex is exact (`i ≥ 1`)

For a short exact sequence `S : 0 → A' → A → A'' → 0` of discrete `G`-modules with
`U₀` fixing all three modules, and `i ≥ 1`, this module proves that the filtered
colimit (over `{V ≤ U₀}ᵒᵖ`) of the finite-layer *ordinary* group-cohomology short
complexes at the middle spot

  `Hⁱ(G/V, A^V) --g--> Hⁱ(G/V, A''^V) --δ--> Hⁱ⁺¹(G/V, A'^V)`

is exact. The `V`-component short complex is `groupCohomology.mapShortComplex₃`
for the fixed-point SES `layerShortExact`, exact by
`groupCohomology.mapShortComplex₃_exact` (blueprint `profinite-cohom:colim`). Its
`f` is (the whiskering of) `finiteLayerSystemNatTrans S.g i.toNat` and its `g` is
`finiteLayerConnectingNatTrans S hS U₀ h₁ h₂ h₃ i hi` (both from
`TateConnecting.lean`).

Passing to the colimit preserves exactness because filtered colimits are exact in
`ModuleCat ℤ` (`AB5`): `colim` on a filtered diagram preserves homology
(`colim_preservesHomology`, `HomologyColimit.lean`), hence sends an exact short
complex to an exact one (`ShortComplex.Exact.map`). Exactness of the source short
complex of functors is checked pointwise (homology in a functor category into an
abelian category is computed pointwise, via `ShortComplex.mapHomologyIso` for the
evaluation functors).

## Main statements

* `ContinuousCohomology.finiteLayerMiddleShortComplex` — the `ShortComplex`
  of `{V ≤ U₀}ᵒᵖ`-diagrams `restrictedFiniteLayerSystem S.X₂ i ⟶
  restrictedFiniteLayerSystem S.X₃ i ⟶ restrictedFiniteLayerSystem S.X₁ (i+1)`.
* `ContinuousCohomology.finiteLayerMiddleShortComplex_exact` — it is exact.
* `ContinuousCohomology.colim_finiteLayerMiddleShortComplex_exact` — its
  filtered colimit `colim.mapShortComplex.obj (…)` is exact
  (blueprint `profinite-cohom:colim`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep TateCohomology

namespace ContinuousCohomology

section

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The down-set `{V ≤ U₀}` of open normal subgroups is **codirected**: any two
elements have a common lower bound (their meet, which stays `≤ U₀`). -/
instance trivializingSubtype_isCodirected (U₀ : OpenNormalSubgroup G) :
    IsCodirectedOrder {V : OpenNormalSubgroup G // V ≤ U₀} where
  directed a b :=
    ⟨⟨a.val ⊓ b.val, le_trans inf_le_left a.property⟩,
      show a.val ⊓ b.val ≤ a.val from inf_le_left,
      show a.val ⊓ b.val ≤ b.val from inf_le_right⟩

/-- Consequently `{V ≤ U₀}` is cofiltered, and its opposite `{V ≤ U₀}ᵒᵖ` — the
shape of the inflation colimit — is **filtered**. -/
instance trivializingSubtype_isCofiltered (U₀ : OpenNormalSubgroup G) :
    IsCofiltered {V : OpenNormalSubgroup G // V ≤ U₀} where
  nonempty := ⟨⟨U₀, le_rfl⟩⟩

-- blueprint.tex profinite-cohom:colim (the layerwise LES middle short complex)
/-- **The middle-spot finite-layer short complex of `{V ≤ U₀}ᵒᵖ`-diagrams.**

Its `V`-component is the ordinary group-cohomology short complex
`Hⁱ(G/V, A^V) → Hⁱ(G/V, A''^V) → Hⁱ⁺¹(G/V, A'^V)`, i.e. the middle spot of the
long exact sequence for the fixed-point SES `layerShortExact`. The two maps are
the whiskering of `finiteLayerSystemNatTrans S.g i.toNat` and
`finiteLayerConnectingNatTrans S hS U₀ h₁ h₂ h₃ i hi`. -/
noncomputable def finiteLayerMiddleShortComplex (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (i : ℤ) (hi : 1 ≤ i) :
    ShortComplex (({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ ⥤ ModuleCat ℤ) where
  X₁ := restrictedFiniteLayerSystem S.X₂ U₀ i.toNat
  X₂ := restrictedFiniteLayerSystem S.X₃ U₀ i.toNat
  X₃ := restrictedFiniteLayerSystem S.X₁ U₀ (i + 1).toNat
  f := Functor.whiskerLeft (trivializingIncl U₀).op
    (finiteLayerSystemNatTrans S.X₂ S.X₃ S.g i.toNat)
  g := finiteLayerConnectingNatTrans S hS U₀ h₁ h₂ h₃ i hi
  zero := by
    refine NatTrans.ext (funext fun V => ?_)
    exact (groupCohomology.mapShortComplex₃ (layerShortExact S hS U₀ h₁ h₂ h₃ V.unop.val
        V.unop.property)
      (i := i.toNat) (j := (i + 1).toNat) (by omega)).zero

-- Transparent wrapper: `ShortComplex.mk` of a whiskered coefficient natural transformation and
-- `finiteLayerConnectingNatTrans` (the zero field is a proof); tagged so that its consumers
-- typecheck without a
-- transparency seam (PORT_STANDARD §2/§5; task port-profinitecohomology-l32-1).
attribute [implicit_reducible] finiteLayerMiddleShortComplex

-- blueprint.tex profinite-cohom:colim (each layer is Mathlib's LES short complex)
/-- The `V`-component of `finiteLayerMiddleShortComplex` is definitionally the
ordinary group-cohomology middle short complex `groupCohomology.mapShortComplex₃`
for the fixed-point SES at `G/V`. -/
theorem finiteLayerMiddleShortComplex_map_evaluation
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (i : ℤ) (hi : 1 ≤ i)
    (V : ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ) :
    (finiteLayerMiddleShortComplex S hS U₀ h₁ h₂ h₃ i hi).map
        ((evaluation _ (ModuleCat ℤ)).obj V) =
      groupCohomology.mapShortComplex₃ (layerShortExact S hS U₀ h₁ h₂ h₃ V.unop.val V.unop.property)
        (i := i.toNat) (j := (i + 1).toNat) (by omega) :=
  rfl

/-- **Pointwise (layerwise) exactness.** Each `V`-component of the middle-spot
short complex is exact — this is `groupCohomology.mapShortComplex₃_exact` at the
layer `G/V` (blueprint `profinite-cohom:colim`). -/
-- blueprint.tex profinite-cohom:colim (layerwise exactness at the middle spot)
theorem finiteLayerMiddleShortComplex_exact_evaluation
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (i : ℤ) (hi : 1 ≤ i)
    (V : ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ) :
    ((finiteLayerMiddleShortComplex S hS U₀ h₁ h₂ h₃ i hi).map
        ((evaluation _ (ModuleCat ℤ)).obj V)).Exact := by
  rw [finiteLayerMiddleShortComplex_map_evaluation]
  exact groupCohomology.mapShortComplex₃_exact
    (layerShortExact S hS U₀ h₁ h₂ h₃ V.unop.val V.unop.property) (by omega)

/-- **Exactness of the middle-spot short complex of functors.** Homology in the
functor category `{V ≤ U₀}ᵒᵖ ⥤ ModuleCat ℤ` is computed pointwise, so exactness
follows from the layerwise exactness `finiteLayerMiddleShortComplex_exact_evaluation`. -/
-- blueprint.tex profinite-cohom:colim (functor-category exactness is pointwise)
theorem finiteLayerMiddleShortComplex_exact
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (i : ℤ) (hi : 1 ≤ i) :
    (finiteLayerMiddleShortComplex S hS U₀ h₁ h₂ h₃ i hi).Exact := by
  rw [ShortComplex.exact_iff_isZero_homology, Functor.isZero_iff]
  intro V
  have iso := (finiteLayerMiddleShortComplex S hS U₀ h₁ h₂ h₃ i hi).mapHomologyIso
    ((evaluation ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ (ModuleCat ℤ)).obj V)
  refine (Iso.isZero_iff iso).mp ?_
  rw [← ShortComplex.exact_iff_isZero_homology]
  exact finiteLayerMiddleShortComplex_exact_evaluation S hS U₀ h₁ h₂ h₃ i hi V

/-- **The integral filtered-colimit Tate short complex is exact (`i ≥ 1`).**

Applying the filtered-colimit functor `colim` (over `{V ≤ U₀}ᵒᵖ`) to the exact
middle-spot short complex of finite-layer LES's yields an exact short complex of
`ModuleCat ℤ`. Filtered colimits are exact in `ModuleCat ℤ` (`AB5`,
`colim_preservesHomology`), so `colim` sends the exact short complex to an exact
one (`ShortComplex.Exact.map`). This is the integral input to the `p`-primary
positive-degree Tate LES exactness (blueprint `profinite-cohom:colim` /
`profinite-cohom:tate-les`, `i ≥ 1`). -/
-- blueprint.tex profinite-cohom:colim (filtered colimit of exact SC's is exact)
theorem colim_finiteLayerMiddleShortComplex_exact
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (i : ℤ) (hi : 1 ≤ i) :
    ((colim (J := ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ) (C := ModuleCat ℤ)).mapShortComplex.obj
      (finiteLayerMiddleShortComplex S hS U₀ h₁ h₂ h₃ i hi)).Exact :=
  (finiteLayerMiddleShortComplex_exact S hS U₀ h₁ h₂ h₃ i hi).map
    (colim (J := ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ) (C := ModuleCat ℤ))

-- blueprint.tex profinite-cohom:colim (the middle-spot `Ĥⁱ(G,A)` finite-layer short complex)
/-- **The middle-spot (`Ĥⁱ(G,A)`) finite-layer short complex of `{V ≤ U₀}ᵒᵖ`-diagrams.**

Its `V`-component is the ordinary group-cohomology short complex
`Hⁿ(G/V, A'^V) → Hⁿ(G/V, A^V) → Hⁿ(G/V, A''^V)`, i.e. the middle spot
`groupCohomology.mapShortComplex₂` of the long exact sequence for the fixed-point
SES `layerShortExact`. The two maps are the whiskerings of
`finiteLayerSystemNatTrans S.f n` and `finiteLayerSystemNatTrans S.g n`. This is
the `mapShortComplex₂` analogue of `finiteLayerMiddleShortComplex`. -/
noncomputable def finiteLayerMiddleShortComplex₂ (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (n : ℕ) :
    ShortComplex (({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ ⥤ ModuleCat ℤ) where
  X₁ := restrictedFiniteLayerSystem S.X₁ U₀ n
  X₂ := restrictedFiniteLayerSystem S.X₂ U₀ n
  X₃ := restrictedFiniteLayerSystem S.X₃ U₀ n
  f := Functor.whiskerLeft (trivializingIncl U₀).op
    (finiteLayerSystemNatTrans S.X₁ S.X₂ S.f n)
  g := Functor.whiskerLeft (trivializingIncl U₀).op
    (finiteLayerSystemNatTrans S.X₂ S.X₃ S.g n)
  zero := by
    -- `hS h₁ h₂ h₃` are part of `port-source`'s signature but unused by this `def`; the `have`s
    -- keep the binder names (sigdiff compares them) without the unused-variables linter.
    have _ := hS; have _ := h₁; have _ := h₂; have _ := h₃
    refine NatTrans.ext (funext fun V => ?_)
    exact (groupCohomology.mapShortComplex₂
      (S.map (Rep.quotientToInvariantsFunctor (k := ℤ) (V.unop.val : Subgroup G))) n).zero

-- Transparent wrapper: `ShortComplex.mk` of two whiskered coefficient natural transformations
-- (the zero field is a proof); tagged so that its consumers typecheck without a
-- transparency seam (PORT_STANDARD §2/§5; task port-profinitecohomology-l32-1).
attribute [implicit_reducible] finiteLayerMiddleShortComplex₂

-- blueprint.tex profinite-cohom:colim (each layer is Mathlib's LES middle short complex)
/-- The `V`-component of `finiteLayerMiddleShortComplex₂` is definitionally the
ordinary group-cohomology middle short complex `groupCohomology.mapShortComplex₂`
for the fixed-point SES at `G/V`. -/
theorem finiteLayerMiddleShortComplex₂_map_evaluation
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (n : ℕ)
    (V : ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ) :
    (finiteLayerMiddleShortComplex₂ S hS U₀ h₁ h₂ h₃ n).map
        ((evaluation _ (ModuleCat ℤ)).obj V) =
      groupCohomology.mapShortComplex₂
        (S.map (Rep.quotientToInvariantsFunctor (k := ℤ) (V.unop.val : Subgroup G))) n :=
  rfl

/-- **Pointwise (layerwise) exactness of the middle spot.** Each `V`-component is
exact — this is `groupCohomology.mapShortComplex₂_exact` at the layer `G/V` for
the short exact fixed-point sequence `layerShortExact`. -/
-- blueprint.tex profinite-cohom:colim (layerwise exactness at `Ĥⁱ(G,A)`)
theorem finiteLayerMiddleShortComplex₂_exact_evaluation
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (n : ℕ)
    (V : ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ) :
    ((finiteLayerMiddleShortComplex₂ S hS U₀ h₁ h₂ h₃ n).map
        ((evaluation _ (ModuleCat ℤ)).obj V)).Exact := by
  rw [finiteLayerMiddleShortComplex₂_map_evaluation]
  exact groupCohomology.mapShortComplex₂_exact
    (layerShortExact S hS U₀ h₁ h₂ h₃ V.unop.val V.unop.property) n

/-- **Exactness of the middle-spot short complex of functors.** Homology in the
functor category is computed pointwise, so exactness follows from the layerwise
exactness `finiteLayerMiddleShortComplex₂_exact_evaluation`. -/
-- blueprint.tex profinite-cohom:colim (functor-category exactness is pointwise)
theorem finiteLayerMiddleShortComplex₂_exact
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (n : ℕ) :
    (finiteLayerMiddleShortComplex₂ S hS U₀ h₁ h₂ h₃ n).Exact := by
  rw [ShortComplex.exact_iff_isZero_homology, Functor.isZero_iff]
  intro V
  have iso := (finiteLayerMiddleShortComplex₂ S hS U₀ h₁ h₂ h₃ n).mapHomologyIso
    ((evaluation ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ (ModuleCat ℤ)).obj V)
  refine (Iso.isZero_iff iso).mp ?_
  rw [← ShortComplex.exact_iff_isZero_homology]
  exact finiteLayerMiddleShortComplex₂_exact_evaluation S hS U₀ h₁ h₂ h₃ n V

/-- **The integral filtered-colimit middle-spot Tate short complex is exact.**

Applying `colim` (over `{V ≤ U₀}ᵒᵖ`) to the exact middle-spot short complex of
finite-layer LES's yields an exact short complex of `ModuleCat ℤ`. Filtered
colimits are exact in `ModuleCat ℤ` (`AB5`), so `colim` sends the exact short
complex to an exact one (`ShortComplex.Exact.map`). -/
-- blueprint.tex profinite-cohom:colim (filtered colimit of exact middle SC's is exact)
theorem colim_finiteLayerMiddleShortComplex₂_exact
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (n : ℕ) :
    ((colim (J := ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ) (C := ModuleCat ℤ)).mapShortComplex.obj
      (finiteLayerMiddleShortComplex₂ S hS U₀ h₁ h₂ h₃ n)).Exact :=
  (finiteLayerMiddleShortComplex₂_exact S hS U₀ h₁ h₂ h₃ n).map
    (colim (J := ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ) (C := ModuleCat ℤ))

-- blueprint.tex profinite-cohom:colim (the connecting-spot `Ĥⁱ⁺¹(G,A')` finite-layer short complex)
/-- **The connecting-spot (`Ĥⁱ⁺¹(G,A')`) finite-layer short complex of
`{V ≤ U₀}ᵒᵖ`-diagrams (`i ≥ 1`).**

Its `V`-component is the ordinary group-cohomology short complex
`Hⁱ(G/V, A''^V) --δ--> Hⁱ⁺¹(G/V, A'^V) --f--> Hⁱ⁺¹(G/V, A^V)`, i.e. the
connecting spot `groupCohomology.mapShortComplex₁` of the long exact sequence for
the fixed-point SES `layerShortExact`. The `f` is
`finiteLayerConnectingNatTrans S hS U₀ h₁ h₂ h₃ i hi` (whose `V`-component is
`groupCohomology.δ …`) and the `g` is the whiskering of
`finiteLayerSystemNatTrans S.X₁ S.X₂ S.f (i+1).toNat` (whose `V`-component is
the functorial map `groupCohomology.map` for the coefficient morphism `S.f`).
This is the `mapShortComplex₁` analogue of `finiteLayerMiddleShortComplex`, and
is the input to `tateProfiniteLES_exact₁_pos` (`profinite-cohom-16-6-3-3`). -/
noncomputable def tateConnectingLayerShortComplex (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (i : ℤ) (hi : 1 ≤ i) :
    ShortComplex (({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ ⥤ ModuleCat ℤ) where
  X₁ := restrictedFiniteLayerSystem S.X₃ U₀ i.toNat
  X₂ := restrictedFiniteLayerSystem S.X₁ U₀ (i + 1).toNat
  X₃ := restrictedFiniteLayerSystem S.X₂ U₀ (i + 1).toNat
  f := finiteLayerConnectingNatTrans S hS U₀ h₁ h₂ h₃ i hi
  g := Functor.whiskerLeft (trivializingIncl U₀).op
    (finiteLayerSystemNatTrans S.X₁ S.X₂ S.f (i + 1).toNat)
  zero := by
    refine NatTrans.ext (funext fun V => ?_)
    exact (groupCohomology.mapShortComplex₁ (layerShortExact S hS U₀ h₁ h₂ h₃ V.unop.val
        V.unop.property)
      (i := i.toNat) (j := (i + 1).toNat) (by omega)).zero

-- Transparent wrapper: `ShortComplex.mk` of `finiteLayerConnectingNatTrans` and a whiskered
-- coefficient natural transformation (the zero field is a proof); tagged so that its consumers
-- typecheck without a
-- transparency seam (PORT_STANDARD §2/§5; task port-profinitecohomology-l32-1).
attribute [implicit_reducible] tateConnectingLayerShortComplex

-- blueprint.tex profinite-cohom:colim (each layer is Mathlib's LES connecting short complex)
/-- The `V`-component of `tateConnectingLayerShortComplex` is definitionally the
ordinary group-cohomology connecting short complex `groupCohomology.mapShortComplex₁`
for the fixed-point SES at `G/V`. Both maps agree definitionally: the `f`-component
is `groupCohomology.δ` (from `finiteLayerConnectingNatTrans`) and the
`g`-component is `groupCohomology.map` (from `finiteLayerSystemNatTrans S.f`),
exactly the two maps of `mapShortComplex₁`. -/
theorem tateConnectingLayerShortComplex_map_evaluation
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (i : ℤ) (hi : 1 ≤ i)
    (V : ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ) :
    (tateConnectingLayerShortComplex S hS U₀ h₁ h₂ h₃ i hi).map
        ((evaluation _ (ModuleCat ℤ)).obj V) =
      groupCohomology.mapShortComplex₁ (layerShortExact S hS U₀ h₁ h₂ h₃ V.unop.val V.unop.property)
        (i := i.toNat) (j := (i + 1).toNat) (by omega) :=
  rfl

/-- **Pointwise (layerwise) exactness at the connecting spot.** Each
`V`-component is exact — this is `groupCohomology.mapShortComplex₁_exact` at the
layer `G/V` for the short exact fixed-point sequence `layerShortExact`
(exactness at `Hⁱ⁺¹(G/V, A'^V)`). -/
-- blueprint.tex profinite-cohom:colim (layerwise exactness at `Ĥⁱ⁺¹(G,A')`)
theorem tateConnectingLayerShortComplex_exact_evaluation
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (i : ℤ) (hi : 1 ≤ i)
    (V : ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ) :
    ((tateConnectingLayerShortComplex S hS U₀ h₁ h₂ h₃ i hi).map
        ((evaluation _ (ModuleCat ℤ)).obj V)).Exact := by
  rw [tateConnectingLayerShortComplex_map_evaluation]
  exact groupCohomology.mapShortComplex₁_exact
    (layerShortExact S hS U₀ h₁ h₂ h₃ V.unop.val V.unop.property) (by omega)

/-- **Exactness of the connecting-spot short complex of functors.** Homology in
the functor category is computed pointwise, so exactness follows from the
layerwise exactness `tateConnectingLayerShortComplex_exact_evaluation`. -/
-- blueprint.tex profinite-cohom:colim (functor-category exactness is pointwise)
theorem tateConnectingLayerShortComplex_exact
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (i : ℤ) (hi : 1 ≤ i) :
    (tateConnectingLayerShortComplex S hS U₀ h₁ h₂ h₃ i hi).Exact := by
  rw [ShortComplex.exact_iff_isZero_homology, Functor.isZero_iff]
  intro V
  have iso := (tateConnectingLayerShortComplex S hS U₀ h₁ h₂ h₃ i hi).mapHomologyIso
    ((evaluation ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ (ModuleCat ℤ)).obj V)
  refine (Iso.isZero_iff iso).mp ?_
  rw [← ShortComplex.exact_iff_isZero_homology]
  exact tateConnectingLayerShortComplex_exact_evaluation S hS U₀ h₁ h₂ h₃ i hi V

/-- **The integral filtered-colimit connecting-spot Tate short complex is exact
(`i ≥ 1`).** Applying `colim` (over `{V ≤ U₀}ᵒᵖ`) to the exact connecting-spot
short complex of finite-layer LES's yields an exact short complex of
`ModuleCat ℤ`. Filtered colimits are exact in `ModuleCat ℤ` (`AB5`), so `colim`
sends the exact short complex to an exact one (`ShortComplex.Exact.map`). This is
the integral input to `tateProfiniteLES_exact₁_pos` (blueprint
`profinite-cohom:colim` / `profinite-cohom:tate-les`, `i ≥ 1`). -/
-- blueprint.tex profinite-cohom:colim (filtered colimit of exact connecting SC's is exact)
theorem colim_tateConnectingLayerShortComplex_exact
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (i : ℤ) (hi : 1 ≤ i) :
    ((colim (J := ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ) (C := ModuleCat ℤ)).mapShortComplex.obj
      (tateConnectingLayerShortComplex S hS U₀ h₁ h₂ h₃ i hi)).Exact :=
  (tateConnectingLayerShortComplex_exact S hS U₀ h₁ h₂ h₃ i hi).map
    (colim (J := ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ) (C := ModuleCat ℤ))

end

end ContinuousCohomology
