/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.FilteredColimitExact

public import CFT.RepresentationTheory.Homological.ContCohomology.TateLayerDeltaSquare

public import CFT.RepresentationTheory.Homological.ContCohomology.TateConnecting

public import CFT.RepresentationTheory.Homological.ContCohomology.TateLES

public import CFT.RepresentationTheory.Homological.ContCohomology.TateSeamLayer

public import CFT.RepresentationTheory.Homological.ContCohomology.TateSeamH1ChangeOfGroup

public import CFT.RepresentationTheory.Homological.ContCohomology.TateFunctor

public import CFT.RepresentationTheory.Homological.ContCohomology.TateDeltaDeflationZeroOne

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResDiagram

public import Mathlib.CategoryTheory.Whiskering

/-!
# Part 7: the finite-layer Tate `Ĥ¹` inflation system over `{V ≤ U₀}ᵒᵖ` and `Ĥ¹ ≅ H¹`

For the functorial packaging of the finite-layer `p`-primary seam long exact
sequence (parent `profinite-cohom-16-6-4-2-1`), the middle term of the seam short
complex is the Tate `Ĥ¹(G/V, A^V)` layer, which must be identified with the
ordinary `H¹(G/V, A^V)` layer (`restrictedFiniteLayerSystem A U₀ 1`) via the
comparison `tateCohomologyIsoGroupCohomology _ 1`.

This module provides the degree-`1` half of deliverable **1** and all of
deliverable **2** of `profinite-cohom-16-6-4-2-1-1`:

* `restrictedFiniteLayerTateH1System A U₀ : {V ≤ U₀}ᵒᵖ ⥤ ModuleCat ℤ` — the Tate
  `Ĥ¹` inflation system, `V ↦ Ĥ¹(G/V, A^V)`, with transition maps the Tate
  inflation maps `tateInflationMapH1` (defined by transporting the ordinary
  finite-layer inflation `inflationMap … 1` across the comparison iso). This has
  the *same variance* as `restrictedFiniteLayerSystem` (covariant on
  `{V ≤ U₀}ᵒᵖ`), unlike the degree-`≤0` deflation system `restrictedTateDiagram`.

* `restrictedFiniteLayerTateH1IsoH1 A U₀ :
    restrictedFiniteLayerTateH1System A U₀ ≅ restrictedFiniteLayerSystem A U₀ 1` —
  the natural iso whose `V`-component is `tateCohomologyIsoGroupCohomology
  (Rep.quotientToInvariants A V) 1`, natural over the inflation transitions **by construction**
  (the Tate inflation `Ĥ¹`-transition is the ordinary `H¹`-inflation conjugated
  by the comparison iso).

The `Ĥ⁰` source system (degree `0`, deliverable 1) is handled separately in the
follow-up task `profinite-cohom-16-6-4-2-1-1-1`, whose Tate `Ĥ⁰` inflation
transition carries a genuine variance subtlety (see that task's description).

Since the Tate `Ĥ¹` transition here is *defined* as the conjugate of the ordinary
inflation, both are honest isomorphic copies of the same system; the
functoriality and naturality below are immediate from `inflationMap_refl`,
`inflationMap_comp` and iso cancellation — no `sorry`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep TateCohomology

namespace ContinuousCohomology

-- `Fintype` from `Finite`, for Mathlib's Tate API (`tateCohomology`, `TateCohomology.δ`,
-- `tateCohomologyIsoGroupCohomology` take `[Fintype]`).
attribute [local instance] Fintype.ofFinite

section

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable {A : Rep ℤ G}

variable (A) [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **The finite-layer Tate `Ĥ¹` inflation system over the trivializing subsystem
`{V ≤ U₀}ᵒᵖ`.** Objects are the layer Tate cohomology groups `Ĥ¹(G/V, A^V)` and
transitions are the Tate inflation maps `tateInflationMapH1`, matching the
variance of `restrictedFiniteLayerSystem A U₀ 1`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: Ĥ¹ layer system, inflation)
-- blueprint.tex foundations:tate-les
noncomputable def restrictedFiniteLayerTateH1System (U₀ : OpenNormalSubgroup G) :
    ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ ⥤ ModuleCat ℤ where
  obj X := tateCohomology (Rep.quotientToInvariants A (X.unop.val : Subgroup G)) (1 : ℤ)
  map {X Y} f := tateInflationMapH1 (A := A)
    (show (Y.unop.val : Subgroup G) ≤ X.unop.val from fun _ hx => (leOfHom f.unop) hx)
  map_id _ := tateInflationMapH1_refl
  map_comp _ _ := (tateInflationMapH1_comp _ _).symm

/-- **The natural isomorphism `Ĥ¹ ≅ H¹` of finite-layer inflation systems.** The
`V`-component is the comparison `tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A V) 1`,
and naturality over the inflation transitions is immediate because
`tateInflationMapH1` is *defined* as the ordinary inflation conjugated by that
comparison iso. This rewrites the Tate `Ĥ¹` middle term of the seam short complex
as the ordinary `H¹` layer `restrictedFiniteLayerSystem A U₀ 1`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: Ĥ¹ ≅ H¹ layerwise, natural)
-- blueprint.tex foundations:tate-les (Ĥ¹ ≅ H¹, n = 1)
noncomputable def restrictedFiniteLayerTateH1IsoH1 (U₀ : OpenNormalSubgroup G) :
    restrictedFiniteLayerTateH1System A U₀ ≅ restrictedFiniteLayerSystem A U₀ 1 :=
  NatIso.ofComponents
    (fun X => tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A
        (X.unop.val : Subgroup G)) 1)
    (fun {X Y} f => by
      change tateInflationMapH1 (A := A) _
          ≫ (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A
              (Y.unop.val : Subgroup G)) 1).hom
        = (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A
            (X.unop.val : Subgroup G)) 1).hom
          ≫ inflationMap (A := A) _ 1
      rw [tateInflationMapH1, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id])

end
section Seam

/-!
## The seam natural transformations over `{V ≤ U₀}ᵒᵖ`

For `profinite-cohom-16-6-4-2-1-2`. Given a short exact sequence `S` of discrete
`G`-modules with an open normal `U₀` fixing all three modules, we build the two
composable natural transformations of the finite-layer `H¹`-seam short complex
over the trivializing subsystem `{V ≤ U₀}ᵒᵖ`:

* the seam connecting transformation `seamConnectingNatTrans` out of the
  **constant** functor at the single finite-quotient Tate group
  `Ĥ⁰(G/U₀, A''^{U₀})` (the object through which the assembled group-level seam
  map factors, `tateProfiniteδPSeam_factorsThroughFixedLayer`), and
* the right coefficient transformation `seamRightNatTrans`, the restriction of
  `finiteLayerSystemNatTrans S.f 1` to `{V ≤ U₀}ᵒᵖ`,

together with the composability/zero relation `seamConnectingNatTrans ≫
seamRightNatTrans = 0`.
-/

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
  (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
  (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))

/-- **The degree-0 seam source: the CONSTANT functor at the finite-quotient Tate
group `Ĥ⁰(G/U₀, A''^{U₀})`.**

Following the blueprint's group-level glue (`profinite-cohom:tate-les`, "the seam
map factors through the single finite quotient `Ĥ⁰(G/U₀, A'')`"), the seam short
complex uses as its degree-0 source over `{V ≤ U₀}ᵒᵖ` the constant functor at the
value `Ĥ⁰(G/U₀, A''^{U₀})`. There is NO Tate `Ĥ⁰` *inflation* functor of the
correct variance (see `profinite-cohom-16-6-4-2-1-1-1-1`); the only natural `Ĥ⁰`
transition is deflation. The colimit of this constant functor (over the nonempty
filtered `{V ≤ U₀}ᵒᵖ`) is its value, which is exactly the object through which
`tateProfiniteδPSeam` factors. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)
-- blueprint.tex foundations:tate-les
noncomputable abbrev seamSourceConst :
    ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ ⥤ ModuleCat ℤ :=
  (Functor.const _).obj
    (tateCohomology
      ((S.map (Rep.quotientToInvariantsFunctor (k := ℤ) (U₀ : Subgroup G))).X₃) (0 : ℤ))

set_option backward.isDefEq.respectTransparency false in
/-- **The seam connecting natural transformation** `seamSourceConst ⟶
restrictedFiniteLayerSystem S.X₁ U₀ 1`.

Every component is the inflation-from-`U₀` of the fixed-layer Tate boundary at the
top quotient `G/U₀`: the `U₀`-layer Tate boundary
`Ĥ⁰(G/U₀, A''^{U₀}) → Ĥ¹(G/U₀, A'^{U₀})` (`TateCohomology.δ` of
`layerShortExact … U₀ … U₀`), identified with `H¹(G/U₀, A'^{U₀})` via the
comparison iso `Ĥ¹ ≅ H¹`, and then inflated to `H¹(G/V, A'^V)` at `V`.

Naturality over the inflation transitions is *easy* because the source is
constant: the naturality square reduces to `inflationMap_comp`
(`infl_{U₀→V} = infl_{U₀→W} ≫ infl_{W→V}` for `W ≤ V ≤ U₀`, opposite order in
`{V ≤ U₀}ᵒᵖ`). -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)
-- blueprint.tex foundations:tate-les
-- `@[implicit_reducible]`: a transparent wrapper — a `NatTrans` literal whose components are
-- the composite `TateCohomology.δ ≫ (Ĥ¹ ≅ H¹).hom ≫ inflationMap` of known maps (the naturality
-- field is a proof).
@[implicit_reducible]
noncomputable def seamConnectingNatTrans :
    seamSourceConst S U₀ ⟶ restrictedFiniteLayerSystem S.X₁ U₀ 1 where
  app X :=
    TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0
      ≫ (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₁ (U₀ : Subgroup G)) 1).hom
      ≫ inflationMap (A := S.X₁)
          (show (X.unop.val : Subgroup G) ≤ (U₀ : Subgroup G) from fun _ ha => X.unop.property ha) 1
  naturality X Y f := by
    -- Source is constant, so `seamSourceConst.map f = 𝟙`; naturality reduces to
    -- `inflationMap_comp` (the target inflation `.map f` composes the two layers).
    have h : inflationMap (A := S.X₁)
          (show (X.unop.val : Subgroup G) ≤ (U₀ : Subgroup G) from fun _ ha => X.unop.property ha) 1
          ≫ (restrictedFiniteLayerSystem S.X₁ U₀ 1).map f
        = inflationMap (A := S.X₁)
          (show (Y.unop.val : Subgroup G) ≤ (U₀ : Subgroup G) from fun _ ha => Y.unop.property ha) 1
              :=
      inflationMap_comp _ _ 1
    exact (Category.id_comp _).trans (by rw [Category.assoc, Category.assoc, h])

omit [TotallyDisconnectedSpace G] in
/-- The component of `seamConnectingNatTrans` at `V`: the `U₀`-layer Tate boundary, the
comparison `Ĥ¹ ≅ H¹`, then the inflation `U₀ → V`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)
theorem seamConnectingNatTrans_app (X : ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ) :
    (seamConnectingNatTrans S hS U₀ h₁ h₂ h₃).app X =
      TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0
        ≫ (tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants S.X₁ (U₀ : Subgroup G)) 1).hom
        ≫ inflationMap (A := S.X₁)
            (show (X.unop.val : Subgroup G) ≤ (U₀ : Subgroup G) from fun _ ha => X.unop.property ha)
                1 :=
  rfl

/-- **The right coefficient natural transformation `f_V`** over `{V ≤ U₀}ᵒᵖ`:
the restriction of `finiteLayerSystemNatTrans S.f 1` (`TateFunctor.lean`) to the
trivializing subsystem, via whiskering with `(trivializingIncl U₀).op`. No new
naturality is required — this is the whiskering of an existing natural
transformation. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, right map f_V(1))
-- `@[implicit_reducible]`: a transparent wrapper — a whiskering `Functor.whiskerLeft
-- (trivializingIncl U₀).op (finiteLayerSystemNatTrans …)` of an existing natural
-- transformation.
@[implicit_reducible]
noncomputable def seamRightNatTrans :
    restrictedFiniteLayerSystem S.X₁ U₀ 1 ⟶ restrictedFiniteLayerSystem S.X₂ U₀ 1 :=
  Functor.whiskerLeft (trivializingIncl U₀).op
    (finiteLayerSystemNatTrans S.X₁ S.X₂ S.f 1)

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- Pointwise form of `seamConnectingNatTrans_comp_seamRightNatTrans`: at each
layer `V := X.unop.1 ≤ U₀`, the seam connecting composite followed by the right
coefficient map `f_V` is zero. Stated as an *explicit* equation (rather than via
defeq-`show`) so that the natural-transformation assembly stays `#print axioms`
clean. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, δ_V ≫ f_V = 0, pointwise)
-- blueprint.tex foundations:tate-les
-- Length (~48 lines): necessary — naturality of `f` past the inflation, then the `U₀`-layer
-- zero `δ ≫ f = 0` transported across `Ĥ¹ ≅ H¹`; the `calc` blocks only reassociate. No
-- general lemma to extract beyond `hzero`, which is specific to this seam; not circular.
theorem seamConnectingNatTrans_comp_seamRightNatTrans_app
    (X : ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ)
    (hVU₀ : ((X.unop.val : OpenNormalSubgroup G) : Subgroup G) ≤ (U₀ : Subgroup G)) :
    (TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0
        ≫ (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₁ (U₀ : Subgroup G)) 1).hom
          ≫ inflationMap (A := S.X₁) hVU₀ 1)
        ≫ (finiteLayerSystemNatTrans S.X₁ S.X₂ S.f 1).app
            (Opposite.op (X.unop.val : OpenNormalSubgroup G)) = 0 := by
  -- Commute the ordinary inflation `infl_{U₀→V}` past the coefficient map `f`
  -- using naturality of `finiteLayerSystemNatTrans`.
  have hnat : inflationMap (A := S.X₁) hVU₀ 1
        ≫ (finiteLayerSystemNatTrans S.X₁ S.X₂ S.f 1).app
            (Opposite.op (X.unop.val : OpenNormalSubgroup G))
      = (finiteLayerSystemNatTrans S.X₁ S.X₂ S.f 1).app (Opposite.op U₀)
        ≫ inflationMap (A := S.X₂) hVU₀ 1 :=
    (finiteLayerSystemNatTrans S.X₁ S.X₂ S.f 1).naturality (homOfLE X.unop.property).op
  -- The `U₀`-layer three-term composite `δ ≫ iso.hom ≫ f_{U₀}` is zero, from the
  -- Tate `δ_map` zero relation transported across the `Ĥ¹ ≅ H¹` comparison iso.
  have hzero : TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0
        ≫ (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₁ (U₀ : Subgroup G)) 1).hom
        ≫ (finiteLayerSystemNatTrans S.X₁ S.X₂ S.f 1).app (Opposite.op U₀) = 0 := by
    have hnat2 := TateCohomology.tateCohomologyFunctor_map_comp_isoGroupCohomology
      (fixedRepMap S.X₁ S.X₂ S.f (U₀ : Subgroup G)) 1
    have hz : TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0
        ≫ (tateCohomologyFunctor ((1 : ℕ) : ℤ)).map
            (fixedRepMap S.X₁ S.X₂ S.f (U₀ : Subgroup G)) = 0 :=
      TateCohomology.δ_map (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0
    rw [finiteLayerSystemNatTrans_app]
    simp only [Opposite.unop_op]
    -- goal: `δ ≫ iso_A.hom ≫ groupCohomology.map φ = 0`; use the comparison iso
    -- naturality (`hnat2`, via defeq-tolerant `congrArg`) then the Tate `δ_map` zero.
    calc TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0
            ≫ (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₁
                (U₀ : Subgroup G)) 1).hom
            ≫ (groupCohomology.functor ℤ (G ⧸ (U₀ : Subgroup G)) 1).map
                (fixedRepMap S.X₁ S.X₂ S.f (U₀ : Subgroup G))
        = TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0
            ≫ ((tateCohomologyFunctor ((1 : ℕ) : ℤ)).map
                  (fixedRepMap S.X₁ S.X₂ S.f (U₀ : Subgroup G))
               ≫ (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₂
                   (U₀ : Subgroup G)) 1).hom) :=
          congrArg _ hnat2.symm
      _ = 0 := by rw [reassoc_of% hz, zero_comp]
  rw [Category.assoc, Category.assoc, hnat]
  calc TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0
          ≫ (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₁
              (U₀ : Subgroup G)) 1).hom
          ≫ (finiteLayerSystemNatTrans S.X₁ S.X₂ S.f 1).app (Opposite.op U₀)
          ≫ inflationMap (A := S.X₂) hVU₀ 1
      = (TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0
          ≫ (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₁
              (U₀ : Subgroup G)) 1).hom
          ≫ (finiteLayerSystemNatTrans S.X₁ S.X₂ S.f 1).app (Opposite.op U₀))
          ≫ inflationMap (A := S.X₂) hVU₀ 1 := by
        rw [Category.assoc, Category.assoc]
    _ = 0 := by rw [hzero, zero_comp]

omit [TotallyDisconnectedSpace G] in
/-- **The composability/zero condition** `seamConnectingNatTrans ≫
seamRightNatTrans = 0` as natural transformations. Pointwise this is the seam
short-complex zero relation at the `U₀` layer (`TateCohomology.δ_map … 0`),
inflated to `V` and transported across the `Ĥ¹ ≅ H¹` comparison iso — matching
the middle-composite-zero of `seamLayerShortComplexPadic`'s untensored source.
Assembled from the pointwise `seamConnectingNatTrans_comp_seamRightNatTrans_app`
via `NatTrans.ext`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, δ_V ≫ f_V = 0)
-- blueprint.tex foundations:tate-les
theorem seamConnectingNatTrans_comp_seamRightNatTrans :
    seamConnectingNatTrans S hS U₀ h₁ h₂ h₃ ≫ seamRightNatTrans S U₀ = 0 := by
  apply NatTrans.ext
  funext X
  exact seamConnectingNatTrans_comp_seamRightNatTrans_app S hS U₀ h₁ h₂ h₃ X
    (fun _ ha => X.unop.property ha)

/-- **The seam `ShortComplex` of functors over `{V ≤ U₀}ᵒᵖ`.**

`X₁ = seamSourceConst` (the constant functor at `Ĥ⁰(G/U₀, A''^{U₀})`),
`X₂ = restrictedFiniteLayerSystem S.X₁ U₀ 1` (the middle `H¹` layer),
`X₃ = restrictedFiniteLayerSystem S.X₂ U₀ 1` (the right `H¹` layer),
`f = seamConnectingNatTrans`, `g = seamRightNatTrans`, with the composability
`zero` supplied by `seamConnectingNatTrans_comp_seamRightNatTrans`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)
-- blueprint.tex foundations:tate-les
-- `@[implicit_reducible]`: a transparent wrapper — `ShortComplex.mk` of the two known natural
-- transformations.
@[implicit_reducible]
noncomputable def seamFunctorShortComplex :
    ShortComplex (({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ ⥤ ModuleCat ℤ) :=
  ShortComplex.mk (seamConnectingNatTrans S hS U₀ h₁ h₂ h₃) (seamRightNatTrans S U₀)
    (seamConnectingNatTrans_comp_seamRightNatTrans S hS U₀ h₁ h₂ h₃)

/-- **The `⊗ ℤ_p` base-change of the seam `ShortComplex` of functors**, obtained by
whiskering with `ModuleCat.extendScalars (Int.castRingHom ℤ_[p])` on the right. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, p-part = layer LES ⊗ ℤ_p)
-- blueprint.tex foundations:tate-les
-- `@[implicit_reducible]`: a transparent wrapper — the image `ShortComplex.map` of
-- `seamFunctorShortComplex` under a whiskering functor.
@[implicit_reducible]
noncomputable def seamFunctorShortComplexPadic (p : ℕ) [Fact p.Prime] :
    ShortComplex (({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ ⥤ ModuleCat.{0} ℤ_[p]) :=
  -- v4.37.0-rc1: `ShortComplex.map` needs the whiskered functor to `PreservesZeroMorphisms`;
  -- `extendScalars` carries no `Additive` instance, so derive it from the adjunction
  -- `extendScalars ⊣ restrictScalars` (the right adjoint `restrictScalars` IS `Additive`).
  -- The whiskered functor's `Additive`→`PreservesZeroMorphisms` then synthesizes.
  haveI : (ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℤ_[p])).Additive :=
    (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom ℤ_[p])).left_adjoint_additive
  (seamFunctorShortComplex S hS U₀ h₁ h₂ h₃).map
    ((CategoryTheory.Functor.whiskeringRight _ _ _).obj
      (ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℤ_[p])))

/-- Generic helper: for an iso `e : X ≅ Y` in `ModuleCat ℤ` and morphisms
`a : W ⟶ X`, `b : W' ⟶ X` with the same image in `X`, post-composition with the
iso `e.hom` preserves image agreement. Used to strip the `Ĥ¹ ≅ H¹` comparison iso
off both sources of the seam image factorization. -/
private theorem range_comp_iso_eq {W W' X Y : ModuleCat ℤ} (a : W ⟶ X) (b : W' ⟶ X)
    (e : X ≅ Y) (h : LinearMap.range a.hom = LinearMap.range b.hom) :
    LinearMap.range (a ≫ e.hom).hom = LinearMap.range (b ≫ e.hom).hom := by
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.range_comp, LinearMap.range_comp, h]

omit [TotallyDisconnectedSpace G] in
/-- **The `Ĥ⁰`-source deflation `d` (`layerDeflationTateZero`) is surjective.**
Directly `tateProfiniteTransition_zero_surjective` at coefficients `A'' = S.X₃`.
This is the property that makes the change-of-group `δ`-square
`δ_V = d ≫ (δ_{U₀} ≫ tateInflationMapH1)` collapse, on the level of images, to
the parent `range` identity `tateδ_tateInflationMapH1_range_eq_layerδ`
(`range (f ∘ d) = range f` when `d` is onto). -/
-- blueprint.tex profinite-cohom:topology (i) (degree-0 deflation onto)
theorem layerDeflationTateZero_surjective
    (V : ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ)
    (hVU₀ : (V.unop.val : Subgroup G) ≤ (U₀ : Subgroup G)) :
    Function.Surjective (layerDeflationTateZero S U₀ V hVU₀) :=
  tateProfiniteTransition_zero_surjective S.X₃ hVU₀

omit [TotallyDisconnectedSpace G] in
/-- **The `Ĥ⁰`-source deflation `d` has full range** (`LinearMap.range d.hom = ⊤`).
This is the `LinearMap.range … = ⊤` reformulation of `layerDeflationTateZero_surjective`,
the exact shape consumed by `LinearMap.range_comp_of_range_eq_top` when collapsing the
change-of-group `δ`-square `δ_V = d ≫ (δ_{U₀} ≫ tateInflationMapH1)` to the parent
`range` identity `tateδ_tateInflationMapH1_range_eq_layerδ`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, source id)
-- blueprint.tex profinite-cohom:topology (ii)
theorem layerDeflationTateZero_range_eq_top
    (V : ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ)
    (hVU₀ : (V.unop.val : Subgroup G) ≤ (U₀ : Subgroup G)) :
    LinearMap.range (layerDeflationTateZero S U₀ V hVU₀).hom = ⊤ :=
  LinearMap.range_eq_top.2 (layerDeflationTateZero_surjective S U₀ V hVU₀)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Ordinary group-cohomology change-of-group `δ`-square for `layerQuot`**
(degrees `0 → 1`). This is the pure group-cohomology core underlying the Tate
bridge of `layerCogTauThree_tateδ_eq_deflation_comp` (route step 2): the
finite-layer inflation `inflationMap` (`= groupCohomology.map (layerQuot hVU₀)
(fixedIncl hVU₀)`, `FiniteLayers.lean:120`) commutes with the ordinary
connecting map `les_δ` of the two fixed-point SES's — the `U₀`-layer SES over
`G ⧸ U₀` and the `V`-layer SES over `G ⧸ V`. A direct instance of
`TateCohomology.map_comm_δ` for the group hom `f = layerQuot hVU₀`, the
coefficient inclusions `φ = fixedIncl hVU₀`, at `(i,j) = (0,1)`; the two
coefficient squares commute on underlying elements (`Subtype.ext rfl`).

The remaining work of `layerCogTauThree_tateδ_eq_deflation_comp` is to conjugate
THIS ordinary square through the Tate/ordinary seam comparison isos
(`tateCohomologyIsoGroupCohomology`), where the degree-1 target leg becomes
`tateInflationMapH1` by definition and the degree-0 source leg carries the
norm-cokernel (modified `Ĥ⁰`) asymmetry (bridged via the `-1 → 0` model
`tateδ_comp_deflationTateZero_eq`). -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)
-- blueprint.tex foundations:tate-les
theorem layerInflationMap_comm_δ
    (V : ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ)
    (hVU₀ : (V.unop.val : Subgroup G) ≤ (U₀ : Subgroup G)) :
    inflationMap (A := S.X₃) hVU₀ 0
        ≫ groupCohomology.δ
            (layerShortExact S hS U₀ h₁ h₂ h₃ V.unop.val V.unop.property) 0 1 rfl
      = groupCohomology.δ
            (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0 1 rfl
        ≫ inflationMap (A := S.X₁) hVU₀ 1 :=
  TateCohomology.map_comm_δ (layerQuot hVU₀)
    (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl)
    (layerShortExact S hS U₀ h₁ h₂ h₃ V.unop.val V.unop.property)
    (fixedIncl hVU₀) (fixedIncl hVU₀) (fixedIncl hVU₀)
    (by rfl)
    (by rfl)
    0 1 rfl

omit [TotallyDisconnectedSpace G] in
/-- **The genuine cross-group degree-0/1 `δ`-compatibility core** (Step 3 of the
assembly of `layerδ_eq_deflation_comp`). Over the single group `G ⧸ V`, the
degree-0 `Ĥ⁰`-source functor map of the change-of-group morphism `Φ.τ₃`
(`= fixedInflHom S.X₃`) followed by the Tate boundary of the *inflated* `U₀`-layer
SES equals the `Ĥ⁰`-source deflation `d = layerDeflationTateZero` (`V → U₀`),
followed by the fixed-layer boundary `δ_{U₀}`, the degree-1 Tate inflation
`tateInflationMapH1` (`U₀ → V`), and the degree-1 target bridge
`β₁ = Ĥ¹(Φ.τ₁)`.

This is where the deflation `d` genuinely enters — through the boundary maps /
inflation of the `U₀`-layer SES across `layerQuot`, *not* as a factor of the iso
`Ĥ⁰(Φ.τ₃)`. It packages the deep degree-0 change-of-group content (the
identity-vs-norm asymmetry documented in
`CFT/ClassFormations/DegreeZeroFlexibility.lean`) as a stand-alone obligation;
the surrounding assembly `layerδ_eq_deflation_comp` reduces to it by
`tateδ_naturality` for `Φ = layerCogSESHom` plus cancellation of the target
bridge iso `β₁ = Ĥ¹(Φ.τ₁)`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)
-- blueprint.tex foundations:tate-les
theorem layerCogTauThree_tateδ_eq_deflation_comp
    (V : ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ)
    (hVU₀ : (V.unop.val : Subgroup G) ≤ (U₀ : Subgroup G)) :
    (_root_.tateCohomologyFunctor (0 : ℤ)).map
          (layerCogSESHom S U₀ h₁ h₂ h₃ hVU₀).τ₃
        ≫ TateCohomology.δ (layerInflSES_shortExact S U₀ hS h₁ h₂ h₃ hVU₀) 0
      = (layerDeflationTateZero S U₀ V hVU₀
            ≫ (TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0
                ≫ tateInflationMapH1 (A := S.X₁) hVU₀))
          ≫ (_root_.tateCohomologyFunctor (1 : ℤ)).map
              (layerCogSESHom S U₀ h₁ h₂ h₃ hVU₀).τ₁ := by
  -- **Route (recon's recommended path).** The genuine degree-0/1 change-of-group
  -- content now lives in the *pure* seam square `layerδ_eq_deflation_comp` (`(*)`,
  -- proved directly from the general finite-group deflate–boundary–inflate lemma
  -- `tateδ_comp_deflationTateZero_inflation`). This deliverable is recovered from
  -- `(*)` by the naturality of the Tate connecting map `tateδ` for the
  -- change-of-group iso `Φ = layerCogSESHom` of the `V`-layer SES into the
  -- inflation of the `U₀`-layer SES. (`0 + 1` and `1` are defeq.)
  have nat := TateCohomology.δ_naturality
    (layerShortExact S hS U₀ h₁ h₂ h₃ V.unop.val V.unop.property)
    (layerInflSES_shortExact S U₀ hS h₁ h₂ h₃ hVU₀)
    (layerCogSESHom S U₀ h₁ h₂ h₃ hVU₀) 0
  rw [← nat, layerδ_eq_deflation_comp S hS U₀ h₁ h₂ h₃ V hVU₀]
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Tate-level image factorization of the seam connecting map** (the genuine
cohomological core). At each layer `V ≤ U₀`, the `Ĥ⁰`-source Tate boundary at the
fixed layer `G/U₀`, inflated up to `G/V` via the Tate `Ĥ¹`-inflation
`tateInflationMapH1`, has the SAME image in `Ĥ¹(G/V, A'^V)` as the layer-`V`
Tate boundary `δ_V`. Both are submodules of `Ĥ¹(G/V, A'^V)`; only the *image*
agreement of the two sources is asserted (no section).

This is the finite-layer analog of the group-level
`tateProfiniteδPSeam_factorsThroughFixedLayer`: since `A''` is fixed by `U₀`, the
untwisted `Ĥ⁰` source is the same finite quotient at both layers, so `δ_V` and
`infl_{U₀→V} ∘ δ_{U₀}` differ only by the image-preserving deflation on the `Ĥ⁰`
quotient source, hence have equal images. Now reduced (via
`layerδ_eq_deflation_comp` + `layerDeflationTateZero` surjectivity) to the exact
morphism square, whose proof is deferred to
`profinite-cohom-16-6-4-2-1-3-1-1-1-1-1-2-1`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)
-- blueprint.tex foundations:tate-les
theorem tateδ_tateInflationMapH1_range_eq_layerδ
    (V : ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ)
    (hVU₀ : (V.unop.val : Subgroup G) ≤ (U₀ : Subgroup G)) :
    LinearMap.range
        ((TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0
            ≫ tateInflationMapH1 (A := S.X₁) hVU₀).hom)
      = LinearMap.range
          (TateCohomology.δ
            (layerShortExact S hS U₀ h₁ h₂ h₃ V.unop.val V.unop.property) 0).hom := by
  -- `δ_V = d ≫ (δ_{U₀} ≫ infl)` with `d = layerDeflationTateZero` SURJECTIVE, so
  -- `range δ_V = range (d ≫ (δ_{U₀} ≫ infl)) = range (δ_{U₀} ≫ infl)`
  -- (`range (g ∘ d) = g '' (range d) = g '' ⊤ = range g`).
  rw [layerδ_eq_deflation_comp S hS U₀ h₁ h₂ h₃ V hVU₀]
  simp only [ModuleCat.hom_comp]
  exact (LinearMap.range_comp_of_range_eq_top _
    (layerDeflationTateZero_range_eq_top S U₀ V hVU₀)).symm

omit [TotallyDisconnectedSpace G] in
theorem seamConnectingNatTrans_app_range_eq_layerδ
    (V : ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ) :
    LinearMap.range ((seamConnectingNatTrans S hS U₀ h₁ h₂ h₃).app V).hom
      = LinearMap.range
          (TateCohomology.δ
              (layerShortExact S hS U₀ h₁ h₂ h₃ V.unop.val V.unop.property) 0
            ≫ (tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants S.X₁ (V.unop.val : Subgroup G)) 1).hom).hom := by
  have hVU₀ : (V.unop.val : Subgroup G) ≤ (U₀ : Subgroup G) := fun _ ha => V.unop.property ha
  -- Comparison-iso/inflation compatibility: `tateInflationMapH1` is, by
  -- definition, the ordinary `H¹`-inflation conjugated by the `Ĥ¹ ≅ H¹` iso, so
  -- `iso_{U₀}.hom ≫ infl_{U₀→V}` and `tateInflationMapH1 ≫ iso_V.hom` agree.
  have key : tateInflationMapH1 (A := S.X₁) hVU₀
        ≫ (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₁
            (V.unop.val : Subgroup G)) 1).hom
      = (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₁ (U₀ : Subgroup G)) 1).hom
        ≫ inflationMap (A := S.X₁) hVU₀ 1 := by
    rw [tateInflationMapH1, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- Rewrite the evaluated seam connecting map as `(δ_{U₀} ≫ tateInflationMapH1) ≫ iso_V.hom`.
  have happ : (seamConnectingNatTrans S hS U₀ h₁ h₂ h₃).app V
      = (TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0
          ≫ tateInflationMapH1 (A := S.X₁) hVU₀)
        ≫ (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₁
            (V.unop.val : Subgroup G)) 1).hom := by
    rw [seamConnectingNatTrans_app, Category.assoc, key]
  -- Both images are the `iso_V.hom`-pushforward of a Tate-level image; since
  -- `iso_V.hom` is an iso, image agreement reduces to the Tate-level factorization.
  rw [happ]
  exact range_comp_iso_eq _ _ _
    (tateδ_tateInflationMapH1_range_eq_layerδ S hS U₀ h₁ h₂ h₃ V hVU₀)

omit [TotallyDisconnectedSpace G] in
-- Length (~46 lines): necessary — levelwise exactness at each `V` from the layer Tate LES
-- (`tateδ_tateInflationMapH1_range_eq_layerδ` supplies the image of `δ_V`), plus the
-- `Ĥ¹ ≅ H¹` transport; no further general lemma, not circular.
theorem seamFunctorShortComplex_exact
    (V : ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ) :
    ((seamFunctorShortComplex S hS U₀ h₁ h₂ h₃).map
      ((CategoryTheory.evaluation _ _).obj V)).Exact := by
  -- All objects/indices are written in the `Rep.quotientToInvariants`/`↑(1:ℕ)` form so that the
  -- composites `dV ≫ iso1V.hom` etc. are *syntactically* well-typed (the raw
  -- `TateCohomology.δ` uses the defeq `(S.map …).Xᵢ` / `0+1` form).
  set iso1V := tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₁
      (V.unop.val : Subgroup G)) 1
    with hiso1V
  set iso2V := tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₂
      (V.unop.val : Subgroup G)) 1
    with hiso2V
  set dV : tateCohomology (Rep.quotientToInvariants S.X₃ (V.unop.val : Subgroup G)) 0
        ⟶ tateCohomology (Rep.quotientToInvariants S.X₁ (V.unop.val : Subgroup G)) ((1 : ℕ) : ℤ) :=
    TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ V.unop.val V.unop.property) 0 with hdV
  set Lg : tateCohomology (Rep.quotientToInvariants S.X₁ (V.unop.val : Subgroup G)) ((1 : ℕ) : ℤ)
        ⟶ tateCohomology (Rep.quotientToInvariants S.X₂ (V.unop.val : Subgroup G)) ((1 : ℕ) : ℤ) :=
    (tateCohomologyFunctor ((1 : ℕ) : ℤ)).map
      (fixedRepMap S.X₁ S.X₂ S.f (V.unop.val : Subgroup G)) with hLg
  -- Layer Tate exactness `Ĥ⁰(A''^V) --dV--> Ĥ¹(A'^V) --Lg--> Ĥ¹(A^V)` (defeq recast).
  have hlayer : (ShortComplex.mk dV Lg
      (TateCohomology.δ_map (layerShortExact S hS U₀ h₁ h₂ h₃ V.unop.val V.unop.property) 0)).Exact
          :=
    seamLayerTate_exact₁_all S hS U₀ h₁ h₂ h₃ V.unop.val V.unop.property
  set g : (restrictedFiniteLayerSystem S.X₁ U₀ 1).obj V ⟶
      (restrictedFiniteLayerSystem S.X₂ U₀ 1).obj V :=
    (seamRightNatTrans S U₀).app V with hg
  -- Comparison-iso naturality `Lg ≫ iso2V.hom = iso1V.hom ≫ g` (`f_V^Tate` ↔ `f_V^H`).
  have hrel : Lg ≫ iso2V.hom = iso1V.hom ≫ g :=
    TateCohomology.tateCohomologyFunctor_map_comp_isoGroupCohomology
      (fixedRepMap S.X₁ S.X₂ S.f (V.unop.val : Subgroup G)) 1
  have hzero : dV ≫ Lg = 0 :=
    TateCohomology.δ_map (layerShortExact S hS U₀ h₁ h₂ h₃ V.unop.val V.unop.property) 0
  have hz : (dV ≫ iso1V.hom) ≫ g = 0 :=
    calc (dV ≫ iso1V.hom) ≫ g = dV ≫ (iso1V.hom ≫ g) := Category.assoc _ _ _
      _ = dV ≫ (Lg ≫ iso2V.hom) := congrArg (dV ≫ ·) hrel.symm
      _ = (dV ≫ Lg) ≫ iso2V.hom := (Category.assoc _ _ _).symm
      _ = 0 := by rw [hzero, zero_comp]
  set M : ShortComplex (ModuleCat ℤ) :=
    ShortComplex.mk (dV ≫ iso1V.hom) g hz with hM
  have hMexact : M.Exact := by
    refine ShortComplex.exact_of_iso ?_ hlayer
    refine ShortComplex.isoMk (Iso.refl _) iso1V iso2V ?_ ?_
    · exact Category.id_comp _
    · exact hrel.symm
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  change LinearMap.range ((seamConnectingNatTrans S hS U₀ h₁ h₂ h₃).app V).hom
      = LinearMap.ker g.hom
  rw [seamConnectingNatTrans_app_range_eq_layerδ S hS U₀ h₁ h₂ h₃ V]
  exact hMexact.moduleCat_range_eq_ker

omit [TotallyDisconnectedSpace G] in
/-- **Pointwise exactness of the `⊗ ℤ_p` seam short complex of functors.**

For every `V`, evaluating `seamFunctorShortComplexPadic` at `V` yields an `.Exact`
short complex in `ModuleCat ℤ_[p]`, the `⊗ ℤ_p` base-change of the layerwise
ordinary Tate exactness `seamLayerTatePadic_exact₁_all`, matched via the
finite-layer fixed-layer factorization `im (infl_{U₀→V} ∘ δ_{U₀}) = ker f_V`.
Deferred to `profinite-cohom-16-6-4-2-1-3-1`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)
-- blueprint.tex foundations:tate-les
theorem seamFunctorShortComplexPadic_exact (p : ℕ) [Fact p.Prime]
    (V : ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ) :
    ((seamFunctorShortComplexPadic S hS U₀ h₁ h₂ h₃ p).map
      ((CategoryTheory.evaluation _ _).obj V)).Exact := by
  -- `⊗ ℤ_p` seam functor short complex, evaluated at `V`, is the `⊗ ℤ_p`
  -- base-change of the untensored evaluated seam functor short complex: this is
  -- `ShortComplex.map_comp` together with the (definitional) functor identity
  -- `whiskeringRight F ⋙ evaluation V = evaluation V ⋙ F`. Exactness is then the
  -- flatness transport `extendScalarsPadic_map_exact` of `seamFunctorShortComplex_exact`.
  have hEq :
      (seamFunctorShortComplexPadic S hS U₀ h₁ h₂ h₃ p).map
          ((CategoryTheory.evaluation _ _).obj V)
        = ((seamFunctorShortComplex S hS U₀ h₁ h₂ h₃).map
            ((CategoryTheory.evaluation _ _).obj V)).map
            (ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℤ_[p])) := rfl
  rw [hEq]
  exact extendScalarsPadic_map_exact p (seamFunctorShortComplex_exact S hS U₀ h₁ h₂ h₃ V)

omit [TotallyDisconnectedSpace G] in
/-- **Exactness of the `⊗ ℤ_p` seam short complex after taking the filtered
colimit over `{V ≤ U₀}ᵒᵖ`.**

Applying AB5 filtered-colimit exactness (`colim_mapShortComplex_exact`,
`FilteredColimitExact.lean`) to the seam short complex of functors
`seamFunctorShortComplexPadic`, with the levelwise-exactness hypothesis supplied
by `seamFunctorShortComplexPadic_exact`. The index category
`({V // V ≤ U₀})ᵒᵖ` is the same filtered shape used for the pos-degree
`restrictedFiniteLayerSystem` colimits (cf. `TateLES.lean`); `colim` is taken at
universe `0` (both `J` and `ModuleCat.{0} ℤ_[p]` live at `Type 0`). This is
Step 1 of the H¹(G,A')(p) colimit assembly (`profinite-cohom-16-6-4-3`); it
inherits the single tagged `sorry` of `seamFunctorShortComplexPadic_exact`
(deferred to `profinite-cohom-16-6-4-2-1-3-1`). -/
-- blueprint.tex profinite-cohom:colim
-- blueprint.tex profinite-cohom:colim-p-primary
theorem seamColimShortComplexPadic_exact (p : ℕ) [Fact p.Prime] :
    ((seamFunctorShortComplexPadic S hS U₀ h₁ h₂ h₃ p).map
        (colim (J := ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ)
          (C := ModuleCat.{0} ℤ_[p]))).Exact := by
  have : IsCofiltered {V : OpenNormalSubgroup G // V ≤ U₀} :=
    inferInstanceAs (IsCofiltered ↥(Set.Iic U₀))
  have : IsFiltered ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ := inferInstance
  exact colim_mapShortComplex_exact (seamFunctorShortComplexPadic S hS U₀ h₁ h₂ h₃ p)
    (seamFunctorShortComplexPadic_exact S hS U₀ h₁ h₂ h₃ p)

/-! ### Step 2: transport the middle/right colimit objects and the right map to `H¹(G,·)(p)`

`profinite-cohom-16-6-4-3-2`. The filtered colimit over `{V ≤ U₀}ᵒᵖ` of the
`⊗ ℤ_p` seam short complex has middle object
`colim (restrictedFiniteLayerSystem S.X₁ U₀ 1 ⋙ extendScalars)` and right object
the same for `S.X₂`; via the transfer bridge `tateProfinitePadicPosColimIso`
(TateConnecting.lean) these are identified with the profinite `p`-primary objects
`H¹(G, A')(p) = tateProfinitePadic S.X₁ p 1` and `H¹(G, A)(p)`. The colimit right
map is the colimit of the base-changed layer coefficient maps `f_V(p)`, which under
those identifications is exactly the profinite coefficient map
`f(p) = tateProfinitePadicMap S.X₁ S.X₂ S.f p 1` (map-side naturality
`tateProfinitePadicPosColimIso_hom_naturality`). Step 3 handles the LEFT
(connecting) object/map identification. -/

/-- **The `⊗ ℤ_p` seam short complex after taking the filtered colimit over
`{V ≤ U₀}ᵒᵖ`**, as a bare `ShortComplex (ModuleCat ℤ_[p])`. Exactness is
`seamColimShortComplexPadic_exact`. -/
-- blueprint.tex profinite-cohom:colim
-- blueprint.tex profinite-cohom:colim-p-primary
noncomputable abbrev seamColimShortComplexPadic (p : ℕ) [Fact p.Prime] :
    ShortComplex (ModuleCat.{0} ℤ_[p]) :=
  (seamFunctorShortComplexPadic S hS U₀ h₁ h₂ h₃ p).map
    (colim (J := ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ) (C := ModuleCat.{0} ℤ_[p]))

omit [TotallyDisconnectedSpace G] in
/-- The left map of the colimit seam short complex is the colimit of the base-changed seam
connecting transformation. -/
-- blueprint.tex profinite-cohom:colim
theorem seamColimShortComplexPadic_f (p : ℕ) [Fact p.Prime] :
    (seamColimShortComplexPadic S hS U₀ h₁ h₂ h₃ p).f =
      colimMap (Functor.whiskerRight (seamConnectingNatTrans S hS U₀ h₁ h₂ h₃)
        (ModuleCat.extendScalars (Int.castRingHom ℤ_[p]))) :=
  rfl

/-- **Middle-object transport.** The middle object of the colimit seam short
complex `colim (restrictedFiniteLayerSystem S.X₁ U₀ 1 ⋙ extendScalars)` is
identified with the profinite `p`-primary object `H¹(G, A')(p) =
tateProfinitePadic S.X₁ p 1` via the (inverse of the) transfer bridge. -/
-- blueprint.tex profinite-cohom:colim
-- blueprint.tex profinite-cohom:colim-p-primary
-- `@[implicit_reducible]`: a transparent wrapper — an iso relabel, the `.symm` of
-- `tateProfinitePadicPosColimIso`.
@[implicit_reducible]
noncomputable def seamColimMiddleIsoPadic (p : ℕ) [Fact p.Prime] :
    (seamColimShortComplexPadic S hS U₀ h₁ h₂ h₃ p).X₂ ≅ tateProfinitePadic S.X₁ p 1 :=
  (tateProfinitePadicPosColimIso S.X₁ U₀ p 1 (by norm_num)).symm

/-- **Right-object transport.** The right object of the colimit seam short
complex `colim (restrictedFiniteLayerSystem S.X₂ U₀ 1 ⋙ extendScalars)` is
identified with the profinite `p`-primary object `H¹(G, A)(p) =
tateProfinitePadic S.X₂ p 1` via the (inverse of the) transfer bridge. -/
-- blueprint.tex profinite-cohom:colim
-- blueprint.tex profinite-cohom:colim-p-primary
-- `@[implicit_reducible]`: a transparent wrapper — an iso relabel, the `.symm` of
-- `tateProfinitePadicPosColimIso`.
@[implicit_reducible]
noncomputable def seamColimRightIsoPadic (p : ℕ) [Fact p.Prime] :
    (seamColimShortComplexPadic S hS U₀ h₁ h₂ h₃ p).X₃ ≅ tateProfinitePadic S.X₂ p 1 :=
  (tateProfinitePadicPosColimIso S.X₂ U₀ p 1 (by norm_num)).symm

omit [TotallyDisconnectedSpace G] in
/-- **Right-map transport.** Under the middle/right transfer identifications, the
colimit seam right map (the colimit of the base-changed layer coefficient maps
`f_V(p)`) becomes the profinite `p`-primary coefficient map
`f(p) = tateProfinitePadicMap S.X₁ S.X₂ S.f p 1` on
`H¹(G, A')(p) → H¹(G, A)(p)`. This is the map-side half of the transfer bridge,
`tateProfinitePadicPosColimIso_hom_naturality`, with `i = 1`; recall
`tateProfinitePadicMap A B f p i = (⊗ ℤ_p)(tateProfiniteMap A B f i)` and the
seam right map is `whiskerRight seamRightNatTrans (⊗ ℤ_p)` colimited, i.e. the
RHS of the naturality lemma. -/
-- blueprint.tex profinite-cohom:colim
-- blueprint.tex profinite-cohom:colim-p-primary
theorem seamColimShortComplexPadic_g_naturality (p : ℕ) [Fact p.Prime] :
    tateProfinitePadicMap S.X₁ S.X₂ S.f p 1
        ≫ (tateProfinitePadicPosColimIso S.X₂ U₀ p 1 (by norm_num)).hom
      = (tateProfinitePadicPosColimIso S.X₁ U₀ p 1 (by norm_num)).hom
        ≫ (seamColimShortComplexPadic S hS U₀ h₁ h₂ h₃ p).g :=
  -- The seam colimit `g` is definitionally `colimMap (whiskerRight seamRightNatTrans
  -- (⊗ℤ_p))` and `seamRightNatTrans = whiskerLeft (trivializingIncl U₀).op
  -- (finiteLayerSystemNatTrans S.f 1)`, so this is exactly the map-side transfer
  -- naturality with `i = 1` (`f(p) = (⊗ℤ_p)(tateProfiniteMap)` by definition).
  tateProfinitePadicPosColimIso_hom_naturality S.X₁ S.X₂ S.f U₀ p 1 (by norm_num)

omit [TotallyDisconnectedSpace G] in
/-- **Right-map transport** (isomorphism form). Under the middle/right transfer
identifications `seamColimMiddleIsoPadic`/`seamColimRightIsoPadic`, the colimit
seam right map `g` becomes the profinite `p`-primary coefficient map
`f(p) = tateProfinitePadicMap S.X₁ S.X₂ S.f p 1` on `H¹(G, A')(p) → H¹(G, A)(p)`. -/
-- blueprint.tex profinite-cohom:colim
-- blueprint.tex profinite-cohom:colim-p-primary
theorem seamColimShortComplexPadic_g_eq (p : ℕ) [Fact p.Prime] :
    (seamColimShortComplexPadic S hS U₀ h₁ h₂ h₃ p).g
      = (seamColimMiddleIsoPadic S hS U₀ h₁ h₂ h₃ p).hom
        ≫ tateProfinitePadicMap S.X₁ S.X₂ S.f p 1
        ≫ (seamColimRightIsoPadic S hS U₀ h₁ h₂ h₃ p).inv := by
  have hnat := seamColimShortComplexPadic_g_naturality S hS U₀ h₁ h₂ h₃ p
  simp only [seamColimMiddleIsoPadic, seamColimRightIsoPadic, Iso.symm_hom, Iso.symm_inv]
  calc (seamColimShortComplexPadic S hS U₀ h₁ h₂ h₃ p).g
      = (tateProfinitePadicPosColimIso S.X₁ U₀ p 1 (by norm_num)).inv
          ≫ (tateProfinitePadicPosColimIso S.X₁ U₀ p 1 (by norm_num)).hom
          ≫ (seamColimShortComplexPadic S hS U₀ h₁ h₂ h₃ p).g := by
        rw [Iso.inv_hom_id_assoc]
    _ = _ := by rw [← hnat]

/-! ### Step 3: connecting-map image identification + final exact seam triple

`profinite-cohom-16-6-4-3-3`. Assembles the parent's headline lemma: exactness of
`Ĥ⁰(G,A'')(p) --δ_p--> H¹(G,A')(p) --f(p)--> H¹(G,A)(p)` with
`δ_p = tateProfiniteδPSeam`. The genuinely hard content is the LEFT (connecting)
image identification `im(tateProfiniteδPSeam) = im(colim_V δ_V(p))`, isolated as
`tateProfiniteδPSeam_range_eq_seamColim` (proof deferred to
`profinite-cohom-16-6-4-3-3-1`); the surrounding assembly — transporting the
Step-1 colimit exactness through the Step-2 middle/right identifications and
reducing exactness at the middle spot to a range equality — is discharged here
and machine-checked. -/

/-- Precomposing a `ModuleCat` map by a surjection does not change its range. -/
private theorem range_precomp_surj {R : Type*} [Ring R] {W X Y : ModuleCat.{0} R}
    {a : W ⟶ X} {b : X ⟶ Y} (ha : Function.Surjective a.hom) :
    LinearMap.range (a ≫ b).hom = LinearMap.range b.hom := by
  rw [ModuleCat.hom_comp, LinearMap.range_comp, LinearMap.range_eq_top.2 ha, Submodule.map_top]

/-- The colimit leg of a constant functor over a connected index category is an iso. -/
private theorem isIso_colimit_ι_const {J : Type*} [Category J] [IsConnected J]
    {C : Type*} [Category C] (X : C) [HasColimit ((Functor.const J).obj X)] (j : J) :
    IsIso (colimit.ι ((Functor.const J).obj X) j) := by
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit ((Functor.const J).obj X)) (isColimitConstCocone J X) j
  have : IsIso ((colimit.cocone _).ι.app j
      ≫ (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
          (isColimitConstCocone J X)).hom) := by
    rw [h, constCocone_ι, NatTrans.id_app]
    exact IsIso.id _
  exact IsIso.of_isIso_comp_right ((colimit.cocone _).ι.app j)
    (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) (isColimitConstCocone _ _)).hom

/-- The colimit leg of a functor isomorphic to a constant one, over a connected index
category, is an iso. -/
private theorem isIso_colimit_ι_of_iso_const {J : Type*} [Category J] [IsConnected J]
    {C : Type*} [Category C] {F : J ⥤ C} {X : C} (e : F ≅ (Functor.const J).obj X)
    [HasColimit F] [HasColimit ((Functor.const J).obj X)] (j : J) :
    IsIso (colimit.ι F j) := by
  have := isIso_colimit_ι_const X j
  have : IsIso (colimit.ι F j ≫ colimMap e.hom) := by
    rw [ι_colimMap]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (colimMap e.hom)

omit [TotallyDisconnectedSpace G] in
/-- **LEFT (connecting-map) image identification.** The image of the `p`-only
seam boundary `tateProfiniteδPSeam` equals the image of the colimit seam
connecting map `colim_V δ_V(p)` (transported to `H¹(G,A')(p)` via the Step-2
middle identification `seamColimMiddleIsoPadic`).

Route (deferred to `profinite-cohom-16-6-4-3-3-1`):
* `tateProfiniteδPSeam` factors as `(⊗ℤ_p)(π₃ U₀) ≫ (⊗ℤ_p)(δPSeamFixedLayer)`
  (`tateProfiniteδPSeam_factorsThroughFixedLayer`);
* the finite-layer `δ_V` is the inflation of the fixed-layer boundary `δ_{U₀}`
  (constant source `seamSourceConst`), so the colimit over `V ≤ U₀` of `δ_V(p)`
  has image = that of the single fixed-layer boundary composed with
  `colimit.ι … U₀`;
* surjectivity of the limit projection `π₃ U₀`
  (`tateProfiniteπP_seam_source_surjective`) makes the two images coincide. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0)
-- blueprint.tex profinite-cohom:colim
-- blueprint.tex profinite-cohom:colim-p-primary
-- Length (~85 lines): extracted `range_precomp_surj` and `isIso_colimit_ι_of_iso_const` (a
-- colimit leg of a functor iso to a constant one over a connected index is an iso), and the
-- goal-restating `change` blocks are replaced by the API lemmas `seamConnectingNatTrans_app`,
-- `seamColimShortComplexPadic_f`. What remains is specific to this seam (fixed-layer
-- factorisation through `π₃`, the colimit-leg identities `hcolimι`/`hℤ`/`hkey` at `U₀`), each in
-- the local `U₀`-leg spelling. Not circular: it consumes
-- `tateProfiniteδPSeam_factorsThroughFixedLayer` and the transfer iso.
theorem tateProfiniteδPSeam_range_eq_seamColim
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (p : ℕ) [Fact p.Prime] :
    LinearMap.range (tateProfiniteδPSeam S hS U₀ h₁ h₂ h₃ p).hom
      = LinearMap.range
          ((seamColimShortComplexPadic S hS U₀ h₁ h₂ h₃ p).f
            ≫ (seamColimMiddleIsoPadic S hS U₀ h₁ h₂ h₃ p).hom).hom := by
  -- STEP A: `range δ_p = range (⊗ℤ_p)(δPSeamFixedLayer)` via surjectivity of the
  -- limit projection `π₃` after `⊗ ℤ_p`.
  have hA : LinearMap.range (tateProfiniteδPSeam S hS U₀ h₁ h₂ h₃ p).hom
      = LinearMap.range ((ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
          (tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃)).hom := by
    conv_lhs => rw [tateProfiniteδPSeam_factorsThroughFixedLayer]
    exact range_precomp_surj (tateProfiniteπP_seam_source_surjective S.X₃ p U₀)
  -- STEP B: `range RHS = range (⊗ℤ_p)(δPSeamFixedLayer)` via the constant-source
  -- colimit `ι` at `U₀`, which is an isomorphism (hence surjective).
  -- The colimit `ι` composed with `RHS` equals `(⊗ℤ_p)(δPSeamFixedLayer)`.
  have hcolimι :
      colimit.ι (restrictedFiniteLayerSystem S.X₁ U₀ 1
          ⋙ ModuleCat.extendScalars (Int.castRingHom ℤ_[p]))
          (Opposite.op (⟨U₀, le_rfl⟩ : {V : OpenNormalSubgroup G // V ≤ U₀}))
        ≫ (tateProfinitePadicPosColimIso S.X₁ U₀ p 1 (by norm_num)).inv
      = (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
          (colimit.ι (restrictedFiniteLayerSystem S.X₁ U₀ 1)
              (Opposite.op (⟨U₀, le_rfl⟩ : {V : OpenNormalSubgroup G // V ≤ U₀}))
            ≫ (Functor.Final.colimitIso (trivializingIncl U₀).op
                  (finiteLayerSystem S.X₁ 1)).hom
            ≫ eqToHom (tateProfinite_of_pos S.X₁ 1 (by norm_num)).symm) := by
    rw [tateProfinitePadicPosColimIso]
    simp only [Iso.trans_inv, Functor.mapIso_symm, Iso.symm_inv,
      eqToIso.inv, Category.assoc, Int.toNat_one]
    rw [ι_preservesColimitIso_inv_assoc, Functor.map_comp, Functor.map_comp, eqToHom_map]
    simp only [Functor.mapIso_hom]
  -- The `ℤ`-level identity: the constant-source connecting map at `U₀`, followed
  -- by the restricted colimit leg and the finality/transfer identifications,
  -- equals the fixed-layer boundary `δPSeamFixedLayer`. The `U₀ ≤ U₀` inflation
  -- is the identity, and `colimit.ι restricted j₀ ≫ Final.colimitIso.hom` is the
  -- full inflation-colimit leg at `U₀`.
  have hℤ :
      (seamConnectingNatTrans S hS U₀ h₁ h₂ h₃).app
          (Opposite.op (⟨U₀, le_rfl⟩ : {V : OpenNormalSubgroup G // V ≤ U₀}))
        ≫ (colimit.ι (restrictedFiniteLayerSystem S.X₁ U₀ 1)
              (Opposite.op (⟨U₀, le_rfl⟩ : {V : OpenNormalSubgroup G // V ≤ U₀}))
            ≫ (Functor.Final.colimitIso (trivializingIncl U₀).op
                  (finiteLayerSystem S.X₁ 1)).hom
            ≫ eqToHom (tateProfinite_of_pos S.X₁ 1 (by norm_num)).symm)
      = tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃ := by
    rw [tateProfiniteδPSeamFixedLayer, seamConnectingNatTrans_app]
    simp only [Opposite.unop_op, inflationMap_refl, Category.assoc]
    congr 2
    -- The leading `𝟙 ≫` blocks head
    -- unification for `ι_colimitIso_hom_assoc`, so the `exact`'s underscores can't pin the
    -- `HasColimit` instance ("typeclass instance problem is stuck: HasColimit ?m"); collapse it
    -- with `Category.id_comp` first, then the colimit-leg identity closes the goal.
    rw [Category.id_comp]
    exact Functor.Final.ι_colimitIso_hom_assoc _ _ _ _
  -- Assemble the colimit-`ι` identity.
  have hkey :
      colimit.ι (seamSourceConst S U₀
          ⋙ ModuleCat.extendScalars (Int.castRingHom ℤ_[p]))
          (Opposite.op (⟨U₀, le_rfl⟩ : {V : OpenNormalSubgroup G // V ≤ U₀}))
        ≫ ((seamColimShortComplexPadic S hS U₀ h₁ h₂ h₃ p).f
            ≫ (seamColimMiddleIsoPadic S hS U₀ h₁ h₂ h₃ p).hom)
      = (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
          (tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃) := by
    rw [seamColimShortComplexPadic_f, seamColimMiddleIsoPadic, Iso.symm_hom,
      ← Category.assoc, ι_colimMap, Category.assoc, hcolimι, ← hℤ]
    simp only [Functor.whiskerRight_app]
    exact (Functor.map_comp (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])) _ _).symm
  -- The colimit `ι` at `U₀` for the constant source is an isomorphism.
  have hιsurj : Function.Surjective
      (colimit.ι (seamSourceConst S U₀
          ⋙ ModuleCat.extendScalars (Int.castRingHom ℤ_[p]))
        (Opposite.op (⟨U₀, le_rfl⟩ : {V : OpenNormalSubgroup G // V ≤ U₀}))).hom := by
    have : IsConnected ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ :=
      IsFiltered.isConnected _
    have := isIso_colimit_ι_of_iso_const
      (F := seamSourceConst S U₀ ⋙ ModuleCat.extendScalars (Int.castRingHom ℤ_[p]))
      (Functor.constComp _ _ _)
      (Opposite.op (⟨U₀, le_rfl⟩ : {V : OpenNormalSubgroup G // V ≤ U₀}))
    exact (ModuleCat.epi_iff_surjective _).1 inferInstance
  -- Conclude STEP B.
  have hB : LinearMap.range ((seamColimShortComplexPadic S hS U₀ h₁ h₂ h₃ p).f
          ≫ (seamColimMiddleIsoPadic S hS U₀ h₁ h₂ h₃ p).hom).hom
      = LinearMap.range ((ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
          (tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃)).hom := by
    rw [← hkey]
    exact (range_precomp_surj hιsurj).symm
  rw [hA]
  exact hB.symm

omit [TotallyDisconnectedSpace G] in
/-- **Final exact seam triple** `Ĥ⁰(G,A'')(p) --δ_p--> H¹(G,A')(p) --f(p)-->
H¹(G,A)(p)` with `δ_p = tateProfiniteδPSeam` and the right map the profinite
`p`-primary coefficient map `f(p) = tateProfinitePadicMap S.X₁ S.X₂ S.f p 1`.

This is the parent's headline lemma (`profinite-cohom-16-6-4-3`), and exactly the
input consumed by `tateProfinitePadicLES_exact₁_seam`
(`profinite-cohom-16-6-4-4`). It transports the Step-1 filtered-colimit exactness
`seamColimShortComplexPadic_exact` through the Step-2 middle/right
identifications (`seamColimShortComplexPadic_g_eq`), then reduces exactness at
the middle spot to the LEFT image identification
`tateProfiniteδPSeam_range_eq_seamColim`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0)
-- blueprint.tex profinite-cohom:colim
-- blueprint.tex profinite-cohom:colim-p-primary
theorem tateProfinitePadicSeamColim_exact₁
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (p : ℕ) [Fact p.Prime] :
    (ShortComplex.mk (tateProfiniteδPSeam S hS U₀ h₁ h₂ h₃ p)
      (tateProfinitePadicMap S.X₁ S.X₂ S.f p 1)
      (tateProfinitePadicLES_exact₁_w_seam S hS U₀ h₁ h₂ h₃ p)).Exact := by
  have hg := seamColimShortComplexPadic_g_eq S hS U₀ h₁ h₂ h₃ p
  -- The Step-2 middle/right transport gives a commuting middle square.
  have hcomm : (seamColimMiddleIsoPadic S hS U₀ h₁ h₂ h₃ p).hom
          ≫ tateProfinitePadicMap S.X₁ S.X₂ S.f p 1
        = (seamColimShortComplexPadic S hS U₀ h₁ h₂ h₃ p).g
          ≫ (seamColimRightIsoPadic S hS U₀ h₁ h₂ h₃ p).hom := by
    rw [hg]; simp [Category.assoc]
  -- Transported short complex `mk φ f(p)` with `φ = colim.f ≫ midIso.hom`.
  have hw' : ((seamColimShortComplexPadic S hS U₀ h₁ h₂ h₃ p).f
        ≫ (seamColimMiddleIsoPadic S hS U₀ h₁ h₂ h₃ p).hom)
        ≫ tateProfinitePadicMap S.X₁ S.X₂ S.f p 1 = 0 := by
    rw [Category.assoc, hcomm, ← Category.assoc,
      (seamColimShortComplexPadic S hS U₀ h₁ h₂ h₃ p).zero, Limits.zero_comp]
  have hTexact : (ShortComplex.mk _ _ hw').Exact := by
    refine ShortComplex.exact_of_iso
      (ShortComplex.isoMk (Iso.refl (seamColimShortComplexPadic S hS U₀ h₁ h₂ h₃ p).X₁)
        (seamColimMiddleIsoPadic S hS U₀ h₁ h₂ h₃ p)
        (seamColimRightIsoPadic S hS U₀ h₁ h₂ h₃ p) ?_ ?_)
      (seamColimShortComplexPadic_exact S hS U₀ h₁ h₂ h₃ p)
    · rw [Iso.refl_hom, Category.id_comp]
    · exact hcomm
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker,
    ← hTexact.moduleCat_range_eq_ker]
  exact tateProfiniteδPSeam_range_eq_seamColim S hS U₀ h₁ h₂ h₃ p

omit [TotallyDisconnectedSpace G] in
/-- **Exactness at `Ĥ¹(G,A')(p)` across the seam `i = 0`.** The connecting map is
the `p`-only seam boundary `tateProfiniteδPSeam = tateProfiniteδP … 0`; this
case pairs the `Ĥ⁰(G,A'')(p) → H¹(G,A')(p)` seam boundary with `f(p)` on `H¹`.

Discharged (`profinite-cohom-16-6-4-4`) by rewriting the connecting map via
`tateProfiniteδP_seam` to `tateProfiniteδPSeam` and transporting the seam colimit
exactness `tateProfinitePadicSeamColim_exact₁` (this file,
`profinite-cohom-16-6-4-3`) across the identity iso of short complexes: after the
rewrite the two short complexes share both maps (`0 + 1` reduces to `1`).

This theorem and the full-index assembly `tateProfinitePadicLES_exact₁` live here
rather than in `TateLES.lean` because the consumed colimit-exactness input
`tateProfinitePadicSeamColim_exact₁` is built in this module (which imports
`TateLES`), so the seam case cannot be closed upstream without an import cycle. -/
-- blueprint.tex profinite-cohom:tate-les (p-primary LES exactness at `H¹(G,A')(p)`, seam i = 0)
theorem tateProfinitePadicLES_exact₁_seam
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (p : ℕ) [Fact p.Prime]
    (hp : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G))) :
    (ShortComplex.mk (tateProfiniteδP S hS U₀ h₁ h₂ h₃ p hp 0)
      (tateProfinitePadicMap S.X₁ S.X₂ S.f p (0 + 1))
      (tateProfinitePadicLES_exact₁_w S hS U₀ h₁ h₂ h₃ p hp 0)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    (tateProfinitePadicSeamColim_exact₁ S hS U₀ h₁ h₂ h₃ p)
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp]
    exact tateProfiniteδP_seam S hS U₀ h₁ h₂ h₃ p hp
  · change 𝟙 _ ≫ tateProfinitePadicMap S.X₁ S.X₂ S.f p 1
        = tateProfinitePadicMap S.X₁ S.X₂ S.f p 1 ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]

omit [TotallyDisconnectedSpace G] in
/-- **The `p`-primary Tate long exact sequence, exactness at `Ĥⁱ⁺¹(G,A')(p)`**
(full index `i : ℤ`), assembled from the negative range
(`tateProfinitePadicLES_exact₁_neg`), the seam `i = 0`
(`tateProfinitePadicLES_exact₁_seam`), and the positive range
(`tateProfinitePadicLES_exact₁_pos`). Placed here (downstream of the seam colimit
assembly) for the same import-cycle reason as the seam case. -/
-- blueprint.tex profinite-cohom:tate-les (p-primary LES, exactness at `Ĥⁱ⁺¹(G,A')(p)`)
theorem tateProfinitePadicLES_exact₁
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (p : ℕ) [Fact p.Prime]
    (hp : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G)))
    (i : ℤ) :
    (ShortComplex.mk (tateProfiniteδP S hS U₀ h₁ h₂ h₃ p hp i)
      (tateProfinitePadicMap S.X₁ S.X₂ S.f p (i + 1))
      (tateProfinitePadicLES_exact₁_w S hS U₀ h₁ h₂ h₃ p hp i)).Exact := by
  rcases lt_trichotomy i 0 with hi | hi | hi
  · exact tateProfinitePadicLES_exact₁_neg S hS U₀ h₁ h₂ h₃ p hp i (by omega)
  · subst hi
    exact tateProfinitePadicLES_exact₁_seam S hS U₀ h₁ h₂ h₃ p hp
  · exact tateProfinitePadicLES_exact₁_pos S hS U₀ h₁ h₂ h₃ p hp i (by omega)

set_option backward.isDefEq.respectTransparency.types false in
/-- **Naturality of the `Ĥⁿ ≅ Hⁿ` comparison as a functor-map identity.** For a
morphism `φ : A ⟶ B` of representations of a finite group `H`, the degree-`1` Tate
functor map is the ordinary `H¹`-functor map conjugated by the comparison isos. -/
-- blueprint.tex foundations:tate-les (Ĥ¹ ≅ H¹, n = 1)
theorem tateCohFunctor_one_map_eq {H : Type} [Group H] [Finite H] {A B : Rep ℤ H}
    (φ : A ⟶ B) :
    (_root_.tateCohomologyFunctor (1 : ℤ)).map φ =
      (tateCohomologyIsoGroupCohomology A 1).hom ≫
        groupCohomology.map (MonoidHom.id H) φ 1 ≫
        (tateCohomologyIsoGroupCohomology B 1).inv := by
  have hn := (TateCohomology.isoGroupCohomology (R := ℤ) (G := H) 1).hom.naturality φ
  simp only [groupCohomology.functor_map] at hn
  rw [tateCohomologyIsoGroupCohomology, tateCohomologyIsoGroupCohomology,
    ← Category.assoc, Iso.eq_comp_inv, Iso.app_hom, Iso.app_hom]
  exact hn

omit [TotallyDisconnectedSpace G] in
/-- **Degree-1 target leg identification.** The change-of-group target transport of
route step 1 — the Tate inflation `tateInflationMapH1 (U₀ → V)` followed by the
degree-1 target bridge factor `(tateCohomologyFunctor 1).map (fixedInflHom …)`
(which is `Ĥ¹(Φ.τ₁)`, since `(layerCogSESHom …).τ₁ = fixedInflHom S.X₁ h h₁`
definitionally) — decomposes, after conjugating by the `Ĥ¹ ≅ H¹` comparison isos
`tateCohomologyIsoGroupCohomology`, into the ordinary group-cohomology layer
inflation `inflationMap h 1` followed by the `H¹`-functor map of the fixed-point
identification `fixedInflHom S.X₁ h h₁`.

Both `tateInflationMapH1` (`TateSeamH1System.lean:70`) and the target bridge iso
are *defined* by conjugating the corresponding ordinary group-cohomology maps
through the degree-1 seam comparison isos, so this is the degree-1 target
counterpart of the seam conjugation used in route step 1 and in
`tateδ_tateInflationMapH1_range_eq_layerδ` (`TateSeamH1System.lean:478`).

This is the **single upstream source of truth** for the degree-1 target leg
identification: the downstream `tateInflationMapH1_comp_layerTargetBridgeH1`
(`TateSeamH1TargetBridge.lean`) reduces to this lemma via
`layerTargetBridgeH1_hom_eq` (its `β₁.hom = Ĥ¹(fixedInflHom …)` by `rfl`), and
route step 3 recovers the `Ĥ¹(Φ.τ₁)` form since `(layerCogSESHom …).τ₁ =
fixedInflHom S.X₁ h h₁` by `rfl`. Stated in the `fixedInflHom` form so it needs
no `S.X₂ / S.X₃` fixed-point hypotheses (the `τ₁` form would). -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)
-- blueprint.tex foundations:tate-les
theorem tateInflationMapH1_comp_layerCogTauOne {V : Subgroup G} [V.Normal]
    [Finite (G ⧸ V)] (hVU₀ : V ≤ (U₀ : Subgroup G)) :
    tateInflationMapH1 (A := S.X₁) hVU₀
        ≫ (_root_.tateCohomologyFunctor (1 : ℤ)).map (fixedInflHom S.X₁ hVU₀ h₁) =
      (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₁ (U₀ : Subgroup G)) 1).hom ≫
        (inflationMap (A := S.X₁) hVU₀ 1 ≫
          groupCohomology.map (MonoidHom.id (G ⧸ V)) (fixedInflHom S.X₁ hVU₀ h₁) 1) ≫
        (tateCohomologyIsoGroupCohomology
          (Rep.res (layerQuot hVU₀) (Rep.quotientToInvariants S.X₁ (U₀ : Subgroup G))) 1).inv := by
  rw [tateInflationMapH1, tateCohFunctor_one_map_eq (fixedInflHom S.X₁ hVU₀ h₁)]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_assoc]

end Seam

end ContinuousCohomology
