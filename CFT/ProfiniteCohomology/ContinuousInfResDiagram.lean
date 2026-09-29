/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.FiniteLayers
import CFT.Foundations.InflationRestriction
import CFT.Foundations.CohomologyGroupIso

/-!
# Part 7: index category and term functors of the finite-layer abstract inf–res diagram

This helper module builds the index category `J` and the *term functors* of the
finite-layer abstract inflation–restriction diagram `layerInfResDiagram A n U`
(parent task `triviality-2-3-1-1-1-3-1-1-1-1`), to be imported by
`ContinuousInfResExact.lean`.  It is the term-level scaffold for the continuous
higher inflation–restriction bridge: at each open normal layer `V ⊴ G` with
`V ≤ U` it exposes the three terms of the abstract short complex
`CFT.Foundations.infResComplexHigher (Rep.quotientToInvariants A V) (U/V) n`
(`foundations:inf-res`, Prop. 1.29),

`Hⁿ((G/V)/(U/V), (A^V)^{U/V}) → Hⁿ(G/V, A^V) → Hⁿ(U/V, A^V)^{(G/V)/(U/V)}`.

## Main definitions

* `CFT.ProfiniteCohomology.layerInfResIndex U` — the object property picking out
  the layers `V` with `(V.unop : Subgroup G) ≤ U`; its `.FullSubcategory` is the
  index category `J`.  The abstract source
  `infResComplexHigher (Rep.quotientToInvariants A V) (U/V) n` only makes sense for `V ≤ U`, so
  `J` is exactly the full subcategory of `(OpenNormalSubgroup G)ᵒᵖ` on those `V`.

* `CFT.ProfiniteCohomology.layerInfResMid A n U : J ⥤ ModuleCat k` — the middle
  term `V ↦ Hⁿ(G/V, A^V)`, the restriction of the existing `finiteLayerSystem`
  along the inclusion `J ↪ (OpenNormalSubgroup G)ᵒᵖ` (inflation transition maps).

* `CFT.ProfiniteCohomology.layerInfResLeft A n U : J ⥤ ModuleCat k` — the left
  term, the **constant** functor with value `Hⁿ(G⧸U, A^U)`.

The right term functor `layerInfResRight` (deliverable 3) and the per-layer
left iso identifying the constant value with the abstract `infResComplexHigher`
left term via `(G/V)/(U/V) ≅ G/U`, `(A^V)^{U/V} = A^U` (rest of deliverable 4)
are carried out in the child tasks `triviality-2-3-1-1-1-3-1-1-1-1-1-1` and
`triviality-2-3-1-1-1-3-1-1-1-1-1-2`.  The assembly of the natural
transformations and the `ShortComplex` is the sibling child
`triviality-2-3-1-1-1-3-1-1-1-1-2`.

## Coinitiality note

The `V ≤ U` full subcategory `J` is **coinitial** in the full opposite poset
`(OpenNormalSubgroup G)ᵒᵖ` used by `uSideLayerSystem` / `finiteLayerCocone`
(every open normal `W` has the open normal `W ⊓ U ≤ U` below it — the
intersection-closed cofinality bridge).  Establishing that coinitiality (needed
to connect the diagram's colimit to `isColimit_uSideLayerCocone` /
`isColimit_finiteLayerCocone`) is out of scope for this term-level module and is
left to the sibling proof tasks; only the objects/functors are provided here.
-/

open CategoryTheory

namespace CFT.ProfiniteCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]

/-- The object property on `(OpenNormalSubgroup G)ᵒᵖ` selecting the layers `V`
with `(V.unop : Subgroup G) ≤ U`.  Its `.FullSubcategory` is the index category
`J` of the finite-layer abstract inflation–restriction diagram: since the
abstract source `infResComplexHigher (Rep.quotientToInvariants A V) (U/V) n`
(`foundations:inf-res`) is only defined for `V ≤ U`, the diagram must be indexed
by exactly this full subcategory of `(OpenNormalSubgroup G)ᵒᵖ`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — index category J of the layer diagram
def layerInfResIndex (U : OpenNormalSubgroup G) :
    ObjectProperty (OpenNormalSubgroup G)ᵒᵖ :=
  fun V => (V.unop : Subgroup G) ≤ U

/-- The **index category `J`** of the finite-layer abstract inflation–restriction
diagram: the full subcategory of `(OpenNormalSubgroup G)ᵒᵖ` on the layers
`V ≤ U`.  Abbreviation for `(layerInfResIndex U).FullSubcategory`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — index category J
abbrev LayerInfResIndexCat (U : OpenNormalSubgroup G) : Type u :=
  (layerInfResIndex U).FullSubcategory

variable (A : Rep.{u, u, u} k G) (n : ℕ) (U : OpenNormalSubgroup G)

/-- The **middle term functor**
`V ↦ Hⁿ(G/V, A^V) = groupCohomology (Rep.quotientToInvariants A V) n`
of the finite-layer abstract inflation–restriction diagram, with inflation
transition maps.  It is the restriction of the existing `finiteLayerSystem A n`
along the inclusion `J ↪ (OpenNormalSubgroup G)ᵒᵖ`; the transition maps are the
finite-layer inflations `inflationMap`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — middle term Hⁿ(G/V, A^V)
noncomputable def layerInfResMid : LayerInfResIndexCat U ⥤ ModuleCat.{u} k :=
  (layerInfResIndex U).ι ⋙ finiteLayerSystem A n

@[simp]
theorem layerInfResMid_obj (V : LayerInfResIndexCat U) :
    (layerInfResMid A n U).obj V
      = groupCohomology (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)) n :=
  rfl

/-- The **layer subgroup** `U/V := Subgroup.map (QuotientGroup.mk' V) U ⊴ (G ⧸ V)`
for an open normal `V`.  This is the encoding of `U/V` used by the middle
functor's `resToInvariantsHigher` target (cf.
`CFT.ProfiniteCohomology.mono_inflationMap` / `infTransEquiv`, which build the
abstract layer inflation with exactly `Subgroup.map (QuotientGroup.mk' V) U` as
the normal subgroup of `G ⧸ V`).  Its `.Normal` instance is the Mathlib
`QuotientGroup.map_normal` (image of a normal subgroup under `mk'`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — the layer subgroup U/V ⊴ G/V
abbrev layerImgQuot (V : Subgroup G) [V.Normal] : Subgroup (G ⧸ V) :=
  Subgroup.map (QuotientGroup.mk' V) (U : Subgroup G)

/-- The **object value** of the right term functor of the finite-layer abstract
inflation–restriction diagram at a layer `V ≤ U`:
`Hⁿ(U/V, A^V)^{(G/V)/(U/V)} = (conjQuotientRepresentation (A^V) (U/V) n).invariants`,
the exact codomain of `CFT.Foundations.resToInvariantsHigher (Rep.quotientToInvariants A V) (U/V) n`
in `CFT.Foundations.infResComplexHigher` (`foundations:inf-res`, Prop. 1.29).
The invariants-of-cohomology object is reused from `ChangeCompat.lean`; it is not
redefined here.  The transition maps making this the value of a functor
`layerInfResRight` are the invariants-restrictions of the abstract layer
inflation (child task `triviality-2-3-1-1-1-3-1-1-1-1-1-1-1`); the functor
assembly is child `triviality-2-3-1-1-1-3-1-1-1-1-1-1-2`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — right term Hⁿ(U/V, A^V)^{(G/V)/(U/V)}
noncomputable def layerInfResRightObj (V : LayerInfResIndexCat U) : ModuleCat.{u} k :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  ModuleCat.of k
    (CFT.Foundations.conjQuotientRepresentation
      (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G)) n).invariants

/-- The **left term functor** of the finite-layer abstract inflation–restriction
diagram: per the parent spec it is the **constant** functor with value
`Hⁿ(G⧸U, A^U) = groupCohomology (Rep.quotientToInvariants A U) n`.  Faithfulness of this constant
value against the abstract `infResComplexHigher` left term
`cohomology ((Rep.quotientToInvariants A V).quotientToInvariants (U/V)) n` is witnessed by the
per-layer iso `(G/V)/(U/V) ≅ G/U`, `(A^V)^{U/V} = A^U` produced in child task
`triviality-2-3-1-1-1-3-1-1-1-1-1-2`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — left term (constant) Hⁿ(G⧸U, A^U)
noncomputable def layerInfResLeft : LayerInfResIndexCat U ⥤ ModuleCat.{u} k :=
  (Functor.const (LayerInfResIndexCat U)).obj
    (groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) n)

@[simp]
theorem layerInfResLeft_obj (V : LayerInfResIndexCat U) :
    (layerInfResLeft A n U).obj V
      = groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) n :=
  rfl

/-! ### The transition morphism of the right term functor

We now build the transition morphism of the right term functor
`layerInfResRight` on the object values `layerInfResRightObj`, following the
template of `layerRangeMap` / `domCoeffIncl` / `layerRangeInflMap` in
`CFT/ProfiniteCohomology/LayerTransportSystems.lean`.  For open normal
`V' ≤ V ≤ U` we assemble:

1. the sub-quotient group hom `U/V' →* U/V` (`layerInfResRangeMap`);
2. the equivariant coefficient inclusion `A^V ↪ A^{V'}`
   (`layerInfResCoeffIncl`);
3. the raw inflation `groupCohomology.map` of (1)+(2)
   (`layerInfResRawInfl`), with its identity/composition laws;
4. the restriction of the raw inflation to the `(G/V)/(U/V)`-invariants term
   (`layerInfResRightMap`), whose invariance content is
   `layerInfResRawInfl_maps_invariants`.
-/

/-- **The sub-quotient layer-group map** `U/V' →* U/V` for open normal
`V' ≤ V ≤ U`: the quotient projection `G ⧸ V' ↠ G ⧸ V`
(`QuotientGroup.map V' V (MonoidHom.id G)`) restricts to a group homomorphism
between the two layer subgroups `layerImgQuot U V' = U/V'` and
`layerImgQuot U V = U/V`, well-defined because the projection carries the image
of `U` in `G ⧸ V'` into the image of `U` in `G ⧸ V`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — the layer-group tower `U/V' ↠ U/V`
noncomputable def layerInfResRangeMap {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) :
    layerImgQuot U V' →* layerImgQuot U V :=
  MonoidHom.codRestrict
    ((QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h)).comp
      (layerImgQuot U V').subtype)
    (layerImgQuot U V) (by
      rintro ⟨x, u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩)

@[simp]
theorem layerInfResRangeMap_coe {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) (x : layerImgQuot U V') :
    ((layerInfResRangeMap U h x : layerImgQuot U V) : G ⧸ V)
      = QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h) (x : G ⧸ V') := rfl

/-- Identity law for the layer-group tower map: `layerInfResRangeMap U (le_refl V)`
is the identity of `U/V = layerImgQuot U V`. -/
theorem layerInfResRangeMap_refl {V : Subgroup G} [V.Normal] :
    layerInfResRangeMap U (le_refl V) = MonoidHom.id _ := by
  ext x
  obtain ⟨q, hq⟩ := x
  induction q using QuotientGroup.induction_on with
  | _ g => rfl

/-- Composition law for the layer-group tower map (transitivity for
`W ≤ V' ≤ V`). -/
theorem layerInfResRangeMap_comp {W V' V : Subgroup G} [V.Normal] [V'.Normal] [W.Normal]
    (h₁ : V' ≤ V) (h₂ : W ≤ V') :
    (layerInfResRangeMap U h₁).comp (layerInfResRangeMap U h₂)
      = layerInfResRangeMap U (h₂.trans h₁) := by
  ext x
  obtain ⟨q, hq⟩ := x
  induction q using QuotientGroup.induction_on with
  | _ g => rfl

/-- **The equivariant coefficient inclusion** `A^V ↪ A^{V'}` for `V' ≤ V`, as a
morphism equivariant for the layer-group tower map `layerInfResRangeMap U h`.
Its underlying map is the monotone inclusion of fixed submodules
(`invariants_comp_subtype_mono`, same submodule inclusion as `fixedIncl`),
oriented for the sub-quotient groups `U/V' →* U/V`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coefficient inclusion `A^V ↪ A^{V'}`
noncomputable def layerInfResCoeffIncl {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) :
    Rep.res (layerInfResRangeMap U h)
        (Rep.res (layerImgQuot U V).subtype (Rep.quotientToInvariants A V)) ⟶
      Rep.res (layerImgQuot U V').subtype (Rep.quotientToInvariants A V') :=
  Rep.ofHom ⟨Submodule.inclusion (invariants_comp_subtype_mono (A := A) h), fun g => by
    obtain ⟨q, hq⟩ := g
    revert hq
    refine QuotientGroup.induction_on q (fun a hq => ?_)
    ext x
    rfl⟩

/-- **The raw (non-restricted) layer inflation**
`Hⁿ(U/V, A^V) ⟶ Hⁿ(U/V', A^{V'})` for `V' ≤ V`, via `groupCohomology.map`
applied to the layer-group tower map `layerInfResRangeMap U h` and the
coefficient inclusion `layerInfResCoeffIncl A U h`.  This is the abstract layer
inflation whose restriction to the invariants term is `layerInfResRightMap`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — raw layer inflation on Hⁿ(U/V,A^V)
noncomputable def layerInfResRawInfl {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) (n : ℕ) :
    groupCohomology (Rep.res (layerImgQuot U V).subtype (Rep.quotientToInvariants A V)) n ⟶
      groupCohomology (Rep.res (layerImgQuot U V').subtype (Rep.quotientToInvariants A V')) n :=
  groupCohomology.map (layerInfResRangeMap U h) (layerInfResCoeffIncl A U h) n


/-- Identity law for the raw layer inflation. -/
theorem layerInfResRawInfl_refl {V : Subgroup G} [V.Normal] (n : ℕ) :
    layerInfResRawInfl A U (le_refl V) n = 𝟙 _ := by
  rw [layerInfResRawInfl]
  refine Eq.trans (groupCohomology.map_congr (layerInfResRangeMap_refl U) ?_ n)
    (groupCohomology.map_id
      (B := Rep.res (layerImgQuot U V).subtype (Rep.quotientToInvariants A V)) (n := n))
  ext x
  rfl

/-- Composition law for the raw layer inflation (transitivity for
`W ≤ V' ≤ V`). -/
theorem layerInfResRawInfl_comp {W V' V : Subgroup G} [V.Normal] [V'.Normal] [W.Normal]
    (h₁ : V' ≤ V) (h₂ : W ≤ V') (n : ℕ) :
    layerInfResRawInfl A U h₁ n ≫ layerInfResRawInfl A U h₂ n
      = layerInfResRawInfl A U (h₂.trans h₁) n := by
  have hcomp := groupCohomology.map_comp
    (A := Rep.res (layerImgQuot U V).subtype (Rep.quotientToInvariants A V))
    (B := Rep.res (layerImgQuot U V').subtype (Rep.quotientToInvariants A V'))
    (C := Rep.res (layerImgQuot U W).subtype (Rep.quotientToInvariants A W))
    (layerInfResRangeMap U h₁) (layerInfResRangeMap U h₂)
    (layerInfResCoeffIncl A U h₁) (layerInfResCoeffIncl A U h₂) n
  rw [layerInfResRawInfl, layerInfResRawInfl, layerInfResRawInfl]
  refine hcomp.symm.trans ?_
  refine groupCohomology.map_congr (layerInfResRangeMap_comp U h₁ h₂) ?_ n
  ext x
  rfl

-- Long proof (47 lines with signature and strategy comment; ~26 tactic lines).
-- Three questions (PORT_STANDARD rule 7): the length is necessary — the statement is a
-- naturality square between two triple composites of `groupCohomology.map`, so the proof has
-- to (i) turn the two `eqToHom` transports inside `conjEndo` into `groupCohomology.map`s
-- (`map_inclusion_eqToHom`), (ii) merge four composites, (iii) discharge one group-hom and one
-- coefficient comparison; each step is one rewrite and none is repeated. There is no general
-- lemma to extract (the group-hom side is already `layerInfResRangeMap_coe`, the coefficient side
-- is the fixed-submodule inclusion) and no construction is at fault: `conjEndo` is Foundations'
-- and is used exactly through its `rfl` API. The strategy is not circular — it uses only
-- `groupCohomology.map_comp`/`map_congr`, and the two consumers
-- (`layerInfResRawInfl_maps_invariants`, `layerInfResRes`) are proved from it, not the reverse.
set_option backward.isDefEq.respectTransparency false in
/-- **Invariance content of the layer inflation** (the genuine mathematical
content of this node): the raw layer inflation `layerInfResRawInfl A U h n`
carries the `(G/V)/(U/V)`-invariants term into the `(G/V')/(U/V')`-invariants
term.  This is the equivariance of the abstract layer inflation under the
identifications `(G/V)/(U/V) ≅ G/U ≅ (G/V')/(U/V')`.  The proof is deferred to
the follow-up child task. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — conj-naturality of the layer inflation
theorem layerInfResRawInfl_conjEndo_naturality {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) (σ' : G ⧸ V') (n : ℕ) :
    layerInfResRawInfl A U h n ≫
        CFT.Foundations.conjEndo (Rep.quotientToInvariants A V') (layerImgQuot U V') σ' n
      = CFT.Foundations.conjEndo (Rep.quotientToInvariants A V) (layerImgQuot U V)
            (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h) σ') n
          ≫ layerInfResRawInfl A U h n := by
  -- Both sides are composites of `groupCohomology.map`s.  We convert the
  -- `eqToHom` transports inside `conjEndo` into `groupCohomology.map` along the
  -- inclusion of equal subgroups (`map_inclusion_eqToHom`), merge the composites
  -- with `groupCohomology.map_comp`, and compare the resulting single maps with
  -- `groupCohomology.map_congr`.  On group homs this is multiplicativity of the tower
  -- projection `p = QuotientGroup.map V' V id`: `p (σ'⁻¹ τ σ') = σ⁻¹ (p τ) σ`.
  -- On coefficients it is that the fixed-submodule inclusion `A^V ↪ A^{V'}`
  -- intertwines the (underlying `G`-)action of `σ'` and `σ = p σ'`.
  induction σ' using QuotientGroup.induction_on with
  | _ g =>
  rw [CFT.Foundations.conjEndo, CFT.Foundations.conjEndo, layerInfResRawInfl,
    ← CFT.Foundations.map_inclusion_eqToHom
        (CFT.Foundations.conjSubgroup_eq_self (layerImgQuot U V') (g : G ⧸ V')).symm
        (Rep.quotientToInvariants A V') n,
    ← CFT.Foundations.map_inclusion_eqToHom
        (CFT.Foundations.conjSubgroup_eq_self (layerImgQuot U V)
          (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h) (g : G ⧸ V'))).symm
        (Rep.quotientToInvariants A V) n]
  change groupCohomology.map _ _ n ≫ groupCohomology.map _ _ n ≫ groupCohomology.map _ _ n
      = (groupCohomology.map _ _ n ≫ groupCohomology.map _ _ n) ≫ groupCohomology.map _ _ n
  rw [← groupCohomology.map_comp, ← groupCohomology.map_comp,
    ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ n
  · -- group-hom equality `H' →* (layerImgQuot U V)`
    ext τ
    simp only [MonoidHom.comp_apply, layerInfResRangeMap_coe,
      CFT.Foundations.coe_conjHom_apply, Subgroup.coe_inclusion]
    simp only [map_mul, map_inv]
  · ext x
    rfl

/-- **Invariance content of the layer inflation** (the genuine mathematical
content of this node): the raw layer inflation `layerInfResRawInfl A U h n`
carries the `(G/V)/(U/V)`-invariants term into the `(G/V')/(U/V')`-invariants
term.  Reduced here to the pure change-of-group naturality
`layerInfResRawInfl_conjEndo_naturality`: the invariance argument (unfold
membership in `Representation.invariants`, move the target action across the
inflation, then apply the source invariance hypothesis at the projected coset)
is carried out and machine-checked below. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — inflation preserves the invariants term
theorem layerInfResRawInfl_maps_invariants {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) (n : ℕ) :
    ∀ x ∈ (CFT.Foundations.conjQuotientRepresentation (Rep.quotientToInvariants A V)
        (layerImgQuot U V) n).invariants,
      (layerInfResRawInfl A U h n).hom x ∈
        (CFT.Foundations.conjQuotientRepresentation (Rep.quotientToInvariants A V')
          (layerImgQuot U V') n).invariants := by
  intro x hx
  rw [Representation.mem_invariants]
  intro g
  induction g using QuotientGroup.induction_on with
  | H σ' =>
    rw [CFT.Foundations.conjQuotientRepresentation_mk]
    have hnat := congrArg (fun m => m.hom x)
      (layerInfResRawInfl_conjEndo_naturality A U h σ' n)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    rw [hnat]
    have hx' := (Representation.mem_invariants _ _).1 hx
      ((QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h) σ' : G ⧸ V))
    rw [CFT.Foundations.conjQuotientRepresentation_mk] at hx'
    rw [hx']

/-- **The transition morphism of the right term functor**
`Hⁿ(U/V, A^V)^{(G/V)/(U/V)} ⟶ Hⁿ(U/V', A^{V'})^{(G/V')/(U/V')}` for
`V' ≤ V ≤ U` (all open normal): the map induced on the invariants term by the
abstract layer inflation `layerInfResRawInfl`, i.e. the restriction of that raw
inflation to the invariants submodules (invariance witnessed by
`layerInfResRawInfl_maps_invariants`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — right term transition map
noncomputable def layerInfResRightMap {V V' : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    layerInfResRightObj A n U V ⟶ layerInfResRightObj A n U V' :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  ModuleCat.ofHom
    ((layerInfResRawInfl A U h n).hom.restrict
      (layerInfResRawInfl_maps_invariants A U h n))

/-- Identity law for the right term transition map. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResRightMap_refl {V : LayerInfResIndexCat U} :
    layerInfResRightMap A n U (le_refl (V.obj.unop : Subgroup G)) = 𝟙 _ := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => Subtype.ext ?_
  change (layerInfResRawInfl A U (le_refl (V.obj.unop : Subgroup G)) n).hom x.1 = x.1
  rw [layerInfResRawInfl_refl]
  rfl

/-- Composition law for the right term transition map (transitivity for
`W ≤ V' ≤ V`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResRightMap_comp {V V' W : LayerInfResIndexCat U}
    (h₁ : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (h₂ : (W.obj.unop : Subgroup G) ≤ (V'.obj.unop : Subgroup G)) :
    layerInfResRightMap A n U h₁ ≫ layerInfResRightMap A n U h₂
      = layerInfResRightMap A n U (h₂.trans h₁) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  have : (W.obj.unop : Subgroup G).Normal := W.obj.unop.isNormal'
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => Subtype.ext ?_
  change (layerInfResRawInfl A U h₂ n).hom
      ((layerInfResRawInfl A U h₁ n).hom x.1)
      = (layerInfResRawInfl A U (h₂.trans h₁) n).hom x.1
  have hraw := congrArg (fun m => (ModuleCat.Hom.hom m) x.1)
    (layerInfResRawInfl_comp A U h₁ h₂ n)
  exact hraw

/-- The **right term functor** `V ↦ Hⁿ(U/V, A^V)^{(G/V)/(U/V)}` of the
finite-layer abstract inflation–restriction diagram, with the invariants-restricted
abstract layer inflations as transition maps.  Its object value is
`layerInfResRightObj`; its transition maps are `layerInfResRightMap`, with
functoriality laws `layerInfResRightMap_refl` / `layerInfResRightMap_comp`.
This mirrors the shape of `finiteLayerSystem` / `uSideLayerSystem`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — right term functor
noncomputable def layerInfResRight : LayerInfResIndexCat U ⥤ ModuleCat.{u} k where
  obj V := layerInfResRightObj A n U V
  map {P Q} f := layerInfResRightMap A n U
    (show (Q.obj.unop : Subgroup G) ≤ P.obj.unop from
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)
  map_id _ := layerInfResRightMap_refl A n U
  map_comp _ _ := (layerInfResRightMap_comp A n U _ _).symm

@[simp]
theorem layerInfResRight_obj (V : LayerInfResIndexCat U) :
    (layerInfResRight A n U).obj V = layerInfResRightObj A n U V :=
  rfl

section LeftIso

variable {A : Rep.{u} k G} {V U : Subgroup G} [V.Normal] [U.Normal]

/-- **Noether's third isomorphism** at a layer `V ≤ U`: the canonical group iso
`(G ⧸ V) ⧸ (U ⧸ V) ≃* G ⧸ U`, where `U ⧸ V := U.map (mk' V)`.  Thin wrapper over
Mathlib's `QuotientGroup.quotientQuotientEquivQuotient`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — (G/V)/(U/V) ≅ G/U
noncomputable def layerQuotQuotEquiv (h : V ≤ U) :
    ((G ⧸ V) ⧸ U.map (QuotientGroup.mk' V)) ≃* (G ⧸ U) :=
  QuotientGroup.quotientQuotientEquivQuotient V U h

omit [TopologicalSpace G] in
@[simp]
theorem layerQuotQuotEquiv_mk_mk (h : V ≤ U) (g : G) :
    layerQuotQuotEquiv h (((g : G ⧸ V) : (G ⧸ V) ⧸ U.map (QuotientGroup.mk' V)))
      = (g : G ⧸ U) :=
  QuotientGroup.quotientQuotientEquivQuotientAux_mk_mk V U h g

omit [TopologicalSpace G] [U.Normal] in
/-- The underlying vector of an element of `(A^V)^{U/V}` is fixed by `U`
(needs `V ≤ U`). -/
theorem coeff_mem_U_invariants (_h : V ≤ U)
    (y : Representation.invariants
      (((Rep.quotientToInvariants A V).ρ).comp (U.map (QuotientGroup.mk' V)).subtype)) :
    ((y.1 : (Rep.quotientToInvariants A V).V) : A.V) ∈
      Representation.invariants (A.ρ.comp U.subtype) := by
  intro u
  have hu : (QuotientGroup.mk' V (u : G)) ∈ U.map (QuotientGroup.mk' V) :=
    Subgroup.mem_map_of_mem _ u.2
  have := y.2 ⟨QuotientGroup.mk' V (u : G), hu⟩
  exact congrArg (fun z => (z.1 : A.V)) this

omit [TopologicalSpace G] [V.Normal] [U.Normal] in
/-- A `U`-invariant vector is `V`-invariant (needs `V ≤ U`). -/
theorem U_invariants_mem_V (h : V ≤ U)
    (x : Representation.invariants (A.ρ.comp U.subtype)) :
    (x.1 : A.V) ∈ Representation.invariants (A.ρ.comp V.subtype) :=
  fun v => x.2 ⟨(v : G), h v.2⟩

omit [TopologicalSpace G] [U.Normal] in
/-- The `V`-invariant vector attached to a `U`-invariant vector is `U/V`-invariant. -/
theorem V_invariants_mem_Q (h : V ≤ U)
    (x : Representation.invariants (A.ρ.comp U.subtype)) :
    (⟨(x.1 : A.V), U_invariants_mem_V h x⟩ : (Rep.quotientToInvariants A V).V) ∈
      Representation.invariants (((Rep.quotientToInvariants A V).ρ).comp
        (U.map (QuotientGroup.mk' V)).subtype) := by
  intro q
  obtain ⟨a, ha, hag⟩ := q.2
  apply Subtype.ext
  rw [MonoidHom.comp_apply,
    show ((U.map (QuotientGroup.mk' V)).subtype q) = QuotientGroup.mk' V a from hag.symm]
  change (A.ρ a) (x.1 : A.V) = (x.1 : A.V)
  exact x.2 ⟨a, ha⟩

omit [TopologicalSpace G] in
/-- **The per-layer coefficient identification `(A^V)^{U/V} ≅ A^U`** as a
representation iso over the group iso `layerQuotQuotEquiv`
(`\label{foundations:inf-res}`, Prop. 1.29).

blueprint.tex foundations:inf-res (Prop. 1.29) — (A^V)^{U/V} = A^U -/
noncomputable def layerCoeffIso (h : V ≤ U) :
    (Rep.quotientToInvariants A V).quotientToInvariants (U.map (QuotientGroup.mk' V))
      ≅ Rep.res (layerQuotQuotEquiv h).toMonoidHom (Rep.quotientToInvariants A U) :=
  Rep.mkIso <| Representation.Equiv.mk
    ({ toFun := fun y => ⟨(y.1.1 : A.V), coeff_mem_U_invariants h y⟩
       invFun := fun x => ⟨⟨(x.1 : A.V), U_invariants_mem_V h x⟩, V_invariants_mem_Q h x⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } :
      Representation.invariants (((Rep.quotientToInvariants A V).ρ).comp
          (U.map (QuotientGroup.mk' V)).subtype) ≃ₗ[k]
        Representation.invariants (A.ρ.comp U.subtype))
    (fun s => by
      refine QuotientGroup.induction_on s ?_
      intro q
      refine QuotientGroup.induction_on q ?_
      intro a
      refine LinearMap.ext fun y => ?_
      apply Subtype.ext
      change (A.ρ a) (y.1.1 : A.V) = ((Rep.quotientToInvariants A U).ρ
        ((layerQuotQuotEquiv h).toMonoidHom (((a : G ⧸ V) :
          (G ⧸ V) ⧸ U.map (QuotientGroup.mk' V)))) ⟨(y.1.1 : A.V), _⟩).1
      rw [MulEquiv.coe_toMonoidHom, layerQuotQuotEquiv_mk_mk]
      rfl)

/-- **The per-layer left iso** identifying, at a layer `V ≤ U`, the abstract
`infResComplexHigher (Rep.quotientToInvariants A V) (U/V)` left term
`cohomology ((A^V)^{U/V}) n` with the constant value
`groupCohomology (Rep.quotientToInvariants A U) n = Hⁿ(G⧸U, A^U)` of `layerInfResLeft A n U`.

Built by transporting group cohomology along the compatible pair
`(layerQuotQuotEquiv h, (layerCoeffIso h).symm)` via the change-of-group
isomorphism `CFT.Foundations.groupCohomologyIsoOfCompatiblePair`.

blueprint.tex foundations:inf-res (Prop. 1.29) -/
noncomputable def layerInfResLeftIso (h : V ≤ U) (n : ℕ) :
    groupCohomology
        ((Rep.quotientToInvariants A V).quotientToInvariants (U.map (QuotientGroup.mk' V))) n
      ≅ groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) n :=
  CFT.Foundations.groupCohomologyIsoOfCompatiblePair
    (layerQuotQuotEquiv h) (layerCoeffIso h).symm n

omit [TopologicalSpace G] in
/-- **The abstract inflation precomposed with the left iso is the finite-layer
inflation.** For `V ≤ U`, cancelling the left iso `layerInfResLeftIso` from the
abstract inflation `inf (A^V) (U/V) n` yields exactly the finite-layer inflation
`inflationMap (V ≤ U) n` from the `U`-layer to the `V`-layer.  This is the
inflation-transitivity identification: the abstract inflation factors through the
intermediate quotient `(G/V)/(U/V) ≅ G/U`, and the change-of-group iso cancels it,
leaving the direct inflation `groupCohomology.map (G/V ↠ G/U) (fixedIncl)`.  Proof:
cancel the iso (`Iso.inv_comp_eq`), rewrite its `.hom` as a `groupCohomology.map`
(`groupCohomologyIsoOfCompatiblePair_hom`), compose the two maps
(`groupCohomology.map_comp`), and match group hom / coefficient via
`groupCohomology.map_congr` (using `layerQuotQuotEquiv_mk_mk`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — inf ∘ leftIso = layer inflation
theorem inf_comp_layerInfResLeftIso_inv (h : V ≤ U) (n : ℕ) :
    (layerInfResLeftIso (A := A) h n).inv
        ≫ CFT.Foundations.inf (Rep.quotientToInvariants A V) (U.map (QuotientGroup.mk' V)) n
      = inflationMap (A := A) h n := by
  rw [layerInfResLeftIso, Iso.inv_comp_eq,
    CFT.Foundations.groupCohomologyIsoOfCompatiblePair_hom, inflationMap,
    ← groupCohomology.map_comp]
  -- Compare `inf = map (mk' (U/V)) lift` with `map (e.symm ∘ proj) (coeff)`.
  refine groupCohomology.map_congr ?_ ?_ n
  · -- Group-hom equality `mk' (U/V) = e.symm ∘ (G/V ↠ G/U)`.
    ext g
    change ((g : G ⧸ V) : (G ⧸ V) ⧸ _)
      = (layerQuotQuotEquiv h).symm (g : G ⧸ U)
    rw [MulEquiv.eq_symm_apply, layerQuotQuotEquiv_mk_mk]
  · -- Coefficient equality: both underlying maps extract the underlying vector.
    ext x
    rfl

end LeftIso

/-! ### Assembly: the inflation/restriction natural transformations and the ShortComplex

With the three term functors (`layerInfResLeft`, `layerInfResMid`,
`layerInfResRight`) and the per-layer left iso `layerInfResLeftIso` in hand, we
now build the two natural transformations of the finite-layer abstract
inflation–restriction diagram and assemble them into a `ShortComplex` in the
functor category `J ⥤ ModuleCat k` (`foundations:inf-res`, Prop. 1.29). -/

set_option backward.isDefEq.respectTransparency false in
/-- **Zero-composite of `inf` and corestricted `res` in positive degree.** For
any normal `H ⊴ G'` and `n ≥ 1`,
`inf ≫ ofHom (resToInvariantsHigher) = 0`, i.e. `res ∘ inf = 0` on `Hⁿ` in
positive degree.  This is the per-layer content of `infResComplexHigher`'s own
zero-composite (it needs only `1 ≤ n`, not the vanishing hypothesis), extracted
as a standalone lemma so the layer diagram's composite-zero can be checked
componentwise. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — res ∘ inf = 0 in positive degree
theorem inf_resToInvariantsHigher_zero {G' : Type u} [Group G']
    (B : Rep k G') (H : Subgroup G') [H.Normal] (n : ℕ) (hn : 1 ≤ n) :
    CFT.Foundations.inf B H n ≫
        ModuleCat.ofHom (CFT.Foundations.resToInvariantsHigher B H n) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hz : CFT.Foundations.inf B H (m + 1) ≫ CFT.Foundations.res B H (m + 1) = 0 := by
    rw [CFT.Foundations.inf, CFT.Foundations.res, ← groupCohomology.map_comp,
      groupCohomology.congr (QuotientGroup.mk'_comp_subtype H)
        (fun f φ => groupCohomology.map f φ (m + 1)),
      CFT.Foundations.map_one_succ_eq_zero]
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  apply Subtype.ext
  change (CFT.Foundations.res B H (m + 1)).hom ((CFT.Foundations.inf B H (m + 1)).hom x)
      = (0 : groupCohomology _ _)
  have hx : (CFT.Foundations.inf B H (m + 1) ≫ CFT.Foundations.res B H (m + 1)).hom x
      = (0 : groupCohomology _ _ ⟶ groupCohomology _ _).hom x := by
    rw [hz]
  simpa using hx

/-- **Component of the inflation natural transformation** `layerInfResInf` at a
layer `V ≤ U`: the abstract inflation
`inf (A^V) (U/V) n : Hⁿ((G/V)/(U/V), (A^V)^{U/V}) → Hⁿ(G/V, A^V)` precomposed
with the left iso `layerInfResLeftIso` identifying the constant value
`Hⁿ(G⧸U, A^U)` with its source. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — inflation component at layer V
noncomputable def layerInfResInfApp (V : LayerInfResIndexCat U) :
    (layerInfResLeft A n U).obj V ⟶ (layerInfResMid A n U).obj V :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  (layerInfResLeftIso (A := A) (V := (V.obj.unop : Subgroup G)) (U := (U : Subgroup G))
      (show (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) from V.property) n).inv ≫
    CFT.Foundations.inf (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G)) n

/-- **Component of the restriction natural transformation** `layerInfResRes` at a
layer `V ≤ U`: the corestricted restriction
`resToInvariantsHigher (A^V) (U/V) n : Hⁿ(G/V, A^V) → Hⁿ(U/V, A^V)^{(G/V)/(U/V)}`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — restriction component at layer V
noncomputable def layerInfResResApp (V : LayerInfResIndexCat U) :
    (layerInfResMid A n U).obj V ⟶ (layerInfResRight A n U).obj V :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  ModuleCat.ofHom (CFT.Foundations.resToInvariantsHigher
    (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
    (layerImgQuot U (V.obj.unop : Subgroup G)) n)

/-- **The inflation component is the finite-layer inflation.** At a layer
`V ≤ U`, the abstract inflation `inf (A^V) (U/V) n` precomposed with the left iso
`layerInfResLeftIso` (identifying the constant value `Hⁿ(G⧸U, A^U)` with its
source) is exactly the finite-layer inflation `inflationMap (V ≤ U) n` from the
`U`-layer to the `V`-layer.

This is the inflation-transitivity identification: the abstract inflation
`inf (A^V) (U/V) n = groupCohomology.map (mk' (U/V)) (lift)` factors through the
intermediate quotient `(G/V)/(U/V) ≅ G/U`, and the change-of-group iso
`layerInfResLeftIso` cancels that intermediate, leaving the direct inflation
`groupCohomology.map (G/V ↠ G/U) (fixedIncl)`.  The proof cancels the left iso
(`Iso.inv_comp_eq`), rewrites its `.hom` as a `groupCohomology.map`
(`groupCohomologyIsoOfCompatiblePair_hom`), composes the two maps
(`groupCohomology.map_comp`), and checks the resulting group hom / coefficient
agree via `groupCohomology.map_congr` (using `layerQuotQuotEquiv_mk_mk` for the group side). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — inflation component = layer inflation
theorem layerInfResInfApp_eq_inflationMap (V : LayerInfResIndexCat U)
    [hVN : (V.obj.unop : Subgroup G).Normal] [hUN : (U : Subgroup G).Normal] :
    layerInfResInfApp A n U V
      = inflationMap (A := A)
          (show (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) from V.property) n :=
  inf_comp_layerInfResLeftIso_inv (A := A)
    (show (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) from V.property) n

/-- **The inflation natural transformation** `layerInfResLeft ⟶ layerInfResMid`
of the finite-layer abstract inflation–restriction diagram: componentwise the
abstract inflation precomposed with the left iso (`layerInfResInfApp`).
Naturality is the inflation-commutes-with-inflation square: via
`layerInfResInfApp_eq_inflationMap` each component is the finite-layer inflation
`inflationMap (V ≤ U) n`, so naturality reduces to inflation transitivity
(`inflationMap_comp`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — inflation natural transformation
noncomputable def layerInfResInf : layerInfResLeft A n U ⟶ layerInfResMid A n U where
  app V := layerInfResInfApp A n U V
  naturality := by
    intro X Y f
    have : (U : Subgroup G).Normal := U.isNormal'
    have : (X.obj.unop : Subgroup G).Normal := X.obj.unop.isNormal'
    have : (Y.obj.unop : Subgroup G).Normal := Y.obj.unop.isNormal'
    have hQP : (Y.obj.unop : Subgroup G) ≤ X.obj.unop :=
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx
    rw [layerInfResInfApp_eq_inflationMap, layerInfResInfApp_eq_inflationMap]
    -- `(layerInfResLeft).map f = 𝟙` (constant functor) and
    -- `(layerInfResMid).map f = inflationMap hQP` both hold by `rfl`, so the
    -- naturality square is definitionally the inflation-transitivity identity.
    change inflationMap (A := A)
        (show (Y.obj.unop : Subgroup G) ≤ (U : Subgroup G) from Y.property) n
      = inflationMap (A := A)
          (show (X.obj.unop : Subgroup G) ≤ (U : Subgroup G) from X.property) n
        ≫ inflationMap (A := A) hQP n
    exact (inflationMap_comp (A := A)
      (show (X.obj.unop : Subgroup G) ≤ (U : Subgroup G) from X.property) hQP n).symm

@[simp]
theorem layerInfResInf_app (V : LayerInfResIndexCat U) :
    (layerInfResInf A n U).app V = layerInfResInfApp A n U V := rfl

-- The square whose corestriction to the invariants term is the naturality of `layerInfResRes`.
-- For `V' ≤ V` (open normal, `≤ U`), the finite-layer inflation `inflationMap`
-- (`= groupCohomology.map` of the quotient tower `G⧸V' ↠ G⧸V`) followed by the restriction `res`
-- (`= groupCohomology.map` of the layer subgroup inclusion `U/V' ↪ G⧸V'`) equals the restriction
-- `res` followed by the raw layer inflation `layerInfResRawInfl`.  Both sides are single
-- `groupCohomology.map`s after `map_comp`; the two group homs agree because `layerInfResRangeMap`
-- factors the tower projection through the subgroup inclusions (`layerInfResRangeMap_coe`), and the
-- coefficient morphisms are both the fixed-submodule inclusion `A^V ↪ A^{V'}`.
-- blueprint.tex foundations:inf-res (Prop. 1.29) — res commutes with inflation
-- The declared seam is the last step: the coefficient comparison is `rfl` only after
-- `CFT.ProfiniteCohomology.fixedIncl` unfolds (see dashboard/definitions/).
-- (The docstring is split so that the marker sits exactly three lines above the
-- `theorem` line, where `dashboard/tools/seamcheck.py` looks for it.)
set_option backward.isDefEq.respectTransparency false in
/-- **Restriction commutes with the finite-layer inflation**
(underlying, non-corestricted form). -/
theorem inflationMap_comp_res {V' V : Subgroup G} [V.Normal] [V'.Normal]
    (h : V' ≤ V) :
    inflationMap (A := A) h n ≫
        CFT.Foundations.res (Rep.quotientToInvariants A V') (layerImgQuot U V') n
      = CFT.Foundations.res (Rep.quotientToInvariants A V) (layerImgQuot U V) n
          ≫ layerInfResRawInfl A U h n := by
  rw [inflationMap, CFT.Foundations.res, CFT.Foundations.res, layerInfResRawInfl,
    ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ n
  · ext x
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]
    exact (layerInfResRangeMap_coe U h x).symm
  · ext x
    rfl

/-- **The restriction natural transformation** `layerInfResMid ⟶ layerInfResRight`
of the finite-layer abstract inflation–restriction diagram: componentwise the
corestricted restriction `layerInfResResApp`.  Naturality (restriction commutes
with inflation) is `inflationMap_comp_res` corestricted to the invariants term. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — restriction natural transformation
noncomputable def layerInfResRes : layerInfResMid A n U ⟶ layerInfResRight A n U where
  app V := layerInfResResApp A n U V
  naturality := by
    intro X Y f
    have : (X.obj.unop : Subgroup G).Normal := X.obj.unop.isNormal'
    have : (Y.obj.unop : Subgroup G).Normal := Y.obj.unop.isNormal'
    have hle : (Y.obj.unop : Subgroup G) ≤ (X.obj.unop : Subgroup G) :=
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx
    have key := inflationMap_comp_res A n U (V' := (Y.obj.unop : Subgroup G))
      (V := (X.obj.unop : Subgroup G)) hle
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => Subtype.ext ?_
    exact congrArg (fun m => (ModuleCat.Hom.hom m) x) key

@[simp]
theorem layerInfResRes_app (V : LayerInfResIndexCat U) :
    (layerInfResRes A n U).app V = layerInfResResApp A n U V := rfl

/-- **Componentwise zero-composite** `inf ≫ res = 0` at each layer `V ≤ U`, for
`1 ≤ n`: reduces to `inf_resToInvariantsHigher_zero` after cancelling the left
iso. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem layerInfResInfApp_comp_resApp_zero (V : LayerInfResIndexCat U) (hn : 1 ≤ n) :
    layerInfResInfApp A n U V ≫ layerInfResResApp A n U V = 0 := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have h := inf_resToInvariantsHigher_zero (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (layerImgQuot U (V.obj.unop : Subgroup G)) n hn
  change (layerInfResLeftIso (A := A) (V := (V.obj.unop : Subgroup G)) (U := (U : Subgroup G))
      (show (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) from V.property) n).inv ≫
    (CFT.Foundations.inf (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
        (layerImgQuot U (V.obj.unop : Subgroup G)) n ≫
      ModuleCat.ofHom (CFT.Foundations.resToInvariantsHigher
        (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
        (layerImgQuot U (V.obj.unop : Subgroup G)) n)) = 0
  rw [h, Limits.comp_zero]

/-- **The finite-layer abstract inflation–restriction ShortComplex**
`layerInfResDiagram A n U hn`
(`Hⁿ(G⧸U, A^U) → Hⁿ(G/V, A^V) → Hⁿ(U/V, A^V)^{(G/V)/(U/V)}` fibrewise over the
index category `J`), assembled from the inflation and restriction natural
transformations with the componentwise zero-composite
`layerInfResInfApp_comp_resApp_zero`.  This is the object the sibling proof
tasks `triviality-2-3-1-1-1-3-1-1-2` and `-3` consume. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — the layer inf–res ShortComplex
noncomputable def layerInfResDiagram (hn : 1 ≤ n) :
    ShortComplex (LayerInfResIndexCat U ⥤ ModuleCat.{u} k) :=
  ShortComplex.mk (layerInfResInf A n U) (layerInfResRes A n U) (by
    ext V
    rw [NatTrans.comp_app, layerInfResInf_app, layerInfResRes_app,
      layerInfResInfApp_comp_resApp_zero A n U V hn]
    rfl)
/-! ### Transparency of the wrapper definitions

The ten definitions below are transparent wrappers (a predicate, a constant functor, two
`ModuleCat.of`/`ofHom` relabels, a `MonoidHom.codRestrict`, a `Rep.ofHom` of `Submodule.inclusion`,
a `Rep.mkIso`, two composites of known maps and the functor assembled from them), so they are
declared `implicit_reducible`: proofs about them then typecheck at `.implicit` transparency and the
`ours` seams they would otherwise create disappear (PORT_STANDARD.md §3 rule 3, `verdict: tagged`
in `dashboard/definitions/<Fully.Qualified.Name>.json`). The tags are grouped into a single
`attribute` command purely so that the ten wrapper definitions and the reason they are transparent
are documented in one place; an inline `@[implicit_reducible]` prefix would be equally acceptable,
since `sig_set` in scripts/port_gate_check.py strips attribute prefixes before comparing statements
against `port-source`. -/
attribute [implicit_reducible]
  layerInfResIndex layerInfResRightObj layerInfResLeft layerInfResRangeMap layerInfResCoeffIncl
  layerInfResRightMap layerInfResRight layerInfResInfApp layerInfResResApp layerCoeffIso

end CFT.ProfiniteCohomology
