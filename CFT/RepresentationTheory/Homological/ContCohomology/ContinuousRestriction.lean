/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.RestrictionLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.HSideColimit


/-!
# Part 7: continuous per-layer restriction data (functor-limit clause (b))

This module supplies the **data** (faithful, `sorry`-free) underlying the
continuous analogue of the discrete finite-layer restriction
`ContinuousCohomology.layerRes` / `TateCohomology.res`, needed to re-base the
packaged clause (b) statement `res_eq_isColimitMap_layerRes` onto continuous
cohomology (see the parent task `profinite-cohom-1-3-2-1-3-1`).

It mirrors the `continuousInf` / `continuousInflationMap` specialisation of Mathlib's
group-pullback map `ContinuousCohomology.map` in `CFT/ProfiniteCohomology/Inflation.lean`,
replacing the quotient projections by the restriction quotient map
`restrictionQuotientMap H U : H/(H∩U) →* G/U` (for a subgroup `H ⊆ G`), bundled as the
continuous monoid homomorphism `contRestrictionQuotientMap H U`, and the coefficient
inclusion `A^U ↪ A^{H∩U}`.

## Main definitions

* `contSubtype H`, `contRestrictionQuotientMap H U` — the inclusion `H ↪ G` and the
  finite-layer map `H/(H∩U) → G/U` as continuous monoid homomorphisms.
* `continuousCoeffLayerRes A H U` — the `H/(H∩U)`-equivariant coefficient
  inclusion `A^U ↪ A^{H∩U}` (topological analogue of `fixedInclRes`; modelled on
  `coeffInfl`).
* `continuousLayerRes A H U n` — the per-layer continuous restriction
  `Hⁿ_cont(G/U, A^U) ⟶ Hⁿ_cont(H/(H∩U), A^{H∩U})`, whose target is
  definitionally `(finiteLayerSystemCont (Rep.res H.subtype A) n).obj`
  `((restrictionIndexFunctor H).obj (op U))`.
* `continuousCoeffRes A H` — the identity coefficient inclusion
  `res H.subtype (discreteModel A) ⟶ discreteModel (Rep.res H.subtype A)`.
* `continuousRes A H n` — the total continuous restriction
  `Hⁿ_cont(G, A) ⟶ Hⁿ_cont(H, A)`.

## Reuse

The group-pullback map `ContinuousCohomology.map` (any continuous group hom), with its
`map_comp` and the staged congruence `ContinuousCohomology.map_congr`
(`CFT/.../ContCohomology/Functoriality.lean`), and `continuousCohomology` come
from Mathlib's `ContinuousCohomology`; `coeffInfl`, `coeffInf`, `continuousInf` and
`continuousInflationMap` from `CFT/ProfiniteCohomology/Inflation.lean`; the discrete-side
originals ported here
are `restrictionQuotientMap` / `invariants_le_res` / `fixedInclRes` / `layerRes`
from `CFT/ProfiniteCohomology/RestrictionLimit.lean` and the reindexing data
`restrictionONS` / `restrictionIndexFunctor` from
`CFT/ProfiniteCohomology/HSideColimit.lean`.

## Reshape (`tasks/sources/CONTCOHOM_TOPREP.md` §2)

At `port-source` this module was stated on `Action (TopModuleCat k) _`: the coefficients were
`fixedRepTop A U`, the maps `continuousGroupPullbackCochains φ hφ _` followed by
`(homogeneousCochains k _).map f`, passed to homology, and the two coefficient coherences
were `HEq`s fed to `cgpc_congr`. On
Mathlib's `TopRep` API the coefficients are `(relInvariantsFunctor k U).obj (discreteModel A)`,
each map is one `ContinuousCohomology.map φ f n`, and the coherences
(`continuousCoeffLayerRes_infl_heq`, `continuousCoeffRes_res_heq`, names kept) compare the
underlying continuous linear maps — the hypothesis of `ContinuousCohomology.map_congr`, which
needs no `HEq` because `res` changes only the action, not the carrier.

-- blueprint.tex profinite-cohom:functor-limit (b) (continuous finite-layer restriction data)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopRep

namespace ContinuousCohomology

universe u

section ContinuousRestriction

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep k G) (H : Subgroup G)

/-- The inclusion `H ↪ G` of a subgroup, as a continuous monoid homomorphism.

`@[implicit_reducible]`: a transparent wrapper — `H.subtype` bundled with the `Prop` field
`continuous_subtypeVal`. -/
@[implicit_reducible]
def contSubtype : H →ₜ* G where
  toMonoidHom := H.subtype
  continuous_toFun := continuous_subtypeVal

/-- The finite-layer map `restrictionQuotientMap H U : H/(H∩U) →* G/U`, as a continuous
monoid homomorphism out of `H ⧸ restrictionONS H U` (the H-side layer group of
`finiteLayerSystemCont (Rep.res H.subtype A)`, reindexed by `restrictionIndexFunctor H`).

`@[implicit_reducible]`: a transparent wrapper — `QuotientTopGroup.map` of `contSubtype H`,
whose underlying monoid hom is `restrictionQuotientMap H U`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (`H⧸(H∩U) ↪ G⧸U`)
@[implicit_reducible]
noncomputable def contRestrictionQuotientMap (U : OpenNormalSubgroup G) :
    H ⧸ (restrictionONS H U : Subgroup H) →ₜ* G ⧸ (U : Subgroup G) :=
  QuotientTopGroup.map (restrictionONS H U : Subgroup H) (U : Subgroup G) (contSubtype H)
    (show (U : Subgroup G).subgroupOf H ≤ (U : Subgroup G).comap H.subtype from le_rfl)

/-- The `H/(H∩U)`-equivariant coefficient inclusion `A^U ↪ A^{H∩U}` used by
`continuousLayerRes`: a morphism of topological `H ⧸ (H∩U)`-representations from the
restriction of `A^U` along `contRestrictionQuotientMap H U` to `A^{H∩U}`. Its
underlying map is the codomain restriction of the subspace inclusion `A^U ↪ A` (a
`U`-invariant element is a fortiori `(H∩U)`-invariant); equivariance follows by
`QuotientGroup.induction_on`. Topological analogue of `fixedInclRes`, modelled on
`coeffInfl`.

`@[implicit_reducible]`: a transparent wrapper — `TopRep.ofHom` of the codomain restriction
of `Submodule.subtypeL`, the intertwining a `Prop` side goal (the same shape as `coeffInfl`). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (coefficient map `A^U ↪ A^{H∩U}`)
@[implicit_reducible]
noncomputable def continuousCoeffLayerRes (U : OpenNormalSubgroup G) :
    res (contRestrictionQuotientMap H U)
        ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A)) ⟶
      (relInvariantsFunctor k (restrictionONS H U : Subgroup H)).obj
        (discreteModel (Rep.res H.subtype A)) :=
  ofHom ⟨(Submodule.subtypeL _).codRestrict _ fun x h hh => x.property h hh,
    fun g => QuotientGroup.induction_on g fun _ => rfl⟩

omit [DiscreteTopology k] in
/-- Two composites of continuous-cohomology pullback maps agree when the composite group
homomorphisms agree and the composite coefficient morphisms have the same underlying
continuous linear map: `ContinuousCohomology.map_comp` on both sides, then
`ContinuousCohomology.map_congr`. Stated for arbitrary coefficients, so that the dependent
matching of `map_congr`'s coefficient argument (of type `res (φ.comp ψ) X ⟶ Z`) against the
composite `(resFunctor ψ).map f ≫ g` happens on variables; at the concrete coefficients of
this file (`relInvariantsFunctor` of a `discreteModel`) that matching unfolds the whole
coefficient representation and times out. The square-shaped use of `map_comp` + `map_congr`
that `port-source` did with `cgpc_congr`. -/
theorem map_comp_map_congr {G₁ G₂ G₃ G₄ : Type u} [Group G₁] [TopologicalSpace G₁]
    [IsTopologicalGroup G₁] [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [Group G₃] [TopologicalSpace G₃] [IsTopologicalGroup G₃]
    [Group G₄] [TopologicalSpace G₄] [IsTopologicalGroup G₄]
    {X : TopRep.{u} k G₁} {Y₁ : TopRep.{u} k G₂} {Y₂ : TopRep.{u} k G₃} {Z : TopRep.{u} k G₄}
    {φ₁ : G₂ →ₜ* G₁} {ψ₁ : G₄ →ₜ* G₂} {φ₂ : G₃ →ₜ* G₁} {ψ₂ : G₄ →ₜ* G₃}
    {f₁ : res φ₁ X ⟶ Y₁} {g₁ : res ψ₁ Y₁ ⟶ Z} {f₂ : res φ₂ X ⟶ Y₂} {g₂ : res ψ₂ Y₂ ⟶ Z}
    (h : φ₁.comp ψ₁ = φ₂.comp ψ₂)
    (hfg : ((resFunctor (ψ₁ : G₄ →* G₂)).map f₁ ≫ g₁).hom.toContinuousLinearMap =
      ((resFunctor (ψ₂ : G₄ →* G₃)).map f₂ ≫ g₂).hom.toContinuousLinearMap) (n : ℕ) :
    ContinuousCohomology.map φ₁ f₁ n ≫ ContinuousCohomology.map ψ₁ g₁ n =
      ContinuousCohomology.map φ₂ f₂ n ≫ ContinuousCohomology.map ψ₂ g₂ n := by
  rw [← ContinuousCohomology.map_comp, ← ContinuousCohomology.map_comp]
  exact ContinuousCohomology.map_congr h hfg n

variable (n : ℕ)

/-- **Continuous finite-layer restriction**
`Hⁿ_cont(G/U, A^U) ⟶ Hⁿ_cont(H/(H∩U), A^{H∩U})` for an open normal `U ⊴ G`. It is
the group-pullback along the restriction quotient map `H/(H∩U) ↪ G/U`, together with
the coefficient inclusion `A^U ↪ A^{H∩U}`, passed to cohomology
(`ContinuousCohomology.map`). The target is definitionally the `(op U)`-component of
the reindexed H-side continuous finite-layer system
`finiteLayerSystemCont (Rep.res H.subtype A) n`. Topological analogue of `layerRes`.

`@[implicit_reducible]`: a transparent wrapper — one `ContinuousCohomology.map` of known maps. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (finite-layer restriction)
@[implicit_reducible]
noncomputable def continuousLayerRes (U : OpenNormalSubgroup G) :
    continuousCohomology n ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A)) ⟶
      (finiteLayerSystemCont (Rep.res H.subtype A) n).obj
        ((restrictionIndexFunctor H).obj (Opposite.op U)) :=
  ContinuousCohomology.map (contRestrictionQuotientMap H U) (continuousCoeffLayerRes A H U) n

/-- The identity coefficient inclusion used by the total continuous restriction
`continuousRes`: a morphism of topological `H`-representations from the restriction of
the discrete model of `A` along `H ↪ G` to the discrete model of `Rep.res H.subtype A`.
The underlying module is literally `A` on both sides, so the map is the identity;
equivariance is the definitional equality of the two `H`-actions `A.ρ (H.subtype g)`.

The two objects of `TopRep k H` are definitionally equal (same carrier `A` with the discrete
topology, same action), so the map is `𝟙` (as for `discreteModelResSubgroupMapIso`).

`@[implicit_reducible]`: a transparent wrapper — the identity morphism, retyped. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (coefficient identity `A ↪ A`)
@[implicit_reducible]
noncomputable def continuousCoeffRes :
    res (contSubtype H) (discreteModel A) ⟶ discreteModel (Rep.res H.subtype A) :=
  𝟙 _

/-- **Total continuous restriction** `Hⁿ_cont(G, A) ⟶ Hⁿ_cont(H, A)` for a
subgroup `H ⊆ G` and discrete coefficient `A`. It is the group-pullback along the
inclusion `H ↪ G` (`contSubtype H`), together with the identity coefficient inclusion
`continuousCoeffRes`, passed to cohomology (`ContinuousCohomology.map`).
Topological analogue of `TateCohomology.res`.

`@[implicit_reducible]`: a transparent wrapper — one `ContinuousCohomology.map` of known maps. -/
-- blueprint.tex profinite-cohom:functor-limit (b) / foundations:res (total restriction)
@[implicit_reducible]
noncomputable def continuousRes :
    continuousCohomology n (discreteModel A) ⟶
      continuousCohomology n (discreteModel (Rep.res H.subtype A)) :=
  ContinuousCohomology.map (contSubtype H) (continuousCoeffRes A H) n

omit [IsTopologicalGroup G] in
/-- **Coefficient coherence for the restriction naturality square.** The two
coefficient composites over `H ⧸ (H∩V)` obtained by going around the square —
`A^U ↪ A^V ↪ A^{H∩V}` (inflate then restrict) versus `A^U ↪ A^{H∩U} ↪ A^{H∩V}`
(restrict then inflate) — have the same underlying continuous linear map (their domains
are the restrictions of `A^U` along the two equal-but-not-defeq group homs `qG ∘ rV` and
`rU ∘ qH`, with the same carrier). Both are the inclusion `A^U ↪ A^{H∩V}`. This is the
hypothesis of `ContinuousCohomology.map_congr`; at `port-source` it was an `HEq` for
`cgpc_congr`. Restriction analogue of `coeffInfl_comp_heq`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (coefficient coherence of the square)
lemma continuousCoeffLayerRes_infl_heq {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    ((resFunctor (contRestrictionQuotientMap H V : H ⧸ (restrictionONS H V : Subgroup H) →*
          G ⧸ (V : Subgroup G))).map (coeffInfl (discreteModel A) h) ≫
        continuousCoeffLayerRes A H V).hom.toContinuousLinearMap
      = ((resFunctor (QuotientTopGroup.map (restrictionONS H V : Subgroup H)
            (restrictionONS H U : Subgroup H) (.id H) (Subgroup.subgroupOf_mono H h) :
              H ⧸ (restrictionONS H V : Subgroup H) →* H ⧸ (restrictionONS H U : Subgroup H))).map
          (continuousCoeffLayerRes A H U) ≫
        coeffInfl (discreteModel (Rep.res H.subtype A)) (V := restrictionONS H V)
          (U := restrictionONS H U) (Subgroup.subgroupOf_mono H h)).hom.toContinuousLinearMap := by
  ext
  rfl

/-- **Naturality square of the continuous finite-layer restriction.** For `V ≤ U`
(both open normal in `G`), inflating `G ⧸ V ↠ G ⧸ U` and then restricting to
`H ⧸ (H∩V) ↪ G ⧸ V` agrees with restricting to `H ⧸ (H∩U) ↪ G ⧸ U` and then
inflating `H ⧸ (H∩V) ↠ H ⧸ (H∩U)`. Continuous analogue of the discrete
`layerResNatTrans.naturality` / `restrictionQuotientMap_comp_infl`; reduces to the
group-hom square plus the coefficient coherence (`continuousCoeffLayerRes_infl_heq`)
through `ContinuousCohomology.map_comp` / `map_congr`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (naturality of the continuous restriction)
theorem continuousInflationMap_comp_continuousLayerRes {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    continuousInflationMap (discreteModel A) n h ≫ continuousLayerRes A H n V
      = continuousLayerRes A H n U ≫
        continuousInflationMap (discreteModel (Rep.res H.subtype A)) n
          (show ((restrictionONS H V : Subgroup H)) ≤ (restrictionONS H U : Subgroup H) from
            Subgroup.subgroupOf_mono H h) := by
  rw [continuousLayerRes, continuousLayerRes]
  refine map_comp_map_congr ?_ (continuousCoeffLayerRes_infl_heq A H h) n
  ext ⟨_⟩
  rfl

/-- **Continuous finite-layer restriction natural transformation.** Assembles the
per-layer continuous restrictions `continuousLayerRes A H n U` over the open
normal `U ⊴ G` into a natural transformation between the continuous finite-layer
systems, with naturality given by `continuousInflationMap_comp_continuousLayerRes`.
Continuous analogue of `layerResNatTrans` (`RestrictionLimit.lean`).

`@[implicit_reducible]`: a transparent wrapper — `NatTrans.mk` of the known components
`continuousLayerRes A H n U.unop`, naturality a `Prop` field. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (continuous restriction natural transformation)
@[implicit_reducible]
noncomputable def continuousLayerResNatTrans :
    finiteLayerSystemCont A n ⟶
      restrictionIndexFunctor H ⋙ finiteLayerSystemCont (Rep.res H.subtype A) n where
  app U := continuousLayerRes A H n U.unop
  naturality {U V} f :=
    continuousInflationMap_comp_continuousLayerRes A H n
      (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx)

omit [IsTopologicalGroup G] in
/-- **Coefficient coherence for the cocone-morphism square** (`res` vs `layerRes`).
The two coefficient composites over `H` obtained by going around the square —
`A^U ↪ A^{H∩U} ↪ A` (restrict then include) versus `A^U ↪ A ↪ A` (include then
restrict) — have the same underlying continuous linear map (their domains are the
restrictions of `A^U` along the two equal-but-not-defeq group homs
`restrictionQuotientMap H U ∘ mk'(H∩U)` and `mk' U ∘ H.subtype`, with the same carrier).
Both are the inclusion `A^U ↪ A`. The hypothesis of `ContinuousCohomology.map_congr`; at
`port-source` an `HEq` for `cgpc_congr`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (coefficient coherence of the res square)
lemma continuousCoeffRes_res_heq (U : OpenNormalSubgroup G) :
    ((resFunctor (QuotientTopGroup.mk (restrictionONS H U : Subgroup H) :
          H →* H ⧸ (restrictionONS H U : Subgroup H))).map (continuousCoeffLayerRes A H U) ≫
        coeffInf (discreteModel (Rep.res H.subtype A))
          (restrictionONS H U : Subgroup H)).hom.toContinuousLinearMap
      = ((resFunctor (contSubtype H : H →* G)).map (coeffInf (discreteModel A) (U : Subgroup G)) ≫
        continuousCoeffRes A H).hom.toContinuousLinearMap := by
  ext
  rfl

/-- **Cocone-morphism square for the continuous restriction** (per layer). For an
open normal `U ⊴ G`, the finite-layer continuous restriction followed by the
canonical inflation into `Hⁿ_cont(H, A)` agrees with the canonical inflation into
`Hⁿ_cont(G, A)` followed by the total continuous restriction `continuousRes`.
Passing to the colimit over `U` yields the packaged clause (b). Continuous
analogue of `layerRes_comp_canonicalInf`; reduces to the group-hom square
`restrictionQuotientMap_comp_mk'` plus the coefficient coherence
`continuousCoeffRes_res_heq` through `ContinuousCohomology.map_comp` / `map_congr`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (res is the colimit of layer res)
theorem continuousLayerRes_comp_continuousInf (U : OpenNormalSubgroup G) :
    continuousLayerRes A H n U ≫
        continuousInf (discreteModel (Rep.res H.subtype A)) n (restrictionONS H U : Subgroup H)
      = continuousInf (discreteModel A) n (U : Subgroup G) ≫ continuousRes A H n := by
  rw [continuousLayerRes, continuousRes]
  refine map_comp_map_congr ?_ (continuousCoeffRes_res_heq A H U) n
  ext
  rfl

end ContinuousRestriction

section Packaged

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G)

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Packaged clause (b), continuous form** (`profinite-cohom:functor-limit`).
For a closed subgroup `H ⊆ G` of a profinite group and a discrete `G`-module `A`,
the total continuous restriction `res^G_H` is the map on colimits induced by the
per-layer continuous restrictions `continuousLayerResNatTrans`, between the
`G`-side continuous finite-layer colimit `Hⁿ_cont(G, A)` and the `H`-side one
`Hⁿ_cont(H, A)`. The two colimit witnesses `hcolG` (G-side) and `hcolH`
(H-side) are taken as *hypotheses* rather than obtained from the still-open
colimit-existence lemmas, keeping this deliverable fully sorry-free: its only
content is that the induced colimit map equals `res`, which reduces to the
per-layer cocone-morphism square `continuousLayerRes_comp_continuousInf`.
Downstream callers supply the witnesses via `isColimit_finiteLayerCocone` /
`isColimit_whisker_finiteLayerCocone` once `profinite-cohom-1-2-1` lands.
Continuous analogue of the discrete `isColimitMap_layerResNatTrans_eq_res`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (packaged form: res = varinjlim layerRes)
theorem res_eq_isColimitMap_layerRes (n : ℕ)
    (hcolG : IsColimit (finiteLayerCocone A n))
    (_hcolH : IsColimit ((finiteLayerCocone (Rep.res H.subtype A) n).whisker
        (restrictionIndexFunctor H))) :
      IsColimit.map hcolG
          ((finiteLayerCocone (Rep.res H.subtype A) n).whisker (restrictionIndexFunctor H))
          (continuousLayerResNatTrans A H n)
        = continuousRes A H n := by
  refine hcolG.hom_ext (fun U => ?_)
  rw [IsColimit.ι_map]
  -- goal (after ι_map): `α.app U ≫ (whisker cocone).ι.app U`
  --   = `(finiteLayerCocone A n).ι.app U ≫ continuousRes`, i.e. the per-layer square.
  exact continuousLayerRes_comp_continuousInf A H n U.unop

end Packaged

end ContinuousCohomology
