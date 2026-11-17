/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResDiagram

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResMidColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResUSideColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResUSideColimitConj

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInflationRestriction

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousRestriction

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayerResSquare

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousRestrictionConjugation

public import CFT.RepresentationTheory.Homological.ContCohomology.ClosedSubgroupColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousLayerTransportRes

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteDiscreteComparison

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerAgreement

public import CFT.RepresentationTheory.Homological.ContCohomology.FilteredColimitExact

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousDimensionShift

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousDimensionShiftIso

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousDimensionShiftLES

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInvariantsShortExact

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResContShiftLayerDeltaNat

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousChangeCompat

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResRecColim

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResUSideConjDelta

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerAgreementDelta

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInflationDelta

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Part 7: the continuous higher inflation–restriction exact sequence

This module states the **continuous / profinite** higher inflation–restriction
exact sequence (`foundations:inf-res`, continuous form), the sound route feeding
the proof of `mono_continuousInf` (task `triviality-2-3-1-1-1`).

For a profinite group `G`, a discrete `G`-module `A : Rep k G`, an open normal
subgroup `U ⊴ G` (finite quotient `G ⧸ U`) and `n ≥ 1`, and under the
intermediate vanishing of the continuous cohomology of the (profinite) subgroup
`↥U`,
`Hⁱ_cont(↥U, res A) = 0` for `1 ≤ i ≤ n-1`, the sequence

`0 → Hⁿ_cont(G ⧸ U, A^U) --continuousInf--> Hⁿ_cont(G, A) --continuousRes--> Hⁿ_cont(↥U, res A)`

is exact at the inflation term `Hⁿ_cont(G ⧸ U, A^U)` (i.e. `continuousInf` is a
monomorphism) and at the middle term `Hⁿ_cont(G, A)`.

## Why the finite-layer-assembly route is unsound

The alternative route (`triviality-2-3-1-1-1-2*`, now deleted) tried to obtain
`Mono (continuousInf (discreteModel A) n (U : Subgroup G))` from monomorphy of a cofinal set of
finite-layer
transitions `continuousInflationMap A n (V ≤ U)`.  That is unsound for `n ≥ 3`: a
filtered colimit being `0` does **not** force a cofinal set of its terms to
vanish, so no cofinal set of transition monomorphisms exists in general.  The
genuine continuous inflation–restriction exact sequence stated here is the
correct replacement.

## Main statements

* `ContinuousCohomology.continuousInf_comp_continuousRes` — the composite
  inflation-then-restriction is the zero map (the sequence is a complex).
* `ContinuousCohomology.continuousInfResShortComplex` — the associated short
  complex in `ModuleCat k` (forgetting the topology on the continuous cohomology
  groups).
* `ContinuousCohomology.continuousInfResShortComplex_exact` — exactness at the
  middle term `Hⁿ_cont(G, A)` under the intermediate vanishing on `↥U`.
* `ContinuousCohomology.mono_continuousInf` — left-exactness: the
  continuous inflation `continuousInf A n U` is a monomorphism under the
  intermediate vanishing.  This is the public API `mono_continuousInf`
  (previously forward-referenced as a `sorry` in
  `ContinuousInflationRestriction.lean`), now proved here (task
  `triviality-2-3-1-1-1`) where the exact-sequence machinery is available.

## Provenance / reuse

The exact sequence is the continuous transport of the abstract degree-`n`
inflation–restriction sequence `TateCohomology.fiveTermInfResHigher_exact` /
`TateCohomology.infResComplexHigher_mono`
(`CFT/Foundations/InflationRestriction.lean`, `foundations:inf-res`), fed through
the closed-subgroup colimit `isColimit_uSideLayerCocone`
(`ClosedSubgroupColimit.lean`) and the finite continuous↔abstract comparison
`isZero_continuousCohomology_discreteModel_iff` (`FiniteDiscreteComparison.lean`)
so that the intermediate vanishing holds on the whole `↥U`-system rather than per
finite layer.

-- blueprint.tex foundations:inf-res (higher inflation–restriction, continuous form)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep.{u, u, u} k G) (n : ℕ) (U : OpenNormalSubgroup G)

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **The continuous inflation–restriction complex.** For an open normal
subgroup `U ⊴ G` of a profinite group `G` and a discrete `G`-module `A`, the
composite of the continuous inflation
`continuousInf A n U : Hⁿ_cont(G ⧸ U, A^U) ⟶ Hⁿ_cont(G, A)` with the total
continuous restriction to the (profinite) subgroup `↥U`,
`continuousRes A ↑U n : Hⁿ_cont(G, A) ⟶ Hⁿ_cont(↥U, res A)`, is the zero map:
restricting an inflated class to the normal subgroup along which one inflated is
trivial.  Continuous transport of `TateCohomology.res_comp_inf` /
`infResComplexHigher` (`foundations:inf-res`).

The hypothesis `1 ≤ n` is genuinely required: at `n = 0` the composite
inflate-then-restrict is the inclusion `A^G ↪ A^U`, which is not zero; the
abstract source `TateCohomology.infResComplexHigher` likewise carries `1 ≤ n`.
(The old signature omitting `hn` was unprovable at `n = 0`; there are no
external callers, and both sibling deliverables only ever invoke it under the
same intermediate-vanishing hypotheses, which already imply `1 ≤ n`.)

Proof: by the per-layer cocone-morphism square
`continuousLayerRes_comp_continuousInf` at the *top* layer `U` (with `H := ↑U`),
the composite equals `continuousLayerRes A ↑U n U ≫ continuousInf (res A) n
(restrictionONS ↑U U)`.  But `restrictionONS ↑U U = (↑U).subgroupOf ↑U = ⊤`, so
the H-side inflation `continuousInf (res A) n (restrictionONS ↑U U)` issues from
`Hⁿ_cont(↥U ⧸ ⊤, …)`, the continuous cohomology of the *trivial* group; for
`n ≥ 1` that group is a zero object
(`isZero_continuousCohomology_discreteModel_iff_groupCohomology` +
`isZero_groupCohomology_succ_of_subsingleton`), hence the inflation is `0`. -/
-- blueprint.tex foundations:inf-res (inf then res is zero, continuous form)
theorem continuousInf_comp_continuousRes (hn : 1 ≤ n) :
    continuousInf (discreteModel A) n (U : Subgroup G) ≫ continuousRes A (U : Subgroup G) n
      = 0 := by
  -- Rewrite the target composite as the top-layer cocone-morphism composite.
  rw [← continuousLayerRes_comp_continuousInf A (U : Subgroup G) n U]
  -- The remaining H-side inflation factors through the cohomology of the
  -- trivial group `↥U ⧸ ⊤`, which vanishes in positive degree.
  have hsub :
      Subsingleton (↥(U : Subgroup G) ⧸
        ((restrictionONS (U : Subgroup G) U : Subgroup ↥(U : Subgroup G)))) := by
    have htop : (restrictionONS (U : Subgroup G) U : Subgroup ↥(U : Subgroup G)) = ⊤ := by
      rw [restrictionONS_toSubgroup]; exact Subgroup.subgroupOf_self _
    rw [htop]; exact QuotientGroup.subsingleton_quotient_top
  have : DiscreteTopology (↥(U : Subgroup G) ⧸
      ((restrictionONS (U : Subgroup G) U : Subgroup ↥(U : Subgroup G)))) :=
    QuotientGroup.discreteTopology_iff.mpr (restrictionONS (U : Subgroup G) U).isOpen'
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hgz : IsZero (groupCohomology
      (Rep.quotientToInvariants (Rep.res (U : Subgroup G).subtype A)
        ((restrictionONS (U : Subgroup G) U : Subgroup ↥(U : Subgroup G)))) (m + 1)) :=
    isZero_groupCohomology_succ_of_subsingleton _ _
  -- The middle object (`continuousLayerRes`'s codomain, i.e. the H-side
  -- inflation's source) is a zero object: it is the continuous cohomology of the
  -- relative invariants, isomorphic (`relInvariantsDiscreteModelIso`) to the
  -- continuous cohomology of the discrete model of the fixed points.
  have hzero : IsZero ((finiteLayerSystemCont (Rep.res (U : Subgroup G).subtype A) (m + 1)).obj
        ((restrictionIndexFunctor (U : Subgroup G)).obj (Opposite.op U))) :=
    ((isZero_continuousCohomology_discreteModel_iff_groupCohomology k _
      (Rep.quotientToInvariants (Rep.res (U : Subgroup G).subtype A)
        ((restrictionONS (U : Subgroup G) U : Subgroup ↥(U : Subgroup G)))) (m + 1)).mpr
      hgz).of_iso ((ContinuousCohomology.functor k _ (m + 1)).mapIso
        (relInvariantsDiscreteModelIso (Rep.res (U : Subgroup G).subtype A)
          ((restrictionONS (U : Subgroup G) U : Subgroup ↥(U : Subgroup G)))))
  -- Hence the first factor `continuousLayerRes` is already the zero map, so the
  -- composite vanishes.
  rw [hzero.eq_of_tgt (continuousLayerRes A (U : Subgroup G) (m + 1) U) 0, zero_comp]

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The forgotten (topology-free) inflation–restriction complex is a complex in
`ModuleCat k`: the composite of the forgetful images of `continuousInf` and
`continuousRes` is zero. -/
-- blueprint.tex foundations:inf-res (forgetful complex condition)
theorem forget_continuousInf_comp_continuousRes (hn : 1 ≤ n) :
    (forgetTopModuleCat k).map (continuousInf (discreteModel A) n (U : Subgroup G)) ≫
        (forgetTopModuleCat k).map (continuousRes A (U : Subgroup G) n) = 0 := by
  rw [← Functor.map_comp, continuousInf_comp_continuousRes A n U hn, Functor.map_zero]

/-! ### The corestricted continuous restriction into the `G ⧸ U`-invariants

The blueprint's higher inflation–restriction sequence (`foundations:inf-res`)
has right term `Hⁿ(H, A)^{G/H}` — the `G/H`-*invariants* of `Hⁿ(H, A)`, not the
full group.  Faithfulness therefore requires the third term of
`continuousInfResShortComplex` to be `Hⁿ_cont(↥U, res A)^{G ⧸ U}`, realised here
as `uSideColimConjInvariants A U n`
(`ContinuousInfResUSideColimitConj.lean`), the `G ⧸ U`-invariants of the layer
colimit apex `≅ Hⁿ_cont(↥U, res A)` (apex iso `uSideLayerInfResColimIso`,
`ContinuousInfResUSideColimit.lean`).  The continuous restriction is corestricted
into it: the image of a *global* class under restriction to `↥U` is `G ⧸ U`-fixed
(the continuous transport of `TateCohomology.res_mem_invariants`,
`foundations:conj` Prop. 1.29).  -/

/-- **The forgotten continuous restriction, transported into the layer colimit
apex.**  Composite of the forgetful restriction
`(forget).map (continuousRes A ↑U n) : Hⁿ_cont(G, A) ⟶ Hⁿ_cont(↥U, res A)` with
the inverse of the `↥U`-side apex iso `uSideLayerInfResColimIso A n U hA`, landing
in `colimit (uSideColimDiagram A U n)` — the object whose `G ⧸ U`-invariants are
`uSideColimConjInvariants A U n`. -/
-- blueprint.tex foundations:inf-res (restriction transported to the layer colimit apex)
@[implicit_reducible]
noncomputable def forgetContinuousResToApex (hA : IsDiscrete A) :
    (forgetTopModuleCat k).obj (continuousCohomology n (discreteModel A)) ⟶
      colimit (uSideColimDiagram A U n) :=
  (forgetTopModuleCat k).map (continuousRes A (U : Subgroup G) n) ≫
    (uSideLayerInfResColimIso A n U hA).inv

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`continuousRes` of a G-side finite-layer class is a single H-side cocone leg.**

For a closed subgroup `H ⊆ G`, a discrete `G`-module `A`, degree `n`, a layer
`W₀ : (OpenNormalSubgroup G)ᵒᵖ` and a layer class
`y : Hⁿ_cont(G ⧸ W₀, A^{W₀})` (in `ModuleCat k`, through `forgetTopModuleCat`),
the total continuous restriction of the forgotten `G`-side finite-layer
coprojection of `y` equals the forgotten canonical `H`-side inflation of the
forgotten continuous layer-restriction of `y`.

This is the per-layer cocone-morphism square `continuousLayerRes_comp_continuousInf`
(`ContinuousRestriction.lean`), read in the reversed direction and evaluated at
`y` after applying `forgetTopModuleCat`.  The forgotten `H`-side inflation
`(forgetTopModuleCat k).map (continuousInf (discreteModel (Rep.res H.subtype A)) n
            (restrictionONS H W₀.unop : Subgroup H))`
is definitionally the cocone leg at `W₀` of the reindexed `H`-side finite-layer
colimit cocone `isColimit_forget_whisker_hSideLayerSystem A H hHc hA n` — the
cocone `(forgetTopModuleCat k).mapCocone ((finiteLayerCocone (Rep.res H.subtype A) n).whisker
(restrictionIndexFunctor H))`, whose `ι.app W₀` is `forget.map` of the
finite-layer leg `continuousInf (discreteModel (Rep.res H.subtype A)) n
            (restrictionONS H W₀.unop : Subgroup H)`
(`finiteLayerCocone_ι_app`).  No colimit-existence input is needed: joint
surjectivity is applied by the assembly (child `-2-3`) to write an arbitrary `x`
in this `forget.map ι y` form.  Second self-contained sub-lemma of the
`continuousRes`↔cocone-leg bridge (task
`triviality-2-3-1-1-1-3-1-1-1-2-4-1-1-1-2-2`). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (res of a layer class = single H-side leg)
theorem forget_continuousRes_finiteLayerCocone_ι
    (H : Subgroup G) (_hHc : IsClosed (H : Set G)) (_hA : IsDiscrete A)
    (W₀ : (OpenNormalSubgroup G)ᵒᵖ)
    (y : (forgetTopModuleCat k).obj ((finiteLayerSystemCont A n).obj W₀)) :
    (forgetTopModuleCat k).map (continuousRes A H n)
        ((forgetTopModuleCat k).map ((finiteLayerCocone A n).ι.app W₀) y)
      = (forgetTopModuleCat k).map
          (continuousInf (discreteModel (Rep.res H.subtype A)) n
            (restrictionONS H W₀.unop : Subgroup H))
          ((forgetTopModuleCat k).map (continuousLayerRes A H n W₀.unop) y) := by
  -- `hHc`/`hA` are recorded in the statement to match the intended H-side cocone
  -- leg, but the identity is the purely per-layer square below.
  -- Combine the two forgotten maps on the LHS into one, unfolding the finite-layer
  -- leg `finiteLayerCocone_ι_app` to `continuousInf`.
  rw [finiteLayerCocone_ι_app]
  -- Reverse the per-layer cocone-morphism square, at the morphism level:
  --   continuousInf (discreteModel A) n (W₀.unop : Subgroup G) ≫ continuousRes A H n
  --     = continuousLayerRes A H n W₀.unop ≫ continuousInf (res A) n (restrictionONS H W₀.unop).
  have key : continuousInf (discreteModel A) n (W₀.unop : Subgroup G) ≫ continuousRes A H n
      = continuousLayerRes A H n W₀.unop
          ≫ continuousInf (discreteModel (Rep.res H.subtype A)) n
            (restrictionONS H W₀.unop : Subgroup H) :=
    (continuousLayerRes_comp_continuousInf A H n W₀.unop).symm
  have h2 := congrArg (fun φ => (forgetTopModuleCat k).map φ) key
  rw [Functor.map_comp, Functor.map_comp] at h2
  have h3 := ConcreteCategory.congr_hom h2 y
  simp only [ConcreteCategory.comp_apply] at h3
  exact h3

/-- **`continuousRes`↔cocone-leg bridge with the explicit `fgc⁻¹` layer class.**

For a discrete `G`-module `A`, degree `n`, an open normal `U ⊴ G`, and any
`x : Hⁿ_cont(G, A)` (through `forgetTopModuleCat`), there is a layer `W` and a
`G`-side representative `y` with `x = forget.map ((finiteLayerCocone A n).ι.app W) y`
such that the `↥U`-side apex iso's inverse of the continuous restriction of `x`
is the standard coprojection `colimit.ι (uSideLayerSystem A ↑U n) W z`, where the
class `z` is pinned to the `finiteGroupCohomologyIso⁻¹` of the per-layer
`↥U`-restriction of `x` (the class named by `uSideLayerInvariantsToApex_apply`):

  `z = fgc_range⁻¹ (TateCohomology.res (fgc_full y))`,

with `fgc_full := finiteGroupCohomologyIso (Rep.quotientToInvariants A W) n` (so `fgc_full y` is the
layer class of `x`, and `TateCohomology.res` of it the per-layer `↥U`-restriction) and
`fgc_range := finiteGroupCohomologyIso (Rep.res ((layerHom ↑U W).range).subtype
(Rep.quotientToInvariants A W)) n`.

Assembly of three landed ingredients:
`forget_continuousRes_finiteLayerCocone_ι` (res of a `G`-layer class = single
`hSide` leg), `hSideLeg_layerTransportNatTrans_app_eq` (per-layer transport ↔
continuous restriction after the `hSide` inflation with exactly this `z`), and
`uSideLayerCocone_ι_app_apply_eq_forget_continuousInf` /
`uSideLayerColimitIso_inv_uSideLayerCocone_ι_app` (cocone-leg description of the
apex iso and its inverse).  The `G`-side representative `y` comes from joint
surjectivity of the forgotten finite-layer colimit
`isColimit_forget_finiteLayerCocone`. -/
-- blueprint.tex triviality:sylow (2) (continuousRes ↔ uSideLayerCocone leg, explicit z)
theorem uSideLayerColimitIso_inv_forget_continuousRes_eq (hA : IsDiscrete A)
    (x : (forgetTopModuleCat k).obj
      (continuousCohomology n (discreteModel A))) :
    ∃ (W : (OpenNormalSubgroup G)ᵒᵖ)
      (y : (forgetTopModuleCat k).obj ((finiteLayerSystemCont A n).obj W)),
      (forgetTopModuleCat k).map ((finiteLayerCocone A n).ι.app W) y = x ∧
      haveI : (W.unop : Subgroup G).Normal := W.unop.isNormal'
      (uSideLayerColimitIso A (U : Subgroup G) hA
            (OpenNormalSubgroup.isClosed_coe U) n).inv
          ((forgetTopModuleCat k).map (continuousRes A (U : Subgroup G) n) x)
        = colimit.ι (uSideLayerSystem A (U : Subgroup G) n) W
            ((finiteGroupCohomologyIso
                  (Rep.res ((layerHom (U : Subgroup G) W.unop).range).subtype
                    (Rep.quotientToInvariants A (W.unop : Subgroup G))) n).inv
              ((TateCohomology.res (Rep.quotientToInvariants A (W.unop : Subgroup G))
                    ((layerHom (U : Subgroup G) W.unop).range) n).hom
                ((contLayerIso A W n).hom
                  y))) := by
  -- Joint surjectivity: pick a layer representative `y` of `x`.
  obtain ⟨W₀, y, hy⟩ := Concrete.isColimit_exists_rep _
    (isColimit_forget_finiteLayerCocone A hA n).some x
  have : (W₀.unop : Subgroup G).Normal := W₀.unop.isNormal'
  -- Repackage the joint-surjectivity fact into the explicit cocone-leg form.
  have hy' : (forgetTopModuleCat k).map ((finiteLayerCocone A n).ι.app W₀) y = x := hy
  refine ⟨W₀, y, hy', ?_⟩
  -- Rewrite `x` as its forgotten `G`-side cocone leg.
  rw [← hy']
  -- res of the `G`-layer class = single `hSide` leg of `continuousLayerRes y`.
  rw [forget_continuousRes_finiteLayerCocone_ι A n (U : Subgroup G)
    (OpenNormalSubgroup.isClosed_coe U) hA W₀ y]
  -- Reverse the per-layer transport compatibility (with the pinned `z`).
  rw [← hSideLeg_layerTransportNatTrans_app_eq A (U : Subgroup G)
    (OpenNormalSubgroup.isClosed_coe U) n W₀ y]
  -- Recognise the `hSide` leg of the transport image as a `uSideLayerCocone` leg.
  rw [← uSideLayerCocone_ι_app_apply_eq_forget_continuousInf A (U : Subgroup G) hA
    (OpenNormalSubgroup.isClosed_coe U) n W₀ _]
  -- Convert the cocone leg back to a standard coprojection.
  rw [uSideLayerColimitIso_inv_uSideLayerCocone_ι_app A (U : Subgroup G) hA
    (OpenNormalSubgroup.isClosed_coe U) n W₀ _]

/-- **Concrete coprojection form of `forgetContinuousResToApex`** (apex-iso
computation, `triviality:sylow` (2)).

For a discrete `G`-module `A` (`hA : IsDiscrete A`), `n : ℕ`, an open normal
`U ⊴ G`, and every `x : Hⁿ_cont(G, A)` (through `forgetTopModuleCat`), the
transported continuous restriction `forgetContinuousResToApex A n U hA` applied
to `x` is a *single coprojection* into the layer colimit apex
`colimit (uSideColimDiagram A U n)`: there is a layer `V : LayerInfResIndexCat U`
(so `V.obj.unop ≤ U`) together with a `G`-side layer representative `y` of `x`
at layer `V` such that

  `(forgetContinuousResToApex A n U hA) x = colimit.ι (uSideColimDiagram A U n) V z`,

where the coprojected class `z` is pinned to `finiteGroupCohomologyIso⁻¹` of the
per-layer `↥U`-restriction of `x`'s layer class — exactly the class named by
`uSideLayerInvariantsToApex_apply`:

  `z = fgc_range⁻¹ (TateCohomology.res (fgc_full y))`.

This is the apex-iso half of `forgetContinuousResToApex_mem_invariants`: it says
nothing about the residual conjugation action, only *where* the restricted class
lands in the colimit apex, with `z` matching the invariants inclusion so the
finite-invariance half can conclude the coprojection is `G ⧸ U`-fixed.

Proof.  Pick any `G`-side representative `x = leg_{W₀}(y₀)` by joint surjectivity
of the forgotten finite-layer colimit (`isColimit_forget_finiteLayerCocone`).
Refine the layer to `Wu := W₀.unop ⊓ U ≤ U` (which lies in
`LayerInfResIndexCat U`), transporting `y₀` along the inflation transition to a
representative `y` at `op Wu`, so `x = leg_{op Wu}(y)` still.  At the layer
`op Wu ≤ U` the `continuousRes`↔cocone-leg chain
(`forget_continuousRes_finiteLayerCocone_ι`,
`hSideLeg_layerTransportNatTrans_app_eq`,
`uSideLayerCocone_ι_app_apply_eq_forget_continuousInf`,
`uSideLayerColimitIso_inv_uSideLayerCocone_ι_app`) — the same chain proving
`uSideLayerColimitIso_inv_forget_continuousRes_eq`, but now anchored at a layer
`≤ U` — identifies `uSideLayerColimitIso.inv (forget.map continuousRes x)` with
the standard coprojection `colimit.ι (uSideLayerSystem A ↑U n) (op Wu) z`.
Since `uSideLayerInfResColimIso = colimitIso ≪≫ uSideLayerColimitIso`, post-
composing with `(Functor.Final.colimitIso (layerInfResIndex U).ι _).inv` and using
`Functor.Final.ι_colimitIso_inv` (applicable because `op Wu = (layerInfResIndex
U).ι.obj V`) lands the coprojection in `colimit (uSideColimDiagram A U n)`. -/
-- blueprint.tex triviality:sylow (2)
--   (apex-iso computation: forgetContinuousResToApex as a single coprojection)
theorem forgetContinuousResToApex_eq_colimit_ι (hA : IsDiscrete A)
    (x : (forgetTopModuleCat k).obj
      (continuousCohomology n (discreteModel A))) :
    ∃ (V : LayerInfResIndexCat U)
      (y : (forgetTopModuleCat k).obj ((finiteLayerSystemCont A n).obj V.obj)),
      (forgetTopModuleCat k).map ((finiteLayerCocone A n).ι.app V.obj) y = x ∧
      haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
      (forgetContinuousResToApex A n U hA) x
        = colimit.ι (uSideColimDiagram A U n) V
            ((finiteGroupCohomologyIso
                  (Rep.res ((layerHom (U : Subgroup G) V.obj.unop).range).subtype
                    (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))) n).inv
              ((TateCohomology.res (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
                    ((layerHom (U : Subgroup G) V.obj.unop).range) n).hom
                ((contLayerIso A V.obj n).hom
                  y))) := by
  -- Length (≈60 lines, a third comments): necessary — joint surjectivity, the refinement of the
  -- representative to a layer `≤ U` (cocone compatibility), then the four-step bridge chain
  -- (`forget_continuousRes_finiteLayerCocone_ι`, transport, cocone leg, apex inverse) and the
  -- cofinality `ι_colimitIso_inv`. The bridge chain is shared with
  -- `uSideLayerColimitIso_inv_forget_continuousRes_eq` but at a different layer; no further lemma
  -- is reused elsewhere. Strategy direct, not circular.
  -- Joint surjectivity: a `G`-side representative of `x` at some layer `op W₀`.
  obtain ⟨⟨W₀⟩, y₀, hy₀⟩ := Concrete.isColimit_exists_rep _
    (isColimit_forget_finiteLayerCocone A hA n).some x
  simp only [Functor.mapCocone_ι_app] at hy₀
  -- Normalise the composed-functor object type of the representative so it reads
  -- `forget.obj (finiteLayerSystemCont.obj …)` (rather than `(… ⋙ …).obj`).
  set y₀ : (forgetTopModuleCat k).obj ((finiteLayerSystemCont A n).obj (Opposite.op W₀)) := y₀
    with hy₀'def
  -- Refine to a layer `Wu = W₀ ⊓ U ≤ U` lying in `LayerInfResIndexCat U`.
  set Wu : OpenNormalSubgroup G := W₀ ⊓ U with hWu
  have hWuW : Wu ≤ W₀ := inf_le_left
  have hWuU : ((Opposite.op Wu).unop : Subgroup G) ≤ (U : Subgroup G) := by
    exact_mod_cast (inf_le_right : W₀ ⊓ U ≤ U)
  have : (Wu : Subgroup G).Normal := Wu.isNormal'
  -- Transport the representative to the refined layer `op Wu`.
  set y : (forgetTopModuleCat k).obj ((finiteLayerSystemCont A n).obj (Opposite.op Wu)) :=
    (forgetTopModuleCat k).map ((finiteLayerSystemCont A n).map ((homOfLE hWuW).op)) y₀
    with hy_def
  -- `x` is still the layer leg of the refined representative `y`.  Built by
  -- `Eq.trans` from the (well-typed) cocone-compatibility square and `hy₀`, to
  -- avoid re-stating the leg equation (whose codomain is the unreduced
  -- `(const pt).obj (op Wu)`).
  have hw := (finiteLayerCocone A n).w ((homOfLE hWuW).op)
  have hw' := congrArg (fun φ => (forgetTopModuleCat k).map φ) hw
  rw [Functor.map_comp] at hw'
  have hval := ConcreteCategory.congr_hom hw' y₀
  rw [ModuleCat.comp_apply] at hval
  rw [← hy_def] at hval
  have hxy := hval.trans hy₀
  refine ⟨⟨Opposite.op Wu, hWuU⟩, y, hxy, ?_⟩
  -- The `↥U`-side apex-iso inverse of the continuous restriction is the standard
  -- coprojection at layer `op Wu` (the bridge chain, anchored at `op Wu ≤ U`).
  have hbridge : (uSideLayerColimitIso A (U : Subgroup G) hA
          (OpenNormalSubgroup.isClosed_coe U) n).inv
        ((forgetTopModuleCat k).map (continuousRes A (U : Subgroup G) n) x)
      = colimit.ι (uSideLayerSystem A (U : Subgroup G) n) (Opposite.op Wu)
          ((finiteGroupCohomologyIso
                (Rep.res ((layerHom (U : Subgroup G) (Opposite.op Wu).unop).range).subtype
                  (Rep.quotientToInvariants A ((Opposite.op Wu).unop : Subgroup G))) n).inv
            ((TateCohomology.res (Rep.quotientToInvariants A ((Opposite.op Wu).unop : Subgroup G))
                  ((layerHom (U : Subgroup G) (Opposite.op Wu).unop).range) n).hom
              ((contLayerIso A (Opposite.op Wu) n).hom
                y))) := by
    rw [← hxy]
    rw [forget_continuousRes_finiteLayerCocone_ι A n (U : Subgroup G)
      (OpenNormalSubgroup.isClosed_coe U) hA (Opposite.op Wu) y]
    rw [← hSideLeg_layerTransportNatTrans_app_eq A (U : Subgroup G)
      (OpenNormalSubgroup.isClosed_coe U) n (Opposite.op Wu) y]
    rw [← uSideLayerCocone_ι_app_apply_eq_forget_continuousInf A (U : Subgroup G) hA
      (OpenNormalSubgroup.isClosed_coe U) n (Opposite.op Wu) _]
    rw [uSideLayerColimitIso_inv_uSideLayerCocone_ι_app A (U : Subgroup G) hA
      (OpenNormalSubgroup.isClosed_coe U) n (Opposite.op Wu) _]
  -- Unfold `forgetContinuousResToApex` and split the apex-iso inverse.
  simp only [forgetContinuousResToApex]
  rw [ModuleCat.comp_apply, uSideLayerInfResColimIso, Iso.trans_inv, ModuleCat.comp_apply,
    hbridge]
  -- Convert the coprojection at `op Wu = (layerInfResIndex U).ι.obj V` back into
  -- `colimit (uSideColimDiagram A U n)` via `ι_colimitIso_inv`.
  exact ConcreteCategory.congr_hom
    (Functor.Final.ι_colimitIso_inv (F := (layerInfResIndex U).ι)
      (G := uSideLayerSystem A (U : Subgroup G) n) ⟨Opposite.op Wu, hWuU⟩) _
/-- **The restricted class is `G ⧸ U`-invariant** (`foundations:conj`, Prop. 1.29,
continuous form): the image of any global class in `Hⁿ_cont(G, A)` under
restriction to `↥U`, transported into the layer colimit apex, lies in the
`G ⧸ U`-conjugation invariants `(uSideColimConjRepresentation A U n).invariants`.
This is the continuous transport of `TateCohomology.res_mem_invariants`:
restriction of a class coming from the whole group `G` is fixed by the residual
`G ⧸ U`-action, since the outer conjugation acts trivially on classes inflated
from `G`. -/
-- blueprint.tex foundations:inf-res / foundations:conj (Prop. 1.29)
--   (res of a global class is G/U-invariant)
theorem forgetContinuousResToApex_mem_invariants (hA : IsDiscrete A)
    (x : (forgetTopModuleCat k).obj (continuousCohomology n (discreteModel A))) :
    (forgetContinuousResToApex A n U hA).hom x
      ∈ (uSideColimConjRepresentation A U n).invariants := by
  -- Apex-iso computation (child `…-1`): the transported class is the single
  -- coprojection at some layer `V ≤ U` of `finiteGroupCohomologyIso⁻¹` of the
  -- per-layer restriction of a `G`-side representative `y` of `x`.
  obtain ⟨V, y, -, hcolim⟩ := forgetContinuousResToApex_eq_colimit_ι A n U hA x
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have := layerHom_range_normal U V.obj.unop
  -- Finite per-layer invariance (child `…-2`): that restricted layer class lies
  -- in the `(G/V)/(U/V)`-conjugation invariants, since it is restricted from the
  -- whole quotient `G ⧸ V`.
  have hz := res_layerHom_range_mem_invariants A U n V
    ((contLayerIso A V.obj n).hom y)
  -- Assembly: the coprojection of the pinned class `z` is exactly the per-layer
  -- invariants inclusion `uSideLayerInvariantsToApex` of the invariant element
  -- `⟨res(…), hz⟩`, whose image is `G ⧸ U`-invariant by the existing
  -- coprojection-invariance lemma.
  have hval : (forgetContinuousResToApex A n U hA).hom x
      = uSideLayerInvariantsToApex A U n V ⟨_, hz⟩ := by
    rw [hcolim, uSideLayerInvariantsToApex_apply]
  rw [hval]
  exact uSideLayerInvariantsToApex_mem_invariants A U n V ⟨_, hz⟩

/-- **The corestricted continuous restriction into the `G ⧸ U`-invariants**
(faithful right map of the continuous inflation–restriction sequence).  Obtained
from `forgetContinuousResToApex` by `LinearMap.codRestrict` into the invariants
submodule, using `forgetContinuousResToApex_mem_invariants`.  Its codomain is the
faithful right term `uSideColimConjInvariants A U n = Hⁿ_cont(↥U, res A)^{G ⧸ U}`,
matching the blueprint's `Hⁿ(H, A)^{G/H}`. -/
-- blueprint.tex foundations:inf-res (restriction corestricted to the G/U-invariants)
noncomputable def continuousResToInvariants (hA : IsDiscrete A) :
    (forgetTopModuleCat k).obj (continuousCohomology n (discreteModel A)) ⟶
      uSideColimConjInvariants A U n :=
  ModuleCat.ofHom
    ((forgetContinuousResToApex A n U hA).hom.codRestrict
      (uSideColimConjRepresentation A U n).invariants
      (forgetContinuousResToApex_mem_invariants A n U hA))

/-- The corestricted restriction, followed by the invariants inclusion
`uSideColimConjInvariantsιApex` into the layer colimit apex, is
`forgetContinuousResToApex` — i.e. corestriction only relabels the codomain. -/
-- blueprint.tex foundations:inf-res (corestriction ≫ inclusion = the apex map)
theorem continuousResToInvariants_comp_ιApex (hA : IsDiscrete A) :
    continuousResToInvariants A n U hA ≫ uSideColimConjInvariantsιApex A U n
      = forgetContinuousResToApex A n U hA :=
  rfl

/-- The invariants inclusion `uSideColimConjInvariantsιApex` is a monomorphism
(the underlying `Submodule.subtype` is injective). -/
-- blueprint.tex triviality:sylow (2) — (colim F)^{G/U} ↪ colim F is mono
instance mono_uSideColimConjInvariantsιApex :
    Mono (uSideColimConjInvariantsιApex A U n) :=
  (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective

/-- The forgotten (topology-free) inflation–restriction complex is a complex in
`ModuleCat k`, with the corestricted right map into the `G ⧸ U`-invariants: the
composite of the forgetful inflation and `continuousResToInvariants` is zero.
The composite into the invariants vanishes because it does so into the full term
(`forget_continuousInf_comp_continuousRes` transported through the apex iso), and
the invariants inclusion `uSideColimConjInvariantsιApex` is a monomorphism. -/
-- blueprint.tex foundations:inf-res (forgetful complex condition, invariants form)
theorem forget_continuousInf_comp_continuousResToInvariants (hn : 1 ≤ n)
    (hA : IsDiscrete A) :
    (forgetTopModuleCat k).map (continuousInf (discreteModel A) n (U : Subgroup G)) ≫
        continuousResToInvariants A n U hA = 0 := by
  rw [← cancel_mono (uSideColimConjInvariantsιApex A U n), Category.assoc,
    continuousResToInvariants_comp_ιApex, zero_comp, forgetContinuousResToApex,
    ← Category.assoc, forget_continuousInf_comp_continuousRes A n U hn, zero_comp]

/-- **The continuous inflation–restriction short complex** in `ModuleCat k`
(topology forgotten on the continuous cohomology groups):

`Hⁿ_cont(G ⧸ U, A^U) --continuousInf--> Hⁿ_cont(G, A) --res--> Hⁿ_cont(↥U, res A)^{G ⧸ U}`.

The right term is the `G ⧸ U`-*invariants* `uSideColimConjInvariants A U n`
(`≅ Hⁿ_cont(↥U, res A)^{G ⧸ U}`), faithful to the blueprint's inf–res right
term `Hⁿ(H, A)^{G/H}` (`foundations:inf-res`); the second map is the
corestricted `continuousResToInvariants`.

Working in `ModuleCat k` (which is abelian, unlike `TopModuleCat k`) lets us use
Mathlib's `ShortComplex` homology API; the forgetful functor `forgetTopModuleCat`
is faithful, so monomorphy/exactness reflected here transports back to the
topological groups.

`@[implicit_reducible]`: a transparent wrapper — `ShortComplex.mk` of the two named maps. -/
-- blueprint.tex foundations:inf-res (inflation–restriction short complex)
@[implicit_reducible]
noncomputable def continuousInfResShortComplex (hn : 1 ≤ n) (hA : IsDiscrete A) :
    ShortComplex (ModuleCat k) :=
  ShortComplex.mk
    ((forgetTopModuleCat k).map (continuousInf (discreteModel A) n (U : Subgroup G)))
    (continuousResToInvariants A n U hA)
    (forget_continuousInf_comp_continuousResToInvariants A n U hn hA)

/-- The first map of `continuousInfResShortComplex` (API lemma): the forgotten continuous
inflation. -/
theorem continuousInfResShortComplex_f (hn : 1 ≤ n) (hA : IsDiscrete A) :
    (continuousInfResShortComplex A n U hn hA).f
      = (forgetTopModuleCat k).map (continuousInf (discreteModel A) n (U : Subgroup G)) :=
  rfl

/-- The second map of `continuousInfResShortComplex` (API lemma): the corestricted
continuous restriction. -/
theorem continuousInfResShortComplex_g (hn : 1 ≤ n) (hA : IsDiscrete A) :
    (continuousInfResShortComplex A n U hn hA).g = continuousResToInvariants A n U hA :=
  rfl

/-- The apex of the middle-term colimit iso `layerInfResMidColimIso` is
**definitionally** the middle term `X₂` of the continuous inflation–restriction
short complex `continuousInfResShortComplex A n U hn`.  Recorded so the
short-complex colimit assembly (`triviality-2-3-1-1-1-3-1-1-1-2-4`) can consume
`layerInfResMidColimIso` as `colimit (layerInfResMid A n U) ≅
(continuousInfResShortComplex A n U hn).X₂`. -/
-- blueprint.tex profinite-cohom:colim (middle-term apex = short-complex X₂)
theorem layerInfResMidColimIso_apex_eq_X₂ (hn : 1 ≤ n) (hA : IsDiscrete A) :
    (forgetTopModuleCat k).obj (continuousCohomology n (discreteModel A)) =
      (continuousInfResShortComplex A n U hn hA).X₂ :=
  rfl

/- **Exactness at the middle term** of the continuous inflation–restriction
sequence.  The deliverable `continuousInfResShortComplex_exact` is stated and
proved further below (after the colimit bridge lemmas it depends on).

Continuous transport of `TateCohomology.fiveTermInfResHigher_exact`
(`foundations:inf-res`) across the `↥U`-side finite-layer colimit
(`isColimit_uSideLayerCocone`) and the finite continuous↔abstract comparison
(`isZero_continuousCohomology_discreteModel_iff`). -/
-- blueprint.tex foundations:inf-res (exactness at Hⁿ(G,A), continuous form)
-- The proof is a transport across the finite-layer colimit diagram; it is
-- given below as `continuousInfResShortComplex_exact` proper, after the colimit
-- bridge lemmas (`layerInfResDiagramColimIso`,
-- `layerInfResDiagram_map_colim_exact`) on which it depends are in scope.

/-! ### Left-exactness: `mono_continuousInf`

The deliverable `mono_continuousInf` (monomorphy of the continuous
inflation) is stated and proved at the **end** of this file, after the colimit
bridge (`layerInfResDiagramColimIso`) and its forgetful-mono transport
`mono_forget_continuousInf_infRes` on which it depends.  This is the public
API name previously forward-referenced (as a `sorry`) in
`ContinuousInflationRestriction.lean`; it lives here because its proof needs the
exact-sequence machinery built in this file. -/

/-! ### Assembly of the short-complex colimit isomorphism

With the three term-wise colimit isos in hand — `layerInfResLeftColimIso` (left,
above), `layerInfResMidColimIso` (middle, `ContinuousInfResMidColimit.lean`) and
`layerInfResRightColimIso` (right, `ContinuousInfResUSideColimitConj.lean`) — we
assemble the isomorphism of short complexes

`(layerInfResDiagram A n U hn).map colim ≅ continuousInfResShortComplex A n U hn hA`

via `ShortComplex.isoMk`.  The two compatibility squares assert that applying the
colimit functor to the finite-layer inflation / restriction natural
transformations recovers, through the term isos, the continuous inflation and
the corestricted continuous restriction. -/

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- Restriction composed with the cohomology transport along an equality of
coefficient subgroups is the restriction to the equal subgroup. -/
-- blueprint.tex triviality:sylow (2) -- res transports along subgroup equality
theorem res_comp_eqToHom_grpCohRes {W : Type u} [Group W] (B : Rep.{u, u, u} k W)
    {S S' : Subgroup W} (h : S = S') (m : ℕ) :
    TateCohomology.res B S m ≫ eqToHom (grpCohRes_of_eq B h m)
      = TateCohomology.res B S' m := by
  subst h; simp

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **Restriction over `U/(U∩V) ↪ G/V` is `res` followed by the layer transport**: the
abstract group pullback along `restrictionQuotientMap ↑U V` factors as the restriction to the
image `(layerHom ↑U V).range` followed by `layerTransportMap` (both one `groupCohomology.map`;
the group homs agree on representatives, the coefficient maps are the identity of `A`). -/
-- blueprint.tex foundations:inf-res / profinite-cohom:colim (layer res = res ≫ transport)
theorem layerRes_eq_res_comp_layerTransportMap (V : LayerInfResIndexCat U) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    groupCohomology.map (restrictionQuotientMap (↑U : Subgroup G) V.obj.unop)
        fixedInclRes n
      = TateCohomology.res (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
            ((layerHom (↑U : Subgroup G) V.obj.unop).range) n
        ≫ layerTransportMap A (↑U : Subgroup G) V.obj.unop n := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  rw [TateCohomology.res, layerTransportMap, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ n
  · ext x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype]
    rw [QuotientGroup.mk'_apply, layerGroupEquiv_mk]
    rfl
  · rfl

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **The corestricted restriction, re-included, is `res`** (per-layer leg of
`contLayerIso_inv_comp_forget_continuousLayerRes`): the corestriction
`resToInvariantsHigher` into the `(G/V)/(U/V)`-conjugation invariants, transported along the
subgroup equality `layerImgQuot U V = (layerHom U V).range` and re-included by
`invariants.subtype`, is the finite restriction `res` followed by the cohomology transport
`eqToHom` of the same subgroup equality. -/
-- blueprint.tex foundations:inf-res (corestriction then re-inclusion is res)
theorem resToInvariantsHigher_eqToHom_subtype_eq_res (V : LayerInfResIndexCat U) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI := layerHom_range_normal U V.obj.unop
    ModuleCat.ofHom (TateCohomology.resToInvariantsHigher
          (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
          (layerImgQuot U (V.obj.unop : Subgroup G)) n)
      ≫ eqToHom (conjQuotInvariantsObj_of_eq (Rep.quotientToInvariants A (V.obj.unop :
          Subgroup G))
          (layerHom_range_eq_layerImgQuot U V.obj.unop).symm n)
      ≫ ModuleCat.ofHom (TateCohomology.conjQuotientRepresentation
            (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
            ((layerHom (↑U : Subgroup G) V.obj.unop).range) n).invariants.subtype
    = TateCohomology.res (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
          (layerImgQuot U (V.obj.unop : Subgroup G)) n
      ≫ eqToHom (grpCohRes_of_eq (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
          (layerHom_range_eq_layerImgQuot U V.obj.unop).symm n) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have := layerHom_range_normal U V.obj.unop
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  -- `rw`, not `simp only`: the rfl-lemmas `hom_ofHom` / `subtype_apply` as `simp` steps become
  -- `id` casts that only typecheck by unfolding `resToInvariantsHigher` (a hidden seam).
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
    Submodule.subtype_apply, eqToHom_conjQuotInvariants_val
      (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
      (layerHom_range_eq_layerImgQuot U V.obj.unop).symm n,
    TateCohomology.resToInvariantsHigher_apply_val]

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **Explicit layer component of `layerInfResRes`** (rfl-API): the finite-layer
restriction at `V` is the corestricted restriction `resToInvariantsHigher`. -/
-- blueprint.tex foundations:inf-res / profinite-cohom:colim (per-layer explicit form)
theorem layerInfResRes_app_eq_ofHom (V : LayerInfResIndexCat U) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI := layerHom_range_normal U V.obj.unop
    (layerInfResRes A n U).app V
    = ModuleCat.ofHom (TateCohomology.resToInvariantsHigher
        (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
        (layerImgQuot U (V.obj.unop : Subgroup G)) n) :=
  rfl

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **Explicit layer component of `layerInfResRightUSideIso`** (rfl-API): the cohomology
transport `eqToHom` of the subgroup equality `layerImgQuot U V = (layerHom U V).range`. -/
-- blueprint.tex foundations:inf-res / profinite-cohom:colim (per-layer explicit form)
theorem layerInfResRightUSideIso_hom_app_eq (V : LayerInfResIndexCat U) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI := layerHom_range_normal U V.obj.unop
    (layerInfResRightUSideIso A U n).hom.app V
    = eqToHom (conjQuotInvariantsObj_of_eq (Rep.quotientToInvariants A (V.obj.unop :
        Subgroup G))
        (layerHom_range_eq_layerImgQuot U V.obj.unop).symm n) :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Explicit layer component of `uSideLayerInvariantsToDiagram`** (rfl-API): the
invariants inclusion followed by the inverse finite-group comparison iso. -/
-- blueprint.tex foundations:inf-res / profinite-cohom:colim (per-layer explicit form)
theorem uSideLayerInvariantsToDiagram_app_eq (V : LayerInfResIndexCat U) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI := layerHom_range_normal U V.obj.unop
    (uSideLayerInvariantsToDiagram A U n).app V
    = ModuleCat.ofHom (TateCohomology.conjQuotientRepresentation
          (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
          ((layerHom (↑U : Subgroup G) V.obj.unop).range) n).invariants.subtype
      ≫ (finiteGroupCohomologyIso
          (Rep.res ((layerHom (↑U : Subgroup G) V.obj.unop).range).subtype
            (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))) n).inv :=
  rfl

/-- **Explicit component of `layerTransportNatTrans`** at any layer `W`: the finite layer
transport `layerTransportMap`, conjugated by the finite-group comparison isos and followed by
the relabelling `relInvariantsDiscreteModelIso`. -/
-- blueprint.tex triviality:sylow (2) (explicit form of the layer transport)
theorem layerTransportNatTrans_app_eq_explicit (W : (OpenNormalSubgroup G)ᵒᵖ) :
    haveI : (W.unop : Subgroup G).Normal := W.unop.isNormal'
    haveI := layerHom_range_normal U W.unop
    (layerTransportNatTrans A (U : Subgroup G) (OpenNormalSubgroup.isClosed_coe U) n).app W
    = (finiteGroupCohomologyIso
          (Rep.res ((layerHom (↑U : Subgroup G) W.unop).range).subtype
            (Rep.quotientToInvariants A (W.unop : Subgroup G))) n).hom
      ≫ layerTransportMap A (↑U : Subgroup G) W.unop n
      ≫ (finiteGroupCohomologyIso
          (Rep.quotientToInvariants (Rep.res (↑U : Subgroup G).subtype A)
            ((W.unop : Subgroup G).subgroupOf (↑U : Subgroup G))) n).inv
      ≫ (forgetTopModuleCat k).map
          ((ContinuousCohomology.functor k (↥(U : Subgroup G) ⧸
              (W.unop : Subgroup G).subgroupOf (U : Subgroup G)) n).map
            (relInvariantsDiscreteModelIso (Rep.res (U : Subgroup G).subtype A)
              ((W.unop : Subgroup G).subgroupOf (U : Subgroup G))).inv) := by
  rw [layerTransportNatTrans_app, continuousLayerTransportMap, hSideCoeffIso,
    Iso.symm_hom, Functor.mapIso_inv, Functor.mapIso_inv]
  simp only [Category.assoc]
  rfl

/-- **Explicit layer component of `layerTransportNatTrans`** at a layer `V ≤ U` (rfl-API):
the finite layer transport `layerTransportMap`, conjugated by the finite-group comparison
isos and followed by the relabelling `relInvariantsDiscreteModelIso`. -/
-- blueprint.tex foundations:inf-res / profinite-cohom:colim (per-layer explicit form)
theorem layerTransportNatTrans_app_layer_eq (V : LayerInfResIndexCat U) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI := layerHom_range_normal U V.obj.unop
    (layerTransportNatTrans A (U : Subgroup G)
          (OpenNormalSubgroup.isClosed_coe U) n).app
          ((layerInfResIndex U).ι.obj V)
    = (finiteGroupCohomologyIso
          (Rep.res ((layerHom (↑U : Subgroup G) V.obj.unop).range).subtype
            (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))) n).hom
      ≫ layerTransportMap A (↑U : Subgroup G) V.obj.unop n
      ≫ (finiteGroupCohomologyIso
          (Rep.quotientToInvariants (Rep.res (↑U : Subgroup G).subtype A)
            ((V.obj.unop : Subgroup G).subgroupOf (↑U : Subgroup G))) n).inv
      ≫ (forgetTopModuleCat k).map
          ((ContinuousCohomology.functor k (↥(U : Subgroup G) ⧸
              (V.obj.unop : Subgroup G).subgroupOf (U : Subgroup G)) n).map
            (relInvariantsDiscreteModelIso (Rep.res (U : Subgroup G).subtype A)
              ((V.obj.unop : Subgroup G).subgroupOf (U : Subgroup G))).inv) :=
  layerTransportNatTrans_app_eq_explicit A n U ((layerInfResIndex U).ι.obj V)

/-- **Residual res-comparison intertwining** (extracted from
`layerInfResColimSquareRight_layer`): through the layer identification `contLayerIso`, the
continuous finite-layer restriction `continuousLayerRes` is the finite-layer restriction
`layerInfResRes` re-indexed through `layerInfResRightUSideIso` /
`uSideLayerInvariantsToDiagram`, followed by the layer transport `layerTransportNatTrans`.
A purely finite-layer statement: no `continuousInf`, `continuousRes` or colimit. -/
-- blueprint.tex foundations:inf-res / profinite-cohom:colim (per-layer res comparison)
theorem contLayerIso_inv_comp_forget_continuousLayerRes (V : LayerInfResIndexCat U) :
    (contLayerIso A V.obj n).inv ≫
        (forgetTopModuleCat k).map
          (continuousLayerRes A (U : Subgroup G) n V.obj.unop)
      = (layerInfResRes A n U).app V ≫
          (layerInfResRightUSideIso A U n).hom.app V ≫
            (uSideLayerInvariantsToDiagram A U n).app V ≫
              (layerTransportNatTrans A (U : Subgroup G)
                (OpenNormalSubgroup.isClosed_coe U) n).app
                ((layerInfResIndex U).ι.obj V) := by
  -- Length (≈30 lines): the explicit layer forms of the four maps are the rfl-API lemmas
  -- `layerInfResRes_app_eq_ofHom` … `layerTransportNatTrans_app_layer_eq`, the re-inclusion leg
  -- is `resToInvariantsHigher_eqToHom_subtype_eq_res` and the group-map core is
  -- `layerRes_eq_res_comp_layerTransportMap` (all extracted: as local `have … := rfl` they were
  -- default-transparency `let` seams, and the inline `hres` an `id`-cast seam). Not circular.
  -- Unfold the continuous finite-layer restriction into its conjugate form
  -- (`forget_continuousLayerRes_eq_conj`: the two relabelling isos
  -- `relInvariantsDiscreteModelIso`, `finiteGroupCohomologyIso`, the discrete `layerRes`);
  -- the leading relabelling + `finiteGroupCohomologyIso` is `contLayerIso.hom`, which
  -- cancels the `contLayerIso.inv`, leaving a purely DISCRETE res/transport square.
  have hVN' : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have hd1 : DiscreteTopology (G ⧸ (V.obj.unop : Subgroup G)) :=
    QuotientGroup.discreteTopology_iff.mpr V.obj.unop.toOpenSubgroup.isOpen'
  have hcl : (contLayerIso A V.obj n).hom
      = (forgetTopModuleCat k).map ((ContinuousCohomology.functor k
            (G ⧸ (V.obj.unop : Subgroup G)) n).map
          (relInvariantsDiscreteModelIso A (V.obj.unop : Subgroup G)).hom)
        ≫ (finiteGroupCohomologyIso
            (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)) n).hom := by
    rw [contLayerIso, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom]
  rw [forget_continuousLayerRes_eq_conj, ← Category.assoc ((forgetTopModuleCat k).map _),
    ← hcl, Iso.inv_hom_id_assoc]
  have := layerHom_range_normal U V.obj.unop
  -- The four RHS factors in explicit form (rfl-API lemmas).
  rw [layerInfResRes_app_eq_ofHom A n U V, layerInfResRightUSideIso_hom_app_eq A n U V,
    uSideLayerInvariantsToDiagram_app_eq A n U V, layerTransportNatTrans_app_layer_eq A n U V]
  have hmain := layerRes_eq_res_comp_layerTransportMap A n U V
  rw [layerRes]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_assoc, reassoc_of% (resToInvariantsHigher_eqToHom_subtype_eq_res A n U V),
    reassoc_of% (res_comp_eqToHom_grpCohRes (Rep.quotientToInvariants A (V.obj.unop : Subgroup
        G))
      (layerHom_range_eq_layerImgQuot U V.obj.unop).symm n),
    reassoc_of% hmain]

/-- **Per-layer core identity for the right compatibility square.** With the
middle-term colimit-leg computed (`colimit.ι (layerInfResMid) V ≫
(layerInfResMidColimIso).hom = contLayerIso⁻¹ ≫ (forget)(continuousInf))` and
`forgetContinuousResToApex` unfolded, the right square reduces at each layer
`V : LayerInfResIndexCat U` to this identity, relating the composite continuous
inflation-then-restriction (transported through the `↥U`-side apex iso
`uSideLayerInfResColimIso`) to the finite-layer restriction `layerInfResRes`
re-indexed through `layerInfResRightUSideIso` / `uSideLayerInvariantsToDiagram`. -/
-- blueprint.tex foundations:inf-res / profinite-cohom:colim
--   (per-layer core of the right compatibility square)
theorem layerInfResColimSquareRight_layer (hA : IsDiscrete A) (V : LayerInfResIndexCat U) :
    ((contLayerIso A V.obj n).inv ≫ (forgetTopModuleCat k).map (continuousInf (discreteModel A) n
        (V.obj.unop : Subgroup G))) ≫
        (forgetTopModuleCat k).map (continuousRes A (U : Subgroup G) n) ≫
        (uSideLayerInfResColimIso A n U hA).inv
      = (layerInfResRes A n U).app V ≫
          (layerInfResRightUSideIso A U n).hom.app V ≫
            (uSideLayerInvariantsToDiagram A U n).app V ≫
              colimit.ι (uSideColimDiagram A U n) V := by
  -- Length (≈80 lines, half comments): necessary — strip the apex iso (`hWinv`), compute the
  -- `↥U`-side cocone leg (`hleg`), the inf-then-res square (`hsq`), then the extracted residual
  -- `contLayerIso_inv_comp_forget_continuousLayerRes`. Nothing further to extract; strategy
  -- direct, not circular.
  have hUN : (U : Subgroup G).Normal := U.isNormal'
  have hVN : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have hle : (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) := V.property
  -- The `↥U`-side layer coprojection `legc := colimit.ι (uSideLayerSystem) W ≫
  -- uSideLayerColimitIso.hom` (with `W := (layerInfResIndex U).ι.obj V`)
  -- post-composed with the inverse apex iso is the plain coprojection of the
  -- abstract diagram: this strips the colimit apex iso.  (Stated in this
  -- coprojection-through-apex-iso form, rather than as the `uSideLayerCocone`
  -- leg, so that the composite's codomain is syntactically the clean
  -- `Hⁿ_cont(↥U, res A)` and later associativity rewrites are type-correct.)
  have hWinv : colimit.ι (uSideLayerSystem A (U : Subgroup G) n)
          ((layerInfResIndex U).ι.obj V) ≫
            (uSideLayerColimitIso A (U : Subgroup G) hA
              (OpenNormalSubgroup.isClosed_coe U) n).hom ≫
          (uSideLayerInfResColimIso A n U hA).inv
        = colimit.ι (uSideColimDiagram A U n) V := by
    rw [uSideLayerInfResColimIso, Iso.trans_inv]
    simp only [Iso.hom_inv_id_assoc]
    rw [Functor.Final.ι_colimitIso_inv]
  -- The residual per-layer identity: the composite continuous
  -- inflation-then-restriction (through `contLayerIso`) agrees, on the
  -- `↥U`-side layer coprojection `legc`, with the finite-layer restriction
  -- `layerInfResRes` re-indexed through `layerInfResRightUSideIso` /
  -- `uSideLayerInvariantsToDiagram`.  With the colimit apex iso stripped
  -- (`hWinv`), this is a purely finite-layer statement (no colimit of the
  -- abstract diagram remains), to be discharged by the child task via
  -- `continuousLayerRes_comp_continuousInf` + the `↥U`-side layer description.
  have key :
      ((contLayerIso A V.obj n).inv ≫
          (forgetTopModuleCat k).map (continuousInf (discreteModel A) n (V.obj.unop : Subgroup
              G))) ≫
          (forgetTopModuleCat k).map (continuousRes A (U : Subgroup G) n)
        = (layerInfResRes A n U).app V ≫
            (layerInfResRightUSideIso A U n).hom.app V ≫
              (uSideLayerInvariantsToDiagram A U n).app V ≫
                colimit.ι (uSideLayerSystem A (U : Subgroup G) n)
                  ((layerInfResIndex U).ι.obj V) ≫
                (uSideLayerColimitIso A (U : Subgroup G) hA
                  (OpenNormalSubgroup.isClosed_coe U) n).hom := by
    -- (a) The `↥U`-side coprojection through the apex iso is the `uSideLayerCocone`
    -- leg, which factors as `layerTransport` followed by the `↥U`-side canonical
    -- inflation `continuousInf (res A) n (restrictionONS ↑U V.obj.unop)`.
    have hleg :
        colimit.ι (uSideLayerSystem A (U : Subgroup G) n)
              ((layerInfResIndex U).ι.obj V) ≫
            (uSideLayerColimitIso A (U : Subgroup G) hA
              (OpenNormalSubgroup.isClosed_coe U) n).hom
          = (layerTransportNatTrans A (U : Subgroup G)
                (OpenNormalSubgroup.isClosed_coe U) n).app
                ((layerInfResIndex U).ι.obj V) ≫
              (forgetTopModuleCat k).map
                (continuousInf (discreteModel (Rep.res (U : Subgroup G).subtype A)) n
            (restrictionONS (U : Subgroup G) V.obj.unop)) := by
      rw [colimit_ι_comp_uSideLayerColimitIso_hom,
        uSideLayerCocone_ι_app_eq_forget_continuousInf]
      rfl
    -- (b) The finite-layer inf-then-res cocone-morphism square: the composite
    -- continuous inflation-then-restriction equals `continuousLayerRes` followed by
    -- the same `↥U`-side canonical inflation.
    have hsq :
        continuousInf (discreteModel A) n (V.obj.unop : Subgroup G) ≫ continuousRes A (U :
            Subgroup G) n
          = continuousLayerRes A (U : Subgroup G) n V.obj.unop ≫
              continuousInf (discreteModel (Rep.res (U : Subgroup G).subtype A)) n
            (restrictionONS (U : Subgroup G) V.obj.unop) :=
      (continuousLayerRes_comp_continuousInf A (U : Subgroup G) n V.obj.unop).symm
    -- (c) Residual res-comparison intertwining.  After (a) and (b) both sides share
    -- the common trailing `↥U`-side canonical inflation `forget (continuousInf …)`,
    -- so the whole identity reduces (by right-composition with that shared factor)
    -- to matching, through the finite-group-cohomology comparison `contLayerIso`,
    -- the finite-layer restriction `layerInfResRes` (re-indexed through
    -- `layerInfResRightUSideIso` / `uSideLayerInvariantsToDiagram` / `layerTransport`)
    -- against the continuous finite-layer restriction `continuousLayerRes`.  This
    -- residual carries no `continuousInf`/`continuousRes`/colimit, so it is a
    -- strictly smaller obligation, proved separately as
    -- `contLayerIso_inv_comp_forget_continuousLayerRes`.
    have helper := contLayerIso_inv_comp_forget_continuousLayerRes A n U V
    rw [hleg, Category.assoc, ← Functor.map_comp, hsq, Functor.map_comp,
      reassoc_of% helper]
  rw [← hWinv]
  conv_lhs => rw [Category.assoc]
  rw [reassoc_of% key]

/-- **Right compatibility square** for the colimit short-complex iso: through the
middle/right term colimit isos, the colimit of the finite-layer restriction
natural transformation `layerInfResRes` matches the corestricted continuous
restriction `continuousResToInvariants` into the `G ⧸ U`-invariants. -/
-- blueprint.tex foundations:inf-res / profinite-cohom:colim (right compatibility square)
theorem layerInfResColimSquareRight (hA : IsDiscrete A) :
    (layerInfResMidColimIso A n U hA).hom ≫ continuousResToInvariants A n U hA
      = colimMap (layerInfResRes A n U) ≫ (layerInfResRightColimIso A U n).hom := by
  rw [← cancel_mono (uSideColimConjInvariantsιApex A U n), Category.assoc,
    Category.assoc, continuousResToInvariants_comp_ιApex]
  rw [layerInfResRightColimIso, Iso.trans_hom, uSideLayerInvariantsColimExchangeIso_hom]
  simp only [Category.assoc, uSideLayerInvariantsColimForward_comp_incl]
  -- Descend to the layer coprojections: the colimit-level square becomes a
  -- per-layer identity relating the finite-layer restriction `layerInfResRes`
  -- (through the right term reindexing `layerInfResRightUSideIso` /
  -- `uSideLayerInvariantsToDiagram`) to the continuous restriction transported
  -- through the middle apex iso `layerInfResMidColimIso` and
  -- `forgetContinuousResToApex`.
  refine colimit.hom_ext (fun V => ?_)
  simp only [ι_colimMap_assoc, ι_colimMap, HasColimit.ι_isoOfNatIso_hom_assoc]
  -- Compute the middle-term colimit leg (as in `layerInfResColimSquareLeft`): the
  -- coprojection through `layerInfResMidColimIso.hom` is `contLayerIso⁻¹ ≫
  -- (forget)(continuousInf)`.
  have hUN : (U : Subgroup G).Normal := U.isNormal'
  have hVN : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have hM : colimit.ι (layerInfResMid A n U) V ≫ (layerInfResMidColimIso A n U hA).hom
      = (contLayerIso A V.obj n).inv
          ≫ (forgetTopModuleCat k).map
            (continuousInf (discreteModel A) n (V.obj.unop : Subgroup G)) :=
    ι_layerInfResMidColimIso_hom A n U hA V
  -- Unfold `forgetContinuousResToApex` and reassociate so the middle leg `hM`
  -- rewrites, reducing to the per-layer core identity.
  rw [forgetContinuousResToApex, ← Category.assoc, hM]
  exact layerInfResColimSquareRight_layer A n U hA V

/-- **The short-complex colimit isomorphism** of the finite-layer abstract
inflation–restriction diagram (parent deliverable
`triviality-2-3-1-1-1-3-1-1-1-2-4`):

`(layerInfResDiagram A n U hn).map colim ≅ continuousInfResShortComplex A n U hn hA`,

where `colim : (LayerInfResIndexCat U ⥤ ModuleCat k) ⥤ ModuleCat k` is the
colimit functor.  Assembled via `ShortComplex.isoMk` from the three term-wise
colimit isos `layerInfResLeftColimIso`, `layerInfResMidColimIso` and
`layerInfResRightColimIso`, together with the two compatibility squares
`layerInfResColimSquareLeft` / `layerInfResColimSquareRight`.  This is the
identification of the continuous inflation–restriction short complex with the
filtered colimit of the finite-layer ones (`foundations:inf-res`, continuous
form). -/
-- blueprint.tex foundations:inf-res / profinite-cohom:colim (short-complex colimit iso)
noncomputable def layerInfResDiagramColimIso (hn : 1 ≤ n) (hA : IsDiscrete A) :
    (layerInfResDiagram A n U hn).map colim ≅ continuousInfResShortComplex A n U hn hA :=
  ShortComplex.isoMk
    (layerInfResLeftColimIso A n U)
    (layerInfResMidColimIso A n U hA)
    (layerInfResRightColimIso A U n)
    (layerInfResColimSquareLeft A n U hA)
    (layerInfResColimSquareRight A n U hA)

/-! ### Colimit-level transport of exactness and mono (deliverable 4)

The per-layer hypothesis transport asked for in the primary spec of
`triviality-2-3-1-1-1-3-1-1-1-3` is **provably unavailable**: `Hⁱ_cont(↥U, res A)`
is the *filtered colimit* over open normal `V ⊴ G` of the `↥U`-side finite layers
`uSideLayerSystem A ↑U i` (`isColimit_uSideLayerCocone`, `ClosedSubgroupColimit.lean`),
whose transition maps `A^V ↪ (res A)^{↥U ∩ V}` are **not** isomorphisms in general.
A filtered colimit vanishing does not force any term to vanish, so the whole-`↥U`
vanishing `hvanish` does **not** give the per-layer abstract vanishing
`IsZero (groupCohomology (Rep.res (U/V).subtype (A^V)) i)`.

The correct, genuinely colimit-level route (recorded in this task's `notes`) is:
realise `continuousInfResShortComplex A n U hn hA` as the image under the colimit
functor `colim : (LayerInfResIndexCat U ⥤ ModuleCat k) ⥤ ModuleCat k` of the
finite-layer diagram `layerInfResDiagram A n U hn`, via `layerInfResDiagramColimIso`,
and transport exactness / mono through that isomorphism.  Filtered colimits in
`ModuleCat k` are exact (AB5), so homology commutes with `colim` and the middle
homology of the colimit complex is `colim_V H_middle(layer_V)`, controlled by the
lower cohomology `Hⁱ(U/V, A^V)` (`1 ≤ i ≤ n-1`) whose colimit over `V` is exactly
`hvanish = 0`.

The two homological-core facts — exactness of the colimit diagram and mono of its
inflation leg — are deferred to the dedicated proof tasks
`triviality-2-3-1-1-1-3-1-1-1-3-1` and `-3-2`; the transport of those facts onto
`continuousInfResShortComplex` through `layerInfResDiagramColimIso` is proved here
and exported for the sibling tasks `triviality-2-3-1-1-1-3-1-1-2` (exactness) and
`-3` (mono). -/

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **Base case `n = 1`** of `layerInfResDiagram_homology_colim_isZero`.

At `n = 1` the finite-layer middle homology
`H_middle(layer_V) = ker(res_V)/im(inf_V)` at `H¹(G/V, A^V)` vanishes
*unconditionally* per layer, because the classical inflation–restriction
five-term sequence is exact at the middle for every layer with **no**
intermediate-degree hypothesis: the abstract exactness
`TateCohomology.infResComplexHigher_exact_one` needs only the vacuous
`1 ≤ i ≤ 0` vanishing.  The evaluated layer short complex at `V` is isomorphic
(via the per-layer left iso `layerInfResLeftIso` on the inflation source and the
identity on the middle/right) to `infResComplexHigher (Rep.quotientToInvariants A V) (U/V) 1`, so
it is exact levelwise; hence the whole homology diagram is a zero object and its
filtered colimit vanishes (`colim` preserves the zero object). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — n = 1 base: colim H_middle = 0
theorem layerInfResDiagram_homology_colim_isZero_base (_hA : IsDiscrete A) :
    IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
      (layerInfResDiagram A 1 U (le_refl 1)).homology) := by
  have hexact : (layerInfResDiagram A 1 U (le_refl 1)).Exact := by
    apply shortComplex_exact_of_eval
    intro V
    have : (U : Subgroup G).Normal := U.isNormal'
    have hVN : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    -- The evaluated layer short complex at `V` is isomorphic to the abstract
    -- degree-1 inf–res short complex, whose exactness is unconditional.
    -- Provide the exact source first so the abstract complex is pinned as `S₁`.
    refine ShortComplex.exact_of_iso ?_
      (TateCohomology.infResComplexHigher_exact_one
        (A := Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
        (H := layerImgQuot U (V.obj.unop : Subgroup G)) (le_refl 1)
        (fun i hi hle => absurd hle (by omega)))
    refine ShortComplex.isoMk
      (layerInfResLeftIso (A := A) (V := (V.obj.unop : Subgroup G))
        (U := (U : Subgroup G))
        (show (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) from V.property) 1)
      (Iso.refl _) (Iso.refl _) ?_ ?_
    · -- comm₁₂: `leftIso.hom ≫ (leftIso.inv ≫ inf) = inf ≫ 𝟙`
      change (layerInfResLeftIso (A := A) (V := (V.obj.unop : Subgroup G))
            (U := (U : Subgroup G))
            (show (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) from V.property) 1).hom
          ≫ ((layerInfResLeftIso (A := A) (V := (V.obj.unop : Subgroup G))
            (U := (U : Subgroup G))
            (show (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) from V.property) 1).inv
            ≫ TateCohomology.inf (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
                (layerImgQuot U (V.obj.unop : Subgroup G)) 1)
          = TateCohomology.inf (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
              (layerImgQuot U (V.obj.unop : Subgroup G)) 1 ≫ 𝟙 _
      rw [Iso.hom_inv_id_assoc, Category.comp_id]
    · -- comm₂₃: both `g` are `ofHom (resToInvariantsHigher …)`
      change 𝟙 _ ≫ ModuleCat.ofHom (TateCohomology.resToInvariantsHigher
            (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G)) 1)
          = ModuleCat.ofHom (TateCohomology.resToInvariantsHigher
            (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G)) 1) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
  rw [ShortComplex.exact_iff_isZero_homology] at hexact
  exact Functor.map_isZero _ hexact

/-- **Left term δ-iso** of the continuous inf-res dimension-shift step:
`Hᵐ_cont(G ⧸ U, (contShiftUp A)^U) ≅ Hᵐ⁺¹_cont(G ⧸ U, A^U)`.

The connecting iso over the finite quotient `G ⧸ U` for the `U`-invariants SES
`0 → A^U → (contInd A)^U → (contShiftUp A)^U → 0` (right-exactness uses
`hvanish 1 : H¹_cont(↥U, res A) = 0`, and `(contInd A)^U` is `G ⧸ U`-acyclic).
Stated on the short-complex left terms `X₁` so the assembly consumes it directly. -/
-- blueprint.tex foundations:inf-res (left δ-iso, U-invariants SES over G ⧸ U)
noncomputable def continuousInfResShiftStepLeftIso (m : ℕ) (hm : 1 ≤ m)
    (hA : IsDiscrete A)
    (hvanish : ∀ i : ℕ, 1 ≤ i → i < m + 1 →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    (continuousInfResShortComplex (contShiftUp.{u, u} A) m U hm (isDiscrete_contShiftUp hA)).X₁ ≅
      (continuousInfResShortComplex A (m + 1) U (Nat.le_add_left 1 m) hA).X₁ := by
  -- The finite quotient `G ⧸ U` is a profinite (finite discrete) group; Hausdorff.
  haveI : T2Space G := inferInstance
  haveI : (U : Subgroup G).Normal := U.isNormal'
  -- The `U`-invariants SES over `G ⧸ U`:
  --   `0 → A^U → (contInd A)^U → (contShiftUp A)^U → 0`,
  -- obtained by applying `quotientToInvariantsFunctor (U : Subgroup G)` to
  -- `contShiftUpShortComplex A`.  Right-exactness (`epi_g`) consumes exactly
  -- `hvanish 1 : H¹_cont(↥U, res A) = 0` — the only place `hvanish` enters.
  have hSES := contShiftUpInvariants_shortExact A (U : Subgroup G)
    U.toOpenSubgroup.isClosed hA (hvanish 1 le_rfl (by omega))
  -- The middle term `(contInd A)^U` is `G ⧸ U`-acyclic in every positive degree
  -- (finite coinduced over `G ⧸ U`), so the ordinary connecting map is an iso.
  have hδ : IsIso (groupCohomology.δ hSES m (m + 1) rfl) :=
    groupCohomology.isIso_δ_of_isZero hSES m
      (isZero_groupCohomology_fixedRep_contInd_pos hA (U : Subgroup G)
        U.toOpenSubgroup.isOpen' hm)
      (isZero_groupCohomology_fixedRep_contInd_pos hA (U : Subgroup G)
        U.toOpenSubgroup.isOpen' (by omega))
  -- Bridge both `G ⧸ U`-cohomology groups to the forgotten continuous cohomology
  -- of the finite quotient via `layerContAgreementIso`, and compose with the δ-iso.
  exact layerContAgreementIso (contShiftUp.{u, u} A) U m ≪≫
    @asIso _ _ _ _ (groupCohomology.δ hSES m (m + 1) rfl) hδ ≪≫
    (layerContAgreementIso A U (m + 1)).symm

/-- The finite `G ⧸ U` connecting map of the `U`-invariants dimension-shift SES
`0 → A^U → (contInd A)^U → (contShiftUp A)^U → 0`, packaged with the *clean* endpoints
`(contShiftUp A)^U`, `A^U` (rather than the short-complex projections), so that composites with
the layer agreement isos are syntactically well-typed (as for
`continuousInfResShiftStepMiddleDelta`). -/
noncomputable def continuousInfResShiftStepLeftGroupDelta (m : ℕ) (hA : IsDiscrete A)
    (h1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    groupCohomology (Rep.quotientToInvariants (contShiftUp.{u, u} A) (U : Subgroup G)) m ⟶
      groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (m + 1) :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  groupCohomology.δ (contShiftUpInvariants_shortExact A (U : Subgroup G)
    U.toOpenSubgroup.isClosed hA h1) m (m + 1) rfl

/-- The continuous connecting map of the `U`-invariants dimension-shift SES over `G ⧸ U`, with
the clean endpoints `(contShiftUp A)^U`, `A^U` (companion of
`continuousInfResShiftStepLeftGroupDelta`). -/
noncomputable def continuousInfResShiftStepLeftContDelta (m : ℕ) (hA : IsDiscrete A)
    (h1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    (forgottenContCohomologyFunctor (k := k) (H := G ⧸ (U : Subgroup G)) m).obj
        (Rep.quotientToInvariants (contShiftUp.{u, u} A) (U : Subgroup G)) ⟶
      (forgottenContCohomologyFunctor (k := k) (H := G ⧸ (U : Subgroup G)) (m + 1)).obj
        (Rep.quotientToInvariants A (U : Subgroup G)) :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  δ (contShiftUpInvariants_shortExact A (U : Subgroup G) U.toOpenSubgroup.isClosed hA h1)
    (crossInfSourceQ_isDiscrete_X₂ A U) m (m + 1) rfl

/-- The forward map of `continuousInfResShiftStepLeftIso` (API lemma): the layer agreement
iso, the `U`-invariants connecting map over `G ⧸ U`, and the inverse layer agreement iso. -/
theorem continuousInfResShiftStepLeftIso_hom (m : ℕ) (hm : 1 ≤ m) (hA : IsDiscrete A)
    (hvanish : ∀ i : ℕ, 1 ≤ i → i < m + 1 →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    (continuousInfResShiftStepLeftIso A U m hm hA hvanish).hom
      = (layerContAgreementIso (contShiftUp.{u, u} A) U m).hom
        ≫ continuousInfResShiftStepLeftGroupDelta A U m hA (hvanish 1 le_rfl (by omega))
        ≫ (layerContAgreementIso A U (m + 1)).inv :=
  rfl

/-- **Finite δ = continuous δ** for the `U`-invariants dimension-shift SES, in the clean-typed
spelling: the finite connecting map, conjugated by the layer agreement isos and the
`relInvariantsDiscreteModelIso` / forgotten-cohomology bridges, is the continuous one
(`layerContAgreementIso_groupCohomologyδ_eq_contδ_gen` at `S := contShiftUpShortComplex A`). -/
theorem continuousInfResShiftStepLeftContDelta_eq (m : ℕ) (hA : IsDiscrete A)
    (h1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    (forgottenContCohomologyObjIso m
          (Rep.quotientToInvariants (contShiftUp.{u, u} A) (U : Subgroup G))).hom
      ≫ (forgetTopModuleCat k).map ((ContinuousCohomology.functor k (G ⧸ (U : Subgroup G)) m).map
          (relInvariantsDiscreteModelIso (contShiftUp.{u, u} A) (U : Subgroup G)).inv)
      ≫ (layerContAgreementIso (contShiftUp.{u, u} A) U m).hom
      ≫ continuousInfResShiftStepLeftGroupDelta A U m hA h1
      ≫ (layerContAgreementIso A U (m + 1)).inv
      ≫ (forgetTopModuleCat k).map ((ContinuousCohomology.functor k (G ⧸ (U : Subgroup G)) (m +
          1)).map
          (relInvariantsDiscreteModelIso A (U : Subgroup G)).hom)
      ≫ (forgottenContCohomologyObjIso (m + 1)
          (Rep.quotientToInvariants A (U : Subgroup G))).inv
    = continuousInfResShiftStepLeftContDelta A U m hA h1 := by
  have : (U : Subgroup G).Normal := U.isNormal'
  rw [continuousInfResShiftStepLeftGroupDelta, continuousInfResShiftStepLeftContDelta]
  -- `with_implicit`: the `contShiftUpShortComplex` projections match `contShiftUp A`/`A` (tagged).
  -- Stored term: `.implicit` passes with only Mathlib's `Rep.quotientToInvariantsFunctor` allowed
  -- (`(S.map _).X₃` vs `quotientToInvariants`; upstream, annotated; port-slab-15-followup-1).
  with_implicit
    exact layerContAgreementIso_groupCohomologyδ_eq_contδ_gen (contShiftUpShortComplex.{u, u} A) U m
      (contShiftUpInvariants_shortExact A (U : Subgroup G) U.toOpenSubgroup.isClosed hA h1)
      (crossInfSourceQ_isDiscrete_X₂ A U)

-- blueprint.tex foundations:inf-res (middle δ, G-level connecting map for contShiftUp SES)
/-- **The `G`-level connecting map** `δ : Hᵐ_cont(G, contShiftUp A) → Hᵐ⁺¹_cont(G, A)`
of `contShiftUpShortComplex A`, packaged with a *clean* type signature whose
endpoints are `contShiftUp A` and `A` (rather than the short-complex projections
`X.X₃`, `X.X₁`).  Introducing this named `def` keeps the fragile discreteness
argument `isDiscrete_contInd hA : IsDiscrete (contShiftUpShortComplex A).X₂`
(defeq to the expected `IsDiscrete X.X₂` only after unfolding the semireducible
`contShiftUpShortComplex`) *hidden* behind this declaration, so downstream goals
that mention `continuousInfResShiftStepMiddleDelta` stay type-correct at
`instances` transparency (crucial for the `simp`/`rw` compatibility square
`continuousInfResShiftStep_comm_right_apex`). -/
-- The type is stated in the *clean* form with endpoints `contShiftUp A`, `A`
-- (defeq to `δ`'s natural short-complex-projection type `X.X₃`, `X.X₁`).  This keeps
-- every `≪≫` junction with `forgottenContCohomologyObjIso` syntactic (no `whnf` of the
-- `cokernel`), and — crucially — keeps downstream goals mentioning this folded `def`
-- type-correct at `instances` transparency, hiding the fragile `IsDiscrete` argument of `δ`.
@[implicit_reducible]
noncomputable def continuousInfResShiftStepMiddleDelta (m : ℕ) (hA : IsDiscrete A) :
    (forgottenContCohomologyFunctor (k := k) (H := G) m).obj (contShiftUp.{u, u} A) ⟶
      (forgottenContCohomologyFunctor (k := k) (H := G) (m + 1)).obj A :=
  δ (contShiftUpShortComplex_shortExact A) (isDiscrete_contInd hA) m (m + 1) rfl

/-- `continuousInfResShiftStepMiddleDelta` is an iso: `contInd A` is `G`-acyclic in
degrees `m, m+1 ≥ 1` (`isZero_continuousCohomology_contInd`), mirroring
`isIso_δ_res_contShiftUp` but over the whole group `G`. -/
theorem isIso_continuousInfResShiftStepMiddleDelta (m : ℕ) (hm : 1 ≤ m)
    (hA : IsDiscrete A) : IsIso (continuousInfResShiftStepMiddleDelta A m hA) :=
  isIso_δ_of_isZero_continuousCohomology (contShiftUpShortComplex_shortExact A)
    (isDiscrete_contInd hA) m
    (isZero_continuousCohomology_contInd hA m hm)
    (isZero_continuousCohomology_contInd hA (m + 1) (by omega))

/-- **Middle term δ-iso** of the continuous inf-res dimension-shift step:
`Hᵐ_cont(G, contShiftUp A) ≅ Hᵐ⁺¹_cont(G, A)`.

The continuous `G`-level connecting iso for `contShiftUpShortComplex A`
(`0 → A → contInd A → contShiftUp A → 0`, `contShiftUpShortComplex_shortExact`),
an iso because `contInd A` is `G`-acyclic (`isIso_continuousInfResShiftStepMiddleDelta`).
Stated on the short-complex middle terms `X₂`. -/
-- blueprint.tex foundations:inf-res (middle δ-iso, G-level for contShiftUp SES)
noncomputable def continuousInfResShiftStepMiddleIso (m : ℕ) (hm : 1 ≤ m)
    (hA : IsDiscrete A) :
    (continuousInfResShortComplex (contShiftUp.{u, u} A) m U hm (isDiscrete_contShiftUp hA)).X₂ ≅
      (continuousInfResShortComplex A (m + 1) U (Nat.le_add_left 1 m) hA).X₂ := by
  haveI hδ : IsIso (continuousInfResShiftStepMiddleDelta A m hA) :=
    isIso_continuousInfResShiftStepMiddleDelta A m hm hA
  -- Both middle terms are `(forgetTopModuleCat k).obj (continuousCohomology ·
  -- (discreteModel ·))` (`layerInfResMidColimIso_apex_eq_X₂`, `rfl`).  The two outer `eqToIso`s
  -- own those (`rfl`) apex identifications, so the head never has to `whnf` the short-complex
  -- `.X₂` through `continuousInf`'s codomain (ELABORATION.md technique 1/3: named seam bridges).
  refine eqToIso
      (layerInfResMidColimIso_apex_eq_X₂ (contShiftUp.{u, u} A) m U hm (isDiscrete_contShiftUp
          hA)).symm ≪≫
    ?_ ≪≫
    eqToIso (layerInfResMidColimIso_apex_eq_X₂ A (m + 1) U (Nat.le_add_left 1 m) hA)
  -- Transport `asIso hδ` through the `forgottenContCohomology` identifications.
  -- `continuousInfResShiftStepMiddleDelta` already has the clean `contShiftUp A`/`A`
  -- endpoints, so no inner `congrArg` seam bridges are needed around `asIso hδ`.
  exact (forgottenContCohomologyObjIso m (contShiftUp.{u, u} A)).symm ≪≫
    (@asIso _ _ _ _ _ hδ) ≪≫
    forgottenContCohomologyObjIso (m + 1) A

/-- The forward map of `continuousInfResShiftStepMiddleIso` (API lemma): the `G`-level
connecting map between the forgotten-cohomology identifications. -/
theorem continuousInfResShiftStepMiddleIso_hom (m : ℕ) (hm : 1 ≤ m) (hA : IsDiscrete A) :
    (continuousInfResShiftStepMiddleIso A U m hm hA).hom
      = (forgottenContCohomologyObjIso m (contShiftUp.{u, u} A)).inv
        ≫ continuousInfResShiftStepMiddleDelta A m hA
        ≫ (forgottenContCohomologyObjIso (m + 1) A).hom :=
  rfl

/-- **Restriction of a `Q`-equivariant linear iso to the invariants submodules.**
Given representations `ρ`, `σ` of a group `Q` on modules `M`, `N` and a linear
iso `e : M ≃ₗ[k] N` that intertwines the two actions (`e (ρ q x) = σ q (e x)`),
`e` carries `ρ`-invariants to `σ`-invariants both ways, hence restricts to a
linear iso of invariants submodules. This is the purely-linear-algebraic glue
that descends the apex-level δ-iso to the `G ⧸ U`-conjugation invariants. -/
noncomputable def invariantsLinearEquivCongr {Q : Type u} [Group Q]
    {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (ρ : Representation k Q M) (σ : Representation k Q N) (e : M ≃ₗ[k] N)
    (he : ∀ (q : Q) (x : M), e (ρ q x) = σ q (e x)) :
    ρ.invariants ≃ₗ[k] σ.invariants where
  toFun x := ⟨e x.1, (Representation.mem_invariants σ (e x.1)).2 fun q => by
    rw [← he q x.1, ((Representation.mem_invariants ρ x.1).1 x.2) q]⟩
  map_add' x y := by ext; exact map_add e _ _
  map_smul' c x := by ext; exact map_smul e _ _
  invFun y := ⟨e.symm y.1, (Representation.mem_invariants ρ (e.symm y.1)).2 fun q => by
    have h : ρ q (e.symm y.1) = e.symm (σ q y.1) := by
      rw [← e.symm_apply_apply (ρ q (e.symm y.1)), he q (e.symm y.1),
        e.apply_symm_apply]
    rw [h, ((Representation.mem_invariants σ y.1).1 y.2) q]⟩
  left_inv x := by ext; exact e.symm_apply_apply x.1
  right_inv y := by ext; exact e.apply_symm_apply y.1

-- blueprint.tex foundations:dim-shift (↥U-level right δ, connecting map of res(contShiftUp SES))
/-- **The `↥U`-level right connecting map** `δ : Hᵐ_cont(↥U, res(contShiftUp A)) →
Hᵐ⁺¹_cont(↥U, res A)` of the restricted defining sequence
`resContShiftUpShortComplex A ↑U`, packaged in the short-complex-projection form
(`(resContShiftUpShortComplex A ↑U).X₃`, `.X₁`).  As with
`continuousInfResShiftStepMiddleDelta`, this named `def` hides the fragile
discreteness argument
`isDiscrete_res (contInd A) ↑U … : IsDiscrete (resContShiftUpShortComplex A ↑U).X₂`
so downstream goals mentioning it stay type-correct at `instances` transparency. -/
@[implicit_reducible]
noncomputable def continuousInfResShiftStepRightDelta (m : ℕ) (hA : IsDiscrete A)
    [CompactSpace ↥(U : Subgroup G)] :
    (forgottenContCohomologyFunctor (k := k) (H := ↥(U : Subgroup G)) m).obj
        (Rep.res (U : Subgroup G).subtype (contShiftUp.{u, u} A)) ⟶
      (forgottenContCohomologyFunctor (k := k) (H := ↥(U : Subgroup G)) (m + 1)).obj
        (Rep.res (U : Subgroup G).subtype A) :=
  δ (resContShiftUpShortComplex_shortExact A (U : Subgroup G))
    (isDiscrete_res (contInd A) (U : Subgroup G) (isDiscrete_contInd hA)) m (m + 1) rfl

/-- `continuousInfResShiftStepRightDelta` is an iso (`isIso_δ_res_contShiftUp`:
`res(contInd A)` is `↥U`-acyclic, so the degenerate LES connecting map is an iso
for `m ≥ 1`). -/
theorem isIso_continuousInfResShiftStepRightDelta (m : ℕ) (hm : 1 ≤ m) (hA : IsDiscrete A)
    [CompactSpace ↥(U : Subgroup G)] :
    IsIso (continuousInfResShiftStepRightDelta A U m hA) :=
  isIso_δ_res_contShiftUp A (U : Subgroup G) hA (OpenNormalSubgroup.isClosed_coe U) m hm

/-- **Apex-level right δ-iso** of the continuous inf-res dimension-shift step:
the layer-colimit apices are identified
`colimit (uSideColimDiagram (contShiftUp A) U m) ≅ colimit (uSideColimDiagram A U (m+1))`.

Assembled by threading the `↥U`-level continuous connecting iso through the
layer-colimit identification `uSideLayerInfResColimIso`
(`colimit apex ≅ Hⁿ_cont(↥U, res ·)`, forgotten level):

`colimit(contShiftUp,m) ≅ Hᵐ_cont(↥U, res(contShiftUp A))`
  `≅[δ] Hᵐ⁺¹_cont(↥U, res A) ≅ colimit(A,m+1)`,

where the middle δ-iso is the coefficient core `isIso_δ_res_contShiftUp`
(`res(contInd A)` is `↥U`-acyclic, so the degenerate LES connecting map is an
iso for `m ≥ 1`) and the two forgotten↔continuous comparisons are
`forgottenContCohomologyObjIso`. -/
-- blueprint.tex foundations:inf-res / foundations:dim-shift (apex-level right δ-iso)
noncomputable def continuousInfResShiftStepRightApexIso (m : ℕ) (hm : 1 ≤ m)
    (hA : IsDiscrete A) :
    colimit (uSideColimDiagram (contShiftUp.{u, u} A) U m) ≅
      colimit (uSideColimDiagram A U (m + 1)) := by
  haveI : CompactSpace ↥(U : Subgroup G) :=
    isCompact_iff_compactSpace.mp (OpenNormalSubgroup.isClosed_coe U).isCompact
  haveI hδU : IsIso (continuousInfResShiftStepRightDelta A U m hA) :=
    isIso_continuousInfResShiftStepRightDelta A U m hm hA
  -- The coefficient-level right δ-iso at the (forgotten) continuous cohomology,
  -- packaged with an explicit type so the outer colimit composition below only
  -- needs syntactic endpoint matching.  Uses the clean-typed named connecting map
  -- `continuousInfResShiftStepRightDelta`.
  have δIso := asIso (continuousInfResShiftStepRightDelta A U m hA)
  have coefIso :
      (forgetTopModuleCat k).obj (continuousCohomology m
          (discreteModel (Rep.res (U : Subgroup G).subtype (contShiftUp.{u, u} A)))) ≅
        (forgetTopModuleCat k).obj (continuousCohomology (m + 1)
          (discreteModel (Rep.res (U : Subgroup G).subtype A))) :=
    (forgottenContCohomologyObjIso m
        (Rep.res (U : Subgroup G).subtype (contShiftUp.{u, u} A))).symm ≪≫
      δIso ≪≫
      (forgottenContCohomologyObjIso (m + 1) (Rep.res (U : Subgroup G).subtype A))
  exact
    uSideLayerInfResColimIso (contShiftUp.{u, u} A) m U (isDiscrete_contShiftUp hA) ≪≫
    coefIso ≪≫
    (uSideLayerInfResColimIso A (m + 1) U hA).symm

/-- The `↥U`-level forgotten connecting map `uSideForgottenδConj` is the named right connecting
map `continuousInfResShiftStepRightDelta` between the forgotten-cohomology identifications
(API lemma: both are the same `δ`, so consumers rewrite instead of unfolding either). -/
theorem uSideForgottenδConj_eq_rightDelta (m : ℕ) (hA : IsDiscrete A)
    [CompactSpace ↥(U : Subgroup G)] :
    uSideForgottenδConj U A hA m
      = (forgottenContCohomologyObjIso m
            (Rep.res (U : Subgroup G).subtype (contShiftUp.{u, u} A))).inv
        ≫ continuousInfResShiftStepRightDelta A U m hA
        ≫ (forgottenContCohomologyObjIso (m + 1) (Rep.res (U : Subgroup G).subtype A)).hom :=
  rfl

/-- The forward map of `continuousInfResShiftStepRightApexIso` (API lemma): the `↥U`-level
connecting map between the two layer-colimit apex identifications. -/
theorem continuousInfResShiftStepRightApexIso_hom (m : ℕ) (hm : 1 ≤ m) (hA : IsDiscrete A)
    [CompactSpace ↥(U : Subgroup G)] :
    (continuousInfResShiftStepRightApexIso A U m hm hA).hom
      = (uSideLayerInfResColimIso (contShiftUp.{u, u} A) m U (isDiscrete_contShiftUp hA)).hom
        ≫ uSideForgottenδConj U A hA m
        ≫ (uSideLayerInfResColimIso A (m + 1) U hA).inv :=
  rfl

/-- **`G ⧸ U`-conjugation equivariance of the apex-level right δ-iso.** The apex
iso `continuousInfResShiftStepRightApexIso` intertwines the two
`uSideColimConjRepresentation` conjugation actions: the `↥U`-level connecting
map `δ` and the layer-colimit identification are both natural in the coefficient
representation, hence commute with the `G ⧸ U`-conjugation. This is the sole
remaining content of the right δ-iso (the coefficient δ-iso is
`isIso_δ_res_contShiftUp`, already landed); it lets the apex iso corestrict to
the `G ⧸ U`-invariants below via `invariantsLinearEquivCongr`. -/
-- blueprint.tex foundations:inf-res / triviality:sylow (2) (δ commutes with G⧸U conjugation)
theorem continuousInfResShiftStepRightApexIso_equivariant (m : ℕ) (hm : 1 ≤ m)
    (hA : IsDiscrete A) :
    ∀ (q : G ⧸ (U : Subgroup G))
      (x : ↥(colimit (uSideColimDiagram (contShiftUp.{u, u} A) U m))),
      (continuousInfResShiftStepRightApexIso A U m hm hA).toLinearEquiv
          (uSideColimConjRepresentation (contShiftUp.{u, u} A) U m q x)
        = uSideColimConjRepresentation A U (m + 1) q
            ((continuousInfResShiftStepRightApexIso A U m hm hA).toLinearEquiv x) := by
  -- Length (≈55 lines, a third comments): necessary — the morphism-level equivariance is a
  -- seven-step `calc` pasting the two apex bridges and the δ-naturality, then the descent to
  -- elements. A general "conjugate by an iso intertwines" lemma would shorten the `calc`, but
  -- it is used once; strategy direct, not circular.
  -- Assemble from the two prerequisites: the apex bridge (`…-5-3-1-1`) at degrees
  -- `m` (for `contShiftUp A`) and `m+1` (for `A`), and the δ-naturality of the
  -- coefficient connecting iso (`…-5-3-1-2`).  `continuousInfResShiftStepRightApexIso`
  -- is definitionally `L₁ ≪≫ coefIso ≪≫ L₂.symm`, with `coefIso.hom =
  -- uSideForgottenδConj U A hA m`; chaining bridge(m) → δ-naturality → bridge(m+1)
  -- (the last through `L₂.symm`) gives the pointwise equivariance.
  have : CompactSpace ↥(U : Subgroup G) :=
    isCompact_iff_compactSpace.mp (OpenNormalSubgroup.isClosed_coe U).isCompact
  intro q x
  -- Reduce `q` to a class `⟦σ⟧`.
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
  -- Abbreviations for the three morphism-level facts.
  set L₁ := uSideLayerInfResColimIso (contShiftUp.{u, u} A) m U (isDiscrete_contShiftUp hA)
  set L₂ := uSideLayerInfResColimIso A (m + 1) U hA
  set D := uSideForgottenδConj U A hA m
  set Cm := colimMap (uSideColimConjNatTrans (contShiftUp.{u, u} A) U m σ)
  set Cm1 := colimMap (uSideColimConjNatTrans A U (m + 1) σ)
  -- The apex iso's `.hom`, definitionally the composite `L₁.hom ≫ D ≫ L₂.inv`.
  have hΦ : (continuousInfResShiftStepRightApexIso A U m hm hA).hom
      = L₁.hom ≫ D ≫ L₂.inv :=
    continuousInfResShiftStepRightApexIso_hom A U m hm hA
  -- Bridge at degrees `m` and `m+1`.
  have b1 : L₁.hom ≫ uSideIntrinsicConj (contShiftUp.{u, u} A) U m σ
      = Cm ≫ L₁.hom :=
    uSideLayerInfResColimIso_intrinsicConj (contShiftUp.{u, u} A) U m (isDiscrete_contShiftUp hA) σ
  have b2 : L₂.hom ≫ uSideIntrinsicConj A U (m + 1) σ
      = Cm1 ≫ L₂.hom :=
    uSideLayerInfResColimIso_intrinsicConj A U (m + 1) hA σ
  -- δ-naturality of the coefficient connecting iso.
  have d : uSideIntrinsicConj (contShiftUp.{u, u} A) U m σ ≫ D
      = D ≫ uSideIntrinsicConj A U (m + 1) σ :=
    uSideIntrinsicConj_comm_δ U A hA σ m
  -- `I_{m+1} ≫ L₂.inv = L₂.inv ≫ C_{m+1}` from `b2`.
  have hI : uSideIntrinsicConj A U (m + 1) σ ≫ L₂.inv = L₂.inv ≫ Cm1 := by
    rw [Iso.comp_inv_eq, Category.assoc, ← b2, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  -- The morphism-level equivariance.
  have key : Cm ≫ (continuousInfResShiftStepRightApexIso A U m hm hA).hom
      = (continuousInfResShiftStepRightApexIso A U m hm hA).hom ≫ Cm1 := by
    rw [hΦ]
    calc Cm ≫ L₁.hom ≫ D ≫ L₂.inv
        = (Cm ≫ L₁.hom) ≫ D ≫ L₂.inv := by rw [Category.assoc]
      _ = (L₁.hom ≫ uSideIntrinsicConj (contShiftUp.{u, u} A) U m σ) ≫ D ≫ L₂.inv := by
            rw [b1]
      _ = L₁.hom ≫ (uSideIntrinsicConj (contShiftUp.{u, u} A) U m σ ≫ D) ≫ L₂.inv := by
            simp only [Category.assoc]
      _ = L₁.hom ≫ (D ≫ uSideIntrinsicConj A U (m + 1) σ) ≫ L₂.inv := by rw [d]
      _ = L₁.hom ≫ D ≫ uSideIntrinsicConj A U (m + 1) σ ≫ L₂.inv := by
            simp only [Category.assoc]
      _ = L₁.hom ≫ D ≫ L₂.inv ≫ Cm1 := by rw [hI]
      _ = (L₁.hom ≫ D ≫ L₂.inv) ≫ Cm1 := by simp only [Category.assoc]
  -- Descend `key` to the pointwise statement (`uSideColimConjRepresentation_mk`
  -- and `Iso.toLinearEquiv_apply` are definitional, so `exact happ` closes it).
  rw [Iso.toLinearEquiv_apply, Iso.toLinearEquiv_apply, uSideColimConjRepresentation_mk,
    uSideColimConjRepresentation_mk]
  have happ := ConcreteCategory.congr_hom key x
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at happ
  exact happ

/-- **Right term δ-iso** of the continuous inf-res dimension-shift step:
`Hᵐ_cont(↥U, res(contShiftUp A))^{G ⧸ U} ≅ Hᵐ⁺¹_cont(↥U, res A)^{G ⧸ U}`.

The `↥U`-level continuous connecting iso (coefficient core
`isIso_δ_res_contShiftUp`, `res(contInd A)` is `↥U`-acyclic), passed to the
`G ⧸ U`-conjugation invariants (`uSideColimConjInvariants`) functorially.  Built
by corestricting the apex-level δ-iso `continuousInfResShiftStepRightApexIso` to
the `G ⧸ U`-invariants submodules via `invariantsLinearEquivCongr`, which
consumes the conjugation-equivariance
`continuousInfResShiftStepRightApexIso_equivariant`.  Stated on the
short-complex right terms `X₃` (definitionally the invariants objects). -/
-- blueprint.tex foundations:inf-res (right δ-iso, ↥U-level to G ⧸ U-invariants)
noncomputable def continuousInfResShiftStepRightIso (m : ℕ) (hm : 1 ≤ m)
    (hA : IsDiscrete A) :
    (continuousInfResShortComplex (contShiftUp.{u, u} A) m U hm (isDiscrete_contShiftUp hA)).X₃ ≅
      (continuousInfResShortComplex A (m + 1) U (Nat.le_add_left 1 m) hA).X₃ :=
  (invariantsLinearEquivCongr
    (uSideColimConjRepresentation (contShiftUp.{u, u} A) U m)
    (uSideColimConjRepresentation A U (m + 1))
    (continuousInfResShiftStepRightApexIso A U m hm hA).toLinearEquiv
    (continuousInfResShiftStepRightApexIso_equivariant A U m hm hA)).toModuleIso

/-- **Inflation–δ step in every degree** (the degree-generic form of
`continuousInf_contShiftUp_δ_eq`, `ContinuousInfResRecColim.lean`): the continuous inflation of
`contShiftUp B` followed by the whole-group dimension-shift connecting map is the finite
`G ⧸ U` invariants connecting map followed by the continuous inflation of `B`, conjugated by the
forgotten-cohomology and `relInvariantsDiscreteModelIso` bridges — `continuousInf_comm_δ`
whiskered by its flanking bridges. -/
theorem continuousInf_contShiftUp_δ_eq_deg (B : Rep.{u, u, u} k G) (m : ℕ) (hB : IsDiscrete B)
    (h1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res (U : Subgroup G).subtype B)))) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    (forgetTopModuleCat k).map (continuousInf (discreteModel (contShiftUp.{u, u} B)) m
        (U : Subgroup G))
      ≫ (forgottenContCohomologyObjIso m (contShiftUp.{u, u} B)).inv
      ≫ continuousInfResShiftStepMiddleDelta B m hB
    = (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ m).map
          (relInvariantsDiscreteModelIso (contShiftUp.{u, u} B) (U : Subgroup G)).hom)
      ≫ (forgottenContCohomologyObjIso m
            (Rep.quotientToInvariants (contShiftUp.{u, u} B) (U : Subgroup G))).inv
      ≫ continuousInfResShiftStepLeftContDelta B U m hB h1
      ≫ (forgottenContCohomologyObjIso (m + 1) (Rep.quotientToInvariants B (U : Subgroup G))).hom
      ≫ (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ (m + 1)).map
          (relInvariantsDiscreteModelIso B (U : Subgroup G)).inv)
      ≫ (forgetTopModuleCat k).map
          (continuousInf (discreteModel B) (m + 1) (U : Subgroup G))
      ≫ (forgottenContCohomologyObjIso (m + 1) B).inv := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have hB' := continuousInf_comm_δ (A := B) (U := U) hB h1 m
  simp only [contShiftUpInvariants_X1_eq, contShiftUpInvariants_X3_eq] at hB'
  have key := ((forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ m).map
        (relInvariantsDiscreteModelIso (contShiftUp.{u, u} B) (U : Subgroup G)).hom)
      ≫ (forgottenContCohomologyObjIso m
        (Rep.quotientToInvariants (contShiftUp.{u, u} B) (U : Subgroup G))).inv) ≫= hB'
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at key
  have hX₃ : (relInvariantsDiscreteModelIso (contShiftUp.{u, u} B) (U : Subgroup G)).hom
      ≫ (relInvariantsDiscreteModelIso (contShiftUpShortComplex B).X₃ (U : Subgroup G)).inv
      = 𝟙 _ := Iso.hom_inv_id _
  simp only [← Functor.map_comp_assoc] at key
  rw [hX₃] at key
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Functor.map_comp] at key
  rw [continuousInfResShiftStepMiddleDelta, continuousInfResShiftStepLeftContDelta]
  -- The `convert` side goals are object identities only: `(contShiftUpShortComplex B).X₃/X₁ =
  -- contShiftUp B / B` (both wrappers `@[implicit_reducible]`) and Mathlib's
  -- `continuousCohomology m ((relInvariantsFunctor k U).obj X)
  --   = (functor k _ m).obj (TopRep.of _)`;
  -- the `convert` runs under `with_implicit`. Stored term: `.implicit` passes with only Mathlib's
  -- `Rep.quotientToInvariantsFunctor` allowed (`(crossInfSourceQ B U).X₁` vs
  -- `quotientToInvariants`): an upstream seam, annotated (port-slab-15-followup-1).
  with_implicit
    convert key.symm using 3 <;> rfl

/-- **Left compatibility square** of the dimension-shift step: through the left
and middle δ-isos, the continuous inflation of `contShiftUp A` at degree `m`
matches the continuous inflation of `A` at degree `m + 1`. -/
-- blueprint.tex foundations:inf-res (continuousInf commutes with (left,middle) δ)
theorem continuousInfResShiftStep_comm_left (m : ℕ) (hm : 1 ≤ m) (hA : IsDiscrete A)
    (hvanish : ∀ i : ℕ, 1 ≤ i → i < m + 1 →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    (continuousInfResShiftStepLeftIso A U m hm hA hvanish).hom ≫
        (continuousInfResShortComplex A (m + 1) U (Nat.le_add_left 1 m) hA).f
      = (continuousInfResShortComplex (contShiftUp.{u, u} A) m U hm
            (isDiscrete_contShiftUp hA)).f ≫
        (continuousInfResShiftStepMiddleIso A U m hm hA).hom := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have hvanish1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res (U : Subgroup G).subtype A))) := hvanish 1 le_rfl (by omega)
  -- Expose the honest legs: the left δ-iso is the finite `G ⧸ U` invariants δ between the
  -- layer agreement isos, the middle δ-iso is the `G`-level continuous δ between the
  -- forgotten-cohomology identifications.
  rw [continuousInfResShiftStepLeftIso_hom, continuousInfResShortComplex_f,
    continuousInfResShortComplex_f, continuousInfResShiftStepMiddleIso_hom]
  -- Step 1: inflation–δ naturality moves the `G`-level δ to the `U`-invariants δ.
  rw [reassoc_of% (continuousInf_contShiftUp_δ_eq_deg U A m hA hvanish1)]
  -- Step 2: the continuous `U`-invariants δ is the finite `G ⧸ U` one between the layer
  -- agreement bridges; the `relInvariantsDiscreteModelIso` / forgotten-cohomology legs
  -- cancel pairwise.
  rw [← continuousInfResShiftStepLeftContDelta_eq A U m hA hvanish1]
  have hcancel : ∀ (p : ℕ) {X Y : TopRep.{u} k (G ⧸ (U : Subgroup G))} (e : X ≅ Y)
      {W : ModuleCat.{u} k}
      (g : (forgetTopModuleCat k).obj ((ContinuousCohomology.functor k _ p).obj X) ⟶ W),
      (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ p).map e.hom)
        ≫ (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ p).map e.inv) ≫ g
        = g := by
    intro p X Y e W g
    rw [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, hcancel, Iso.inv_hom_id, Category.comp_id]

/-- **Corestriction compatibility of the right δ-iso.** Composing the right
δ-iso `continuousInfResShiftStepRightIso` (on the `G ⧸ U`-invariants terms `X₃`)
with the invariants inclusion `uSideColimConjInvariantsιApex` into the layer
colimit apex equals the invariants inclusion followed by the apex-level right
δ-iso `continuousInfResShiftStepRightApexIso`.  This is exactly the
`invariantsLinearEquivCongr` compatibility: the right δ-iso is, by construction,
the apex-level δ-iso restricted to the invariants submodules, so it agrees with
the apex iso under the (injective) invariants inclusion.  Holds definitionally
(both sides send an invariant class `y` to `apexIso y.1`). -/
-- blueprint.tex foundations:inf-res (right δ-iso corestriction ≫ inclusion = incl ≫ apex δ)
theorem continuousInfResShiftStepRightIso_comp_ιApex (m : ℕ) (hm : 1 ≤ m)
    (hA : IsDiscrete A) :
    (continuousInfResShiftStepRightIso A U m hm hA).hom ≫
        uSideColimConjInvariantsιApex A U (m + 1)
      = uSideColimConjInvariantsιApex (contShiftUp.{u, u} A) U m ≫
        (continuousInfResShiftStepRightApexIso A U m hm hA).hom :=
  rfl

-- `respectTransparency.types false` (declared, `cause: upstream`; dashboard/annotations.json): the
-- middle/apex δ-isos, read through their API lemmas `…MiddleIso_hom` / `…RightApexIso_hom` /
-- `uSideForgottenδConj_eq_rightDelta` (by `rw`, so no `id` cast is left), meet the
-- `forget_continuousRes_eq` legs across the
-- `homology (fcc.obj X) m` vs `(forgottenContCohomologyFunctor m).obj X` object diamond — Mathlib's
-- `HomologicalComplex.homologyFunctor` must unfold — so `rw [reassoc_of% hc]` only fires with the
-- type-level defeq check relaxed (verified 2026-10-05: without it, `rewrite` finds no occurrence).
set_option backward.isDefEq.respectTransparency.types false in
/-- **Apex-level right compatibility square** of the dimension-shift step: through
the middle δ-iso and the *apex-level* right δ-iso
`continuousInfResShiftStepRightApexIso`, the continuous restriction transported
to the layer-colimit apex (`forgetContinuousResToApex`) of `contShiftUp A` at
degree `m` matches that of `A` at degree `m + 1`.

This is the mathematical core of the right compatibility square: it is the
continuous change-of-group compatibility of the connecting map `δ` (the analogue
of the finite `TateCohomology.res_comm_δ`), threaded through the `↥U`-side
layer colimit apex, *before* corestricting to the `G ⧸ U`-invariants.  The
invariants-corestriction glue (`continuousInfResShiftStepRightIso_comp_ιApex`
together with `continuousResToInvariants_comp_ιApex`) reduces the full square
`continuousInfResShiftStep_comm_right` to this apex-level statement. -/
-- blueprint.tex foundations:inf-res (apex-level continuousRes commutes with (middle,apex-right) δ)
theorem continuousInfResShiftStep_comm_right_apex (m : ℕ) (hm : 1 ≤ m)
    (hA : IsDiscrete A) :
    (continuousInfResShiftStepMiddleIso A U m hm hA).hom ≫
        forgetContinuousResToApex A (m + 1) U hA
      = forgetContinuousResToApex (contShiftUp.{u, u} A) m U (isDiscrete_contShiftUp hA) ≫
        (continuousInfResShiftStepRightApexIso A U m hm hA).hom := by
  have : CompactSpace ↥(U : Subgroup G) :=
    isCompact_iff_compactSpace.mp (OpenNormalSubgroup.isClosed_coe U).isCompact
  -- The mathematical core is the change-of-group `δ` compatibility
  -- (`continuousForgottenRes_comm_δ`), packaged via the clean-typed named connecting maps
  -- `continuousInfResShiftStepMiddleDelta` / `continuousInfResShiftStepRightDelta`.  The bridge
  -- lemma `hc` is exactly `continuousForgottenRes_comm_δ` restated with those named δ maps:
  --   `δ_G ≫ homologyMap (resForgottenCochainMap ↑U A) (m+1)`
  --     `= homologyMap (resForgottenCochainMap ↑U (contShiftUp A)) m ≫ δ_U`.
  -- After rewriting the two apex/middle δ-isos by their API lemmas and `forget_continuousRes_eq`,
  -- `rw [reassoc_of% hc]`
  -- turns the LHS `δ_G ≫ homologyMap` into `homologyMap ≫ δ_U`, and the two sides differ only by
  -- a residual `oU_S.hom ≫ oU_S.inv` on the RHS.  That cancellation sits across a Quiver instance
  -- diamond at the `homologyMap ↔ δ` junction: `δ_U`/`oU_S`'s objects are typed through
  -- `(forgottenContCohomologyFunctor m).obj (res (contShiftUp A))` while `homologyMap`'s codomain
  -- is the *defeq* `HomologicalComplex.homology (forgottenContCochainComplex.obj (res
  -- (contShiftUp A))) m`
  -- (the same object via different instance paths).  `rw`/`simp` refuse the residual
  -- `Iso.hom_inv_id_assoc` at `instances` transparency, but `erw` matches it up to full defeq and
  -- resolves the diamond; the trailing `Category.assoc` (also via `erw`) reassociates the sides.
  have hc : continuousInfResShiftStepMiddleDelta A m hA ≫
        HomologicalComplex.homologyMap (resForgottenCochainMap (U : Subgroup G) A) (m + 1)
      = HomologicalComplex.homologyMap
            (resForgottenCochainMap (U : Subgroup G) (contShiftUp.{u, u} A)) m ≫
          continuousInfResShiftStepRightDelta A U m hA :=
    continuousForgottenRes_comm_δ (H := (U : Subgroup G))
      (contShiftUpShortComplex_shortExact A) (isDiscrete_contInd hA) m (m + 1) rfl
  rw [continuousInfResShiftStepMiddleIso_hom, continuousInfResShiftStepRightApexIso_hom,
    uSideForgottenδConj_eq_rightDelta]
  simp only [forgetContinuousResToApex,
    forget_continuousRes_eq (H := (U : Subgroup G)), Category.assoc,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  -- `rw [reassoc_of% hc]` rewrites the LHS `δ_G ≫ homologyMap` to `homologyMap ≫ δ_U`, then closes
  -- the goal via its trailing auto-`rfl`.  (Pre-bump a residual `oU_S.hom ≫ oU_S.inv`
  -- remained on the RHS across the `homology`-vs-`forgottenContCohomologyFunctor`
  -- Quiver instance diamond, needing an
  -- `erw [Iso.hom_inv_id_assoc, Category.assoc]` to cancel up to full defeq.  Mathlib #44011/#45277
  -- made the `homology` carrier `implicit_reducible`, so the diamond now resolves at the reducible
  -- transparency `rw` uses and the `erw` is redundant.)
  rw [reassoc_of% hc]

/-- **Right compatibility square** of the dimension-shift step: through the
middle and right δ-isos, the corestricted continuous restriction of
`contShiftUp A` at degree `m` matches that of `A` at degree `m + 1`. -/
-- blueprint.tex foundations:inf-res (continuousResToInvariants commutes with (middle,right) δ)
theorem continuousInfResShiftStep_comm_right (m : ℕ) (hm : 1 ≤ m) (hA : IsDiscrete A) :
    (continuousInfResShiftStepMiddleIso A U m hm hA).hom ≫
        (continuousInfResShortComplex A (m + 1) U (Nat.le_add_left 1 m) hA).g
      = (continuousInfResShortComplex (contShiftUp.{u, u} A) m U hm
            (isDiscrete_contShiftUp hA)).g ≫
        (continuousInfResShiftStepRightIso A U m hm hA).hom := by
  -- The right term `X₃` is the `G ⧸ U`-invariants object, and its inclusion into
  -- the layer-colimit apex `uSideColimConjInvariantsιApex` is a monomorphism, so
  -- it suffices to prove the square after post-composing with that inclusion.
  refine (cancel_mono (uSideColimConjInvariantsιApex A U (m + 1))).mp ?_
  -- Both `.g ≫ ιApex` collapse (definitionally) to `forgetContinuousResToApex`
  -- (corestriction only relabels the codomain, `continuousResToInvariants_comp_ιApex`),
  -- and `RightIso ≫ ιApex(A)` equals `ιApex(contShiftUp A) ≫ apex-δ`
  -- (`continuousInfResShiftStepRightIso_comp_ιApex`); both hold elementwise by `rfl`,
  -- so post-composition with the mono `ιApex` reduces the square, elementwise, to the
  -- apex-level square `continuousInfResShiftStep_comm_right_apex`.
  rw [Category.assoc, Category.assoc, continuousInfResShiftStepRightIso_comp_ιApex,
    continuousInfResShortComplex_g, continuousInfResShortComplex_g,
    continuousResToInvariants_comp_ιApex, ← Category.assoc, continuousResToInvariants_comp_ιApex]
  exact continuousInfResShiftStep_comm_right_apex A U m hm hA

/-- **The continuous inf-res dimension-shift step isomorphism of short complexes.**

`continuousInfResShortComplex (contShiftUp A) m U hm _ ≅
  continuousInfResShortComplex A (m+1) U _ hA`,

assembled by `ShortComplex.isoMk` from the three term-wise dimension-shift
δ-isos (`…LeftIso`, `…MiddleIso`, `…RightIso`) and the two compatibility squares
(`…comm_left`, `…comm_right`).  It consumes exactly the whole-`↥U` intermediate
vanishing `hvanish` (only its degree-`1` value is used, inside `…LeftIso`); no
new hypotheses on `A`.

This reframes the colimit dimension-shift step
`layerInfResDiagram_homology_colim_isZero_shift_step` as the continuous analog of
the finite `infResComplexHigher_exact` inductive step: feed the IH-exactness at
`contShiftUp A` through this iso (`ShortComplex.exact_of_iso`) to get exactness at
`A` in degree `m + 1`. -/
-- blueprint.tex foundations:inf-res (dimension-shift step iso, continuous form)
noncomputable def continuousInfResShiftStepIso (m : ℕ) (hm : 1 ≤ m)
    (hA : IsDiscrete A)
    (hvanish : ∀ i : ℕ, 1 ≤ i → i < m + 1 →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    continuousInfResShortComplex (contShiftUp.{u, u} A) m U hm (isDiscrete_contShiftUp hA) ≅
      continuousInfResShortComplex A (m + 1) U (Nat.le_add_left 1 m) hA :=
  ShortComplex.isoMk
    (continuousInfResShiftStepLeftIso A U m hm hA hvanish)
    (continuousInfResShiftStepMiddleIso A U m hm hA)
    (continuousInfResShiftStepRightIso A U m hm hA)
    (continuousInfResShiftStep_comm_left A U m hm hA hvanish)
    (continuousInfResShiftStep_comm_right A U m hm hA)

/-- **Dimension-shift induction step** for
`layerInfResDiagram_homology_colim_isZero` (child
`triviality-2-3-1-1-1-3-1-1-1-3-1-1-2`).

This is the genuinely colimit-level, non-circular inductive step of the
five-term core.  Assuming the colimit middle-homology vanishing already holds at
degree `m` for *every* discrete `G`-module `B` (with the correspondingly shifted
intermediate-vanishing hypothesis `hvB`), we derive it for `A` at degree `m + 1`.
The hypothesis `IH` is quantified over `B` so that the assembly (child `-3`) can
feed it the coinduced dimension shift `shiftUp A`, for which `hvanish` at `m + 1`
supplies the shifted `hvB` at `m`.

Route (deferred proof `triviality-2-3-1-1-1-3-1-1-1-3-1-1-2-1`): mirror the
hand-built LHS dimension-shift pattern
(`CFT/Foundations/InflationRestriction.lean` `finite_ker_inflation_shift_step`,
`finite_ker_inflation`) and the vanishing-case skeleton `infResComplexHigher_exact`,
but recast each connecting map `δ` as a *colimit-vanishing* rather than a
per-layer iso (per-layer `δ`'s are not isos without the intermediate vanishing):
one coinduced dimension shift `shiftUp` (`CFT/Foundations/DimensionShift.lean`),
the SESs `invSESa_shortExact` / `invSESb_shortExact`, connecting maps
`invSESa_δ` / `shiftUp_δ_G_iso` / `inf_invSESa_δ`.  The finite error term at each
layer is `Hᵖ(G/U, H¹(U/V, A^V))` (with `(G/V)/(U/V) ≅ G/U` fixed across layers),
whose colimit over `V` is `Hᵖ(G/U, colim_V H¹(U/V, A^V)) =
Hᵖ(G/U, H¹_cont(↥U, res A)) = 0` for `1 ≤ 1 ≤ (m+1)-1` via `hvanish`
(`isColimit_uSideLayerCocone` + `isZero_continuousCohomology_discreteModel_iff`,
and `Hᵖ(G/U, −)` commutes with the filtered colimit since `G/U` is finite). -/
-- blueprint.tex foundations:inf-res (dimension-shift step, colimit form)
theorem layerInfResDiagram_homology_colim_isZero_shift_step (m : ℕ) (hm : 1 ≤ m)
    (IH : ∀ (B : Rep.{u, u, u} k G), IsDiscrete B →
      (∀ i : ℕ, 1 ≤ i → i < m →
        IsZero (continuousCohomology i
          (discreteModel (Rep.res (U : Subgroup G).subtype B)))) →
      IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
        (layerInfResDiagram B m U hm).homology))
    (hA : IsDiscrete A)
    (hvanish : ∀ i : ℕ, 1 ≤ i → i < m + 1 →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
      (layerInfResDiagram A (m + 1) U (by omega)).homology) := by
  -- **Reframing lemma.** Via `layerInfResDiagramColimIso` the colimit of the
  -- finite-layer middle-homology diagram is the homology of the continuous
  -- inf-res short complex (AB5: `colim` preserves homology, `mapHomologyIso`),
  -- so its vanishing is exactly middle-exactness of that short complex.
  have reframe : ∀ (B : Rep.{u, u, u} k G) (p : ℕ) (hp : 1 ≤ p) (hB : IsDiscrete B),
      IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
          (layerInfResDiagram B p U hp).homology) ↔
        (continuousInfResShortComplex B p U hp hB).Exact := by
    intro B p hp hB
    rw [ShortComplex.exact_iff_isZero_homology]
    constructor
    · intro h
      exact IsZero.of_iso h
        ((ShortComplex.homologyMapIso (layerInfResDiagramColimIso B p U hp hB)).symm ≪≫
          (layerInfResDiagram B p U hp).mapHomologyIso
            (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)))
    · intro h
      exact IsZero.of_iso h
        (((layerInfResDiagram B p U hp).mapHomologyIso
            (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k))).symm ≪≫
          ShortComplex.homologyMapIso (layerInfResDiagramColimIso B p U hp hB))
  -- IH output at the continuous coinduced shift `contShiftUp A`, reframed as
  -- middle-exactness of its degree-`m` continuous inf-res short complex.
  have hB : IsDiscrete (contShiftUp.{u, u} A) := isDiscrete_contShiftUp hA
  have hvB : ∀ i : ℕ, 1 ≤ i → i < m →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res (U : Subgroup G).subtype (contShiftUp.{u, u} A)))) :=
    hvanish_contShiftUp_transfer A (U : Subgroup G) hA
      (OpenNormalSubgroup.isClosed_coe U) m hvanish
  have IHexact : (continuousInfResShortComplex (contShiftUp.{u, u} A) m U hm hB).Exact :=
    (reframe (contShiftUp.{u, u} A) m hm hB).mp (IH (contShiftUp.{u, u} A) hB hvB)
  -- Transport degree-`m` exactness for `contShiftUp A` to degree-`(m+1)` for `A`
  -- through the continuous dimension-shift step iso of short complexes.
  have step : (continuousInfResShortComplex A (m + 1) U (Nat.le_add_left 1 m) hA).Exact :=
    ShortComplex.exact_of_iso (continuousInfResShiftStepIso A U m hm hA hvanish) IHexact
  exact (reframe A (m + 1) (Nat.le_add_left 1 m) hA).mpr step

/-- **Vanishing of the colimit of the finite-layer middle homology diagram**
(five-term core).

Under the whole-`↥U` intermediate vanishing `hvanish`, the filtered colimit of
the pointwise middle-homology diagram
`V ↦ H_middle(layer_V) = ((layerInfResDiagram A n U hn).homology).obj V` is a zero
object.  This is the genuinely colimit-level five-term inflation–restriction
content, assembled by induction on `n` from the unconditional base case
`layerInfResDiagram_homology_colim_isZero_base` (`n = 1`) and the dimension-shift
inductive step `layerInfResDiagram_homology_colim_isZero_shift_step` (`n = m+1`),
the latter fed the induction hypothesis at the coinduced shift `shiftUp A`.

Note: the per-layer terms `H_middle(layer_V)` do **not** individually vanish (the
transition maps of the `↥U`-side layer system are not isos — see this task's
family `notes`), so the vanishing is genuinely a statement about the colimit and
cannot be obtained from levelwise exactness via `colim_mapShortComplex_exact`. -/
-- blueprint.tex foundations:inf-res (colim_V H_middle(layer_V) = 0)
theorem layerInfResDiagram_homology_colim_isZero (hn : 1 ≤ n) (hA : IsDiscrete A)
    (hvanish : ∀ i : ℕ, 1 ≤ i → i < n →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
      (layerInfResDiagram A n U hn).homology) := by
  -- Induction on `n`, generalised over `A` (the shift step consumes the
  -- induction hypothesis at `shiftUp A`, hence the `∀ B` quantifier).
  suffices H : ∀ (n : ℕ) (hn : 1 ≤ n) (A : Rep.{u, u, u} k G), IsDiscrete A →
      (∀ i : ℕ, 1 ≤ i → i < n →
        IsZero (continuousCohomology i
          (discreteModel (Rep.res (U : Subgroup G).subtype A)))) →
      IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
        (layerInfResDiagram A n U hn).homology) by
    exact H n hn A hA hvanish
  clear hvanish hn hA
  intro n
  induction n with
  | zero => intro hn; exact absurd hn (by omega)
  | succ m ih =>
    intro hn A hA hvanish
    by_cases hm : 1 ≤ m
    · -- `n = m + 1` with `m ≥ 1`: the dimension-shift step, fed the induction
      -- hypothesis (quantified over every discrete `B`) at degree `m`.
      exact layerInfResDiagram_homology_colim_isZero_shift_step A U m hm
        (fun B hB hvB => ih hm B hB hvB) hA hvanish
    · -- `m = 0`, i.e. `n = 1`: the unconditional base case.
      have hm0 : m = 0 := by omega
      subst hm0
      exact layerInfResDiagram_homology_colim_isZero_base A U hA

-- blueprint.tex foundations:inf-res (exactness at Hⁿ(G,A), colimit form)
theorem layerInfResDiagram_map_colim_exact (hn : 1 ≤ n) (hA : IsDiscrete A)
    (hvanish : ∀ i : ℕ, 1 ≤ i → i < n →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    ((layerInfResDiagram A n U hn).map colim).Exact := by
  -- AB5: `colim` on the filtered index `LayerInfResIndexCat U` preserves homology
  -- (`colim_preservesHomology`, `HomologyColimit.lean`), so the homology of the
  -- colimit short complex is the colimit of the pointwise middle-homology
  -- diagram (`ShortComplex.mapHomologyIso`).  Exactness at the middle is then
  -- exactly the vanishing of that colimit, supplied by the five-term core
  -- `layerInfResDiagram_homology_colim_isZero`.
  rw [ShortComplex.exact_iff_isZero_homology]
  exact IsZero.of_iso (layerInfResDiagram_homology_colim_isZero A n U hn hA hvanish)
    ((layerInfResDiagram A n U hn).mapHomologyIso
      (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)))

-- blueprint.tex foundations:inf-res (inflation kernel colimit vanishes — degree ≥ 2)
/-- **Degree `≥ 2` branch** of `isZero_colimit_kernel_layerInfResInf`.  This is the
genuine transgression/`Hⁿ⁻¹`-colimit content of the inflation kernel vanishing:
for `n ≥ 2` the levelwise inflation is *not* mono in general, so the kernel
diagram is nonzero pointwise and its colimit vanishing must be argued at the
colimit level.  Discharged by the downstream AB5 filtered-colimit recursion
export `isZero_colimit_kernel_layerInfResInf_two_le_rec`
(`ContinuousInfResRecColim.lean`, identical statement shape). -/
theorem isZero_colimit_kernel_layerInfResInf_two_le (hn2 : 2 ≤ n) (hA : IsDiscrete A)
    (hvanish : ∀ i : ℕ, 1 ≤ i → i < n →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    IsZero (colim.obj (kernel (layerInfResInf A n U))) := by
  -- The genuine degree-`≥ 2` transgression content is proved downstream in
  -- `ContinuousInfResRecColim` via the AB5 filtered-colimit recursion SES; the
  -- export `isZero_colimit_kernel_layerInfResInf_two_le_rec` has the identical
  -- statement shape.  blueprint.tex foundations:inf-res (Prop. 1.29).
  exact isZero_colimit_kernel_layerInfResInf_two_le_rec A U n hn2 hA hvanish

/-- **Vanishing of the colimit of the inflation kernel diagram** (child
obligation of the AB5 mono core, deferred to `triviality-2-3-1-1-1-3-1-1-1-3-2-1`).

The kernel — taken in the abelian functor category
`LayerInfResIndexCat U ⥤ ModuleCat k` — of the finite-layer inflation natural
transformation `layerInfResInf` has zero filtered colimit under `hvanish`.  For
`n = 1` the levelwise inflation is a monomorphism (no hypothesis needed), so the
kernel diagram is levelwise zero; for `n ≥ 2` the kernel at each layer `V` is the
image of the transgression/`Hⁿ⁻¹`-type term of the abstract five-term
inflation–restriction sequence (`TateCohomology.infResComplexHigher`), whose
colimit over `V` is `Hⁿ⁻¹_cont(↥U, res A) = 0`, supplied by `hvanish` through
`isColimit_uSideLayerCocone` + `isZero_continuousCohomology_discreteModel_iff`. -/
-- blueprint.tex foundations:inf-res (inflation kernel colimit vanishes)
theorem isZero_colimit_kernel_layerInfResInf (hn : 1 ≤ n) (hA : IsDiscrete A)
    (hvanish : ∀ i : ℕ, 1 ≤ i → i < n →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    IsZero (colim.obj (kernel (layerInfResInf A n U))) := by
  -- Case split on the degree.  For `n = 1` the finite-layer inflation is
  -- levelwise a monomorphism with *no* vanishing hypothesis (the abstract
  -- inflation `TateCohomology.infResComplexHigher_mono` needs only the vacuous
  -- `1 ≤ i ≤ 0`), so the whole kernel natural transformation is mono, its
  -- kernel in the abelian functor category is a zero object, and `colim` (which
  -- preserves zero morphisms) sends it to a zero object.  For `n ≥ 2` the
  -- levelwise map is not mono and the genuine colimit-level transgression
  -- argument is `isZero_colimit_kernel_layerInfResInf_two_le`.
  rcases eq_or_lt_of_le hn with h1 | h2
  · subst h1
    have happ : ∀ X, Mono ((layerInfResInf A 1 U).app X) := by
      intro V
      have : (U : Subgroup G).Normal := U.isNormal'
      have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
      rw [layerInfResInf_app, layerInfResInfApp_eq_inflationMap]
      exact mono_inflationMap A 1 le_rfl V.property
        (fun i hi hle => absurd hle (by omega))
    have hmono : Mono (layerInfResInf A 1 U) := NatTrans.mono_of_mono_app _
    exact Functor.map_isZero colim (isZero_kernel_of_mono (layerInfResInf A 1 U))
  · exact isZero_colimit_kernel_layerInfResInf_two_le A n U h2 hA hvanish

/-- **Mono of the colimit of the finite-layer inflation leg** (homological core,
deferred to `triviality-2-3-1-1-1-3-1-1-1-3-2`).

Under the whole-`↥U` intermediate vanishing `hvanish`, the left map of
`(layerInfResDiagram A n U hn).map colim` — the colimit of the finite-layer
inflation natural transformation — is a monomorphism.  Proof route: AB5 exactness
of filtered colimits in `ModuleCat k` reduces (via `PreservesKernel.iso` for the
finite-limit-preserving functor `colim`) to the vanishing of the colimit of the
inflation kernel diagram `isZero_colimit_kernel_layerInfResInf`. -/
-- blueprint.tex foundations:inf-res (inflation injective in degree n, colimit form)
theorem mono_layerInfResDiagram_map_colim_f (hn : 1 ≤ n) (hA : IsDiscrete A)
    (hvanish : ∀ i : ℕ, 1 ≤ i → i < n →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    Mono (((layerInfResDiagram A n U hn).map colim).f) := by
  -- `((layerInfResDiagram A n U hn).map colim).f = colim.map (layerInfResInf A n U)`
  -- (`ShortComplex.map` applies the functor `colim` to the left map `f`).
  -- Filtered colimits in `ModuleCat k` are exact (AB5): `colim` preserves finite
  -- limits, hence kernels, so `ker (colim.map η) ≅ colim (ker η)`
  -- (`PreservesKernel.iso`).  The latter vanishes by
  -- `isZero_colimit_kernel_layerInfResInf`, so `colim.map η` is a monomorphism
  -- (`mono_of_isZero_kernel`).
  have : IsFiltered (LayerInfResIndexCat U) := inferInstance
  change Mono (colim.map (layerInfResInf A n U))
  apply Preadditive.mono_of_isZero_kernel
  exact IsZero.of_iso
    (isZero_colimit_kernel_layerInfResInf A n U hn hA hvanish)
    (PreservesKernel.iso colim (layerInfResInf A n U)).symm

/-- **Exactness at the middle term** of the continuous inflation–restriction
sequence (deliverable for `triviality-2-3-1-1-1-3-1-1-2`).  For `n ≥ 1`, if the
continuous cohomology of the (profinite) subgroup `↥U` vanishes in intermediate
degrees, `Hⁱ_cont(↥U, res A) = 0` for `1 ≤ i ≤ n-1`, then the short complex
`continuousInfResShortComplex A n U hn hA` is exact at `Hⁿ_cont(G, A)`: the kernel
of restriction to `↥U` equals the image of inflation from `G ⧸ U`.

Proved by carrying `layerInfResDiagram_map_colim_exact` (AB5 filtered-colimit
exactness of the finite-layer inf–res diagram) across the short-complex colimit
isomorphism `layerInfResDiagramColimIso`, via `ShortComplex.exact_of_iso`. -/
-- blueprint.tex foundations:inf-res (exactness at Hⁿ(G,A), continuous form)
theorem continuousInfResShortComplex_exact (hn : 1 ≤ n) (hA : IsDiscrete A)
    (hvanish : ∀ i : ℕ, 1 ≤ i → i < n →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    (continuousInfResShortComplex A n U hn hA).Exact :=
  ShortComplex.exact_of_iso (layerInfResDiagramColimIso A n U hn hA)
    (layerInfResDiagram_map_colim_exact A n U hn hA hvanish)

/-- **Mono of the forgotten continuous inflation, transported from the colimit
diagram** (deliverable 4 export for `triviality-2-3-1-1-1-3-1-1-3`).

Transport of `mono_layerInfResDiagram_map_colim_f` across the short-complex
colimit isomorphism `layerInfResDiagramColimIso`: the middle/left squares of the
iso are isomorphisms, so mono of the colimit inflation leg transports to mono of
`(forgetTopModuleCat k).map (continuousInf (discreteModel A) n (U : Subgroup G))` (the left map
`f` of
`continuousInfResShortComplex`).  The sibling mono task then reflects this through
the faithful `forgetTopModuleCat` to obtain `Mono (continuousInf (discreteModel A) n (U : Subgroup
G))`. -/
-- blueprint.tex foundations:inf-res (inflation injective in degree n, forgetful form)
theorem mono_forget_continuousInf_infRes (hn : 1 ≤ n) (hA : IsDiscrete A)
    (hvanish : ∀ i : ℕ, 1 ≤ i → i < n →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    Mono ((forgetTopModuleCat k).map (continuousInf (discreteModel A) n (U : Subgroup G))) := by
  set e := layerInfResDiagramColimIso A n U hn hA with he
  have hmono := mono_layerInfResDiagram_map_colim_f A n U hn hA hvanish
  have hf : (continuousInfResShortComplex A n U hn hA).f
      = inv e.hom.τ₁ ≫ (((layerInfResDiagram A n U hn).map colim).f ≫ e.hom.τ₂) := by
    rw [IsIso.eq_inv_comp]
    exact e.hom.comm₁₂
  have : Mono ((continuousInfResShortComplex A n U hn hA).f) := by
    rw [hf]; exact mono_comp _ _
  exact this

/-- **Left-exactness: continuous inflation is a monomorphism** (`foundations:inf-res`,
continuous form).  For a profinite group `G`, a discrete `G`-module `A`, an open
normal subgroup `U ⊴ G` and `n ≥ 1`, if the continuous cohomology of `↥U`
vanishes in intermediate degrees, `Hⁱ_cont(↥U, res A) = 0` for `1 ≤ i ≤ n-1`,
then the continuous inflation `continuousInf A n U : Hⁿ_cont(G ⧸ U, A^U) ⟶
Hⁿ_cont(G, A)` is a monomorphism.

This is exactness at the inflation term of the continuous inflation–restriction
sequence.  It is the public API `mono_continuousInf` (task
`triviality-2-3-1-1-1`): the statement was previously forward-referenced as a
`sorry` in `ContinuousInflationRestriction.lean`, but its proof needs the
exact-sequence machinery built in this file, so it is declared and proved here.

The hypothesis `hA : IsDiscrete A` is present: the blueprint's inflation–restriction
(`foundations:inf-res`) is stated for a *discrete* `G`-module `A`, and the entire
colimit machinery consumed by the proof (`continuousInfResShortComplex`, its
colimit identification `layerInfResDiagramColimIso`) is only defined under
`IsDiscrete A`.  This is a faithfulness correction, not an added hypothesis: the
no-`hA` signature over-claimed monomorphy for arbitrary — possibly non-discrete —
`A`, for which the finite-layer colimit description of `Hⁿ_cont` does not hold.
`mono_continuousInf` carries the same `hA` for the same reason.

Proof (route from `triviality-2-3-1-1-1-3-1-1-3`): reflect through the faithful
forgetful functor `forgetTopModuleCat` (`mono_of_mono_map`), reducing to
`Mono ((forgetTopModuleCat k).map (continuousInf (discreteModel A) n (U : Subgroup G)))`, which is
the colimit
transport `mono_forget_continuousInf_infRes` (per-layer inflation monos via
`TateCohomology.infResComplexHigher_mono`, AB5 filtered-colimit preservation of
monos, transported across `layerInfResDiagramColimIso`). -/
-- blueprint.tex foundations:inf-res (inflation injective in degree n, continuous form)
theorem mono_continuousInf (hn : 1 ≤ n) (hA : IsDiscrete A)
    (hvanish : ∀ i : ℕ, 1 ≤ i → i < n →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :
    Mono (continuousInf (discreteModel A) n (U : Subgroup G)) := by
  -- Reflect monomorphy through the faithful forgetful functor `forgetTopModuleCat`.
  apply (forgetTopModuleCat k).mono_of_mono_map (f := continuousInf (discreteModel A) n (U :
      Subgroup G))
  -- The forgotten inflation is mono by the colimit transport `mono_forget_continuousInf_infRes`.
  exact mono_forget_continuousInf_infRes A n U hn hA hvanish


end ContinuousCohomology
