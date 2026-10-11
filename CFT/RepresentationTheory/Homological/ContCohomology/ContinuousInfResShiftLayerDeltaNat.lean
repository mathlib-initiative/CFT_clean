/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResShiftLayerFunctor

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeCompat

public import CFT.RepresentationTheory.Homological.TateCohomology.DimensionShift


/-!
# The finite-shift layer connecting δ natural isomorphism

For an open normal subgroup `U ⊴ G` of a profinite group `G`, a discrete
`G`-module `A`, and a degree `0 < n`, this module assembles the **finite-shift
layer connecting natural isomorphism** over the layer index category
`LayerInfResIndexCat U`

  `(V ↦ Hⁿ(G ⧸ V, shiftUp (A^V)))  ≅  layerInfResMid A (n+1) U`

whose source is the step-1 finite-shift layer functor
`layerInfResShiftMid A n U` (`ContinuousInfResShiftLayerFunctor.lean`) and whose
target is `layerInfResMid A (n+1) U` (`V ↦ Hⁿ⁺¹(G ⧸ V, A^V)`,
`ContinuousInfResDiagram.lean`).  Its component at each layer `V ≤ U` is the
**whole-group finite dimension-shift connecting map** `δ` of the shift-up
defining short exact sequence of `A^V = Rep.quotientToInvariants A V` over `G ⧸ V`

  `0 → A^V → Ind_{G⧸V}(A^V) → shiftUp (A^V) → 0`

(`TateCohomology.shiftUpShortComplex_shortExact (Rep.quotientToInvariants A V)`), which is an
isomorphism for `0 < n` (`TateCohomology.shiftUp_δ_G_iso`).

This is the **already-natural finite side** (task `-4-3-2-3`, step 3 of the
δ-naturality half `-4-3-2`): the finite dimension-shift apparatus in
`ContinuousInfResDimShiftSES.lean` already proves the two change-of-group
compatibility squares of the shift-up short complex
(`layerInfResSESaX2Raw_shiftUpHom`, `layerInfResSESbX2RawFull_fac`), so
naturality in `V` is `TateCohomology.map_comm_δ` fed the whole-quotient
projection `G ⧸ V' →* G ⧸ V` (`QuotientGroup.map`) and the three shift-complex
coefficient morphisms (`fixedIncl` on `X₁ = A^V`, the coinduced coefficient
morphism `layerInfResShiftCoindCoeffIncl` on `X₂ = Ind_{G⧸V}(A^V)`, and
`layerInfResShiftCoeffIncl` on `X₃ = shiftUp (A^V)`).  The transition maps
produced this way are exactly the source functor's finite-shift inflations
`layerInfResShiftInflMap = groupCohomology.map (QuotientGroup.map ..)
(layerInfResShiftCoeffIncl ..)` and the target functor's inflations
`inflationMap = groupCohomology.map (QuotientGroup.map ..) (fixedIncl ..)`, so no
identifying iso is needed.

## Faithfulness

No new hypotheses on `A`.  The source object value is verbatim
`groupCohomology (shiftUp (Rep.quotientToInvariants A V)) n` (`layerInfResShiftMidObj_eq`) — the
object on the RHS of `contShiftUpFiniteLayerMatchIso` — and the target object is
definitionally `groupCohomology (Rep.quotientToInvariants A V) (n+1) = (layerInfResMid A (n+1)
U).obj V` (`layerInfResMid_obj`).  The δ-component is the honest whole-group
dimension-shift connecting map, never a weaker proxy.

## Main definitions

* `ContinuousCohomology.layerInfResShiftCoindCoeffIncl` — the whole-quotient
  coinduced coefficient morphism `φ₂ : res p (Ind_{G⧸V}(A^V)) ⟶ Ind_{G⧸V'}(A^{V'})`.
* `ContinuousCohomology.layerInfResShiftδNatTrans` — the finite-shift layer
  connecting natural transformation (all `n`).
* `ContinuousCohomology.layerInfResShiftδNatIso` — the finite-shift layer
  connecting natural isomorphism (`0 < n`).

-- blueprint.tex foundations:les / foundations:dim-shift (finite-shift layer δ NatIso)
-/

@[expose] public section

open CategoryTheory
open Rep
open TateCohomology (ind ind_ρ_apply shiftUp shiftUpHom shiftUpShortComplex
  shiftUpShortComplex_shortExact isZero_groupCohomology_ind_top map_comm_δ)

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]

/-! ## The whole-quotient coinduced coefficient morphism `φ₂` -/

/-- **The whole-quotient coinduced coefficient morphism `φ₂`** `Ind_{G⧸V}(A^V) ⟶
Ind_{G⧸V'}(A^{V'})` for `V' ≤ V` (normal), equivariant for the whole-quotient
projection `p = QuotientGroup.map V' V id : G ⧸ V' → G ⧸ V`: the raw coinduced
change-of-group map `layerInfResSESaX2Raw` as a `Rep`-morphism over `p`, its
equivariance the whole-quotient descent `layerInfResSESaX2Raw_equivariant`.  This
is the middle (`X₂`) coefficient map of the change-of-group morphism of the
shift-up defining short exact sequence `0 → A^V → Ind_{G⧸V}(A^V) → shiftUp(A^V) →
0` fed to `map_comm_δ`; it is the whole-quotient analog of the double-quotient
SES-(b) coinduced coefficient morphism `layerInfResSESbCoindCoeffIncl`, and sits
between the `X₁` map `fixedIncl` and the `X₃` map `layerInfResShiftCoeffIncl`. -/
-- blueprint.tex foundations:dim-shift; foundations:inf-res (Prop. 1.29) — coinduced coefficient φ₂
noncomputable def layerInfResShiftCoindCoeffIncl (A : Rep.{u} k G)
    {V' V : Subgroup G} [V.Normal] [V'.Normal] (h : V' ≤ V) :
    Rep.res (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))
        (ind (Rep.quotientToInvariants A V)) ⟶
      ind (Rep.quotientToInvariants A V') :=
  Rep.ofHom ⟨layerInfResSESaX2Raw A h,
    fun g => LinearMap.ext fun x => layerInfResSESaX2Raw_equivariant A h g x⟩

omit [TopologicalSpace G] in
@[simp]
theorem layerInfResShiftCoindCoeffIncl_hom_toLinearMap (A : Rep.{u} k G)
    {V' V : Subgroup G} [V.Normal] [V'.Normal] (h : V' ≤ V) :
    (layerInfResShiftCoindCoeffIncl A h).hom.toLinearMap = layerInfResSESaX2Raw A h :=
  rfl

/-! ## The finite-shift layer connecting natural transformation and isomorphism -/

variable (A : Rep.{u} k G) (n : ℕ) (U : OpenNormalSubgroup G)

/-- **The finite-shift layer connecting natural transformation**
`layerInfResShiftMid A n U ⟶ layerInfResMid A (n+1) U` over
`LayerInfResIndexCat U`.  Its component at a layer `V ≤ U` is the whole-group
dimension-shift connecting map `δ` of the shift-up defining SES
`0 → A^V → Ind_{G⧸V}(A^V) → shiftUp(A^V) → 0`
(`shiftUpShortComplex_shortExact (Rep.quotientToInvariants A V)`), a map
`groupCohomology (shiftUp (Rep.quotientToInvariants A V)) n ⟶
groupCohomology (Rep.quotientToInvariants A V) (n+1)`, i.e.
`(layerInfResShiftMid A n U).obj V ⟶ (layerInfResMid A (n+1) U).obj V`.
Naturality is `TateCohomology.map_comm_δ` along the whole-quotient projection
`G ⧸ V' →* G ⧸ V` and the three shift-complex coefficient morphisms; the two
change-of-group squares are the already-proved finite lemmas
`layerInfResSESaX2Raw_shiftUpHom` (constant-inclusion square) and
`layerInfResSESbX2RawFull_fac` (cokernel-descent square).  The source and target
transition maps are exactly `layerInfResShiftInflMap` and `inflationMap`, which
are `groupCohomology.map` of `layerInfResShiftCoeffIncl` and `fixedIncl`
respectively — so `map_comm_δ`'s output matches on the nose. -/
-- blueprint.tex foundations:les / foundations:dim-shift — finite-shift layer connecting δ NatTrans
@[implicit_reducible]
noncomputable def layerInfResShiftδNatTrans :
    layerInfResShiftMid A n U ⟶ layerInfResMid A (n + 1) U where
  app V :=
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    groupCohomology.δ
      (shiftUpShortComplex_shortExact (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)))
      n (n + 1) rfl
  naturality {V V'} φ := by
    have h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G) :=
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map φ).unop) hx
    have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
    change layerInfResShiftInflMap A h n
          ≫ groupCohomology.δ (shiftUpShortComplex_shortExact
              (Rep.quotientToInvariants A (V'.obj.unop : Subgroup G))) n (n + 1) rfl
        = groupCohomology.δ (shiftUpShortComplex_shortExact
              (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))) n (n + 1) rfl
          ≫ inflationMap (A := A) h (n + 1)
    exact map_comm_δ
      (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
        (MonoidHom.id G) (by simpa using h))
      (shiftUpShortComplex_shortExact (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)))
      (shiftUpShortComplex_shortExact (Rep.quotientToInvariants A (V'.obj.unop : Subgroup G)))
      (fixedIncl (A := A) h)
      (layerInfResShiftCoindCoeffIncl A h)
      (layerInfResShiftCoeffIncl A h)
      (by
        apply Rep.hom_ext
        ext x
        exact layerInfResSESaX2Raw_shiftUpHom A h x)
      (by
        apply Rep.hom_ext
        ext x
        exact layerInfResSESbX2RawFull_fac A h x)
      n (n + 1) rfl

/-- The component of `layerInfResShiftδNatTrans` at a layer `V` is the whole-group
dimension-shift connecting map `δ` of the shift-up defining SES of `A^V`.  Holds
by `rfl`. -/
-- blueprint.tex foundations:les — component of the finite-shift layer connecting δ
@[simp]
theorem layerInfResShiftδNatTrans_app (V : LayerInfResIndexCat U) :
    (layerInfResShiftδNatTrans A n U).app V
      = haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
        groupCohomology.δ (shiftUpShortComplex_shortExact
          (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))) n (n + 1) rfl :=
  rfl

/-- **The finite-shift layer connecting natural isomorphism** (deliverable step 3,
task `-4-3-2-3`).  For `0 < n`, the finite-shift layer connecting natural
transformation `layerInfResShiftδNatTrans` is a natural *isomorphism*

  `(V ↦ Hⁿ(G ⧸ V, shiftUp (A^V)))  ≅  layerInfResMid A (n+1) U`,

because each component `δ` is the whole-group dimension-shift connecting map of
the shift-up defining SES of `A^V`, an isomorphism for `0 < n`
(`TateCohomology.shiftUp_δ_G_iso`); `NatIso.isIso_of_isIso_app` + `asIso` then
assemble the iso.  No new hypotheses on `A`. -/
-- blueprint.tex foundations:les / foundations:dim-shift — finite-shift layer connecting δ NatIso
@[implicit_reducible]
noncomputable def layerInfResShiftδNatIso (hn : 0 < n) :
    layerInfResShiftMid A n U ≅ layerInfResMid A (n + 1) U := by
  haveI : ∀ V, CategoryTheory.IsIso ((layerInfResShiftδNatTrans A n U).app V) := by
    intro V
    have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    rw [layerInfResShiftδNatTrans_app]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact groupCohomology.isIso_δ_of_isZero (shiftUpShortComplex_shortExact _) (m + 1)
      (isZero_groupCohomology_ind_top _ m) (isZero_groupCohomology_ind_top _ (m + 1))
  haveI : CategoryTheory.IsIso (layerInfResShiftδNatTrans A n U) :=
    CategoryTheory.NatIso.isIso_of_isIso_app _
  exact CategoryTheory.asIso (layerInfResShiftδNatTrans A n U)

end ContinuousCohomology
