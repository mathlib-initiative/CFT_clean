/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResContShiftLayerSES

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResContShiftLayerDelta

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInducedLayerAcyclic

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeCompat


/-!
# The contShiftUp-side layer connecting δ natural isomorphism

For an open normal subgroup `U ⊴ G` of a profinite group `G`, a discrete
`G`-module `A`, and a degree `0 < n`, this module assembles the **contShiftUp-side
layer connecting natural isomorphism** over the layer index category
`LayerInfResIndexCat U`

  `layerInfResMid (contShiftUp A) n U  ≅  layerInfResMid A (n+1) U`

i.e. `(V ↦ Hⁿ(G ⧸ V, (contShiftUp A)^V))  ≅  (V ↦ Hⁿ⁺¹(G ⧸ V, A^V))`, whose
component at each layer `V ≤ U` is the connecting map `δ` of the layer-`V`
invariants short exact sequence

  `0 → A^V → (contInd A)^V → (contShiftUp A)^V → 0`

(`contShiftUpInvariants_shortExact`, `-4-1`).  This is an isomorphism for
`0 < n` because the middle term `(contInd A)^V` is finite coinduced over
`G ⧸ V`, hence acyclic in every positive degree
(`isZero_groupCohomology_of_isInduced` / `isInduced_fixedRep_contInd`, `-4-2`),
so `groupCohomology.isIso_δ_of_isZero` applies.

Naturality in `V` is `TateCohomology.map_comm_δ` fed the layer projection group
hom `G ⧸ V' →* G ⧸ V` (`QuotientGroup.map`), the two per-layer short-exact
instances (`contShiftUpInvariants_shortExact`), and the three
coefficient-inclusion squares (`fixedIncl` of the SES maps), exactly as the
finite `layerInfResSESaδ` (`ContinuousInfResDimShiftSES.lean`) uses it.  The
transition maps produced this way are precisely `layerInfResMid`'s inflation maps
(`inflationMap = groupCohomology.map (QuotientGroup.map ..) (fixedIncl ..)`), so
no identifying iso is needed.

This is **step 2** (task `-4-3-2-2`) of the δ-naturality half `-4-3-2` of the
parent `triviality-2-3-1-1-1-3-1-1-1-3-1-1-2-1-4-3`.

## Main definitions

* `contShiftUpLayerδNatTrans A n U hA h1` — the layer connecting natural
  transformation (all `n`).
* `contShiftUpLayerδNatIso A n U hn hA h1` — the layer connecting natural
  isomorphism (`0 < n`).

-- blueprint.tex foundations:les / foundations:dim-shift (contShiftUp-side layer δ NatIso)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ContinuousCohomology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## Whole-group acyclicity of the layer middle term -/

omit [TopologicalSpace k] [DiscreteTopology k] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Whole-group positive-degree acyclicity of the layer middle term.**  For an
open normal `V ⊴ G` and a discrete `A`, the layer middle term `(contInd A)^V` is
finite coinduced over `G ⧸ V` (`isInduced_fixedRep_contInd`), hence has vanishing
cohomology in every positive degree.  This is the whole-quotient (`H = ⊤`) form
of `isZero_groupCohomology_res_fixedRep_contInd`, feeding
`groupCohomology.isIso_δ_of_isZero` at both degrees `n` and `n+1`. -/
-- blueprint.tex foundations:ind-acyclic — whole-group acyclicity of `(contInd A)^V`
theorem isZero_groupCohomology_fixedRep_contInd_pos {A : Rep.{u, u, u} k G} (hA : IsDiscrete A)
    (V : Subgroup G) [V.Normal] (hVopen : IsOpen (V : Set G)) {m : ℕ} (hm : 0 < m) :
    IsZero (groupCohomology (Rep.quotientToInvariants (contInd A) V) m) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact TateCohomology.isZero_groupCohomology_of_isInduced
    (isInduced_fixedRep_contInd hA V hVopen) p

/-! ## The per-layer coefficient-inclusion square -/

omit [TopologicalSpace k] [DiscreteTopology k] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **The coefficient-inclusion square feeding `map_comm_δ`.**  For a `G`-map
`ψ : B ⟶ C` and open normal `V' ≤ V`, the layer-`V` invariants of `ψ`, restricted
along the layer projection `G ⧸ V' →* G ⧸ V`, commute with the coefficient
inclusions `fixedIncl` (`B^V ↪ B^{V'}`).  On underlying vectors both routes send a
`V`-invariant `⟨x, hx⟩` to `⟨ψ.hom x, _⟩`.  Instantiated at `ψ` the two SES maps
this is the `map_comm_δ` compatibility square `h₁₂ / h₂₃` at whole-quotient
level. -/
-- blueprint.tex foundations:les — coefficient-inclusion square (map_comm_δ compat)
theorem fixedIncl_comm {B C : Rep.{u, u, u} k G} (ψ : B ⟶ C)
    {V' V : Subgroup G} [V.Normal] [V'.Normal] (h : V' ≤ V) :
    (Rep.resFunctor (QuotientGroup.map V' V (MonoidHom.id G) (by simpa using h))).map
          ((Rep.quotientToInvariantsFunctor (k := k) V).map ψ)
        ≫ fixedIncl (A := C) h
      = fixedIncl (A := B) h ≫ (Rep.quotientToInvariantsFunctor (k := k) V').map ψ := by
  apply Rep.hom_ext
  ext w
  rfl

/-! ## The layer connecting natural transformation and isomorphism -/

variable (A : Rep.{u, u, u} k G) (n : ℕ) (U : OpenNormalSubgroup G)

/-- **The contShiftUp-side layer connecting natural transformation**
`layerInfResMid (contShiftUp A) n U ⟶ layerInfResMid A (n+1) U` over
`LayerInfResIndexCat U`.  Its component at a layer `V ≤ U` is the connecting map
`δ` of the layer-`V` invariants SES `0 → A^V → (contInd A)^V → (contShiftUp A)^V →
0` (`contShiftUpInvariants_shortExact`, `-4-1`), which is *definitionally* a map
`groupCohomology (Rep.quotientToInvariants (contShiftUp A) V) n ⟶
groupCohomology (Rep.quotientToInvariants A V)
(n+1)`, i.e. `(layerInfResMid (contShiftUp A) n U).obj V ⟶ (layerInfResMid A (n+1)
U).obj V`.  Naturality is `TateCohomology.map_comm_δ` along the layer projection
`G ⧸ V' →* G ⧸ V` and the coefficient-inclusion squares `fixedIncl_comm`;
`layerInfResMid`'s transition maps are exactly `inflationMap = groupCohomology.map
(QuotientGroup.map ..) (fixedIncl ..)`.  The layer closedness `hVc` is derived
from openness (an open subgroup is closed); `h1` (layer `H¹_cont(V, res A) = 0`)
is threaded per layer exactly as `contShiftUpInvariants_shortExact` threads it. -/
-- blueprint.tex foundations:les / foundations:dim-shift — layer connecting δ NatTrans
@[implicit_reducible]
noncomputable def contShiftUpLayerδNatTrans (hA : IsDiscrete A)
    (h1 : ∀ V : LayerInfResIndexCat U,
      IsZero (continuousCohomology 1
        (discreteModel (Rep.res.{u} (V.obj.unop : Subgroup G).subtype A)))) :
    layerInfResMid (contShiftUp.{u, u} A) n U ⟶ layerInfResMid A (n + 1) U where
  app V :=
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    groupCohomology.δ (contShiftUpInvariants_shortExact A (V.obj.unop : Subgroup G)
      V.obj.unop.toOpenSubgroup.isClosed hA (h1 V)) n (n + 1) rfl
  naturality {V V'} φ := by
    have h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G) :=
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map φ).unop) hx
    have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
    change inflationMap (A := contShiftUp.{u, u} A) h n
          ≫ groupCohomology.δ (contShiftUpInvariants_shortExact A (V'.obj.unop : Subgroup G)
              V'.obj.unop.toOpenSubgroup.isClosed hA (h1 V')) n (n + 1) rfl
        = groupCohomology.δ (contShiftUpInvariants_shortExact A (V.obj.unop : Subgroup G)
              V.obj.unop.toOpenSubgroup.isClosed hA (h1 V)) n (n + 1) rfl
          ≫ inflationMap (A := A) h (n + 1)
    exact TateCohomology.map_comm_δ
      (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
        (MonoidHom.id G) (by simpa using h))
      (contShiftUpInvariants_shortExact A (V.obj.unop : Subgroup G)
        V.obj.unop.toOpenSubgroup.isClosed hA (h1 V))
      (contShiftUpInvariants_shortExact A (V'.obj.unop : Subgroup G)
        V'.obj.unop.toOpenSubgroup.isClosed hA (h1 V'))
      (fixedIncl (A := A) h) (fixedIncl (A := contInd A) h)
      (fixedIncl (A := contShiftUp A) h)
      (fixedIncl_comm (contShiftUpShortComplex.{u, u} A).f h)
      (fixedIncl_comm (contShiftUpShortComplex.{u, u} A).g h) n (n + 1) rfl

/-- The component of `contShiftUpLayerδNatTrans` at a layer `V` is the connecting
map `δ` of the layer-`V` invariants SES.  Holds by `rfl`. -/
-- blueprint.tex foundations:les — component of the layer connecting δ
@[simp]
theorem contShiftUpLayerδNatTrans_app (hA : IsDiscrete A)
    (h1 : ∀ V : LayerInfResIndexCat U,
      IsZero (continuousCohomology 1
        (discreteModel (Rep.res.{u} (V.obj.unop : Subgroup G).subtype A))))
    (V : LayerInfResIndexCat U) :
    (contShiftUpLayerδNatTrans A n U hA h1).app V
      = haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
        groupCohomology.δ (contShiftUpInvariants_shortExact A (V.obj.unop : Subgroup G)
          V.obj.unop.toOpenSubgroup.isClosed hA (h1 V)) n (n + 1) rfl :=
  rfl

/-- **The contShiftUp-side layer connecting natural isomorphism** (deliverable
step 2, task `-4-3-2-2`).  For `0 < n`, the layer connecting natural
transformation `contShiftUpLayerδNatTrans` is a natural *isomorphism*

  `layerInfResMid (contShiftUp A) n U ≅ layerInfResMid A (n+1) U`,

because each component `δ` is an isomorphism: the middle term `(contInd A)^V` of
the layer invariants SES is finite coinduced over `G ⧸ V`, hence acyclic in the
positive degrees `n` and `n+1`
(`isZero_groupCohomology_fixedRep_contInd_pos`), so
`groupCohomology.isIso_δ_of_isZero` gives `IsIso (δ.app V)`;
`NatIso.isIso_of_isIso_app` + `asIso` then assemble the iso.  No new hypotheses
on `A`; `h1` (layer `H¹_cont(V, res A) = 0`) threaded exactly as
`contShiftUpInvariants_shortExact` threads it. -/
-- blueprint.tex foundations:les / foundations:dim-shift — layer connecting δ NatIso
@[implicit_reducible]
noncomputable def contShiftUpLayerδNatIso (hn : 0 < n) (hA : IsDiscrete A)
    (h1 : ∀ V : LayerInfResIndexCat U,
      IsZero (continuousCohomology 1
        (discreteModel (Rep.res.{u} (V.obj.unop : Subgroup G).subtype A)))) :
    layerInfResMid (contShiftUp.{u, u} A) n U ≅ layerInfResMid A (n + 1) U := by
  haveI : ∀ V, CategoryTheory.IsIso ((contShiftUpLayerδNatTrans A n U hA h1).app V) := by
    intro V
    have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    rw [contShiftUpLayerδNatTrans_app]
    exact groupCohomology.isIso_δ_of_isZero
      (contShiftUpInvariants_shortExact A (V.obj.unop : Subgroup G)
        V.obj.unop.toOpenSubgroup.isClosed hA (h1 V)) n
      (isZero_groupCohomology_fixedRep_contInd_pos hA (V.obj.unop : Subgroup G)
        V.obj.unop.toOpenSubgroup.isOpen' hn)
      (isZero_groupCohomology_fixedRep_contInd_pos hA (V.obj.unop : Subgroup G)
        V.obj.unop.toOpenSubgroup.isOpen' (Nat.succ_pos n))
  haveI : CategoryTheory.IsIso (contShiftUpLayerδNatTrans A n U hA h1) :=
    CategoryTheory.NatIso.isIso_of_isIso_app _
  exact CategoryTheory.asIso (contShiftUpLayerδNatTrans A n U hA h1)

end ContinuousCohomology
