/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResContShiftFinalNatIso

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResDimShiftSES


/-!
# Colimit transport of the continuous-shift ↔ finite-shift layer natural iso

For an open normal subgroup `U ⊴ G` of a profinite group `G`, a discrete
`G`-module `A` and a degree `0 < n`, the grandparent task `-4-3` produced the
**layer natural isomorphism** over `LayerInfResIndexCat U`

  `contShiftUpFiniteShiftLayerNatIso`
    : `layerInfResMid (contShiftUp A) n U  ≅  layerInfResShiftMid A n U`

(`ContinuousInfResContShiftFinalNatIso.lean`), i.e.
`(V ↦ Hⁿ(G ⧸ V, (contShiftUp A)^V))  ≅  (V ↦ Hⁿ(G ⧸ V, shiftUp (A^V)))`.

This module is the **deliverable-2 packaging** (task `-4-4`): push that natural
isomorphism through the filtered colimit
`colim : (LayerInfResIndexCat U ⥤ ModuleCat.{u} k) ⥤ ModuleCat.{u} k`, obtaining
the colimit-level isomorphism

  `contShiftUpFiniteShiftMidColimIso`
    : `colim (layerInfResMid (contShiftUp A) n U) ≅ colim (layerInfResShiftMid A n U)`,

and the resulting `IsZero`-transport across the identification.  Because `colim`
preserves isomorphisms (`colim.mapIso`) and `IsZero` is an isomorphism-invariant
(`Iso.isZero_iff`), no re-proof of any vanishing is needed once the two layer
cohomology functors are identified — exactly the mechanism the shift-step
assembly (`layerInfResDiagram_homology_colim_isZero_shift_step`, task `-2-1`)
uses to move the continuous-shift middle cohomology colimit onto the finite-shift
middle cohomology colimit consumed by the SES-`(a)`/`(b)` reduction.

## Main definitions

* `contShiftUpFiniteShiftMidColimIso` — the colimit of
  `contShiftUpFiniteShiftLayerNatIso`.
* `contShiftUpFiniteShiftMidColim_isZero_iff` — `IsZero` of the two colimits are
  equivalent.
* `contShiftUpFiniteShiftMidColim_isZero` /
  `contShiftUpFiniteShiftMidColim_isZero_symm` — the two directional transports.

-- blueprint.tex foundations:les / foundations:dim-shift / foundations:inf-res (Prop. 1.29)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ContinuousCohomology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep.{u, u, u} k G) (n : ℕ) (U : OpenNormalSubgroup G)

/-- **Colimit of the continuous-shift ↔ finite-shift layer natural iso**
(task `-4-4`, deliverable-2 packaging).  Applying the filtered colimit functor
`colim` over `LayerInfResIndexCat U` to the layer natural isomorphism
`contShiftUpFiniteShiftLayerNatIso` (task `-4-3`) yields the colimit-level
isomorphism

  `colim (V ↦ Hⁿ(G ⧸ V, (contShiftUp A)^V))  ≅  colim (V ↦ Hⁿ(G ⧸ V, shiftUp (A^V)))`.

Built with `colim.mapIso`; no new hypotheses on `A`, `h1` threaded exactly as
`contShiftUpFiniteShiftLayerNatIso` threads it. -/
-- blueprint.tex foundations:dim-shift — colimit of the layer matching NatIso
noncomputable def contShiftUpFiniteShiftMidColimIso (hn : 0 < n) (hA : IsDiscrete A)
    (h1 : ∀ V : LayerInfResIndexCat U,
      IsZero (continuousCohomology 1
        (discreteModel (Rep.res.{u} (V.obj.unop : Subgroup G).subtype A)))) :
    (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
        (layerInfResMid (contShiftUp.{u, u} A) n U)
      ≅ (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
        (layerInfResShiftMid A n U) :=
  (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).mapIso
    (contShiftUpFiniteShiftLayerNatIso A n U hn hA h1)

/-- **`IsZero` transport across the layer matching iso (both directions).**
Because the two layer cohomology functors are naturally isomorphic
(`contShiftUpFiniteShiftLayerNatIso`) and `colim` preserves isomorphisms, the
colimit of the continuous-shift middle cohomology is a zero object iff the
colimit of the finite-shift middle cohomology is. -/
-- blueprint.tex foundations:dim-shift — colimit vanishing is transported across the NatIso
theorem contShiftUpFiniteShiftMidColim_isZero_iff (hn : 0 < n) (hA : IsDiscrete A)
    (h1 : ∀ V : LayerInfResIndexCat U,
      IsZero (continuousCohomology 1
        (discreteModel (Rep.res.{u} (V.obj.unop : Subgroup G).subtype A)))) :
    IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
        (layerInfResMid (contShiftUp.{u, u} A) n U))
      ↔ IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
        (layerInfResShiftMid A n U)) :=
  (contShiftUpFiniteShiftMidColimIso A n U hn hA h1).isZero_iff

/-- **Forward `IsZero` transport (continuous-shift ⟹ finite-shift).**  From the
vanishing of the continuous-shift middle cohomology colimit, obtain the vanishing
of the finite-shift middle cohomology colimit the SES-`(a)`/`(b)` assembly
(`-2-1`) consumes. -/
-- blueprint.tex foundations:dim-shift
theorem contShiftUpFiniteShiftMidColim_isZero (hn : 0 < n) (hA : IsDiscrete A)
    (h1 : ∀ V : LayerInfResIndexCat U,
      IsZero (continuousCohomology 1
        (discreteModel (Rep.res.{u} (V.obj.unop : Subgroup G).subtype A))))
    (hz : IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
      (layerInfResMid (contShiftUp.{u, u} A) n U))) :
    IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
      (layerInfResShiftMid A n U)) :=
  (contShiftUpFiniteShiftMidColim_isZero_iff A n U hn hA h1).mp hz

/-- **Reverse `IsZero` transport (finite-shift ⟹ continuous-shift).** -/
-- blueprint.tex foundations:dim-shift
theorem contShiftUpFiniteShiftMidColim_isZero_symm (hn : 0 < n) (hA : IsDiscrete A)
    (h1 : ∀ V : LayerInfResIndexCat U,
      IsZero (continuousCohomology 1
        (discreteModel (Rep.res.{u} (V.obj.unop : Subgroup G).subtype A))))
    (hz : IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
      (layerInfResShiftMid A n U))) :
    IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
      (layerInfResMid (contShiftUp.{u, u} A) n U)) :=
  (contShiftUpFiniteShiftMidColim_isZero_iff A n U hn hA h1).mpr hz

/-! ## The middle-term degree bridge at the colimit

Composing the middle-term matching iso of this module with the **finite-shift
layer connecting natural isomorphism** `layerInfResShiftδNatIso`
(`ContinuousInfResShiftLayerDeltaNat.lean`, a `NatIso`
`layerInfResShiftMid A n U ≅ layerInfResMid A (n+1) U` for `0 < n`) yields the
degree bridge, at the colimit,

  `colim (V ↦ Hⁿ(G ⧸ V, (contShiftUp A)^V)) ≅ colim (V ↦ Hⁿ⁺¹(G ⧸ V, A^V))`,

identifying the degree-`n` middle cohomology colimit of the continuous shift with
the degree-`(n+1)` middle cohomology colimit of `A` — the middle-term ingredient
the shift-step assembly (`-2-1`) uses to line the induction hypothesis at
`contShiftUp A` up with the degree-`(m+1)` layer diagram of `A`. -/

/-- **Middle-term degree bridge at the colimit** (task `-4-4`).  For `0 < n`,
`colim (layerInfResMid (contShiftUp A) n U) ≅ colim (layerInfResMid A (n+1) U)`,
obtained by composing `contShiftUpFiniteShiftMidColimIso` (contShiftUp-`n` ≅
finite-shift-`n`) with `colim.mapIso (layerInfResShiftδNatIso A n U hn)`
(finite-shift-`n` ≅ `A`-`(n+1)`).  All three isos are middle-term/coefficient
level; no homology-diagram data is used, and no new hypotheses on `A`. -/
-- blueprint.tex foundations:dim-shift — middle-term degree bridge (colimit form)
noncomputable def contShiftUpMidDegreeColimIso (hn : 0 < n) (hA : IsDiscrete A)
    (h1 : ∀ V : LayerInfResIndexCat U,
      IsZero (continuousCohomology 1
        (discreteModel (Rep.res.{u} (V.obj.unop : Subgroup G).subtype A)))) :
    (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
        (layerInfResMid (contShiftUp.{u, u} A) n U)
      ≅ (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
        (layerInfResMid A (n + 1) U) :=
  contShiftUpFiniteShiftMidColimIso A n U hn hA h1 ≪≫
    (colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).mapIso
      (layerInfResShiftδNatIso A n U hn)

/-- **`IsZero` transport across the degree bridge (both directions).** -/
-- blueprint.tex foundations:dim-shift — degree-bridge colimit vanishing transport
theorem contShiftUpMidDegreeColim_isZero_iff (hn : 0 < n) (hA : IsDiscrete A)
    (h1 : ∀ V : LayerInfResIndexCat U,
      IsZero (continuousCohomology 1
        (discreteModel (Rep.res.{u} (V.obj.unop : Subgroup G).subtype A)))) :
    IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
        (layerInfResMid (contShiftUp.{u, u} A) n U))
      ↔ IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
        (layerInfResMid A (n + 1) U)) :=
  (contShiftUpMidDegreeColimIso A n U hn hA h1).isZero_iff

/-- **Forward degree-bridge `IsZero` transport** (contShiftUp-`n` ⟹ `A`-`(n+1)`). -/
-- blueprint.tex foundations:dim-shift
theorem contShiftUpMidDegreeColim_isZero (hn : 0 < n) (hA : IsDiscrete A)
    (h1 : ∀ V : LayerInfResIndexCat U,
      IsZero (continuousCohomology 1
        (discreteModel (Rep.res.{u} (V.obj.unop : Subgroup G).subtype A))))
    (hz : IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
      (layerInfResMid (contShiftUp.{u, u} A) n U))) :
    IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
      (layerInfResMid A (n + 1) U)) :=
  (contShiftUpMidDegreeColim_isZero_iff A n U hn hA h1).mp hz

/-- **Reverse degree-bridge `IsZero` transport** (`A`-`(n+1)` ⟹ contShiftUp-`n`). -/
-- blueprint.tex foundations:dim-shift
theorem contShiftUpMidDegreeColim_isZero_symm (hn : 0 < n) (hA : IsDiscrete A)
    (h1 : ∀ V : LayerInfResIndexCat U,
      IsZero (continuousCohomology 1
        (discreteModel (Rep.res.{u} (V.obj.unop : Subgroup G).subtype A))))
    (hz : IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
      (layerInfResMid A (n + 1) U))) :
    IsZero ((colim (J := LayerInfResIndexCat U) (C := ModuleCat.{u} k)).obj
      (layerInfResMid (contShiftUp.{u, u} A) n U)) :=
  (contShiftUpMidDegreeColim_isZero_iff A n U hn hA h1).mpr hz

end ContinuousCohomology
