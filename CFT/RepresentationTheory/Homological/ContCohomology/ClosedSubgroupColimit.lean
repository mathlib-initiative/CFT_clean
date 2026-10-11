/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HSideColimitModule

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportColimitIso


/-!
# Part 7: the closed-subgroup finite-layer colimit description

This module assembles the **binding deliverable** of the closed-subgroup
finite-layer colimit description (`triviality:sylow` clause (2), citing
`prop:colim-finite`): for a **closed** subgroup `H ⊆ G` of a profinite group and
a **discrete** `G`-module `A`, the continuous cohomology `Hⁿ_cont(H, res A)` is
the filtered colimit over the open normal subgroups `U ⊴ G` of the `HU/U`-side
finite layers `Hⁿ_cont(HU/U, A^U)`.

## Inputs

* `isColimit_forget_whisker_hSideLayerSystem` (`HSideColimitModule.lean`,
  `triviality-2-3-2-2-4-1`): the codomain-side (`H/(H∩U)`-side) system
  `hSideLayerSystem A H hHc n` is a colimit in `ModuleCat k` with apex
  `(forgetTopModuleCat k).obj (Hⁿ_cont(H, res A))`.
* `layerTransport_colimMap_isIso` (`LayerTransportColimitIso.lean`,
  `triviality-2-3-2-2-4-2`): the morphism of the two `U`-indexed direct systems
  `layerTransportNatTrans A H hHc n : uSideLayerSystem A H n ⟶ hSideLayerSystem A H hHc n`
  induces an isomorphism after passing to the filtered colimit over `U`.

## Faithfulness — NOT a term-wise iso

The two systems are **not** term-wise isomorphic (`A^U ↪ (res A)^{H∩U}` is strict
in general); the identification is genuinely a colimit-level statement.  We take
the standard colimit of the domain-side (`HU/U`-side) system `uSideLayerSystem`,
transport its apex across the colimit-iso of `layerTransportNatTrans` and then
across the H-side colimit, to land the colimit apex on `Hⁿ_cont(H, res A)`.

## Main results

* `ContinuousCohomology.uSideLayerColimitIso` — the apex iso
  `colim_U Hⁿ_cont(HU/U, A^U) ≅ Hⁿ_cont(H, res A)` (in `ModuleCat k`).
* `ContinuousCohomology.uSideLayerCocone` — the cocone on `uSideLayerSystem`
  with apex `Hⁿ_cont(H, res A)`.
* `ContinuousCohomology.isColimit_uSideLayerCocone` — the closed-subgroup
  colimit theorem, as a `Nonempty (IsColimit …)` (mirroring
  `isColimit_finiteLayerCocone`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep

namespace ContinuousCohomology

universe u

section Assembly

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G)

/-- **Apex iso of the closed-subgroup finite-layer colimit** (`triviality:sylow`
clause (2), citing `prop:colim-finite`).

For a **closed** subgroup `H ⊆ G` of a profinite group and a **discrete**
`G`-module `A`, the filtered colimit of the domain-side (`HU/U`-side) system
`uSideLayerSystem A H n` (`U ↦ Hⁿ_cont(HU/U, A^U)`) is isomorphic in `ModuleCat k`
to `Hⁿ_cont(H, res A)`:

`colim_U Hⁿ_cont(HU/U, A^U) ≅ (forgetTopModuleCat k).obj (Hⁿ_cont(H, res A))`.

It is the composite of the colimit-iso of the transport morphism
`layerTransportNatTrans` (`layerTransport_colimMap_isIso`, `triviality-2-3-2-2-4-2`)
with the identification of the codomain-side colimit apex
(`isColimit_forget_whisker_hSideLayerSystem`, `triviality-2-3-2-2-4-1`). -/
-- blueprint.tex triviality:sylow (2) (apex iso of the closed-subgroup layer colimit)
@[implicit_reducible]
noncomputable def uSideLayerColimitIso (hA : IsDiscrete A)
    (hHc : IsClosed (H : Set G)) (n : ℕ) :
    colimit (uSideLayerSystem A H n) ≅
      (forgetTopModuleCat k).obj
        (continuousCohomology n (discreteModel (Rep.res H.subtype A))) :=
  haveI : IsIso (colimMap (layerTransportNatTrans A H hHc n)) :=
    layerTransport_colimMap_isIso A H hA hHc n
  asIso (colimMap (layerTransportNatTrans A H hHc n)) ≪≫
    (colimit.isColimit (hSideLayerSystem A H hHc n)).coconePointUniqueUpToIso
      (isColimit_forget_whisker_hSideLayerSystem A H hHc hA n).some

/-- **The closed-subgroup finite-layer colimit cocone** on the domain-side
(`HU/U`-side) system `uSideLayerSystem A H n`, with apex `Hⁿ_cont(H, res A)`
(through `forgetTopModuleCat`).  It is the standard colimit cocone of
`uSideLayerSystem` re-based along `uSideLayerColimitIso`. -/
-- blueprint.tex triviality:sylow (2) (colimit cocone with apex Hⁿ_cont(H, res A))
@[implicit_reducible]
noncomputable def uSideLayerCocone (hA : IsDiscrete A)
    (hHc : IsClosed (H : Set G)) (n : ℕ) : Cocone (uSideLayerSystem A H n) :=
  (colimit.cocone (uSideLayerSystem A H n)).extend (uSideLayerColimitIso A H hA hHc n).hom

@[simp]
theorem uSideLayerCocone_pt (hA : IsDiscrete A) (hHc : IsClosed (H : Set G)) (n : ℕ) :
    (uSideLayerCocone A H hA hHc n).pt =
      (forgetTopModuleCat k).obj
        (continuousCohomology n (discreteModel (Rep.res H.subtype A))) := rfl

/-- **Cocone-leg compatibility of `uSideLayerColimitIso` with the standard colimit.**

Because `uSideLayerCocone` is the standard colimit cocone of `uSideLayerSystem`
re-based along `uSideLayerColimitIso` (`(colimit.cocone _).extend …hom`), each of
its legs is exactly the corresponding standard coprojection post-composed with the
apex iso.  This is the per-layer bridge lemma that lets the continuous-restriction
apex computation rewrite `uSideLayerColimitIso.hom ∘ colimit.ι` as a single
`uSideLayerCocone` leg. -/
-- blueprint.tex triviality:sylow (2) (cocone-leg description of the apex iso)
@[simp]
theorem uSideLayerCocone_ι_app (hA : IsDiscrete A) (hHc : IsClosed (H : Set G)) (n : ℕ)
    (W : (OpenNormalSubgroup G)ᵒᵖ) :
    (uSideLayerCocone A H hA hHc n).ι.app W =
      colimit.ι (uSideLayerSystem A H n) W ≫ (uSideLayerColimitIso A H hA hHc n).hom := by
  simp only [uSideLayerCocone, Cocone.extend_ι, NatTrans.comp_app, Functor.const_map_app]
  rfl

/-- Composition form of `uSideLayerCocone_ι_app`: the standard coprojection
`colimit.ι` followed by the apex iso `uSideLayerColimitIso.hom` is the corresponding
cocone leg of `uSideLayerCocone`. -/
-- blueprint.tex triviality:sylow (2) (cocone-leg description of the apex iso)
theorem colimit_ι_comp_uSideLayerColimitIso_hom
    (hA : IsDiscrete A) (hHc : IsClosed (H : Set G)) (n : ℕ)
    (W : (OpenNormalSubgroup G)ᵒᵖ) :
    colimit.ι (uSideLayerSystem A H n) W ≫ (uSideLayerColimitIso A H hA hHc n).hom =
      (uSideLayerCocone A H hA hHc n).ι.app W :=
  (uSideLayerCocone_ι_app A H hA hHc n W).symm

/-- Element form of `colimit_ι_comp_uSideLayerColimitIso_hom`: the apex iso sends the
standard coprojection of a layer class `z` to the `uSideLayerCocone` leg at `z`. -/
-- blueprint.tex triviality:sylow (2) (cocone-leg description of the apex iso)
theorem uSideLayerColimitIso_hom_colimit_ι
    (hA : IsDiscrete A) (hHc : IsClosed (H : Set G)) (n : ℕ)
    (W : (OpenNormalSubgroup G)ᵒᵖ)
    (z : (uSideLayerSystem A H n).obj W) :
    (uSideLayerColimitIso A H hA hHc n).hom (colimit.ι (uSideLayerSystem A H n) W z) =
      (uSideLayerCocone A H hA hHc n).ι.app W z := by
  rw [uSideLayerCocone_ι_app]; rfl

/-- Inverse (element) form: the apex iso's inverse sends a `uSideLayerCocone` leg back
to the standard coprojection of the same layer class.  This is the shape used to
decompose a continuous restriction as a single cocone leg. -/
-- blueprint.tex triviality:sylow (2) (cocone-leg description of the apex iso, inverse)
theorem uSideLayerColimitIso_inv_uSideLayerCocone_ι_app
    (hA : IsDiscrete A) (hHc : IsClosed (H : Set G)) (n : ℕ)
    (W : (OpenNormalSubgroup G)ᵒᵖ)
    (z : (uSideLayerSystem A H n).obj W) :
    (uSideLayerColimitIso A H hA hHc n).inv
        ((uSideLayerCocone A H hA hHc n).ι.app W z) =
      colimit.ι (uSideLayerSystem A H n) W z := by
  rw [← uSideLayerColimitIso_hom_colimit_ι A H hA hHc n W z,
    ← CategoryTheory.comp_apply, (uSideLayerColimitIso A H hA hHc n).hom_inv_id,
    CategoryTheory.id_apply]

/-- **Cocone-leg-through-transport identity** (`triviality:sylow` (2)).

The `uSideLayerCocone` leg at `W` factors, at the morphism level, as the
`layerTransportNatTrans` component at `W` followed by the forgotten canonical
inflation `forget.map (continuousInf (res A) n (H∩W))` — i.e. the domain-side
cocone leg equals the codomain-side (`hSide`) leg composed after the transport
map.  Pure categorical bookkeeping: unfold `uSideLayerColimitIso.hom` as
`colimMap(layerTransport) ≫ (coconePointUniqueUpToIso …).hom`, then apply
`ι_colimMap` and `colimit.comp_coconePointUniqueUpToIso_hom`; the resulting
`hSide` colimit cocone (the forgotten whiskered `finiteLayerCocone`) has leg
`forget.map (continuousInf …)` by `rfl`. -/
-- blueprint.tex triviality:sylow (2) (uSide cocone leg = hSide leg ∘ layerTransport)
theorem uSideLayerCocone_ι_app_eq_forget_continuousInf
    (hA : IsDiscrete A) (hHc : IsClosed (H : Set G)) (n : ℕ)
    (W : (OpenNormalSubgroup G)ᵒᵖ) :
    (uSideLayerCocone A H hA hHc n).ι.app W =
      (layerTransportNatTrans A H hHc n).app W ≫
        (forgetTopModuleCat k).map
          (continuousInf (discreteModel (Rep.res H.subtype A)) n (restrictionONS H W.unop)) := by
  rw [uSideLayerCocone_ι_app]
  simp only [uSideLayerColimitIso, Iso.trans_hom, asIso_hom]
  rw [← Category.assoc, ι_colimMap, Category.assoc]
  congr 1
  exact IsColimit.comp_coconePointUniqueUpToIso_hom _ _ W

/-- Element form of `uSideLayerCocone_ι_app_eq_forget_continuousInf`: the uSide
cocone leg sends a layer class `z` to the forgotten canonical inflation applied
to its `layerTransport` image. -/
-- blueprint.tex triviality:sylow (2) (element form of the cocone-leg identity)
theorem uSideLayerCocone_ι_app_apply_eq_forget_continuousInf
    (hA : IsDiscrete A) (hHc : IsClosed (H : Set G)) (n : ℕ)
    (W : (OpenNormalSubgroup G)ᵒᵖ) (z : (uSideLayerSystem A H n).obj W) :
    (uSideLayerCocone A H hA hHc n).ι.app W z =
      (forgetTopModuleCat k).map
          (continuousInf (discreteModel (Rep.res H.subtype A)) n (restrictionONS H W.unop))
        ((layerTransportNatTrans A H hHc n).app W z) := by
  rw [uSideLayerCocone_ι_app_eq_forget_continuousInf A H hA hHc n W]
  rfl

/-- **Closed-subgroup finite-layer colimit theorem** (`triviality:sylow` clause
(2), citing `prop:colim-finite`).

For a **closed** subgroup `H ⊆ G` of a profinite group and a **discrete**
`G`-module `A`, the continuous cohomology `Hⁿ_cont(H, res A)` is the filtered
colimit over the open normal subgroups `U ⊴ G` of the `HU/U`-side finite layers
`Hⁿ_cont(HU/U, A^U)`:

`Hⁿ_cont(H, res A) = varinjlim_U Hⁿ_cont(HU/U, A^U)`,

delivered as a `Nonempty (IsColimit …)` on the `uSideLayerCocone` with apex
`Hⁿ_cont(H, res A)` (mirroring `isColimit_finiteLayerCocone`).  Only hypotheses:
`IsDiscrete A` and `H` closed. -/
-- blueprint.tex triviality:sylow (2) / prop:colim-finite (closed-subgroup layer colimit)
theorem isColimit_uSideLayerCocone (hA : IsDiscrete A)
    (hHc : IsClosed (H : Set G)) (n : ℕ) :
    Nonempty (IsColimit (uSideLayerCocone A H hA hHc n)) :=
  ⟨(colimit.isColimit (uSideLayerSystem A H n)).ofIsoColimit
    (Cocone.ext (uSideLayerColimitIso A H hA hHc n) (fun _ => rfl))⟩

end Assembly

end ContinuousCohomology
