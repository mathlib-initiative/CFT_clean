/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportNaturality

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportCochainId

public import CFT.RepresentationTheory.Homological.ContCohomology.CoeffColimitIso

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyCochainColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportColimHomologyU

public import CFT.RepresentationTheory.Homological.ContCohomology.WhiskerEvalColim

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportHSideOrdinaryColim

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerTransportTermHomologyIdentify


/-!
# Part 7: Route-A identification of the layer-transport colimit map (`prop:colim-finite`)

This module packages the **substantive Route-A bookkeeping** for the surjectivity
(and injectivity) crux of the closed-subgroup finite-layer colimit description
(`triviality:sylow` clause (2), citing `prop:colim-finite`).

The colimit-induced transport map
`colimMap (layerTransportNatTrans A H hHc n)`
(`CFT/ProfiniteCohomology/LayerTransportNaturality.lean`) is asserted here to be an
**isomorphism** in `ModuleCat k`, under the sole hypotheses `IsDiscrete A` and `H`
closed.  This is the independent (non-circular) content that both surjectivity
(`triviality-2-3-2-2-4-2-2-2-2`) and injectivity
(`triviality-2-3-2-2-4-2-1-1`) branches consume.

## Why the deliverable is phrased as `IsIso (colimMap …)`, not
`(homologyFunctor n).map (coeffColimMap …)`

The task text's literal reading `(homologyFunctor n).map (coeffColimMap …)` does
**not** typecheck: `coeffColimMap A H hA hHc : A.V ⟶ A.V`
(`CFT/ProfiniteCohomology/CoeffColimitIso.lean`) is a *module* map of fixed-module
colimit apexes, not a cochain-complex morphism, so `homologyFunctor n` cannot be
applied to it.  The faithful content of the identification — and the only thing
its two downstream consumers actually need — is that the colimit transport map is
an isomorphism.  We therefore state precisely that.  The proof route is the
Route-A conjugation recorded in `triviality-2-3-2-2-4-2-2-2-1` (deferred to the
proof child):

* `layerTransportNatTrans` components are
  `continuousLayerTransportMap = finiteGroupCohomologyIso.hom ≫ layerTransportMap
   ≫ finiteGroupCohomologyIso.inv`, with
  `layerTransportMap = groupCohomology.map (layerGroupEquiv) (transportCoeff)`;
* the degree-`n` homology functor preserves the filtered colimit over
  `(OpenNormalSubgroup G)ᵒᵖ`
  (`HomologyCochainColimit.isColimit_homology_finiteLayerCochainCocone` +
  `FunctorLimit.preservesColimitsOfShape_homologyFunctor`);
* the coefficient colimit map is an iso
  (`CoeffColimitIso.coeffColimMap_isIso`, the concrete `prop:colim-finite`),
* naturality of `finiteGroupCohomologyIso` across the layer reindexing
  (`contLayerIso_inflation_intertwine`, used in
  `continuousLayerTransportMap_naturality`).

Combining these, the colimit transport map is conjugate to an iso and hence an
iso.

## Main statement (proof deferred)

* `ContinuousCohomology.colimMap_layerTransportNatTrans_isIso` —
  `colimMap (layerTransportNatTrans A H hHc n)` is an isomorphism in `ModuleCat k`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep

namespace ContinuousCohomology

universe u

section Identify

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G)

/- **Ordinary-cohomology core of the Route-A identification (proof deferred).**
The colimit over `U ⭍ G` of the *ordinary* layer-transport natural transformation
`ordinaryLayerTransportNatTrans A H n : uSideOrdinarySystem ⟶ hSideOrdinarySystem`
(`LayerTransportCochainId.lean`) is an isomorphism in `ModuleCat k`.

This is the residual content of `colimMap_layerTransportNatTrans_isIso` after the
P2 conjugation step is discharged (the two bridge `finiteGroupCohomologyIso`s have
been stripped off).  Its proof routes through the two finite-layer
colimit-comparison isos (P3, `uSideCochainBridgeNatIso` / `hSideLayerColimHomologyIso`
/ `uSideLayerColimHomologyIso`) and the coefficient cochain colimit-commutation
(P1 + P4, `homology_colimMap_coeffContCochainNatTrans_isIso` /
`coeffColimMap_isIso`, `prop:colim-finite`). -/
-- blueprint.tex profinite-cohom:colim-mathlib (Hⁿ preserves the U-filtered colimit)
/-- **U-side colimit/`Hⁿ` comparison iso** (`profinite-cohom:colim-mathlib`).  The
degree-`n` homology functor preserves the filtered colimit over
`(OpenNormalSubgroup G)ᵒᵖ` (`preservesColimitsOfShape_homologyFunctor`), so there
is a canonical iso `Hⁿ (colimit uSideContCochainSystem) ≅ colimit (uSideContCochainSystem ⋙ Hⁿ)`. -/
-- blueprint.tex profinite-cohom:colim-mathlib (Hⁿ preserves the U-filtered colimit, U side)
noncomputable def uContHomColimIso (n : ℕ) :
    (homologyFunctorN (k := k) n).obj (colimit (uSideContCochainSystem A H))
      ≅ colimit (uSideContCochainSystem A H ⋙ homologyFunctorN (k := k) n) :=
  haveI := CofilteredSystem.preservesColimitsOfShape_homologyFunctor (k := k)
    (J := (OpenNormalSubgroup G)ᵒᵖ) (ComplexShape.up ℕ) n
  preservesColimitIso (homologyFunctorN (k := k) n) (uSideContCochainSystem A H)

/-- **H-side colimit/`Hⁿ` comparison iso** (`profinite-cohom:colim-mathlib`).
Codomain analogue of `uContHomColimIso`. -/
-- blueprint.tex profinite-cohom:colim-mathlib (Hⁿ preserves the U-filtered colimit, H side)
noncomputable def hContHomColimIso (n : ℕ) :
    (homologyFunctorN (k := k) n).obj (colimit (hSideContCochainSystem A H))
      ≅ colimit (hSideContCochainSystem A H ⋙ homologyFunctorN (k := k) n) :=
  haveI := CofilteredSystem.preservesColimitsOfShape_homologyFunctor (k := k)
    (J := (OpenNormalSubgroup G)ᵒᵖ) (ComplexShape.up ℕ) n
  preservesColimitIso (homologyFunctorN (k := k) n) (hSideContCochainSystem A H)

-- Transparent wrappers (`preservesColimitIso` of the homology functor, under the
-- `preservesColimitsOfShape` instance): consumers see through them at `.implicit`.
attribute [implicit_reducible] uContHomColimIso hContHomColimIso

-- blueprint.tex triviality:sylow (2), prop:colim-finite, profinite-cohom:colim
omit [TotallyDisconnectedSpace G] in
/-- **U-side absorption of the colimit/`Hⁿ` comparison (proof deferred).**  The
colimit of the term-level identification `uSysHomologyIso`, post-composed with the
canonical colimit/`Hⁿ` comparison iso `preservesColimitIso Hⁿ (uSideContCochainSystem)`,
reassembles the ad-hoc U-side full colimit-comparison iso
`uSideOrdinaryColimHomologyIso`.  This is the residual content that the two
separately-built comparison isos agree; its proof unfolds
`uSideOrdinaryColimHomologyIso` and matches `uSideLayerColimHomologyIso` against
the generic `preservesColimitIso` comparison.  Deferred to child
`triviality-2-3-2-2-4-2-2-2-1-1-5-1-3-1-2-1`. -/
theorem isoOfNatIso_uSysHomologyIso_comp_preservesColimitIso_inv (n : ℕ) :
    (HasColimit.isoOfNatIso (uSysHomologyIso A H n)).hom
        ≫ (uContHomColimIso A H n).inv
      = (uSideOrdinaryColimHomologyIso A H n).hom := by
  -- Layerwise: both sides start with the two bridge factors `(uSideBridgeNatIso).inv` and
  -- `(uSideCochainBridgeNatIso).inv`; the `preservesColimitIso` comparison on the left and the
  -- layer component of `uSideLayerColimHomologyIso` on the right leave the same `Hⁿ`-image of
  -- `uSideCochainContSystemIso ≫ ι`.
  refine colimit.hom_ext fun U => ?_
  rw [HasColimit.ι_isoOfNatIso_hom_assoc, uContHomColimIso, ι_preservesColimitIso_inv,
    uSideOrdinaryColimHomologyIso]
  simp only [uSysHomologyIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.mapIso_hom, Category.assoc,
    HasColimit.ι_isoOfNatIso_hom_assoc]
  rw [reassoc_of% (ι_uSideLayerColimHomologyIso_hom A H n U), ← Functor.map_comp,
    ← Functor.map_comp, HasColimit.ι_isoOfNatIso_hom]

-- blueprint.tex triviality:sylow (2), prop:colim-finite, profinite-cohom:colim
/-- **H-side absorption of the colimit/`Hⁿ` comparison (proof deferred).**  The
inverse of the colimit of the term-level identification `hSysHomologyIso`
factors as the canonical colimit/`Hⁿ` comparison iso
`preservesColimitIso Hⁿ (hSideContCochainSystem)` (inverse) followed by the
inverse of the ad-hoc H-side full colimit-comparison iso
`hSideOrdinaryColimHomologyIso`.  Codomain analogue of
`isoOfNatIso_uSysHomologyIso_comp_preservesColimitIso_inv`; its proof unfolds
`hSideOrdinaryColimHomologyIso` and matches `hSideLayerColimHomologyIso` against
the generic `preservesColimitIso` comparison.  Deferred to child
`triviality-2-3-2-2-4-2-2-2-1-1-5-1-3-1-2-2`. -/
theorem isoOfNatIso_hSysHomologyIso_inv_eq (hHc : IsClosed (H : Set G))
    (hA : IsDiscrete A) (n : ℕ) :
    (HasColimit.isoOfNatIso (hSysHomologyIso A H hHc n)).inv
      = (hContHomColimIso A H n).inv
        ≫ (hSideOrdinaryColimHomologyIso A H hHc hA n).inv := by
  have : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
  -- The substantive content is the `.hom` identity: the colimit of the term-level
  -- `hSysHomologyIso`, absorbed into the canonical `preservesColimitIso` comparison,
  -- reassembles the ad-hoc full comparison iso `hSideOrdinaryColimHomologyIso`.  Checked
  -- layerwise (`colimit.hom_ext`) through the layer-component API lemmas of the two
  -- `coconePointUniqueUpToIso` isos; the `.inv` identity then follows by iso algebra.
  have hhom :
      (HasColimit.isoOfNatIso (hSysHomologyIso A H hHc n)).hom
          ≫ (hContHomColimIso A H n).inv
        = (hSideOrdinaryColimHomologyIso A H hHc hA n).hom := by
    refine colimit.hom_ext fun j => ?_
    have key := congrArg (homologyFunctorN (k := k) n).map
      ((Iso.eq_comp_inv _).mpr (ι_hSideContCochainColimApexIso_hom A H hHc hA j))
    rw [HasColimit.ι_isoOfNatIso_hom_assoc, hContHomColimIso, ι_preservesColimitIso_inv, key,
      hSideOrdinaryColimHomologyIso]
    simp only [hSysHomologyIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app,
      Functor.isoWhiskerRight_inv, Functor.whiskerRight_app, Functor.mapIso_hom,
      Functor.mapIso_inv, Category.assoc, colimit.ι_map_assoc]
    rw [reassoc_of% (ι_hSideLayerColimHomologyIso_hom A H hHc hA n j)]
    simp only [← Functor.map_comp, Iso.inv_hom_id_app_assoc]
  -- Derive the `.inv` identity from `hhom` by iso algebra.
  have hiso : HasColimit.isoOfNatIso (hSysHomologyIso A H hHc n)
        ≪≫ (hContHomColimIso A H n).symm
      = hSideOrdinaryColimHomologyIso A H hHc hA n :=
    Iso.ext hhom
  have hinv := congrArg Iso.inv hiso
  simp only [Iso.trans_inv, Iso.symm_inv] at hinv
  rw [← hinv, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

-- blueprint.tex triviality:sylow (2), prop:colim-finite
-- (master colimit naturality square)
/-- **Master colimit naturality square (`prop:colim-finite`).**
Under the two finite-layer colimit-comparison isos `uSideOrdinaryColimHomologyIso`
(from child `-1`) and `hSideOrdinaryColimHomologyIso` (from child `-2`), the
ordinary layer-transport colimit map `colimMap (ordinaryLayerTransportNatTrans A H n)`
is the degree-`n` homology of the coefficient continuous-cochain colimit map
`colimMap (coeffContCochainNatTrans A H)`:

  `colimMap (ordinaryLayerTransportNatTrans A H n)
     = (uSideOrdinaryColimHomologyIso A H n).hom
       ≫ (homologyFunctorN n).map (colimMap (coeffContCochainNatTrans A H))
       ≫ (hSideOrdinaryColimHomologyIso A H hHc hA n).inv`.

Proved by applying `colimMap` to the colimit-free term-level identity
`ordinaryLayerTransportNatTrans_termHomology_eq` (child `-1`) and pushing it
through the two colimit/`Hⁿ` comparison isos via the two `absorb` lemmas and the
naturality of `preservesColimitIso`. -/
theorem colimMap_ordinaryLayerTransportNatTrans_eq (hA : IsDiscrete A)
    (hHc : IsClosed (H : Set G)) (n : ℕ) :
    colimMap (ordinaryLayerTransportNatTrans A H n)
      = (uSideOrdinaryColimHomologyIso A H n).hom
        ≫ (homologyFunctorN (k := k) n).map (colimMap (coeffContCochainNatTrans A H))
        ≫ (hSideOrdinaryColimHomologyIso A H hHc hA n).inv := by
  -- **Machine-checked colimit glue.**  Apply `colimMap` to the colimit-free
  -- term-level identity of child `-1` and push it through the two colimit/`Hⁿ`
  -- comparison isos.  Only the two `absorb` facts above (children `-2-1`/`-2-2`)
  -- remain; the functoriality of `colimMap`, the identification of `colimMap`
  -- of a natural iso with `HasColimit.isoOfNatIso`, and the naturality of the
  -- `preservesColimitIso` comparison (`hstar`) are all discharged here.
  have hcomp : ∀ {F G' K : (OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat k}
      (α : F ⟶ G') (β : G' ⟶ K), colimMap (α ≫ β) = colimMap α ≫ colimMap β := by
    intro F G' K α β
    rw [colimMap_eq, colimMap_eq, colimMap_eq, Functor.map_comp]
  have hmapHom : ∀ {F G' : (OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat k} (i : F ≅ G'),
      colimMap i.hom = (HasColimit.isoOfNatIso i).hom := by
    intro F G' i; apply colimit.hom_ext; intro j
    rw [ι_colimMap, HasColimit.ι_isoOfNatIso_hom]
  have hmapInv : ∀ {F G' : (OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat k} (i : F ≅ G'),
      colimMap i.inv = (HasColimit.isoOfNatIso i).inv := by
    intro F G' i; apply colimit.hom_ext; intro j
    rw [ι_colimMap, HasColimit.ι_isoOfNatIso_inv]
  -- Naturality of the colimit/`Hⁿ` comparison iso across `coeffContCochainNatTrans`.
  have hstar :
      colimMap (Functor.whiskerRight (coeffContCochainNatTrans A H)
            (homologyFunctorN (k := k) n))
          ≫ (hContHomColimIso A H n).inv
        = (uContHomColimIso A H n).inv
          ≫ (homologyFunctorN (k := k) n).map (colimMap (coeffContCochainNatTrans A H)) := by
    apply colimit.hom_ext; intro j
    simp only [uContHomColimIso, hContHomColimIso]
    rw [ι_colimMap_assoc, Functor.whiskerRight_app, ι_preservesColimitIso_inv,
      ι_preservesColimitIso_inv_assoc]
    have h := congrArg (homologyFunctorN (k := k) n).map
      (ι_colimMap (coeffContCochainNatTrans A H) j)
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h.symm
  rw [ordinaryLayerTransportNatTrans_termHomology_eq A H hHc n, hcomp, hcomp,
    hmapHom, hmapInv, isoOfNatIso_hSysHomologyIso_inv_eq A H hHc hA n]
  slice_lhs 2 3 => rw [hstar]
  slice_lhs 1 2 => rw [isoOfNatIso_uSysHomologyIso_comp_preservesColimitIso_inv A H n]
  rw [Category.assoc]

-- blueprint.tex triviality:sylow (2), prop:colim-finite (ordinary-cohomology colim transport iso)
theorem colimMap_ordinaryLayerTransportNatTrans_isIso (hA : IsDiscrete A)
    (hHc : IsClosed (H : Set G)) (n : ℕ) :
    IsIso (colimMap (ordinaryLayerTransportNatTrans A H n)) := by
  -- **Discharge from the master square (P4).**  Rewrite the transport colimit map
  -- as `iso.hom ≫ Hⁿ(colimMap coeffContCochainNatTrans) ≫ iso.inv`; the two outer
  -- factors are isos (they are the `.hom`/`.inv` of the comparison isos) and the
  -- middle factor is an iso by P4 (`homology_colimMap_coeffContCochainNatTrans_isIso`),
  -- so the whole composite is an iso.
  rw [colimMap_ordinaryLayerTransportNatTrans_eq A H hA hHc n]
  have := homology_colimMap_coeffContCochainNatTrans_isIso A H hA hHc n
  infer_instance

/-- **Route-A identification (as an iso), `prop:colim-finite`.**  The
colimit-induced layer-transport map
`colimMap (layerTransportNatTrans A H hHc n)` is an **isomorphism** in
`ModuleCat k`, under the sole hypotheses `IsDiscrete A` and `H` closed.

This is the substantive Route-A content: up to the two finite-layer
colimit-comparison isos, the transport map is conjugate to the degree-`n`
homology of the coefficient colimit map `coeffColimMap`, which is an iso by
`CoeffColimitIso.coeffColimMap_isIso` (`prop:colim-finite`), while the degree-`n`
homology functor preserves the filtered colimit over `(OpenNormalSubgroup G)ᵒᵖ`
(`isColimit_homology_finiteLayerCochainCocone`).  It subsumes both the
surjectivity (`triviality-2-3-2-2-4-2-2-2-2`) and injectivity
(`triviality-2-3-2-2-4-2-1-1`) branches. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (colim transport map is an iso)
theorem colimMap_layerTransportNatTrans_isIso (hA : IsDiscrete A)
    (hHc : IsClosed (H : Set G)) (n : ℕ) :
    IsIso (colimMap (layerTransportNatTrans A H hHc n)) := by
  -- **Route-A reduction (P2 conjugation step, machine-checked).**  By P2
  -- (`layerTransportNatTrans_eq_conj`) the transport natTrans is the
  -- `finiteGroupCohomologyIso`-conjugate of the *ordinary* transport natTrans
  -- through the two bridge natural isomorphisms `Φ = uSideBridgeNatIso` and
  -- `Ψ = hSideBridgeNatIso`.  `colimMap` is functorial
  -- (`colimMap (α ≫ β) = colimMap α ≫ colimMap β`, from `colimMap_eq` and
  -- `Functor.map_comp`), and `colimMap` of a natural iso is an iso
  -- (`isIso_colimMap`), so the two bridge factors drop out and the goal reduces
  -- to `IsIso (colimMap (ordinaryLayerTransportNatTrans …))`.
  have : IsIso (colimMap (ordinaryLayerTransportNatTrans A H n)) :=
    colimMap_ordinaryLayerTransportNatTrans_isIso A H hA hHc n
  have hcomp : ∀ {F G' K : (OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat k}
      (α : F ⟶ G') (β : G' ⟶ K), colimMap (α ≫ β) = colimMap α ≫ colimMap β := by
    intro F G' K α β
    rw [colimMap_eq, colimMap_eq, colimMap_eq, Functor.map_comp]
  rw [layerTransportNatTrans_eq_conj A H hHc n, hcomp, hcomp]
  infer_instance

end Identify

end ContinuousCohomology
