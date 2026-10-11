/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Basic

public import CFT.RepresentationTheory.Homological.ContCohomology.TateCorestrictionLimitAssembly


/-!
# Part 8: `π`/`ι`-corestriction naturality for `tateProfiniteCor` (both regimes)

This module records the finite-layer naturality "leg" lemmas relating the
level-`U` limit projection / colimit coprojection of the profinite Tate
cohomology to the profinite corestriction `tateProfiniteCor`
(`CFT/ProfiniteCohomology/TateCorestrictionLimitAssembly.lean`), for an **open**
subgroup `H ≤ G` (`[Finite (G ⧸ H)]`).

* `tateProfiniteCorNonpos_comp_tateProfiniteπ` — deflation-limit regime (`i ≤ 0`):
  corestricting to `G` and then projecting to the layer `Ĥⁱ(G/U, A^U)`
  (`tateProfiniteπ`) equals projecting on the `H`-side to
  `Ĥⁱ(H/(H∩U), (A↓H)^{H∩U})` and applying the per-layer Tate corestriction
  `tateLayerCor A H U hU i` (`cor^{G/U}_{H/U}`).  This is the defining leg of the
  limit lift `tateProfiniteCorNonpos`.
* `tateProfiniteι_comp_tateProfiniteCorPos` — inflation-colimit regime (`i ≥ 1`):
  the level-`U` `H`-side coprojection `tateProfiniteι (A↓H) i (H∩U)` followed by
  the profinite corestriction `tateProfiniteCorPos A H i` factors as the
  finite-layer corestriction `layerCor A H U hU i.toNat` followed by the
  `G`-side coprojection `tateProfiniteι A i U`.

Both lemmas are the corestriction analogues of
`tateProfiniteι_comp_tateProfiniteRes` (`RestrictionNaturality.lean`), and are the
change-of-group "cor-legs" consumed by the assembly of
`profiniteCup_compat_cor` (`prop:profinite-cup-compat` (iii), projection formula;
`profinite-cup-8-3`).

## Reuse

No new definitions are introduced.  The nonpos leg is the `IsLimit.fac`
compatibility of the corestriction cone `corestrictionCone`
(`TateCorestrictionLimitAssembly.lean`) with the whiskered limit cone
`isLimit_whisker_tateProfiniteDiagram`.  The pos leg peels `colimMap` /
finality isos in `tateProfiniteCorPos` (`CorestrictionColimit.lean`) with
`ι_colimMap` and `Functor.Final.ι_colimitIso_hom` / `_inv`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep
open ContinuousCohomology

namespace ContinuousCohomology

universe u

-- Route P (p15-finite-refactor-7): hypothesis binder [Fintype (G ⧸ H)] -> [Finite (G ⧸ H)];
-- enumerations required by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).

-- `Fintype` out of `[Finite]`: `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` supplies the same `Fintype.ofFinite` datum (idiom of
-- `CFT/ProfiniteCup/DeflationFiberSum.lean`).
noncomputable local instance instFintypeOfFiniteCN (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- BUMP (bump-final-green-16): `simp only [Category.assoc, eqToHom_trans_assoc]` no longer fires on
-- the `IsLimit.lift` composite whose source is `(corestrictionCone A H i hi).pt ≡ tateProfinite
-- (res H.subtype A) i` (BUMP.md A.1, translation 5).
omit [TopologicalSpace k] [DiscreteTopology k] in
/-- **π-corestriction naturality (deflation-limit regime, `i ≤ 0`).** For a
discrete `G`-module `A`, an **open** subgroup `H ≤ G` (`[Finite (G ⧸ H)]`), and
an open normal `U ⊴ G` with `U ⊆ H`, corestricting to `G`
(`tateProfiniteCorNonpos A H hH i hi`) and then projecting to the layer
`Ĥⁱ(G/U, A^U)` (`tateProfiniteπ A i hi U`) equals the `H`-side projection to the
layer `Ĥⁱ(H/(H∩U), (A↓H)^{H∩U})` (`tateProfiniteπ (A↓H) i hi (H∩U)`) followed by
the per-layer Tate corestriction `tateLayerCor A H U hU i` (`cor^{G/U}_{H/U}`).
This is exactly the defining `U`-leg (`corestrictionπApp`) of the limit lift. -/
-- blueprint.tex profinite-cohom:functor-limit (c) / prop:profinite-cup-compat (iii)
--   (π-cor naturality, nonpositive-degree limit regime); reused by profinite-cup-8-3.
theorem tateProfiniteCorNonpos_comp_tateProfiniteπ (A : Rep k G) (H : Subgroup G)
    [Finite (G ⧸ H)] [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
    (hH : IsOpen (H : Set G)) (i : ℤ) (hi : i ≤ 0)
    (U : OpenNormalSubgroup G) (hU : (U : Subgroup G) ≤ H) :
    tateProfiniteCorNonpos A H hH i hi ≫ tateProfiniteπ A i hi U
      = tateProfiniteπ (Rep.res H.subtype A) i hi (restrictionONS H U)
        ≫ tateLayerCor A H (U : Subgroup G) hU i := by
  rw [tateProfiniteCorNonpos, tateProfiniteπ]
  simp only [Category.assoc, eqToHom_trans_assoc]
  -- The `IsLimit.fac` compatibility of the corestriction cone with the whiskered
  -- limit cone: `lift ≫ (whisker cone).π.app ⟨U,hU⟩ = corestrictionCone.π.app ⟨U,hU⟩`.
  -- The whisker leg is defeq `limit.π (tateProfiniteDiagram A i hi) U`, and
  -- `corestrictionCone.π.app ⟨U,hU⟩` is defeq `corestrictionπApp = RHS`.
  have h := (isLimit_whisker_tateProfiniteDiagram A H hH i hi).some.fac
    (corestrictionCone A H i hi) ⟨U, hU⟩
  simp only [corestrictionCone_π_app, Cone.whisker_π, Functor.whiskerLeft_app,
    limit.cone_π] at h
  simp only [eqToHom_refl, Category.id_comp]
  exact h

-- BUMP (bump-final-green-16): `Category.assoc`/`eqToHom_trans` in `e1` no longer fire across the
-- `tateProfinite (res H.subtype A) i ≡ colimit (finiteLayerSystem …)` seam (A.1, translation 5).
omit [TopologicalSpace k] [DiscreteTopology k] in
/-- **ι-corestriction naturality (inflation-colimit regime, `i ≥ 1`).** For a
discrete `G`-module `A`, an **open** subgroup `H ≤ G` (`[Finite (G ⧸ H)]`), and
an open normal `U ⊴ G` with `U ⊆ H`, the level-`(H∩U)` `H`-side coprojection
`tateProfiniteι (A↓H) i (H∩U)` followed by the profinite corestriction
`tateProfiniteCorPos A H i` factors as the finite-layer corestriction
`layerCor A H U hU i.toNat` (`cor^{G/U}_{H/U}`) followed by the `G`-side
coprojection `tateProfiniteι A i U`. This is the colimit-regime analogue of the
limit-regime `tateProfiniteCorNonpos_comp_tateProfiniteπ`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) / prop:profinite-cup-compat (iii)
--   (ι-cor naturality, positive-degree colimit regime); reused by profinite-cup-8-3.
theorem tateProfiniteι_comp_tateProfiniteCorPos (A : Rep k G) (H : Subgroup G)
    [Finite (G ⧸ H)] [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
    (i : ℤ) (hi : ¬ i ≤ 0) (hH : IsOpen (H : Set G))
    (U : OpenNormalSubgroup G) (hU : (U : Subgroup G) ≤ H) :
    tateProfiniteι (Rep.res H.subtype A) i hi (restrictionONS H U)
          ≫ tateProfiniteCorPos A H i hH hi
      = haveI := corLayerFintype H (U : Subgroup G) hU
        layerCor A H (U : Subgroup G) hU i.toNat ≫ tateProfiniteι A i hi U := by
  have := corIndexToH_final H hH
  have := corIndexInclusion_final H hH
  let := corLayerFintype H (U : Subgroup G) hU
  -- Fold the head coprojection against the leading `eqToHom` of `tateProfiniteCorPos`
  -- into a bare `colimit.ι` (mirrors `e1` of `tateProfiniteι_comp_tateProfiniteRes`).
  have e1 : tateProfiniteι (Rep.res H.subtype A) i hi (restrictionONS H U)
        ≫ eqToHom (tateProfinite_of_pos (Rep.res H.subtype A) i hi)
      = colimit.ι (finiteLayerSystem (Rep.res H.subtype A) i.toNat)
          (Opposite.op (restrictionONS H U)) := by
    simp only [tateProfiniteι, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  -- Peel the domain finality iso `.inv` back to the coprojection over the sub-poset.
  have hι :
      colimit.ι (finiteLayerSystem (Rep.res H.subtype A) i.toNat)
          (Opposite.op (restrictionONS H U))
        ≫ (Functor.Final.colimitIso (corIndexToH H)
            (finiteLayerSystem (Rep.res H.subtype A) i.toNat)).inv
      = colimit.ι (corIndexToH H ⋙ finiteLayerSystem (Rep.res H.subtype A) i.toNat)
          (Opposite.op ⟨U, hU⟩) :=
    Functor.Final.ι_colimitIso_inv (corIndexToH H)
      (finiteLayerSystem (Rep.res H.subtype A) i.toNat) (Opposite.op ⟨U, hU⟩)
  -- Peel the target finality iso `.hom` onto the `G`-side coprojection at `U`.
  have hend :
      colimit.ι (corIndexInclusion H ⋙ finiteLayerSystem A i.toNat) (Opposite.op ⟨U, hU⟩)
        ≫ (Functor.Final.colimitIso (corIndexInclusion H)
            (finiteLayerSystem A i.toNat)).hom
      = colimit.ι (finiteLayerSystem A i.toNat) (Opposite.op U) :=
    Functor.Final.ι_colimitIso_hom (corIndexInclusion H)
      (finiteLayerSystem A i.toNat) (Opposite.op ⟨U, hU⟩)
  -- The `U`-component of `layerCorNatTrans` is the finite-layer corestriction.
  have happ : (layerCorNatTrans A H i.toNat).app (Opposite.op ⟨U, hU⟩)
      = layerCor A H (U : Subgroup G) hU i.toNat := rfl
  rw [tateProfiniteCorPos, reassoc_of% e1]
  rw [reassoc_of% hι,
    reassoc_of% (ι_colimMap (layerCorNatTrans A H i.toNat) (Opposite.op ⟨U, hU⟩))]
  rw [happ]
  rw [reassoc_of% hend]
  rfl

end ContinuousCohomology
