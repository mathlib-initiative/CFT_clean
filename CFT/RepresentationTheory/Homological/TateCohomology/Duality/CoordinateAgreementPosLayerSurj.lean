/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalDual

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTatePosLayerConeLeg


/-!
# Cofinal-trivializing joint surjectivity of the pos-degree Hom-side colimit legs

Deliverable of `dual-4-3-3-2-5`, split out of the colimit-passage assembly
`dual-4-3-3-2-3` (`CFT/Duality/CoordinateAgreementPos.lean`).  Blueprint
`\label{cf:nakayama-tate-profinite}` (case `i ≥ 2`).

The colimit-passage assembly reduces the coordinate-agreement bridge to a per-layer
check.  To feed BOTH per-layer coordinate lemmas at once — the theta side
(`thetaGeTwoCts_apply_layer`), which accepts any open normal `U`, AND the NT side
(`nakayamaTatePosColimitLeg_aColimitLayerιHom`) together with the reconciliation
(`finiteLayerDualityPairing₂_eq_cofinalHomSidePos`), which require `U` to lie in the
**cofinal trivializing subcategory** (`A^U = A`) — the finite-layer representative
of an arbitrary source class must be chosen at a *trivializing* layer.

`aColimitLayerιHom` (`CFT/ClassFormations/PontryaginColimitLimitGeneral.lean`) and
`tateProfiniteι` (`CFT/ProfiniteCup/Basic.lean`) are definitionally the same
coprojection `colimit.ι (finiteLayerSystem …) ≫ eqToHom …`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Cofinal-trivializing joint surjectivity of the pos-degree Hom-side colimit
legs (`i ≥ 2`)** (`cf:nakayama-tate-profinite`, `dual-4-3-3-2-5`).

Every whole-group class `x : TateDisc (homRep A C) i` (`i ≥ 2`) is the
`aColimitLayerιHom`-image of a finite-layer element at some `U` in the cofinal
trivializing subcategory `(trivializingProperty A).FullSubcategory` (`A^U = A`).

This lands the finite-layer representative at a *trivializing* `V` so that both the
NT-side coordinate lemma `nakayamaTatePosColimitLeg_aColimitLayerιHom` and the
finite-layer reconciliation `finiteLayerDualityPairing₂_eq_cofinalHomSidePos`
(which require `A^U = A`) can be applied in the colimit-passage assembly
`dual-4-3-3-2-3`. -/
-- blueprint.tex cf:nakayama-tate-profinite (cofinal-trivializing joint surjectivity, i ≥ 2)
theorem exists_trivializing_layer_rep
    (A C : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    (hA : IsDiscrete A) (i : ℤ) (hi : 2 ≤ i) (x : TateDisc (homRep A C) i) :
    ∃ (V : (trivializingProperty A).FullSubcategory)
      (xU : ↥((finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).obj
          (op ((trivializingProperty A).ι.obj V)))),
      (aColimitLayerιHom ((Rep.ihom A).obj C) i (by omega)
          ((trivializingProperty A).ι.obj V)).hom xU
        = TateDisc.equiv (homRep A C) i x := by
  classical
  -- Ordinary joint surjectivity supplies *some* layer `U` with a finite-layer
  -- representative `y` of the whole-group class.
  obtain ⟨U, y, hy⟩ :=
    tateProfiniteι_jointly_surjective (homRep A C) i (by omega)
      (TateDisc.equiv (homRep A C) i x)
  -- A trivializing `W₀` (`A^{W₀} = A`) exists since `A` is discrete and f.g.; the meet
  -- `V := U ⊓ W₀ ≤ U` is again trivializing (`IsFixedBy.mono`), so it lands in the
  -- cofinal trivializing subcategory while dominating the layer `U`.
  obtain ⟨W₀, hW₀⟩ := exists_openNormal_isFixedBy A hA
    (by convert (inferInstance : Module.Finite ℤ A) using 2; exact Subsingleton.elim _ _)
  set V : OpenNormalSubgroup G := U ⊓ W₀ with hVdef
  have hVfix : IsFixedBy A (V : Subgroup G) := hW₀.mono inf_le_right
  have hVle : V ≤ U := inf_le_left
  -- Push `y` from `U` down to `V` along the opposite morphism `op U ⟶ op V`
  -- (`V ≤ U`); the colimit-cocone identity keeps the image class fixed.
  refine ⟨⟨V, hVfix⟩,
    (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).map (homOfLE hVle).op y, ?_⟩
  rw [← hy]
  -- Reduce both `aColimitLayerιHom` legs to bare colimit coprojections; the shift by
  -- `finiteLayerSystem.map (homOfLE hVle).op` is absorbed by `colimit.w`.
  have hw := colimit.w (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat) (homOfLE hVle).op
  have key := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hw) y
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at key
  simp only [aColimitLayerιHom, ContinuousCohomology.tateProfiniteι, ModuleCat.hom_comp,
    LinearMap.coe_comp, Function.comp_apply]
  exact congrArg
    (ModuleCat.Hom.hom (eqToHom (tateProfinite_of_pos ((Rep.ihom A).obj C) i (by omega)).symm))
    key

end TateCohomology
