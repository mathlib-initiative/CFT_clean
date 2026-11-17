/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FiniteLayerCupCochainZero

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Basic

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateExplicit


/-!
# Duality — homology agreement for the `i = 0` finite-layer cup cochain map (deliverable 3)

This module supplies **deliverable 3** of the `i = 0` branch
(`dual-1-3-1-1-1-2-1-1`) of the cochain-level finite-layer cup character
`z ↦ z ∪ yV` (`dual:topological-pairing`(b)): the *homology agreement* of the
additive cocycle map `finiteLayerCupCochainMapZero` built in deliverable 1
(`dual-1-3-1-1-1-2-1-1-1`) with the abstract finite-layer cup
`ContinuousCohomology.profiniteLayerCup` for the evaluation pairing.

## Statement

For a fixed degree-2 cocycle representative `yVrep ∈ cocycles₂ (Rep.quotientToInvariants A V)`
and a degree-`0` Tate cocycle `z ∈ finiteLayerCycles A C V 0`, the class of the
C-side cup cochain `finiteLayerCupCochainMapZero A C V yVrep z`, taken through the
compact-model class map `groupCohomology.H2π (Rep.quotientToInvariants C V) : cocycles₂ → H²`,
equals the abstract finite-layer cup

  `profiniteLayerCup (homRep A C) A C (evalPairing A C) 0 2 hm hq V`

applied to `x̄ ⊗ ȳ`, where `x̄ = tateH0Class (Rep.quotientToInvariants (homRep A C) V) z₀` is the
degree-`0` Tate class of the invariant coordinate
`z₀ = (deflZeroCyclesEquivIso A C V).hom.hom z ∈ (Hom(A,C)^V)ᴳ`, and
`ȳ = (groupCohomology.H2π (Rep.quotientToInvariants A V)).hom yVrep` is the degree-2 class of
`yVrep`.  The equality is in `groupCohomology (Rep.quotientToInvariants C V) 2`.

This is the algebraic backbone of the `i = 0` leg of
`finiteLayerCupChar_continuous` (`CFT/Duality/TopologicalDual.lean`), whose
`finiteLayerCupChar` (def) uses exactly
`profiniteLayerCup (homRep A C) A C (evalPairing A C) i (2 - i) … (z ⊗ yV)` at
`i = 0`, `2 - i = 2`.

## Reuse

`finiteLayerCupCochainMapZero` / `zeroTateCoord` / `deflZeroCyclesEquivIso`
(`CFT/Duality/FiniteLayerCupCochainZero.lean`, `DeflationZeroCyclesMap.lean`);
`profiniteLayerCup` / `profiniteLayerCup_eq_map` (`CFT/ProfiniteCup/Basic.lean`);
`tateCup_explicit_p0` / `tateH0Class` / `tateCocycleClass` (`CFT/Cup/TateExplicit.lean`);
`groupCohomology.H2π` / `groupCohomology.π` / `groupCohomology.cocyclesMk`;
`tateCohomologyIsoGroupCohomology`.

Faithful to blueprint `cup:tate-explicit` (Prop. 2.14, `p = 0`) and
`dual:topological-pairing`(b).
-/

@[expose] public section

open CategoryTheory MonoidalCategory TensorProduct
open ContinuousCohomology ClassFieldTheory TateCohomology groupCohomology
open groupCohomology

namespace TateCohomology

/-- **Generic reindexing bridge for the degree-2 cocycle model.**  The inverse of
Mathlib's `isoCocycles₂ B` sends a `G × G`-indexed 2-cocycle `w` to the abstract
cocycle `cocyclesMk` of its `Fin 2 → G` reindexing `fun g => w (g 0, g 1)`. -/
theorem isoCocycles₂_inv_eq_cocyclesMk {k G : Type} [CommRing k] [Group G]
    (B : Rep k G) (w : cocycles₂ B)
    (hw : inhomogeneousCochains.d B 2 (fun g : Fin 2 → G => (w : G × G → B) (g 0, g 1)) = 0) :
    (isoCocycles₂ B).inv.hom w
      = groupCohomology.cocyclesMk (fun g : Fin 2 → G => (w : G × G → B) (g 0, g 1)) hw := by
  refine (ModuleCat.mono_iff_injective (groupCohomology.iCocycles B 2)).1 inferInstance ?_
  rw [groupCohomology.iCocycles_mk, isoCocycles₂_inv_comp_iCocycles_apply]
  rfl

/-- The `Fin 2 → G` reindexing of a `G × G`-indexed 2-cocycle is an inhomogeneous
2-cocycle: it is the image under `iCocycles B 2` of `(isoCocycles₂ B).inv w`, which
lies in the kernel of the outgoing differential (`iCycles_d`). -/
theorem cocycles₂_reindex_d_eq_zero {k G : Type} [CommRing k] [Group G]
    (B : Rep.{0, 0, 0} k G) (w : cocycles₂ B) :
    inhomogeneousCochains.d B 2 (fun g : Fin 2 → G => (w : G × G → B) (g 0, g 1)) = 0 := by
  have h := groupCohomology.eq_d₂₃_comp_inv_apply (A := B) (x := (w : G × G → B))
  rw [cocycles₂.d₂₃_apply, map_zero] at h
  rw [← inhomogeneousCochains.d_def]
  exact h

/-- **The degree-2 class map on the `G × G` cocycle model.**  `H2π B` sends a
`G × G`-indexed 2-cocycle `w` to the class `π B 2` of the abstract cocycle `cocyclesMk`
of its `Fin 2 → G` reindexing (`isoCocycles₂_inv_eq_cocyclesMk` under `H2π = iso.inv ≫ π`). -/
theorem H2π_eq_π_cocyclesMk_reindex {k G : Type} [CommRing k] [Group G]
    (B : Rep.{0, 0, 0} k G) (w : cocycles₂ B) :
    (groupCohomology.H2π B).hom w
      = (groupCohomology.π B 2).hom (groupCohomology.cocyclesMk
          (fun g : Fin 2 → G => (w : G × G → B) (g 0, g 1)) (cocycles₂_reindex_d_eq_zero B w)) := by
  simp only [groupCohomology.H2π, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [isoCocycles₂_inv_eq_cocyclesMk B _ (cocycles₂_reindex_d_eq_zero B w)]

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A C : Rep ℤ G) [Module.Finite ℤ A] (V : OpenNormalSubgroup G)

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ ↑A] in
/-- **Deliverable 3: homology agreement of the `i = 0` finite-layer cup cochain
map with `profiniteLayerCup`.**  The compact-model class map `H2π` of the C-side
cup cochain `finiteLayerCupCochainMapZero A C V yVrep z` equals the abstract
finite-layer cup `profiniteLayerCup (homRep A C) A C (evalPairing A C) 0 2`
applied to the degree-`0` Tate class `tateH0Class` of the invariant coordinate
`z₀` cupped with the degree-2 class `H2π yVrep`, as an equality in
`groupCohomology (Rep.quotientToInvariants C V) 2`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = 0) / dual:topological-pairing (b)
theorem finiteLayerCupCochainMapZero_H2π
    (yVrep : cocycles₂ (Rep.quotientToInvariants A (V : Subgroup G)))
    (z : finiteLayerCycles A C V 0) :
    (groupCohomology.H2π (Rep.quotientToInvariants C (V : Subgroup G))).hom
        (finiteLayerCupCochainMapZero A C V yVrep z)
      = (eqToHom (by rfl :
          groupCohomology (Rep.quotientToInvariants C (V : Subgroup G)) ((0 + 2 : ℤ)).toNat
            = groupCohomology (Rep.quotientToInvariants C (V : Subgroup G)) 2)).hom
          ((ContinuousCohomology.profiniteLayerCup (homRep A C) A C
              (groupCohomology.evalPairing A C) 0 2
              (by norm_num) (by norm_num) V).hom
            (tateH0Class (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
                ((deflZeroCyclesEquivIso A C V).hom.hom z)
              ⊗ₜ[ℤ] (groupCohomology.H2π
                (Rep.quotientToInvariants A (V : Subgroup G))).hom yVrep)) := by
  rw [H2π_eq_π_cocyclesMk_reindex, H2π_eq_π_cocyclesMk_reindex]
  simp only [ContinuousCohomology.profiniteLayerCup, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply]
  have hnz : NeZero (Int.toNat 2) := ⟨by decide⟩
  have hexp := tateCup_explicit_p0
      (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
      (Rep.quotientToInvariants A (V : Subgroup G))
      (Rep.quotientToInvariants C (V : Subgroup G))
      (tensorCoeff (homRep A C) A (V : Subgroup G) ≫
        fixedRepMap (homRep A C ⊗ A) C (groupCohomology.evalPairing A C) (V : Subgroup G))
      ((deflZeroCyclesEquivIso A C V).hom.hom z) 2
      (fun g : Fin 2 → G ⧸ (V : Subgroup G) =>
        (yVrep : (G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G)) →
          Rep.quotientToInvariants A (V : Subgroup G)) (g 0, g 1))
      (cocycles₂_reindex_d_eq_zero _ yVrep)
  simp only [tateCocycleClass, Nat.cast_ofNat] at hexp
  dsimp only [Int.reduceToNat, Int.reduceAdd, Nat.reduceAdd] at hexp ⊢
  simp only [eqToHom_refl, CategoryTheory.id_apply]
  rw [hexp]
  simp only [HomologicalComplex.shortComplexFunctor_obj_X₂, Fin.isValue, Nat.cast_ofNat,
    eqToHom_refl, ModuleCat.hom_id, Rep.tensor_V, Rep.tensor_ρ, Rep.hom_comp,
    ShortComplex.moduleCatLeftHomologyData_K, HomologicalComplex.shortComplexFunctor_obj_X₃,
    HomologicalComplex.shortComplexFunctor_obj_g, Representation.IntertwiningMap.comp_apply,
    LinearMap.id_coe, id_eq, Iso.inv_hom_id_apply]
  have hcoceq : (fun g : Fin 2 → G ⧸ (V : Subgroup G) =>
        finiteLayerCupCochainZeroRaw A C V yVrep z (g 0, g 1))
      = (fun g : Fin 2 → G ⧸ (V : Subgroup G) =>
          (fixedRepMap (homRep A C ⊗ A) C (groupCohomology.evalPairing A C) (V : Subgroup G)).hom
            ((tensorCoeff (homRep A C) A (V : Subgroup G)).hom
              (cupCochain (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
                  (Rep.quotientToInvariants A (V : Subgroup G)) 0 2
                  (fun _ => zeroTateCoord A C V z)
                  (fun g => (yVrep : (G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G)) →
                    Rep.quotientToInvariants A (V : Subgroup G)) (g 0, g 1)) g))) := by
    funext g
    simp only [finiteLayerCupCochainZeroRaw, finiteLayerCupCoeff,
      cupCochain, LinearMap.mk₂_apply, cupCochainFun, cupPrefix, List.ofFn_zero,
      List.prod_nil, map_one, one_apply_eq_self]
    rfl
  -- BUMP (Mathlib v4.36 rc2): `simp only [hcoceq]` now bails ("made no progress") because the
  -- goal carries the `fixedRepMap (homRep A C ⊗ A) C (evalPairing A C)` subterm, which is only
  -- type-correct at `default` transparency (`homRep A C` must unfold to `A ⟹ C` to meet
  -- `evalPairing`'s domain); v4.36 re-checks under `implicit` transparency and refuses.  So we
  -- avoid `simp`/`rw` on the whole goal: peel the `π` class map with `congrArg`, reduce
  -- `cocyclesMk = cocyclesMk` to an equality of the underlying cochains via `iCocycles`
  -- injectivity (the idiom at `isoCocycles₂_inv_eq_cocyclesMk` above), then close with the
  -- cochain bridge `hcoceq` term-mode — `exact` does the `MapZero`≡`…Raw` /
  -- `zeroTateCoord`≡`deflZeroCyclesEquivIso` coe matching at `default` transparency.
  refine congrArg (ModuleCat.Hom.hom
    (groupCohomology.π (Rep.quotientToInvariants C (V : Subgroup G)) 2)) ?_
  refine (ModuleCat.mono_iff_injective
    (groupCohomology.iCocycles (Rep.quotientToInvariants C (V : Subgroup G)) 2)).1
      inferInstance ?_
  rw [groupCohomology.iCocycles_mk, groupCohomology.iCocycles_mk]
  exact hcoceq

/-- **The source Tate class of a degree-`0` cocycle** `z`, as an element of
`Ĥ⁰(G/V, Hom(A,C)^V) = (tateCohomologyFunctor 0).obj (Rep.quotientToInvariants (homRep A C) V)`.
It is the image of `z` under the projection to the concrete subquotient model
`finiteLayerQuot = Z⁰/B⁰` (`Submodule.mkQ` of `finiteLayerBoundaries`) transported
back along `finiteLayerHomologyEquiv`.  Mirrors `negOneSrcClass` / `negSuccSrcClass`
for the `i = 0` branch. -/
-- blueprint.tex dual:topological-pairing (a) — source Tate class of a cocycle (i = 0)
@[implicit_reducible]
noncomputable def zeroSrcClass (z : finiteLayerCycles A C V 0) :
    tateCohomology (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) 0 := by
  letI : Module ℤ ↑(finiteLayerCycles A C V 0) := (finiteLayerCycles A C V 0).module
  exact (finiteLayerHomologyEquiv A C V 0).symm ((finiteLayerBoundaries A C V 0).mkQ z)

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ ↑A] in
/-- **Source-class identification (i = 0).**  The concrete source Tate class
`zeroSrcClass z` (the image of the cocycle `z` under the projection to
`finiteLayerQuot = Z⁰/B⁰` transported back by `finiteLayerHomologyEquiv`) coincides
with the explicit `p = 0` representative `groupCohomology.tateH0Class` of the invariant
coordinate `z₀ = (deflZeroCyclesEquivIso A C V).hom.hom z ∈ (Hom(A,C)^V)ᴳ`.  Both are
the degree-`0` homology class of the same Tate-complex `0`-cycle read through the
shared `tateComplex`/`tateCohomology` model; this pins the source factor of the
`i = 0` homology-agreement statement (`finiteLayerCupCochainMapZero_H2π`, stated in
terms of `tateH0Class`) to the concrete `finiteLayerHomologyEquiv`-image consumed by
the finite-layer cup-character continuity assembly (`finiteLayerCupChar_continuous`,
`CFT/Duality/TopologicalDual.lean`).  This is the `i = 0` analogue of
`negOneSrcClass_eq_tateNegOneClass` / `negSuccSrcClass_eq_tateNegClass`.  Deferred to
the source-identification child `dual-1-3-1-1-1-3`. -/
-- blueprint.tex dual:topological-pairing (a) / cup:tate-explicit (p = 0) — source class
theorem zeroSrcClass_eq_tateH0Class (z : finiteLayerCycles A C V 0) :
    zeroSrcClass A C V z
      = tateH0Class (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
          ((deflZeroCyclesEquivIso A C V).hom.hom z) := by
  let : Module ℤ ↑(finiteLayerCycles A C V 0) := (finiteLayerCycles A C V 0).module
  -- Reduce the concrete source class to the abstract homology projection of the
  -- degree-0 cocycle `z` through the concrete quotient model, i.e. present it in
  -- the shape `moduleCatHomologyIso.inv (mk z)` consumed by `deflZeroFinLayerToNorm_mk`.
  have hsrc : zeroSrcClass A C V z
      = (ShortComplex.moduleCatHomologyIso (finiteLayerSc A C V 0)).inv.hom
          (Submodule.Quotient.mk z) := by
    rw [zeroSrcClass]
    rfl
  rw [hsrc]
  -- Both sides live in `Ĥ⁰(G/V, Hom(A,C)^V)`; compare through the (iso, hence
  -- injective) submodule-quotient presentation `tateCohomologyZeroIso`.
  have hinj : Function.Injective
      (ContinuousCohomology.tateCohomologyZeroIso
        (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).hom.hom :=
    (ConcreteCategory.bijective_of_isIso _).1
  apply hinj
  -- LHS: the per-layer bridge sends `moduleCatHomologyIso.inv (mk z)` to the plain
  -- norm-quotient class `mk z₀` of the invariant coordinate `z₀`.
  rw [deflZeroFinLayerToNorm_mk A C V z]
  -- RHS: `tateH0Class = tateZeroπ`, and `tateZeroπ` composed with the presentation
  -- iso is exactly the quotient projection `mkQ (normSubmodule …)`, i.e. `mk z₀`.
  rw [ContinuousCohomology.tateH0Class_eq_tateZeroπ, ContinuousCohomology.tateZeroπ]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
  rw [CategoryTheory.Iso.inv_hom_id_apply]
  rfl

end TateCohomology
