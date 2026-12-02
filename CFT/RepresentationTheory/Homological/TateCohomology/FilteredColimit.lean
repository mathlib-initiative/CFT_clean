/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteGroupCohomologyColimit
public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic

/-!
# Tate cohomology of a finite group commutes with filtered colimits

For a **finite** group `G` and a **filtered** index category `J`, the Tate cohomology functors
`tateCohomologyFunctor n : Rep k G ⥤ ModuleCat k` (`n : ℤ`) preserve colimits of shape `J`:
`Ĥⁿ(G, colim_j A_j) = colim_j Ĥⁿ(G, A_j)`. This is the Tate counterpart of
`ContinuousCohomology.preservesColimitsOfShape_groupCohomologyFunctor`, proved the same way.

## Strategy

`tateCohomologyFunctor n` is `tateComplexFunctor k G ⋙ HomologicalComplex.homologyFunctor _ _ n`.

* The Tate complex functor preserves filtered colimits degreewise
  (`HomologicalComplex.preservesColimitsOfShape_of_eval`). In degree `n ≥ 0` it is the
  inhomogeneous cochain functor in degree `n` (`TateCohomology.tateComplex.evalNonneg`),
  `A ↦ ((Fin n → G) → A)`, which preserves filtered colimits for finite `G`
  (`ContinuousCohomology.preservesColimitsOfShape_cochainsFunctor`). In degree `-(n + 1)` it is
  the inhomogeneous chain functor in degree `n` (`TateCohomology.tateComplex.evalNeg`),
  `A ↦ ((Fin n → G) →₀ A)`, which for finite `G` is naturally isomorphic to the cochain functor in
  degree `n` (`groupHomology.chainsEvalIsoCochainsEval`).
* The homology functor of complexes of `k`-modules preserves filtered colimits, since filtered
  colimits are exact in `ModuleCat k`
  (`ContinuousCohomology.CofilteredSystem.preservesColimitsOfShape_homologyFunctor`).

## Main definitions

* `groupHomology.chainsEvalIsoCochainsEval`: for finite `G`, the degree-`n` inhomogeneous chain
  and cochain functors are naturally isomorphic.
* `TateCohomology.isColimitTateCohomologyOfIsFiltered`: the image of a colimit cocone of a
  filtered diagram in `Rep k G` under `tateCohomologyFunctor n` is a colimit cocone.

## Main statements

* `groupHomology.preservesColimitsOfShape_chainsFunctor`: for finite `G`, the inhomogeneous
  chain functor preserves filtered colimits.
* `TateCohomology.preservesColimitsOfShape_tateComplexFunctor`: the Tate complex functor of a
  finite group preserves filtered colimits.
* `TateCohomology.preservesColimitsOfShape_tateCohomologyFunctor`: so does each Tate
  cohomology functor `tateCohomologyFunctor n`, `n : ℤ`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., proof of
  (8.1.2): `Ĥⁿ(G, J_L) = colim_S Ĥⁿ(G, J_{L,S})` for the idèle group `J_L = ⋃_S J_{L,S}`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace groupHomology

variable {k : Type u} [CommRing k] (G : Type u) [Group G]

/-- For a finite group `G`, the `n`-th levels of the inhomogeneous chain and cochain functors
agree: `((Fin n → G) →₀ A) ≅ ((Fin n → G) → A)` (`Finsupp.linearEquivFunOnFinite`), naturally in
`A : Rep k G`. -/
noncomputable def chainsEvalIsoCochainsEval [Finite G] (n : ℕ) :
    chainsFunctor k G ⋙ HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.down ℕ) n ≅
      groupCohomology.cochainsFunctor k G ⋙
        HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n :=
  NatIso.ofComponents (fun A => (Finsupp.linearEquivFunOnFinite k A (Fin n → G)).toModuleIso) (by
    intro A B φ
    dsimp only [Functor.comp_obj, Functor.comp_map, chainsFunctor, inhomogeneousChains,
      groupCohomology.cochainsFunctor, groupCohomology.inhomogeneousCochains,
      HomologicalComplex.eval_obj, HomologicalComplex.eval_map, ChainComplex.of_X,
      CochainComplex.of_X]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun g => ?_)
    simp only [LinearEquiv.toModuleIso_hom, ModuleCat.hom_comp, ConcreteCategory.hom_ofHom,
      chainsMap_id_f_hom_eq_mapRange, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
      Function.comp_apply,
      Finsupp.mapRange.linearMap_apply, Representation.IntertwiningMap.coe_toLinearMap,
      Finsupp.linearEquivFunOnFinite_apply, Finsupp.mapRange_apply,
      groupCohomology.cochainsMap_id_f_hom_eq_compLeft, LinearMap.compLeft_apply])

/-- For a finite group `G`, the inhomogeneous chains functor
`groupHomology.chainsFunctor k G : Rep k G ⥤ ChainComplex (ModuleCat k) ℕ` preserves filtered
colimits: colimits of complexes are computed degreewise, and in degree `n` the functor agrees with
the inhomogeneous cochains functor in degree `n` (`chainsEvalIsoCochainsEval`), which preserves
filtered colimits for finite `G`
(`ContinuousCohomology.preservesColimitsOfShape_cochainsFunctor`). -/
theorem preservesColimitsOfShape_chainsFunctor {J : Type u} [SmallCategory J] [IsFiltered J]
    [Finite G] : PreservesColimitsOfShape J (chainsFunctor k G) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  have := ContinuousCohomology.preservesColimitsOfShape_cochainsFunctor (k := k) G (J := J)
  have : PreservesColimitsOfShape J (groupCohomology.cochainsFunctor k G ⋙
      HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n) :=
    comp_preservesColimitsOfShape _ _
  exact preservesColimitsOfShape_of_natIso (chainsEvalIsoCochainsEval G n).symm

end groupHomology

namespace TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

/-- For a finite group `G`, the Tate complex functor
`tateComplexFunctor k G : Rep k G ⥤ CochainComplex (ModuleCat k) ℤ` preserves filtered colimits.
Colimits of complexes are computed degreewise; in degree `n ≥ 0` the Tate complex is the
inhomogeneous cochain complex and in degree `-(n + 1)` the inhomogeneous chain complex in degree
`n`, and both preserve filtered colimits for finite `G`. -/
theorem preservesColimitsOfShape_tateComplexFunctor {J : Type u} [SmallCategory J]
    [IsFiltered J] : PreservesColimitsOfShape J (tateComplexFunctor k G) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  rintro (n | n)
  · have := ContinuousCohomology.preservesColimitsOfShape_cochainsFunctor (k := k) G (J := J)
    have : PreservesColimitsOfShape J (groupCohomology.cochainsFunctor k G ⋙
        HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n) :=
      comp_preservesColimitsOfShape _ _
    exact preservesColimitsOfShape_of_natIso (tateComplex.evalNonneg n).symm
  · have := groupHomology.preservesColimitsOfShape_chainsFunctor (k := k) G (J := J)
    have : PreservesColimitsOfShape J (groupHomology.chainsFunctor k G ⋙
        HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.down ℕ) n) :=
      comp_preservesColimitsOfShape _ _
    exact preservesColimitsOfShape_of_natIso (tateComplex.evalNeg n).symm

/-- For a finite group `G` and `n : ℤ`, the Tate cohomology functor
`tateCohomologyFunctor n : Rep k G ⥤ ModuleCat k` preserves filtered colimits: it is the Tate
complex functor (`preservesColimitsOfShape_tateComplexFunctor`) followed by the `n`-th homology
functor, which preserves filtered colimits because filtered colimits are exact in
`ModuleCat k`. -/
theorem preservesColimitsOfShape_tateCohomologyFunctor {J : Type u} [SmallCategory J]
    [IsFiltered J] (n : ℤ) :
    PreservesColimitsOfShape J (tateCohomologyFunctor (R := k) (G := G) n) := by
  have := preservesColimitsOfShape_tateComplexFunctor (k := k) (G := G) (J := J)
  have := ContinuousCohomology.CofilteredSystem.preservesColimitsOfShape_homologyFunctor
    (k := k) (J := J) (ComplexShape.up ℤ) n
  unfold tateCohomologyFunctor
  exact comp_preservesColimitsOfShape _ _

/-- **Tate cohomology commutes with filtered colimits**: for a finite group `G`, a filtered
diagram `F` of `G`-modules (e.g. a directed family of submodules of a `G`-module `A` with union
`A`) and a colimit cocone `c` of `F`, the image of `c` under `Ĥⁿ(G, -)` is a colimit cocone in
`ModuleCat k`, i.e. `Ĥⁿ(G, colim_j F_j) = colim_j Ĥⁿ(G, F_j)`. (NSW, proof of (8.1.2).) -/
noncomputable def isColimitTateCohomologyOfIsFiltered {J : Type u} [SmallCategory J]
    [IsFiltered J] (F : J ⥤ Rep.{u} k G) (c : Cocone F) (hc : IsColimit c) (n : ℤ) :
    IsColimit ((tateCohomologyFunctor n).mapCocone c) :=
  have := preservesColimitsOfShape_tateCohomologyFunctor (k := k) (G := G) (J := J) n
  isColimitOfPreserves (tateCohomologyFunctor n) hc

end TateCohomology
