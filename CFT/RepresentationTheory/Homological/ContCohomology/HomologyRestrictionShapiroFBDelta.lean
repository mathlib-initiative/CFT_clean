/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroMidSES

public import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# FB δ-square for the two-factor Shapiro homology δ split

Factor #2 (FB) δ-square of the two-factor decomposition of the homology-side Shapiro
`indIso` δ-naturality theorem (`groupHomology.indIso_naturality_δ`).

This is the *resolution-independence* δ-naturality of `groupHomology.groupHomologyIso`.
Fix a subgroup `S : Subgroup G` and write
`P' := (Rep.resFunctor S.subtype).mapProjectiveResolution (barResolution k G)`
(`resBarResolution S`), a projective resolution of `Rep.trivial k S k` over `S`, and

  `FB C n := (groupHomologyIso C n P').inv
      : (P'.complex.coinvariantsTensorObj C).homology n ⟶ groupHomology C n`.

For a short exact sequence `S₀ : ShortComplex (Rep k S)` with `hS₀ : S₀.ShortExact`,
the mid SES `hMid := midShortComplex_shortExact S₀ hS₀` has connecting map
`δMid i j hij := hMid.δ i j hij`, and we prove

  `δMid i j hij ≫ FB S₀.X₁ j = FB S₀.X₃ i ≫ groupHomology.δ hS₀ i j hij`.

The proof realises `FB` as `HomologicalComplex.homologyMap` of the explicit comparison
chain map `barCompChainMap P' C : P'.complex.coinvariantsTensorObj C ⟶ inhomogeneousChains C`
(the `coinvariantsTensor`-image of the comparison lift `P'.complex ⟶ barComplex`, followed
by the inverse inhomogeneous-chains iso).  These chain maps assemble into a morphism of
short exact sequences of chain complexes
`midShortComplex S₀ ⟶ S₀.map (groupHomology.chainsFunctor k S)`, and the δ-square is closed
by `HomologicalComplex.HomologySequence.δ_naturality`.

`erw` sites (PORT_STANDARD rule 5): the two remaining sites (in `barCompChainMap_naturality` and
`barCompChainMap_homologyMap`) rewrite composites through `ProjectiveResolution.lift _ P
(barResolution k H)` followed by `(inhomogeneousChainsIso _).inv`, which are well-typed only after
unfolding Mathlib's `barResolution` (`(barResolution k H).complex` vs `barComplex k H`); `rw`
fails with "did not find an occurrence of the pattern" (re-tested 2026-10-05, task
`port-debt-profinitecohomology-homologyrestrictionshapirofbdelta-1`). The cause letters are those
of `HomologyRestrictionShapiroDesc`'s header.

-- blueprint.tex foundations:shapiro (Prop 1.13)
-/

@[expose] public section

universe u

open CategoryTheory Rep Representation Limits groupHomology

namespace ContinuousCohomology

variable {k : Type u} [CommRing k] {H : Type u} [Group H] [DecidableEq H]

/-- **The comparison chain map realising `FB`.**

For a projective resolution `P` of the trivial `H`-representation and a coefficient
`C : Rep k H`, this is the `coinvariantsTensor`-image of the comparison lift
`P.complex ⟶ barComplex k H` followed by the inverse inhomogeneous-chains iso:

  `P.complex.coinvariantsTensorObj C ⟶ inhomogeneousChains C`.

Its `homologyMap` in degree `n` is `(groupHomologyIso C n P).inv` (see
`barCompChainMap_homologyMap`). -/
noncomputable def barCompChainMap (P : ProjectiveResolution (Rep.trivial k H k)) (C : Rep k H) :
    P.complex.coinvariantsTensorObj C ⟶ inhomogeneousChains C :=
  (((Rep.coinvariantsTensor k H).obj C).mapHomologicalComplex (ComplexShape.down ℕ)).map
      (ProjectiveResolution.lift (𝟙 (Rep.trivial k H k)) P (barResolution k H))
    ≫ (groupHomology.inhomogeneousChainsIso C).inv

omit [DecidableEq H] in
/-- Chain-level naturality of `inhomogeneousChainsIso` in the coefficient (inv-form).
This is the reusable core underlying `barCompChainMap_naturality`; it identifies the
`coinvariantsTensor`-image of `f` on `barComplex` with `chainsMap (id) f` under the
inhomogeneous-chains iso. -/
theorem inhomogeneousChainsIso_inv_coeff_naturality {C D : Rep k H} (f : C ⟶ D) :
    (((Rep.coinvariantsTensor k H).map f).mapHomologicalComplex (ComplexShape.down ℕ)).app
          (barComplex k H)
        ≫ (groupHomology.inhomogeneousChainsIso D).inv
      = (groupHomology.inhomogeneousChainsIso C).inv
        ≫ groupHomology.chainsMap (MonoidHom.id H) f := by
  classical
  set α : (Rep.coinvariantsTensor k H).obj C ⟶ (Rep.coinvariantsTensor k H).obj D :=
    (Rep.coinvariantsTensor k H).map f with hα
  -- The `hom`-form naturality (source `inhomogeneousChains C` is a plain finsupp).
  have chainNat :
      groupHomology.chainsMap (MonoidHom.id H) f
          ≫ (groupHomology.inhomogeneousChainsIso D).hom
        = (groupHomology.inhomogeneousChainsIso C).hom
          ≫ (α.mapHomologicalComplex (ComplexShape.down ℕ)).app (barComplex k H) := by
    ext i : 1
    apply groupHomology.inhomogeneousChains.ext
    intro g
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    simp only [hα, HomologicalComplex.comp_f, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      LinearMap.comp_apply, groupHomology.inhomogeneousChainsIso,
      HomologicalComplex.Hom.isoOfComponents_hom_f, NatTrans.mapHomologicalComplex_app_f,
      Iso.symm_hom, LinearEquiv.toModuleIso_inv, LinearEquiv.symm_ofLinearMap,
      LinearEquiv.toLinearMap_ofLinearMap, Finsupp.lsingle_apply]
    rw [groupHomology.chainsMap_f_single, finsuppToCoinvariantsTensorFree_single,
      finsuppToCoinvariantsTensorFree_single, MonoidHom.coe_id, Function.id_comp]
    -- Generator action of `(coinvariantsTensor k H).map f`: Mathlib's `@[simps]` lemma
    -- `coinvariantsFunctor_map_hom`, then `Coinvariants.map_mk` (by `rw`: `simp` misses its
    -- instance arguments here).
    simp only [MonoidalCategory.curriedTensor_obj_obj, tensor_V, tensor_ρ,
      Functor.postcompose₂_obj_obj_map_app, MonoidalCategory.curriedTensor_map_app,
      coinvariantsFunctor_map_hom, hom_whiskerRight]
    rw [Coinvariants.map_mk, IntertwiningMap.rTensor_apply]
  rw [Iso.comp_inv_eq, Category.assoc, chainNat, ← Category.assoc, Iso.inv_hom_id,
    Category.id_comp]

omit [DecidableEq H] in
open scoped Classical in
/-- `barCompChainMap P` is natural in the coefficient: the chain maps assemble into a
morphism of short complexes `midShortComplex ⟶ S₀.map (chainsFunctor)`. -/
theorem barCompChainMap_naturality (P : ProjectiveResolution (Rep.trivial k H k))
    {C D : Rep k H} (f : C ⟶ D) :
    (((Rep.coinvariantsTensor k H).map f).mapHomologicalComplex (ComplexShape.down ℕ)).app P.complex
        ≫ barCompChainMap P D
      = barCompChainMap P C ≫ groupHomology.chainsMap (MonoidHom.id H) f := by
  classical
  rw [barCompChainMap, barCompChainMap]
  set lift := ProjectiveResolution.lift (𝟙 (Rep.trivial k H k)) P (barResolution k H) with hlift
  -- naturality of `(coinvariantsTensor).map f`.mapHomologicalComplex at `lift`
  have hnat := ((((Rep.coinvariantsTensor k H).map f).mapHomologicalComplex
      (ComplexShape.down ℕ)).naturality lift).symm
  -- erw kept (C): the composite `… ≫ (F.mapHomologicalComplex _).map lift ≫
  -- (inhomogeneousChainsIso D).inv` is well-typed only after unfolding Mathlib's `barResolution`
  -- (`(barResolution k H).complex` vs `barComplex k H`); `rw` finds no occurrence.
  erw [reassoc_of% hnat, Category.assoc]
  congr 1
  exact inhomogeneousChainsIso_inv_coeff_naturality f

omit [DecidableEq H] in
/-- `homologyMap (barCompChainMap P C) n = (groupHomologyIso C n P).inv`, i.e. the chain
map `barCompChainMap` realises `FB` on homology. -/
theorem barCompChainMap_homologyMap (P : ProjectiveResolution (Rep.trivial k H k))
    (C : Rep k H) (n : ℕ) :
    HomologicalComplex.homologyMap (barCompChainMap P C) n
      = (groupHomologyIso C n P).inv := by
  classical
  rw [barCompChainMap]
  set F : Rep k H ⥤ ModuleCat k := (Rep.coinvariantsTensor k H).obj C with hF
  set lift := ProjectiveResolution.lift (𝟙 (Rep.trivial k H k)) P (barResolution k H) with hlift
  set c₁ := (F.mapHomologicalComplex (ComplexShape.down ℕ)).map lift with hc₁
  -- (1) `(groupHomologyIso C n P).inv` splits through `torIso`/`groupHomologyIsoTor`.
  have giso : (groupHomologyIso C n P).inv
      = (torIso C P n).inv ≫ (groupHomologyIsoTor C n).inv := rfl
  have gtor : (groupHomologyIsoTor C n).inv
      = (torIso C (barResolution k H) n).hom
        ≫ (isoOfQuasiIsoAt
            (HomotopyEquiv.ofIso (groupHomology.inhomogeneousChainsIso C)).hom n).inv := rfl
  -- (2) `homologyMap c₁ n` via `Functor.leftDerived_map_eq`.
  have key := Functor.leftDerived_map_eq F n (𝟙 (Rep.trivial k H k)) lift
    (ProjectiveResolution.lift_commutes (𝟙 (Rep.trivial k H k)) P (barResolution k H))
  rw [CategoryTheory.Functor.map_id] at key
  have hc₁map : HomologicalComplex.homologyMap c₁ n
      = (torIso C P n).inv ≫ (torIso C (barResolution k H) n).hom := by
    rw [← cancel_epi (torIso C P n).hom, Iso.hom_inv_id_assoc,
      ← cancel_mono (torIso C (barResolution k H) n).inv, Category.assoc, Iso.hom_inv_id]
    exact key.symm
  -- (3) `homologyMap (chainsIso C).inv n = (isoOfQuasiIsoAt (chainsIso C).hom n).inv`.
  have chinv :
      HomologicalComplex.homologyMap (groupHomology.inhomogeneousChainsIso C).inv n
        = (isoOfQuasiIsoAt
            (HomotopyEquiv.ofIso (groupHomology.inhomogeneousChainsIso C)).hom n).inv := by
    have h1 : (isoOfQuasiIsoAt
          (HomotopyEquiv.ofIso (groupHomology.inhomogeneousChainsIso C)).hom n).hom
        = HomologicalComplex.homologyMap (groupHomology.inhomogeneousChainsIso C).hom n := by
      rw [isoOfQuasiIsoAt_hom]; rfl
    rw [← cancel_epi (isoOfQuasiIsoAt
        (HomotopyEquiv.ofIso (groupHomology.inhomogeneousChainsIso C)).hom n).hom,
      Iso.hom_inv_id, h1, ← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id,
      HomologicalComplex.homologyMap_id]
  -- assembly
  -- erw kept (C): `c₁ ≫ (inhomogeneousChainsIso C).inv` is well-typed only after unfolding
  -- Mathlib's `barResolution` (`(barResolution k H).complex` vs `barComplex k H`), so
  -- `homologyMap_comp` matches only up to defeq; `rw` finds no occurrence.
  erw [HomologicalComplex.homologyMap_comp]
  rw [hc₁map, giso, gtor, Category.assoc]
  exact congrArg _ (congrArg _ chinv)

variable {G : Type u} [Group G] (S : Subgroup G)

/-- **The morphism of short exact sequences of chain complexes underlying the FB δ-square.**
Its components are the comparison chain maps `barCompChainMap P' S₀.Xᵢ`; the commuting
squares are `barCompChainMap_naturality` at `S₀.f`/`S₀.g`. -/
noncomputable def fbShortComplexHom [DecidableEq S] (S₀ : ShortComplex (Rep k S)) :
    midShortComplex S₀ ⟶ S₀.map (groupHomology.chainsFunctor k S) where
  τ₁ := barCompChainMap (resBarResolution S) S₀.X₁
  τ₂ := barCompChainMap (resBarResolution S) S₀.X₂
  τ₃ := barCompChainMap (resBarResolution S) S₀.X₃
  comm₁₂ := (barCompChainMap_naturality (resBarResolution S) S₀.f).symm
  comm₂₃ := (barCompChainMap_naturality (resBarResolution S) S₀.g).symm

-- Transparent wrapper (`ShortComplex.Hom` literal whose three legs are `barCompChainMap`).
attribute [implicit_reducible] fbShortComplexHom

open scoped Classical in
open groupHomology in
/-- **FB δ-square (resolution-independence δ-naturality of `groupHomologyIso`).**

With `P' := resBarResolution S` and `FB C n := (groupHomologyIso C n P').inv`, the mid-complex
connecting map `δMid := (midShortComplex_shortExact S₀ hS₀).δ` intertwines with the standard
group-homology connecting map:

  `δMid i j hij ≫ FB S₀.X₁ j = FB S₀.X₃ i ≫ groupHomology.δ hS₀ i j hij`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
theorem groupHomologyIso_resBarResolution_naturality_δ
    {S₀ : ShortComplex (Rep k S)} (hS₀ : S₀.ShortExact) (i j : ℕ) (hij : j + 1 = i) :
    (midShortComplex_shortExact S₀ hS₀).δ i j hij
        ≫ (groupHomologyIso S₀.X₁ j (resBarResolution S)).inv
      = (groupHomologyIso S₀.X₃ i (resBarResolution S)).inv
        ≫ groupHomology.δ hS₀ i j hij := by
  have hnat := HomologicalComplex.HomologySequence.δ_naturality
    (fbShortComplexHom S S₀) (midShortComplex_shortExact S₀ hS₀)
    (groupHomology.map_chainsFunctor_shortExact hS₀) i j hij
  -- `δ_naturality` gives `δMid ≫ homologyMap τ₁ = homologyMap τ₃ ≫ δ`; turn each
  -- `FB = (groupHomologyIso · P').inv` back into `homologyMap (barCompChainMap ·)`
  -- (`barCompChainMap_homologyMap`) so the goal matches `hnat` (τ = barCompChainMap by `rfl`).
  rw [← barCompChainMap_homologyMap, ← barCompChainMap_homologyMap]
  exact hnat

end ContinuousCohomology
