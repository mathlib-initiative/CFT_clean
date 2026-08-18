/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.TopologicalModels
import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality

/-!
# Part 7: the continuous inflation maps

For an open normal subgroup `U ◁ G` the quotient `G ⧸ U` is finite discrete, and
the fixed submodule `A^U` is a discrete `G ⧸ U`-module (`fixedRepTop`). Pulling a
continuous cochain back along `G ↠ G ⧸ U` and composing with the coefficient
inclusion `A^U ↪ A` gives the canonical map

  `Hⁿ_cont(G ⧸ U, A^U) ⟶ Hⁿ_cont(G, A)`   (`continuousInf`),

and pulling back along `G ⧸ V ↠ G ⧸ U` with the inclusion `A^U ↪ A^V` gives the
finite-layer inflation

  `Hⁿ_cont(G ⧸ U, A^U) ⟶ Hⁿ_cont(G ⧸ V, A^V)`   (`continuousInflationMap`).

Both are instances of Mathlib's `ContinuousCohomology.map φ f n`, the map on
continuous cohomology induced by a continuous group homomorphism `φ : H →ₜ* G`
together with a morphism of topological `H`-representations `f : res φ X ⟶ Y`.
So this module only has to supply the two *coefficient* morphisms `coeffInf` and
`coeffInfl` and record the resulting functoriality; the group-pullback machinery
itself (the iterated pullback of the homogeneous-cochain resolution, its
chain-map property, and functoriality in both the group and the coefficient) is
`ContinuousCohomology.resolutionMap` / `cochainsMap` / `map` upstream.

## Main definitions

* `coeffInf A U` — the `G`-equivariant inclusion `A^U ↪ A`, as a morphism
  `res (G ↠ G ⧸ U) (A^U) ⟶ A` of topological `G`-representations.
* `coeffInfl A h` — the `G ⧸ V`-equivariant inclusion `A^U ↪ A^V` for `V ≤ U`.
* `continuousInf A n U` — the canonical map `Hⁿ_cont(G ⧸ U, A^U) ⟶ Hⁿ_cont(G, A)`.
* `continuousInflationMap A n h` — the finite-layer inflation.

## Main results

* `continuousInflationMap_refl`, `continuousInflationMap_comp` — the inflation
  maps form a functor on the poset of open normal subgroups.
* `continuousInflationMap_comp_continuousInf` — the `continuousInf` maps form a
  cocone over that system.

-- blueprint.tex profinite-cohom:colim (group-pullback / inflation of cochains)
-- -/

open CategoryTheory TopRep ContRepresentation

namespace CFT.ProfiniteCohomology

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section QuotientMaps

/-- The quotient projection `G ⧸ V ↠ G ⧸ U` for `V ≤ U` (both normal), as a
group homomorphism. -/
@[reducible] noncomputable def quotQuotMap {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) : G ⧸ V →* G ⧸ U :=
  QuotientGroup.map V U (MonoidHom.id G) (by simpa using h)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Transitivity of the quotient projections: for `W ≤ V ≤ U` (all normal),
`quotQuotMap (h₂.trans h₁) = (quotQuotMap h₁).comp (quotQuotMap h₂)`. -/
-- blueprint.tex profinite-cohom:colim (the quotient projections compose)
lemma quotQuotMap_comp {W V U : Subgroup G} [W.Normal] [V.Normal] [U.Normal]
    (h₁ : V ≤ U) (h₂ : W ≤ V) :
    quotQuotMap (h₂.trans h₁) = (quotQuotMap h₁).comp (quotQuotMap h₂) := by
  refine MonoidHom.ext fun x => ?_
  induction x using QuotientGroup.induction_on with
  | _ g => rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- `quotQuotMap` along `U ≤ U` is the identity. -/
lemma quotQuotMap_refl {U : Subgroup G} [U.Normal] :
    quotQuotMap (le_refl U) = MonoidHom.id (G ⧸ U) := by
  refine MonoidHom.ext fun x => ?_
  induction x using QuotientGroup.induction_on with
  | _ g => rfl

/-- The quotient of `G` by an open normal subgroup is discrete. -/
instance discreteQuotient (U : OpenNormalSubgroup G) :
    DiscreteTopology (G ⧸ (U : Subgroup G)) :=
  QuotientGroup.discreteTopology_iff.mpr U.toOpenSubgroup.isOpen'

/-- `G ↠ G ⧸ U`, packaged as a continuous group homomorphism. -/
noncomputable def quotHom (U : OpenNormalSubgroup G) : G →ₜ* (G ⧸ (U : Subgroup G)) where
  toMonoidHom := QuotientGroup.mk' (U : Subgroup G)
  continuous_toFun := QuotientGroup.continuous_mk

/-- `G ⧸ V ↠ G ⧸ U` for `V ≤ U`, packaged as a continuous group homomorphism. -/
noncomputable def quotQuotHom {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    (G ⧸ (V : Subgroup G)) →ₜ* (G ⧸ (U : Subgroup G)) where
  toMonoidHom := quotQuotMap h
  continuous_toFun := continuous_of_discreteTopology

end QuotientMaps

section Coefficients

/-- The `G`-equivariant coefficient inclusion `A^U ↪ A`: a morphism of topological
`G`-representations from the restriction of `A^U` along `G ↠ G ⧸ U` to the
discrete model of `A`. Its underlying map is the submodule inclusion of the fixed
points; equivariance holds because a `U`-fixed vector is moved by `g` in the same
way whether one acts through `G` or through `G ⧸ U`. -/
-- blueprint.tex profinite-cohom:colim (coefficient inclusion `A^U ↪ A`)
noncomputable def coeffInf (A : Rep k G) (U : OpenNormalSubgroup G) :
    TopRep.res (QuotientGroup.mk' (U : Subgroup G)) (fixedRepTop A U) ⟶ discreteModel A :=
  letI : TopologicalSpace A := ⊥
  haveI : DiscreteTopology A := ⟨rfl⟩
  haveI : ContinuousAdd A := ⟨continuous_of_discreteTopology⟩
  haveI : ContinuousNeg A := ⟨continuous_of_discreteTopology⟩
  haveI : IsTopologicalAddGroup A := ⟨⟩
  haveI : ContinuousSMul k A := ⟨continuous_of_discreteTopology⟩
  letI : TopologicalSpace (Rep.quotientToInvariants A (U : Subgroup G)) := ⊥
  haveI : DiscreteTopology (Rep.quotientToInvariants A (U : Subgroup G)) := ⟨rfl⟩
  haveI : ContinuousAdd (Rep.quotientToInvariants A (U : Subgroup G)) :=
    ⟨continuous_of_discreteTopology⟩
  haveI : ContinuousNeg (Rep.quotientToInvariants A (U : Subgroup G)) :=
    ⟨continuous_of_discreteTopology⟩
  haveI : IsTopologicalAddGroup (Rep.quotientToInvariants A (U : Subgroup G)) := ⟨⟩
  haveI : ContinuousSMul k (Rep.quotientToInvariants A (U : Subgroup G)) :=
    ⟨continuous_of_discreteTopology⟩
  TopRep.ofHom
    { toContinuousLinearMap :=
        { toLinearMap := Submodule.subtype _
          cont := continuous_of_discreteTopology }
      isIntertwining' := fun g => by
        refine ContinuousLinearMap.ext fun x => ?_
        rfl }

/-- The `G ⧸ V`-equivariant coefficient inclusion `A^U ↪ A^V` for `V ≤ U`: a
morphism of topological `G ⧸ V`-representations from the restriction of `A^U`
along `G ⧸ V ↠ G ⧸ U` to `A^V`. Its underlying map is the monotone inclusion of
fixed submodules. -/
-- blueprint.tex profinite-cohom:colim (coefficient inclusion `A^U ↪ A^V`)
noncomputable def coeffInfl (A : Rep k G) {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    TopRep.res (quotQuotMap h) (fixedRepTop A U) ⟶ fixedRepTop A V :=
  letI : TopologicalSpace (Rep.quotientToInvariants A (U : Subgroup G)) := ⊥
  haveI : DiscreteTopology (Rep.quotientToInvariants A (U : Subgroup G)) := ⟨rfl⟩
  haveI : ContinuousAdd (Rep.quotientToInvariants A (U : Subgroup G)) :=
    ⟨continuous_of_discreteTopology⟩
  haveI : ContinuousNeg (Rep.quotientToInvariants A (U : Subgroup G)) :=
    ⟨continuous_of_discreteTopology⟩
  haveI : IsTopologicalAddGroup (Rep.quotientToInvariants A (U : Subgroup G)) := ⟨⟩
  haveI : ContinuousSMul k (Rep.quotientToInvariants A (U : Subgroup G)) :=
    ⟨continuous_of_discreteTopology⟩
  letI : TopologicalSpace (Rep.quotientToInvariants A (V : Subgroup G)) := ⊥
  haveI : DiscreteTopology (Rep.quotientToInvariants A (V : Subgroup G)) := ⟨rfl⟩
  haveI : ContinuousAdd (Rep.quotientToInvariants A (V : Subgroup G)) :=
    ⟨continuous_of_discreteTopology⟩
  haveI : ContinuousNeg (Rep.quotientToInvariants A (V : Subgroup G)) :=
    ⟨continuous_of_discreteTopology⟩
  haveI : IsTopologicalAddGroup (Rep.quotientToInvariants A (V : Subgroup G)) := ⟨⟩
  haveI : ContinuousSMul k (Rep.quotientToInvariants A (V : Subgroup G)) :=
    ⟨continuous_of_discreteTopology⟩
  TopRep.ofHom
    { toContinuousLinearMap :=
        { toLinearMap := Submodule.inclusion (invariants_comp_subtype_mono (A := A) h)
          cont := continuous_of_discreteTopology }
      isIntertwining' := fun g => by
        refine ContinuousLinearMap.ext fun x => ?_
        refine QuotientGroup.induction_on g fun g => ?_
        rfl }

omit [IsTopologicalGroup G] in
/-- **Compatibility of the coefficient inclusions.** The composite `A^U ↪ A^V ↪ A`
equals the direct inclusion `A^U ↪ A`: both underlying maps are the submodule
inclusion of the `U`-fixed points into `A`. -/
-- blueprint.tex profinite-cohom:colim (coefficient inclusions compose)
lemma coeffInfl_res_comp_coeffInf (A : Rep k G) {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    (TopRep.resFunctor (QuotientGroup.mk' (V : Subgroup G))).map (coeffInfl A h) ≫
        coeffInf A V = coeffInf A U := by
  ext x
  rfl

omit [DiscreteTopology k] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Two coefficient morphisms restricted along *propositionally equal* group
homomorphisms are `HEq` as soon as they agree pointwise.  Stating it with the two
homomorphisms as variables is what makes `subst` available, which is why this avoids
having to compute `eqToHom` on elements. -/
lemma heq_of_res_eq {H : Type u} [Group H] {X : TopRep k G} {Y : TopRep k H}
    {φ ψ : H →* G} (e : φ = ψ)
    (f : TopRep.res φ X ⟶ Y) (g : TopRep.res ψ X ⟶ Y)
    (hfg : ∀ x : X.V, f.hom.toContinuousLinearMap x = g.hom.toContinuousLinearMap x) :
    f ≍ g := by
  subst e
  exact heq_of_eq (TopRep.hom_ext (ContIntertwiningMap.toContinuousLinearMap_injective
    (ContinuousLinearMap.ext hfg)))

omit [IsTopologicalGroup G] in
/-- The coefficient inclusion along `U ≤ U` is the identity — modulo the fact that
`quotQuotMap (le_refl U)` is only *propositionally* the identity. -/
lemma coeffInfl_refl_heq (A : Rep k G) (U : OpenNormalSubgroup G) :
    coeffInfl A (le_refl (U : Subgroup G)) ≍ 𝟙 (fixedRepTop A U) :=
  heq_of_res_eq quotQuotMap_refl _ _ fun _ => rfl

omit [IsTopologicalGroup G] in
/-- **Transitivity of the coefficient inclusions.** For `W ≤ V ≤ U` open normal, the
pullback along `G ⧸ W ↠ G ⧸ V` of `A^U ↪ A^V`, followed by `A^V ↪ A^W`, is `A^U ↪ A^W`
— modulo reconciling `quotQuotMap (h₂.trans h₁)` with `quotQuotMap h₁ ∘ quotQuotMap h₂`. -/
-- blueprint.tex profinite-cohom:colim (coefficient inclusions compose)
lemma coeffInfl_comp_heq (A : Rep k G) {W V U : OpenNormalSubgroup G}
    (h₁ : (V : Subgroup G) ≤ (U : Subgroup G))
    (h₂ : (W : Subgroup G) ≤ (V : Subgroup G)) :
    (TopRep.resFunctor (quotQuotMap h₂)).map (coeffInfl A h₁) ≫ coeffInfl A h₂
      ≍ coeffInfl A (h₂.trans h₁) :=
  heq_of_res_eq (quotQuotMap_comp h₁ h₂).symm _ _ fun _ => rfl

end Coefficients

section InflationMaps

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

omit [DiscreteTopology k] in
/-- Congruence for `ContinuousCohomology.map` along a *propositional* equality of the
continuous group homomorphism.  The coefficient morphisms live in types that mention
it, so they are compared with `HEq`. -/
lemma map_congr {X : TopRep k G} {Y : TopRep k H} {φ ψ : H →ₜ* G} (e : φ = ψ)
    (f : TopRep.res (φ : H →* G) X ⟶ Y) (g : TopRep.res (ψ : H →* G) X ⟶ Y)
    (hfg : f ≍ g) (n : ℕ) :
    ContinuousCohomology.map φ f n = ContinuousCohomology.map ψ g n := by
  subst e
  obtain rfl : f = g := eq_of_heq hfg
  rfl

variable (A : Rep k G) (n : ℕ)

/-- **The canonical map to continuous cohomology of `G`** (the finite-layer cocone
map): the group-pullback along `G ↠ G ⧸ U` together with the coefficient
inclusion `A^U ↪ A`, passed to cohomology. -/
-- blueprint.tex foundations:inf / profinite-cohom:colim (canonical map to Hⁿ(G,A))
noncomputable def continuousInf (U : OpenNormalSubgroup G) :
    continuousCohomology n (fixedRepTop A U) ⟶ continuousCohomology n (discreteModel A) :=
  ContinuousCohomology.map (quotHom U) (coeffInf A U) n

/-- **Finite-layer continuous inflation** `Hⁿ_cont(G ⧸ U, A^U) ⟶ Hⁿ_cont(G ⧸ V, A^V)`
for `V ≤ U` (both open normal): the group-pullback along `G ⧸ V ↠ G ⧸ U` together
with the coefficient inclusion `A^U ↪ A^V`, passed to cohomology. -/
-- blueprint.tex profinite-cohom:colim (inflation Hⁿ(G/U,A^U) → Hⁿ(G/V,A^V))
noncomputable def continuousInflationMap {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    continuousCohomology n (fixedRepTop A U) ⟶ continuousCohomology n (fixedRepTop A V) :=
  ContinuousCohomology.map (quotQuotHom h) (coeffInfl A h) n

/-- Inflation along `U ≤ U` is the identity. -/
-- blueprint.tex profinite-cohom:colim (the inflation system is a functor)
theorem continuousInflationMap_refl (U : OpenNormalSubgroup G) :
    continuousInflationMap A n (le_refl (U : Subgroup G)) = 𝟙 _ := by
  have hφ : quotQuotHom (le_refl (U : Subgroup G))
      = ContinuousMonoidHom.id (G ⧸ (U : Subgroup G)) := by
    ext x
    induction x using QuotientGroup.induction_on with
    | _ g => rfl
  rw [continuousInflationMap,
    map_congr hφ (coeffInfl A (le_refl (U : Subgroup G))) (𝟙 (fixedRepTop A U))
      (coeffInfl_refl_heq A U) n,
    ContinuousCohomology.map_id]

set_option maxHeartbeats 1600000 in
-- deep defeq check across the two quotient-map composites; measured >200000
-- /-- Inflation is compatible with composition: inflating `U → V` then `V → W`
-- agrees with inflating `U → W` directly. -/
-- blueprint.tex profinite-cohom:colim (the inflation system is a functor)
theorem continuousInflationMap_comp {W V U : OpenNormalSubgroup G}
    (h₁ : (V : Subgroup G) ≤ (U : Subgroup G))
    (h₂ : (W : Subgroup G) ≤ (V : Subgroup G)) :
    continuousInflationMap A n h₁ ≫ continuousInflationMap A n h₂ =
      continuousInflationMap A n (h₂.trans h₁) := by
  have hφ : (quotQuotHom h₁).comp (quotQuotHom h₂) = quotQuotHom (h₂.trans h₁) := by
    ext x
    induction x using QuotientGroup.induction_on with
    | _ g => rfl
  rw [continuousInflationMap, continuousInflationMap, continuousInflationMap,
    ← ContinuousCohomology.map_comp (quotQuotHom h₁) (quotQuotHom h₂)
      (coeffInfl A h₁) (coeffInfl A h₂)]
  -- `exact` (unlike `rw`) bridges the defeq between `resFunctor ↑(quotQuotHom h₂)` and
  -- `resFunctor (quotQuotMap h₂)`.
  exact map_congr hφ _ (coeffInfl A (h₂.trans h₁)) (coeffInfl_comp_heq A h₁ h₂) n

/-- **Cocone compatibility** of the continuous inflation tower: for `V ≤ U` (both
open normal), inflating from the `U`-layer to the `V`-layer and then applying the
canonical map to `Hⁿ_cont(G, A)` recovers the canonical `U`-layer map. -/
-- blueprint.tex profinite-cohom:colim (the continuousInf maps form a cocone)
theorem continuousInflationMap_comp_continuousInf {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    continuousInflationMap A n h ≫ continuousInf A n V = continuousInf A n U := by
  rw [continuousInflationMap, continuousInf, continuousInf,
    ← ContinuousCohomology.map_comp (quotQuotHom h) (quotHom V)
      (coeffInfl A h) (coeffInf A V)]
  exact congrArg (fun c => ContinuousCohomology.map ((quotQuotHom h).comp (quotHom V)) c n)
    (coeffInfl_res_comp_coeffInf A h)

end InflationMaps

end CFT.ProfiniteCohomology
