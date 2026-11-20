/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Functoriality
public import CFT.RepresentationTheory.Homological.ContCohomology.Inflation
public import CFT.Topology.Algebra.Group.Quotient

/-!
# Part 7: the continuous inflation maps

For a normal subgroup `S ◁ G` and a topological `G`-representation `X`, the invariants `X^S`
form a topological `G ⧸ S`-representation `(relInvariantsFunctor k S).obj X`, with the subspace
topology (Mathlib #41545, staged in upstream).  Pulling a continuous cochain back along
`G ↠ G ⧸ S` and composing with the inclusion `X^S ↪ X` (`inflιapp`) gives the inflation

  `Hⁿ_cont(G ⧸ S, X^S) ⟶ Hⁿ_cont(G, X)`   (`continuousInf`),

and, for `V ≤ U`, pulling back along `G ⧸ V ↠ G ⧸ U` (`QuotientTopGroup.map`, our continuous twin
of `QuotientGroup.map`, staged next to #41545's `QuotientTopGroup.mk`) with the inclusion
`X^U ↪ X^V` gives the layer-to-layer inflation

  `Hⁿ_cont(G ⧸ U, X^U) ⟶ Hⁿ_cont(G ⧸ V, X^V)`   (`continuousInflationMap`).

Both are Mathlib's `ContinuousCohomology.map φ f n` of a continuous group homomorphism `φ` and a
coefficient morphism `f : res φ _ ⟶ _`, just as the discrete inflation
`groupCohomology.infNatTrans` is `groupCohomology.map` of `QuotientGroup.mk'` and
`quotientToInvariants_lift`; `continuousInf` is #41545's `inflApp` in that spelling (the two
agree by #41539's `ResMap_eq`).  Each functoriality statement is `ContinuousCohomology.map_comp`
followed by the staged `ContinuousCohomology.map_congr`, which compares the coefficient
morphisms through their underlying continuous linear maps.

Nothing here needs the subgroups to be open or the representation to be discrete: the
finite-layer system of `FiniteLayerCocone.lean` specialises to open normal subgroups and to
`discreteModel A`.

## Main definitions

* `coeffInfl X h` — the `G ⧸ V`-equivariant inclusion `X^U ↪ X^V` for `V ≤ U`.
* `continuousInf X n S` — the inflation `Hⁿ_cont(G ⧸ S, X^S) ⟶ Hⁿ_cont(G, X)`.
* `continuousInflationMap X n h` — the layer-to-layer inflation.

## Main results

* `continuousInflationMap_refl`, `continuousInflationMap_comp` — the layer-to-layer inflations
  form a functor on the poset of normal subgroups.
* `continuousInflationMap_comp_continuousInf` — the `continuousInf` maps form a cocone over
  that functor.

-- blueprint.tex profinite-cohom:colim (group-pullback / inflation of cochains)
-/

@[expose] public section

open CategoryTheory TopRep

namespace ContinuousCohomology

universe u

variable {k G : Type u} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]

-- `.{u}` is load-bearing: with the carrier universe left polymorphic, `finiteLayerSystemCont`
-- (`FiniteLayerCocone.lean`) costs about 1.2e9 heartbeats instead of 5e5.
variable (X : TopRep.{u} k G)

/-- The `G ⧸ V`-equivariant coefficient inclusion `X^U ↪ X^V` for normal `V ≤ U`: a morphism
of topological `G ⧸ V`-representations from the restriction of `X^U` along
`QuotientTopGroup.map V U (.id G) h : G ⧸ V ↠ G ⧸ U` to `X^V`.

`@[implicit_reducible]`: a transparent wrapper — `TopRep.ofHom` of the codomain restriction of
the subspace inclusion `X^U ↪ X`, with the intertwining a `Prop` side goal; consumers read
`(coeffInfl X h).hom x` as `x` in `X` without a transparency seam. -/
-- blueprint.tex profinite-cohom:colim (coefficient inclusion `A^U ↪ A^V`)
@[implicit_reducible]
def coeffInfl {V U : Subgroup G} [V.Normal] [U.Normal] (h : V ≤ U) :
    res (QuotientTopGroup.map V U (.id G) h) ((relInvariantsFunctor k U).obj X) ⟶
      (relInvariantsFunctor k V).obj X :=
  ofHom ⟨(Submodule.subtypeL _).codRestrict _ fun x n hn => x.property n (h hn),
    fun g => QuotientGroup.induction_on g fun _ => rfl⟩

/-- The coefficient inclusion `X^S ↪ X` of #41545, `inflιapp S X`, retyped over the coercion
`↑(QuotientTopGroup.mk S)` that `ContinuousCohomology.map` elaborates.  The two `res` spellings
are defeq, but keyed matching (`rw`, `simp`) cannot cross them; with this spelling Mathlib's
`map` lemmas apply to `continuousInf` directly. -/
-- blueprint.tex profinite-cohom:colim (coefficient inclusion `A^U ↪ A`)
abbrev coeffInf (S : Subgroup G) [S.Normal] :
    res (QuotientTopGroup.mk S) ((relInvariantsFunctor k S).obj X) ⟶ X :=
  inflιapp S X

variable [IsTopologicalGroup G] (n : ℕ)

/-- **Inflation** `Hⁿ_cont(G ⧸ S, X^S) ⟶ Hⁿ_cont(G, X)` for a normal subgroup `S`: the
group-pullback along `G ↠ G ⧸ S` together with the coefficient inclusion `X^S ↪ X`, passed to
cohomology.  The continuous twin of `groupCohomology.infNatTrans`, with the same data.  An
`abbrev`, like Mathlib's `map` itself, so that the `map` lemmas apply through it. -/
-- blueprint.tex foundations:inf / profinite-cohom:colim (canonical map to Hⁿ(G,A))
noncomputable abbrev continuousInf (S : Subgroup G) [S.Normal] :
    continuousCohomology n ((relInvariantsFunctor k S).obj X) ⟶ continuousCohomology n X :=
  ContinuousCohomology.map (QuotientTopGroup.mk S) (coeffInf X S) n

/-- **Layer-to-layer inflation** `Hⁿ_cont(G ⧸ U, X^U) ⟶ Hⁿ_cont(G ⧸ V, X^V)` for normal
`V ≤ U`: the group-pullback along `G ⧸ V ↠ G ⧸ U` together with the coefficient inclusion
`X^U ↪ X^V`, passed to cohomology. -/
-- blueprint.tex profinite-cohom:colim (inflation Hⁿ(G/U,A^U) → Hⁿ(G/V,A^V))
noncomputable abbrev continuousInflationMap {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) :
    continuousCohomology n ((relInvariantsFunctor k U).obj X) ⟶
      continuousCohomology n ((relInvariantsFunctor k V).obj X) :=
  ContinuousCohomology.map (QuotientTopGroup.map V U (.id G) h) (coeffInfl X h) n

/-- Inflation along `U ≤ U` is the identity. -/
-- blueprint.tex profinite-cohom:colim (the inflation system is a functor)
theorem continuousInflationMap_refl (U : Subgroup G) [U.Normal] :
    continuousInflationMap X n (le_refl U) = 𝟙 _ := by
  rw [← ContinuousCohomology.map_id]
  exact ContinuousCohomology.map_congr (by ext ⟨_⟩; rfl) (by ext; rfl) n

/-- Inflation is compatible with composition: inflating `U → V` then `V → W` agrees with
inflating `U → W` directly. -/
-- blueprint.tex profinite-cohom:colim (the inflation system is a functor)
-- blueprint.tex profinite-cohom:colim (the quotient projections compose)
-- blueprint.tex profinite-cohom:colim (coefficient inclusions compose)
theorem continuousInflationMap_comp {W V U : Subgroup G} [W.Normal] [V.Normal] [U.Normal]
    (h₁ : V ≤ U) (h₂ : W ≤ V) :
    continuousInflationMap X n h₁ ≫ continuousInflationMap X n h₂ =
      continuousInflationMap X n (h₂.trans h₁) := by
  rw [← ContinuousCohomology.map_comp]
  exact ContinuousCohomology.map_congr (by ext ⟨_⟩; rfl) (by ext; rfl) n

/-- **Cocone compatibility** of the inflation tower: for normal `V ≤ U`, inflating from the
`U`-layer to the `V`-layer and then to `Hⁿ_cont(G, X)` is the inflation from the `U`-layer. -/
-- blueprint.tex profinite-cohom:colim (the continuousInf maps form a cocone)
-- blueprint.tex profinite-cohom:colim (coefficient inclusions compose)
theorem continuousInflationMap_comp_continuousInf {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) :
    continuousInflationMap X n h ≫ continuousInf X n V = continuousInf X n U := by
  rw [← ContinuousCohomology.map_comp]
  exact ContinuousCohomology.map_congr (by ext; rfl) (by ext; rfl) n

end ContinuousCohomology
