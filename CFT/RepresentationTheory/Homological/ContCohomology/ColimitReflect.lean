/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayerCocone

public import CFT.RepresentationTheory.Homological.ContCohomology.ColimitBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.DiscreteHomogeneousCochains

public import CFT.RepresentationTheory.Homological.ContCohomology.DiscreteHomology


/-!
# Part 7: reflecting the finite-layer colimit from `ModuleCat` to `TopModuleCat`

The final-assembly task `profinite-cohom-1-2-1-3` must prove
`isColimit_finiteLayerCocone`, i.e. that `finiteLayerCocone A n` — a cocone in
**`TopModuleCat k`** — is a colimit. The two inputs it has (the `ModuleCat`-level
homology colimit and the homology bridge isos of `ColimitBridge.lean`) only
provide a colimit of `(forgetTopModuleCat k).mapCocone (finiteLayerCocone A n)`
in **`ModuleCat k`**. To conclude the colimit in `TopModuleCat k` one must
**reflect** the colimit through `forget₂ (TopModuleCat k) (ModuleCat k)`.

The forgetful functor does *not* reflect colimits in general. The reflection is
valid here precisely because the coefficients are **discrete** (`IsDiscrete A`),
so — over the profinite group `G` and each finite quotient `G ⧸ U` — the
continuous-cohomology objects carry the *discrete* topology. On discrete objects
`forget₂` is fully faithful (every module map between discrete topological
modules is continuous) and the colimit topology coincides with the discrete one.

## Main results

* `discreteTopology_continuousCohomology_discreteModel` — over a profinite group
  the continuous cohomology of a discrete model is discrete.
* `isColimit_finiteLayerCocone_of_forget` — the reflection step: a `ModuleCat`
  colimit of `(forgetTopModuleCat k).mapCocone (finiteLayerCocone A n)` reflects
  to a `TopModuleCat` colimit of `finiteLayerCocone A n`.

-- blueprint.tex profinite-cohom:colim (reflection of the finite-layer colimit)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep ContinuousCohomology

universe u v w

/-- The colimit (coinduced) topology on `TopModuleCat.coinduced f` is discrete
whenever the scalar ring and every source object `X i` is discrete.

The coinduced topology is
`sInf { t | ContinuousSMul ∧ ContinuousAdd ∧ ∀ i, coinduced (fᵢ) τᵢ ≤ t }`.
Each `τᵢ = ⊥`, so `coinduced (fᵢ) ⊥ = ⊥ ≤ ⊥`; and with the discrete topology on
the apex module both `ContinuousSMul` and `ContinuousAdd` hold (the ring is
discrete too, so `k × M` is discrete). Hence `⊥` lies in the set and the
infimum is `⊥`. -/
theorem TopModuleCat.discreteTopology_coinduced {R : Type u} [Ring R]
    [TopologicalSpace R] [DiscreteTopology R] {M : ModuleCat.{v} R} {ι : Type w}
    {X : ι → TopModuleCat.{v} R} (f : ∀ i, (X i).toModuleCat ⟶ M)
    (hX : ∀ i, DiscreteTopology (X i)) :
    DiscreteTopology (TopModuleCat.coinduced f) := by
  refine ⟨le_antisymm ?_ bot_le⟩
  have hmem : (⊥ : TopologicalSpace M) ∈ { t : TopologicalSpace M |
      @ContinuousSMul R M _ _ t ∧ @ContinuousAdd M t _ ∧
      ∀ i, (X i).topologicalSpace.coinduced (f i) ≤ t } := by
    let _ : TopologicalSpace M := ⊥
    have : DiscreteTopology M := ⟨rfl⟩
    refine ⟨⟨continuous_of_discreteTopology⟩, ⟨continuous_of_discreteTopology⟩, ?_⟩
    intro i
    rw [@DiscreteTopology.eq_bot _ (X i).topologicalSpace (hX i), coinduced_bot]
  exact sInf_le hmem

namespace ContinuousCohomology

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G)

omit [DiscreteTopology k] in
/-- **Discreteness of continuous cohomology of a discrete representation.**

Over a compact topological group `H`, the continuous cohomology `Hⁿ_cont(H, X)` of a
topological representation `X` whose carrier is discrete carries the discrete topology:
every term `TopRep.resolutionX X m = C(H, …, C(H, X))` of the coinduction resolution is
discrete (induction on `m`, `ContinuousMap.discreteTopology_continuousMap`), so is its
subspace `(TopRep.homogeneousCochains X).X n` of invariants, and homology of a complex that
is discrete in the relevant degree is discrete (`discreteTopology_homology_of_discrete`).

The common engine of `discreteTopology_continuousCohomology_discreteModel` (at `port-source`
the finite layers were definitionally discrete models; on Mathlib's `TopRep` API they are
`(relInvariantsFunctor k U).obj (discreteModel A)`, discrete but not a `discreteModel`). -/
-- blueprint.tex profinite-cohom:colim (discreteness of Hⁿ_cont of a discrete coefficient)
theorem discreteTopology_continuousCohomology_of_discrete
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (X : TopRep.{u} k H) [DiscreteTopology X] (n : ℕ) :
    DiscreteTopology (continuousCohomology n X) := by
  have hres : ∀ m, DiscreteTopology (TopRep.resolutionX X m : Type u) := by
    intro m
    induction m with
    | zero => assumption
    | succ m ih => exact ContinuousMap.discreteTopology_continuousMap
  have := hres (n + 1)
  have : DiscreteTopology ((TopRep.homogeneousCochains X).X n : Type u) :=
    (inferInstance : DiscreteTopology (TopRep.resolutionX X (n + 1)).ρ.invariants)
  exact discreteTopology_homology_of_discrete _ n

/-- **Discreteness of continuous cohomology of a discrete model.**

Over a profinite group `H` (compact, totally disconnected topological group) the
continuous cohomology `Hⁿ_cont(H, B)` of the *discrete* model of a representation
`B` carries the discrete topology: every continuous cochain out of the profinite
`Hⁿ` into a discrete module is locally constant, so the cochain modules — and
hence their subquotient homology — are discrete
(`discreteTopology_continuousCohomology_of_discrete`). -/
-- blueprint.tex profinite-cohom:colim (discreteness of Hⁿ_cont of a discrete model)
theorem discreteTopology_continuousCohomology_discreteModel
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H] (B : Rep.{u} k H) (n : ℕ) :
    DiscreteTopology (continuousCohomology n (discreteModel B)) :=
  discreteTopology_continuousCohomology_of_discrete (discreteModel B) n

/-- The apex of `finiteLayerCocone A n`, namely `Hⁿ_cont(G, A)` for a discrete
`A`, carries the discrete topology. Immediate from
`discreteTopology_continuousCohomology_discreteModel` at `H = G`, `B = A`. -/
-- blueprint.tex profinite-cohom:colim (apex of the finite-layer cocone is discrete)
theorem discreteTopology_finiteLayerCocone_pt (n : ℕ) :
    DiscreteTopology ((finiteLayerCocone A n).pt) :=
  discreteTopology_continuousCohomology_discreteModel A n

omit [TotallyDisconnectedSpace G] in
/-- Each finite-layer object `Hⁿ_cont(G ⧸ U, A^U)` carries the discrete topology.
The layer coefficient `(relInvariantsFunctor k U).obj (discreteModel A)` is a subspace of
the discrete `discreteModel A` and `G ⧸ U` is compact, so
`discreteTopology_continuousCohomology_of_discrete` applies. (At `port-source` the layer was
by definition the discrete model of `fixedRep A U` and the proof cited
`discreteTopology_continuousCohomology_discreteModel`; see `relInvariantsDiscreteModelIso`.) -/
-- blueprint.tex profinite-cohom:colim (finite-layer objects are discrete)
theorem discreteTopology_finiteLayerSystemCont_obj (n : ℕ)
    (U : (OpenNormalSubgroup G)ᵒᵖ) :
    DiscreteTopology ((finiteLayerSystemCont A n).obj U) :=
  discreteTopology_continuousCohomology_of_discrete
    ((TopRep.relInvariantsFunctor k (U.unop : Subgroup G)).obj (discreteModel A)) n

omit [TotallyDisconnectedSpace G] in
/-- The apex of `TopModuleCat.ofCocone ((forgetTopModuleCat k).mapCocone
(finiteLayerCocone A n))` — the finite-layer cocone re-topologised with the
colimit (coinduced) topology — is discrete.

Since every finite-layer object is discrete
(`discreteTopology_finiteLayerSystemCont_obj`), the coinduced topology on the
apex is `⊥`: the discrete topology is a topological-module topology through which
each (automatically continuous) leg factors, and it is the finest such, so it is
the coinduced infimum (`TopModuleCat.discreteTopology_coinduced`). -/
-- blueprint.tex profinite-cohom:colim (colimit topology of discrete layers is discrete)
theorem discreteTopology_ofCocone_finiteLayer (n : ℕ) :
    DiscreteTopology
      (TopModuleCat.ofCocone
        ((forgetTopModuleCat k).mapCocone (finiteLayerCocone A n))).pt :=
  TopModuleCat.discreteTopology_coinduced _
    (fun U => discreteTopology_finiteLayerSystemCont_obj A n U)

/-- **Reflection of the finite-layer colimit through the forgetful functor.**

Given a `ModuleCat k` colimit of `(forgetTopModuleCat k).mapCocone
(finiteLayerCocone A n)`, the cocone `finiteLayerCocone A n` is a colimit in
`TopModuleCat k`.

`TopModuleCat.isColimit` upgrades the `ModuleCat` colimit to a colimit of
`TopModuleCat.ofCocone …`, the finite-layer cocone equipped with the coinduced
colimit topology. Because the coefficients are discrete, both that coinduced
apex (`discreteTopology_ofCocone_finiteLayer`) and the actual apex
`Hⁿ_cont(G, A)` (`discreteTopology_finiteLayerCocone_pt`) are discrete, so the
identity linear map between them is a homeomorphism; this identifies the two
cocones and transports the colimit property. -/
-- blueprint.tex profinite-cohom:colim (forget₂ reflects the finite-layer colimit)
noncomputable def isColimit_finiteLayerCocone_of_forget (n : ℕ)
    (hc : IsColimit ((forgetTopModuleCat k).mapCocone (finiteLayerCocone A n))) :
    IsColimit (finiteLayerCocone A n) := by
  haveI := discreteTopology_finiteLayerCocone_pt A n
  haveI := discreteTopology_ofCocone_finiteLayer A n
  refine (TopModuleCat.isColimit hc).ofIsoColimit (Cocone.ext ?_ ?_)
  · exact TopModuleCat.ofIso
      { toLinearEquiv :=
          LinearEquiv.refl k
            (TopModuleCat.ofCocone
              ((forgetTopModuleCat k).mapCocone (finiteLayerCocone A n))).pt
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }
  · intro U
    ext x
    rfl

end ContinuousCohomology
