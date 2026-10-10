/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ResSylow


/-!
# Continuous finite-layer corestriction `g` (deliverable (a))

For a profinite `G`, a closed subgroup `Gₚ` (a pro-`p` Sylow in the intended
application), an open normal `V ⊴ G` and a degree `n`, this module transports the
abstract finite-layer corestriction `absCorLayer A Gₚ.toSubgroup V n`
(`FiniteLayerCoeffTrace.lean`) across the two finite-layer apex isomorphisms
`finiteLayerContApexIso` / `subgroupLayerContApexIso` (`ResSylow.lean`, both
instances of `finiteGroupCohomologyIso`) to a **continuous** finite-layer
corestriction

`continuousCorLayer A Gₚ V n : (target of continuousLayerRes) ⟶ Hⁿ_cont(G⧸V, A^V)`

and proves the composite identity

`continuousLayerRes A Gₚ.toSubgroup n V ≫ continuousCorLayer A Gₚ V n = m • 𝟙`,
`m = (interInV Gₚ.toSubgroup V).index * (corLayerSubgroup Gₚ.toSubgroup V).index
   = [V:Gₚ∩V]·[G⧸V:GₚV/V]`,

together with its applied form `∀ ξ, g (continuousLayerRes ξ) = m • ξ`.

Combined with `corLayer_index_prod_primeToP` (`ResSylow.lean`), which gives
`¬ p ∣ m` for a pro-`p` Sylow `Gₚ`, this is exactly deliverable (a): the
ingredient consumed by the transported finite-layer injectivity of
`continuousLayerRes` via `injective_on_primaryComponent_of_comp`
(`Foundations/SylowTransfer.lean`).

The transport is the standard conjugation
`g = iso_t.hom ≫ absCorLayer ≫ iso_s.inv`. Since the apex square
`continuousLayerRes_apex_square` (`ResSylow.lean`) identifies
`f = (forget) continuousLayerRes` with `layerRes` under the two apex isos
(`f ≫ iso_t.hom = iso_s.hom ≫ layerRes`), the two `iso_s` legs cancel and the
abstract identity `layerRes ≫ absCorLayer = m • 𝟙`
(`layerRes_comp_absCorLayer`) transports verbatim.

* `-- blueprint.tex foundations:cor-res (Cor. 1.21)`
* `-- blueprint.tex foundations:res-sylow (Prop)`
-/

@[expose] public section

open CategoryTheory Rep TopRep Representation groupCohomology TateCohomology

namespace ContinuousCohomology


universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

section CorSquare

variable (A : Rep k G) (Gₚ : ClosedSubgroup G) (V : OpenNormalSubgroup G) (n : ℕ)
  [Finite ((V : Subgroup G) ⧸ interInV Gₚ.toSubgroup (V : Subgroup G))]
  [Finite ((G ⧸ (V : Subgroup G)) ⧸ corLayerSubgroup Gₚ.toSubgroup (V : Subgroup G))]

/-- **The continuous finite-layer corestriction `g`** (deliverable (a)).

Conjugate the abstract corestriction `absCorLayer A Gₚ.toSubgroup V n` with the two
finite-layer apex isomorphisms `subgroupLayerContApexIso` / `finiteLayerContApexIso`
— both instances of `finiteGroupCohomologyIso`. Its domain is the (forgotten)
target apex of `continuousLayerRes A Gₚ.toSubgroup n V` and its codomain is the
(forgotten) source apex `Hⁿ_cont(G⧸V, A^V)`. -/
-- blueprint.tex foundations:cor-res (Cor. 1.21) — continuous finite-layer corestriction g
noncomputable def continuousCorLayer :
    (forgetTopModuleCat k).obj
        ((finiteLayerSystemCont (Rep.res Gₚ.toSubgroup.subtype A) n).obj
          ((restrictionIndexFunctor Gₚ.toSubgroup).obj (Opposite.op V))) ⟶
      (forgetTopModuleCat k).obj
        (continuousCohomology n
          ((relInvariantsFunctor k (V : Subgroup G)).obj (discreteModel A))) :=
  (subgroupLayerContApexIso A Gₚ V n).hom ≫
    absCorLayer A Gₚ.toSubgroup (V : Subgroup G) n ≫
    (finiteLayerContApexIso A V n).inv

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Composite corestriction identity, continuous form** (deliverable (a)).

`continuousLayerRes A Gₚ.toSubgroup n V` (forgotten) followed by the continuous
corestriction `continuousCorLayer` is multiplication by
`m = (interInV Gₚ.toSubgroup V).index * (corLayerSubgroup Gₚ.toSubgroup V).index`.
Obtained by transporting the abstract identity `layerRes ≫ absCorLayer = m • 𝟙`
(`layerRes_comp_absCorLayer`) across the apex square
`continuousLayerRes_apex_square`; the two `finiteLayerContApexIso` legs cancel. -/
-- blueprint.tex foundations:cor-res (Cor. 1.21) — g (continuousLayerRes ξ) = m • ξ
theorem continuousCorLayer_apply
    (ξ : (forgetTopModuleCat k).obj
        (continuousCohomology n
          ((relInvariantsFunctor k (V : Subgroup G)).obj (discreteModel A)))) :
    (continuousCorLayer A Gₚ V n)
        ((forgetTopModuleCat k).map (continuousLayerRes A Gₚ.toSubgroup n V) ξ)
      = ((interInV Gₚ.toSubgroup (V : Subgroup G)).index
            * (corLayerSubgroup Gₚ.toSubgroup (V : Subgroup G)).index) • ξ := by
  -- Auxiliary: an `ℕ`-multiple of the identity, applied.
  have hsmul : ∀ {X : ModuleCat k} (c : ℕ) (x : X), (c • 𝟙 X) x = c • x := by
    intro X c x; simp
  -- E1: the apex square, pointwise (both `≫` reduce definitionally to nested
  -- application, so the defeq junctions never surface).
  have E1 : (subgroupLayerContApexIso A Gₚ V n).hom
        ((forgetTopModuleCat k).map (continuousLayerRes A Gₚ.toSubgroup n V) ξ)
      = layerRes A Gₚ.toSubgroup (V : Subgroup G) n
          ((finiteLayerContApexIso A V n).hom ξ) :=
    ConcreteCategory.congr_hom (continuousLayerRes_apex_square A Gₚ V n) ξ
  -- E2: the abstract composite identity, pointwise.
  have E2 : ∀ y, (absCorLayer A Gₚ.toSubgroup (V : Subgroup G) n)
        ((layerRes A Gₚ.toSubgroup (V : Subgroup G) n) y)
      = ((interInV Gₚ.toSubgroup (V : Subgroup G)).index
          * (corLayerSubgroup Gₚ.toSubgroup (V : Subgroup G)).index) • y := by
    intro y
    have h := ConcreteCategory.congr_hom
      (layerRes_comp_absCorLayer A Gₚ.toSubgroup (V : Subgroup G) n) y
    rw [ConcreteCategory.comp_apply, hsmul] at h
    exact h
  -- E3: the source-side apex iso cancels.
  have E3 : (finiteLayerContApexIso A V n).inv
        ((finiteLayerContApexIso A V n).hom ξ) = ξ :=
    ConcreteCategory.congr_hom (finiteLayerContApexIso A V n).hom_inv_id ξ
  rw [continuousCorLayer, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, E1, E2,
    map_nsmul, E3]

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Composite corestriction identity, continuous form** (deliverable (a)).

`continuousLayerRes A Gₚ.toSubgroup n V` (forgotten) followed by the continuous
corestriction `continuousCorLayer` is multiplication by
`m = (interInV Gₚ.toSubgroup V).index * (corLayerSubgroup Gₚ.toSubgroup V).index`.
Element-wise this is `continuousCorLayer_apply`. -/
-- blueprint.tex foundations:cor-res (Cor. 1.21) — continuousLayerRes ≫ g = m • 𝟙
theorem continuousLayerRes_comp_continuousCorLayer :
    (forgetTopModuleCat k).map (continuousLayerRes A Gₚ.toSubgroup n V) ≫
        continuousCorLayer A Gₚ V n
      = ((interInV Gₚ.toSubgroup (V : Subgroup G)).index
            * (corLayerSubgroup Gₚ.toSubgroup (V : Subgroup G)).index)
          • 𝟙 ((forgetTopModuleCat k).obj
              (continuousCohomology n
                ((relInvariantsFunctor k (V : Subgroup G)).obj (discreteModel A)))) := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun ξ => ?_
  have h := continuousCorLayer_apply A Gₚ V n ξ
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul, ModuleCat.hom_id,
    LinearMap.smul_apply, LinearMap.id_apply]
  exact h

omit [T2Space G] [Finite ((V : Subgroup G) ⧸ interInV Gₚ.toSubgroup (V : Subgroup G))] in
/-- **Transported finite-layer injectivity on the `p`-primary component**
(deliverable (ii) of `foundations-13-3-4-2-4-1`). For a pro-`p` Sylow `Gₚ`, the
continuous finite-layer restriction `continuousLayerRes A Gₚ.toSubgroup n V`
(forgotten to `ModuleCat k`) is injective on the `p`-primary component of the
finite-layer continuous cohomology `Hⁿ_cont(G ⧸ V, A^V)`.

This is the continuous-cohomology analogue of `res_injOn_primaryComponent_of_open`
(`Foundations/Sylow.lean`), obtained by feeding the composite corestriction
identity `continuousCorLayer_apply` (`g (continuousLayerRes ξ) = m • ξ`) and the
prime-to-`p` fact `corLayer_index_prod_primeToP` (`¬ p ∣ m`, `ResSylow.lean`)
into `injective_on_primaryComponent_of_comp` (`Foundations/SylowTransfer.lean`).
SORRY-FREE. -/
-- blueprint.tex foundations:res-sylow (Prop) / foundations:cor-res (Cor. 1.21)
theorem continuousLayerRes_injOn_primaryComponent
    (p : ℕ) [Fact p.Prime] (hGₚ : TateCohomology.IsProSylow p Gₚ)
    [Finite ((V : Subgroup G) ⧸ Gₚ.toSubgroup.subgroupOf (V : Subgroup G))] :
    ∀ ξ ∈ AddCommGroup.primaryComponent
        ((forgetTopModuleCat k).obj
          (continuousCohomology n
            ((relInvariantsFunctor k (V : Subgroup G)).obj (discreteModel A)))) p,
      (forgetTopModuleCat k).map (continuousLayerRes A Gₚ.toSubgroup n V) ξ = 0 → ξ = 0 := by
  set f := (forgetTopModuleCat k).map (continuousLayerRes A Gₚ.toSubgroup n V) with hf
  set g := continuousCorLayer A Gₚ V n with hg
  have hcomp : ∀ ξ, g.hom (f.hom ξ)
      = ((interInV Gₚ.toSubgroup (V : Subgroup G)).index
          * (corLayerSubgroup Gₚ.toSubgroup (V : Subgroup G)).index) • ξ := by
    intro ξ
    have h := continuousCorLayer_apply A Gₚ V n ξ
    simpa [hf, hg] using h
  exact injective_on_primaryComponent_of_comp p
    f.hom.toAddMonoidHom g.hom.toAddMonoidHom hcomp
    (corLayer_index_prod_primeToP (p := p) Gₚ hGₚ V)

end CorSquare

end ContinuousCohomology
