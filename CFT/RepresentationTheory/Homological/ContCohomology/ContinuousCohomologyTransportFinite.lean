/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyTransport

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteGroupCohomology


/-!
# Part 7: continuous-cohomology group transport = ordinary `groupCohomology.map`
(finite discrete groups)

This module supplies the missing **bridge** between the group-transport
isomorphism `continuousCohomologyResNatIso` of `ContinuousCohomologyTransport.lean`
(on Mathlib's `TopRep` API, Mathlib #41144) and the ordinary change-of-group map
`groupCohomology.map`, for **finite discrete** topological groups `P`, `Q`.

For finite discrete `P`, `Q` and `φ : P ≃ₜ* Q`, the transport iso component

  `(continuousCohomologyResNatIso φ n (discreteModel M)).hom`
    : Hⁿ_cont(P, res φ (discreteModel M)) ⟶ Hⁿ_cont(Q, discreteModel M)

becomes, under the forgetful functor `forgetTopModuleCat k`, the
`finiteGroupCohomologyIso`-conjugated ordinary group cohomology map
`groupCohomology.map φ.symm.toMonoidHom c n` for the identity-underlying
coefficient morphism `c : Rep.res φ.symm (Rep.res φ M) ⟶ M`.

## Route

`continuousCohomologyResNatIso φ n B` is
`(homologyFunctor).mapIso (continuousCohomologyHomogeneousCochainsPull φ B)`, and
`continuousCohomologyHomogeneousCochainsPull_hom` identifies the cochain map with
Mathlib's group pullback `ContinuousCohomology.cochainsMap (contHom φ.symm) roundTrip`.
Feeding this into `finiteGroupCohomologyIso_groupHom_naturality`
(`FiniteGroupCohomology.lean`) instantiated at `φ.symm.toMonoidHom` closes the
square.
-/

@[expose] public section

open CategoryTheory

namespace ContinuousCohomology

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {P Q : Type u}
  [Group P] [TopologicalSpace P] [DiscreteTopology P] [Finite P]
  [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]

/-- The identity-underlying coefficient morphism
`Rep.res φ.symm (Rep.res φ M) ⟶ M` (`Rep k Q` morphism), the ordinary-cohomology
analogue of `continuousCohomologyResRoundTrip`. Equivariance is
`M.ρ (φ (φ.symm q)) = M.ρ q`. -/
-- blueprint.tex sec:profinite-cohom (φ ∘ φ.symm = id on coefficients, Rep level)
@[implicit_reducible]
noncomputable def continuousCohomologyResRoundTripRep (φ : P ≃ₜ* Q) (M : Rep k Q) :
    Rep.res φ.symm.toMulEquiv.toMonoidHom
        (Rep.res φ.toMulEquiv.toMonoidHom M) ⟶ M :=
  Rep.ofHom ⟨LinearMap.id, fun g => by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    change M.ρ (φ (φ.symm g)) v = M.ρ g v
    rw [φ.apply_symm_apply]⟩

/-- **Bridge: `forget (continuousCohomologyResNatIso φ n)` equals the
`finiteGroupCohomologyIso`-conjugated ordinary `groupCohomology.map`** (reusable
API, finite discrete groups). For finite discrete `P`, `Q` and `φ : P ≃ₜ* Q`, the
component of the group-transport iso at `discreteModel M`, viewed in
`ModuleCat k` through `forgetTopModuleCat k`, is the conjugate of the ordinary
change-of-group map `groupCohomology.map φ.symm.toMonoidHom c` by the
`finiteGroupCohomologyIso` layer identifications. -/
-- blueprint.tex sec:profinite-cohom / foundations:res-sylow
-- (transport = conjugated groupCohomology.map)
theorem forget_continuousCohomologyResNatIso_eq (φ : P ≃ₜ* Q) (M : Rep k Q) (n : ℕ) :
    (forgetTopModuleCat k).map
        (continuousCohomologyResNatIso φ n (discreteModel M)).hom
      = (finiteGroupCohomologyIso (Rep.res φ.toMulEquiv.toMonoidHom M) n).hom
        ≫ groupCohomology.map φ.symm.toMulEquiv.toMonoidHom
            (continuousCohomologyResRoundTripRep φ M) n
        ≫ (finiteGroupCohomologyIso M n).inv := by
  -- The transport component is the homology of the cochain-level pull, which is the
  -- upstream group-pullback `cochainsMap` along `φ.symm`.
  have hnat := finiteGroupCohomologyIso_groupHom_naturality
    (k := k)
    (Rep.res φ.toMulEquiv.toMonoidHom M) M
    (φ.symm.toMulEquiv.toMonoidHom) (map_continuous φ.symm)
    (continuousCohomologyResRoundTrip φ (discreteModel M)).hom
    (continuousCohomologyResRoundTripRep φ M)
    (fun _ => rfl) n
  rw [continuousCohomologyResNatIso, Functor.mapIso_hom,
    continuousCohomologyHomogeneousCochainsPull_hom, HomologicalComplex.homologyFunctor_map,
    ← Category.assoc]
  exact (Iso.eq_comp_inv _).2 hnat

/-- **Corollary for `continuousCohomologyTransport`** (finite discrete groups).
For a compatible coefficient iso `e : A ≅ res φ (discreteModel N)`,
the object-level transport, under `forgetTopModuleCat k`, factors through the
conjugated ordinary `groupCohomology.map`. -/
-- blueprint.tex sec:profinite-cohom / foundations:res-sylow (object transport, forget form)
theorem forget_continuousCohomologyTransport_eq (φ : P ≃ₜ* Q) (n : ℕ)
    {A : TopRep k P} (N : Rep k Q)
    (e : A ≅ TopRep.res ((contHom φ : P →ₜ* Q) : P →* Q) (discreteModel N)) :
    (forgetTopModuleCat k).map (continuousCohomologyTransport φ n e).hom
      = (forgetTopModuleCat k).map (ContinuousCohomology.map (ContinuousMonoidHom.id P) e.hom n)
        ≫ (finiteGroupCohomologyIso (Rep.res φ.toMulEquiv.toMonoidHom N) n).hom
        ≫ groupCohomology.map φ.symm.toMulEquiv.toMonoidHom
            (continuousCohomologyResRoundTripRep φ N) n
        ≫ (finiteGroupCohomologyIso N n).inv := by
  rw [continuousCohomologyTransport_hom, Functor.map_comp,
    forget_continuousCohomologyResNatIso_eq φ N n]
  rfl

end ContinuousCohomology
