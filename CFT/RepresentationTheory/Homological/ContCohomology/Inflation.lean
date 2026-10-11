/-
Copyright (c) 2026 Richard Hill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Hill
-/
module

public import Mathlib.RepresentationTheory.Continuous.TopRep
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# For Mathlib: the `N`-invariants of a topological representation as a `G ⧸ N`-representation

Staged verbatim from Mathlib PR #41545 (rmhi, "add inflation maps in continuous cohomology";
open, blocked on #41539; see `TechDebt.md` Part III §C12).  Target:
`Mathlib/RepresentationTheory/Homological/ContCohomology/Inflation.lean`.

This is the PR's file up to its `ContinuousCohomology` section, whose `inflApp` and
`inflNatTrans` need the `resNatTrans` and `HₜFunct` of #41539; the import is trimmed to
`Continuous.TopRep` accordingly, that section being the only user of `Functoriality`.  Here
`inflApp` is spelled as `ContinuousCohomology.map (QuotientTopGroup.mk N) (inflιapp N π) n`
(`ContinuousCohomology.continuousInf`); #41539's `ResMap_eq` identifies the two once both PRs
land.

Let `N` be a normal subgroup of a topological group `G`. For a topological representation `π`
of `G`, the `N`-invariant vectors of `π` form a representation of the quotient group `G ⧸ N`;
this construction is functorial in `π`.

## Main definitions

* `ContRepresentation.relInvariants N`: the `R`-submodule of `N`-invariant vectors of a
  continuous representation.
* `TopRep.relInvariantsFunctor R N`: the functor `TopRep R G ⥤ TopRep R (G ⧸ N)` sending a
  topological representation of `G` to the induced representation of `G ⧸ N` on its
  `N`-invariants.
* `TopRep.inflι R N`: the inclusion of the `N`-invariants, as a natural transformation
  `relInvariantsFunctor R N ⋙ resFunctor (QuotientGroup.mk' N) ⟶ 𝟭 (TopRep R G)`.

**Delete this file when the bump containing the PR lands.**
-/

@[expose] public section

universe u₁ u₂ u₃
open CategoryTheory
  TopRep
  ContRepresentation

variable {R : Type u₁} [Ring R]
variable {G H : Type u₂} [Group G] [Group H]

namespace ContRepresentation

variable {V W : Type u₃} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [Module R V] (ρ : ContRepresentation R G V)
    [AddCommGroup W] [TopologicalSpace W] [IsTopologicalAddGroup W] [Module R W]
    (ρ' : ContRepresentation R G W) (N : Subgroup G)

/--
For `ρ : ContRepresentation R G V` and a subgroup `N` of `G`,
`ρ.relInvariants N` is the `R`-submodule of `V` consisting of the `N`-invariant elements.
-/
def relInvariants : Submodule R V where
  carrier := {v : V | ∀ n ∈ N, ρ n v = v}
  add_mem' h₁ h₂ _ h  := by rw [map_add, h₁, h₂] <;> exact h
  zero_mem' _ _       := map_zero _
  smul_mem' _ _ h _ _ := by rwa [map_smul, h]

/-- Membership in `ρ.relInvariants N`: the API through which consumers see the carrier. -/
@[simp] lemma mem_relInvariants {v : V} : v ∈ ρ.relInvariants N ↔ ∀ n ∈ N, ρ n v = v :=
  Iff.rfl

variable [hN : N.Normal]
lemma rho_mem_relInvariants {v : V} (hv : v ∈ ρ.relInvariants N) (g : G) :
    ρ g v ∈ ρ.relInvariants N := by
  rw [mem_relInvariants] at hv ⊢
  intro n hn
  rw [← mul_apply_eq_comp, ← map_mul, show n * g = g * (g⁻¹ * n * g) by simp [mul_assoc],
    map_mul, mul_apply_eq_comp, hv _ (hN.conj_mem' n hn g)]

/-- For a normal subgroup `N` of `G`, `ρ.relInvariantsRho N` is the representation of `G` on
the `N`-invariants `ρ.relInvariants N` induced by `ρ`. -/
@[simps] def relInvariantsRho : ContRepresentation R G (ρ.relInvariants N) := ⟨{
  toFun g       := (ρ g).restrict (fun _ hv ↦ ρ.rho_mem_relInvariants N hv g)
  map_one'      := by ext; simp
  map_mul' _ _  := by ext; simp
}⟩

/-- A continuous intertwining map `f : ρ →ⁱL ρ'` restricts to a continuous intertwining map
`ρ.relInvariantsRho N →ⁱL ρ'.relInvariantsRho N` on `N`-invariants. -/
def relInvariantsIntertwining (f : ρ →ⁱL ρ') :
    ρ.relInvariantsRho N →ⁱL ρ'.relInvariantsRho N where
  toContinuousLinearMap := f.toContinuousLinearMap.restrict (by
    intro v hv n hn
    have := (f.isIntertwining n v).symm
    rwa [hv n hn] at this)
  isIntertwining' g := by
    ext v
    -- The PR's simp set also lists `ContinuousLinearMap.coe_restrict_apply`, unused on our pin.
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    exact f.isIntertwining g v

lemma le_relInvariantsRho_ker : N ≤ (ρ.relInvariantsRho N).toMonoidHom.ker := by
  intro n hn
  rw [MonoidHom.mem_ker]
  ext ⟨v, hv⟩
  simpa using (mem_relInvariants ρ N).1 hv n hn

/-- The representation of `G ⧸ N` on the `N`-invariants `ρ.relInvariants N`, obtained by
factoring `ρ.relInvariantsRho N` through the quotient map `G → G ⧸ N`.

`implicit_reducible`: a transparent wrapper (the `ContRepresentation` structure on
`QuotientGroup.lift` of `relInvariantsRho`, the kernel condition a `Prop` argument), so that
restrictions of `(relInvariantsFunctor R N).obj X` along composite group homomorphisms are
compared without a transparency seam (`ContinuousCohomology.ContinuousRestriction`). -/
@[implicit_reducible]
def relInvariantsInfl : ContRepresentation R (G ⧸ N) (ρ.relInvariants N) :=
  ⟨QuotientGroup.lift N (ρ.relInvariantsRho N) (ρ.le_relInvariantsRho_ker N)⟩

/-- The continuous intertwining map `ρ.relInvariantsInfl N →ⁱL ρ'.relInvariantsInfl N` of
`G ⧸ N`-representations induced by a continuous intertwining map `f : ρ →ⁱL ρ'`. -/
def relInvariantsIntertwining' (f : ρ →ⁱL ρ') :
    ρ.relInvariantsInfl N →ⁱL ρ'.relInvariantsInfl N where
  toContinuousLinearMap := (relInvariantsIntertwining ρ ρ' N f).toContinuousLinearMap
  isIntertwining' g := by
    obtain ⟨g',rfl⟩ := g.exists_rep
    apply (relInvariantsIntertwining ρ ρ' N f).isIntertwining'

end ContRepresentation

variable [TopologicalSpace R] (N : Subgroup G) [N.Normal] (R)

namespace TopRep

/-- The functor `TopRep R G ⥤ TopRep R (G ⧸ N)` sending a topological representation of `G` to
the induced representation of `G ⧸ N` on its `N`-invariants. -/
abbrev relInvariantsFunctor : TopRep R G ⥤ TopRep R (G ⧸ N) where
  obj rep       := TopRep.of (rep.ρ.relInvariantsInfl N)
  map f         := TopRep.ofHom (relInvariantsIntertwining' _ _ N f.hom)

variable {R} in
/-- The inclusion into `π` of the `N`-invariants of `π`, regarded as a `G`-representation by
restriction along the quotient map `G → G ⧸ N`. This is the component at `π` of `inflι`.

`implicit_reducible`: a transparent wrapper (`TopRep.ofHom` of `Subtype.val`, every other field
`rfl`), the twin of the tagged `ContinuousCohomology.coeffInfl`. -/
@[implicit_reducible]
def inflιapp (π : TopRep R G) :
    (res (QuotientGroup.mk' N)) ((relInvariantsFunctor R N).obj π) ⟶ π :=
  TopRep.ofHom {
    toFun := Subtype.val
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    isIntertwining' _ := rfl
  }

variable {R N} in
@[simp] lemma inflιapp_apply {π : TopRep R G}
    (v : (res (QuotientGroup.mk' N)) ((relInvariantsFunctor R N).obj π))
    : (inflιapp N π).hom v = ↑v := rfl

/-- The natural transformation whose component at a topological representation `π` of `G` is the
inclusion of the `N`-invariants of `π`, regarded as a `G`-representation by restriction along the
quotient map `G → G ⧸ N`. -/
abbrev inflι :
    (relInvariantsFunctor R N ⋙ resFunctor (QuotientGroup.mk' N)) ⟶ 𝟭 (TopRep R G) where
  app := inflιapp N
  naturality _ _ _ := rfl

end TopRep
