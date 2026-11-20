/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumn


/-!
# Part 9: the faithful `\UN`-based residual `A'(U)` inside `(A')^U`

For a left-exact sequence `0 → A' →ⁱ A →ʲ A''` of level-compact `G`-modules over a
profinite group `G`, blueprint `\label{cf:tate-les-lc}`(i) / `\label{cf:flexibility}`
identify the finite-layer kernels `A'(U) := ker(N_U(j))` with a *flexible family*
of closed `G`-submodules of `A'` sitting

  `UN_U(A') ⊆ A'(U) ⊆ (A')^U`.

The existing `CFT/ClassFormations/FlexibleFamilyResidual.lean` realises `A'(U)`
starting from the **whole-group** norm image `normImage A U = N_{G/U}A^U` (landing
in `A^G`, trivial `G/U`-action).  That object is *not*
`layerUniversalNorms A U = \UN_U(A)` (the two are incomparable — see the
`UNSurjectivityColumn.lean` docstring), so the blueprint-faithful flexibility
field `\UN_U(A') ⊆ A'(U)` (blueprint "N_U A ⊆ A(U)") is unprovable for the old
`residualSub`.

This module rebuilds the residual objects on the **faithful** `\UN`-based residual
`unResidualA' A A'' j U ⊆ layerUniversalNorms A U` from
`CFT/ClassFormations/UNSurjectivityColumn.lean` (the kernel of `N_U(j)` over
`\UN`), and proves the three FlexibleFamily-field facts as *standalone* lemmas
(the atomic packaging into `structure FlexibleFamily` is a separate task).

This file is purely **additive**: it does not remove or alter the existing
`normImage`-based `residualSub`/`flexibleFamilyResidual`.

## Main definitions

* `ClassFieldTheory.unResidualFixed A A'' j U : Submodule k (Rep.quotientToInvariants A U)` —
  `A'(U)` viewed inside `A^U`, the image of the faithful residual `unResidualA'`
  under the inclusion `\UN_U(A) ↪ A^U`.
* `ClassFieldTheory.unResidualSub A' A A'' i j U : Submodule k (Rep.quotientToInvariants A' U)` —
  `A'(U)` viewed inside `(A')^U`, the preimage of `unResidualFixed` under the layer
  map `fixedRepMap i`.

## Main results

* `ClassFieldTheory.mem_unResidualFixed` — membership characterisation.
* `ClassFieldTheory.unResidualSub_invt` — `A'(U)` is `G/U`-invariant.
* `ClassFieldTheory.unResidualSub_transition_le` — `Norm_{U/V}(A'(V)) ⊆ A'(U)`.
* `ClassFieldTheory.layerUniversalNorms_le_unResidualSub` — the faithful
  flexibility field `\UN_U(A') ⊆ A'(U)`.
  -- blueprint.tex cf:tate-les-lc(i) / cf:flexibility (`\UN_U(A') ⊆ A'(U)`)

## Reuse

We reuse `unResidualA'`, `unNormImageMap`, `fhom_mem_layerUniversalNorms`,
`layerUniversalNorms_invt`, `layerUniversalNorms_le_comap`,
`layerUniversalNorms_transition_le`, `fixedRepMap_layerNormTransition`,
`fixedRepMap_val` from Part 9.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-! ## `A'(U)` inside `A^U` on the faithful universal norms -/

/-- `A'(U) = ker(N_U(j))` viewed inside `A^U = Rep.quotientToInvariants A U`, on the **faithful**
universal norms: the image of the residual submodule
`unResidualA' A A'' j U ⊆ layerUniversalNorms A U` under the inclusion
`\UN_U(A) = layerUniversalNorms A U ↪ A^U`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U) ⊆ A^U` on `\UN`)
-- `@[implicit_reducible]`: a transparent wrapper — the image `Submodule.map` of
-- `unResidualA' A A'' j U` under the known inclusion `(layerUniversalNorms A U).subtype`.
@[implicit_reducible]
noncomputable def unResidualFixed (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) : Submodule k (Rep.quotientToInvariants A U.toSubgroup) :=
  (unResidualA' A A'' j U).map (layerUniversalNorms A U).subtype

/-- Membership in `unResidualFixed A A'' j U = A'(U) ⊆ A^U`: a `U`-fixed vector
`z ∈ A^U` lies in `A'(U)` iff it is a per-layer universal norm
(`z ∈ layerUniversalNorms A U`) killed by `j` (`j.hom (z) = 0`). -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U) = ker(N_U j) ⊆ A^U` on `\UN`)
theorem mem_unResidualFixed {A A'' : Rep k G} {j : A ⟶ A''}
    {U : OpenNormalSubgroup G} {z : Rep.quotientToInvariants A U.toSubgroup} :
    z ∈ unResidualFixed A A'' j U ↔
      z ∈ layerUniversalNorms A U ∧ j.hom (z : A) = 0 := by
  constructor
  · intro hz
    rw [unResidualFixed, Submodule.mem_map] at hz
    obtain ⟨c, hc, rfl⟩ := hz
    rw [mem_unResidualA'] at hc
    refine ⟨c.property, ?_⟩
    -- `unNormImageMap c = 0` unpacks (on underlying values) to `j.hom (c : A) = 0`
    have h1 :
        (fixedRepMap A A'' j U.toSubgroup).hom
          (c : Rep.quotientToInvariants A U.toSubgroup) = 0 := by
      have hcoe := congrArg (Subtype.val) hc
      rw [unNormImageMap_coe] at hcoe
      simpa using hcoe
    have h2 := congrArg (Subtype.val) h1
    rw [fixedRepMap_val] at h2
    simpa using h2
  · rintro ⟨hmem, hj⟩
    rw [unResidualFixed, Submodule.mem_map]
    refine ⟨⟨z, hmem⟩, ?_, rfl⟩
    rw [mem_unResidualA']
    apply Subtype.ext
    rw [unNormImageMap_coe]
    apply Subtype.ext
    rw [fixedRepMap_val]
    simpa using hj

/-- **`G/U`-invariance of `A'(U) ⊆ A^U`** (on `\UN`): `A'(U)` is invariant under
the residual `G/U`-action, since it is the intersection of the `G/U`-invariant
`\UN_U(A)` (`layerUniversalNorms_invt`) with the kernel of the equivariant layer
map `N_U(j)`. -/
-- blueprint.tex cf:flexibility (`A'(U)` is a `G/U`-submodule)
theorem unResidualFixed_invt (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) :
    unResidualFixed A A'' j U ∈ (Rep.quotientToInvariants A U.toSubgroup).ρ.invtSubmodule := by
  rw [Representation.mem_invtSubmodule]
  intro g
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro x hx
  rw [mem_unResidualFixed] at hx ⊢
  obtain ⟨hmem, hj⟩ := hx
  refine ⟨(layerUniversalNorms_le_comap A U g) hmem, ?_⟩
  -- `j.hom ((ρ g x) : A) = 0` by equivariance of `j` and `j.hom (x : A) = 0`
  have hcomm := Rep.hom_comm_apply (fixedRepMap A A'' j U.toSubgroup) g x
  -- `(fixedRepMap j).hom x = 0` since its underlying value is `j.hom (x : A) = 0`
  have hzero : (fixedRepMap A A'' j U.toSubgroup).hom x = 0 := by
    apply Subtype.ext
    rw [fixedRepMap_val]
    simpa using hj
  have hval :
      j.hom (((Rep.quotientToInvariants A U.toSubgroup).ρ g x :
        Rep.quotientToInvariants A U.toSubgroup) : A)
      = (((fixedRepMap A A'' j U.toSubgroup).hom ((Rep.quotientToInvariants A U.toSubgroup).ρ g x) :
          Rep.quotientToInvariants A'' U.toSubgroup) : A'') := (fixedRepMap_val A A'' j U _).symm
  rw [hval, hcomm, hzero, map_zero]
  simp

/-! ## `A'(U)` inside `(A')^U` and the flexible-family field lemmas -/

/-- `A'(U)` viewed inside `(A')^U = Rep.quotientToInvariants A' U`, on the faithful universal
norms: the preimage of `unResidualFixed` (i.e. `A'(U) ⊆ A^U` on `\UN`) under the
layer map `fixedRepMap A' A i` induced by the injection `i : A' ⟶ A`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U) ⊆ (A')^U` on `\UN`)
@[implicit_reducible]
noncomputable def unResidualSub (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) : Submodule k (Rep.quotientToInvariants A' U.toSubgroup) :=
  (unResidualFixed A A'' j U).comap (fixedRepMap A' A i U.toSubgroup).hom.toLinearMap

/-- **`G/U`-invariance of `A'(U) ⊆ (A')^U`** (on `\UN`): `A'(U)` is invariant under
the residual `G/U`-action, being the comap of the `G/U`-invariant `unResidualFixed`
(`unResidualFixed_invt`) under the equivariant layer map `fixedRepMap i`. -/
-- blueprint.tex cf:flexibility (`A'(U)` is a `G/U`-submodule)
theorem unResidualSub_invt (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) :
    unResidualSub A' A A'' i j U ∈ (Rep.quotientToInvariants A' U.toSubgroup).ρ.invtSubmodule := by
  rw [Representation.mem_invtSubmodule]
  intro g
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro x hx
  rw [unResidualSub, Submodule.mem_comap] at hx ⊢
  have hcomm := Rep.hom_comm_apply (fixedRepMap A' A i U.toSubgroup) g x
  have hmem := ((Rep.quotientToInvariants A U.toSubgroup).ρ.mem_invtSubmodule.mp
    (unResidualFixed_invt A A'' j U)) g
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem] at hmem
  rw [show (fixedRepMap A' A i U.toSubgroup).hom.toLinearMap
          ((Rep.quotientToInvariants A' U.toSubgroup).ρ g x)
        = (Rep.quotientToInvariants A U.toSubgroup).ρ g
          ((fixedRepMap A' A i U.toSubgroup).hom.toLinearMap x) from hcomm]
  exact hmem _ hx

/-- **`Norm_{U/V}(A'(V)) ⊆ A'(U)`** for `V ≤ U` (on `\UN`).  The norm transition
`N_{U/V}` carries `A'(V)` into `A'(U)`: by naturality of `i` w.r.t. the norm
transition (`fixedRepMap_layerNormTransition`), `i(N_{U/V} v) = N_{U/V}(i v)`,
which lies in `\UN_U(A)` (`layerUniversalNorms_transition_le`) and is killed by `j`
because `j(i v) = 0` and `j` is equivariant. -/
-- blueprint.tex cf:flexibility (`Norm_{U/V}(A'(V)) ⊆ A'(U)`)
theorem unResidualSub_transition_le (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    (unResidualSub A' A A'' i j V).map (layerNormTransition (A := A') h)
      ≤ unResidualSub A' A A'' i j U := by
  rw [Submodule.map_le_iff_le_comap]
  intro v hv
  rw [unResidualSub, Submodule.mem_comap] at hv
  rw [unResidualSub, Submodule.mem_comap]
  obtain ⟨hyN, hyj⟩ := mem_unResidualFixed.mp hv
  set yA : Rep.quotientToInvariants A V.toSubgroup :=
    (fixedRepMap A' A i V.toSubgroup).hom v with hyA
  have hyj' : j.hom (yA : A) = 0 := hyj
  -- `i(N_{U/V} v) = N_{U/V}(i v) = N_{U/V} yA` as `U`-fixed vectors
  have hEq : (fixedRepMap A' A i U.toSubgroup).hom (layerNormTransition (A := A') h v)
      = layerNormTransition (A := A) h yA := by
    apply Subtype.ext
    exact fixedRepMap_layerNormTransition A' A i h v
  refine mem_unResidualFixed.mpr ⟨?_, ?_⟩
  · -- membership in `\UN_U(A)`: `N_{U/V} yA ∈ \UN_U(A)` since `yA ∈ \UN_V(A)`
    change (fixedRepMap A' A i U.toSubgroup).hom (layerNormTransition (A := A') h v)
      ∈ layerUniversalNorms A U
    rw [hEq]
    exact layerUniversalNorms_transition_le h (Submodule.mem_map_of_mem hyN)
  · -- `j.hom (N_{U/V} yA : A) = ∑_σ σ·(j.hom yA) = 0`
    change j.hom (((fixedRepMap A' A i U.toSubgroup).hom (layerNormTransition (A := A') h v) :
      Rep.quotientToInvariants A U.toSubgroup) : A) = 0
    rw [hEq, layerNormTransition_coe_sum, map_sum]
    apply Finset.sum_eq_zero
    intro s _
    rw [Rep.hom_comm_apply, hyj', map_zero]

/-- **The faithful flexibility field `\UN_U(A') ⊆ A'(U)`** (blueprint
`cf:flexibility`, "`N_U A ⊆ A(U)`").  A per-layer universal norm of `A'` dies under
`j` because `i ≫ j = 0`, and `i` carries `\UN_U(A')` into `\UN_U(A)`
(`fhom_mem_layerUniversalNorms`).  This is the honest replacement for the
old `normImage`-based `normImage_le`, transported from `normImage` to
`layerUniversalNorms`. -/
-- blueprint.tex cf:flexibility (`\UN_U(A') ⊆ A'(U)`, the faithful `N_U A ⊆ A(U)`)
theorem layerUniversalNorms_le_unResidualSub (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0) (U : OpenNormalSubgroup G) :
    layerUniversalNorms A' U ≤ unResidualSub A' A A'' i j U := by
  intro z hz
  rw [unResidualSub, Submodule.mem_comap]
  refine mem_unResidualFixed.mpr ⟨fhom_mem_layerUniversalNorms A' A i U hz, ?_⟩
  -- `j.hom (i z : A) = (i ≫ j).hom (z : A') = 0`
  have hcomp : (i ≫ j).hom (z : A') = 0 := by rw [hij]; rfl
  have hgoal : j.hom (((fixedRepMap A' A i U.toSubgroup).hom z :
      Rep.quotientToInvariants A U.toSubgroup) : A) = 0 := by
    rw [fixedRepMap_val]; simpa using hcomp
  exact hgoal

end ClassFieldTheory
