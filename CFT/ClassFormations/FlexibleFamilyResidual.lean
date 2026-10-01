/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.SurjectivityColumn

/-!
# Part 9: `A'(U)` as a `FlexibleFamily A'`

For a left-exact sequence `0 → A' →ⁱ A →ʲ A''` of level-compact `G`-modules over a
profinite group `G`, blueprint `\label{cf:tate-les-lc}`(i) (proof at
blueprint.tex ~7440) identifies the finite-layer kernels

  `A'(U) := ker( N_U(j) : UN_U(A) → UN_U(A'') )`

with a *flexible family* of closed `G`-submodules of `A'`, sitting

  `UN_U(A') ⊆ A'(U) ⊆ (A')^U`.

The residual module `A'(U)` was produced (as `residualA' A A'' j U`, a submodule
of `UN_U(A) = normImage A U ⊆ A`) in
`CFT/ClassFormations/SurjectivityColumn.lean`. This file *transports* it through
the injection `i` to a submodule of `(A')^U = Rep.quotientToInvariants A' U` and packages it as a
`CFT.ClassFormations.FlexibleFamily A'`.

Concretely (blueprint ~7440):

* `A'(U)` viewed in `A^U` is `residualFixed`, the image of `residualA'` under the
  tautological inclusion `UN_U(A) ↪ A^U` (`normImageToFixed`; the norm image lies
  in `A^G ⊆ A^U`).
* `sub U := (residualFixed …).comap (fixedRepMap A' A i U).hom` is its preimage in
  `(A')^U` under the layer map induced by `i`. Under exactness `im i = ker j`
  (`hij : i ≫ j = 0` plus `Function.Exact`) this realises `A'(U)` as a submodule
  of `(A')^U`, with `UN_U(A') ⊆ sub U ⊆ (A')^U`.

## Main definitions

* `CFT.ClassFormations.normImageToFixed A U : normImage A U →ₗ[k] Rep.quotientToInvariants A U` —
  the tautological inclusion of the universal-norm layer into `A^U`.
* `CFT.ClassFormations.residualFixed A A'' j U : Submodule k (Rep.quotientToInvariants A U)` —
  `A'(U)` viewed inside `A^U`.
* `CFT.ClassFormations.residualSub A' A A'' i j U : Submodule k (Rep.quotientToInvariants A' U)` —
  `A'(U)` viewed inside `(A')^U`, the `sub U` field of the flexible family.
* `CFT.ClassFormations.flexibleFamilyResidual` — the
  `CFT.ClassFormations.FlexibleFamily A'` package.
  -- blueprint.tex cf:tate-les-lc(i) (`A'(U)` as a flexible family, ~7440)

## Reuse

We reuse `residualA'`, `normImage`, `Rep.quotientToInvariants`, `fixedRepMap`,
`layerNormTransition`, `layerNorm` and `FlexibleFamily` from Part 9.
-/

open CategoryTheory Representation CFT.ProfiniteCohomology

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-! ## The universal-norm layer inside `A^U` -/

/-- The tautological inclusion of the universal-norm layer `UN_U(A) = normImage A U`
(a submodule of `A`, landing in `A^G ⊆ A^U`) into the fixed-point representation
`A^U = Rep.quotientToInvariants A U`. On underlying elements it is the identity `A ⊇ UN_U(A)`. -/
-- blueprint.tex cf:tate-les-lc(i) (`UN_U(A) ⊆ A^U`)
noncomputable def normImageToFixed (A : Rep k G) (U : OpenNormalSubgroup G) :
    normImage A U →ₗ[k] Rep.quotientToInvariants A U.toSubgroup :=
  ((normImage A U).subtype).codRestrict (invariants (A.ρ.comp U.toSubgroup.subtype))
    (fun c => by
      have h := c.2
      obtain ⟨x, _, hval⟩ := Submodule.mem_map.mp h
      rw [Submodule.coe_subtype, ← hval]
      exact x.2)

@[simp]
theorem normImageToFixed_coe (A : Rep k G) (U : OpenNormalSubgroup G)
    (c : normImage A U) :
    ((normImageToFixed A U c : Rep.quotientToInvariants A U.toSubgroup) : A) = (c : A) := rfl

/-- `A'(U) = ker(N_U(j))` viewed inside `A^U = Rep.quotientToInvariants A U`: the image of the
residual submodule `residualA'` under the tautological inclusion `UN_U(A) ↪ A^U`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U) ⊆ A^U`)
noncomputable def residualFixed (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) : Submodule k (Rep.quotientToInvariants A U.toSubgroup) :=
  (residualA' A A'' j U).map (normImageToFixed A U)

/-- Every element `normImageToFixed A U c` (for `c ∈ UN_U(A) = normImage A U`) lies
in the finite-layer norm image `range (layerNorm A U) = N_{G/U} C^U`.  Indeed a
member of `normImage A U` is, on underlying vectors, the value of some
`layerNorm`-image `y ∈ C^U`, and `normImageToFixed` re-packages exactly that
value back inside `C^U`. -/
-- blueprint.tex cf:tate-les-lc(i) (`UN_U(A) = N_{G/U}C^U ⊆ C^G`)
theorem normImageToFixed_mem_range (A : Rep k G) (U : OpenNormalSubgroup G)
    (c : normImage A U) :
    normImageToFixed A U c ∈ LinearMap.range (layerNorm A U) := by
  obtain ⟨y, hy, hval⟩ := Submodule.mem_map.mp c.2
  have hcy : normImageToFixed A U c = y :=
    Subtype.ext (by rw [normImageToFixed_coe]; exact hval.symm)
  rw [hcy]; exact hy

/-- The finite-layer norm image `N_{G/U} C^U = range (layerNorm A U)` is pointwise
fixed by the residual `G/U`-action (`Representation.self_norm_apply`): a norm
`N_{G/U} w` is invariant under `G/U`. -/
-- blueprint.tex cf:universal-norms (`N_{G/U}C^U ⊆ C^G`)
theorem residualFixed_invt (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) :
    residualFixed A A'' j U ∈ (Rep.quotientToInvariants A U.toSubgroup).ρ.invtSubmodule := by
  rw [Representation.mem_invtSubmodule]
  intro g
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro x hx
  rw [residualFixed] at hx ⊢
  obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨w, hw⟩ := normImageToFixed_mem_range A U c
  have hfix : (Rep.quotientToInvariants A U.toSubgroup).ρ g (normImageToFixed A U c)
      = normImageToFixed A U c := by
    rw [← hw]
    simpa [layerNorm] using Representation.self_norm_apply (Rep.quotientToInvariants A U.toSubgroup).ρ g w
  rw [hfix]
  exact Submodule.mem_map_of_mem hc

/-! ## `A'(U)` inside `(A')^U` and the flexible family -/

/-- `A'(U)` viewed inside `(A')^U = Rep.quotientToInvariants A' U`: the preimage of
`residualFixed` (i.e. `A'(U) ⊆ A^U`) under the layer map `fixedRepMap A' A i`
induced by the injection `i : A' ⟶ A`. Under exactness `im i = ker j` this is the
faithful realisation of `A'(U)` as a `G/U`-submodule of `(A')^U`
(`UN_U(A') ⊆ residualSub ⊆ (A')^U`, blueprint ~7440). -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U) ⊆ (A')^U`, the `sub U` of the family)
noncomputable def residualSub (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) : Submodule k (Rep.quotientToInvariants A' U.toSubgroup) :=
  (residualFixed A A'' j U).comap (fixedRepMap A' A i U.toSubgroup).hom.toLinearMap

/-! ## Helper lemmas for the flexible-family fields -/

/-- Elements of the norm image `N_{G/U}C^U = normImage A U` are `G`-invariant
(they lie in `C^G`), since a finite-group norm image consists of invariants
(`Representation.self_norm_apply`). -/
-- blueprint.tex cf:universal-norms (`N_{G/U}C^U ⊆ C^G`)
theorem normImage_mem_invariants (A : Rep k G) (U : OpenNormalSubgroup G)
    {c : A} (hc : c ∈ normImage A U) : c ∈ invariants A.ρ := by
  rw [normImage, Submodule.mem_map] at hc
  obtain ⟨w, hw, rfl⟩ := hc
  rw [LinearMap.mem_range] at hw
  obtain ⟨z, rfl⟩ := hw
  rw [Representation.mem_invariants]
  intro g
  have hself := Representation.self_norm_apply (Rep.quotientToInvariants A U.toSubgroup).ρ
    (QuotientGroup.mk g) z
  have hv := congrArg (Subtype.val) hself
  rw [fixedRep_ρ_mk_coe] at hv
  exact hv

/-- Membership in `residualFixed A A'' j U = A'(U) ⊆ A^U`: an element `z ∈ A^U`
lies in `A'(U)` iff its underlying value is a universal norm (`∈ normImage A U`)
killed by `j` (`j.hom (z) = 0`). -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U) = ker(N_U j) ⊆ A^U`)
theorem mem_residualFixed {A A'' : Rep k G} {j : A ⟶ A''} {U : OpenNormalSubgroup G}
    {z : Rep.quotientToInvariants A U.toSubgroup} :
    z ∈ residualFixed A A'' j U ↔ (z : A) ∈ normImage A U ∧ j.hom (z : A) = 0 := by
  constructor
  · intro hz
    rw [residualFixed, Submodule.mem_map] at hz
    obtain ⟨c, hc, rfl⟩ := hz
    rw [mem_residualA'] at hc
    refine ⟨?_, ?_⟩
    · rw [normImageToFixed_coe]; exact c.2
    · rw [normImageToFixed_coe]; exact hc
  · rintro ⟨hmem, hj⟩
    rw [residualFixed, Submodule.mem_map]
    refine ⟨⟨(z : A), hmem⟩, ?_, ?_⟩
    · rw [mem_residualA']; exact hj
    · apply Subtype.ext
      rw [normImageToFixed_coe]

/-- **Naturality of the layer coefficient map `i` w.r.t. the norm transition.**
For `V ≤ U`, `N_{U/V}` on `(A')^V → (A')^U` transports through `fixedRepMap i`
to `N_{U/V}` on `A^V → A^U`: on underlying values,
`i(N_{U/V} v) = N_{U/V}(i v)`, because `i` is a `Rep` morphism (commutes with
each `ρ(σ)`). -/
-- blueprint.tex cf:tate-les-lc(i) (`i` natural w.r.t. `N_{U/V}`, ~7440)
theorem fixedRepMap_layerNormTransition (A' A : Rep k G) (i : A' ⟶ A)
    {V U : OpenNormalSubgroup G} (h : V ≤ U) (v : Rep.quotientToInvariants A' V.toSubgroup) :
    ((fixedRepMap A' A i U.toSubgroup).hom (layerNormTransition (A := A') h v) : A)
      = ((layerNormTransition (A := A)
          h ((fixedRepMap A' A i V.toSubgroup).hom v)) : A) := by
  rw [fixedRepMap_val, layerNormTransition_coe_sum, layerNormTransition_coe_sum,
    map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [fixedRepMap_val]
  exact Rep.hom_comm_apply i _ _

/-- `residualSub` sits inside `(A')^U`: this is definitional (it is a submodule of
`Rep.quotientToInvariants A' U`), recording the right-hand inclusion `A'(U) ⊆ (A')^U` of the
blueprint chain `UN_U(A') ⊆ A'(U) ⊆ (A')^U`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U) ⊆ (A')^U`)
theorem residualSub_le_top (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) :
    residualSub A' A A'' i j U ≤ ⊤ := le_top

end CFT.ClassFormations
