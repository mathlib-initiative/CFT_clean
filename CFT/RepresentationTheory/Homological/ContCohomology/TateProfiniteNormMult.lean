/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateProfiniteZeroInvLim


/-!
# Part 7: norm multiplicativity for the norm filtration (statements layer)

This module is the *statements* layer for step (b) of the blueprint node
`profinite-cohom:topology` (ii) (blueprint.tex lines 5464–5489), which supplies
the algebraic inputs for the cofinality argument behind

```
  Ĥ⁰(G, A)(p) = varprojlim_V (A^G / N_{G/V} A^V)(p) ≅ A^G ⊗ ℤ_p .
```

It *states* — with proofs deferred to the sibling proof children
`profinite-cohom-4-2-3-2-2 … -5` — the following deliverables, all faithful to
the blueprint:

* `exists_openNormal_fixed` — for a finitely generated discrete `A` there is an
  open normal `U_0` fixing all of `A` (kernel of the action is open).

* `norm_fixedRep_coe` — the underlying-vector of the `G/V`-norm on a layer
  element is the sum over coset representatives (the bridge every downstream
  proof needs).

* `norm_mult_U0` — norm multiplicativity `\eqref{eq:norm-mult-U0}`, in the
  underlying-vector form: for `V ≤ U_0` with `U_0` fixing `A`,
  `N_{G/V} a = [U_0 : V] · N_{G/U_0} a` (as coset sums). This encodes the
  general identity `N_{G/V} = N_{G/U_0} ∘ N_{U_0/V}` composed with the fact that
  `N_{U_0/V}` acts as multiplication by `[U_0 : V]` on `A^V = A`.

* `normFiltration_scaling` — the filtration-scaling `B_V = [U_0 : V] · B_{U_0}`
  as `AddSubgroup A^G`.

* `normFiltration_le_pow` — the `B_V ⊆ pⁿ B` cofinality input: if
  `pⁿ ∣ [U_0 : V]` then `normFiltration A V ≤ range (smulAddHom ℤ _ (pⁿ))`.

## Reuse

* `normFiltration`, `invariantsOfInvariantsAddHom`, `mem_invariants_quotientToInvariants`
  — `TateProfiniteZeroInvLim.lean` (`profinite-cohom-4-2-3-1-1`).
* `Rep.quotientToInvariants`, `IsDiscrete` — `FiniteLayers.lean`.
* `normSubmodule`, `tateNormToInvariants` — `TateCohomologyZero.lean`.
* `Representation.norm`, `self_norm_apply`, `norm_self_apply` — Mathlib
  `RepresentationTheory/Basic.lean`.
* `smulAddHom` — Mathlib `Algebra/Module/End.lean`.
* `OpenNormalSubgroup` finite-quotient instance `instFintypeQuotientOpenNormal`
  — `Tate.lean`.

-- blueprint.tex profinite-cohom:topology (ii) (eq norm-mult-U0)
-/

@[expose] public section

open CategoryTheory Rep Representation groupCohomology

namespace ContinuousCohomology

universe u

section NormMult

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Rep k G)

/-- **Existence of a fixing layer** `U_0` with `A^{U_0} = A`. Because `A` is
finitely generated (`Module.Finite k A.V`) and discrete (`IsDiscrete A`), the
kernel of the action is open, so it contains an open normal subgroup `U_0` fixing
all of `A`.
-- blueprint.tex profinite-cohom:topology (ii) (choose open normal `U_0` with `A^{U_0} = A`) -/
theorem exists_openNormal_fixed (hd : IsDiscrete A) [Module.Finite k A.V] :
    ∃ U0 : OpenNormalSubgroup G, ∀ (a : A.V) (g : (U0 : Subgroup G)), A.ρ g a = a := by
  -- A finite generating set `s` of `A.V` (from `Module.Finite`).
  obtain ⟨s, hs⟩ := (Module.finite_def.mp inferInstance : (⊤ : Submodule k A.V).FG)
  -- `W` = the (finite) intersection of the open stabilisers of the generators;
  -- open by `IsDiscrete` and containing `1`.
  set W : Set G := ⋂ a ∈ (↑s : Set A.V), {g : G | A.ρ g a = a} with hW
  have hWopen : IsOpen W := Set.Finite.isOpen_biInter s.finite_toSet (fun a _ => hd a)
  have h1W : (1 : G) ∈ W := by
    simp only [hW, Set.mem_iInter, Set.mem_ofPred_eq]
    intro a _; simp
  -- Profinite `G`: an open normal `U0 ⊴ G` contained in `W`.
  obtain ⟨U0, hU0⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hWopen h1W
  refine ⟨U0, fun a g => ?_⟩
  -- `g ∈ U0 ⊆ W` fixes every generator; the fixed locus is a submodule, so it is
  -- everything (`span s = ⊤`).
  have hgW : (g : G) ∈ W := hU0 g.property
  have hfix : ∀ b ∈ (↑s : Set A.V), A.ρ (g : G) b = b := by
    intro b hb
    have := Set.mem_iInter₂.mp hgW b hb
    simpa using this
  have hle : Submodule.span k (↑s : Set A.V) ≤
      LinearMap.eqLocus (A.ρ (g : G)) LinearMap.id := by
    rw [Submodule.span_le]
    intro b hb
    simpa [LinearMap.mem_eqLocus] using hfix b hb
  rw [hs] at hle
  have : a ∈ LinearMap.eqLocus (A.ρ (g : G)) LinearMap.id := hle Submodule.mem_top
  simpa [LinearMap.mem_eqLocus] using this

omit [TotallyDisconnectedSpace G] in
/-- **Underlying coset-sum for the layer norm.** The underlying vector of the
`G/V`-norm `N_{G/V} = ∑_{q ∈ G/V} ρ q` applied to a layer element `y ∈ A^V` is
the sum over coset representatives `∑_{q ∈ G/V} ρ(q.out) y`. This is the bridge
identifying `Representation.norm (Rep.quotientToInvariants A V).ρ` with a genuine coset sum in the
ambient module `A.V`, on which every downstream norm computation relies.
-- blueprint.tex profinite-cohom:topology (ii) (N_{G/V} A^V as coset sum) -/
theorem norm_fixedRep_coe (V : OpenNormalSubgroup G)
    (y : (Rep.quotientToInvariants A (V : Subgroup G)).V) :
    ((Representation.norm (Rep.quotientToInvariants A (V : Subgroup G)).ρ y :
        (Rep.quotientToInvariants A (V : Subgroup G)).V) : A.V)
      = ∑ q : G ⧸ (V : Subgroup G), A.ρ q.out (y : A.V) :=
  -- This is exactly `layerNorm_coe_sum` (reused from `ClassFormations`), since
  -- `Representation.norm (Rep.quotientToInvariants A V).ρ = layerNorm A V`.
  ClassFieldTheory.layerNorm_coe_sum (A := A) V y

omit [TotallyDisconnectedSpace G] in
/-- **Norm multiplicativity** `\eqref{eq:norm-mult-U0}` in underlying-vector form:
for open normal `V ≤ U_0` with `U_0` fixing all of `A` (so `A^V = A^{U_0} = A`),
the `G/V`-norm of `a` equals `[U_0 : V]` times the `G/U_0`-norm of `a`, expressed
as coset sums. This is the composite `N_{G/V} = N_{G/U_0} ∘ N_{U_0/V}` together
with the fact that `N_{U_0/V}` acts as multiplication by `[U_0 : V]` on the
`U_0/V`-invariants `A^V = A`. The index `[U_0 : V]` is `(V.subgroupOf U_0).index`.
-- blueprint.tex profinite-cohom:topology (ii) (eq norm-mult-U0) -/
theorem norm_mult_U0 (U0 V : OpenNormalSubgroup G)
    (hfix : ∀ (a : A.V) (g : (U0 : Subgroup G)), A.ρ g a = a)
    (hVU : (V : Subgroup G) ≤ (U0 : Subgroup G)) (a : A.V) :
    (∑ q : G ⧸ (V : Subgroup G), A.ρ q.out a)
      = ((V : Subgroup G).subgroupOf (U0 : Subgroup G)).index •
          (∑ q : G ⧸ (U0 : Subgroup G), A.ρ q.out a) := by
  -- `a` is `V`-fixed because `U_0 ⊇ V` acts trivially on all of `A` (`hfix`).
  have haV : a ∈ invariants (A.ρ.comp (V : Subgroup G).subtype) := by
    intro v
    exact hfix a ⟨(v : G), hVU v.property⟩
  set ā : (Rep.quotientToInvariants A (V : Subgroup G)).V := ⟨a, haV⟩ with hā
  have hle : V ≤ U0 := hVU
  -- `N_{U_0/V} ā = [U_0 : V] • a` in the underlying module, since `U_0` fixes `a`.
  have hT : ((ClassFieldTheory.layerNormTransition (A := A) hle ā :
        (Rep.quotientToInvariants A (U0 : Subgroup G)).V) : A.V)
      = ((V : Subgroup G).subgroupOf (U0 : Subgroup G)).index • a := by
    rw [ClassFieldTheory.layerNormTransition_coe_sum]
    have hterm : ∀ s : (U0 : Subgroup G) ⧸ (V : Subgroup G).subgroupOf (U0 : Subgroup G),
        A.ρ ((Quotient.out s : (U0 : Subgroup G)) : G) (ā : A.V) = a := by
      intro s
      exact hfix a (Quotient.out s)
    rw [Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_const, Finset.card_univ]
    congr 1
    rw [Subgroup.index, Nat.card_eq_fintype_card]
  -- Norm multiplicativity `N_{G/V} = N_{G/U_0} ∘ N_{U_0/V}` reused from `ClassFormations`.
  have hkey := ClassFieldTheory.layerNorm_comp_normTransition (A := A) hle ā
  rw [ClassFieldTheory.layerNorm_coe_sum, ClassFieldTheory.layerNorm_coe_sum, hT] at hkey
  -- `hkey : ∑_{t∈G/U₀} ρ(out t) ([U₀:V] • a) = ∑_{q∈G/V} ρ(out q) a`; pull the scalar out.
  rw [← hkey]
  simp only [map_nsmul, Finset.smul_sum]

omit [TotallyDisconnectedSpace G] in
/-- **Norm-filtration elements are coset sums.** The underlying vector of an element of
`normFiltration A W` is a `G/W`-coset sum `∑_{q ∈ G/W} ρ(q.out) a` of some `a : A.V`. -/
theorem exists_eq_sum_of_mem_normFiltration (W : OpenNormalSubgroup G) {x : A.ρ.invariants}
    (hx : x ∈ normFiltration A W) :
    ∃ a : A.V, ((x : A.V)) = ∑ q : G ⧸ (W : Subgroup G), A.ρ q.out a := by
  rw [normFiltration, AddSubgroup.mem_map] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  rw [Submodule.mem_toAddSubgroup, normSubmodule, LinearMap.mem_range] at hz
  obtain ⟨yy, rfl⟩ := hz
  exact ⟨(yy : A.V), norm_fixedRep_coe A W yy⟩

omit [TotallyDisconnectedSpace G] in
/-- **Coset sums of `W`-fixed vectors lie in the norm filtration.** For `a : A.V` fixed by
`W`, the coset sum `∑_{q ∈ G/W} ρ(q.out) a` is the underlying vector of an element of
`normFiltration A W`. -/
theorem exists_mem_normFiltration_coe_eq_sum (W : OpenNormalSubgroup G) {a : A.V}
    (haW : a ∈ invariants (A.ρ.comp (W : Subgroup G).subtype)) :
    ∃ w : A.ρ.invariants, w ∈ normFiltration A W ∧
      ((w : A.V)) = ∑ q : G ⧸ (W : Subgroup G), A.ρ q.out a := by
  refine ⟨invariantsOfInvariantsAddHom A (W : Subgroup G)
      (tateNormToInvariants (Rep.quotientToInvariants A (W : Subgroup G)) ⟨a, haW⟩), ?_,
    norm_fixedRep_coe A W ⟨a, haW⟩⟩
  rw [normFiltration, AddSubgroup.mem_map]
  exact ⟨_, by
    rw [Submodule.mem_toAddSubgroup, normSubmodule, LinearMap.mem_range]; exact ⟨_, rfl⟩, rfl⟩

omit [TotallyDisconnectedSpace G] in
/-- **Filtration scaling** `B_V = [U_0 : V] · B_{U_0}`: for open normal `V ≤ U_0`
with `U_0` fixing `A`, the norm filtration at `V` is the image of the filtration
at `U_0` under multiplication by `[U_0 : V]`, as additive subgroups of `A^G`.
This is the subgroup-level consequence of `norm_mult_U0`.
-- blueprint.tex profinite-cohom:topology (ii) (B_V = [U_0:V]·B_{U_0}) -/
theorem normFiltration_scaling (U0 V : OpenNormalSubgroup G)
    (hfix : ∀ (a : A.V) (g : (U0 : Subgroup G)), A.ρ g a = a)
    (hVU : (V : Subgroup G) ≤ (U0 : Subgroup G)) :
    normFiltration A V
      = (normFiltration A U0).map
          ((smulAddHom ℤ A.ρ.invariants)
            (((V : Subgroup G).subgroupOf (U0 : Subgroup G)).index : ℤ)) := by
  -- `V` fixes all of `A` because `V ≤ U_0` and `U_0` fixes `A`.
  have hfixV : ∀ (a : A.V) (g : (V : Subgroup G)), A.ρ g a = a :=
    fun a g => hfix a ⟨(g : G), hVU g.property⟩
  apply le_antisymm
  · -- `B_V ⊆ [U_0:V] • B_{U_0}`.
    intro x hx
    obtain ⟨a, ha⟩ := exists_eq_sum_of_mem_normFiltration A V hx
    obtain ⟨w, hw, hwc⟩ := exists_mem_normFiltration_coe_eq_sum A U0 (a := a) (hfix a)
    rw [AddSubgroup.mem_map]
    refine ⟨w, hw, ?_⟩
    apply Subtype.ext
    simp only [smulAddHom_apply, natCast_zsmul, AddSubmonoidClass.coe_nsmul, hwc]
    rw [ha, norm_mult_U0 A U0 V hfix hVU a]
  · -- `[U_0:V] • B_{U_0} ⊆ B_V`.
    intro x hx
    rw [AddSubgroup.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨a, ha⟩ := exists_eq_sum_of_mem_normFiltration A U0 hw
    obtain ⟨v, hv, hvc⟩ := exists_mem_normFiltration_coe_eq_sum A V (a := a) (hfixV a)
    have heq : (smulAddHom ℤ A.ρ.invariants)
        (((V : Subgroup G).subgroupOf (U0 : Subgroup G)).index : ℤ) w = v := by
      apply Subtype.ext
      simp only [smulAddHom_apply, natCast_zsmul, AddSubmonoidClass.coe_nsmul, ha]
      rw [hvc, norm_mult_U0 A U0 V hfix hVU a]
    rw [heq]; exact hv

omit [TotallyDisconnectedSpace G] in
/-- **Cofinality input** `B_V ⊆ pⁿ B`: if `pⁿ ∣ [U_0 : V]` (which is achievable
for arbitrarily small `V` because `p^∞ ∣ #G`), then, with `U_0` fixing `A` and
`V ≤ U_0`, the norm filtration at `V` lands inside `pⁿ · A^G`, i.e. inside the
range of multiplication by `pⁿ` on `A^G`. Blueprint:
`B_V = [U_0:V]·N_{G/U_0}A ⊆ pⁿ·N_{G/U_0}A ⊆ pⁿ B`.
-- blueprint.tex profinite-cohom:topology (ii) (B_V ⊆ pⁿ B) -/
theorem normFiltration_le_pow (U0 V : OpenNormalSubgroup G)
    (hfix : ∀ (a : A.V) (g : (U0 : Subgroup G)), A.ρ g a = a)
    (hVU : (V : Subgroup G) ≤ (U0 : Subgroup G)) (p n : ℕ)
    (hdvd : (p : ℤ) ^ n ∣ (((V : Subgroup G).subgroupOf (U0 : Subgroup G)).index : ℤ)) :
    normFiltration A V
      ≤ AddMonoidHom.range ((smulAddHom ℤ A.ρ.invariants) ((p : ℤ) ^ n)) := by
  -- Rewrite `B_V` as `[U_0:V] • B_{U_0}` via the scaling identity.
  rw [normFiltration_scaling A U0 V hfix hVU]
  intro x hx
  rw [AddSubgroup.mem_map] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  -- `[U_0:V] = pⁿ · m`, so `[U_0:V] • w = pⁿ • (m • w)` lies in `pⁿ · A^G`.
  obtain ⟨m, hm⟩ := hdvd
  rw [AddMonoidHom.mem_range]
  refine ⟨m • w, ?_⟩
  simp only [smulAddHom_apply, hm, mul_smul]

omit [TotallyDisconnectedSpace G] in
/-- **Norm multiplicativity for a single `U₁`-fixed vector.** Variant of
`norm_mult_U0` requiring only that the specific vector `a` be `U₁`-invariant (not
that `U₁` fix *all* of `A`): for open normal `V ≤ U₁` and `a ∈ A^{U₁}`, the
`G/V`-norm coset sum equals `[U₁ : V]` times the `G/U₁`-norm coset sum. This is
the composite `N_{G/V} = N_{G/U₁} ∘ N_{U₁/V}` together with the fact that
`N_{U₁/V}` acts as multiplication by `[U₁ : V]` on the `U₁`-fixed vector `a`.
Since a `B_{U₁}`-generator's underlying vector is automatically `U₁`-fixed, this
weaker hypothesis is exactly what lets the degree-`0` transition be an iso below an
arbitrary stabilising layer `U₁` (which need not fix all of `A`).
-- blueprint.tex profinite-cohom:topology (ii) (eq norm-mult-U0, single `U₁`-fixed vector) -/
theorem norm_mult_le (U₁ V : OpenNormalSubgroup G)
    (hVU : (V : Subgroup G) ≤ (U₁ : Subgroup G)) {a : A.V}
    (haU : a ∈ invariants (A.ρ.comp (U₁ : Subgroup G).subtype)) :
    (∑ q : G ⧸ (V : Subgroup G), A.ρ q.out a)
      = ((V : Subgroup G).subgroupOf (U₁ : Subgroup G)).index •
          (∑ q : G ⧸ (U₁ : Subgroup G), A.ρ q.out a) := by
  have hle : V ≤ U₁ := hVU
  have haV : a ∈ invariants (A.ρ.comp (V : Subgroup G).subtype) := by
    intro v; exact haU ⟨(v : G), hVU v.property⟩
  set ā : (Rep.quotientToInvariants A (V : Subgroup G)).V := ⟨a, haV⟩ with hā
  -- `N_{U₁/V} ā = [U₁ : V] • a`, since each deck-group action fixes `a`.
  have hT : ((ClassFieldTheory.layerNormTransition (A := A) hle ā :
        (Rep.quotientToInvariants A (U₁ : Subgroup G)).V) : A.V)
      = ((V : Subgroup G).subgroupOf (U₁ : Subgroup G)).index • a := by
    rw [ClassFieldTheory.layerNormTransition_coe_sum]
    have hterm : ∀ s : (U₁ : Subgroup G) ⧸ (V : Subgroup G).subgroupOf (U₁ : Subgroup G),
        A.ρ ((Quotient.out s : (U₁ : Subgroup G)) : G) (ā : A.V) = a := by
      intro s; exact haU (Quotient.out s)
    rw [Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_const, Finset.card_univ]
    congr 1
    rw [Subgroup.index, Nat.card_eq_fintype_card]
  have hkey := ClassFieldTheory.layerNorm_comp_normTransition (A := A) hle ā
  rw [ClassFieldTheory.layerNorm_coe_sum, ClassFieldTheory.layerNorm_coe_sum, hT] at hkey
  rw [← hkey]
  simp only [map_nsmul, Finset.smul_sum]

omit [TotallyDisconnectedSpace G] in
/-- **The relative index scales `B_{U₁}` into `B_V`** for `V ≤ U₁`: for a
`B_{U₁}`-class `b`, `[U₁ : V] • b ∈ B_V`. This is the subgroup-level shadow of
`norm_mult_le` — a `B_{U₁}`-generator `b = N_{G/U₁} y` (with `y ∈ A^{U₁}`) scaled
by `[U₁ : V]` is `N_{G/V} y ∈ B_V`. It is the input showing that the kernel
`B_{U₁}/B_V` of the transition `A^G/B_V → A^G/B_{U₁}` is annihilated by
`[U₁ : V]`, so its `p`-primary part vanishes when `p ∤ [U₁ : V]`.
-- blueprint.tex profinite-cohom:topology (ii) (`[U₁:V]·B_{U₁} ⊆ B_V`; kernel annihilation) -/
theorem normFiltration_relIndex_smul_mem (U₁ V : OpenNormalSubgroup G)
    (hVU : (V : Subgroup G) ≤ (U₁ : Subgroup G)) {b : A.ρ.invariants}
    (hb : b ∈ normFiltration A U₁) :
    ((V : Subgroup G).subgroupOf (U₁ : Subgroup G)).index • b ∈ normFiltration A V := by
  rw [normFiltration, AddSubgroup.mem_map] at hb
  obtain ⟨z, hz, rfl⟩ := hb
  rw [Submodule.mem_toAddSubgroup, normSubmodule, LinearMap.mem_range] at hz
  obtain ⟨yy, rfl⟩ := hz
  have haU : (yy : A.V) ∈ invariants (A.ρ.comp (U₁ : Subgroup G).subtype) := yy.property
  have haV : (yy : A.V) ∈ invariants (A.ρ.comp (V : Subgroup G).subtype) := by
    intro v; exact haU ⟨(v : G), hVU v.property⟩
  -- underlying coset-sum values of the two norm-filtration generators (`norm_fixedRep_coe`)
  have hcoeU : ((invariantsOfInvariantsAddHom A (U₁ : Subgroup G)
        (tateNormToInvariants (Rep.quotientToInvariants A (U₁ : Subgroup G)) yy) :
          A.ρ.invariants) : A.V)
      = ∑ q : G ⧸ (U₁ : Subgroup G), A.ρ q.out (yy : A.V) := norm_fixedRep_coe A U₁ yy
  have hcoeV : ((invariantsOfInvariantsAddHom A (V : Subgroup G)
        (tateNormToInvariants (Rep.quotientToInvariants A (V : Subgroup G)) ⟨(yy : A.V), haV⟩) :
          A.ρ.invariants) : A.V)
      = ∑ q : G ⧸ (V : Subgroup G), A.ρ q.out (yy : A.V) :=
    norm_fixedRep_coe A V ⟨(yy : A.V), haV⟩
  rw [normFiltration, AddSubgroup.mem_map]
  refine ⟨tateNormToInvariants (Rep.quotientToInvariants A (V : Subgroup G)) ⟨(yy : A.V), haV⟩,
    ?_, ?_⟩
  · rw [Submodule.mem_toAddSubgroup, normSubmodule, LinearMap.mem_range]; exact ⟨_, rfl⟩
  · apply Subtype.ext
    simp only [AddSubmonoidClass.coe_nsmul, hcoeU, hcoeV]
    exact norm_mult_le A U₁ V hVU haU

end NormMult

section PadicIso

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
-- `A` is pinned to module-universe `0` to match `finite_tateProfiniteLayer`
-- (`Tate.lean`), which is monomorphic there; the blueprint's coefficients are
-- discrete `G`-modules finitely generated over `ℤ`, i.e. `Type`-small anyway.
variable (A : Rep.{0} ℤ G)

omit [TotallyDisconnectedSpace G] in
/-- **Cofinality of the norm filtration in the `p`-adic filtration.** With `U_0` fixing all of
`A` and `p^∞ ∣ #G` (for every `n` an open normal `V` with `pⁿ ∣ #(G/V)`), for every `N` some
`B_V = normFiltration A V` lies in `p^N · A^G`: pick `V' ⊓ U_0` from `hG` at
`N + v_p([G:U_0])`, so that `p^N ∣ [U_0 : V]`, and apply `normFiltration_le_pow`. -/
theorem exists_normFiltration_le_pow {U0 : OpenNormalSubgroup G}
    (hfix : ∀ (a : A.V) (g : (U0 : Subgroup G)), A.ρ g a = a) (p : ℕ) [Fact p.Prime]
    (hG : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G))) (N : ℕ) :
    ∃ V : OpenNormalSubgroup G,
      normFiltration A V ≤ AddMonoidHom.range ((smulAddHom ℤ A.ρ.invariants) ((p : ℤ) ^ N)) := by
  have hp : p.Prime := Fact.out
  set d := (U0 : Subgroup G).index with hd_def
  have hd0 : d ≠ 0 := Subgroup.index_ne_zero_of_finite
  obtain ⟨V', hV'⟩ := hG (N + d.factorization p)
  have hV'idx : (p : ℕ) ^ (N + d.factorization p) ∣ (V' : Subgroup G).index := by
    rw [Subgroup.index_eq_card]; exact hV'
  refine ⟨V' ⊓ U0, ?_⟩
  set V : OpenNormalSubgroup G := V' ⊓ U0 with hV_def
  have hVU0 : (V : Subgroup G) ≤ (U0 : Subgroup G) := inf_le_right
  have hVV' : (V : Subgroup G) ≤ (V' : Subgroup G) := inf_le_left
  have hVindex_ne : (V : Subgroup G).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hdvdV : p ^ (N + d.factorization p) ∣ (V : Subgroup G).index :=
    hV'idx.trans (Subgroup.index_dvd_of_le hVV')
  have hmul : ((V : Subgroup G).subgroupOf (U0 : Subgroup G)).index * d
      = (V : Subgroup G).index := by
    rw [hd_def]; exact Subgroup.relIndex_mul_index hVU0
  set m := ((V : Subgroup G).subgroupOf (U0 : Subgroup G)).index with hm_def
  have hm_ne : m ≠ 0 := by
    intro h; rw [h, zero_mul] at hmul; exact hVindex_ne hmul.symm
  have hpN : p ^ N ∣ m := by
    rw [hp.pow_dvd_iff_le_factorization hm_ne]
    have hfac : N + d.factorization p ≤ ((V : Subgroup G).index).factorization p :=
      (hp.pow_dvd_iff_le_factorization hVindex_ne).mp hdvdV
    rw [← hmul, Nat.factorization_mul hm_ne hd0] at hfac
    simp only [Finsupp.coe_add, Pi.add_apply] at hfac; omega
  have hdvdZ : (p : ℤ) ^ N ∣ (m : ℤ) := by
    have := Int.natCast_dvd_natCast.mpr hpN
    push_cast at this ⊢; exact this
  exact normFiltration_le_pow A U0 V hfix hVU0 p N hdvdZ

-- Performance: measured cost of the proof below is ~700 heartbeats
-- (`hygiene-heartbeats-20`); the former `maxHeartbeats 1600000` override was
-- stale scaffolding from development and has been retired (no override needed).
/-- **The degree-`0` `p`-primary Tate group is the `p`-adic completion of `A^G`**
(`profinite-cohom:topology`(ii)). For `A` a discrete `G`-module finitely generated
over `ℤ` and a prime `p` with `p^∞ ∣ #G` — encoded as: for every `n` there is an
open normal `V` with `pⁿ ∣ #(G/V)` — the blueprint asserts `Ĥ⁰(G, A)(p) ≅ A^G ⊗ ℤ_p`.

Discreteness (`hd : IsDiscrete A`) is part of the blueprint's standing hypothesis
(blueprint.tex line 5429: "a discrete `G`-module"); it is what makes the kernel
of the action open, hence yields a fixing layer `U_0` (`exists_openNormal_fixed`).

Faithful model: the blueprint defines the `p`-part of the degree-`0` profinite
Tate group as `Ĥ⁰(G, A)(p) = varprojlim_V (A^G/N_{G/V}A^V)(p)`, i.e. exactly
`invLimPrimary (normFiltration A) p` (NOT the abstract
`AddCommGroup.primaryComponent` of the limit; see the design note in
`TateProfiniteZeroInvLim.lean`).

Proof (blueprint lines 5464–5489): apply `norm_padic_cofinal` to `B = A^G` with
the norm filtration `B_V = N_{G/V}A^V = normFiltration A V`, verifying:

* `hfin`: each `A^G/B_V ≅ Ĥ⁰(G/V, A^V)` is finite (`tateProfiniteLayerZeroIso` +
  `finite_tateProfiniteLayer`);
* `hdir`: downward directedness by intersecting open normal subgroups (`V ⊓ U`)
  and `normFiltration_mono`;
* `hcof`: pick a fixing `U_0`; from `p^∞ ∣ #G` (`hG`) choose an open normal
  `V ⊆ U_0` with `p^N ∣ [U_0:V]`, then `normFiltration_le_pow` gives
  `B_V ⊆ p^N·A^G`. The extra factor `[G:U_0]` is absorbed by taking `hG` at
  `N + v_p([G:U_0])`.
-- blueprint.tex profinite-cohom:topology (ii) (`Ĥ⁰(G,A)(p) ≅ A^G ⊗ ℤ_p`)
-- blueprint.tex profinite-cohom:norm-padic-cofinal -/
noncomputable def tateProfiniteZero_padic_addEquiv [Module.Finite ℤ A]
    (hd : IsDiscrete A) (p : ℕ) [Fact p.Prime]
    (hG : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G))) :
    ↥(invLimPrimary (normFiltration A) p) ≃+
      TensorProduct ℤ ((Rep.invariantsFunctor ℤ G).obj A) ℤ_[p] := by
  -- Length (≈90 lines, most of it comments): the construction is one application of
  -- `normPadicCofinalEquiv` to `B = A^G`, `B_ = normFiltration A`; the three hypotheses
  -- `hfin`/`hdir`/`hcof` and the final `Module ℤ` bridge are short. The one sizeable
  -- argument, the cofinality `hcof`, is extracted as `exists_normFiltration_le_pow`. What is
  -- left is instance plumbing forced by the two `Subsingleton`-equal `Module ℤ` structures on
  -- `A^G` (`AddCommGroup.toIntModule` in `normPadicCofinalEquiv`, `Submodule.module` in the
  -- target), bridged by the identity `ℤ`-linear equivalence; not circular.
  classical
  -- Pin the ambient `ℤ`-module on `A.V` to the `Rep`'s own `A.hV2`, so that every
  -- bare `A.ρ.invariants` we write resolves to the SAME submodule that
  -- `normFiltration A` was defined over (default search would otherwise pick
  -- `AddCommGroup.toIntModule ↑A`, conflicting with `A.ρ`'s baked instance).
  letI iAV : Module ℤ A.V := A.hV2
  -- Fixing layer `U_0` (needs `Module.Finite ℤ A.V`, from the theorem hypothesis). Since
  -- Mathlib #44219 the hypothesis is already stated over `A.hV2`, so no transport is needed.
  haveI hAV : Module.Finite ℤ A.V := inferInstance
  -- `def` (Type-valued) context: destructure the existential via `choose`, since
  -- `Exists.casesOn` may only eliminate into `Prop` (not the `≃+` goal).
  let U0 := (exists_openNormal_fixed A hd).choose
  have hfix := (exists_openNormal_fixed A hd).choose_spec
  -- `A^G = A.ρ.invariants` is a submodule of the Noetherian f.g. `A.V`, hence f.g.
  haveI hnoeth : IsNoetherian ℤ A.V :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ A.V
  have hFG : A.ρ.invariants.FG := hnoeth.noetherian _
  -- `norm_padic_cofinal` needs `Module.Finite` over `AddCommGroup.toIntModule` (the
  -- default on `↥A.ρ.invariants`); transport the `Submodule.module` copy from `hFG`.
  haveI hBfin : Module.Finite ℤ (↥A.ρ.invariants) :=
    @Module.Finite.equiv ℤ (↥A.ρ.invariants) (↥A.ρ.invariants) _ _
      A.ρ.invariants.module _ (AddCommGroup.toIntModule _)
      (Module.Finite.iff_fg.mpr hFG)
      (@AddEquiv.toIntLinearEquiv (↥A.ρ.invariants) (↥A.ρ.invariants) _ _
        A.ρ.invariants.module (AddCommGroup.toIntModule _)
        (AddEquiv.refl (↥A.ρ.invariants)))
  -- `hdir`: downward directedness by intersecting open normal subgroups.
  have hdir : ∀ V U : OpenNormalSubgroup G, ∃ W : OpenNormalSubgroup G,
      normFiltration A W ≤ normFiltration A V ∧
      normFiltration A W ≤ normFiltration A U := fun V U =>
    ⟨V ⊓ U, normFiltration_mono A inf_le_left, normFiltration_mono A inf_le_right⟩
  -- Apply the cofinality lemma; then bridge the `Module ℤ` instance on `A^G`.
  -- `hfin`/`hcof` are supplied as holes so their goal types carry *exactly* the
  -- instances `norm_padic_cofinal` expects on `A^G` (avoiding a re-synthesized
  -- diamond that made the transport `isDefEq`-pathological).
  -- The tensor from `norm_padic_cofinal` is over `AddCommGroup.toIntModule A^G`,
  -- the target over `((invariantsFunctor ℤ G).obj A).isModule`. Both `Module ℤ`
  -- structures on `A^G` are `Subsingleton`-equal; `AddEquiv.toIntLinearEquiv`
  -- (ℤ-linearity of the identity is automatic) reconciles them without rewriting
  -- inside the enormous tensor carrier.
  refine (normPadicCofinalEquiv (p := p) (normFiltration A) ?_ hdir ?_).trans ?_
  · -- `hfin`: each `A^G / B_V ≅ Ĥ⁰(G/V, A^V)` is finite (clause (i)).
    -- NB: keep this `have` *unannotated* — writing out the `Finite (…)` type under
    -- the `letI iAV` forces a re-elaboration of `Rep.quotientToInvariants`/`tateCohomology`
    -- over `A.hV2` whose `isDefEq` against the lemmas' (file-default) types is
    -- `whnf`-pathological.
    intro V
    have := finite_tateProfiniteLayer A V 0
    -- `tateProfiniteLayerZeroIso A V : Ĥ⁰(G/V, A^V) ≅ (A^G ⧸ B_V)` (as a `ModuleCat`
    -- iso whose carrier is defeq to the goal quotient) transports finiteness.
    exact Finite.of_equiv _ (tateProfiniteLayerZeroIso A V).toLinearEquiv.toEquiv
  · -- `hcof`: `exists_normFiltration_le_pow`, up to the `Subsingleton`-equal `Module ℤ`
    -- structures on `A^G` (`Submodule.module` there, `AddCommGroup.toIntModule` here).
    intro N
    obtain ⟨V, hV⟩ := exists_normFiltration_le_pow A hfix p hG N
    exact ⟨V, by convert hV using 2⟩
  · -- Bridge `A^G ⊗ ℤ_p` from `norm_padic_cofinal`'s `AddCommGroup.toIntModule`
    -- copy of `A^G` to the target's `((invariantsFunctor ℤ G).obj A).isModule` copy,
    -- via the identity `ℤ`-linear equivalence (`ℤ`-linearity of the identity is
    -- automatic). The two `Module ℤ` structures on `A^G` are `Subsingleton`-equal.
    -- `norm_padic_cofinal`'s output tensor is over `AddCommGroup.toIntModule` on `A^G`,
    -- while the target tensor is over `((invariantsFunctor ℤ G).obj A).isModule`. Both
    -- `Module ℤ` structures on the common carrier `↥A.ρ.invariants` are `Subsingleton`-
    -- equal, so the identity is `ℤ`-linear; tensoring it with `id` on `ℤ_[p]`
    -- (via `TensorProduct.congr`) reconciles the two carriers WITHOUT rewriting inside
    -- the enormous tensor type.
    refine (TensorProduct.congr ?_ (LinearEquiv.refl ℤ ℤ_[p])).toAddEquiv
    exact @AddEquiv.toIntLinearEquiv (↥A.ρ.invariants) (↥((invariantsFunctor ℤ G).obj A))
      _ _ (AddCommGroup.toIntModule _) ((invariantsFunctor ℤ G).obj A).isModule
      { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl }

/-- The cofinality hypothesis `hcof` that `tateProfiniteZero_padic_addEquiv` feeds to
`normPadicCofinalEquiv`, stated over the `AddCommGroup.toIntModule` structure on `A^G` that
`normPadicCofinalEquiv` uses (`exists_normFiltration_le_pow` is over the `Submodule.module` copy;
the two are `Subsingleton`-equal, hence `convert`). -/
theorem exists_normFiltration_le_smulRange [Module.Finite ℤ A] (hd : IsDiscrete A)
    (p : ℕ) [Fact p.Prime]
    (hG : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G))) (N : ℕ) :
    ∃ V : OpenNormalSubgroup G, normFiltration A V ≤ AddMonoidHom.range
      ((@smulAddHom ℤ ↥A.ρ.invariants _ _ (AddCommGroup.toIntModule _)) ((p : ℤ) ^ N)) := by
  obtain ⟨V, hV⟩ :=
    exists_normFiltration_le_pow A (exists_openNormal_fixed A hd).choose_spec p hG N
  exact ⟨V, by convert hV using 2⟩

/-- `tateProfiniteZero_padic_addEquiv` applied to `x` is `normPadicCofinalEquiv` followed by the
identity `Module ℤ` transport `A^G ⊗ ℤ_p → (invariantsFunctor ℤ G).obj A ⊗ ℤ_p`. The hypotheses
`hfin`/`hdir`/`hcof` of `normPadicCofinalEquiv` (and its `Module.Finite` instance) are free
(`Prop`s, so any proofs agree with the ones the `def` builds), so consumers rewrite with this
lemma instead of unfolding the definition. -/
theorem tateProfiniteZero_padic_addEquiv_apply [Module.Finite ℤ A]
    (hd : IsDiscrete A) (p : ℕ) [Fact p.Prime]
    (hG : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G)))
    [@Module.Finite ℤ ↥A.ρ.invariants _ _ (AddCommGroup.toIntModule _)]
    (hfin hdir hcof) (x : ↥(invLimPrimary (normFiltration A) p)) :
    tateProfiniteZero_padic_addEquiv A hd p hG x
      = TensorProduct.congr
          (@AddEquiv.toIntLinearEquiv (↥A.ρ.invariants) (↥((invariantsFunctor ℤ G).obj A))
            _ _ (AddCommGroup.toIntModule _) ((invariantsFunctor ℤ G).obj A).isModule
            { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
              map_add' := fun _ _ => rfl })
          (LinearEquiv.refl ℤ ℤ_[p])
          (normPadicCofinalEquiv p (normFiltration A) hfin hdir hcof x) :=
  rfl

/-- Nonempty corollary of the canonical `tateProfiniteZero_padic_addEquiv`, kept as
a drop-in for existing consumers. -/
-- blueprint.tex profinite-cohom:topology (ii) (`Ĥ⁰(G,A)(p) ≅ A^G ⊗ ℤ_p`)
theorem tateProfiniteZero_padic_iso [Module.Finite ℤ A]
    (hd : IsDiscrete A) (p : ℕ) [Fact p.Prime]
    (hG : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G))) :
    Nonempty (↥(invLimPrimary (normFiltration A) p) ≃+
      TensorProduct ℤ ((Rep.invariantsFunctor ℤ G).obj A) ℤ_[p]) :=
  ⟨tateProfiniteZero_padic_addEquiv A hd p hG⟩

end PadicIso

end ContinuousCohomology
