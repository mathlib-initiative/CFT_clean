/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers

public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Nested invariants and Noether's third isomorphism

For a group `Γ`, normal subgroups `K ≤ N`, and a representation `M : Rep k Γ`,
the `N`-invariants of `M` coincide with the `N/K`-invariants of the
`K`-invariants: `M^N = (M^K)^{N/K}`.  This is the representation-theoretic form
of "invariants factor through a normal subgroup".

## Main definitions

* `ContinuousCohomology.nestedInvariantsIso M K N hKN` — the representation
  isomorphism
  `Rep.res e.toMonoidHom (Rep.quotientToInvariants M N) ≅`
  `Rep.quotientToInvariants (Rep.quotientToInvariants M K) (N.map (mk' K))`
  where `e := QuotientGroup.quotientQuotientEquivQuotient K N hKN` is Noether's
  third isomorphism `(Γ ⧸ K) ⧸ (N/K) ≃* Γ ⧸ N`.  On underlying vectors it is the
  identity: both sides are the submodule of `M`-vectors fixed by `N`.

Note on names: `cft`'s thin alias `fixedRep A U` is spelled `Rep.quotientToInvariants A U`
throughout this repository (the alias was deleted with the rest of the thin wrappers over
Mathlib; see `tasks/sources/retirement_map.json`).  The `## Reuse` reference below keeps the
old spelling only because it names the retired alias.

## Faithfulness

Stated for general `k`, `Γ`, `M` (no finiteness); it is pure Noether-third-iso
bookkeeping.  `N.map (QuotientGroup.mk' K)` is `Subgroup.Normal` via the Mathlib
instance `QuotientGroup.map_normal` along the surjection `mk' K`.

## Reuse

`ContinuousCohomology.fixedRep` (= `Rep.quotientToInvariants`),
`QuotientGroup.quotientQuotientEquivQuotient`
(`Mathlib/GroupTheory/QuotientGroup/Basic.lean`), and `Rep.mkIso` /
`Representation.Equiv.mk`.  The construction mirrors
`ContinuousCohomology.fixedRepCompatIso`.
-/

@[expose] public section

open CategoryTheory Rep Representation QuotientGroup

namespace ContinuousCohomology

universe u

section NestedInvariants

variable {k Γ : Type u} [CommRing k] [Group Γ]
variable (M : Rep k Γ) (K N : Subgroup Γ) [K.Normal] [N.Normal]

omit [K.Normal] [N.Normal] in
/-- Membership half: an `N`-fixed vector is `K`-fixed (`K ≤ N`). -/
theorem mem_invariants_K_of_mem_invariants_N (hKN : K ≤ N)
    (x : invariants (M.ρ.comp N.subtype)) :
    x.val ∈ invariants (M.ρ.comp K.subtype) := by
  intro s
  exact x.property ⟨s.val, hKN s.property⟩

omit [N.Normal] in
/-- Membership half: the `K`-fixed vector underlying an `N`-fixed vector is fixed
by `N/K` inside `M^K`. -/
theorem mem_invariants_NK_of_mem_invariants_N (hKN : K ≤ N)
    (x : invariants (M.ρ.comp N.subtype)) :
    (⟨x.val, mem_invariants_K_of_mem_invariants_N M K N hKN x⟩ :
        invariants (M.ρ.comp K.subtype)) ∈
      invariants ((Rep.quotientToInvariants M K).ρ.comp (N.map (QuotientGroup.mk' K)).subtype) := by
  intro q
  obtain ⟨n, hn, hnq⟩ := Subgroup.mem_map.1 q.property
  apply Subtype.ext
  change ((Rep.quotientToInvariants M K).ρ (q : Γ ⧸ K) ⟨x.val, _⟩ : M) = x.val
  rw [show (q : Γ ⧸ K) = QuotientGroup.mk n from hnq.symm]
  change M.ρ n x.val = x.val
  exact x.property ⟨n, hn⟩

omit [N.Normal] in
/-- Membership half: a vector of `(M^K)^{N/K}` is `N`-fixed inside `M`. -/
theorem mem_invariants_N_of_mem_invariants_NK
    (y : invariants ((Rep.quotientToInvariants M K).ρ.comp (N.map (QuotientGroup.mk' K)).subtype)) :
    (y.val.val : M) ∈ invariants (M.ρ.comp N.subtype) := by
  intro n
  have hmem : (QuotientGroup.mk (n : Γ) : Γ ⧸ K) ∈ N.map (QuotientGroup.mk' K) :=
    Subgroup.mem_map_of_mem _ n.property
  have hy := y.property ⟨QuotientGroup.mk (n : Γ), hmem⟩
  have := congrArg (Subtype.val) hy
  simpa using this

/-- **Nested-invariants linear equivalence** `M^N ≃ₗ (M^K)^{N/K}`, the identity
on underlying `M`-vectors. -/
noncomputable def nestedInvariantsLinearEquiv (hKN : K ≤ N) :
    invariants (M.ρ.comp N.subtype) ≃ₗ[k]
      invariants ((Rep.quotientToInvariants M K).ρ.comp (N.map (QuotientGroup.mk' K)).subtype) where
  toFun x := ⟨⟨x.val, mem_invariants_K_of_mem_invariants_N M K N hKN x⟩,
    mem_invariants_NK_of_mem_invariants_N M K N hKN x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨y.val.val, mem_invariants_N_of_mem_invariants_NK M K N y⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [N.Normal] in
@[simp]
theorem nestedInvariantsLinearEquiv_apply_coe (hKN : K ≤ N)
    (x : invariants (M.ρ.comp N.subtype)) :
    (((nestedInvariantsLinearEquiv M K N hKN x).val :
        invariants (M.ρ.comp K.subtype)) : M) = x.val :=
  rfl

/-- **Nested-invariants representation isomorphism** (Noether's third iso form):
`Rep.res e.toMonoidHom (Rep.quotientToInvariants M N) ≅`
`Rep.quotientToInvariants (Rep.quotientToInvariants M K) (N/K)`, where
`e := QuotientGroup.quotientQuotientEquivQuotient K N hKN : (Γ ⧸ K) ⧸ (N/K) ≃* Γ ⧸ N`.
On underlying vectors it is the identity: `M^N = (M^K)^{N/K}`. -/
-- blueprint.tex foundations (invariants factor through a normal subgroup: M^N = (M^K)^{N/K})
noncomputable def nestedInvariantsIso (hKN : K ≤ N) :
    Rep.res (QuotientGroup.quotientQuotientEquivQuotient K N hKN).toMonoidHom
        (Rep.quotientToInvariants M N) ≅
      Rep.quotientToInvariants (Rep.quotientToInvariants M K) (N.map (QuotientGroup.mk' K)) :=
  Rep.mkIso <| Representation.Equiv.mk (nestedInvariantsLinearEquiv M K N hKN) <| by
    intro g
    refine QuotientGroup.induction_on g fun a => ?_
    refine QuotientGroup.induction_on a fun b => ?_
    ext x
    -- `e.toMonoidHom (mk (mk b)) = mk b` (Noether III on representatives)
    have he : (QuotientGroup.quotientQuotientEquivQuotient K N hKN).toMonoidHom
        (QuotientGroup.mk (QuotientGroup.mk b)) = (QuotientGroup.mk b : Γ ⧸ N) := by
      simp [QuotientGroup.quotientQuotientEquivQuotient,
        QuotientGroup.map_mk K N (MonoidHom.id Γ) hKN]
    -- both sides reduce, on the underlying `M`-vector, to `M.ρ b x.1`
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply, he,
      Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
      LinearMap.coe_restrict_apply]
    rfl

/-- Carrier lemma pinning `(nestedInvariantsIso M K N hKN).hom` on underlying
vectors to the identity on `M`. -/
@[simp]
theorem nestedInvariantsIso_hom_apply_coe (hKN : K ≤ N)
    (x : invariants (M.ρ.comp N.subtype)) :
    ((((nestedInvariantsIso M K N hKN).hom.hom x :
        invariants ((Rep.quotientToInvariants M K).ρ.comp
          (N.map (QuotientGroup.mk' K)).subtype)).val :
        invariants (M.ρ.comp K.subtype)) : M) = x.val :=
  nestedInvariantsLinearEquiv_apply_coe M K N hKN x

end NestedInvariants

end ContinuousCohomology
