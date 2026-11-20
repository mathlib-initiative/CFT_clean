/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers


/-!
# Part 9: the reciprocity-inflation bridge — layer-rep transport (`cf:rec`)

Deliverable 1 of the reciprocity-inflation bridge (parent
`class-formations-9-1-2`).

Setting: `A : Rep k G` and two normal subgroups `U K : Subgroup G` with `U ≤ K`.
Put `Γ := G ⧸ U`, `Δ := K.map (mk' U)` (the image `K/U` of `K` in `Γ`, normal in
`Γ`), and `e : Γ ⧸ Δ ≃* G ⧸ K` = Noether's third-isomorphism iso
`QuotientGroup.quotientQuotientEquivQuotient U K h`.

The main result `layerQuotientInvariantsIso` is a `Rep k (Γ ⧸ Δ)` isomorphism

  `(Rep.quotientToInvariants A U).quotientToInvariants Δ  ≅
      Rep.res e.toMonoidHom (Rep.quotientToInvariants A K)`

identifying the iterated fixed module `((A^U)^Δ)` with `A^K` (the identity on
underlying `A`-vectors) and intertwining the two `Γ ⧸ Δ`-actions across `e`.

This mirrors the *finite* degree-`0` invariants identification
`invariantsQuotientIso`/`invariantsQuotientFwd`/`Bwd` in
`CFT/FiniteReciprocity/Inflation.lean` (same nested-subtype `codRestrict`
pattern), but additionally transports the group action along the third-iso `e`
(compare the `res`-transported `restrictedInfTransCoeffIso` in
`RestrictedDeflationNeg.lean` and `fixedInvariantsEquiv` in
`ReciprocityLayerData.lean`).
-/

@[expose] public section

open CategoryTheory Rep groupCohomology
-- `ContinuousCohomology.fixedRep` was retired in favour of Mathlib's
-- `Rep.quotientToInvariants` (TechDebt.md §C4; the `fixedRep` row of
-- tasks/sources/retirement_map.json).  Each `fixedRep X U` of the ported source
-- is therefore spelled `Rep.quotientToInvariants X U` below: the same term.

namespace ClassFieldTheory

universe u

section Bridge

variable {k G : Type u} [CommRing k] [Group G]
variable (A : Rep k G) {U K : Subgroup G} [U.Normal] [K.Normal]

omit [K.Normal] in
/-- On underlying `A`-vectors, an element of `((A^U)^Δ)` (with `Δ = K/U ≤ Γ = G⧸U`)
is `K`-invariant: if `y` is fixed by all of `Δ` then `y.1.1 ∈ A^K`.  Every `s ∈ K`
maps to `mk' U s ∈ Δ`, and the `Δ`-action on `(A^U)^Δ` is `A.ρ s` on underlying
vectors. -/
-- blueprint.tex cf:rec (domain identification `((A^U)^Δ) = A^K`, forward membership)
lemma mem_invariants_K_of_fixedByDelta
    (y : Representation.invariants
      ((Rep.quotientToInvariants A U).ρ.comp (K.map (QuotientGroup.mk' U)).subtype)) :
    (y.val.val : A) ∈ Representation.invariants (A.ρ.comp K.subtype) := by
  rw [Representation.mem_invariants]
  intro s
  have hmem : QuotientGroup.mk' U s.val ∈ K.map (QuotientGroup.mk' U) :=
    Subgroup.mem_map_of_mem _ s.property
  have hfix := congrArg (fun z => (z.val : A)) (y.property ⟨QuotientGroup.mk' U s.val, hmem⟩)
  simpa [Rep.quotientToInvariants, QuotientGroup.mk'_apply,
    Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
    LinearMap.coe_restrict_apply] using hfix

omit [U.Normal] [K.Normal] in
/-- A `K`-invariant of `A` is in particular `U`-invariant (`U ≤ K`). -/
lemma mem_invariants_U_of_mem_invariants_K (h : U ≤ K)
    (x : Representation.invariants (A.ρ.comp K.subtype)) :
    (x.val : A) ∈ Representation.invariants (A.ρ.comp U.subtype) := by
  rw [Representation.mem_invariants]
  exact fun u => x.property ⟨u.val, h u.property⟩

omit [K.Normal] in
/-- A `K`-invariant of `A`, viewed inside `A^U`, is fixed by all of `Δ = K/U`, i.e.
lies in `((A^U)^Δ)`. -/
-- blueprint.tex cf:rec (domain identification `A^K ⊆ ((A^U)^Δ)`, backward membership)
lemma mem_fixedByDelta_of_mem_invariants_K (h : U ≤ K)
    (x : Representation.invariants (A.ρ.comp K.subtype)) :
    (⟨x.val, mem_invariants_U_of_mem_invariants_K A h x⟩ :
        Representation.invariants (A.ρ.comp U.subtype)) ∈
      Representation.invariants
        ((Rep.quotientToInvariants A U).ρ.comp (K.map (QuotientGroup.mk' U)).subtype) := by
  rw [Representation.mem_invariants]
  rintro ⟨d, hd⟩
  obtain ⟨s, hs, rfl⟩ := Subgroup.mem_map.1 hd
  apply Subtype.ext
  simpa [Rep.quotientToInvariants, QuotientGroup.mk'_apply,
    Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
    LinearMap.coe_restrict_apply] using x.property ⟨s, hs⟩

/-- **The underlying linear equivalence `((A^U)^Δ) ≃ₗ A^K`** of the layer-rep
identification.  Identity on underlying `A`-vectors: `⟨⟨a, _⟩, _⟩ ↦ ⟨a, _⟩`
forward, `⟨a, _⟩ ↦ ⟨⟨a, _⟩, _⟩` backward. -/
-- blueprint.tex cf:rec (domain identification `((A^U)^Δ) = A^K`, linear part)
noncomputable def layerQuotientInvariantsLinearEquiv (h : U ≤ K) :
    Representation.invariants
        ((Rep.quotientToInvariants A U).ρ.comp (K.map (QuotientGroup.mk' U)).subtype) ≃ₗ[k]
      Representation.invariants (A.ρ.comp K.subtype) where
  toFun y := ⟨y.val.val, mem_invariants_K_of_fixedByDelta A y⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨⟨x.val, mem_invariants_U_of_mem_invariants_K A h x⟩,
    mem_fixedByDelta_of_mem_invariants_K A h x⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [K.Normal] in
@[simp]
lemma layerQuotientInvariantsLinearEquiv_coe (h : U ≤ K)
    (y : Representation.invariants
      ((Rep.quotientToInvariants A U).ρ.comp (K.map (QuotientGroup.mk' U)).subtype)) :
    ((layerQuotientInvariantsLinearEquiv A h y : _) : A) = (y.val.val : A) :=
  rfl

omit [K.Normal] in
/-- The inverse of `layerQuotientInvariantsLinearEquiv` is the identity on underlying
`A`-vectors (the API consumers rewrite with instead of unfolding the definition). -/
@[simp]
lemma layerQuotientInvariantsLinearEquiv_symm_coe (h : U ≤ K)
    (x : Representation.invariants (A.ρ.comp K.subtype)) :
    (((layerQuotientInvariantsLinearEquiv A h).symm x).val.val : A) = (x.val : A) :=
  rfl

/-- **Deliverable 1: the layer-rep isomorphism**
`((A^U)^Δ) ≅ A^K` transported along the third-isomorphism iso
`e : Γ ⧸ Δ ≃* G ⧸ K`.  As an iso of `Rep k (Γ ⧸ Δ)`:

  `(Rep.quotientToInvariants A U).quotientToInvariants Δ  ≅
      Rep.res e.toMonoidHom (Rep.quotientToInvariants A K)`.

On underlying vectors it is the identity `((A^U)^Δ) = A^K` inside `A`
(`layerQuotientInvariantsLinearEquiv`); equivariance across `e` follows because
both `Γ ⧸ Δ`-actions are ultimately `A.ρ g` on representatives
`q = mk (mk g)`. -/
-- blueprint.tex cf:rec (layer-rep identification `(A^U)^Δ ≅ (A^K)|_e`)
noncomputable def layerQuotientInvariantsIso (h : U ≤ K) :
    (Rep.quotientToInvariants A U).quotientToInvariants (K.map (QuotientGroup.mk' U)) ≅
      Rep.res (QuotientGroup.quotientQuotientEquivQuotient U K h).toMonoidHom
        (Rep.quotientToInvariants A K) :=
  Rep.mkIso <| Representation.Equiv.mk (layerQuotientInvariantsLinearEquiv A h) <| by
    intro q
    refine LinearMap.ext fun y => ?_
    apply Subtype.ext
    induction q using QuotientGroup.induction_on with
    | _ q0 =>
      induction q0 using QuotientGroup.induction_on with
      | _ g =>
        rfl

/-- `(layerQuotientInvariantsIso A h).inv` is the identity on underlying `A`-vectors (the API
consumers rewrite with instead of unfolding the `Rep.mkIso` construction). -/
@[simp]
lemma layerQuotientInvariantsIso_inv_hom_coe (h : U ≤ K)
    (x : Rep.res (QuotientGroup.quotientQuotientEquivQuotient U K h).toMonoidHom
      (Rep.quotientToInvariants A K)) :
    (((layerQuotientInvariantsIso A h).inv.hom x).val.val : A) = (x.val : A) :=
  rfl

/-- `(layerQuotientInvariantsIso A h).hom` is the identity on underlying `A`-vectors. -/
@[simp]
lemma layerQuotientInvariantsIso_hom_hom_coe (h : U ≤ K)
    (y : (Rep.quotientToInvariants A U).quotientToInvariants (K.map (QuotientGroup.mk' U))) :
    (((layerQuotientInvariantsIso A h).hom.hom y).val : A) = (y.val.val : A) :=
  rfl

end Bridge

end ClassFieldTheory
