/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.RestrictionLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.CorestrictionLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayerResSquare

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeCompat


/-!
# Coefficient corestriction (trace) for a finite layer `A^{H∩V} → A^V`

This module supplies the **coefficient half** of the finite-layer corestriction
across the proper coefficient inclusion `fixedInclRes : A^V ↪ A^{H∩V}`
(`CFT/ProfiniteCohomology/RestrictionLimit.lean`).

For a `G`-representation `A`, a subgroup `H ⊆ G`, and an open normal `V ⊴ G` such
that the layer index `[V : H∩V]` is finite, we build the trace/norm map going the
*other* way across the inclusion,
`coeffTr : A^{H∩V} → A^V`, `a ↦ Σ_{c ∈ (H∩V)\V} A.ρ c⁻¹ a`, the norm over a
transversal of `V ⧸ (H∩V)`.  Here `H∩V` is modelled — matching `fixedInclRes` —
as `V.subgroupOf H` (an intersection viewed inside `H`), while the trace naturally
runs over the copy `H.subgroupOf V` of the same intersection inside `V`; the two
carve out the *same* submodule of the ambient module of `A`.

The key identity is
`coeffTr ∘ (fixedInclRes coefficient inclusion) = [V : H∩V] • id` on `A^V`
(`coeffTr_comp_fixedInclRes`): each `V`-translate of a `V`-invariant element is
itself, so the trace of the inclusion multiplies by the number of cosets.

This is the genuine coefficient corestriction, reusing the norm-over-a-transversal
`TateCohomology.corNormRaw` and its degree-0 evaluation
`corNormRaw_apply_of_invariants` from `CFT/Foundations/`.

* `-- blueprint.tex foundations:cor-res (Cor. 1.21)`
* `-- blueprint.tex foundations:res-sylow (Prop)`
-/

@[expose] public section

open CategoryTheory Rep Representation groupCohomology TateCohomology

namespace ContinuousCohomology

-- Route P (p15-finite-refactor-6-3): hypothesis binders [Fintype _] -> [Finite _];
-- enumerations are supplied locally via Fintype.ofFinite (Route-P idiom).

/-- Enumerations of the finite quotients are supplied by `Fintype.ofFinite` (the named
replacement of a file-level `attribute [local instance] Fintype.ofFinite`). -/
noncomputable local instance instFintypeOfFiniteFiniteLayerCoeffTrace (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

section CoeffTrace

variable {k G : Type u} [CommRing k] [Group G]
variable (A : Rep k G) (H : Subgroup G) (V : Subgroup G) [V.Normal]

/-- The copy of `H ∩ V` inside `V` (as opposed to `V.subgroupOf H`, the copy
inside `H` used by `fixedInclRes`): `H.subgroupOf V = {v : V | v ∈ H}`. The layer
index `[V : H∩V]` is `(H.subgroupOf V).index`. -/
-- blueprint.tex foundations:res-sylow (`H ∩ V` inside `V`)
abbrev interInV : Subgroup V := H.subgroupOf V

omit [V.Normal] in
/-- Bridge: an element that is invariant under `V.subgroupOf H` (the `fixedInclRes`
model of `A^{H∩V}`) is invariant under `H.subgroupOf V` inside the restricted
representation `A|_V`. Both express `A.ρ g a = a` for every `g ∈ H ∩ V`. -/
-- blueprint.tex foundations:res-sylow (matching the two copies of `H ∩ V`)
theorem mem_invariants_interInV
    (a : invariants ((Rep.res H.subtype A).ρ.comp (V.subgroupOf H).subtype)) :
    (a : A) ∈ invariants ((Rep.res (interInV H V).subtype (Rep.res V.subtype A)).ρ) := by
  intro g
  -- `g : ↥(H.subgroupOf V)`; its underlying `G`-element lies in both `H` and `V`.
  set gG : G := ((g : V) : G) with hgG
  have hgV : gG ∈ V := (g : V).2
  have hgH : gG ∈ H := (Subgroup.mem_subgroupOf).mp g.2
  -- feed `⟨⟨gG, hgH⟩, ⟨gG,hgH⟩ ∈ V.subgroupOf H⟩ : ↥(V.subgroupOf H)` into invariance of `a`.
  have hmem : (⟨gG, hgH⟩ : H) ∈ V.subgroupOf H := (Subgroup.mem_subgroupOf).mpr hgV
  simpa using a.2 ⟨⟨gG, hgH⟩, hmem⟩

variable [Finite (V ⧸ interInV H V)]

/-- The **coefficient corestriction (trace)** `A^{H∩V} → A^V`,
`a ↦ Σ_{c ∈ (H∩V)\V} A.ρ c⁻¹ a`, the norm over a transversal of `V ⧸ (H∩V)`.
The source is `A^{H∩V}` in the `fixedInclRes` model (`V.subgroupOf H`); the sum is
the `TateCohomology.corNormRaw` of the restricted representation `A|_V` for the
subgroup `H.subgroupOf V`, and it lands in `A^V` because the input is `H∩V`-invariant. -/
-- blueprint.tex foundations:cor-res (Cor. 1.21) — coefficient trace `A^{H∩V} → A^V`
noncomputable def coeffTr :
    invariants ((Rep.res H.subtype A).ρ.comp (V.subgroupOf H).subtype) →ₗ[k]
      invariants (A.ρ.comp V.subtype) where
  toFun a :=
    ⟨corNormRaw (Rep.res V.subtype A) (interInV H V) (a : A),
      corNormRaw_mem_invariants (Rep.res V.subtype A) (interInV H V)
        ⟨(a : A), mem_invariants_interInV A H V a⟩⟩
  map_add' a b := by
    apply Subtype.ext
    simp only [Submodule.coe_add, map_add]
  map_smul' r a := by
    apply Subtype.ext
    simp only [SetLike.val_smul, map_smul, RingHom.id_apply]

omit [V.Normal] in
/-- On underlying vectors, `coeffTr` is the norm `corNormRaw` over a transversal of
`V ⧸ (H∩V)` (API lemma: consumers rewrite with it instead of unfolding `coeffTr`). -/
theorem coeffTr_apply_coe
    (a : invariants ((Rep.res H.subtype A).ρ.comp (V.subgroupOf H).subtype)) :
    ((coeffTr A H V a : invariants (A.ρ.comp V.subtype)) : A) =
      corNormRaw (Rep.res V.subtype A) (interInV H V) (a : A) :=
  rfl

omit [V.Normal] in
/-- **The trace of the inclusion is the index.**
`coeffTr ∘ (A^V ↪ A^{H∩V}) = [V : H∩V] • id` on `A^V`: each of the `[V : H∩V]`
`V`-translates of a `V`-invariant element is itself, so its trace is `[V:H∩V]•a`.
The coefficient inclusion is `Submodule.inclusion invariants_le_res`, i.e. the
underlying linear map of `fixedInclRes`. -/
-- blueprint.tex foundations:cor-res (Cor. 1.21) — `coeffTr ∘ incl = [V:H∩V] • id`
theorem coeffTr_comp_fixedInclRes :
    (coeffTr A H V).comp
        (Submodule.inclusion (invariants_le_res (A := A) (H := H) (U := V)))
      = (interInV H V).index • LinearMap.id := by
  refine LinearMap.ext fun a => Subtype.ext ?_
  -- `a : A^V`; viewed in `A|_V` it is `(A|_V)^V`-invariant, so the norm is index•a.
  rw [LinearMap.comp_apply, coeffTr_apply_coe, Submodule.coe_inclusion]
  have ha : (a : A) ∈ invariants ((Rep.res V.subtype A).ρ) := fun g => a.2 g
  rw [corNormRaw_apply_of_invariants (Rep.res V.subtype A) (interInV H V) ⟨(a : A), ha⟩]
  rfl

/-- **Conjugation equivariance of the coefficient trace.** For `h ∈ H` and an
`H∩V`-invariant element `a`, the norm over a transversal of `V ⧸ (H∩V)` commutes
with the ambient action `A.ρ h`:
`corNormRaw (A|_V) (H∩V) (A.ρ h a) = A.ρ h (corNormRaw (A|_V) (H∩V) a)`.
This is the coset-reindexing (by conjugation by `h`) argument underlying the
equivariance of `coeffTrHom`: conjugation by `h` permutes the right cosets
`(H∩V) \ V` (using `V ⊴ G`), and the `H∩V`-invariance of `a` absorbs the coset
correction (which lies in `H∩V` because `h ∈ H`). Mirrors the reindexing in
`TateCohomology.corNormRaw_mem_invariants`. -/
-- blueprint.tex foundations:cor-res (Cor. 1.21) — equivariance of the coefficient trace
-- Long proof (≈80 lines), PORT_STANDARD rule 7. Is the length necessary? Partly: ≈35 lines
-- build the permutation `e` of `(H∩V)\V` induced by conjugation by `h⁻¹` (the maps `fV`/`gV`,
-- their compatibility with `rightRel`, the two inverse laws), the rest reindexes the coset sum
-- and absorbs the coset correction `ceq * (h⁻¹ cq h)⁻¹ ∈ H∩V` by invariance. Is there a
-- general lemma to extract? Yes, in principle: "conjugation by an element normalising `S`
-- permutes `S\V`, and `corNormRaw` is equivariant under such a permutation" would also serve
-- `TateCohomology.corNormRaw_mem_invariants`, which builds the same kind of permutation; it
-- belongs in `Foundations/Corestriction.lean` together with that consumer, not in a port of
-- this module, and is not extracted here. Is the strategy suboptimal or circular? No: it is
-- the standard reindexing argument, and it uses only the invariance of `a`.
theorem corNormRaw_res_conj_comm
    (a : invariants ((Rep.res V.subtype A).ρ.comp (interInV H V).subtype))
    {h : G} (hh : h ∈ H) :
    corNormRaw (Rep.res V.subtype A) (interInV H V) (A.ρ h (a : A))
      = A.ρ h (corNormRaw (Rep.res V.subtype A) (interInV H V) (a : A)) := by
  -- `H∩V`-invariance of `a`, expressed for ambient `G`-elements lying in `H ∩ V`.
  have hinv : ∀ x : G, x ∈ H → x ∈ V → A.ρ x (a : A) = (a : A) := by
    intro x hxH hxV
    simpa using a.2 ⟨⟨x, hxV⟩, (Subgroup.mem_subgroupOf).mpr hxH⟩
  -- Conjugation `v ↦ t v t⁻¹` on `V` (valid since `V ⊴ G`).
  have hconjG : ∀ (t : G) (v : V), t * (v : G) * t⁻¹ ∈ V :=
    fun t v => ‹V.Normal›.conj_mem (v : G) v.2 t
  have hconj : ∀ v : V, h⁻¹ * (v : G) * h ∈ V := by
    intro v; simpa [inv_inv] using hconjG h⁻¹ v
  set fV : V → V := fun v => ⟨h⁻¹ * (v : G) * h, hconj v⟩ with hfV
  set gV : V → V := fun v => ⟨h * (v : G) * h⁻¹, hconjG h v⟩ with hgV
  -- `fV` and `gV` preserve the right-coset relation of `H∩V` inside `V`.
  have hpres : ∀ x y : V, (QuotientGroup.rightRel (interInV H V)) x y →
      (QuotientGroup.rightRel (interInV H V)) (fV x) (fV y) := by
    intro x y hxy
    rw [QuotientGroup.rightRel_apply] at hxy ⊢
    have hxyH : ((y : G) * (x : G)⁻¹) ∈ H := (Subgroup.mem_subgroupOf).mp hxy
    apply (Subgroup.mem_subgroupOf).mpr
    have hv : ((fV y : V) : G) * ((fV x : V) : G)⁻¹
        = h⁻¹ * ((y : G) * (x : G)⁻¹) * h := by
      simp only [hfV]; group
    simpa [hv] using H.mul_mem (H.mul_mem (H.inv_mem hh) hxyH) hh
  have hpresG : ∀ x y : V, (QuotientGroup.rightRel (interInV H V)) x y →
      (QuotientGroup.rightRel (interInV H V)) (gV x) (gV y) := by
    intro x y hxy
    rw [QuotientGroup.rightRel_apply] at hxy ⊢
    have hxyH : ((y : G) * (x : G)⁻¹) ∈ H := (Subgroup.mem_subgroupOf).mp hxy
    apply (Subgroup.mem_subgroupOf).mpr
    have hv : ((gV y : V) : G) * ((gV x : V) : G)⁻¹
        = h * ((y : G) * (x : G)⁻¹) * h⁻¹ := by
      simp only [hgV]; group
    simpa [hv] using H.mul_mem (H.mul_mem hh hxyH) (H.inv_mem hh)
  set e : Quotient (QuotientGroup.rightRel (interInV H V)) ≃
      Quotient (QuotientGroup.rightRel (interInV H V)) :=
    { toFun := Quotient.map fV hpres
      invFun := Quotient.map gV hpresG
      left_inv := by
        rintro ⟨x⟩
        exact congrArg (Quotient.mk _) (Subtype.ext (by simp only [hfV, hgV]; group))
      right_inv := by
        rintro ⟨x⟩
        exact congrArg (Quotient.mk _) (Subtype.ext (by simp only [hfV, hgV]; group)) } with he
  -- Expand both applied norm endomorphisms into their coset sums.
  simp only [corNormRaw, LinearMap.sum_apply, map_sum]
  -- Reindex the left-hand coset sum by `e` and match terms.
  refine Fintype.sum_equiv e _ _ (fun q => ?_)
  -- Underlying `G`-representatives.
  set cq : G := ((corRep (interInV H V) q : V) : G) with hcq
  set ceq : G := ((corRep (interInV H V) (e q) : V) : G) with hceq
  -- `(A|_V).ρ g = A.ρ (g : G)`; push everything into `A.ρ` of `G`-elements.
  have hLterm : ((Rep.res V.subtype A).ρ (corRep (interInV H V) q)⁻¹) (A.ρ h (a : A))
      = A.ρ (cq⁻¹ * h) (a : A) := by
    change A.ρ (cq⁻¹) (A.ρ h (a : A)) = _
    rw [← Module.End.mul_apply, ← map_mul]
  have hRterm : A.ρ h (((Rep.res V.subtype A).ρ (corRep (interInV H V) (e q))⁻¹) (a : A))
      = A.ρ (h * ceq⁻¹) (a : A) := by
    change A.ρ h (A.ρ (ceq⁻¹) (a : A)) = _
    rw [← Module.End.mul_apply, ← map_mul]
  rw [hLterm, hRterm]
  -- The coset correction `ceq * (h⁻¹ * cq * h)⁻¹` lies in `H∩V`.
  have heq2 : e q = Quotient.mk _ (fV (corRep (interInV H V) q)) := by
    conv_lhs => rw [show q = Quotient.mk _ (corRep (interInV H V) q) from
      (corRep_spec _ q).symm]
    rfl
  have hrel : (corRep (interInV H V) (e q)) * (fV (corRep (interInV H V) q))⁻¹ ∈ interInV H V :=
    QuotientGroup.rightRel_apply.mp
      (Quotient.exact (heq2.symm.trans (corRep_spec (interInV H V) (e q)).symm))
  have hcorr : ceq * (h⁻¹ * cq * h)⁻¹ ∈ H := by
    have hmem := (Subgroup.mem_subgroupOf).mp hrel
    have hval : (((corRep (interInV H V) (e q)) * (fV (corRep (interInV H V) q))⁻¹ : V) : G)
        = ceq * (h⁻¹ * cq * h)⁻¹ := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv]
    rwa [hval] at hmem
  have hcorrV : ceq * (h⁻¹ * cq * h)⁻¹ ∈ V := by
    have h1 : ceq ∈ V := (corRep (interInV H V) (e q) : V).2
    have h2 : (h⁻¹ * cq * h) ∈ V := hconj (corRep (interInV H V) q)
    exact V.mul_mem h1 (V.inv_mem h2)
  -- Absorb the correction using invariance of `a`.
  have hg0 : A.ρ (ceq * (h⁻¹ * cq * h)⁻¹) (a : A) = (a : A) := hinv _ hcorr hcorrV
  have hgroup : cq⁻¹ * h = (h * ceq⁻¹) * (ceq * (h⁻¹ * cq * h)⁻¹) := by group
  rw [hgroup, map_mul, Module.End.mul_apply, hg0]

/-- **The equivariant coefficient corestriction (trace)** as a morphism of
representations, upgrading `coeffTr` from a `k`-linear map to a `Rep`-morphism.
Source: `A^{H∩V}` as an `H⧸(H∩V)`-representation (`fixedInclRes` model). Target:
`A^V` as an `H⧸(H∩V)`-representation, obtained by restricting the finite-layer
`S = corLayerSubgroup H V`-representation `Rep.quotientToInvariants A V` along the group iso
`e = corLayerEquiv H V : H⧸(H∩V) ≃* S`. The underlying linear map is `coeffTr`;
equivariance is `corNormRaw_res_conj_comm`. This is the change-of-group source
feeding `groupCohomology.map (corLayerEquiv H V).toMonoidHom coeffTrHom`. -/
-- blueprint.tex foundations:cor-res (Cor. 1.21) — `Rep`-morphism upgrade of `coeffTr`
-- Transparent wrapper: `Rep.ofHom ⟨coeffTr A H V, _⟩` (same shape as the tagged `fixedInclRes`),
-- the equivariance a `Prop` side goal. Declared `implicit_reducible` (PORT_STANDARD.md §3
-- rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def coeffTrHom :
    Rep.quotientToInvariants (Rep.res H.subtype A) (V.subgroupOf H)
      ⟶ Rep.res (corLayerEquiv H V).toMonoidHom
          (Rep.res (corLayerSubgroup H V).subtype (Rep.quotientToInvariants A V)) :=
  Rep.ofHom ⟨(coeffTr A H V), fun g => by
    refine QuotientGroup.induction_on g fun h => ?_
    ext a
    -- LHS: `coeffTr (A.ρ h a)`; RHS: `A.ρ h (coeffTr a)` (via the `S`-action of `e h`).
    exact corNormRaw_res_conj_comm A H V ⟨(a : A), mem_invariants_interInV A H V a⟩ h.2⟩

/-- **Rep-level composite identity.** The composite of the coefficient inclusion
`fixedInclRes` with the equivariant trace `coeffTrHom` is multiplication by the
layer index `[V : H∩V] = (interInV H V).index`, at the level of underlying linear
maps. This upgrades `coeffTr_comp_fixedInclRes` to the `Rep`-morphism setting,
supplying the identity needed to run `groupCohomology.map` on the composite. -/
-- blueprint.tex foundations:cor-res (Cor. 1.21) — `fixedInclRes ≫ coeffTrHom = [V:H∩V] • 𝟙`
theorem coeffTrHom_comp_fixedInclRes :
    (fixedInclRes ≫ coeffTrHom A H V).hom.toLinearMap
      = (interInV H V).index • LinearMap.id := by
  have h : (fixedInclRes ≫ coeffTrHom A H V).hom.toLinearMap
      = (coeffTr A H V).comp
          (Submodule.inclusion (invariants_le_res (A := A) (H := H) (U := V))) := rfl
  rw [h, coeffTr_comp_fixedInclRes]

section Assembly

/-- **Coefficient morphism for the abstract corestriction, `S`-side shape.**

The coefficient trace `coeffTr : A^{H∩V} → A^V`, packaged as a morphism of
`↥(corLayerSubgroup H V)`-representations from `(A↓H)^{V.subgroupOf H}` (viewed
over `S = corLayerSubgroup H V` by restriction along `(corLayerEquiv H V).symm`)
to `A^V ↓ S`.  This is the trace analogue of `corLayerCoeff` (which handles the
`V ⊆ H` inclusion case): here `V` need not lie in `H`, so instead of the
coefficient inclusion `A^{V∩H} ↪ A^V` we use the norm/trace `coeffTr` going the
other way across `fixedInclRes`.  Equivariance is
`corNormRaw_res_conj_comm` (the conjugation-commutation of the norm), reused from
the forward `coeffTrHom`.  Feeding this into
`groupCohomology.map (corLayerEquiv H V).symm.toMonoidHom` mirrors
`layerCor` and produces the corestriction leg `H⁰(layer) → H⁰(S)`. -/
-- blueprint.tex foundations:cor-res (Cor. 1.21) — coefficient trace, `S`-side
-- Transparent wrapper: `Rep.ofHom ⟨coeffTr A H V, _⟩` (same shape as the tagged `fixedInclRes`),
-- the equivariance a `Prop` side goal. Declared `implicit_reducible` (PORT_STANDARD.md §3
-- rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def coeffTrCoeff :
    Rep.res (corLayerEquiv H V).symm.toMonoidHom
        (Rep.quotientToInvariants (Rep.res H.subtype A) (V.subgroupOf H)) ⟶
      Rep.res (corLayerSubgroup H V).subtype (Rep.quotientToInvariants A V) :=
  Rep.ofHom ⟨coeffTr A H V, fun g => by
    have key : ∀ k : H ⧸ V.subgroupOf H,
        (Rep.res (corLayerSubgroup H V).subtype (Rep.quotientToInvariants A V)).ρ
            (corLayerEquiv H V k)
            ∘ₗ (coeffTr A H V)
          = (coeffTr A H V)
            ∘ₗ (Rep.quotientToInvariants (Rep.res H.subtype A) (V.subgroupOf H)).ρ k := by
      intro k
      refine QuotientGroup.induction_on k ?_
      intro h
      ext a
      exact (corNormRaw_res_conj_comm A H V
        ⟨(a : A), mem_invariants_interInV A H V a⟩ h.2).symm
    have := key ((corLayerEquiv H V).symm g)
    simpa using this.symm⟩

/-- **The abstract finite-layer corestriction `g₀`.**

For an open normal `V ⊴ G` and a subgroup `H` (with the layer index `[V:H∩V]`
finite and `(G⧸V)⧸S` finite), the abstract corestriction
`g₀ : Hⁿ(H⧸(H∩V), (A↓H)^{H∩V}) ⟶ Hⁿ(G⧸V, A^V)` is the change-of-group carrying
the coefficient trace `coeffTrCoeff` (`H⧸(H∩V) ≅ S` via `corLayerEquiv`) followed
by the group corestriction `cor^{G/V}_{S}` along `S = corLayerSubgroup H V ↪ G⧸V`.
When `V ⊆ H` this coincides with `layerCor` up to the coefficient identification
(`corLayerCoeff` vs the trace `coeffTrCoeff`, equal there since the inclusion is a
bijection); in general `coeffTrCoeff` is the genuine norm, contributing the extra
layer index `[V:H∩V]` to the composite with `layerRes`. -/
-- blueprint.tex foundations:cor-res (Cor. 1.21) — abstract finite-layer corestriction g₀
noncomputable def absCorLayer
    [Finite ((G ⧸ V) ⧸ corLayerSubgroup H V)] (n : ℕ) :
    groupCohomology (Rep.quotientToInvariants (Rep.res H.subtype A) (V.subgroupOf H)) n ⟶
      groupCohomology (Rep.quotientToInvariants A V) n :=
  groupCohomology.map (corLayerEquiv H V).symm.toMonoidHom (coeffTrCoeff A H V) n ≫
    TateCohomology.cor (Rep.quotientToInvariants A V) (corLayerSubgroup H V) n

-- The additivity instance `groupCohomologyFunctor_additive` (used by `map_id_nsmul`
-- below) lives in `TateCohomology.ChangeOfGroup`; it is in scope via the import
-- chain and reused here rather than redeclared.
theorem map_id_nsmul {G' : Type u} [Group G'] {X Y : Rep k G'} (c : ℕ) (φ : X ⟶ Y)
    (n : ℕ) :
    groupCohomology.map (MonoidHom.id G') (c • φ) n
      = c • groupCohomology.map (MonoidHom.id G') φ n := by
  have h : (groupCohomology.functor k G' n).map (c • φ)
      = c • (groupCohomology.functor k G' n).map φ := Functor.map_nsmul _
  exact h

/-- **Composite corestriction identity** (blueprint `foundations:cor-res`,
Cor. 1.21). The finite-layer restriction `layerRes` followed by the abstract
corestriction `absCorLayer` is multiplication by
`m = [V:H∩V]·[G⧸V:S] = (interInV H V).index * (corLayerSubgroup H V).index`.

The factor `[G⧸V:S]` is the honest transfer index from `cor∘res` on `S ↪ G⧸V`
(`TateCohomology.cor_comp_res`), while the extra factor `[V:H∩V]` comes from
inverting the non-invertible coefficient inclusion `fixedInclRes` with the
coefficient trace `coeffTr` (`coeffTr_comp_fixedInclRes`). -/
-- blueprint.tex foundations:cor-res (Cor. 1.21) — layerRes ≫ absCorLayer = m • 𝟙
theorem layerRes_comp_absCorLayer
    [Finite ((G ⧸ V) ⧸ corLayerSubgroup H V)] (n : ℕ) :
    layerRes A H V n ≫ absCorLayer A H V n
      = ((interInV H V).index * (corLayerSubgroup H V).index)
          • 𝟙 (groupCohomology (Rep.quotientToInvariants A V) n) := by
  -- Step 1: factor `layerRes` through `TateCohomology.res` to `S` (reverse direction
  -- of `map_restrictionQuotientMap_res_factor`, reused from `FiniteLayerResSquare`).
  unfold layerRes
  rw [absCorLayer, ← map_restrictionQuotientMap_res_factor A (U := V) n]
  -- Now: res S ≫ map e ψ ≫ map e.symm coeffTrCoeff ≫ cor S.
  -- `e ∘ e.symm = id`.
  have hcs : (corLayerEquiv H V).toMonoidHom.comp (corLayerEquiv H V).symm.toMonoidHom
      = MonoidHom.id (corLayerSubgroup H V) := by
    ext x; simp
  -- Step 2–3: combine the two adjacent `map` factors by functoriality (reassoc
  -- form), then collapse them to `[V:H∩V] • 𝟙` using that the combined coefficient
  -- morphism is the trace-after-inclusion `[V:H∩V] • id`.
  rw [Category.assoc, ← groupCohomology.map_comp_assoc
        (corLayerEquiv H V).toMonoidHom (corLayerEquiv H V).symm.toMonoidHom]
  have hstep : groupCohomology.map
        ((corLayerEquiv H V).toMonoidHom.comp (corLayerEquiv H V).symm.toMonoidHom)
        ((Rep.resFunctor (corLayerEquiv H V).symm.toMonoidHom).map
            ((subtype_comp_corLayerEquiv (H := H) (U := V)).symm ▸ fixedInclRes)
          ≫ coeffTrCoeff A H V) n
      = (interInV H V).index
          • 𝟙 (groupCohomology
              (Rep.res (corLayerSubgroup H V).subtype (Rep.quotientToInvariants A V)) n) := by
    rw [groupCohomology.map_congr
          (A := Rep.res (corLayerSubgroup H V).subtype (Rep.quotientToInvariants A V))
          (g := MonoidHom.id _)
          (ψ := (interInV H V).index •
            𝟙 (Rep.res (corLayerSubgroup H V).subtype (Rep.quotientToInvariants A V)))
          hcs ?hphi n,
        map_id_nsmul, groupCohomology.map_id]
    case hphi =>
      -- underlying linear map is `coeffTr ∘ inclusion = [V:H∩V] • id`.
      apply LinearMap.ext; intro a
      have hli := LinearMap.congr_fun (coeffTr_comp_fixedInclRes A H V) a
      exact hli
  rw [hstep]
  -- Step 4: `res S ≫ ([V:H∩V] • 𝟙) ≫ cor S = [V:H∩V]·[S] • 𝟙`.
  rw [Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul,
    TateCohomology.cor_comp_res, smul_smul]

end Assembly

end CoeffTrace

end ContinuousCohomology

