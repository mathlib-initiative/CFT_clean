/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.RestrictionLimit

public import CFT.RepresentationTheory.Homological.TateCohomology.Corestriction

public import CFT.RepresentationTheory.Homological.TateCohomology.CorestrictionHomotopy


/-!
# Part 7: corestriction and the finite-layer colimit (`profinite-cohom:functor-limit` clause (c))

This module develops clause (c) of `blueprint.tex \label{profinite-cohom:functor-limit}`:
for an **open** subgroup `H ⊆ G` of a profinite group, corestriction
`cor^G_H : Hⁿ(H, A) → Hⁿ(G, A)` is the colimit, over the cofinal system of those
open normal `U ⊴ G` with `U ⊆ H`, of the finite-layer corestrictions
`cor^{G/U}_{H/U} : Hⁿ(H/U, A^U) → Hⁿ(G/U, A^U)`. Here `H/U ⊆ G/U` is a subgroup
of finite index `[G:H]` and the coefficient module `A^U` is common to both
layers (there is no coefficient map, unlike clause (b)).

This file provides the **definitions** for clause (c) (task
`profinite-cohom-1-3-3-1`); the per-layer compatibility square and the passage to
the colimit are follow-up tasks. It mirrors `RestrictionLimit.lean` (clause (b)).

## Main definitions

* `ContinuousCohomology.corLayerSubgroup H U` — the finite-index subgroup
  `H/U = H.map (mk' U) ⊆ G/U`.
* `ContinuousCohomology.corLayerEquiv H U` — the group isomorphism
  `H ⧸ (U.subgroupOf H) ≃* ↥(corLayerSubgroup H U)` (the injective
  `restrictionQuotientMap H U` of clause (b) onto its range).
* `ContinuousCohomology.corLayerCoeff A H U` — the coefficient identification
  carrying `(A↓H)^{U.subgroupOf H}` (an `H ⧸ (U.subgroupOf H)`-module) to
  `A^U ↓ (corLayerSubgroup H U)` (an `↥(corLayerSubgroup H U)`-module); valid
  because `U ⊆ H` makes `A^{U∩H} = A^U`.
* `ContinuousCohomology.layerCor A H U n` — the finite-layer corestriction
  `Hⁿ(H ⧸ (U.subgroupOf H), (A↓H)^{U.subgroupOf H}) ⟶ Hⁿ(G ⧸ U, A^U)`, built from
  `TateCohomology.cor (Rep.quotientToInvariants A U) (corLayerSubgroup H U) n` precomposed with
  the domain-matching isomorphism above.

## Reuse

Corestriction is `TateCohomology.cor` (`foundations:cor`); the group map
`restrictionQuotientMap` (of clause (b)) and the fixed representations
`Rep.quotientToInvariants` come from `RestrictionLimit.lean`/`FiniteLayers.lean`; the group iso
onto the range is `MonoidHom.ofInjective`; the Fintype of the layer coset space
is transported from `[Finite (G ⧸ H)]` through Noether's third isomorphism
(coset-space form) `QuotientGroup.quotientMapSubgroupOfOfLe`.
-/

@[expose] public section

open CategoryTheory Rep Representation groupCohomology

namespace ContinuousCohomology

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling.
noncomputable local instance instFintypeOfFiniteCorestrictionLimit (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

/-- Local restatement of `groupCohomology.cochainsMap` acting on a cochain: it
sends `x` to `g ↦ φ (x (f ∘ g))`.  (Copy of `ContinuousCochain.cochainsMap_f_hom_apply`
to avoid importing that heavy module here.) -/
theorem cochainsMap_hom_apply {k G H : Type u} [CommRing k] [Group G] [Group H]
    {A' : Rep k H} {B' : Rep k G} (f : G →* H) (φ : Rep.res f A' ⟶ B') (n : ℕ)
    (x : (Fin n → H) → A') (g : Fin n → G) :
    ((groupCohomology.cochainsMap f φ).f n).hom x g = φ.hom (x (fun t => f (g t))) := by
  rw [groupCohomology.cochainsMap_f_hom]; rfl

/-- Local restatement of `TateCohomology.corCochainMap'` acting on a cochain. -/
theorem corCochainMap'_hom_apply {k G : Type u} [CommRing k] [Group G] (A : Rep k G)
    {H : Subgroup G} [Finite (G ⧸ H)]
    (rep : Quotient (QuotientGroup.rightRel H) → G)
    (hrep : ∀ q, Quotient.mk _ (rep q) = q) (n : ℕ)
    (y : (Fin n → H) → (Rep.res H.subtype A)) (σ : Fin n → G) :
    ((TateCohomology.corCochainMap' A rep hrep).f n).hom y σ
      = Finset.univ.sum fun q : Quotient (QuotientGroup.rightRel H) =>
          A.ρ (rep q)⁻¹ (y (TateCohomology.corArgs' rep hrep n q σ)) := rfl

section Corestriction

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G) (H : Subgroup G)

/-- The finite-layer subgroup `H/U = H.map (mk' U) ⊆ G/U` for an open normal
`U ⊴ G` with `U ⊆ H`. When `U ⊆ H` this has index `[G/U : H/U] = [G:H]`.

`@[implicit_reducible]`: a transparent wrapper — the literal `H.map (QuotientGroup.mk' U)`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (`H/U ⊆ G/U`, index `[G:H]`)
@[implicit_reducible]
def corLayerSubgroup (U : Subgroup G) [U.Normal] : Subgroup (G ⧸ U) :=
  H.map (QuotientGroup.mk' U)

variable {A H}

-- The injectivity of `restrictionQuotientMap H U` and the computation of its range
-- live upstream in `RestrictionLimit.lean` as `restrictionQuotientMap_injective`
-- and `restrictionQuotientMap_range` (single source of truth). `corLayerSubgroup H U`
-- is definitionally `H.map (QuotientGroup.mk' U)`, the RHS of the upstream range
-- lemma, so those lemmas apply here verbatim; do not redeclare them.

variable (H) in
/-- The group isomorphism `H ⧸ (U.subgroupOf H) ≃* ↥(corLayerSubgroup H U)`: the
injective finite-layer map `restrictionQuotientMap H U` of clause (b) corestricted
onto its range `corLayerSubgroup H U`. This is the upstream `restrictionLayerEquiv`
(`RestrictionLimit.lean`) re-typed through the definitional equality
`corLayerSubgroup H U = H.map (mk' U)`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (`H/(U∩H) ≃ H/U ⊆ G/U`)
@[implicit_reducible]
noncomputable def corLayerEquiv (U : Subgroup G) [U.Normal] :
    H ⧸ U.subgroupOf H ≃* corLayerSubgroup H U :=
  restrictionLayerEquiv (H := H) U

@[simp]
theorem corLayerEquiv_coe {U : Subgroup G} [U.Normal] (x : H ⧸ U.subgroupOf H) :
    ((corLayerEquiv H U x : G ⧸ U)) = restrictionQuotientMap H U x :=
  rfl

/-- The composite `↥(corLayerSubgroup H U) ↪ G/U` after `corLayerEquiv` is the
finite-layer map: `(corLayerSubgroup H U).subtype ∘ corLayerEquiv = restrictionQuotientMap`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (compatibility of the layer maps)
theorem subtype_comp_corLayerEquiv {U : Subgroup G} [U.Normal] :
    (corLayerSubgroup H U).subtype.comp (corLayerEquiv H U).toMonoidHom
      = restrictionQuotientMap H U := by
  ext x; rfl

end Corestriction

section Fintype

variable {G : Type u} [Group G] (H : Subgroup G)

/-- The layer coset space `(G/U) ⧸ (H/U)` is finite when `[G:H]` is: it is the image of
`G ⧸ H` under the map induced by `mk' U` (well defined since `H` maps into
`corLayerSubgroup H U = H.map (mk' U)`, surjective since `mk' U` is). -/
-- blueprint.tex profinite-cohom:functor-limit (c) (`[G/U : H/U] ≤ [G:H] < ∞`)
theorem finite_quotient_corLayerSubgroup (U : Subgroup G) [U.Normal] [Finite (G ⧸ H)] :
    Finite ((G ⧸ U) ⧸ corLayerSubgroup H U) := by
  refine Finite.of_surjective (α := G ⧸ H) (β := (G ⧸ U) ⧸ corLayerSubgroup H U)
    (Quotient.map' (QuotientGroup.mk' U) fun a b hab => QuotientGroup.leftRel_apply.2 ?_) ?_
  · rw [← map_inv, ← map_mul]
    exact Subgroup.mem_map_of_mem _ (QuotientGroup.leftRel_apply.1 hab)
  · intro x
    refine QuotientGroup.induction_on x fun y => ?_
    refine QuotientGroup.induction_on y fun g => ?_
    exact ⟨QuotientGroup.mk g, rfl⟩

/-- The layer coset space `(G/U) ⧸ (H/U)` is finite when `[G:H]` is
(`finite_quotient_corLayerSubgroup`). Finite-refactor: takes `[Finite (G ⧸ H)]`; the value
is the canonical `Fintype.ofFinite` enumeration, so it is proof-irrelevance-defeq to
any other `Fintype` on this layer coset space. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (`[G/U : H/U] = [G:H] < ∞`)
@[reducible]
noncomputable def corLayerFintype (U : Subgroup G) [U.Normal] [Finite (G ⧸ H)]
    (hUH : U ≤ H) : Fintype ((G ⧸ U) ⧸ corLayerSubgroup H U) := by
  -- The value is the CANONICAL enumeration (finite-refactor, FACT-1), so every baked
  -- `corLayerFintype` is defeq to `Fintype.ofFinite _` at every call site. (`hUH` is part
  -- of `port-source`'s statement; finiteness does not need it.)
  have _ := hUH
  have := finite_quotient_corLayerSubgroup H U
  exact Fintype.ofFinite _

end Fintype

section CosetEquiv

variable {G : Type u} [Group G] (H : Subgroup G)

/-- **The compatible-transversal bijection** `H \ G ≃ (H/U) \ (G/U)` induced by
the quotient map `mk' U : G ↠ G/U`, for `U ⊴ G` with `U ⊆ H`.  A right `H`-coset
`Hg` is sent to the right `corLayerSubgroup H U`-coset of `mk' U g`.  This is
well-defined (`H` maps into `corLayerSubgroup H U`) and injective/surjective
(injectivity uses `U ⊆ H`).  This is deliverable step 1 of the cochain crux behind
`profinite-cohom:functor-limit` clause (c). -/
-- blueprint.tex profinite-cohom:functor-limit (c) (`H\G ≃ (H/U)\(G/U)` via `mk' U`)
noncomputable def corCosetEquiv (U : Subgroup G) [U.Normal] (hUH : U ≤ H) :
    Quotient (QuotientGroup.rightRel H) ≃
      Quotient (QuotientGroup.rightRel (corLayerSubgroup H U)) where
  toFun := Quotient.map (QuotientGroup.mk' U) (by
    intro a b hab
    have hab := QuotientGroup.rightRel_apply.mp hab
    exact QuotientGroup.rightRel_apply.mpr ⟨b * a⁻¹, hab, by rw [map_mul, map_inv]⟩)
  invFun := fun p => Quotient.liftOn p
    (fun x : G ⧸ U => Quotient.liftOn' x
      (fun g : G => Quotient.mk (QuotientGroup.rightRel H) g)
      (by
        intro a b hab
        have hab := QuotientGroup.leftRel_apply.mp hab
        refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
        have hconj : a * (a⁻¹ * b) * a⁻¹ ∈ U := ‹U.Normal›.conj_mem _ hab a
        have : b * a⁻¹ ∈ U := by
          have he : a * (a⁻¹ * b) * a⁻¹ = b * a⁻¹ := by group
          rwa [he] at hconj
        exact hUH this))
    (by
      intro x y
      refine QuotientGroup.induction_on x fun a => ?_
      refine QuotientGroup.induction_on y fun b => ?_
      intro hxy
      have hxy := QuotientGroup.rightRel_apply.mp hxy
      -- `hxy : mk' U b * (mk' U a)⁻¹ ∈ corLayerSubgroup H U`
      have hxy' : (QuotientGroup.mk (b * a⁻¹) : G ⧸ U) ∈ corLayerSubgroup H U := by
        simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hxy
      obtain ⟨h, hh, hmap⟩ := hxy'
      have hu : h⁻¹ * (b * a⁻¹) ∈ U := QuotientGroup.eq.1 hmap
      have hbH : b * a⁻¹ ∈ H := by
        have he : b * a⁻¹ = h * (h⁻¹ * (b * a⁻¹)) := by group
        rw [he]; exact mul_mem hh (hUH hu)
      exact Quotient.sound (QuotientGroup.rightRel_apply.2 hbH))
  left_inv := by
    refine Quotient.ind fun g => ?_
    rfl
  right_inv := by
    refine Quotient.ind fun p => ?_
    refine QuotientGroup.induction_on p fun g => ?_
    rfl

/-- Section compatibility of `corCosetEquiv`: on representatives it is `mk' U`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (section compatibility of `corCosetEquiv`)
theorem corCosetEquiv_mk (U : Subgroup G) [U.Normal] (hUH : U ≤ H) (g : G) :
    corCosetEquiv H U hUH (Quotient.mk _ g)
      = Quotient.mk _ (QuotientGroup.mk' U g) :=
  rfl

/-- Inverse section compatibility of `corCosetEquiv`: the class of `mk g` goes back to the
class of `g`.  API lemma so that consumers need not unfold `corCosetEquiv`'s `invFun`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (section compatibility of `corCosetEquiv`)
theorem corCosetEquiv_symm_mk (U : Subgroup G) [U.Normal] (hUH : U ≤ H) (g : G) :
    (corCosetEquiv H U hUH).symm (Quotient.mk _ (QuotientGroup.mk g : G ⧸ U))
      = Quotient.mk _ g :=
  rfl

end CosetEquiv

section Layer

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G) (H : Subgroup G)

/-- Monotone in the other direction (needs `U ⊆ H`): a `(U∩H)`-invariant element
of `A` is `U`-invariant, i.e. `A^{U∩H} ⊆ A^U` inside `A`. Together with
`invariants_le_res` this gives `A^{U∩H} = A^U` when `U ⊆ H`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (`A^U` common to both layers)
theorem invariants_res_le {U : Subgroup G} (hUH : U ≤ H) :
    invariants ((Rep.res H.subtype A).ρ.comp (U.subgroupOf H).subtype) ≤
      invariants (A.ρ.comp U.subtype) :=
  fun _ hx u => hx ⟨⟨u.1, hUH u.2⟩, u.2⟩

variable {A H}

/-- The coefficient identification for clause (c): the `↥(corLayerSubgroup H U)`-
equivariant map from `(A↓H)^{U.subgroupOf H}` (viewed over `↥(corLayerSubgroup H U)`
by restriction along `corLayerEquiv`) to `A^U ↓ (corLayerSubgroup H U)`. Its
underlying linear map is `Submodule.inclusion (invariants_res_le …)`, i.e. the
inclusion `A^{U∩H} ↪ A^U` (a bijection since `U ⊆ H`). Unlike clause (b) there is
no genuine coefficient change: both layers carry `A^U`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (coefficient module `A^U` common)
@[implicit_reducible]
noncomputable def corLayerCoeff {U : Subgroup G} [U.Normal] (hUH : U ≤ H) :
    Rep.res (corLayerEquiv H U).symm.toMonoidHom
        (Rep.quotientToInvariants (Rep.res H.subtype A) (U.subgroupOf H)) ⟶
      Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants A U) :=
  Rep.ofHom ⟨Submodule.inclusion (invariants_res_le A H hUH), fun g => by
    -- Reduce to a statement over `H ⧸ (U.subgroupOf H)` via `k := (corLayerEquiv).symm g`.
    have key : ∀ k : H ⧸ U.subgroupOf H,
        (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants A U)).ρ (corLayerEquiv H
            U k)
            ∘ₗ (Submodule.inclusion (invariants_res_le A H hUH))
          = (Submodule.inclusion (invariants_res_le A H hUH))
            ∘ₗ (Rep.quotientToInvariants (Rep.res H.subtype A) (U.subgroupOf H)).ρ k := by
      intro k
      refine QuotientGroup.induction_on k ?_
      intro h
      ext a
      rfl
    have := key ((corLayerEquiv H U).symm g)
    simpa using this.symm⟩

/-- The finite-layer **corestriction** `Hⁿ(H ⧸ (U.subgroupOf H), (A↓H)^{U.subgroupOf H})
⟶ Hⁿ(G ⧸ U, A^U)` for an open normal `U ⊴ G` with `U ⊆ H`: the domain-matching
isomorphism `corLayerCoeff` (transporting along `corLayerEquiv`) followed by the
corestriction `cor^{G/U}_{H/U}` of `foundations:cor`. This is `cor^{G/U}_{H/U}`,
the `U`-th component of clause (c). -/
-- blueprint.tex profinite-cohom:functor-limit (c) (finite-layer corestriction)
@[implicit_reducible]
noncomputable def layerCor (A : Rep k G) (H : Subgroup G) (U : Subgroup G) [U.Normal]
    [Finite ((G ⧸ U) ⧸ corLayerSubgroup H U)] (hUH : U ≤ H) (n : ℕ) :
    groupCohomology (Rep.quotientToInvariants (Rep.res H.subtype A) (U.subgroupOf H)) n ⟶
      groupCohomology (Rep.quotientToInvariants A U) n :=
  groupCohomology.map (corLayerEquiv H U).symm.toMonoidHom (corLayerCoeff hUH) n ≫
    TateCohomology.cor (Rep.quotientToInvariants A U) (corLayerSubgroup H U) n

-- The per-layer compatibility square `layerCor_comp_canonicalInf` (clause (c)) is
-- proved in `section Crux` below, once the cohomology-level crux
-- `cor_comp_inflation` (cor commutes with inflation) is available.
-- The inter-layer square `layerCor_comp_inflation` is proved in
-- `section InterLayerCrux` below (after the cochain-level inter-layer crux).

end Layer

section Crux

open TateCohomology

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G) (H : Subgroup G)
  {U : Subgroup G} [U.Normal] (hUH : U ≤ H)
  (rep : Quotient (QuotientGroup.rightRel H) → G)
  (hrep : ∀ q, Quotient.mk _ (rep q) = q)

/-- The section of `(H/U) \ (G/U)` induced from a section `rep` of `H \ G`, via
the compatible-transversal bijection `corCosetEquiv`: `q̄ ↦ mk' U (rep (e⁻¹ q̄))`.
Deliverable step 1 of the cochain crux. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (induced compatible section `repBar`)
@[implicit_reducible]
noncomputable def repBar (q : Quotient (QuotientGroup.rightRel (corLayerSubgroup H U))) :
    G ⧸ U :=
  QuotientGroup.mk' U (rep ((corCosetEquiv H U hUH).symm q))

/-- `repBar` on the image of `corCosetEquiv` is `mk' U ∘ rep`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (induced compatible section `repBar`)
theorem repBar_corCosetEquiv (q : Quotient (QuotientGroup.rightRel H)) :
    repBar H hUH rep (corCosetEquiv H U hUH q) = QuotientGroup.mk' U (rep q) := by
  rw [repBar, Equiv.symm_apply_apply]

include hrep

/-- `repBar` is a section of the right cosets `(H/U) \ (G/U)`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (`repBar` is a section)
theorem hrepBar (q : Quotient (QuotientGroup.rightRel (corLayerSubgroup H U))) :
    Quotient.mk _ (repBar H hUH rep q) = q := by
  unfold repBar
  rw [← corCosetEquiv_mk H U hUH, hrep, Equiv.apply_symm_apply]

/-- **The running-coset compatibility (deliverable step 2).**  Under `mk' U`, the
running-coset `H`-tuples for the section `rep` map to the running-coset tuples for
the induced section `repBar` along `corCosetEquiv`.  Precisely, componentwise the
layer tuple `corArgs' repBar (corCosetEquiv q) (mk' U ∘ τ)` equals the image under
`corLayerEquiv ∘ mk' (U ∩ H)` of the tuple `corArgs' rep q τ`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (running-coset tuples under `mk' U`)
theorem corArgs'_repBar_eq :
    ∀ (n : ℕ) (q : Quotient (QuotientGroup.rightRel H)) (τ : Fin n → G) (i : Fin n),
      TateCohomology.corArgs' (repBar H hUH rep) (hrepBar H hUH rep hrep) n
          (corCosetEquiv H U hUH q) (fun s => QuotientGroup.mk' U (τ s)) i
        = corLayerEquiv H U (QuotientGroup.mk' (U.subgroupOf H)
            (TateCohomology.corArgs' rep hrep n q τ i)) := by
  intro n
  induction n with
  | zero => intro q τ i; exact i.elim0
  | succ n ih =>
      intro q τ i
      have hrepbar := repBar_corCosetEquiv H hUH rep
      have hcoset :
          Quotient.mk (QuotientGroup.rightRel (corLayerSubgroup H U))
              (repBar H hUH rep (corCosetEquiv H U hUH q) * QuotientGroup.mk' U (τ 0))
            = corCosetEquiv H U hUH (Quotient.mk _ (rep q * τ 0)) := by
        rw [hrepbar, ← map_mul, ← corCosetEquiv_mk]
      refine Fin.cases ?_ ?_ i
      · -- head component
        rw [TateCohomology.corArgs'_succ, TateCohomology.corArgs'_succ,
          Fin.cons_zero, Fin.cons_zero]
        apply Subtype.ext
        rw [corLayerEquiv_coe]
        simp only []
        -- BUMP (A.1): `map_mk'` must be instantiated explicitly (`U.subgroupOf H` vs
        -- `Subgroup.comap H.subtype U` in the `h` argument only unify at `default`).
        rw [hcoset, hrepbar, hrepbar, restrictionQuotientMap,
          QuotientGroup.map_mk' (N := U.subgroupOf H) U H.subtype le_rfl]
        simp only [QuotientGroup.mk'_apply, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
        rfl
      · -- tail components
        intro j
        rw [TateCohomology.corArgs'_succ, TateCohomology.corArgs'_succ,
          Fin.cons_succ, Fin.cons_succ]
        rw [show Quotient.mk (QuotientGroup.rightRel (corLayerSubgroup H U))
              (repBar H hUH rep (corCosetEquiv H U hUH q) * (fun s => QuotientGroup.mk' U (τ s)) 0)
            = corCosetEquiv H U hUH (Quotient.mk _ (rep q * τ 0)) from hcoset]
        exact ih (Quotient.mk _ (rep q * τ 0)) (fun s => τ s.succ) j

variable [Finite (G ⧸ H)] [Finite ((G ⧸ U) ⧸ corLayerSubgroup H U)]

-- Long proof (≈58 lines), Edison's three questions.  (1) Is the length necessary?  Mostly:
-- it evaluates both composites on a cochain (`lhs`/`rhs`, each a restatement of a long
-- cochain term), reindexes the coset-transfer sum along `corCosetEquiv`, and matches the
-- summands by equivariance, the running-coset tuples and the coefficient maps.  (2) A general
-- lemma to extract, or a construction to fix?  The combinatorial core is already extracted
-- (`corArgs'_repBar_eq`, `repBar_corCosetEquiv`); what remains is the pointwise unfolding of
-- `corCochainMap'` / `cochainsMap` via their `_hom_apply` lemmas, specific to this square.
-- (3) Suboptimal or circular?  No: a direct evaluation, each step used once.
/-- **Cochain-level crux (`profinite-cohom:functor-limit` clause (c)).**  The
corestriction coset-transfer cochain map commutes with the inflation cochain maps,  -- (crux)
for a section `rep` of `H \ G` and the induced compatible section `repBar` of
`(H/U) \ (G/U)`.  Equality of cochain-complex morphisms
`inhomogeneousCochains (Rep.quotientToInvariants (Rep.res H.subtype A) (U.subgroupOf H)) ⟶
inhomogeneousCochains A`.  This is the hard, genuinely-new content behind "`cor`
commutes with inflation": unlike restriction/inflation, `corCochainMap'` is a
coset-transfer (sum over `H \ G`), not a `cochainsMap`, so the identity is not
formal. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (cor commutes with inflation, cochain level)
theorem corCochainMap_comp_inflation :
    groupCohomology.cochainsMap (QuotientGroup.mk' (U.subgroupOf H))
          (ofHom ((Rep.res H.subtype A).ρ.quotientToInvariants_lift (U.subgroupOf H)))
        ≫ corCochainMap' A rep hrep
      = (groupCohomology.cochainsMap (corLayerEquiv H U).symm.toMonoidHom
            (corLayerCoeff (A := A) (H := H) hUH)
            ≫ corCochainMap' (Rep.quotientToInvariants A U) (repBar H hUH rep) (hrepBar H hUH rep
                hrep))
          ≫ groupCohomology.cochainsMap (QuotientGroup.mk' U)
            (ofHom (A.ρ.quotientToInvariants_lift U)) := by
  set fG : Rep.res (QuotientGroup.mk' U) (Rep.quotientToInvariants A U) ⟶ A :=
    ofHom (A.ρ.quotientToInvariants_lift U) with hfG
  set fH : Rep.res (QuotientGroup.mk' (U.subgroupOf H))
        (Rep.quotientToInvariants (Rep.res H.subtype A) (U.subgroupOf H)) ⟶ Rep.res H.subtype A :=
    ofHom ((Rep.res H.subtype A).ρ.quotientToInvariants_lift (U.subgroupOf H)) with hfH
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  ext y σ
  have hrepbar := repBar_corCosetEquiv H hUH rep
  -- Left-hand side: unfold the coset transfer, then the inflation cochain map.
  have lhs :
      ((groupCohomology.cochainsMap (QuotientGroup.mk' (U.subgroupOf H)) fH
            ≫ TateCohomology.corCochainMap' A rep hrep).f n).hom y σ
        = Finset.univ.sum fun q : Quotient (QuotientGroup.rightRel H) =>
            A.ρ (rep q)⁻¹ (fH.hom (y (fun t => QuotientGroup.mk' (U.subgroupOf H)
              (TateCohomology.corArgs' rep hrep n q σ t)))) := by
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      corCochainMap'_hom_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [cochainsMap_hom_apply]
  -- Right-hand side: unfold both cochain maps and the finite-layer coset transfer.
  have rhs :
      ((((groupCohomology.cochainsMap (corLayerEquiv H U).symm.toMonoidHom
              (corLayerCoeff (A := A) (H := H) hUH)
              ≫ TateCohomology.corCochainMap' (Rep.quotientToInvariants A U)
                  (repBar H hUH rep) (hrepBar H hUH rep hrep))
            ≫ groupCohomology.cochainsMap (QuotientGroup.mk' U) fG).f n).hom y σ)
        = fG.hom (Finset.univ.sum fun qb : Quotient (QuotientGroup.rightRel (corLayerSubgroup H U))
            =>
            (Rep.quotientToInvariants A U).ρ (repBar H hUH rep qb)⁻¹
              ((corLayerCoeff (A := A) (H := H) hUH).hom (y (fun t => (corLayerEquiv H U).symm
                (TateCohomology.corArgs' (repBar H hUH rep) (hrepBar H hUH rep hrep) n qb
                  (fun s => QuotientGroup.mk' U (σ s)) t))))) := by
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.hom_comp,
      LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply, cochainsMap_hom_apply,
      corCochainMap'_hom_apply]
    congr 1
  rw [lhs, rhs, map_sum]
  refine Fintype.sum_equiv (corCosetEquiv H U hUH) _ _ (fun q => ?_)
  -- equivariance of the inflation coefficient map `fG`.
  have hequiv : ∀ (w : Rep.quotientToInvariants A U),
      fG.hom ((Rep.quotientToInvariants A U).ρ (repBar H hUH rep (corCosetEquiv H U hUH q))⁻¹ w)
        = A.ρ (rep q)⁻¹ (fG.hom w) := by
    intro w
    rw [hrepbar, ← map_inv]
    exact hom_comm_apply fG ((rep q)⁻¹) w
  -- the two cochain arguments coincide.
  have harg : (fun t => (corLayerEquiv H U).symm
        (TateCohomology.corArgs' (repBar H hUH rep) (hrepBar H hUH rep hrep) n
          (corCosetEquiv H U hUH q) (fun s => QuotientGroup.mk' U (σ s)) t))
      = fun t => QuotientGroup.mk' (U.subgroupOf H)
          (TateCohomology.corArgs' rep hrep n q σ t) := by
    funext t
    rw [corArgs'_repBar_eq, MulEquiv.symm_apply_apply]
  -- the composite coefficient map `fG ∘ corLayerCoeff` equals `fH` (both are `Subtype.val`).
  have hval : ∀ (v : Rep.quotientToInvariants (Rep.res H.subtype A) (U.subgroupOf H)),
      fG.hom ((corLayerCoeff (A := A) (H := H) hUH).hom v) = fH.hom v := fun _ => rfl
  rw [hequiv, harg, hval]

/-- **Cohomology-level crux (`profinite-cohom:functor-limit` clause (c)):** `cor`
commutes with inflation, per layer, assembled from the cochain identity
`corCochainMap_comp_inflation`.  This is exactly the per-layer compatibility
square (in unfolded `layerCor` form) consumed by `layerCor_comp_canonicalInf`
(instantiate the section `rep := corRep H`, `hrep := corRep_spec H`).

Every arrow in sight is a `HomologicalComplex.homologyMap`:
* `canonicalInf A U n = groupCohomology.map (mk' U) infCoeff n`
  (`infNatTrans_app`), and `groupCohomology.map f φ n = homologyMap (cochainsMap f φ) n`;
* `TateCohomology.cor … n = homologyMap (corCochainMap' … rep hrep) n`
  (`homologyMap_corCochainMap'`), for the chosen section `rep` on the `H → G`
  side and the induced compatible section `repBar` on the layer side.
After rewriting both sides as a single `homologyMap` of a composite cochain map
(via `HomologicalComplex.homologyMap_comp`), the two composite cochain maps are
equal by `corCochainMap_comp_inflation`, so their `homologyMap`s agree.  Unlike
`layerRes_comp_canonicalInf` (clause (b)), which collapses by `groupCohomology.map_comp`
alone, here the extra ingredient is the cochain identity, since `cor` is a coset
transfer, not a `map`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (cor commutes with inflation)
theorem cor_comp_inflation (n : ℕ) :
    (groupCohomology.map (corLayerEquiv H U).symm.toMonoidHom
            (corLayerCoeff (A := A) (H := H) hUH) n
          ≫ TateCohomology.cor (Rep.quotientToInvariants A U) (corLayerSubgroup H U) n)
        ≫ canonicalInf A U n
      = canonicalInf (Rep.res H.subtype A) (U.subgroupOf H) n
          ≫ TateCohomology.cor A H n := by
  -- Realise both corestrictions via the chosen compatible transversals.
  rw [← homologyMap_corCochainMap' (Rep.quotientToInvariants A U) (repBar H hUH rep)
        (hrepBar H hUH rep hrep) n,
      ← homologyMap_corCochainMap' A rep hrep n]
  -- Realise both canonical inflations as `groupCohomology.map` of the inflation
  -- coefficient hom.
  rw [canonicalInf, canonicalInf, infNatTrans_app, infNatTrans_app]
  -- Everything is now `homologyMap` of a cochain map; fold each composite of
  -- `homologyMap`s into a single `homologyMap` of the composite cochain map.
  -- The folds are term-mode (`Eq.trans`), so the `groupCohomology Y n` vs
  -- `(inhomogeneousCochains Y).homology n` carrier is reconciled by elaboration.
  unfold groupCohomology.map
  -- The two composite cochain maps agree by the cochain-level crux.
  exact (congrArg (· ≫ _) (HomologicalComplex.homologyMap_comp _ _ n).symm).trans <|
    (HomologicalComplex.homologyMap_comp _ _ n).symm.trans <|
    (congrArg (fun c => HomologicalComplex.homologyMap c n)
      (corCochainMap_comp_inflation A H hUH rep hrep).symm).trans <|
    HomologicalComplex.homologyMap_comp _ _ n

omit hrep in
/-- **Compatibility square for corestriction** (`profinite-cohom:functor-limit` (c),
per layer). For every open normal `U ⊴ G` with `U ⊆ H`, the finite-layer
corestriction followed by the canonical inflation into `Hⁿ(G, A)` agrees with the
canonical inflation into `Hⁿ(H, A↓H)` followed by `cor^G_H`. This is the
arrow-flipped analogue of `layerRes_comp_canonicalInf` (clause (b)): here the
corestriction runs `H → G`, so the inflation into `Hⁿ(H, A↓H)` appears on the
*domain* side. It is naturality of `foundations:cor` with respect to inflation
(cor commutes with inflation), i.e. the cohomology-level crux `cor_comp_inflation`
instantiated at the canonical section `corRep H` of `H \ G`. Passing to the colimit
over `U` yields clause (c); see `cor_eq_of_layerCor`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (cor commutes with inflation, per layer)
theorem layerCor_comp_canonicalInf (n : ℕ) :
    layerCor A H U hUH n ≫ canonicalInf A U n
      = canonicalInf (Rep.res H.subtype A) (U.subgroupOf H) n
          ≫ TateCohomology.cor A H n := by
  -- Unfold `layerCor` to its two constituent arrows, then invoke the
  -- cohomology-level crux `cor_comp_inflation` for the section `corRep H`.
  unfold layerCor
  exact cor_comp_inflation A H hUH (corRep H) (corRep_spec H) n

end Crux

section InterLayerCrux

open TateCohomology

variable {k G : Type u} [CommRing k] [Group G]

/-- The induced inter-layer coset map `(H/q)\(G/q) ≃ (H/p)\(G/p)` (for `q ≤ p`, both `⊆ H`)
is induced by the inflation map `G/q → G/p` on representatives. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (inter-layer compatible transversals)
theorem corCosetEquiv_symm_trans_mk (H : Subgroup G) {p q : Subgroup G} [p.Normal] [q.Normal]
    (hpH : p ≤ H) (hqH : q ≤ H) (hqp : q ≤ p) (g : G ⧸ q) :
    ((corCosetEquiv H q hqH).symm.trans (corCosetEquiv H p hpH)) (Quotient.mk _ g)
      = Quotient.mk _ (QuotientGroup.map q p (MonoidHom.id G) (by simpa using hqp) g) := by
  refine QuotientGroup.induction_on g fun g0 => ?_
  rw [Equiv.trans_apply, corCosetEquiv_symm_mk, corCosetEquiv_mk]
  rfl

/-- The induced sections `repBar` at the layers `q ≤ p` are compatible with the inter-layer
coset map and the inflation map `G/q → G/p`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (inter-layer compatible transversals)
theorem repBar_corCosetEquiv_symm_trans (H : Subgroup G) {p q : Subgroup G} [p.Normal]
    [q.Normal] (hpH : p ≤ H) (hqH : q ≤ H) (hqp : q ≤ p)
    (rep : Quotient (QuotientGroup.rightRel H) → G)
    (qb : Quotient (QuotientGroup.rightRel (corLayerSubgroup H q))) :
    repBar H hpH rep (((corCosetEquiv H q hqH).symm.trans (corCosetEquiv H p hpH)) qb)
      = QuotientGroup.map q p (MonoidHom.id G) (by simpa using hqp) (repBar H hqH rep qb) := by
  obtain ⟨q0, rfl⟩ := (corCosetEquiv H q hqH).surjective qb
  rw [Equiv.trans_apply, Equiv.symm_apply_apply, repBar_corCosetEquiv, repBar_corCosetEquiv]
  rfl

-- `corArgs'_map` (general functoriality of the running-coset tuple `corArgs'`
-- under a group hom) is the single source of truth in
-- `CFT/Foundations/Corestriction.lean`; consumed here via `open TateCohomology`.

/-- The running-coset tuples of the induced sections `repBar` at the layers `q ≤ p` (both
`⊆ H`) correspond under the inflation maps, via `corArgs'_map` and the layer equivalences
`corLayerEquiv`.  Extracted from `corCochainMap_comp_inflation_interLayer`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (inter-layer running-coset tuples)
theorem corArgs'_repBar_interLayer (H : Subgroup G) {p q : Subgroup G} [p.Normal] [q.Normal]
    (hpH : p ≤ H) (hqH : q ≤ H) (hqp : q ≤ p)
    (rep : Quotient (QuotientGroup.rightRel H) → G)
    (hrep : ∀ q', Quotient.mk _ (rep q') = q')
    (n : ℕ) (q0 : Quotient (QuotientGroup.rightRel H)) (σ : Fin n → G ⧸ q) (t : Fin n) :
    QuotientGroup.map (q.subgroupOf H) (p.subgroupOf H) (MonoidHom.id H)
        (by simpa using Subgroup.subgroupOf_mono H hqp)
        ((corLayerEquiv H q).symm
          (TateCohomology.corArgs' (repBar H hqH rep) (hrepBar H hqH rep hrep) n
            (corCosetEquiv H q hqH q0) σ t))
      = (corLayerEquiv H p).symm
          (TateCohomology.corArgs' (repBar H hpH rep) (hrepBar H hpH rep hrep) n
            (corCosetEquiv H p hpH q0)
            (fun s => QuotientGroup.map q p (MonoidHom.id G) (by simpa using hqp) (σ s)) t) := by
  set fH := QuotientGroup.map (q.subgroupOf H) (p.subgroupOf H) (MonoidHom.id H)
      (by simpa using Subgroup.subgroupOf_mono H hqp) with hfHdef
  set fG := QuotientGroup.map q p (MonoidHom.id G) (by simpa using hqp) with hfGdef
  set eq' := (corCosetEquiv H q hqH).symm.trans (corCosetEquiv H p hpH) with heqdef
  have hcoset : ∀ g : G ⧸ q, eq' (Quotient.mk _ g) = Quotient.mk _ (fG g) :=
    corCosetEquiv_symm_trans_mk H hpH hqH hqp
  have hsec : ∀ qb, repBar H hpH rep (eq' qb) = fG (repBar H hqH rep qb) :=
    repBar_corCosetEquiv_symm_trans H hpH hqH hqp rep
  have he0 : eq' (corCosetEquiv H q hqH q0) = corCosetEquiv H p hpH q0 := by
    rw [heqdef, Equiv.trans_apply, Equiv.symm_apply_apply]
  apply (corLayerEquiv H p).injective
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [corLayerEquiv_coe]
  have hmap := corArgs'_map fG (repBar H hqH rep) (hrepBar H hqH rep hrep)
    (repBar H hpH rep) (hrepBar H hpH rep hrep) eq' hcoset hsec n
    (corCosetEquiv H q hqH q0) σ t
  rw [he0] at hmap
  rw [hmap]
  have star : restrictionQuotientMap H p (fH ((corLayerEquiv H q).symm
        (TateCohomology.corArgs' (repBar H hqH rep) (hrepBar H hqH rep hrep) n
          (corCosetEquiv H q hqH q0) σ t)))
      = fG (restrictionQuotientMap H q ((corLayerEquiv H q).symm
        (TateCohomology.corArgs' (repBar H hqH rep) (hrepBar H hqH rep hrep) n
          (corCosetEquiv H q hqH q0) σ t))) := by
    rw [hfHdef]
    exact (DFunLike.congr_fun (restrictionQuotientMap_comp_infl (H := H) hqp) _).symm
  rw [star]
  congr 1
  rw [← corLayerEquiv_coe, MulEquiv.apply_symm_apply]

-- Long proof (≈90 lines), Edison's three questions.  (1) Is the length necessary?  Mostly:
-- the same shape as `corCochainMap_comp_inflation`, doubled (two layers, two inflations),
-- and the `lhs`/`rhs` evaluations restate long cochain terms.  (2) A general lemma to
-- extract?  Done (this port): the inter-layer transversal compatibilities
-- (`corCosetEquiv_symm_trans_mk`, `repBar_corCosetEquiv_symm_trans`, `repBar_corCosetEquiv`)
-- and the running-coset tuple identity `corArgs'_repBar_interLayer` (≈30 lines) were pulled
-- out, taking the proof from 126 to ≈90 lines.  (3) Suboptimal or circular?  No: the extracted
-- lemmas are proved from `corArgs'_map` and the `corCosetEquiv` API, not from this theorem.
/-- **Cochain-level inter-layer crux** (`profinite-cohom:functor-limit` clause (c)):
the doubled version of `corCochainMap_comp_inflation`. For open normal `q ≤ p` both
`⊆ H`, the `H`-side inflation cochain map followed by the layer-`q` coset-transfer
cochain map equals the layer-`p` coset-transfer cochain map followed by the `G`-side
inflation cochain map, for a section `rep` of `H \ G` and the induced compatible
sections `repBar` at layers `p` and `q`. This is the genuinely new content behind
the inter-layer square: the coset-transfer sums at the two layers are reindexed to
one another along `corCosetEquiv`, with `corArgs'_map` matching the running-coset
tuples and `hom_comm_apply` handling coefficient equivariance. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (cor commutes with inter-layer inflation,
-- cochain level)
theorem corCochainMap_comp_inflation_interLayer (A : Rep k G) (H : Subgroup G)
    {p q : Subgroup G} [p.Normal] [q.Normal]
    (hpH : p ≤ H) (hqH : q ≤ H) (hqp : q ≤ p)
    (rep : Quotient (QuotientGroup.rightRel H) → G)
    (hrep : ∀ q', Quotient.mk _ (rep q') = q')
    [Finite (G ⧸ H)]
    [Finite ((G ⧸ p) ⧸ corLayerSubgroup H p)]
    [Finite ((G ⧸ q) ⧸ corLayerSubgroup H q)] :
    groupCohomology.cochainsMap (QuotientGroup.map (q.subgroupOf H) (p.subgroupOf H)
          (MonoidHom.id H)
          (by simpa using Subgroup.subgroupOf_mono H hqp))
        (fixedIncl (A := Rep.res H.subtype A) (Subgroup.subgroupOf_mono H hqp))
      ≫ (groupCohomology.cochainsMap (corLayerEquiv H q).symm.toMonoidHom
            (corLayerCoeff (A := A) (H := H) hqH)
            ≫ corCochainMap' (Rep.quotientToInvariants A q) (repBar H hqH rep) (hrepBar H hqH rep
                hrep))
      = (groupCohomology.cochainsMap (corLayerEquiv H p).symm.toMonoidHom
            (corLayerCoeff (A := A) (H := H) hpH)
            ≫ corCochainMap' (Rep.quotientToInvariants A p) (repBar H hpH rep) (hrepBar H hpH rep
                hrep))
        ≫ groupCohomology.cochainsMap (QuotientGroup.map q p (MonoidHom.id G) (by simpa using hqp))
            (fixedIncl (A := A) hqp) := by
  -- Group homs and coefficient morphisms of the two inflations.
  set fH := QuotientGroup.map (q.subgroupOf H) (p.subgroupOf H) (MonoidHom.id H)
      (by simpa using Subgroup.subgroupOf_mono H hqp) with hfHdef
  set fG := QuotientGroup.map q p (MonoidHom.id G) (by simpa using hqp) with hfGdef
  set φH := fixedIncl (A := Rep.res H.subtype A) (Subgroup.subgroupOf_mono H hqp) with hφH
  set φG := fixedIncl (A := A) hqp with hφG
  set coeffq := corLayerCoeff (A := A) (H := H) hqH with hcoeffq
  set coeffp := corLayerCoeff (A := A) (H := H) hpH with hcoeffp
  -- Induced coset map `(H/q)\(G/q) ≃ (H/p)\(G/p)` and its compatibilities.
  set eq' := (corCosetEquiv H q hqH).symm.trans (corCosetEquiv H p hpH) with heqdef
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  ext y σ
  -- LHS: `H`-inflation, then layer-`q` transfer.
  have lhs :
      ((groupCohomology.cochainsMap fH φH
          ≫ (groupCohomology.cochainsMap (corLayerEquiv H q).symm.toMonoidHom coeffq
            ≫ corCochainMap' (Rep.quotientToInvariants A q) (repBar H hqH rep) (hrepBar H hqH rep
                hrep))).f n).hom y σ
        = Finset.univ.sum fun qb : Quotient (QuotientGroup.rightRel (corLayerSubgroup H q)) =>
            (Rep.quotientToInvariants A q).ρ (repBar H hqH rep qb)⁻¹
              (coeffq.hom (φH.hom (y (fun t => fH ((corLayerEquiv H q).symm
                (TateCohomology.corArgs' (repBar H hqH rep) (hrepBar H hqH rep hrep) n qb σ
                    t)))))) := by
    rw [show (groupCohomology.cochainsMap fH φH
          ≫ (groupCohomology.cochainsMap (corLayerEquiv H q).symm.toMonoidHom coeffq
            ≫ corCochainMap' (Rep.quotientToInvariants A q) (repBar H hqH rep) (hrepBar H hqH rep
                hrep)))
          = ((groupCohomology.cochainsMap fH φH
            ≫ groupCohomology.cochainsMap (corLayerEquiv H q).symm.toMonoidHom coeffq)
            ≫ corCochainMap' (Rep.quotientToInvariants A q) (repBar H hqH rep) (hrepBar H hqH rep
                hrep))
        from (Category.assoc _ _ _).symm]
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      corCochainMap'_hom_apply]
    refine Finset.sum_congr rfl fun qb _ => ?_
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      cochainsMap_hom_apply, cochainsMap_hom_apply, MulEquiv.coe_toMonoidHom]
  -- RHS: layer-`p` transfer, then `G`-inflation.
  have rhs :
      (((groupCohomology.cochainsMap (corLayerEquiv H p).symm.toMonoidHom coeffp
            ≫ corCochainMap' (Rep.quotientToInvariants A p) (repBar H hpH rep) (hrepBar H hpH rep
                hrep))
          ≫ groupCohomology.cochainsMap fG φG).f n).hom y σ
        = φG.hom (Finset.univ.sum fun qb : Quotient (QuotientGroup.rightRel (corLayerSubgroup H p))
            =>
            (Rep.quotientToInvariants A p).ρ (repBar H hpH rep qb)⁻¹
              (coeffp.hom (y (fun t => (corLayerEquiv H p).symm
                (TateCohomology.corArgs' (repBar H hpH rep) (hrepBar H hpH rep hrep) n qb
                  (fun s => fG (σ s)) t))))) := by
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      cochainsMap_hom_apply]
    refine congrArg _ ?_
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      corCochainMap'_hom_apply]
    refine Finset.sum_congr rfl fun qb _ => ?_
    rw [cochainsMap_hom_apply, MulEquiv.coe_toMonoidHom]
  rw [lhs, rhs, map_sum]
  refine congr_arg _ ?_
  refine Fintype.sum_equiv eq' _ _ (fun qb => ?_)
  obtain ⟨q0, rfl⟩ := (corCosetEquiv H q hqH).surjective qb
  -- Reduce the two running cosets to a common index `q0 : H \ G`.
  have hbq := repBar_corCosetEquiv H hqH rep q0
  have hbp := repBar_corCosetEquiv H hpH rep q0
  have he0 : eq' (corCosetEquiv H q hqH q0) = corCosetEquiv H p hpH q0 := by
    rw [heqdef, Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [he0]
  -- `φG`-equivariance of the coefficient action.
  have hequiv : ∀ (w : Rep.quotientToInvariants A p),
      φG.hom ((Rep.quotientToInvariants A p).ρ (QuotientGroup.mk' p (rep q0))⁻¹ w)
        = (Rep.quotientToInvariants A q).ρ (QuotientGroup.mk' q (rep q0))⁻¹ (φG.hom w) := by
    intro w
    have hfGm : fG (QuotientGroup.mk' q (rep q0)) = QuotientGroup.mk' p (rep q0) := by
      rw [hfGdef]; rfl
    rw [← hfGm, ← map_inv]
    exact hom_comm_apply φG ((QuotientGroup.mk' q (rep q0))⁻¹) w
  -- The two running-coset tuples coincide (`corArgs'_repBar_interLayer`).
  have harg : (fun t => fH ((corLayerEquiv H q).symm
        (TateCohomology.corArgs' (repBar H hqH rep) (hrepBar H hqH rep hrep) n
          (corCosetEquiv H q hqH q0) σ t)))
      = fun t => (corLayerEquiv H p).symm
          (TateCohomology.corArgs' (repBar H hpH rep) (hrepBar H hpH rep hrep) n
            (corCosetEquiv H p hpH q0) (fun s => fG (σ s)) t) :=
    funext (corArgs'_repBar_interLayer H hpH hqH hqp rep hrep n q0 σ)
  -- Coefficient-inclusion composites agree on values.
  have hcoeff : ∀ (w : Rep.quotientToInvariants (Rep.res H.subtype A) (p.subgroupOf H)),
      coeffq.hom (φH.hom w) = φG.hom (coeffp.hom w) := by
    intro w; rw [hcoeffq, hcoeffp, hφH, hφG]; rfl
  rw [hbq, hbp, hequiv]
  congr 1
  rw [harg]
  exact hcoeff _

-- blueprint.tex profinite-cohom:functor-limit (c) (cor commutes with inter-layer inflation)
-- The `[Finite (G ⧸ H)]` hypothesis is kept so the two per-layer coset `Finite`
-- witnesses match those produced by `corLayerFintype` at the `layerCorNatTrans` call
-- site; under the local `Fintype.ofFinite` instance they are proof-irrelevance-defeq.
/-- **Inter-layer compatibility square for corestriction** (`profinite-cohom:functor-limit`
(c)): for open normal `q ≤ p` both `⊆ H`, the finite-layer corestriction commutes with
the inflation transitions of the reindexed `H`- and `G`-side systems. Concretely, the
`H`-side inflation `Hⁿ(H/(H∩p), A^{H∩p}) ⟶ Hⁿ(H/(H∩q), A^{H∩q})` followed by
`layerCor` at `q` equals `layerCor` at `p` followed by the `G`-side inflation
`Hⁿ(G/p, A^p) ⟶ Hⁿ(G/q, A^q)`. This is the *inter-layer* form of
`layerCor_comp_canonicalInf`; it is the naturality content consumed by
`layerCorNatTrans` (`CorestrictionColimit.lean`). Assembled from the cochain-level
inter-layer crux `corCochainMap_comp_inflation_interLayer`, exactly as
`cor_comp_inflation` is assembled from `corCochainMap_comp_inflation`. -/
theorem layerCor_comp_inflation (A : Rep k G) (H : Subgroup G) {p q : Subgroup G}
    [p.Normal] [q.Normal] [Finite (G ⧸ H)]
    [Finite ((G ⧸ p) ⧸ corLayerSubgroup H p)] [Finite ((G ⧸ q) ⧸ corLayerSubgroup H q)]
    (hpH : p ≤ H) (hqH : q ≤ H) (hqp : q ≤ p) (n : ℕ) :
    inflationMap (A := Rep.res H.subtype A) (Subgroup.subgroupOf_mono H hqp) n
        ≫ layerCor A H q hqH n
      = layerCor A H p hpH n ≫ inflationMap (A := A) hqp n := by
  unfold layerCor inflationMap
  rw [← homologyMap_corCochainMap' (Rep.quotientToInvariants A q) (repBar H hqH (corRep H))
        (hrepBar H hqH (corRep H) (corRep_spec H)) n,
      ← homologyMap_corCochainMap' (Rep.quotientToInvariants A p) (repBar H hpH (corRep H))
        (hrepBar H hpH (corRep H) (corRep_spec H)) n]
  unfold groupCohomology.map
  exact (congrArg (_ ≫ ·) (HomologicalComplex.homologyMap_comp _ _ n).symm).trans <|
    (HomologicalComplex.homologyMap_comp _ _ n).symm.trans <|
    (congrArg (fun c => HomologicalComplex.homologyMap c n)
      (corCochainMap_comp_inflation_interLayer A H hpH hqH hqp (corRep H) (corRep_spec H))).trans <|
    (HomologicalComplex.homologyMap_comp _ _ n).trans <|
    congrArg (· ≫ _) (HomologicalComplex.homologyMap_comp _ _ n)

end InterLayerCrux

-- The clause-(c) colimit characterisation of corestriction, `cor_eq_of_layerCor`,
-- lives in `CorestrictionColimit.lean`: it is stated in the hypothesis-guarded
-- `IsColimit.map … layerCorNatTrans = cor` packaging, which requires the
-- reindexing functors `corIndexToH` / `corIndexInclusion` and the natural
-- transformation `layerCorNatTrans` defined there (that file imports this one).

end ContinuousCohomology
