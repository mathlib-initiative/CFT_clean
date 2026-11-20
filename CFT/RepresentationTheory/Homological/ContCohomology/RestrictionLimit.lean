/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Colimit

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeOfGroup


/-!
# Part 7: restriction and the finite-layer colimit (`profinite-cohom:functor-limit` clause (b))

This module develops clause (b) of `blueprint.tex \label{profinite-cohom:functor-limit}`:
for a **closed** subgroup `H ⊆ G` of a profinite group, restriction
`res^G_H : Hⁿ(G, A) → Hⁿ(H, A)` is the colimit over the open normal subgroups
`U ⊴ G` of the finite-layer restrictions
`res^{G/U}_{H/(H∩U)} : Hⁿ(G/U, A^U) → Hⁿ(H/(H∩U), A^{H∩U})`, followed by the
coefficient inclusion `A^U ↪ A^{H∩U}`.

Here `H ∩ U` is modelled as `U.subgroupOf H = U.comap H.subtype`, the open normal
subgroup of `H` obtained by intersecting `U` with `H`; `A^U ⊆ A^{H∩U}` because a
`U`-invariant element is a fortiori `(H ∩ U)`-invariant.

## Main definitions

* `ContinuousCohomology.restrictionQuotientMap H U` — the injective group
  homomorphism `H/(H∩U) →* G/U` induced by the inclusion `H ↪ G`
  (reuse of `QuotientGroup.map`).
* `ContinuousCohomology.fixedInclRes H U` — the `H/(H∩U)`-equivariant
  coefficient inclusion `A^U ↪ A^{H∩U}`.
* `ContinuousCohomology.layerRes A H U n` — the finite-layer restriction
  `Hⁿ(G/U, A^U) → Hⁿ(H/(H∩U), A^{H∩U})` (`res^{G/U}_{H/(H∩U)}` composed with the
  coefficient inclusion `A^U ↪ A^{H∩U}`).

## Main results

* `ContinuousCohomology.layerRes_comp_canonicalInf` — the load-bearing
  compatibility square: for every open normal `U`,
  `layerRes A H U n ≫ inf^H_{H/(H∩U)} = inf^G_{G/U} ≫ res^G_H`.
  This is naturality of restriction in the pair `(group, module)`
  (`foundations:res`) at the `U`-th layer, and is the per-layer content of
  clause (b). Passing to the colimit over `U` upgrades it to the statement that
  `res^G_H` is the colimit of the `layerRes A H U n` — see the follow-up task
  `profinite-cohom-1-3-2-1` (which consumes the general `H`-side colimit
  identification `Hⁿ(H, A) = varinjlim_U Hⁿ(H/(H∩U), A^{H∩U})`).

## Reuse

Restriction is `TateCohomology.res` (`foundations:res`, a wrapper over
`groupCohomology.map`); the finite-layer inflation `canonicalInf` comes from
`CFT/ProfiniteCohomology/FiniteLayers.lean`, the fixed representations `A^U` are
Mathlib's `Rep.quotientToInvariants`;
the group homomorphism `H/(H∩U) →* G/U` is `QuotientGroup.map` over the inclusion
`H.subtype`.
-/

@[expose] public section

open CategoryTheory Rep Representation groupCohomology

namespace ContinuousCohomology

universe u

section Restriction

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G) (H : Subgroup G)

/-- The injective group homomorphism `H/(H∩U) →* G/U` induced by the inclusion
`H ↪ G`, where `H ∩ U` is modelled as `U.subgroupOf H`. This is the group map
underlying the finite-layer restriction of clause (b). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (the layers `H/(H∩U) ↪ G/U`)
-- Transparent wrapper: a `QuotientGroup.map` literal on the inclusion `H ↪ G`.
-- Declared `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def restrictionQuotientMap (U : Subgroup G) [U.Normal] :
    H ⧸ U.subgroupOf H →* G ⧸ U :=
  QuotientGroup.map (U.subgroupOf H) U H.subtype
    (show U.subgroupOf H ≤ U.comap H.subtype from le_rfl)

variable {A H}

/-- Monotonicity of fixed submodules along `H`: a `U`-invariant element of `A` is
also `(H ∩ U)`-invariant, i.e. `A^U ⊆ A^{H∩U}` inside `A`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (`A^U ⊆ A^{H∩U}`)
theorem invariants_le_res {U : Subgroup G} :
    invariants (A.ρ.comp U.subtype) ≤
      invariants ((Rep.res H.subtype A).ρ.comp (U.subgroupOf H).subtype) :=
  fun _ hx g => hx ⟨H.subtype g.val, g.property⟩

/-- The `H/(H∩U)`-equivariant coefficient inclusion `A^U ↪ A^{H∩U}` used as the
coefficient morphism of the finite-layer restriction. Its source is the
`H/(H∩U)`-representation `A^U` obtained by restricting `Rep.quotientToInvariants A U` along
`restrictionQuotientMap H U`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (coefficient map `A^U ↪ A^{H∩U}`)
-- Transparent wrapper: `Rep.ofHom` of `Submodule.inclusion` (same shape as `fixedIncl`), the
-- equivariance a `Prop` side goal.
-- Declared `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def fixedInclRes {U : Subgroup G} [U.Normal] :
    Rep.res (restrictionQuotientMap H U) (Rep.quotientToInvariants A U) ⟶
      Rep.quotientToInvariants (Rep.res H.subtype A) (U.subgroupOf H) :=
  Rep.ofHom ⟨Submodule.inclusion invariants_le_res, fun g => by
    refine QuotientGroup.induction_on g fun g => ?_
    ext a
    rfl⟩

/-- The finite-layer **restriction** `Hⁿ(G/U, A^U) ⟶ Hⁿ(H/(H∩U), A^{H∩U})` for an
open normal `U ⊴ G`: restrict along `H/(H∩U) ↪ G/U` with the coefficient
inclusion `A^U ↪ A^{H∩U}`. This is `res^{G/U}_{H/(H∩U)}` followed by the
coefficient map, the `U`-th component of clause (b). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (finite-layer restriction)
-- Transparent wrapper: `groupCohomology.map` of the known maps `restrictionQuotientMap H U` and
-- `fixedInclRes`. Declared `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in
-- `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def layerRes (A : Rep k G) (H : Subgroup G) (U : Subgroup G) [U.Normal] (n : ℕ) :
    groupCohomology (Rep.quotientToInvariants A U) n ⟶
      groupCohomology (Rep.quotientToInvariants (Rep.res H.subtype A) (U.subgroupOf H)) n :=
  groupCohomology.map (restrictionQuotientMap H U) fixedInclRes n

/-- The quotient map `H/(H∩U) →* G/U` precomposed with `mk' (H∩U)` equals `mk' U`
precomposed with the inclusion `H ↪ G`; i.e. the square
`H → G, H → H/(H∩U) → G/U, G → G/U` commutes. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (compatibility of the tower)
theorem restrictionQuotientMap_comp_mk' {U : Subgroup G} [U.Normal] :
    (restrictionQuotientMap H U).comp (QuotientGroup.mk' (U.subgroupOf H))
      = (QuotientGroup.mk' U).comp H.subtype := by
  ext g; rfl

/-- `restrictionQuotientMap H U : H ⧸ (H∩U) →* G ⧸ U` is injective: a coset `h·(H∩U)`
mapping to the trivial coset means `h ∈ U`, but `h ∈ H`, so `h ∈ H∩U`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (`H⧸(H∩U) ↪ G⧸U`)
theorem restrictionQuotientMap_injective (U : Subgroup G) [U.Normal] :
    Function.Injective (restrictionQuotientMap H U) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  induction x using QuotientGroup.induction_on with
  | H h =>
    have hx' : ((h : G) : G ⧸ U) = 1 := hx
    rw [QuotientGroup.eq_one_iff] at hx' ⊢
    simpa [Subgroup.mem_subgroupOf] using hx'

/-- The range of `restrictionQuotientMap H U` is exactly the finite-layer image
`H·U/U = H.map (mk' U)` (`layerImage H U`). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (range = `HU/U`)
theorem restrictionQuotientMap_range (U : Subgroup G) [U.Normal] :
    (restrictionQuotientMap H U).range = H.map (QuotientGroup.mk' U) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    induction x using QuotientGroup.induction_on with
    | H h => exact ⟨(h : G), h.property, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨QuotientGroup.mk (⟨g, hg⟩ : H), rfl⟩

/-- **Step (i) of the res–Sylow bridge (2b-ii):** the group isomorphism
`H ⧸ (H∩U) ≃* layerImage H U` induced by `restrictionQuotientMap H U`, together
with the fact that composing it with the inclusion `layerImage H U ↪ G ⧸ U`
recovers `restrictionQuotientMap H U`. This is the factorisation
`restrictionQuotientMap = (inclusion) ∘ (iso)` used to rewrite the abstract
restriction map into "res to the finite subgroup `layerImage`, then transport
along the iso". -/
-- blueprint.tex foundations:res-sylow (Prop) — `H⧸(H∩U) ≃* HU/U`
-- Transparent wrapper: the composite `MonoidHom.ofInjective … ≪≫ MulEquiv.subgroupCongr …` of
-- Mathlib equivalences; no choice or limit.
-- Declared `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def restrictionLayerEquiv (U : Subgroup G) [U.Normal] :
    H ⧸ U.subgroupOf H ≃* H.map (QuotientGroup.mk' U) :=
  (MonoidHom.ofInjective (restrictionQuotientMap_injective (H := H) U)).trans
    (MulEquiv.subgroupCongr (restrictionQuotientMap_range (H := H) U))

/-- The isomorphism `restrictionLayerEquiv`, followed by the inclusion
`layerImage H U ↪ G ⧸ U`, is `restrictionQuotientMap H U`. -/
-- blueprint.tex foundations:res-sylow (Prop) — factorisation through `HU/U`
theorem restrictionLayerEquiv_comp_subtype (U : Subgroup G) [U.Normal] :
    (H.map (QuotientGroup.mk' U)).subtype.comp
        (restrictionLayerEquiv (H := H) U).toMonoidHom
      = restrictionQuotientMap H U := by
  ext x
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Step (ii) + assembly of the res–Sylow bridge (2b-ii), two-step form.** The
abstract finite-layer restriction `layerRes A H U n` (i.e. `groupCohomology.map`
along `restrictionQuotientMap H U` with the coefficient inclusion `A^U ↪ A^{H∩U}`)
factors, via the group factorisation `restrictionQuotientMap = incl ∘ e` of step
(i), as the blueprint's **restriction to the finite subgroup layer**
`layerImage H U = HU/U` (`TateCohomology.res` to `H.map (mk' U)`, keeping the
coefficients `A^U`) followed by the change-of-group map
`groupCohomology.map e (coeff : A^U ↪ A^{H∩U})` transporting along the group
isomorphism `H⧸(H∩U) ≃* layerImage H U` and applying the coefficient change.
This is what `res_injOn_primaryComponent_layerImage` (the res–Sylow injectivity
recovery) consumes: the res-to-layer factor lands in
`Hⁿ(layerImage H U, A^U)`. -/
-- blueprint.tex foundations:res-sylow (Prop) — layerRes = res-to-HU/U then coeff-change
theorem layerRes_eq_res_layerImage (U : Subgroup G) [U.Normal] (n : ℕ) :
    layerRes A H U n
      = TateCohomology.res (Rep.quotientToInvariants A U) (H.map (QuotientGroup.mk' U)) n
        ≫ groupCohomology.map (restrictionLayerEquiv (H := H) U).toMonoidHom
            fixedInclRes n := by
  rw [layerRes, TateCohomology.res, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr (restrictionLayerEquiv_comp_subtype (H := H) U).symm ?_ n
  ext x
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Step (ii) of the res–Sylow bridge (2b-ii), coefficient split.** The
change-of-group map along the group isomorphism `e : H⧸(H∩U) ≃* layerImage H U`
carrying the coefficient inclusion `A^U ↪ A^{H∩U}` (`fixedInclRes`) splits, by
bifunctoriality of `groupCohomology.map`, into the **pure transport** along `e`
(coefficient identity on `A^U`) followed by the **coefficient change**
`A^U ↪ A^{H∩U}` on `Hⁿ(H⧸(H∩U), -)` (a `groupCohomology.map` along the identity
group hom). -/
-- blueprint.tex foundations:res-sylow (Prop) — transport-then-coeff-change split
theorem map_e_fixedInclRes_eq_transport_coeff (U : Subgroup G) [U.Normal] (n : ℕ) :
    groupCohomology.map (restrictionLayerEquiv (H := H) U).toMonoidHom fixedInclRes n
      = groupCohomology.map (restrictionLayerEquiv (H := H) U).toMonoidHom
          (𝟙 (Rep.res (restrictionLayerEquiv (H := H) U).toMonoidHom
              (Rep.res (H.map (QuotientGroup.mk' U)).subtype (Rep.quotientToInvariants A U)))) n
        ≫ groupCohomology.map (MonoidHom.id (H ⧸ U.subgroupOf H))
            (A := Rep.res (restrictionQuotientMap H U) (Rep.quotientToInvariants A U))
            fixedInclRes n := by
  rw [← groupCohomology.map_comp]
  refine groupCohomology.map_congr (by rw [MonoidHom.comp_id]) ?_ n
  ext x
  rfl

/-- **Full three-step form of the res–Sylow bridge (2b-ii).** Assembling
`layerRes_eq_res_layerImage` (step (i)) with `map_e_fixedInclRes_eq_transport_coeff`
(step (ii)), the abstract finite-layer restriction `layerRes A H U n` is exactly
the blueprint's composite:

1. restriction to the finite subgroup layer `layerImage H U = HU/U`
   (`TateCohomology.res`, coefficients `A^U`),
2. transport along the group isomorphism `H⧸(H∩U) ≃* layerImage H U`
   (coefficients still `A^U`),
3. the coefficient change `A^U ↪ A^{H∩U}` on `Hⁿ(H⧸(H∩U), -)`. -/
-- blueprint.tex foundations:res-sylow (Prop) — layerRes = res-to-layer ∘ transport ∘ coeff
theorem layerRes_eq_res_transport_coeff (U : Subgroup G) [U.Normal] (n : ℕ) :
    layerRes A H U n
      = TateCohomology.res (Rep.quotientToInvariants A U) (H.map (QuotientGroup.mk' U)) n
        ≫ groupCohomology.map (restrictionLayerEquiv (H := H) U).toMonoidHom
            (𝟙 (Rep.res (restrictionLayerEquiv (H := H) U).toMonoidHom
              (Rep.res (H.map (QuotientGroup.mk' U)).subtype (Rep.quotientToInvariants A U)))) n
        ≫ groupCohomology.map (MonoidHom.id (H ⧸ U.subgroupOf H))
            (A := Rep.res (restrictionQuotientMap H U) (Rep.quotientToInvariants A U))
            fixedInclRes n := by
  rw [layerRes_eq_res_layerImage, map_e_fixedInclRes_eq_transport_coeff]

set_option backward.isDefEq.respectTransparency false in
/-- **Compatibility square for restriction** (`profinite-cohom:functor-limit` (b),
per layer). For every open normal `U ⊴ G`, the finite-layer restriction followed
by the canonical inflation into `Hⁿ(H, A)` agrees with the canonical inflation
into `Hⁿ(G, A)` followed by `res^G_H`. Passing to the colimit over `U` yields
clause (b). This is naturality of `foundations:res` in the pair `(group, module)`,
proved by transitivity of `groupCohomology.map`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (res is the colimit of layer res)
theorem layerRes_comp_canonicalInf {U : Subgroup G} [U.Normal] (n : ℕ) :
    layerRes A H U n ≫ canonicalInf (Rep.res H.subtype A) (U.subgroupOf H) n
      = canonicalInf A U n ≫ TateCohomology.res A H n := by
  -- LHS: `map (restrictionQuotientMap) fixedInclRes ≫ map (mk' (H∩U)) lift`
  --    = `map (restrictionQuotientMap ∘ mk' (H∩U)) (…)`.
  -- RHS: `map (mk' U) lift ≫ map (H.subtype) 𝟙`
  --    = `map (mk' U ∘ H.subtype) (…)`.
  -- The two group homs agree by `restrictionQuotientMap_comp_mk'`; the coefficient
  -- maps agree because both are the inclusion `A^U ↪ A`, viewed over `H`.
  rw [layerRes, canonicalInf, canonicalInf, infNatTrans_app, infNatTrans_app,
    TateCohomology.res, ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr restrictionQuotientMap_comp_mk' ?_ n
  ext x
  rfl

/-- Group-hom naturality square underlying the restriction natural transformation:
for `V ≤ U` (both open normal in `G`), inflating `G ⧸ V ↠ G ⧸ U` and then
restricting to `H ⧸ (H∩V) ↪ G ⧸ V` agrees with restricting to `H ⧸ (H∩U) ↪ G ⧸ U`
and then inflating `H ⧸ (H∩V) ↠ H ⧸ (H∩U)`. This is the restriction analogue of
`quotientMap_comp_mk'`, packaging the commuting square of quotient towers. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (naturality of restriction in `U`)
theorem restrictionQuotientMap_comp_infl {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) :
    (QuotientGroup.map V U (MonoidHom.id G) (by simpa using h)).comp
        (restrictionQuotientMap H V)
      = (restrictionQuotientMap H U).comp
        (QuotientGroup.map (V.subgroupOf H) (U.subgroupOf H) (MonoidHom.id H)
          (by simpa using Subgroup.subgroupOf_mono H h)) := by
  ext g; rfl

section CoeffTrace

variable {W : Subgroup G} [W.Normal] [Finite (W ⧸ H.subgroupOf W)]

/-- The coefficient **trace** underlying linear map `A^{H∩W} → A`, sending
`a ↦ ∑_{w ∈ W/(H∩W)} w • a` (a sum over a transversal of `H∩W` in `W`, picked via
`Quotient.out`). For `(H∩W)`-invariant `a` the value is independent of the
transversal and lies in `A^W`; see `coeffTraceLinAux_mem`. -/
-- blueprint.tex foundations:res-sylow (coefficient trace `A^{H∩W} → A^W`)
-- Transparent wrapper: a closed-form finite sum `∑ w, A.ρ w.out ∘ₗ subtype` of Mathlib linear maps.
-- Declared `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def coeffTraceLinAux :
    invariants ((Rep.res H.subtype A).ρ.comp (W.subgroupOf H).subtype) →ₗ[k] A :=
  letI := Fintype.ofFinite (W ⧸ H.subgroupOf W)
  ∑ w : W ⧸ H.subgroupOf W,
    A.ρ ((Quotient.out w : W) : G) ∘ₗ
      (invariants ((Rep.res H.subtype A).ρ.comp (W.subgroupOf H).subtype)).subtype

omit [W.Normal] in
/-- The coefficient trace lands in `A^W`: for `(H∩W)`-invariant `a`, the full sum
`∑_{w ∈ W/(H∩W)} w • a` is `W`-invariant. -/
-- blueprint.tex foundations:res-sylow (trace well-defined into `A^W`)
theorem coeffTraceLinAux_mem
    (a : invariants ((Rep.res H.subtype A).ρ.comp (W.subgroupOf H).subtype)) :
    coeffTraceLinAux (A := A) (H := H) (W := W) a ∈ invariants (A.ρ.comp W.subtype) := by
  classical
  let := Fintype.ofFinite (W ⧸ H.subgroupOf W)
  -- The value of the trace sum, as a plain sum over the transversal.
  have hval : coeffTraceLinAux (A := A) (H := H) (W := W) a
      = ∑ w : W ⧸ H.subgroupOf W, A.ρ ((Quotient.out w : W) : G) (a : A) := by
    simp only [coeffTraceLinAux, LinearMap.sum_apply, LinearMap.comp_apply,
      Submodule.coe_subtype]
  rw [Representation.mem_invariants]
  intro u
  -- `(A.ρ.comp W.subtype) u = A.ρ (u : G)`, distribute over the sum.
  rw [MonoidHom.comp_apply, hval, map_sum]
  -- Reindex the target sum by left translation `w ↦ u • w`, a bijection of the
  -- finite coset space `W ⧸ (H ∩ W)`.
  rw [← Equiv.sum_comp (MulAction.toPerm u)
      (fun w : W ⧸ H.subgroupOf W => A.ρ ((Quotient.out w : W) : G) (a : A))]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  -- `u • w` and `u * w.out` represent the same coset, differing by `h ∈ H ∩ W`.
  obtain ⟨h, hh⟩ :=
    QuotientGroup.mk_out_eq_mul (H.subgroupOf W) (u * Quotient.out w)
  have hsmul : (MulAction.toPerm u) w
      = (QuotientGroup.mk (u * Quotient.out w) : W ⧸ H.subgroupOf W) := by
    simp only [MulAction.toPerm_apply]
    rw [← MulAction.Quotient.mk_smul_out (H := H.subgroupOf W) (b := u) (q := w), smul_eq_mul]
  -- The `H ∩ W`-factor `h` fixes `a`, since `a` is `(H ∩ W)`-invariant.
  have hfix : A.ρ (((h : W) : G)) (a : A) = (a : A) := by
    have hmemH : ((h : W) : G) ∈ H := (Subgroup.mem_subgroupOf).1 h.property
    have := (Representation.mem_invariants _ _).1 a.property
      (⟨⟨((h : W) : G), hmemH⟩, by
        simp [Subgroup.mem_subgroupOf]⟩ : (W.subgroupOf H))
    simpa [Rep.res, MonoidHom.comp_apply] using this
  -- Combine: `A.ρ u (A.ρ w.out a) = A.ρ ((u•w).out) a`.
  conv_rhs => rw [hsmul, hh, Subgroup.coe_mul, Subgroup.coe_mul, map_mul,
    mul_apply_eq_comp, hfix, map_mul, mul_apply_eq_comp]
  rfl

/-- The coefficient **trace** `A^{H∩W} → A^W` as a `k`-linear map (the
`coeffTraceLinAux` sum corestricted to its image in `A^W`). -/
-- blueprint.tex foundations:res-sylow (coefficient trace `A^{H∩W} → A^W`)
-- Transparent wrapper: `LinearMap.codRestrict` of `coeffTraceLinAux`.
-- Declared `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def coeffTraceLin :
    invariants ((Rep.res H.subtype A).ρ.comp (W.subgroupOf H).subtype) →ₗ[k]
      invariants (A.ρ.comp W.subtype) :=
  (coeffTraceLinAux (A := A) (H := H) (W := W)).codRestrict _ coeffTraceLinAux_mem

omit [Finite (W ⧸ H.subgroupOf W)] in
/-- Conjugation by `h ∈ H`, `w ↦ h⁻¹ w h` (an automorphism of `W` since `W ⊴ G`), preserves
`H ∩ W` and hence **permutes the cosets** `W ⧸ (H ∩ W)`. -/
-- blueprint.tex foundations:res-sylow (equivariance of the coefficient trace: reindexing)
def conjCosetPerm (h : H) : (W ⧸ H.subgroupOf W) ≃ (W ⧸ H.subgroupOf W) :=
  Quotient.congr (MulAut.conjNormal (H.subtype h)⁻¹).toEquiv fun x y => by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, MulEquiv.toEquiv_eq_coe,
      MulEquiv.coe_toEquiv, ← map_inv, ← map_mul, Subgroup.mem_subgroupOf,
      Subgroup.mem_subgroupOf, MulAut.conjNormal_apply, inv_inv, Subgroup.coe_subtype,
      Subgroup.mul_mem_cancel_right H h.property, Subgroup.mul_mem_cancel_left H (H.inv_mem
          h.property)]

omit [Finite (W ⧸ H.subgroupOf W)] in
/-- `conjCosetPerm h ⟦w⟧ = ⟦h⁻¹ w h⟧`. -/
-- blueprint.tex foundations:res-sylow (equivariance of the coefficient trace: reindexing)
theorem conjCosetPerm_mk (h : H) (w : W) :
    conjCosetPerm h (w : W ⧸ H.subgroupOf W)
      = ((MulAut.conjNormal (H.subtype h)⁻¹ w : W) : W ⧸ H.subgroupOf W) := rfl

/-- The coefficient **trace** as a morphism of `H/(H∩W)`-representations
`A^{H∩W} ⟶ A^W`. The `H/(H∩W)`-equivariance holds because conjugation by
`h ∈ H` permutes the transversal `W/(H∩W)` (`W ⊴ G` gives `h⁻¹Wh = W`, and
`h ∈ H` gives `h⁻¹(H∩W)h = H∩W`). -/
-- blueprint.tex foundations:res-sylow (coefficient trace as a rep morphism)
-- Transparent wrapper: `Rep.ofHom` of `coeffTraceLin`, the equivariance a `Prop` side goal.
-- Declared `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
-- Length (> 40 lines, rule 6): the equivariance proof reindexes the transversal sum by the
-- conjugation permutation of `W ⧸ (H ⊓ W)`; that permutation, formerly built inline, is extracted
-- as `conjCosetPerm` (task port-profinitecohomology-l05-2-1). What remains (expanding the trace on
-- both sides, the `H ∩ W`-factor fixing `a`) is specific to this map. Standard strategy; not
-- circular.
noncomputable def coeffTraceRes :
    Rep.quotientToInvariants (Rep.res H.subtype A) (W.subgroupOf H) ⟶
      Rep.res (restrictionQuotientMap H W) (Rep.quotientToInvariants A W) :=
  Rep.ofHom ⟨coeffTraceLin (A := A), fun g => by
    classical
    let := Fintype.ofFinite (W ⧸ H.subgroupOf W)
    -- Reduce to a representative `h : H` of `g : H ⧸ (H∩W)`.
    induction g using QuotientGroup.induction_on with
    | _ h =>
    -- The action `A^{H∩W} → A` corestricted to `A`: expand `coeffTraceLin` on any
    -- argument as the transversal sum `∑_w A.ρ w.out (· : A)`.
    have expand : ∀ x : invariants ((Rep.res H.subtype A).ρ.comp (W.subgroupOf H).subtype),
        (↑(coeffTraceLin (A := A) (H := H) (W := W) x) : A)
          = ∑ w : W ⧸ H.subgroupOf W, A.ρ ((Quotient.out w : W) : G) (x : A) := by
      intro x
      simp only [coeffTraceLin, LinearMap.codRestrict_apply, coeffTraceLinAux,
        LinearMap.sum_apply, LinearMap.comp_apply, Submodule.coe_subtype]
    -- Equality of the two `A^W`-valued linear maps: check on an `a ∈ A^{H∩W}`, then
    -- corestrict to `A` (the invariants inclusion is injective).
    ext a
    -- LHS coercion: `coeffTraceLin (source.ρ ⟦h⟧ a)`; the source action corestricts
    -- to `A.ρ (h:G)`, so `(source.ρ ⟦h⟧ a : A) = A.ρ (h:G) a` (`ofQuotient_coe_apply`,
    -- `Rep.res_obj_ρ` via `simp`, not a defeq `rfl`).
    have hsrc : (((Rep.quotientToInvariants (Rep.res H.subtype A) (W.subgroupOf H)).ρ
        (QuotientGroup.mk h)) a : A) = A.ρ (H.subtype h) (a : A) := by
      simp
    -- RHS: the target action corestricts to `A.ρ (h:G)` as well (`QuotientGroup.map_mk`).
    have htgt : ∀ y : invariants (A.ρ.comp W.subtype),
        (((Rep.res (restrictionQuotientMap H W) (Rep.quotientToInvariants A W)).ρ
          (QuotientGroup.mk h)) y : A) = A.ρ (H.subtype h) (y : A) := fun _ => by
      simp [restrictionQuotientMap]
    -- Rewrite both sides as sums over the transversal.
    rw [LinearMap.comp_apply, LinearMap.comp_apply, htgt, expand, expand, hsrc,
      map_sum]
    -- Goal: `∑_w A.ρ w.out (A.ρ h a) = ∑_w A.ρ h (A.ρ w.out a)`, i.e.
    -- `∑_w A.ρ (w.out * h) a = ∑_w A.ρ (h * w.out) a`.
    -- Conjugation by `h` permutes `W/(H∩W)` (`conjCosetPerm`): `⟦w⟧ ↦ ⟦h⁻¹ w h⟧`.
    set φ : W ≃* W := MulAut.conjNormal (H.subtype h)⁻¹ with hφ
    have hφmem : ∀ z : W, ((φ z : W) : G) = (H.subtype h)⁻¹ * (z : G) * (H.subtype h) := by
      intro z
      simp [hφ]
    let e : (W ⧸ H.subgroupOf W) ≃ (W ⧸ H.subgroupOf W) := conjCosetPerm h
    -- Reindex the RHS sum by the conjugation permutation `e`.
    refine Fintype.sum_bijective e e.bijective
      (fun w => A.ρ ((Quotient.out w : W) : G) (A.ρ (H.subtype h) (a : A)))
      (fun w => A.ρ (H.subtype h) (A.ρ ((Quotient.out w : W) : G) (a : A)))
      (fun w => ?_)
    -- `e w = ⟦h⁻¹ w.out h⟧`, so `(e w).out = (h⁻¹ w.out h) * c` with `c ∈ N`.
    have hew : e w = QuotientGroup.mk (φ (Quotient.out w)) := by
      conv_lhs => rw [← QuotientGroup.out_eq' w]
      exact conjCosetPerm_mk h _
    obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (H.subgroupOf W) (φ (Quotient.out w))
    -- `c ∈ N` fixes `a` (as `a` is `(H∩W)`-invariant).
    have hcfix : A.ρ ((c : W) : G) (a : A) = (a : A) := by
      have hmemH : ((c : W) : G) ∈ H := (Subgroup.mem_subgroupOf).1 c.property
      have := (Representation.mem_invariants _ _).1 a.property
        (⟨⟨((c : W) : G), hmemH⟩, by
          simp [Subgroup.mem_subgroupOf]⟩ : (W.subgroupOf H))
      simpa [Rep.res, MonoidHom.comp_apply] using this
    -- Combine: `A.ρ h (A.ρ (e w).out a) = A.ρ (w.out * h) a`.
    rw [hew, hc]
    simp only [Subgroup.coe_mul, hφmem, map_mul, mul_apply_eq_comp, hcfix]
    -- RHS is `A.ρ h (A.ρ h⁻¹ (…))`, which cancels to the LHS.
    rw [← mul_apply_eq_comp (A.ρ (H.subtype h)) (A.ρ (H.subtype h)⁻¹), ← map_mul,
      mul_inv_cancel, map_one, one_apply_eq_self]⟩ -- blueprint.tex foundations:res-sylow

/-- The **retraction identity**: `coeffTraceRes ∘ fixedInclRes = m • 𝟙` in the
category of `H/(H∩W)`-representations, where `m = [W : H∩W] = card (W/(H∩W))`.
For `a ∈ A^W`, every `w • a = a`, so the sum is `m • a`. -/
-- blueprint.tex foundations:res-sylow (trace ∘ incl = m • id)
theorem coeffTraceRes_comp_fixedInclRes :
    (fixedInclRes (A := A) (H := H) (U := W)) ≫ coeffTraceRes (A := A)
      = (Nat.card (W ⧸ H.subgroupOf W)) • 𝟙 _ := by
  classical
  let := Fintype.ofFinite (W ⧸ H.subgroupOf W)
  -- Reduce to an equality of underlying `k`-linear maps, then to elements.
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine LinearMap.ext fun x => ?_
  -- `x : A^W`; reduce to underlying elements of `A`.
  apply Subtype.ext
  -- Each `A.ρ (w.out) (x : A) = (x : A)` because `x` is `W`-invariant and `w.out ∈ W`.
  have hfix : ∀ w : W ⧸ H.subgroupOf W,
      A.ρ ((Quotient.out w : W) : G) (x : A) = (x : A) := by
    intro w
    have := (Representation.mem_invariants _ _).1 x.property (Quotient.out w : W)
    simpa [MonoidHom.comp_apply] using this
  -- LHS: the trace sum over the transversal; RHS: `m • (x : A)`.
  simp only [Rep.hom_comp, Rep.nsmul_hom, Rep.hom_id,
    Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.comp_apply, coeffTraceRes, fixedInclRes, Rep.hom_ofHom,
    Representation.IntertwiningMap.coe_mk, coeffTraceLin, LinearMap.codRestrict_apply,
    coeffTraceLinAux, LinearMap.sum_apply, LinearMap.comp_apply, Submodule.coe_subtype,
    Submodule.coe_inclusion, Representation.IntertwiningMap.coe_nsmul,
    Representation.IntertwiningMap.id_apply, Pi.smul_apply, hfix, Finset.sum_const,
    Finset.card_univ, Nat.card_eq_fintype_card]
  exact (AddSubmonoidClass.coe_nsmul x _).symm

end CoeffTrace

variable (A H) [TopologicalSpace G]

/-- The **reindexed `H`-side finite-layer system**: the pullback of
`finiteLayerSystem (Rep.res H.subtype A) n` along the index map `U ↦ U.subgroupOf H`
(`H∩U`). It is a functor on `(OpenNormalSubgroup G)ᵒᵖ` sending `U` to
`Hⁿ(H/(H∩U), A^{H∩U})` with the inflation maps among the `H∩U` as transitions.
It is defined directly over `(OpenNormalSubgroup G)ᵒᵖ` (rather than as a literal
composite through `(OpenNormalSubgroup H)ᵒᵖ`) so that it does not depend on the
openness of `H∩U` in `H` — that cofinality analysis is the separate task
`profinite-cohom-1-3-2-1-1`; here we only need the modules and their inflation
transitions, which are indexed by open normal `U ⊴ G`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (the reindexed system `Hⁿ(H/(H∩U), A^{H∩U})`)
@[implicit_reducible]
noncomputable def reindexedResSystem (n : ℕ) :
    (OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat k where
  obj U := groupCohomology
    (Rep.quotientToInvariants (Rep.res H.subtype A) ((U.unop : Subgroup G).subgroupOf H)) n
  map {U V} f := inflationMap (A := Rep.res H.subtype A)
    (Subgroup.subgroupOf_mono H
      (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx)) n
  map_id _ := inflationMap_refl n
  map_comp _ _ := (inflationMap_comp _ _ n).symm

/-- The **restriction natural transformation** `finiteLayerSystem A n ⟶ reindexedResSystem A H n`
assembling the per-layer restrictions `layerRes A H U n` over the open normal
subgroups `U ⊴ G`. Naturality is the restriction analogue of `inflationMap_comp`
(the commuting square `restrictionQuotientMap_comp_infl`), proved by transitivity
of `groupCohomology.map` exactly as `layerRes_comp_canonicalInf`. Together with
the `H`-side colimit identification (`profinite-cohom-1-3-2-1-1`) this exhibits
`res^G_H` as the colimit of the `layerRes` (`profinite-cohom-1-3-2-1-3`). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (layerRes as a natural transformation)
@[implicit_reducible]
noncomputable def layerResNatTrans (n : ℕ) :
    finiteLayerSystem A n ⟶ reindexedResSystem A H n where
  app U := layerRes A H (U.unop : Subgroup G) n
  naturality {U V} f := by
    dsimp only [finiteLayerSystem, reindexedResSystem]
    simp only [inflationMap, layerRes, ← groupCohomology.map_comp]
    refine groupCohomology.map_congr (restrictionQuotientMap_comp_infl
      (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx)) ?_ n
    ext x
    rfl

/-- The component of `layerResNatTrans A H n` at `U` is the finite-layer restriction
`layerRes A H U n` (API lemma for consumers; avoids a defeq bridge). -/
theorem layerResNatTrans_app (n : ℕ) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    (layerResNatTrans A H n).app U = layerRes A H (U.unop : Subgroup G) n :=
  rfl

end Restriction

end ContinuousCohomology
