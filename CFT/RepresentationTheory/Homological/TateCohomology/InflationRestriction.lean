/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeOfGroup

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeCompat

public import CFT.RepresentationTheory.Homological.TateCohomology.DimensionShiftFunctor

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp

/-!
# Foundations: inflation–restriction / the five-term exact sequence

This module builds the inflation–restriction (Lyndon–Hochschild–Serre in low
degrees) exact sequence for a normal subgroup `H ⊴ G` and a `G`-module `A`:
```
0 → H¹(G/H, Aᴴ) --inf--> H¹(G, A) --res--> H¹(H, A)^{G/H}
    --tg--> H²(G/H, Aᴴ) --inf--> H²(G, A)
```
and, more generally, the degree-`n` analogue when `Hⁱ(H, A) = 0` for
`1 ≤ i ≤ n-1`.
-- blueprint.tex foundations:inf-res (Prop. 1.29)

## Status / decomposition

Per `skeleton.md` this node is `reuse(partial)`:

* The initial three-term stretch `0 → H¹(G/H, Aᴴ) → H¹(G, A) → H¹(H, A)`
  (injectivity of inflation and exactness at `H¹(G, A)`) **is** in Mathlib as
  `groupCohomology.H1InfRes`, `groupCohomology.H1InfRes_exact` and its `Mono`
  instance. Those Mathlib names are used directly here.
* The **transgression** map `tg` and the exactness at `H¹(H, A)^{G/H}` and at
  `H²(G/H, Aᴴ)` are genuinely `build`; they need the explicit section
  construction of the blueprint proof. The transgression map is defined in the
  follow-up task `foundations-15-1` and the full five-term exactness assembled in
  `foundations-15-2`.
* The **higher-degree analogue** (`n ≥ 1`, induction via dimension shifting) is
  the follow-up task `foundations-15-3`.

No placeholder is committed for the transgression map itself: a weak stand-in for
`tg` would pollute the exactness statements that consume it, so the real
definition is deferred to `foundations-15-1` rather than stubbed here.
-/

@[expose] public section

open CategoryTheory

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-! ## Low-degree inflation–restriction (reuse) -/

/-! ## `G/H`-invariance of the image of restriction (`foundations:conj` triviality)

The image of `res : Hⁿ(G, A) → Hⁿ(H, A)` lies in the `G/H`-invariants: for every
`σ : G`, the conjugation endomorphism `σ_* = conjEndo A H σ n` fixes `res x`.
Blueprint proof: `σ_*` on `Hⁿ(H, A)` commutes with `res^G_H`, and the ambient
conjugation on `Hⁿ(G, A)` is inner, hence the identity (`conj_top_eq_id`, the
`H = ⊤` clause of `foundations:conj`). Concretely we route `res^G_H` through the
top subgroup `⊤ ⊇ H`, so the commuting square becomes `conj_res` at `H := ⊤`.
-/

section ResInvariance

open groupCohomology CategoryTheory

variable (A : Rep k G) (H : Subgroup G) [H.Normal] (σ : G) (n : ℕ)

attribute [local implicit_reducible] LinearMap.ofClass MonoidHom.mk' Subgroup.subtype Representation.IntertwiningMap.comp Subgroup.inclusion Representation.IntertwiningMap.id in
omit [H.Normal] in
/-- Restriction `res^G_H` factors through the top subgroup: it is the map
`Hⁿ(G, A) → Hⁿ(⊤, A|_⊤)` followed by the internal restriction `⊤ ⊇ H`. This is
`groupCohomology.map_comp` for `H.subtype = ⊤.subtype ∘ (H ↪ ⊤)`. -/
theorem res_eq_top_comp :
    res A H n =
      groupCohomology.map (⊤ : Subgroup G).subtype
          (𝟙 (Rep.res (⊤ : Subgroup G).subtype A)) n ≫
        groupCohomology.map (A := Rep.res (⊤ : Subgroup G).subtype A)
          (B := Rep.res H.subtype A)
          (Subgroup.inclusion (le_top : H ≤ ⊤)) (𝟙 (Rep.res H.subtype A)) n := by
  rw [← groupCohomology.map_comp]
  rfl

/-- Transport of `res` along an equality of subgroups: for `K = K'` the internal
transport `eqToHom` reconciles `res A K` and `res A K'`. -/
theorem res_eqToHom_transport {K K' : Subgroup G} (h : K = K') :
    res A K n ≫
        eqToHom (show groupCohomology (Rep.res K.subtype A) n
          = groupCohomology (Rep.res K'.subtype A) n by rw [h])
      = res A K' n := by
  subst h; simp

/-- Transport of an internal restriction along an equality of the *outer*
subgroup: `eqToHom (K₁ = K₂) ≫ res^{K₂}_J = res^{K₁}_J` (both realised as
`groupCohomology.map` of the inclusion of `J`). -/
theorem eqToHom_comp_map_inclusion {J K₁ K₂ : Subgroup G} (hK : K₁ = K₂)
    (h₁ : J ≤ K₁) (h₂ : J ≤ K₂) :
    eqToHom (show groupCohomology (Rep.res K₁.subtype A) n
          = groupCohomology (Rep.res K₂.subtype A) n by rw [hK]) ≫
        groupCohomology.map (Subgroup.inclusion h₂) (𝟙 (Rep.res J.subtype A)) n
      = groupCohomology.map (Subgroup.inclusion h₁) (𝟙 (Rep.res J.subtype A)) n := by
  subst hK; simp

/-- **`G/H`-invariance of `res`, categorical form.** For a normal subgroup
`H ⊴ G` the conjugation endomorphism `σ_*` fixes the image of restriction:
`res^G_H ≫ σ_* = res^G_H`. Proof: `conj_res` at `H := ⊤` gives the commuting
square between `res` and conjugation, and conjugation on `Hⁿ(G, A)` (over `⊤`) is
the identity by `conj_top_eq_id` (inner triviality). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); foundations:conj (Prop. 1.18)
theorem res_comp_conjEndo :
    res A H n ≫ conjEndo A H σ n = res A H n := by
  -- `res^G_H ≫ σ_* = res^G_{σHσ⁻¹}` (before the `σHσ⁻¹ = H` transport).
  have key : res A H n ≫ conj A H σ n = res A (conjSubgroup H σ) n := by
    -- The `conj_res` square at outer subgroup `⊤`, inner subgroup `H`.
    have hsq := conj_res A (V := H) (H := ⊤) le_top σ n
    rw [conj_top_eq_id] at hsq
    -- Precompose the square with `map ⊤.subtype` and reduce to the transport
    -- identities `res_eq_top_comp` / `eqToHom_comp_map_inclusion`.
    have hpre := congrArg
      (fun t => groupCohomology.map (⊤ : Subgroup G).subtype
        (𝟙 (Rep.res (⊤ : Subgroup G).subtype A)) n ≫ t) hsq
    rw [eqToHom_comp_map_inclusion A n (hK := (conjSubgroup_eq_self ⊤ σ).symm) (h₁ := le_top),
      ← res_eq_top_comp A (conjSubgroup H σ) n, ← Category.assoc,
      ← res_eq_top_comp A H n] at hpre
    exact hpre.symm
  -- Add the `σHσ⁻¹ = H` transport.
  rw [conjEndo, ← Category.assoc, key, res_eqToHom_transport]
  exact conjSubgroup_eq_self H σ

/-- **The image of `res` lies in the `G/H`-invariants** (`foundations:conj`
triviality clause of Prop. 1.29): for every class `x : H¹(G, A)` the restricted
class `res^G_H x` is fixed by the `G/H`-action `σ_*`, i.e. it lies in
`(conjQuotientRepresentation A H 1).invariants`. Elementwise form of
`res_comp_conjEndo`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); foundations:conj (Prop. 1.18)
theorem res_mem_invariants (x : groupCohomology A 1) :
    (res A H 1).hom x ∈ (conjQuotientRepresentation A H 1).invariants := by
  rw [Representation.mem_invariants]
  intro g
  induction g using QuotientGroup.induction_on with
  | H σ =>
    rw [conjQuotientRepresentation_mk]
    have h := congrArg
      (fun m : groupCohomology A 1 ⟶ groupCohomology (Rep.res H.subtype A) 1 => m.hom x)
      (res_comp_conjEndo A H σ 1)
    simpa using h

/-- **Corestriction of `res` to the `G/H`-invariants**
(`resToInvariants : H¹(G, A) →ₗ[k] H¹(H, A)^{G/H}`), the `k`-linear map obtained
from `res A H 1` by `res_mem_invariants`. This is the middle map `res` of the
five-term inflation–restriction sequence, now landing in its true target, the
`G/H`-invariants domain. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
@[implicit_reducible]
noncomputable def resToInvariants (A : Rep k G) (H : Subgroup G) [H.Normal] :
    groupCohomology A 1 →ₗ[k] (conjQuotientRepresentation A H 1).invariants where
  toFun x := ⟨(res A H 1).hom x, res_mem_invariants A H x⟩
  map_add' x y := by
    apply Subtype.ext
    simp
  map_smul' c x := by
    apply Subtype.ext
    simp

end ResInvariance

/-! ## Transgression, step 1: the extended cochain `y : G → A`

This section builds the *cochain-level* input to the transgression map of
`foundations:inf-res` (Prop. 1.29). Following the blueprint proof: choose a
set-theoretic section `s : G ⧸ H → G` of the projection with `s 1 = 1`, take an
`H`-`1`-cocycle `x` of the restricted representation `Rep.res H.subtype A`, and,
using the `G/H`-invariance of the class `[x]` (encoded here by the *defining
datum* `y₀ : G ⧸ H → A` satisfying the blueprint relation
`s_γ · x(s_γ⁻¹ τ s_γ) − x(τ) = τ·y₀(γ) − y₀(γ)`), extend `x` to a cochain
`y : G → A` by `y(σ) = y₀(γ) + s_γ · x(τ)` where `σ = s_γ τ`, `γ = σ H`,
`τ = s_γ⁻¹ σ ∈ H`.

The two twisted-homomorphism identities `y(σ τ) = y σ + σ · x τ` and
`y(τ σ) = x τ + τ · y σ` (for `τ ∈ H`) and `y|_H = x` are the "direct
computation from the defining relation" of the blueprint; the passage to `∂y`
and to `G/H`-cochains is step 2 (`foundations-15-1-2`).
-- blueprint.tex foundations:inf-res (Prop. 1.29) — transgression, cochain level
-/

section Transgression

open groupCohomology QuotientGroup

variable {A : Rep k G} {H : Subgroup G} [hHN : H.Normal]
  (s : G ⧸ H → G) (hs : ∀ γ, mk' H (s γ) = γ)

/-- Auxiliary: `A.ρ (a * b) v = A.ρ a (A.ρ b v)`. -/
private theorem rho_apply_mul (a b : G) (v : A.V) :
    A.ρ (a * b) v = A.ρ a (A.ρ b v) := by
  rw [map_mul]; rfl

include hs in
/-- The `H`-part `τ = s_γ⁻¹ σ` of `σ = s_γ τ` lies in `H`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem secTau_mem (σ : G) : (s (mk' H σ))⁻¹ * σ ∈ H := by
  rw [← QuotientGroup.eq_one_iff]
  simp only [← QuotientGroup.mk'_apply, map_mul, map_inv, hs]
  rw [inv_mul_cancel]

include hs in
/-- The `H`-valued "section remainder" `τ = s_γ⁻¹ σ` of `σ`, where `γ = σ H`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
@[implicit_reducible]
noncomputable def secTau (σ : G) : H := ⟨(s (mk' H σ))⁻¹ * σ, secTau_mem s hs σ⟩

@[simp] theorem secTau_coe (σ : G) : (secTau s hs σ : G) = (s (mk' H σ))⁻¹ * σ := rfl

/-- `s_γ · (s_γ⁻¹ σ) = σ`, i.e. the section splits `σ`. -/
theorem sec_mul_secTau (σ : G) : s (mk' H σ) * (secTau s hs σ : G) = σ := by
  simp [mul_inv_cancel_left]

/-- The conjugate `s_γ⁻¹ τ s_γ ∈ H` (uses normality of `H`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
@[implicit_reducible]
noncomputable def conjH (σ : G) (τ : H) : H :=
  ⟨(s (mk' H σ))⁻¹ * (τ : G) * s (mk' H σ), hHN.conj_mem' (τ : G) τ.2 _⟩

@[simp] theorem conjH_coe (σ : G) (τ : H) :
    (conjH s σ τ : G) = (s (mk' H σ))⁻¹ * (τ : G) * s (mk' H σ) := rfl

/-! ### The conjugation cocycle and the `G/H`-action in degree 1

To obtain the datum `y₀` from `G/H`-invariance of the class `[x]` we need the
explicit description of the conjugation endomorphism `σ_*` on `H¹(H, A)` at the
level of `1`-cocycles: `σ_*` sends the class of a cocycle `x` to the class of the
conjugation cocycle `τ ↦ σ · x(σ⁻¹ τ σ)`. -/

/-- The conjugate element `σ⁻¹ τ σ ∈ H` (uses normality of `H`); the
`σ`-parametrised analogue of `conjH` with an arbitrary group element `σ` in place
of the section value `s_{σH}`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) / foundations:conj (Prop. 1.18)
@[implicit_reducible]
noncomputable def conjElem (σ : G) (τ : H) : H :=
  ⟨σ⁻¹ * (τ : G) * σ, hHN.conj_mem' (τ : G) τ.2 σ⟩

@[simp] theorem conjElem_coe (σ : G) (τ : H) :
    (conjElem σ τ : G) = σ⁻¹ * (τ : G) * σ := rfl

/-- Conjugation by `σ` is a monoid homomorphism on `H`. -/
theorem conjElem_mul (σ : G) (a b : H) :
    conjElem σ (a * b) = conjElem σ a * conjElem σ b := by
  apply Subtype.ext
  simp only [conjElem_coe, Subgroup.coe_mul]
  group

/-- `conjH s σ τ` is `conjElem` at the section value `s_{σH}`. -/
theorem conjH_eq_conjElem (σ : G) (τ : H) :
    conjH s σ τ = conjElem (s (mk' H σ)) τ := rfl

variable (x : cocycles₁ (Rep.res H.subtype A)) (y₀ : G ⧸ H → A.V)

/-- The underlying function of the conjugation cocycle `σ_* x`,
`τ ↦ σ · x(σ⁻¹ τ σ)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — conjugation cocycle σ_*x
@[implicit_reducible]
noncomputable def conjCocycleFun (σ : G) (x : cocycles₁ (Rep.res H.subtype A)) :
    H → A.V :=
  fun τ => A.ρ σ (x (conjElem σ τ))

theorem conjCocycleFun_apply (σ : G) (x : cocycles₁ (Rep.res H.subtype A)) (τ : H) :
    conjCocycleFun σ x τ = A.ρ σ (x (conjElem σ τ)) := rfl

/-- The conjugation cochain is a `1`-cocycle (direct computation from the cocycle
identity of `x` and normality). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem conjCocycleFun_mem (σ : G) (x : cocycles₁ (Rep.res H.subtype A)) :
    conjCocycleFun σ x ∈ cocycles₁ (Rep.res H.subtype A) := by
  rw [mem_cocycles₁_iff]
  intro a b
  have hx : x (conjElem σ a * conjElem σ b)
      = A.ρ (conjElem σ a : G) (x (conjElem σ b)) + x (conjElem σ a) := by
    have h := (mem_cocycles₁_iff x).1 x.2 (conjElem σ a) (conjElem σ b)
    simpa [Rep.coe_res_obj_ρ'] using h
  have key : A.ρ σ (A.ρ (conjElem σ a : G) (x (conjElem σ b)))
      = A.ρ (a : G) (A.ρ σ (x (conjElem σ b))) := by
    rw [← rho_apply_mul, ← rho_apply_mul, conjElem_coe]
    congr 1
    group
  simp only [conjCocycleFun, conjElem_mul, hx, map_add, key]
  rfl

/-- The conjugation cocycle `σ_* x : Z¹(H, A)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
@[implicit_reducible]
noncomputable def conjCocycle (σ : G) (x : cocycles₁ (Rep.res H.subtype A)) :
    cocycles₁ (Rep.res H.subtype A) :=
  ⟨conjCocycleFun σ x, conjCocycleFun_mem σ x⟩

@[simp] theorem conjCocycle_apply (σ : G) (x : cocycles₁ (Rep.res H.subtype A)) (τ : H) :
    (conjCocycle σ x : H → A.V) τ = A.ρ σ (x (conjElem σ τ)) := rfl

/-- `1_* x = x`: the conjugation cocycle at the identity is `x` itself. -/
theorem conjCocycle_one (x : cocycles₁ (Rep.res H.subtype A)) :
    conjCocycle 1 x = x := by
  apply Subtype.ext
  funext τ
  have : conjElem 1 τ = τ := by apply Subtype.ext; simp [conjElem_coe]
  simp [conjCocycle, conjCocycleFun, this]

open groupCohomology in
/-- Transport of a degree-`1` cohomology class along an equality of subgroups
`K = H`: the `eqToHom` (from `groupCohomology (A|_K) 1 = groupCohomology (A|_H) 1`)
sends
the class of a cocycle `w` over `K` to the class of any cocycle `v` over `H` that
agrees with `w` pointwise (under the coercions `K → G ← H`). -/
-- blueprint.tex foundations:conj (Prop. 1.18) — subgroup transport of a degree-1 class
private theorem H1π_eqToHom_transport {K : Subgroup G} (hK : K = H)
    (w : cocycles₁ (Rep.res K.subtype A)) (v : cocycles₁ (Rep.res H.subtype A))
    (hwv : ∀ τ : K, (w : K → A.V) τ = (v : H → A.V) ⟨(τ : G), hK ▸ τ.2⟩) :
    (eqToHom (show groupCohomology (Rep.res K.subtype A) 1
        = groupCohomology (Rep.res H.subtype A) 1 by rw [hK])).hom
        (H1π (Rep.res K.subtype A) w)
      = H1π (Rep.res H.subtype A) v := by
  subst hK
  simp only [eqToHom_refl, ModuleCat.id_apply]
  congr 1
  apply Subtype.ext
  funext τ
  exact hwv τ

open groupCohomology in
/-- **Bridge lemma.** The conjugation endomorphism `σ_*` on `H¹(H, A)` sends the
class `[x]` of a `1`-cocycle to the class `[σ_* x]` of the conjugation cocycle.
This is the degree-`1` explicit description of `conjEndo` (`foundations:conj`),
used to translate `G/H`-invariance of `[x]` into the transgression datum `y₀`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) / foundations:conj (Prop. 1.18)
theorem conjEndo_one_H1π (σ : G) (x : cocycles₁ (Rep.res H.subtype A)) :
    (TateCohomology.conjEndo A H σ 1).hom (H1π (Rep.res H.subtype A) x)
      = H1π (Rep.res H.subtype A) (conjCocycle σ x) := by
  rw [TateCohomology.conjEndo, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [show TateCohomology.conj A H σ 1
      = groupCohomology.map (conjHom H σ) (conjCoeff A H σ) 1 from rfl,
    groupCohomology.H1π_comp_map_apply]
  refine H1π_eqToHom_transport (conjSubgroup_eq_self H σ) _ _ ?_
  intro τ'
  rw [coe_mapCocycles₁]
  change (conjCoeff A H σ).hom (x (conjHom H σ τ')) = _
  rw [show (conjCoeff A H σ).hom (x (conjHom H σ τ'))
        = A.ρ σ (x (conjHom H σ τ')) from rfl]
  rw [conjCocycle_apply]
  congr 2

include hs in
/-- The extended cochain `y : G → A`,
`y(σ) = y₀(σ H) + s_{σ H} · x(s_{σ H}⁻¹ σ)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — extended cochain y
@[implicit_reducible]
noncomputable def extendedCochain : G → A.V :=
  fun σ => y₀ (mk' H σ) + A.ρ (s (mk' H σ)) (x (secTau s hs σ))

theorem extendedCochain_apply (σ : G) :
    extendedCochain s hs x y₀ σ =
      y₀ (mk' H σ) + A.ρ (s (mk' H σ)) (x (secTau s hs σ)) := rfl

omit hHN in
/-- The restricted-cocycle identity, phrased via the coercion `H → G`:
`x (a * b) = A.ρ a (x b) + x a`. -/
private theorem x_mul (a b : H) :
    x (a * b) = A.ρ (a : G) (x b) + x a := by
  have := (mem_cocycles₁_iff x).1 x.2 a b
  simpa [Rep.coe_res_obj_ρ'] using this

variable (hs1 : s 1 = 1) (hy₀ : y₀ 1 = 0)

include hs hs1 hy₀ in
/-- `y|_H = x`: the extended cochain restricts to `x` on `H`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — y restricts to x on H
theorem extendedCochain_coe_mem (τ : H) :
    extendedCochain s hs x y₀ (τ : G) = x τ := by
  have hq : mk' H (τ : G) = 1 := (QuotientGroup.eq_one_iff _).2 τ.2
  have hτ : secTau s hs (τ : G) = τ := by
    apply Subtype.ext
    simp [secTau_coe, hq, hs1]
  simp [extendedCochain_apply, hq, hy₀, hs1, hτ]

/-- Twisted-homomorphism identity, right `H`-translation:
`y(σ τ) = y σ + σ · x τ` for `τ ∈ H`. This is a direct cocycle computation and
does not use the defining datum `y₀`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — y(στ) = yσ + σ·xτ
theorem extendedCochain_mul_mem (σ : G) (τ : H) :
    extendedCochain s hs x y₀ (σ * (τ : G)) =
      extendedCochain s hs x y₀ σ + A.ρ σ (x τ) := by
  have h1 : mk' H (τ : G) = 1 := (QuotientGroup.eq_one_iff _).2 τ.2
  have hq : mk' H (σ * (τ : G)) = mk' H σ := by
    rw [map_mul, h1, mul_one]
  -- the section remainder factors as `secTau σ * τ`
  have hτ : secTau s hs (σ * (τ : G)) = secTau s hs σ * τ := by
    apply Subtype.ext
    simp only [secTau_coe, hq, Subgroup.coe_mul]
    group
  rw [extendedCochain_apply, extendedCochain_apply, hq, hτ, x_mul,
    map_add, ← rho_apply_mul]
  -- `s_γ * (s_γ⁻¹ σ) = σ`
  rw [secTau_coe, mul_inv_cancel_left]
  abel

/-- The defining relation of the datum `y₀` (blueprint):
`s_γ · x(s_γ⁻¹ τ s_γ) − x τ = τ · y₀ γ − y₀ γ` for all `τ ∈ H`. -/
@[implicit_reducible]
def DefiningRelation : Prop :=
  ∀ (σ : G) (τ : H),
    A.ρ (s (mk' H σ)) (x (conjH s σ τ)) - x τ = A.ρ (τ : G) (y₀ (mk' H σ)) - y₀ (mk' H σ)

/-- Twisted-homomorphism identity, left `H`-translation:
`y(τ σ) = x τ + τ · y σ` for `τ ∈ H`. This uses the defining relation. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — y(τσ) = xτ + τ·yσ
theorem extendedCochain_mem_mul (hrel : DefiningRelation s x y₀)
    (τ : H) (σ : G) :
    extendedCochain s hs x y₀ ((τ : G) * σ) =
      x τ + A.ρ (τ : G) (extendedCochain s hs x y₀ σ) := by
  have h1 : mk' H (τ : G) = 1 := (QuotientGroup.eq_one_iff _).2 τ.2
  have hq : mk' H ((τ : G) * σ) = mk' H σ := by
    rw [map_mul, h1, one_mul]
  -- the section remainder factors as `conjH σ τ * secTau σ`
  have hτ : secTau s hs ((τ : G) * σ) = conjH s σ τ * secTau s hs σ := by
    apply Subtype.ext
    simp only [secTau_coe, hq, Subgroup.coe_mul, conjH_coe]
    group
  rw [extendedCochain_apply, hq, hτ, x_mul, map_add, ← rho_apply_mul, conjH_coe]
  -- `s_γ * (s_γ⁻¹ τ s_γ) = τ s_γ`
  have hcancel : s (mk' H σ) * ((s (mk' H σ))⁻¹ * (τ : G) * s (mk' H σ)) =
      (τ : G) * s (mk' H σ) := by group
  rw [hcancel, rho_apply_mul]
  -- introduce the defining relation `A.ρ s_γ (x (conjH σ τ)) = x τ + τ·y₀γ − y₀γ`
  have hr := hrel σ τ
  rw [sub_eq_iff_eq_add] at hr
  rw [extendedCochain_apply, map_add, hr]
  abel

/-! ### Transgression, step 2: `∂y` descends to a `G/H`-2-cocycle on `Aᴴ`

With the extended cochain `y` in hand, its inhomogeneous 2-coboundary
`(∂y)(σ₁,σ₂) = σ₁·y(σ₂) − y(σ₁σ₂) + y(σ₁)` (Mathlib's `d₁₂`) is:

* valued in `Aᴴ` (`partialCoboundary_mem_invariants`), and
* dependent only on the cosets `σ₁H`, `σ₂H` (`partialCoboundary_coset_indep`),

so it is the inflation of a genuine `G/H`-2-cocycle `c` valued in `Aᴴ`
(`quotientCocycle`, `quotientCocycle_inflation`, `quotientCocycle_mem`). The raw
cochain-level transgression `[x] ↦ [c]` is `rawTransgression`.
Well-definedness (section/representative independence) is step 3
(`foundations-15-1-3`).
-- blueprint.tex foundations:inf-res (Prop. 1.29) — ∂y descends to G/H
-/

/-- The inhomogeneous 2-coboundary `∂y` of the extended cochain `y`:
`(∂y)(σ₁,σ₂) = σ₁·y(σ₂) − y(σ₁σ₂) + y(σ₁)`. This is Mathlib's `d₁₂` applied to
`y`, hence automatically a 2-cocycle of `A`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — ∂y
@[implicit_reducible]
noncomputable def partialCoboundary : G × G → A.V :=
  (d₁₂ A).hom (extendedCochain s hs x y₀)

theorem partialCoboundary_apply (σ₁ σ₂ : G) :
    partialCoboundary s hs x y₀ (σ₁, σ₂) =
      A.ρ σ₁ (extendedCochain s hs x y₀ σ₂)
        - extendedCochain s hs x y₀ (σ₁ * σ₂) + extendedCochain s hs x y₀ σ₁ := rfl

include hs in
/-- `∂y(σ₁,σ₂) ∈ Aᴴ`: the value of the 2-coboundary is `H`-invariant. This is the
"∂y lies in `A^H`" part of the blueprint proof, forced by the twisted-homomorphism
identities of step 1. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — ∂y valued in Aᴴ
theorem partialCoboundary_mem_invariants (hrel : DefiningRelation s x y₀)
    (σ₁ σ₂ : G) :
    partialCoboundary s hs x y₀ (σ₁, σ₂)
      ∈ Representation.invariants (A.ρ.comp H.subtype) := by
  -- It suffices to show `A.ρ τ (∂y(σ₁,σ₂)) = ∂y(σ₁,σ₂)` for every `τ ∈ H`.
  rw [Representation.mem_invariants]
  intro τ
  have hcomp : (A.ρ.comp H.subtype) τ = A.ρ (τ : G) := rfl
  rw [hcomp]
  -- The two `H`-conjugates supplied by normality: `τ' = σ₁⁻¹ τ σ₁`,
  -- `τ'' = σ₂⁻¹ τ' σ₂`, so that `τ σ₁ = σ₁ τ'` and `τ' σ₂ = σ₂ τ''`.
  let τ' : H := ⟨σ₁⁻¹ * (τ : G) * σ₁, hHN.conj_mem' (τ : G) τ.2 σ₁⟩
  let τ'' : H := ⟨σ₂⁻¹ * (τ' : G) * σ₂, hHN.conj_mem' (τ' : G) τ'.2 σ₂⟩
  have cτ' : (τ' : G) = σ₁⁻¹ * (τ : G) * σ₁ := rfl
  have cτ'' : (τ'' : G) = σ₂⁻¹ * (τ' : G) * σ₂ := rfl
  have h1 : (τ : G) * σ₁ = σ₁ * (τ' : G) := by rw [cτ']; group
  have h2 : (τ : G) * (σ₁ * σ₂) = (σ₁ * σ₂) * (τ'' : G) := by rw [cτ'', cτ']; group
  have h3 : (τ' : G) * σ₂ = σ₂ * (τ'' : G) := by rw [cτ'', cτ']; group
  -- `A.ρ τ (y σ₁) = y σ₁ + σ₁·x τ' − x τ`  (identity (L), then (R) via `τ σ₁ = σ₁ τ'`).
  have eA : A.ρ (τ : G) (extendedCochain s hs x y₀ σ₁) =
      extendedCochain s hs x y₀ σ₁ + A.ρ σ₁ (x τ') - x τ := by
    have L1 := extendedCochain_mem_mul s hs x y₀ hrel τ σ₁
    rw [h1, extendedCochain_mul_mem s hs x y₀ σ₁ τ'] at L1
    rw [L1]; abel
  -- `A.ρ τ (y (σ₁σ₂)) = y (σ₁σ₂) + (σ₁σ₂)·x τ'' − x τ`.
  have eB : A.ρ (τ : G) (extendedCochain s hs x y₀ (σ₁ * σ₂)) =
      extendedCochain s hs x y₀ (σ₁ * σ₂) + A.ρ (σ₁ * σ₂) (x τ'') - x τ := by
    have L2 := extendedCochain_mem_mul s hs x y₀ hrel τ (σ₁ * σ₂)
    rw [h2, extendedCochain_mul_mem s hs x y₀ (σ₁ * σ₂) τ''] at L2
    rw [L2]; abel
  -- `A.ρ τ (σ₁·y σ₂) = σ₁·(τ'·y σ₂)`.
  have eC : A.ρ (τ : G) (A.ρ σ₁ (extendedCochain s hs x y₀ σ₂)) =
      A.ρ σ₁ (A.ρ (τ' : G) (extendedCochain s hs x y₀ σ₂)) := by
    rw [← rho_apply_mul, h1, rho_apply_mul]
  -- The key `H`-cocycle identity `x τ' + τ'·y σ₂ = y σ₂ + σ₂·x τ''`
  -- (identity (L) for `τ' σ₂` = identity (R) for `σ₂ τ''`).
  have hB : x τ' + A.ρ (τ' : G) (extendedCochain s hs x y₀ σ₂) =
      extendedCochain s hs x y₀ σ₂ + A.ρ σ₂ (x τ'') := by
    have Lb := extendedCochain_mem_mul s hs x y₀ hrel τ' σ₂
    rw [h3, extendedCochain_mul_mem s hs x y₀ σ₂ τ''] at Lb
    exact Lb.symm
  -- `σ₁·(τ'·y σ₂) = σ₁·y σ₂ + (σ₁σ₂)·x τ'' − σ₁·x τ'`.
  have eD : A.ρ σ₁ (A.ρ (τ' : G) (extendedCochain s hs x y₀ σ₂)) =
      A.ρ σ₁ (extendedCochain s hs x y₀ σ₂) + A.ρ (σ₁ * σ₂) (x τ'')
        - A.ρ σ₁ (x τ') := by
    have key : A.ρ (τ' : G) (extendedCochain s hs x y₀ σ₂) =
        extendedCochain s hs x y₀ σ₂ + A.ρ σ₂ (x τ'') - x τ' := by
      rw [eq_sub_iff_add_eq, add_comm (A.ρ (τ' : G) (extendedCochain s hs x y₀ σ₂)) (x τ')]
      exact hB
    rw [key, map_sub, map_add, ← rho_apply_mul]
  -- Assemble: `A.ρ τ (∂y) = ∂y`.
  rw [partialCoboundary_apply, map_add, map_sub, eC, eB, eA, eD]
  abel

include hs in
/-- `∂y(σ₁,σ₂)` depends only on the cosets `σ₁H, σ₂H`: right translation of each
argument by an element of `H` leaves the value unchanged. This is the "depends
only on the cosets" part of the blueprint proof. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — ∂y depends only on cosets
theorem partialCoboundary_coset_indep (hrel : DefiningRelation s x y₀)
    (σ₁ σ₂ : G) (h₁ h₂ : H) :
    partialCoboundary s hs x y₀ (σ₁ * (h₁ : G), σ₂ * (h₂ : G)) =
      partialCoboundary s hs x y₀ (σ₁, σ₂) := by
  -- the conjugate `h₁' = σ₂⁻¹ h₁ σ₂ ∈ H` (uses normality), so `h₁ σ₂ = σ₂ h₁'`
  let h₁' : H := ⟨(σ₂ : G)⁻¹ * (h₁ : G) * σ₂, hHN.conj_mem' (h₁ : G) h₁.2 σ₂⟩
  have hconj : (h₁ : G) * σ₂ = σ₂ * (h₁' : G) := by
    change (h₁ : G) * σ₂ = σ₂ * ((σ₂ : G)⁻¹ * (h₁ : G) * σ₂); group
  -- KEY identity, combining the right- and left-translation twisted-hom identities:
  -- `x h₁ + h₁·y σ₂ = y σ₂ + σ₂·x h₁'`.
  have key : (x h₁ : A.V) + A.ρ (h₁ : G) (extendedCochain s hs x y₀ σ₂)
      = extendedCochain s hs x y₀ σ₂ + A.ρ σ₂ (x h₁') := by
    have e1 := extendedCochain_mem_mul s hs x y₀ hrel h₁ σ₂
    rw [hconj, extendedCochain_mul_mem s hs x y₀ σ₂ h₁'] at e1
    exact e1.symm
  -- push `key` through `A.ρ σ₁` and rearrange for a targeted rewrite below
  have key' := congrArg (fun v => A.ρ σ₁ v) key
  simp only [map_add] at key'
  have key'' : A.ρ σ₁ (A.ρ (h₁ : G) (extendedCochain s hs x y₀ σ₂))
      = A.ρ σ₁ (extendedCochain s hs x y₀ σ₂)
        + A.ρ σ₁ (A.ρ σ₂ (x h₁'))
        - A.ρ σ₁ (x h₁) := by
    rw [eq_sub_iff_add_eq, add_comm]; exact key'
  -- `σ₁ h₁ σ₂ = σ₁ σ₂ h₁'`, so `y(σ₁ h₁ σ₂) = y(σ₁σ₂) + (σ₁σ₂)·x h₁'`
  have hy3 : extendedCochain s hs x y₀ (σ₁ * (h₁ : G) * σ₂)
      = extendedCochain s hs x y₀ (σ₁ * σ₂)
        + A.ρ (σ₁ * σ₂) (x h₁') := by
    have hg2 : σ₁ * (h₁ : G) * σ₂ = (σ₁ * σ₂) * (h₁' : G) := by
      change σ₁ * (h₁ : G) * σ₂ = (σ₁ * σ₂) * ((σ₂ : G)⁻¹ * (h₁ : G) * σ₂); group
    rw [hg2, extendedCochain_mul_mem s hs x y₀ (σ₁ * σ₂) h₁']
  -- regroup the innermost product so the right-translation identity applies
  have hg : σ₁ * (h₁ : G) * (σ₂ * (h₂ : G)) = σ₁ * (h₁ : G) * σ₂ * (h₂ : G) := by group
  rw [partialCoboundary_apply, partialCoboundary_apply,
    extendedCochain_mul_mem s hs x y₀ σ₂ h₂,
    extendedCochain_mul_mem s hs x y₀ σ₁ h₁,
    hg, extendedCochain_mul_mem s hs x y₀ (σ₁ * (h₁ : G) * σ₂) h₂, hy3]
  simp only [map_add, rho_apply_mul]
  rw [key'']
  abel

include hs in
/-- The genuine `G/H`-2-cochain `c` valued in `Aᴴ` of which `∂y` is the inflation,
built from the section: `c(γ₁,γ₂) = ∂y(s γ₁, s γ₂)`, `H`-invariance packaging it
into `A.quotientToInvariants H`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — the G/H-2-cocycle c
@[implicit_reducible]
noncomputable def quotientCocycle (hrel : DefiningRelation s x y₀) :
    (G ⧸ H) × (G ⧸ H) → (A.quotientToInvariants H).V :=
  fun p => ⟨partialCoboundary s hs x y₀ (s p.1, s p.2),
    partialCoboundary_mem_invariants s hs x y₀ hrel _ _⟩

include hs in
/-- `∂y` is the inflation of `c`: evaluating `c` on the cosets `σ₁H, σ₂H` and
injecting `Aᴴ ↪ A` recovers `∂y(σ₁,σ₂)`. This is the "is inflated from a
2-cocycle of `G/H`" statement; it follows from coset-independence. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — inflation of c = ∂y
theorem quotientCocycle_inflation (hrel : DefiningRelation s x y₀) (σ₁ σ₂ : G) :
    ((quotientCocycle s hs x y₀ hrel (mk' H σ₁, mk' H σ₂) : (A.quotientToInvariants H).V) : A.V)
      = partialCoboundary s hs x y₀ (σ₁, σ₂) := by
  -- `s (σᵢ H) = σᵢ · (σᵢ⁻¹ s (σᵢ H))` with the second factor in `H`, so
  -- coset-independence removes the section.
  have hmem : ∀ σ : G, σ⁻¹ * s (mk' H σ) ∈ H := by
    intro σ
    rw [← QuotientGroup.eq_one_iff]
    simp only [← QuotientGroup.mk'_apply, map_mul, map_inv, hs]
    rw [inv_mul_cancel]
  have hsplit : ∀ σ : G, s (mk' H σ) = σ * (⟨σ⁻¹ * s (mk' H σ), hmem σ⟩ : H) := by
    intro σ; simp [mul_inv_cancel_left]
  change partialCoboundary s hs x y₀ (s (mk' H σ₁), s (mk' H σ₂)) = _
  rw [hsplit σ₁, hsplit σ₂, partialCoboundary_coset_indep s hs x y₀ hrel]

include hs in
/-- `c` is a genuine `G/H`-2-cocycle valued in `Aᴴ`. Since `∂y` is a 2-coboundary
(hence 2-cocycle) of `A` and is the inflation of `c` along the injective inflation
of cochains, `c` inherits the cocycle identity. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — c ∈ Z²(G/H, Aᴴ)
theorem quotientCocycle_mem (hrel : DefiningRelation s x y₀) :
    quotientCocycle s hs x y₀ hrel ∈ cocycles₂ (A.quotientToInvariants H) := by
  -- `∂y = d₁₂ y` is automatically a 2-cocycle of `A`.
  have hmem : partialCoboundary s hs x y₀ ∈ cocycles₂ A :=
    d₁₂_apply_mem_cocycles₂ (extendedCochain s hs x y₀)
  -- On invariants, `(A.quotientToInvariants H).ρ (mk' H σ)` acts as `A.ρ σ`.
  have hval : ∀ (σ : G) (w : (A.quotientToInvariants H).V),
      ((A.ρ.quotientToInvariants H) (mk' H σ) w).val = A.ρ σ (w : A.V) := fun _ _ => rfl
  rw [mem_cocycles₂_iff]
  intro γ₁ γ₂ γ₃
  induction γ₁ using QuotientGroup.induction_on with | _ σ₁
  induction γ₂ using QuotientGroup.induction_on with | _ σ₂
  induction γ₃ using QuotientGroup.induction_on with | _ σ₃
  -- Transport the `A`-cocycle identity for `∂y` (on section representatives).
  have hc := (mem_cocycles₂_iff (partialCoboundary s hs x y₀)).1 hmem σ₁ σ₂ σ₃
  -- Reduce to the underlying `A.V` and align cosets/section via inflation.
  apply Subtype.ext
  have hmul : ∀ a b : G, mk' H a * mk' H b = mk' H (a * b) := fun a b => (map_mul _ _ _).symm
  simp only [Submodule.coe_add, ← QuotientGroup.mk'_apply, hmul, hval,
    quotientCocycle_inflation s hs x y₀ hrel]
  exact hc

include hs in
/-- The raw cochain-level transgression `[x] ↦ [c] ∈ H²(G/H, Aᴴ)`, packaging the
`G/H`-2-cocycle `c` into its cohomology class. Well-definedness (independence of
the section `s` and of the datum) is step 3 (`foundations-15-1-3`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — raw transgression [x] ↦ [c]
@[implicit_reducible]
noncomputable def rawTransgression (hrel : DefiningRelation s x y₀) :
    H2 (A.quotientToInvariants H) :=
  H2π (A.quotientToInvariants H)
    ⟨quotientCocycle s hs x y₀ hrel, quotientCocycle_mem s hs x y₀ hrel⟩

include hs in
/-- **Easy half of exactness at `H²(G/H, Aᴴ)`.** Inflation kills any raw
transgression class: the `G/H`-cocycle `c` inflates to `∂y = d₁₂ y`, a
2-coboundary of `A`, so `inf₂ [c] = [∂y] = 0` in `H²(G, A)`. This is the
inclusion `im(tg) ⊆ ker(inf₂)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — inf₂ ∘ tg = 0
theorem inf_rawTransgression_eq_zero (hrel : DefiningRelation s x y₀) :
    (inf A H 2).hom (rawTransgression s hs x y₀ hrel) = 0 := by
  rw [rawTransgression, inf]
  rw [groupCohomology.H2π_comp_map_apply]
  rw [H2π_eq_zero_iff]
  -- the inflated cocycle `cochainsMap₂ f φ c` is the 2-coboundary `∂y = d₁₂ y`
  refine ⟨extendedCochain s hs x y₀, ?_⟩
  funext p
  obtain ⟨σ₁, σ₂⟩ := p
  rw [groupCohomology.coe_mapCocycles₂]
  -- both sides equal `∂y(σ₁, σ₂) = partialCoboundary (σ₁, σ₂)`
  change partialCoboundary s hs x y₀ (σ₁, σ₂)
      = ((quotientCocycle s hs x y₀ hrel (mk' H σ₁, mk' H σ₂) :
          (A.quotientToInvariants H).V) : A.V)
  rw [quotientCocycle_inflation s hs x y₀ hrel]

open groupCohomology Classical in
include hs hs1 in
/-- **Existence of the transgression datum.** For a `G/H`-invariant class
`ξ ∈ H¹(H, A)^{G/H}` there is a cocycle representative `x` of `ξ` and a cochain
`y₀ : G/H → A` with `y₀ 1 = 0` satisfying the defining relation
`s_γ·x(s_γ⁻¹ τ s_γ) − xτ = τ·y₀γ − y₀γ`. The datum `y₀γ` is a coboundary
witness supplied, for each `γ = ⟦σ⟧`, by the `G/H`-invariance of `[x]` (via the
conjugation action `σ_*`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — y₀ from G/H-invariance
theorem exists_transgression_datum
    (ξ : (conjQuotientRepresentation A H 1).invariants) :
    ∃ (x : cocycles₁ (Rep.res H.subtype A)) (y₀ : G ⧸ H → A.V),
      H1π (Rep.res H.subtype A) x = ξ.val ∧ y₀ 1 = 0 ∧ DefiningRelation s x y₀ := by
  -- a cocycle representative of the invariant class (`H1π` is epi, hence onto)
  obtain ⟨x, hx⟩ :=
    (ModuleCat.epi_iff_surjective (H1π (Rep.res H.subtype A))).1 inferInstance ξ.val
  -- for each coset `γ`, invariance of `[x]` under `γ_*` yields a coboundary witness
  have hcob : ∀ γ : G ⧸ H,
      ⇑(conjCocycle (s γ) x) - ⇑x ∈ coboundaries₁ (Rep.res H.subtype A) := by
    intro γ
    rw [← H1π_eq_iff]
    have hg : (↑(s γ) : G ⧸ H) = γ := by rw [← mk'_apply]; exact hs γ
    have hinv := (Representation.mem_invariants _ _).1 ξ.2 γ
    rw [← hg, conjQuotientRepresentation_mk, ← hx, conjEndo_one_H1π (s γ) x] at hinv
    exact hinv
  -- choose, for each `γ`, a coboundary witness `a γ`
  choose a ha using fun γ : G ⧸ H => (hcob γ)
  refine ⟨x, fun γ => if γ = 1 then 0 else a γ, hx, by simp, ?_⟩
  intro σ τ
  rw [conjH_eq_conjElem]
  set γ := mk' H σ with hγ
  simp only []
  by_cases hγ1 : γ = 1
  · -- `γ = 1`: the section value is `1` and both sides vanish
    rw [hγ1, hs1]
    have hce : conjElem (1 : G) τ = τ := by apply Subtype.ext; simp [conjElem_coe]
    rw [hce]
    simp
  · -- `γ ≠ 1`: read off the coboundary witness `a γ`
    have hy : (if γ = 1 then (0 : A.V) else a γ) = a γ := ite_eq_right hγ1
    rw [hy]
    have hτ := congrFun (ha γ) τ
    simp only [d₀₁_hom_apply, Pi.sub_apply, conjCocycle_apply] at hτ
    exact hτ.symm

include hs in
/-- Datum independence: for two transgression data sharing the SAME cocycle `x`,
the raw transgression class agrees. A different section `s'` (and different `y₀'`)
changes the extended cochain `y` by a cochain inflated from `G/H`, hence changes
`∂y` by a `G/H`-2-coboundary, so `[c]` is unchanged. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — [c] independent of section/datum
theorem rawTransgression_datum_indep
    (s' : G ⧸ H → G) (hs' : ∀ γ, mk' H (s' γ) = γ)
    (y₀' : G ⧸ H → A.V)
    (hrel : DefiningRelation s x y₀) (hrel' : DefiningRelation s' x y₀') :
    rawTransgression s hs x y₀ hrel = rawTransgression s' hs' x y₀' hrel' := by
  -- Write `δ σ = y σ - y' σ` for the difference of the two extended cochains.
  -- `δ` is right-`H`-invariant and `Aᴴ`-valued, hence inflated from a `G/H`-1-cochain
  -- `z`; therefore `∂y - ∂y' = ∂δ` is the inflation of the `G/H`-2-coboundary `∂z`,
  -- so `[c]` is unchanged. Concretely we exhibit `z` witnessing that the two
  -- `quotientCocycle`s differ by an element of `coboundaries₂`.
  -- `δ` is constant on right `H`-cosets (right-translation identity; no `hrel` needed).
  have δcoset : ∀ (σ : G) (h : H),
      extendedCochain s hs x y₀ (σ * (h : G)) - extendedCochain s' hs' x y₀' (σ * (h : G))
        = extendedCochain s hs x y₀ σ - extendedCochain s' hs' x y₀' σ := by
    intro σ h
    rw [extendedCochain_mul_mem s hs x y₀ σ h,
      extendedCochain_mul_mem s' hs' x y₀' σ h]
    abel
  -- `δ σ ∈ Aᴴ`: combine the left- and right-translation identities.
  have δmem : ∀ σ : G,
      extendedCochain s hs x y₀ σ - extendedCochain s' hs' x y₀' σ
        ∈ Representation.invariants (A.ρ.comp H.subtype) := by
    intro σ
    rw [Representation.mem_invariants]
    intro τ
    have hcomp : (A.ρ.comp H.subtype) τ = A.ρ (τ : G) := rfl
    rw [hcomp]
    -- left-translation: `δ(τσ) = τ·δσ` (uses the defining relations).
    have hl : extendedCochain s hs x y₀ ((τ : G) * σ)
          - extendedCochain s' hs' x y₀' ((τ : G) * σ)
        = A.ρ (τ : G)
            (extendedCochain s hs x y₀ σ - extendedCochain s' hs' x y₀' σ) := by
      rw [extendedCochain_mem_mul s hs x y₀ hrel τ σ,
        extendedCochain_mem_mul s' hs' x y₀' hrel' τ σ, map_sub]
      abel
    -- right-translation: `δ(τσ) = δσ`, since `τσ = σ·(σ⁻¹τσ)` with `σ⁻¹τσ ∈ H`.
    have hconj : (τ : G) * σ
        = σ * ((⟨σ⁻¹ * (τ : G) * σ, hHN.conj_mem' (τ : G) τ.2 σ⟩ : H) : G) := by
      change (τ : G) * σ = σ * (σ⁻¹ * (τ : G) * σ); group
    have hr : extendedCochain s hs x y₀ ((τ : G) * σ)
          - extendedCochain s' hs' x y₀' ((τ : G) * σ)
        = extendedCochain s hs x y₀ σ - extendedCochain s' hs' x y₀' σ := by
      rw [hconj]; exact δcoset σ _
    rw [← hl, hr]
  -- `δ` descends along the section `s`: `δ (s (σH)) = δ σ`.
  have hsec : ∀ σ : G,
      extendedCochain s hs x y₀ (s (mk' H σ)) - extendedCochain s' hs' x y₀' (s (mk' H σ))
        = extendedCochain s hs x y₀ σ - extendedCochain s' hs' x y₀' σ := by
    intro σ
    have hmem : σ⁻¹ * s (mk' H σ) ∈ H := by
      rw [← QuotientGroup.eq_one_iff]
      simp only [← QuotientGroup.mk'_apply, map_mul, map_inv, hs]
      rw [inv_mul_cancel]
    have hsplit : s (mk' H σ) = σ * ((⟨σ⁻¹ * s (mk' H σ), hmem⟩ : H) : G) := by
      simp [mul_inv_cancel_left]
    rw [hsplit]; exact δcoset σ _
  -- Reduce to: the two `quotientCocycle`s differ by `∂z`, `z` inflated from `Aᴴ`.
  rw [rawTransgression, rawTransgression, H2π_eq_iff, coboundaries₂]
  have hval : ∀ (σ : G) (w : (A.quotientToInvariants H).V),
      ((A.ρ.quotientToInvariants H) (mk' H σ) w).val = A.ρ σ (w : A.V) := fun _ _ => rfl
  refine ⟨fun γ => ⟨extendedCochain s hs x y₀ (s γ) - extendedCochain s' hs' x y₀' (s γ),
      δmem (s γ)⟩, funext ?_⟩
  rintro ⟨γ₁, γ₂⟩
  induction γ₁ using QuotientGroup.induction_on with | _ σ₁
  induction γ₂ using QuotientGroup.induction_on with | _ σ₂
  apply Subtype.ext
  have hmul : mk' H σ₁ * mk' H σ₂ = mk' H (σ₁ * σ₂) := (map_mul _ _ _).symm
  -- Underlying `A.V` computation: `∂z(σ₁,σ₂) = ∂y(σ₁,σ₂) - ∂y'(σ₁,σ₂)`.
  simp only [d₁₂_hom_apply, Pi.sub_apply, Submodule.coe_add, Submodule.coe_sub,
    ← QuotientGroup.mk'_apply, cocycles₂.coe_mk, hval, hmul, hsec,
    quotientCocycle_inflation s hs x y₀ hrel σ₁ σ₂,
    quotientCocycle_inflation s' hs' x y₀' hrel' σ₁ σ₂,
    partialCoboundary_apply, map_sub]
  abel

include hs in
/-- Representative independence: replacing the cocycle `x` by a cohomologous one
`x'` (`H1π _ x = H1π _ x'`, i.e. `x' = x + ∂a`) — with correspondingly adjusted
datum `(s', y₀', hrel')` — leaves the raw transgression class unchanged, since
`x + ∂a` changes `y` by a coboundary, hence `∂y` by a coboundary. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — [c] independent of representative
theorem rawTransgression_repr_indep
    (s' : G ⧸ H → G) (hs' : ∀ γ, mk' H (s' γ) = γ)
    (x' : cocycles₁ (Rep.res H.subtype A)) (y₀' : G ⧸ H → A.V)
    (hcohom : H1π (Rep.res H.subtype A) x = H1π (Rep.res H.subtype A) x')
    (hrel : DefiningRelation s x y₀) (hrel' : DefiningRelation s' x' y₀') :
    rawTransgression s hs x y₀ hrel = rawTransgression s' hs' x' y₀' hrel' := by
  -- Blueprint: `x' = x + ∂a` changes the extended cochain `y` by a 1-coboundary,
  -- hence `∂y = d₁₂ y` is *unchanged* (since `d₁₂ ∘ d₀₁ = 0`). We first realise
  -- `x'` by a datum on the SAME section `s`, whose extended cochain differs from
  -- that of `x` by `d₀₁ a`; then reduce the given `(s', y₀')` datum to it via
  -- `rawTransgression_datum_indep`.
  -- Extract the 0-cochain `a` with `x - x' = ∂a` (i.e. `x'` cohomologous to `x`).
  rw [H1π_eq_iff, coboundaries₁, LinearMap.mem_range] at hcohom
  obtain ⟨a, ha⟩ := hcohom
  have hxx : ∀ τ : H, A.ρ (τ : G) a - a = x τ - x' τ := by
    intro τ
    have hτ := congrFun ha τ
    simp only [d₀₁_hom_apply, MonoidHom.comp_apply, Pi.sub_apply] at hτ
    exact hτ
  have hx' : ∀ τ : H, (x' τ : A.V) = x τ - (A.ρ (τ : G) a - a) := by
    intro τ; rw [hxx τ]; abel
  -- The adjusted datum on section `s`: `y₀''(γ) = y₀(γ) − (s_γ·a − a)`.
  set y2 : G ⧸ H → A.V := fun γ => y₀ γ - (A.ρ (s γ) a - a) with hy2
  -- `(s, x', y2)` is a defining datum.
  have hrel'' : DefiningRelation s x' y2 := by
    intro σ τ
    have hr2 : A.ρ (s (mk' H σ)) (x (conjH s σ τ))
        = A.ρ (τ : G) (y₀ (mk' H σ)) - y₀ (mk' H σ) + x τ := by
      rw [← hrel σ τ]; abel
    have hconj : A.ρ (s (mk' H σ)) (A.ρ ((conjH s σ τ : G)) a)
        = A.ρ (τ : G) (A.ρ (s (mk' H σ)) a) := by
      rw [conjH_coe, ← rho_apply_mul,
        show s (mk' H σ) * ((s (mk' H σ))⁻¹ * (τ : G) * s (mk' H σ))
            = (τ : G) * s (mk' H σ) from by group,
        rho_apply_mul]
    rw [hx' (conjH s σ τ), hx' τ]
    simp only [hy2, map_sub, hconj, hr2]
    abel
  -- The extended cochain of `(s, x', y2)` differs from that of `(s, x, y₀)` by
  -- the 1-coboundary `d₀₁ a`.
  have hext : extendedCochain s hs x' y2 = extendedCochain s hs x y₀ - (d₀₁ A).hom a := by
    funext σ
    have hsec : A.ρ (s (mk' H σ)) (A.ρ ((secTau s hs σ : G)) a) = A.ρ σ a := by
      rw [← rho_apply_mul, sec_mul_secTau]
    simp only [extendedCochain_apply, hx' (secTau s hs σ), hy2, Pi.sub_apply,
      d₀₁_hom_apply, map_sub, hsec]
    abel
  -- `d₁₂ ∘ d₀₁ = 0`, so `∂y` is literally unchanged.
  have hpc : partialCoboundary s hs x' y2 = partialCoboundary s hs x y₀ := by
    change (d₁₂ A).hom (extendedCochain s hs x' y2) = (d₁₂ A).hom (extendedCochain s hs x y₀)
    rw [hext, map_sub, d₀₁_comp_d₁₂_apply, sub_zero]
  -- Hence the transgression classes for `(s, x', y2)` and `(s, x, y₀)` agree.
  have step3 : rawTransgression s hs x' y2 hrel'' = rawTransgression s hs x y₀ hrel := by
    unfold rawTransgression
    congr 1
    apply Subtype.ext
    funext p
    apply Subtype.ext
    change partialCoboundary s hs x' y2 (s p.1, s p.2)
         = partialCoboundary s hs x y₀ (s p.1, s p.2)
    rw [hpc]
  -- Finally use datum independence to reach the given `(s', y₀')` datum.
  calc rawTransgression s hs x y₀ hrel
      = rawTransgression s hs x' y2 hrel'' := step3.symm
    _ = rawTransgression s' hs' x' y₀' hrel' :=
        rawTransgression_datum_indep s hs x' y2 s' hs' y₀' hrel'' hrel'

/-! ### Transgression: `k`-homogeneity of the raw transgression

Scaling the transgression datum `(x, y₀)` by a scalar `r : k` scales the raw
transgression class `[c]` by `r`. This is the cochain-level `k`-homogeneity used
to prove `map_smul'` of the assembled map `tg`. Each layer
(`extendedCochain`, `∂y = partialCoboundary`, the `G/H`-2-cocycle
`quotientCocycle`, and `H2π`) is `k`-linear, so homogeneity propagates. -/

omit hHN in
/-- Scalar multiplication on a `1`-cocycle is pointwise: `(r • x) τ = r • x τ`. -/
private theorem cocycles₁_smul_apply (r : k)
    (x : cocycles₁ (Rep.res H.subtype A)) (τ : H) : (r • x) τ = r • (x τ) := rfl

/-- The defining relation is `k`-linear: if `(x, y₀)` is a transgression datum,
so is `(r • x, r • y₀)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — datum scaling
theorem definingRelation_smul (r : k) (h : DefiningRelation s x y₀) :
    DefiningRelation s (r • x) (r • y₀) := by
  intro σ τ
  have hr := h σ τ
  simp only [cocycles₁_smul_apply, Pi.smul_apply, map_smul, ← smul_sub, hr]

include hs in
/-- The extended cochain is `k`-homogeneous in the datum:
`y[r • x, r • y₀] = r • y[x, y₀]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — y is k-homogeneous
theorem extendedCochain_smul (r : k) :
    extendedCochain s hs (r • x) (r • y₀) = r • extendedCochain s hs x y₀ := by
  funext σ
  simp only [extendedCochain_apply, Pi.smul_apply, cocycles₁_smul_apply, map_smul,
    smul_add]

include hs in
/-- `∂y` is `k`-homogeneous in the datum. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — ∂y is k-homogeneous
theorem partialCoboundary_smul (r : k) :
    partialCoboundary s hs (r • x) (r • y₀) = r • partialCoboundary s hs x y₀ := by
  unfold partialCoboundary
  rw [extendedCochain_smul s hs x y₀ r, map_smul]

include hs in
/-- The `G/H`-2-cocycle `c` is `k`-homogeneous in the datum. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — c is k-homogeneous
theorem quotientCocycle_smul (r : k)
    (hrel : DefiningRelation s x y₀)
    (hrel' : DefiningRelation s (r • x) (r • y₀)) :
    quotientCocycle s hs (r • x) (r • y₀) hrel'
      = r • quotientCocycle s hs x y₀ hrel := by
  funext p
  apply Subtype.ext
  change partialCoboundary s hs (r • x) (r • y₀) (s p.1, s p.2)
       = (r • quotientCocycle s hs x y₀ hrel p).val
  rw [partialCoboundary_smul s hs x y₀ r]
  rfl

include hs in
/-- **`k`-homogeneity of the raw transgression.** Scaling the datum `(x, y₀)` by
`r` scales the raw transgression class by `r`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — raw transgression is k-homogeneous
theorem rawTransgression_smul (r : k)
    (hrel : DefiningRelation s x y₀)
    (hrel' : DefiningRelation s (r • x) (r • y₀)) :
    rawTransgression s hs (r • x) (r • y₀) hrel'
      = r • rawTransgression s hs x y₀ hrel := by
  unfold rawTransgression
  rw [← map_smul]
  congr 1
  apply Subtype.ext
  change quotientCocycle s hs (r • x) (r • y₀) hrel'
       = (r • (⟨quotientCocycle s hs x y₀ hrel, quotientCocycle_mem s hs x y₀ hrel⟩ :
            cocycles₂ (A.quotientToInvariants H))).val
  rw [quotientCocycle_smul s hs x y₀ r hrel hrel']
  rfl

include hs in
/-- **Additivity of the raw transgression** in the datum `(x, y₀)`: the raw
transgression of the sum datum `(x₁ + x₂, y₁ + y₂)` is the sum of the two raw
transgressions. Follows from additivity of `extendedCochain`/`partialCoboundary`
(linearity of `d₁₂`) and `k`-linearity of `H2π`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — additivity of the transgression
theorem rawTransgression_add
    (x₁ x₂ : cocycles₁ (Rep.res H.subtype A)) (y₁ y₂ : G ⧸ H → A.V)
    (hrel₁ : DefiningRelation s x₁ y₁) (hrel₂ : DefiningRelation s x₂ y₂)
    (hrelₛ : DefiningRelation s (x₁ + x₂) (y₁ + y₂)) :
    rawTransgression s hs (x₁ + x₂) (y₁ + y₂) hrelₛ
      = rawTransgression s hs x₁ y₁ hrel₁ + rawTransgression s hs x₂ y₂ hrel₂ := by
  -- The extended cochain is additive in `(x, y₀)`.
  have hext : extendedCochain s hs (x₁ + x₂) (y₁ + y₂)
      = extendedCochain s hs x₁ y₁ + extendedCochain s hs x₂ y₂ := by
    funext σ
    simp only [extendedCochain_apply, Pi.add_apply]
    rw [show (x₁ + x₂) (secTau s hs σ)
          = x₁ (secTau s hs σ) + x₂ (secTau s hs σ) from rfl, map_add]
    abel
  rw [rawTransgression, rawTransgression, rawTransgression, ← map_add]
  congr 1
  apply Subtype.ext
  funext p
  apply Subtype.ext
  simp only [Submodule.coe_add, Pi.add_apply, quotientCocycle,
    partialCoboundary, hext, map_add]

omit hHN in
/-- Addition on `1`-cocycles is pointwise: `(x₁ + x₂) τ = x₁ τ + x₂ τ`. -/
private theorem cocycles₁_add_apply (x₁ x₂ : cocycles₁ (Rep.res H.subtype A)) (τ : H) :
    (x₁ + x₂) τ = x₁ τ + x₂ τ := rfl

/-- The defining relation is additive in the datum: if `(x₁, y₁)` and `(x₂, y₂)` are
data for `s`, so is `(x₁ + x₂, y₁ + y₂)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — datum addition
theorem definingRelation_add
    (x₁ x₂ : cocycles₁ (Rep.res H.subtype A)) (y₁ y₂ : G ⧸ H → A.V)
    (hrel₁ : DefiningRelation s x₁ y₁) (hrel₂ : DefiningRelation s x₂ y₂) :
    DefiningRelation s (x₁ + x₂) (y₁ + y₂) := by
  intro σ τ
  have e₁ := hrel₁ σ τ
  have e₂ := hrel₂ σ τ
  rw [cocycles₁_add_apply, cocycles₁_add_apply, Pi.add_apply, map_add, add_sub_add_comm, e₁, e₂,
    map_add]
  abel

include hs in
/-- **Additivity of the raw transgression across data.** If the datum `(xS, yS)`
represents the class `[x₁ + x₂]`, its raw transgression is the sum of those of
`(x₁, y₁)` and `(x₂, y₂)` (`rawTransgression_repr_indep` to the sum datum, then
`rawTransgression_add`). The `map_add'` field of `transgression`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — additivity of the transgression
theorem rawTransgression_add_of_datum
    (x₁ x₂ xS : cocycles₁ (Rep.res H.subtype A)) (y₁ y₂ yS : G ⧸ H → A.V)
    (hrel₁ : DefiningRelation s x₁ y₁) (hrel₂ : DefiningRelation s x₂ y₂)
    (hrelS : DefiningRelation s xS yS)
    (hcohom : H1π (Rep.res H.subtype A) xS = H1π (Rep.res H.subtype A) (x₁ + x₂)) :
    rawTransgression s hs xS yS hrelS
      = rawTransgression s hs x₁ y₁ hrel₁ + rawTransgression s hs x₂ y₂ hrel₂ := by
  have hrelsum := definingRelation_add s x₁ x₂ y₁ y₂ hrel₁ hrel₂
  rw [rawTransgression_repr_indep s hs xS yS s hs (x₁ + x₂) (y₁ + y₂) hcohom hrelS hrelsum]
  exact rawTransgression_add s hs x₁ x₂ y₁ y₂ hrel₁ hrel₂ hrelsum

include hs in
/-- **Homogeneity of the raw transgression across data.** If the datum `(xS, yS)`
represents the class `[r • x]`, its raw transgression is `r` times that of `(x, y₀)`
(`rawTransgression_repr_indep` to the scaled datum, then `rawTransgression_smul`).
The `map_smul'` field of `transgression`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — homogeneity of the transgression
theorem rawTransgression_smul_of_datum (r : k)
    (xS : cocycles₁ (Rep.res H.subtype A)) (yS : G ⧸ H → A.V)
    (hrel : DefiningRelation s x y₀) (hrelS : DefiningRelation s xS yS)
    (hcohom : H1π (Rep.res H.subtype A) xS = H1π (Rep.res H.subtype A) (r • x)) :
    rawTransgression s hs xS yS hrelS = r • rawTransgression s hs x y₀ hrel := by
  have hrelr := definingRelation_smul s x y₀ r hrel
  rw [rawTransgression_repr_indep s hs xS yS s hs (r • x) (r • y₀) hcohom hrelS hrelr]
  exact rawTransgression_smul s hs x y₀ r hrel hrelr

/-! ### Transgression, step 4: the assembled `k`-linear map `tg`

We fix, once and for all, a set-theoretic section `s : G/H → G` of the quotient
map with `s 1 = 1`, and send a `G/H`-invariant class `ξ ∈ H¹(H, A)^{G/H}` to the
raw transgression `[c]` of the datum furnished by `exists_transgression_datum`.
The independence lemmas (`rawTransgression_datum_indep`,
`rawTransgression_repr_indep`) guarantee this is well-defined and `k`-linear. -/

open Classical in
/-- A set-theoretic section `G/H → G` of the quotient map normalised so that
`1 ↦ 1`. Used to build the transgression map. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — normalised section
noncomputable def transgressionSection (H : Subgroup G) [H.Normal] : G ⧸ H → G :=
  fun γ => if γ = 1 then 1 else Function.surjInv (QuotientGroup.mk'_surjective H) γ

theorem transgressionSection_spec (H : Subgroup G) [H.Normal] (γ : G ⧸ H) :
    mk' H (transgressionSection H γ) = γ := by
  unfold transgressionSection
  split
  · rename_i h; rw [h]; simp
  · exact Function.surjInv_eq (QuotientGroup.mk'_surjective H) γ

theorem transgressionSection_one (H : Subgroup G) [H.Normal] :
    transgressionSection H 1 = 1 := by
  unfold transgressionSection; simp

open Classical in
/-- **The transgression map** `tg : H¹(H, A)^{G/H} →ₗ[k] H²(G/H, Aᴴ)`.

On a `G/H`-invariant class `ξ` it is the raw transgression of the datum
`(x, y₀, hrel)` obtained from `exists_transgression_datum` for the fixed
normalised section `transgressionSection H`. Well-definedness (independence of
the chosen datum/section) and `k`-linearity follow from
`rawTransgression_datum_indep` and `rawTransgression_repr_indep`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — the transgression map tg
noncomputable def transgression (A : Rep k G) (H : Subgroup G) [H.Normal] :
    (conjQuotientRepresentation A H 1).invariants →ₗ[k]
      H2 (A.quotientToInvariants H) where
  toFun ξ :=
    let h := exists_transgression_datum (transgressionSection H)
      (transgressionSection_spec H) (transgressionSection_one H) ξ
    rawTransgression (transgressionSection H) (transgressionSection_spec H)
      h.choose h.choose_spec.choose h.choose_spec.choose_spec.2.2
  map_add' ξ ξ' := by
    dsimp only
    obtain ⟨hv₁, -, hr₁⟩ := (exists_transgression_datum (transgressionSection H)
      (transgressionSection_spec H) (transgressionSection_one H) ξ).choose_spec.choose_spec
    obtain ⟨hv₂, -, hr₂⟩ := (exists_transgression_datum (transgressionSection H)
      (transgressionSection_spec H) (transgressionSection_one H) ξ').choose_spec.choose_spec
    obtain ⟨hvS, -, hrS⟩ := (exists_transgression_datum (transgressionSection H)
      (transgressionSection_spec H) (transgressionSection_one H) (ξ + ξ')).choose_spec.choose_spec
    exact rawTransgression_add_of_datum _ _ _ _ _ _ _ _ hr₁ hr₂ hrS
      (by rw [hvS, map_add, hv₁, hv₂, Submodule.coe_add])
  map_smul' r ξ := by
    dsimp only [RingHom.id_apply]
    obtain ⟨hv, -, hr⟩ := (exists_transgression_datum (transgressionSection H)
      (transgressionSection_spec H) (transgressionSection_one H) ξ).choose_spec.choose_spec
    obtain ⟨hvS, -, hrS⟩ := (exists_transgression_datum (transgressionSection H)
      (transgressionSection_spec H) (transgressionSection_one H) (r • ξ)).choose_spec.choose_spec
    exact rawTransgression_smul_of_datum _ _ _ _ r _ _ hr hrS
      (by rw [hvS, map_smul, hv, Submodule.coe_smul])

/-- **The intended unfolding point of `transgression`** (`rfl`-API lemma): on a
`G/H`-invariant class `ξ`, `tg ξ` is the raw transgression of the datum that
`exists_transgression_datum` chooses for the fixed normalised section
`transgressionSection H`.

`transgression` is deliberately *not* `@[implicit_reducible]`: its value is an
`Exists.choose`, so unfolding it in unification would expose the arbitrary
chosen datum that `rawTransgression_datum_indep` / `rawTransgression_repr_indep`
exist to hide. Consumers that need the datum rewrite with this lemma instead. -/
theorem transgression_apply (A : Rep k G) (H : Subgroup G) [H.Normal]
    (ξ : (conjQuotientRepresentation A H 1).invariants) :
    transgression A H ξ =
      rawTransgression (transgressionSection H) (transgressionSection_spec H)
        (exists_transgression_datum (transgressionSection H) (transgressionSection_spec H)
          (transgressionSection_one H) ξ).choose
        (exists_transgression_datum (transgressionSection H) (transgressionSection_spec H)
          (transgressionSection_one H) ξ).choose_spec.choose
        (exists_transgression_datum (transgressionSection H) (transgressionSection_spec H)
          (transgressionSection_one H) ξ).choose_spec.choose_spec.2.2 := rfl

/-- **Choice-free characterisation of the transgression.** For *any* section `s` of the
quotient map and *any* transgression datum `(x, y₀, hrel)` representing `ξ`, the
transgression of `ξ` is the raw transgression of that datum — no reference to the datum
chosen inside the definition.  This is the form downstream consumers should use: it hides
the `Exists.choose` of `transgression` completely (its well-definedness is exactly
`rawTransgression_repr_indep`), where `transgression_apply` above still exposes it. -/
theorem transgression_eq_of_datum (A : Rep k G) (H : Subgroup G) [H.Normal]
    (ξ : (conjQuotientRepresentation A H 1).invariants)
    (s : G ⧸ H → G) (hs : ∀ γ, mk' H (s γ) = γ)
    (x : cocycles₁ (Rep.res H.subtype A)) (y₀ : G ⧸ H → A.V)
    (hcohom : H1π (Rep.res H.subtype A) x = ξ.val)
    (hrel : DefiningRelation s x y₀) :
    transgression A H ξ = rawTransgression s hs x y₀ hrel := by
  have hval := (exists_transgression_datum (transgressionSection H)
    (transgressionSection_spec H) (transgressionSection_one H) ξ).choose_spec.choose_spec.1
  rw [transgression_apply]
  exact rawTransgression_repr_indep _ (transgressionSection_spec H) _ _ s hs x y₀
    (hval.trans hcohom.symm) _ hrel

end Transgression

/-! ## Exactness at `H²(G/H, Aᴴ)`: `im(tg) = ker(inf₂)`

The transgression map `tg : H¹(H, A)^{G/H} →ₗ[k] H²(G/H, Aᴴ)` and the degree-2
inflation `inf₂ : H²(G/H, Aᴴ) → H²(G, A)` assemble into a short complex, and the
blueprint's Prop. 1.29 asserts exactness at the middle term `H²(G/H, Aᴴ)`,
i.e. `im(tg) = ker(inf₂)`.

Note on the coefficient bridge: the codomain of `transgression` is
`groupCohomology.H2 (A.quotientToInvariants H)`, which is by definition
(`groupCohomology.H2` is an abbreviation for `groupCohomology _ 2`) the same
object as `groupCohomology (A.quotientToInvariants H) 2`, which is
the source of `inf A H 2`; so the composite is well-typed without an extra
isomorphism transport (the `H2Iso` mentioned in the task refers to a different
left-homology presentation and is not needed here). -/

section TgInf

open groupCohomology

variable (A : Rep k G) (H : Subgroup G) [H.Normal]

/-- The short complex
```
H¹(H, A)^{G/H} --tg--> H²(G/H, Aᴴ) --inf₂--> H²(G, A)
```
around the middle term of the five-term inflation–restriction sequence. The
first map is `TateCohomology.transgression` (as a `ModuleCat` morphism), the
second is the degree-2 inflation `TateCohomology.inf A H 2`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — the tg/inf₂ short complex
@[implicit_reducible]
noncomputable def tgInfComplex : ShortComplex (ModuleCat k) :=
  ShortComplex.mk
    (ModuleCat.ofHom (transgression A H) :
      ModuleCat.of k (conjQuotientRepresentation A H 1).invariants ⟶
        groupCohomology (A.quotientToInvariants H) 2)
    (inf A H 2)
    (by
      -- `im(tg) ⊆ ker(inf₂)`: applied to any class `ξ`, `tg ξ` is a raw
      -- transgression, and `inf₂` kills every raw transgression class.
      refine ModuleCat.hom_ext (LinearMap.ext fun ξ => ?_)
      dsimp only [transgression]
      exact inf_rawTransgression_eq_zero (transgressionSection H)
        (transgressionSection_spec H) _ _
        (exists_transgression_datum (transgressionSection H) (transgressionSection_spec H)
          (transgressionSection_one H) ξ).choose_spec.choose_spec.2.2)

/-- STEP-2 normalization for `exists_transgression_preimage`
(blueprint.tex `\label{foundations:inf-res}`, Prop. 1.29, degree 2): every
degree-2 cohomology class admits a 2-cocycle representative `c` that is
*normalized* at the identity, i.e. `c(1, 1) = 0`.

Construction: pick any cocycle `c₀` representing the class (`H2π` is epi),
let `v := c₀(1, 1)` and subtract the coboundary `∂e` of the constant
1-cochain `e ≡ v`. Since `(∂e)(1, 1) = ρ(1)v = v`, the corrected cocycle
`c := c₀ - ∂e` satisfies `c(1, 1) = v - v = 0`, and it is cohomologous to
`c₀`, so it represents the same class. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29, degree 2) — normalized 2-cocycle
theorem exists_normalized_representative {Q : Type u} [Group Q] (M : Rep k Q)
    (ξ' : groupCohomology M 2) :
    ∃ c : cocycles₂ M, H2π M c = ξ' ∧ (c : Q × Q → M.V) (1, 1) = 0 := by
  obtain ⟨c₀, hc₀⟩ := (ModuleCat.epi_iff_surjective (H2π M)).1 inferInstance ξ'
  -- the constant 1-cochain `e ≡ v`, `v := c₀(1,1)`
  set v : M.V := (c₀ : Q × Q → M.V) (1, 1) with hv
  set e : Q → M.V := fun _ => v with he
  -- `∂e` as an element of `cocycles₂` (coboundaries are cocycles)
  set b : cocycles₂ M := coboundariesToCocycles₂ M ⟨(d₁₂ M).hom e, ⟨e, rfl⟩⟩ with hb
  have hbcoe : (⇑b : Q × Q → M.V) = (d₁₂ M).hom e := rfl
  have hsubcoe : (⇑(c₀ - b) : Q × Q → M.V) = ⇑c₀ - ⇑b := rfl
  refine ⟨c₀ - b, ?_, ?_⟩
  · rw [← hc₀, H2π_eq_iff, hsubcoe, hbcoe]
    refine ⟨-e, ?_⟩
    rw [map_neg]
    abel
  · rw [hsubcoe, hbcoe]
    simp only [Pi.sub_apply, d₁₂_hom_apply, he, ← hv]
    simp

/-- **Reverse inclusion `ker(inf₂) ⊆ im(tg)`** — the substance of exactness at
`H²(G/H, Aᴴ)`. Every degree-2 class `ξ'` on `G/H` (valued in `Aᴴ`) whose
inflation to `G` vanishes in `H²(G, A)` is a transgression: there is a
`G/H`-invariant class `ξ ∈ H¹(H, A)^{G/H}` with `tg ξ = ξ'`.

Blueprint proof (`\label{foundations:inf-res}`, Prop. 1.29, degree 2): pick a
2-cocycle `c` representing `ξ'`; since `inf₂ ξ' = 0`, its inflation `inf c` is a
2-coboundary `∂b` of `A` for some `b : G → A`. The restriction of `b` to `H`
(corrected so that it is a genuine 1-cocycle valued in `A`) represents a class
`ξ ∈ H¹(H, A)` whose restriction is `G/H`-invariant, and unwinding the
transgression datum built from `b` recovers exactly `[c] = ξ'`. Stated as an
existence statement matching the `moduleCat_exact_iff` shape of the short
complex; the construction is discharged in `foundations-15-2-3-3`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — ker inf₂ ⊆ im tg
theorem exists_transgression_preimage
    (ξ' : (tgInfComplex A H).X₂) (h : (tgInfComplex A H).g ξ' = 0) :
    ∃ ξ, (tgInfComplex A H).f ξ = ξ' := by
  classical
  -- Fixed normalised section.
  set s := transgressionSection H with hsdef
  set hs := transgressionSection_spec H with hsspec
  set hs1 := transgressionSection_one H with hs1def
  -- STEP 1: a normalised 2-cocycle representative `c` of `ξ'` with `c(1,1) = 0`.
  obtain ⟨c, hc, hc11⟩ := exists_normalized_representative (A.quotientToInvariants H) ξ'
  -- Inflation of `ξ'` vanishes ⇒ the inflated cocycle is a 2-coboundary `∂b`.
  have hg0 : (inf A H 2).hom ξ' = 0 := h
  rw [← hc, inf, groupCohomology.H2π_comp_map_apply, groupCohomology.H2π_eq_zero_iff,
    coboundaries₂, LinearMap.mem_range] at hg0
  obtain ⟨b, hb⟩ := hg0
  -- The key cochain identity: `∂b(σ₁,σ₂) = ↑c(σ₁H, σ₂H)`.
  have hβ : ∀ g₁ g₂ : G,
      A.ρ g₁ (b g₂) - b (g₁ * g₂) + b g₁
        = ((c (QuotientGroup.mk' H g₁, QuotientGroup.mk' H g₂) :
            (A.quotientToInvariants H).V) : A.V) := by
    intro g₁ g₂
    have hbb := congrFun hb (g₁, g₂)
    rw [groupCohomology.coe_mapCocycles₂, d₁₂_hom_apply] at hbb
    rw [hbb]
    rfl
  -- Coercion helpers for the normalisation at the identity.
  have hc00 : ((c (1, 1) : (A.quotientToInvariants H).V) : A.V) = 0 := by rw [hc11]; simp
  have hc0γ : ∀ γ : G ⧸ H,
      ((c (γ, 1) : (A.quotientToInvariants H).V) : A.V) = 0 := by
    intro γ
    rw [cocycles₂_map_one_snd c γ, hc11, map_zero]; simp
  have hc1γ : ∀ γ : G ⧸ H,
      ((c (1, γ) : (A.quotientToInvariants H).V) : A.V) = 0 := by
    intro γ
    rw [cocycles₂_map_one_fst c γ, hc11]; simp
  -- `mk' H` sends any `H`-element to `1`.
  have hmkH : ∀ u : H, QuotientGroup.mk' H ((u : H) : G) = 1 := fun u => by
    rw [QuotientGroup.mk'_apply]; exact (QuotientGroup.eq_one_iff _).2 u.2
  -- STEP 3a: the `H`-1-cocycle `x₀ = b|_H`.
  have hxcoc : (fun τ : H => b ((τ : H) : G)) ∈ cocycles₁ (Rep.res H.subtype A) := by
    rw [mem_cocycles₁_iff]
    intro a t
    rw [Rep.coe_res_obj_ρ', Subgroup.subtype_apply, Subgroup.coe_mul]
    have hab := hβ ((a : H) : G) ((t : H) : G)
    rw [hmkH a, hmkH t, hc00] at hab
    rw [sub_add_eq_add_sub, sub_eq_zero] at hab
    exact hab.symm
  set x₀ : cocycles₁ (Rep.res H.subtype A) := ⟨fun τ : H => b ((τ : H) : G), hxcoc⟩
    with hx₀def
  -- STEP 3b: the datum `y₀ γ = b (s γ)`.
  set y₀ : G ⧸ H → A.V := fun γ => b (s γ) with hy₀def
  -- STEP 3c: the defining relation.
  have hrel : DefiningRelation s x₀ y₀ := by
    intro σ τ
    have hmkw : QuotientGroup.mk' H ((conjH s σ τ : H) : G) = 1 := by
      rw [QuotientGroup.mk'_apply]; exact (QuotientGroup.eq_one_iff _).2 (conjH s σ τ).2
    have hmkτ : QuotientGroup.mk' H ((τ : H) : G) = 1 := by
      rw [QuotientGroup.mk'_apply]; exact (QuotientGroup.eq_one_iff _).2 τ.2
    have hpw : s (QuotientGroup.mk' H σ) * ((conjH s σ τ : H) : G)
        = (τ : G) * s (QuotientGroup.mk' H σ) := by
      rw [conjH_coe]; group
    have key1 := hβ (s (QuotientGroup.mk' H σ)) ((conjH s σ τ : H) : G)
    rw [hs (QuotientGroup.mk' H σ), hmkw, hc0γ (QuotientGroup.mk' H σ), hpw] at key1
    have key2 := hβ ((τ : H) : G) (s (QuotientGroup.mk' H σ))
    rw [hmkτ, hs (QuotientGroup.mk' H σ), hc1γ (QuotientGroup.mk' H σ)] at key2
    have e : (A.ρ (s (QuotientGroup.mk' H σ)) (b ((conjH s σ τ : H) : G)) - b ((τ : H) : G))
         - (A.ρ (τ : G) (b (s (QuotientGroup.mk' H σ))) - b (s (QuotientGroup.mk' H σ)))
       = (A.ρ (s (QuotientGroup.mk' H σ)) (b ((conjH s σ τ : H) : G))
            - b ((τ : G) * s (QuotientGroup.mk' H σ)) + b (s (QuotientGroup.mk' H σ)))
         - (A.ρ (τ : G) (b (s (QuotientGroup.mk' H σ)))
            - b ((τ : G) * s (QuotientGroup.mk' H σ)) + b ((τ : H) : G)) := by abel
    have hzero : (A.ρ (s (QuotientGroup.mk' H σ)) (b ((conjH s σ τ : H) : G)) - b ((τ : H) : G))
         - (A.ρ (τ : G) (b (s (QuotientGroup.mk' H σ))) - b (s (QuotientGroup.mk' H σ))) = 0 := by
      rw [e, key1, key2]; abel
    exact sub_eq_zero.1 hzero
  -- STEP 3d: the extended cochain of this datum is exactly `b`.
  have hext : extendedCochain s hs x₀ y₀ = b := by
    funext σ
    rw [extendedCochain_apply]
    have hsm : QuotientGroup.mk' H ((secTau s hs σ : H) : G) = 1 := by
      rw [QuotientGroup.mk'_apply]; exact (QuotientGroup.eq_one_iff _).2 (secTau s hs σ).2
    have key := hβ (s (QuotientGroup.mk' H σ)) ((secTau s hs σ : H) : G)
    rw [hs (QuotientGroup.mk' H σ), hsm, hc0γ (QuotientGroup.mk' H σ),
      sec_mul_secTau s hs σ] at key
    rw [add_comm]
    rw [sub_add_eq_add_sub, sub_eq_zero] at key
    exact key
  -- STEP 4: `[x₀]` is `G/H`-invariant.
  have hinv : H1π (Rep.res H.subtype A) x₀
      ∈ (conjQuotientRepresentation A H 1).invariants := by
    rw [Representation.mem_invariants]
    intro γ
    have hg : (↑(s γ) : G ⧸ H) = γ := by rw [← QuotientGroup.mk'_apply]; exact hs γ
    rw [← hg, conjQuotientRepresentation_mk, conjEndo_one_H1π (s γ) x₀, H1π_eq_iff,
      coboundaries₁, LinearMap.mem_range]
    refine ⟨y₀ γ, ?_⟩
    funext τ
    rw [d₀₁_hom_apply, Rep.coe_res_obj_ρ', Subgroup.subtype_apply]
    simp only [Pi.sub_apply, conjCocycle_apply]
    have hrel' := hrel (s γ) τ
    rw [conjH_eq_conjElem, hs γ] at hrel'
    exact hrel'.symm
  -- STEP 5: assemble `ξ` and conclude `tg ξ = ξ'`.
  refine ⟨⟨H1π (Rep.res H.subtype A) x₀, hinv⟩, ?_⟩
  set ξ : (conjQuotientRepresentation A H 1).invariants :=
    ⟨H1π (Rep.res H.subtype A) x₀, hinv⟩ with hξdef
  change transgression A H ξ = ξ'
  -- Pass to the explicit raw-transgression class through the `rfl`-API lemma
  -- `transgression_apply` (the intended unfolding point of `transgression`),
  -- rather than unfolding the definition here.
  rw [transgression_apply]
  set hd := exists_transgression_datum (transgressionSection H) (transgressionSection_spec H)
    (transgressionSection_one H) ξ with hddef
  rw [rawTransgression_repr_indep (transgressionSection H) (transgressionSection_spec H)
    hd.choose hd.choose_spec.choose s hs x₀ y₀
    hd.choose_spec.choose_spec.1 hd.choose_spec.choose_spec.2.2 hrel]
  -- The raw transgression of `(x₀, y₀)` is `[c] = ξ'`.
  rw [← hc, rawTransgression]
  congr 1
  apply Subtype.ext
  funext p
  apply Subtype.ext
  obtain ⟨γ₁, γ₂⟩ := p
  change partialCoboundary s hs x₀ y₀ (s γ₁, s γ₂)
      = ((c (γ₁, γ₂) : (A.quotientToInvariants H).V) : A.V)
  rw [partialCoboundary_apply, hext, hβ (s γ₁) (s γ₂), hs γ₁, hs γ₂]

/-- **Exactness at `H²(G/H, Aᴴ)`** of the five-term inflation–restriction
sequence: `im(tg) = ker(inf₂)`. This is the degree-2 half of blueprint.tex
`\label{foundations:inf-res}` (Prop. 1.29). The complex condition
`im(tg) ⊆ ker(inf₂)` is packaged into `tgInfComplex`; the reverse inclusion
`ker(inf₂) ⊆ im(tg)` is `exists_transgression_preimage`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — im tg = ker inf₂
theorem tgInfComplex_exact : (tgInfComplex A H).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  exact exists_transgression_preimage A H

end TgInf

/-! ## Dimension-shift isomorphism on the `G/H`-invariants (`foundations:dim-shift`)

Blueprint `foundations:conj` (Prop. 1.18) makes `Hⁿ(H, A)` a `G/H`-module and
`foundations:dim-shift` provides, for `n ≥ 1`, the connecting isomorphism of the
defining sequence `0 → A → Ind_G A → A₁ → 0` (`A₁ = shiftUp A`) restricted to `H`
```
δ_H : Hⁿ(H, A₁) ≅ Hⁿ⁺¹(H, A)          (shiftUp_δ_iso, over H, for n ≥ 1).
```
The key compatibility used in the higher-degree inflation–restriction sequence
(`foundations:inf-res`, Prop. 1.29) is that `δ_H` is a morphism of `G/H`-modules
for the conjugation actions of `foundations:conj`, hence restricts to a `k`-linear
isomorphism on the `(G/H)`-invariants subspaces.

Degree convention: we phrase the iso with explicit source/target degrees `n` and
`n + 1` (so the blueprint's `Hⁿ⁻¹(H,A₁) ≅ Hⁿ(H,A)` for `n ≥ 1` is the case here
with degrees `n-1` and `n`, `n-1 ≥ 1`). This avoids truncated subtraction and is
faithful: `δ_H` is an isomorphism exactly when the source degree `n ≥ 1`. -/

section InvariantsDimShift

open groupCohomology

/-- **Invariants of an equivariant linear equivalence.** A `Q`-equivariant
`k`-linear equivalence `e : M ≃ₗ[k] N` (i.e. `e (ρ q x) = ρ' q (e x)` for the two
representations `ρ`, `ρ'`) restricts to a `k`-linear equivalence between the
invariant subspaces `ρ.invariants ≃ₗ[k] ρ'.invariants`. Reusable helper used to
transport the dimension-shift iso to the `G/H`-invariants. -/
@[implicit_reducible]
def invariantsLinearEquivOfEquivariant {M N Q : Type u}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Group Q]
    {ρ : Representation k Q M} {ρ' : Representation k Q N}
    (e : M ≃ₗ[k] N) (he : ∀ q x, e (ρ q x) = ρ' q (e x)) :
    ρ.invariants ≃ₗ[k] ρ'.invariants where
  toFun x := ⟨e x.1, by
    rw [Representation.mem_invariants]
    intro q
    rw [← he q x.1, (Representation.mem_invariants _ _).1 x.2 q]⟩
  map_add' a b := by ext; exact map_add e _ _
  map_smul' c a := by ext; exact map_smul e _ _
  invFun y := ⟨e.symm y.1, by
    rw [Representation.mem_invariants]
    intro q
    have hsymm : e.symm (ρ' q y.1) = ρ q (e.symm y.1) := by
      apply e.injective
      rw [e.apply_symm_apply, he q (e.symm y.1), e.apply_symm_apply]
    rw [← hsymm, (Representation.mem_invariants _ _).1 y.2 q]⟩
  left_inv x := by ext; exact e.symm_apply_apply x.1
  right_inv y := by ext; exact e.apply_symm_apply y.1

variable (A : Rep k G) (H : Subgroup G) [H.Normal]

/-- **`G/H`-equivariance of the `H`-level dimension-shift connecting map**
(blueprint `foundations:conj`, Prop. 1.18; `foundations:dim-shift`, Prop.). The
single-step connecting map `δ_H : Hⁿ(H, A₁) → Hⁿ⁺¹(H, A)` of the restricted
defining sequence commutes with the conjugation endomorphisms `σ_*` (`conjEndo`),
i.e. it is a morphism of `G`-modules for the conjugation `G`-action, hence (by
triviality of the `H`-action) of `G/H`-modules:
```
δ_H ≫ σ_*(A) = σ_*(A₁) ≫ δ_H.
```
This follows from the unconditional change-of-group naturality of `δ` under
conjugation (`conj_shiftUp_δ_naturality` / `conj_comm_δ`) together with the
normality transport `conjSubgroup H σ = H`. Faithful statement; proof deferred. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — δ_H is G/H-equivariant
theorem conjEndo_comm_shiftUp_δ (σ : G) (n : ℕ) :
    groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) n (n + 1) rfl ≫
      conjEndo A H σ (n + 1)
      = conjEndo (shiftUp A) H σ n
          ≫ groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) n (n + 1) rfl := by
  -- Unfold `conjEndo = conj ≫ eqToHom (conjSubgroup_eq_self …)` on both sides,
  -- then tile the two commuting squares:
  --  • `conj_shiftUp_δ_naturality`: `δ_H ≫ σ_*(A) = σ_*(shiftUp A) ≫ δ_{conjSubgroup H σ}`;
  --  • `shiftUp_δ_eqToHom_subgroup`: `δ_{conjSubgroup H σ} ≫ eqToHom = eqToHom ≫ δ_H`,
  --    the subgroup-transport of `δ` across `conjSubgroup H σ = H` (`H` normal).
  simp only [conjEndo]
  have whisk : ∀ {P Q R S W : ModuleCat k} {u : P ⟶ Q} {v : Q ⟶ R} {w : P ⟶ S}
      {x : S ⟶ R} (t : R ⟶ W), u ≫ v = w ≫ x → u ≫ v ≫ t = w ≫ x ≫ t :=
    fun t s => (Category.assoc _ _ t).symm.trans
      ((congrArg (· ≫ t) s).trans (Category.assoc _ _ t))
  exact (whisk _ (conj_shiftUp_δ_naturality A H σ n)).trans
    (congrArg (fun m => _ ≫ m)
      (shiftUp_δ_eqToHom_subgroup A (conjSubgroup_eq_self H σ) n))

/-- **Dimension-shift isomorphism on the `G/H`-invariants** (blueprint
`foundations:inf-res`, Prop. 1.29; `foundations:conj`, Prop. 1.18;
`foundations:dim-shift`, Prop.). For `n ≥ 1` the connecting isomorphism
`δ_H : Hⁿ(H, A₁) ≅ Hⁿ⁺¹(H, A)` is `G/H`-equivariant (`conjEndo_comm_shiftUp_δ`),
so it restricts to a `k`-linear isomorphism between the `(G/H)`-invariants:
```
(conjQuotientRepresentation A H (n+1)).invariants
    ≃ₗ[k] (conjQuotientRepresentation (shiftUp A) H n).invariants.
```
In the blueprint's indexing (`Hⁿ⁻¹(H,A₁) ≅ Hⁿ(H,A)`, `n ≥ 1`) this is the case of
source degree `n-1 ≥ 1`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — dim-shift iso on (G/H)-invariants
noncomputable def conjInvariantsDimShiftEquiv (n : ℕ) (hn : 0 < n) :
    (conjQuotientRepresentation A H (n + 1)).invariants ≃ₗ[k]
      (conjQuotientRepresentation (shiftUp A) H n).invariants := by
  -- The connecting iso as a `k`-linear equivalence `Hⁿ(H, A₁) ≃ₗ Hⁿ⁺¹(H, A)`,
  -- built directly from the categorical inverse so that `apply`/`symm` unfold to
  -- `groupCohomology.δ.hom` / `(inv groupCohomology.δ).hom` definitionally.
  let d : (groupCohomology (Rep.res H.subtype (shiftUp A)) n ⟶
      groupCohomology (Rep.res H.subtype A) (n + 1)) :=
    groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) n (n + 1) rfl
  haveI hiso : IsIso d := shiftUp_δ_iso A H n hn
  let e0 : (groupCohomology (Rep.res H.subtype (shiftUp A)) n) ≃ₗ[k]
      (groupCohomology (Rep.res H.subtype A) (n + 1)) :=
    LinearEquiv.ofLinearMap d.hom (inv d).hom
      (by rw [← ModuleCat.hom_comp, IsIso.inv_hom_id]; rfl)
      (by rw [← ModuleCat.hom_comp, IsIso.hom_inv_id]; rfl)
  -- Restrict the reverse iso `e0.symm : Hⁿ⁺¹(H, A) ≃ₗ Hⁿ(H, A₁)` to invariants,
  -- via the `G/H`-equivariance `conjEndo_comm_shiftUp_δ`.
  refine invariantsLinearEquivOfEquivariant
    (ρ := conjQuotientRepresentation A H (n + 1))
    (ρ' := conjQuotientRepresentation (shiftUp A) H n) e0.symm ?_
  intro q x
  refine QuotientGroup.induction_on q fun σ => ?_
  simp only [conjQuotientRepresentation_mk]
  -- Equivariance square `d ≫ σ_*(A) = σ_*(A₁) ≫ d` (over `H`, with `d = δ_H`
  -- annotated with `Rep.res` (co)domains so composition stays on that side of
  -- the `X₁`/`Rep.res` boundary).
  have hcomm : d ≫ conjEndo A H σ (n + 1)
      = conjEndo (shiftUp A) H σ n ≫ d :=
    conjEndo_comm_shiftUp_δ A H σ n
  -- Conjugate `hcomm` by the iso `d` to move it onto the inverse `δ_H⁻¹ = e0.symm`.
  have key : conjEndo A H σ (n + 1) ≫ inv d
      = inv d ≫ conjEndo (shiftUp A) H σ n := by
    rw [IsIso.comp_inv_eq, Category.assoc, ← hcomm, ← Category.assoc,
      IsIso.inv_hom_id, Category.id_comp]
  -- `e0.symm` is definitionally `(inv d).hom`, so `key` applied at `x` is exactly
  -- the required equivariance of `e0.symm`.
  have hx := congrArg
    (fun φ : groupCohomology (Rep.res H.subtype A) (n + 1) ⟶
        groupCohomology (Rep.res H.subtype (shiftUp A)) n => φ.hom x) key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hx
  exact hx

/-- **Underlying value of `conjInvariantsDimShiftEquiv`**: the invariants-level
dimension shift is the corestriction of the inverse `H`-level connecting iso
`δ_H⁻¹ : Hⁿ⁺¹(H, A) → Hⁿ(H, A₁)`, so on underlying classes it is `(inv δ_H).hom`.
The unfolding point of `conjInvariantsDimShiftEquiv` (a tactic-built `def`). -/
lemma conjInvariantsDimShiftEquiv_apply_val (n : ℕ) (hn : 0 < n)
    (ξ : (conjQuotientRepresentation A H (n + 1)).invariants) :
    (conjInvariantsDimShiftEquiv A H n hn ξ).val =
      (haveI := shiftUp_δ_iso A H n hn
       inv (groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) n (n + 1) rfl)).hom
        ξ.val := rfl

end InvariantsDimShift

/-! ## `H`-invariants of the defining dimension-shift SES over `G/H`

Taking `H`-invariants of the defining dimension-shift short exact sequence
```
0 → A → Ind_G A → A₁ → 0        (A₁ = shiftUp A, `shiftUpShortComplex A`)
```
gives the short complex of `G ⧸ H`-modules
```
0 → Aᴴ → (Ind_G A)ᴴ → (A₁)ᴴ → 0
```
by applying `Rep.quotientToInvariantsFunctor k H` termwise (each term is a
`Rep k (G ⧸ H)`, cf. `A.quotientToInvariants H`). Invariants is a *left* exact
functor, so `mono_f` and exactness in the middle are unconditional; the final
map `epi_g` (right exactness) holds precisely when the connecting map into
`H¹(H, A)` vanishes, i.e. under `H¹(H, A) = 0`. This is the load-bearing
hypothesis of the higher-degree inflation–restriction dimension shift.

blueprint.tex foundations:inf-res (Prop. 1.29); foundations:dim-shift. -/

section InvariantsShortComplex

open groupCohomology

variable (A : Rep k G) (H : Subgroup G) [H.Normal]

/-- The short complex of `G ⧸ H`-modules obtained by taking `H`-invariants of
the defining dimension-shift SES `0 → A → Ind_G A → A₁ → 0`
(`shiftUpShortComplex A`, `A₁ = shiftUp A`), applying
`Rep.quotientToInvariantsFunctor k H` termwise:
```
0 → Aᴴ → (Ind_G A)ᴴ → (A₁)ᴴ → 0.
```
-/
-- blueprint.tex foundations:inf-res (Prop. 1.29); foundations:dim-shift
@[implicit_reducible]
noncomputable def shiftUpInvariantsShortComplex : ShortComplex (Rep k (G ⧸ H)) :=
  (shiftUpShortComplex A).map (Rep.quotientToInvariantsFunctor k H)

/-- Natural isomorphism identifying degree-`0` group cohomology of the
`H`-restriction with the underlying module of the `G ⧸ H`-invariants: for
`X : Rep k G`,
`H⁰(H, Res_H X) ≅ (Res_H X)ᴴ = forget₂ (X.quotientToInvariants H)`.
This is `groupCohomology.H0Iso` applied termwise, whose naturality square is
`groupCohomology.map_id_comp_H0Iso_hom`. It lets us transport the degree-0
long-exact-sequence data of the `H`-restricted SES onto the `G/H`-invariants
short complex. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); foundations:dim-shift
@[implicit_reducible]
noncomputable def resH0NatIso :
    (Rep.resFunctor H.subtype ⋙ groupCohomology.functor k H 0) ≅
      (Rep.quotientToInvariantsFunctor k H ⋙
        forget₂ (Rep k (G ⧸ H)) (ModuleCat k)) :=
  CategoryTheory.NatIso.ofComponents
    (fun X => groupCohomology.H0Iso (Rep.res H.subtype X))
    (fun {X Y} φ => by
      simp only [CategoryTheory.Functor.comp_map, groupCohomology.functor_map]
      erw [groupCohomology.map_id_comp_H0Iso_hom]
      rfl)

/-- **Short-exactness of the `H`-invariants dimension-shift SES over `G/H`.**
The short complex
```
0 → Aᴴ → (Ind_G A)ᴴ → (A₁)ᴴ → 0
```
is short exact **under the hypothesis `H¹(H, A) = 0`**
(`IsZero (groupCohomology (Rep.res H.subtype A) 1)`): invariants is left exact
so `mono_f` and middle exactness are unconditional, while `epi_g` (right
exactness) holds because the connecting homomorphism into `H¹(H, A)` vanishes.

The vanishing hypothesis is carried EXACTLY; it is load-bearing for the
higher-degree transgression built by dimension shifting.

(The heartbeat bump accommodates the defeq-heavy categorical transport across
the `H0Iso` natural isomorphism, whose objects — `Ind_G A` etc. — are large.) -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); foundations:dim-shift
lemma shiftUpInvariantsShortComplex_shortExact
    (hvanish : CategoryTheory.Limits.IsZero (groupCohomology (Rep.res H.subtype A) 1)) :
    (shiftUpInvariantsShortComplex A H).ShortExact := by
  -- The `H`-restricted defining SES `0 → Res_H A → Res_H (Ind_G A) → Res_H A₁ → 0`.
  have hSE : ((shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).ShortExact :=
    shiftUpShortComplex_res_shortExact A H
  have := hSE.mono_f
  have := hSE.epi_g
  -- Degree-0 group cohomology short complex `H⁰(H,-)` of the restricted SES.
  -- `H⁰` preserves the monomorphism (left exactness).
  have hmono : CategoryTheory.Mono
      (((shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).map
        (groupCohomology.functor k H 0)).f := by
    have : CategoryTheory.Mono
        ((shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).f := hSE.mono_f
    rw [ShortComplex.map_f, groupCohomology.functor_map]
    exact groupCohomology.mono_map_0_of_mono _
  -- Middle exactness is unconditional.
  have hexact := groupCohomology.mapShortComplex₂_exact hSE 0
  -- Right exactness: the connecting map `δ : H⁰(H,A₁) → H¹(H,A)` vanishes.
  have hepi : CategoryTheory.Epi
      (((shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).map
        (groupCohomology.functor k H 0)).g := by
    have hcoch := groupCohomology.map_cochainsFunctor_shortExact hSE
    have hex := hcoch.homology_exact₃ (i := 0) (j := 1) rfl
    have hδ : hcoch.δ 0 1 rfl = 0 := hvanish.eq_zero_of_tgt _
    rw [ShortComplex.map_g, groupCohomology.functor_map]
    exact hex.epi_f hδ
  have hN : ((shiftUpShortComplex A).map
      (Rep.resFunctor H.subtype ⋙ groupCohomology.functor k H 0)).ShortExact := by
    rw [ShortComplex.map_comp]
    exact { exact := hexact, mono_f := hmono, epi_g := hepi }
  -- Transport short-exactness across `H⁰(H, Res_H -) ≅ forget₂ (- ^ H over G/H)`.
  have hM : ((shiftUpShortComplex A).map
      (Rep.quotientToInvariantsFunctor k H ⋙
        forget₂ (Rep k (G ⧸ H)) (ModuleCat k))).ShortExact :=
    ShortComplex.shortExact_of_iso
      ((shiftUpShortComplex A).mapNatIso (resH0NatIso H)) hN
  have hM' : ((shiftUpInvariantsShortComplex A H).map
      (forget₂ (Rep k (G ⧸ H)) (ModuleCat k))).ShortExact := by
    rw [show shiftUpInvariantsShortComplex A H
        = (shiftUpShortComplex A).map (Rep.quotientToInvariantsFunctor k H) from rfl,
      ← ShortComplex.map_comp]
    exact hM
  exact CategoryTheory.ShortExact.reflects_shortExact_of_faithful _ hM'

/-- **Unconditional left-exactness of the `H`-invariants dimension-shift SES.**
Without any vanishing hypothesis, the short complex of `G ⧸ H`-modules
`0 → Aᴴ → (Ind_G A)ᴴ → (A₁)ᴴ` has `f` a monomorphism and is exact in the middle:
these two properties come from the (unconditional) left-exactness of the
invariants functor, i.e. from the `mono_f` and middle-exactness of the degree-0
cohomology of the `H`-restricted SES. Only *right*-exactness (`epi_g`) needs
`H¹(H, A) = 0`, which is **not** assumed here. This is the load-bearing input to
the non-vanishing split `0 → Aᴴ → Iᴴ → B → 0` / `0 → B → A₁ᴴ → H¹(H,A) → 0`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — unconditional left-exactness
lemma shiftUpInvariantsShortComplex_mono_f_and_exact :
    Mono (shiftUpInvariantsShortComplex A H).f ∧
      (shiftUpInvariantsShortComplex A H).Exact := by
  let F : Rep k (G ⧸ H) ⥤ ModuleCat k := forget₂ (Rep k (G ⧸ H)) (ModuleCat k)
  have hSE : ((shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).ShortExact :=
    shiftUpShortComplex_res_shortExact A H
  have := hSE.mono_f
  -- `mono_f` and middle exactness of the degree-0 cohomology short complex.
  have hmono0 : Mono ((shiftUpShortComplex A).map
      (Rep.resFunctor H.subtype ⋙ groupCohomology.functor k H 0)).f := by
    rw [ShortComplex.map_comp, ShortComplex.map_f, groupCohomology.functor_map]
    exact groupCohomology.mono_map_0_of_mono _
  have hexact0 : ((shiftUpShortComplex A).map
      (Rep.resFunctor H.subtype ⋙ groupCohomology.functor k H 0)).Exact := by
    rw [ShortComplex.map_comp]
    exact groupCohomology.mapShortComplex₂_exact hSE 0
  -- Identify the `forget₂`-image of the invariants short complex with the
  -- degree-0 cohomology short complex via `resH0NatIso`.
  have hmapeq : (shiftUpInvariantsShortComplex A H).map F
      = (shiftUpShortComplex A).map (Rep.quotientToInvariantsFunctor k H ⋙ F) := by
    rw [show shiftUpInvariantsShortComplex A H
        = (shiftUpShortComplex A).map (Rep.quotientToInvariantsFunctor k H) from rfl,
      ← ShortComplex.map_comp]
  let e : (shiftUpShortComplex A).map
        (Rep.resFunctor H.subtype ⋙ groupCohomology.functor k H 0)
      ≅ (shiftUpShortComplex A).map (Rep.quotientToInvariantsFunctor k H ⋙ F) :=
    (shiftUpShortComplex A).mapNatIso (resH0NatIso H)
  refine ⟨?_, ?_⟩
  · -- Reflect `mono_f` through the faithful functor `F`.
    have hmono_target : Mono ((shiftUpShortComplex A).map
        (Rep.quotientToInvariantsFunctor k H ⋙ F)).f := by
      have := hmono0
      have : IsIso e.hom.τ₂ := inferInstance
      have : IsIso e.hom.τ₁ := inferInstance
      have heq : ((shiftUpShortComplex A).map
            (Rep.quotientToInvariantsFunctor k H ⋙ F)).f
          = inv e.hom.τ₁ ≫ (((shiftUpShortComplex A).map
            (Rep.resFunctor H.subtype ⋙ groupCohomology.functor k H 0)).f ≫ e.hom.τ₂) := by
        rw [IsIso.eq_inv_comp]; exact e.hom.comm₁₂
      rw [heq]
      infer_instance
    have hMmono : Mono ((shiftUpInvariantsShortComplex A H).map F).f := by
      rw [hmapeq]; exact hmono_target
    rw [ShortComplex.map_f] at hMmono
    exact F.mono_of_mono_map hMmono
  · -- Reflect exactness through the faithful functor `F`.
    rw [← ShortComplex.exact_map_iff_of_faithful (shiftUpInvariantsShortComplex A H) F,
      hmapeq]
    exact ShortComplex.exact_of_iso e hexact0

/-- **The `G/H` connecting map of the `H`-invariants dimension-shift SES.**
Applied to the short exact sequence of `G ⧸ H`-modules
```
0 → Aᴴ → (Ind_G A)ᴴ → (A₁)ᴴ → 0
```
(`shiftUpInvariantsShortComplex`, short exact by
`shiftUpInvariantsShortComplex_shortExact` under `H¹(H, A) = 0`), the long
exact sequence of `G ⧸ H`-cohomology yields the connecting homomorphism
```
δ_{G/H} : Hⁿ((A₁)ᴴ) → Hⁿ⁺¹(Aᴴ)
```
at each degree `n`. This is `groupCohomology.δ` for the invariants SES; it
is the `G/H`-level connecting map of the higher-degree transgression dimension
shift.

The vanishing hypothesis `H¹(H, A) = 0` is carried EXACTLY — it is what makes
the invariants SES short exact, hence what makes this connecting map defined. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); foundations:dim-shift
noncomputable def shiftUpInvariants_δ
    (hvanish : CategoryTheory.Limits.IsZero (groupCohomology (Rep.res H.subtype A) 1))
    (n : ℕ) :
    groupCohomology (shiftUpInvariantsShortComplex A H).X₃ n ⟶
      groupCohomology (shiftUpInvariantsShortComplex A H).X₁ (n + 1) :=
  groupCohomology.δ (shiftUpInvariantsShortComplex_shortExact A H hvanish) n (n + 1) rfl

/-- **`δ_{G/H}` is an isomorphism in the vanishing range.** For every `n ≥ 1`
the connecting map
```
δ_{G/H} : Hⁿ((A₁)ᴴ) → Hⁿ⁺¹(Aᴴ)
```
is an isomorphism, because the middle term `(Ind_G A)ᴴ` of the invariants SES is
`G ⧸ H`-induced (`TateCohomology.isInduced_quotientToInvariants_ind`), hence
acyclic: `Hⁱ(G ⧸ H, (Ind_G A)ᴴ) = 0` for every `i ≥ 1`
(`isZero_groupCohomology_of_isInduced`). Exactness of the long exact sequence at
the two neighbouring `(Ind_G A)ᴴ`-terms then forces `δ_{G/H}` to be both mono
and epi (`groupCohomology.isIso_δ_of_isZero`). This mirrors `shiftUp_δ_iso`
(`CFT/Foundations/DimensionShift.lean`) over the quotient group `G ⧸ H`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); foundations:dim-shift
lemma isIso_shiftUpInvariants_δ
    (hvanish : CategoryTheory.Limits.IsZero (groupCohomology (Rep.res H.subtype A) 1))
    (n : ℕ) (hn : 0 < n) :
    CategoryTheory.IsIso (shiftUpInvariants_δ A H hvanish n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  -- `(Ind_G A)ᴴ = (shiftUpInvariantsShortComplex A H).X₂` is `G ⧸ H`-induced.
  have hind : IsInduced ((shiftUpInvariantsShortComplex A H).X₂) :=
    isInduced_quotientToInvariants_ind A H
  exact groupCohomology.isIso_δ_of_isZero
    (shiftUpInvariantsShortComplex_shortExact A H hvanish) (m + 1)
    (isZero_groupCohomology_of_isInduced hind m)
    (isZero_groupCohomology_of_isInduced hind (m + 1))

/-- **Naturality of the inflation coefficient lift.** For a morphism `ψ : X ⟶ Y`
of `G`-modules, the coefficient inclusion `Xᴴ ↪ X` (`quotientToInvariants_lift`)
commutes with `ψ` and its `G ⧸ H`-invariants image `ψ^H`. This is the Rep-level
square that turns the coefficient lifts into a morphism of the two short exact
sequences fed to `map_comm_δ` below (both `f` and `g` compatibility instances). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coefficient lift is natural
lemma quotientToInvariants_lift_naturality {X Y : Rep k G} (ψ : X ⟶ Y) :
    (Rep.resFunctor (QuotientGroup.mk' H)).map
          ((Rep.quotientToInvariantsFunctor k H).map ψ)
        ≫ Rep.ofHom (Y.ρ.quotientToInvariants_lift H)
      = Rep.ofHom (X.ρ.quotientToInvariants_lift H) ≫ ψ := by
  apply Rep.hom_ext
  ext x
  rfl

/-- **Inflation commutes with the dimension-shift connecting maps across
`G ↠ G/H`.** For the invariants SES `shiftUpInvariantsShortComplex A H` at the
`G ⧸ H`-level and the defining SES `shiftUpShortComplex A` at the `G`-level, the
`G ⧸ H`-connecting map `δ_{G/H}` (`shiftUpInvariants_δ`) followed by inflation
equals inflation of `A₁ = shiftUp A` followed by the `G`-connecting map. This is
the load-bearing naturality square feeding the `inf ∘ tg = 0` composite of
`tgInfComplexHigher`.

Inflation is `groupCohomology.map (QuotientGroup.mk' H) (…)`, so the square is a
direct instance of the general cross-group `δ`-naturality `map_comm_δ` along
`f = QuotientGroup.mk' H : G →* G ⧸ H`: the two SES's assemble into a morphism of
short exact sequences via the coefficient lifts (naturality
`quotientToInvariants_lift_naturality`), and `groupCohomology.map (mk' H) (lift)`
is exactly `inf`. The vanishing hypothesis `hvanish1` is carried EXACTLY — it is
what makes the `G ⧸ H`-invariants SES short exact. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); foundations:dim-shift
lemma inf_shiftUpInvariants_δ
    (hvanish1 : CategoryTheory.Limits.IsZero
      (groupCohomology (Rep.res H.subtype A) 1)) (n : ℕ) :
    shiftUpInvariants_δ A H hvanish1 n ≫ inf A H (n + 1)
      = inf (shiftUp A) H n
          ≫ groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl :=
  (map_comm_δ (QuotientGroup.mk' H)
    (shiftUpInvariantsShortComplex_shortExact A H hvanish1)
    (shiftUpShortComplex_shortExact A)
    (Rep.ofHom ((shiftUpShortComplex A).X₁.ρ.quotientToInvariants_lift H))
    (Rep.ofHom ((shiftUpShortComplex A).X₂.ρ.quotientToInvariants_lift H))
    (Rep.ofHom ((shiftUpShortComplex A).X₃.ρ.quotientToInvariants_lift H))
    (quotientToInvariants_lift_naturality H (shiftUpShortComplex A).f)
    (quotientToInvariants_lift_naturality H (shiftUpShortComplex A).g)
    n (n + 1) rfl).symm

/-! ### The degree-`n` transgression map via dimension shift

Assembling the pieces above into the higher-degree transgression
```
tg_n : Hⁿ(H, A)^{G/H} = (conjQuotientRepresentation A H n).invariants
         → Hⁿ⁺¹(G/H, Aᴴ) = groupCohomology (A.quotientToInvariants H) (n+1),
```
defined by recursion on `n` (blueprint.tex `foundations:inf-res`, Prop. 1.29).
The load-bearing vanishing hypothesis `Hⁱ(H, A) = 0` for `1 ≤ i ≤ n-1` is
carried EXACTLY. -/

/-- **Degree-`n` transgression map** (blueprint.tex `foundations:inf-res`,
Prop. 1.29). For `n ≥ 1`, under the vanishing hypothesis `Hⁱ(H, A) = 0`
(`1 ≤ i ≤ n-1`), the transgression
```
tg_n : (conjQuotientRepresentation A H n).invariants →ₗ[k]
          Hⁿ⁺¹(G/H, Aᴴ)
```
is defined by recursion on `n`:
* `n = 1`: it is the degree-1 transgression `TateCohomology.transgression A H`
  (see `transgressionHigher_one`);
* `n = m + 2`: it is the composite of
  1. the invariants dimension-shift iso
     `(conjQuotientRepresentation A H (m+2)).invariants ≃ₗ[k]
      (conjQuotientRepresentation (shiftUp A) H (m+1)).invariants`
     (`conjInvariantsDimShiftEquiv`);
  2. the degree-`(m+1)` transgression for `A₁ = shiftUp A`, whose shifted
     vanishing hypothesis `Hⁱ(H, A₁) = 0` (`1 ≤ i ≤ m`) follows from
     `Hⁱ⁺¹(H, A) = 0` via the `H`-level dimension-shift iso `shiftUp_δ_iso`;
  3. the `G/H` connecting isomorphism
     `δ_{G/H} : Hᵐ⁺²((A₁)ᴴ) → Hᵐ⁺³(Aᴴ)` (`shiftUpInvariants_δ`, iso by
     `isIso_shiftUpInvariants_δ`).

The vanishing hypothesis is threaded EXACTLY: it makes the invariants SES short
exact (`shiftUpInvariantsShortComplex_shortExact`) at each step and forces the
shifted hypothesis for the recursive call. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — degree-n transgression
noncomputable def transgressionHigher (A : Rep k G) (H : Subgroup G) [H.Normal] :
    (n : ℕ) → (_hn : 1 ≤ n) →
    (_hvanish : ∀ i, 1 ≤ i → i ≤ n - 1 →
      CategoryTheory.Limits.IsZero (groupCohomology (Rep.res H.subtype A) i)) →
    (conjQuotientRepresentation A H n).invariants →ₗ[k]
      groupCohomology (A.quotientToInvariants H) (n + 1)
  | 0, hn, _ => absurd hn (by omega)
  | 1, _, _ => transgression A H
  | (m + 2), _, hvanish =>
      have hvanish1 : CategoryTheory.Limits.IsZero
          (groupCohomology (Rep.res H.subtype A) 1) :=
        hvanish 1 (by omega) (by omega)
      have hvanish' : ∀ i, 1 ≤ i → i ≤ (m + 1) - 1 →
          CategoryTheory.Limits.IsZero
            (groupCohomology (Rep.res H.subtype (shiftUp A)) i) := by
        intro i hi1 hi2
        have hiso : IsIso (groupCohomology.δ (shiftUpShortComplex_res_shortExact A H)
            i (i + 1) rfl) := shiftUp_δ_iso A H i (by omega)
        exact (hvanish (i + 1) (by omega) (by omega)).of_iso
          (@asIso _ _ _ _ (groupCohomology.δ (shiftUpShortComplex_res_shortExact A H)
            i (i + 1) rfl) hiso)
      (shiftUpInvariants_δ A H hvanish1 (m + 2)).hom ∘ₗ
        (transgressionHigher (shiftUp A) H (m + 1) (by omega) hvanish' ∘ₗ
          (conjInvariantsDimShiftEquiv A H (m + 1) (by omega)).toLinearMap)
  termination_by n => n

/-- **`transgressionHigher` at `n = 1` is the degree-1 transgression.**
(blueprint.tex `foundations:inf-res`, Prop. 1.29.) -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — tg₁ agreement
theorem transgressionHigher_one (A : Rep k G) (H : Subgroup G) [H.Normal]
    (hn : 1 ≤ 1)
    (hvanish : ∀ i, 1 ≤ i → i ≤ 1 - 1 →
      CategoryTheory.Limits.IsZero (groupCohomology (Rep.res H.subtype A) i)) :
    transgressionHigher A H 1 hn hvanish = transgression A H := by
  rw [transgressionHigher]

end InvariantsShortComplex

/-! ## Exactness at `H¹(H, A)^{G/H}`: `im(res) = ker(tg)`

The corestricted restriction `resToInvariants : H¹(G, A) →ₗ[k] H¹(H, A)^{G/H}`
and the transgression `tg : H¹(H, A)^{G/H} →ₗ[k] H²(G/H, Aᴴ)` assemble into a
short complex, and the blueprint's Prop. 1.29 asserts exactness at the middle
term `H¹(H, A)^{G/H}`, i.e. `im(resToInvariants) = ker(tg)`. -/

section ResTg

open groupCohomology

variable (A : Rep k G) (H : Subgroup G) [H.Normal]

/-- **Zero composition of the res/tg short complex.** The transgression of a
*restricted* class vanishes: `tg (resToInvariants x) = 0` for every
`x : H¹(G, A)`.

Blueprint proof: a restricted class is represented, on `H`, by the restriction
`xH := X|_H` of a genuine `G`-`1`-cocycle `X` representing `x`. Taking the
transgression datum with `y₀ γ := X (s γ)` (a valid datum, forced by the
cocycle identity of `X`), the extended cochain `y` equals `X` itself, so
`∂y = ∂X = 0`; hence the `G/H`-`2`-cocycle `c` is identically zero and its class
`tg (resToInvariants x)` vanishes. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — tg ∘ res = 0
theorem transgression_resToInvariants (x : groupCohomology A 1) :
    transgression A H (resToInvariants A H x) = 0 := by
  -- a genuine `G`-cocycle `X` representing `x`
  obtain ⟨X, hX⟩ := (ModuleCat.epi_iff_surjective (H1π A)).1 inferInstance x
  -- Reduce to the explicit raw-transgression class through the `rfl`-API lemma
  -- `transgression_apply` (the intended unfolding point of `transgression`),
  -- rather than unfolding the definition here.
  rw [transgression_apply]
  set s := transgressionSection H with hsdef
  set hs := transgressionSection_spec H with hsspec
  set hs1 := transgressionSection_one H with hs1def
  set ξ := resToInvariants A H x with hξdef
  set hdatum := exists_transgression_datum s hs hs1 ξ with hddef
  -- The restricted cocycle `xH := X|_H`.
  have hxHmem : (fun τ : H => (X : G → A.V) (τ : G))
      ∈ cocycles₁ (Rep.res H.subtype A) := by
    rw [mem_cocycles₁_iff]
    intro a b
    change (X : G → A.V) ((a : G) * (b : G))
        = (Rep.res H.subtype A).ρ a ((X : G → A.V) (b : G)) + (X : G → A.V) (a : G)
    rw [(mem_cocycles₁_iff (X : G → A.V)).1 X.2 (a : G) (b : G)]
    rfl
  set xH : cocycles₁ (Rep.res H.subtype A) := ⟨_, hxHmem⟩ with hxHdef
  set y₀ : G ⧸ H → A.V := fun γ => (X : G → A.V) (s γ) with hy₀def
  -- `H1π xH = ξ.val = (res A H 1) x`.
  have hHval : H1π (Rep.res H.subtype A) xH = (res A H 1).hom x := by
    rw [← hX,
      show res A H 1 = groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 from rfl,
      groupCohomology.H1π_comp_map_apply]
    congr 1
  -- classes of the chosen and constructed data agree
  have hcohom : H1π (Rep.res H.subtype A) hdatum.choose
      = H1π (Rep.res H.subtype A) xH := by
    rw [hdatum.choose_spec.choose_spec.1]
    exact hHval.symm
  -- the constructed datum satisfies the defining relation
  have hrel : DefiningRelation s xH y₀ := by
    intro σ τ
    set sγ := s (QuotientGroup.mk' H σ) with hsγ
    simp only [hxHdef, cocycles₁.coe_mk (A := Rep.res H.subtype A), hy₀def, conjH_coe, ← hsγ]
    have hc := (mem_cocycles₁_iff (X : G → A.V)).1 X.2
    have key : (X : G → A.V) ((τ : G) * sγ)
        = (X : G → A.V) (sγ * ((sγ)⁻¹ * (τ : G) * sγ)) := by
      congr 1; group
    rw [hc (τ : G) sγ, hc sγ ((sγ)⁻¹ * (τ : G) * sγ)] at key
    rw [sub_eq_sub_iff_add_eq_add]
    exact key.symm
  -- swap the chosen datum for the constructed one
  rw [rawTransgression_repr_indep s hs hdatum.choose hdatum.choose_spec.choose
    s hs xH y₀ hcohom hdatum.choose_spec.choose_spec.2.2 hrel]
  -- the extended cochain equals `X`
  have hy : ∀ σ : G, extendedCochain s hs xH y₀ σ = (X : G → A.V) σ := by
    intro σ
    rw [extendedCochain_apply]
    set sγ := s (QuotientGroup.mk' H σ) with hsγ
    simp only [hxHdef, cocycles₁.coe_mk (A := Rep.res H.subtype A), hy₀def, secTau_coe, ← hsγ]
    have hcyc := (mem_cocycles₁_iff (X : G → A.V)).1 X.2 sγ ((sγ)⁻¹ * σ)
    rw [show sγ * ((sγ)⁻¹ * σ) = σ from by group] at hcyc
    rw [hcyc]; abel
  -- hence `∂y = 0`
  have hpc : ∀ p : G × G, partialCoboundary s hs xH y₀ p = 0 := by
    rintro ⟨σ₁, σ₂⟩
    rw [partialCoboundary_apply, hy, hy, hy,
      (mem_cocycles₁_iff (X : G → A.V)).1 X.2 σ₁ σ₂]
    abel
  -- and the `G/H`-cocycle `c` is identically zero
  have hqc : (⟨quotientCocycle s hs xH y₀ hrel,
      quotientCocycle_mem s hs xH y₀ hrel⟩ : cocycles₂ (A.quotientToInvariants H)) = 0 := by
    apply Subtype.ext
    funext p
    apply Subtype.ext
    dsimp only [quotientCocycle, ZeroMemClass.coe_zero, Pi.zero_apply]
    exact hpc _
  rw [rawTransgression, hqc, map_zero]

/-- The short complex
```
H¹(G, A) --resToInvariants--> H¹(H, A)^{G/H} --tg--> H²(G/H, Aᴴ)
```
around the middle term `H¹(H, A)^{G/H}` of the five-term inflation–restriction
sequence. The first map is `TateCohomology.resToInvariants` (corestriction of
`res` into the `G/H`-invariants, as a `ModuleCat` morphism), the second is the
transgression `TateCohomology.transgression`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — the res/tg short complex
noncomputable def resTgComplex : ShortComplex (ModuleCat k) :=
  ShortComplex.mk
    (ModuleCat.ofHom (resToInvariants A H) :
      groupCohomology A 1 ⟶
        ModuleCat.of k (conjQuotientRepresentation A H 1).invariants)
    (ModuleCat.ofHom (transgression A H) :
      ModuleCat.of k (conjQuotientRepresentation A H 1).invariants ⟶
        groupCohomology (A.quotientToInvariants H) 2)
    (by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      simp only [ModuleCat.hom_comp, ModuleCat.hom_zero,
        LinearMap.comp_apply, LinearMap.zero_apply]
      exact transgression_resToInvariants A H x)

-- blueprint.tex foundations:inf-res (Prop. 1.29) — im res = ker tg
open QuotientGroup in
/-- **Exactness at `H¹(H, A)^{G/H}`** of the five-term inflation–restriction
sequence: `im(resToInvariants) = ker(tg)`. This is the degree-1 middle-term half
of blueprint.tex `\label{foundations:inf-res}` (Prop. 1.29). -/
theorem resTgComplex_exact : (resTgComplex A H).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro ξ hg
  -- `g ξ = 0` is exactly the vanishing of the raw transgression class: the
  -- `ShortComplex.mk` projection is `change`d away, and the transgression map is
  -- rewritten through its `rfl`-API lemma `transgression_apply` (the intended
  -- unfolding point of `transgression`), not unfolded here.
  change transgression A H ξ = 0 at hg
  rw [transgression_apply A H ξ] at hg
  -- Fixed normalised section and the chosen transgression datum of `ξ`.
  set s := transgressionSection H with hsdef
  set hs := transgressionSection_spec H with hsspec
  set hs1 := transgressionSection_one H with hs1def
  set hdatum := exists_transgression_datum s hs hs1 ξ with hddef
  -- Fold the section data of `hg` back into those local abbreviations (a
  -- `zetaDelta` step on let-bound locals: no constant is unfolded here).
  change rawTransgression s hs hdatum.choose hdatum.choose_spec.choose
      hdatum.choose_spec.choose_spec.2.2 = 0 at hg
  -- So the `G/H`-2-cocycle `c` is a coboundary `∂z`, `z : G/H → Aᴴ`.
  rw [rawTransgression, groupCohomology.H2π_eq_zero_iff, coboundaries₂,
    LinearMap.mem_range] at hg
  obtain ⟨z, hz⟩ := hg
  -- Coercion of the `G/H`-action on invariants down to `A`.
  have hval : ∀ (σ : G) (w : (A.quotientToInvariants H).V),
      ((A.ρ.quotientToInvariants H) (mk' H σ) w).val = A.ρ σ (w : A.V) := fun _ _ => rfl
  -- The inflation `σ ↦ ↑(z (σH))` of `z` cobounds `∂y` on the nose.
  have hinfz : ∀ a b : G,
      A.ρ a (↑(z (mk' H b)) : A.V) - (↑(z (mk' H (a * b))) : A.V) + (↑(z (mk' H a)) : A.V)
        = partialCoboundary s hs hdatum.choose hdatum.choose_spec.choose (a, b) := by
    intro a b
    have hzab := congrFun hz (mk' H a, mk' H b)
    have hmul : mk' H a * mk' H b = mk' H (a * b) := (map_mul _ _ _).symm
    have hcoe := congrArg (fun w : (A.quotientToInvariants H).V => (w : A.V)) hzab
    simp only [d₁₂_hom_apply, hval, Submodule.coe_add, Submodule.coe_sub, hmul,
      cocycles₂.coe_mk,
      quotientCocycle_inflation s hs hdatum.choose hdatum.choose_spec.choose
        hdatum.choose_spec.choose_spec.2.2 a b] at hcoe
    exact hcoe
  -- `y(1) = 0`, hence `∂y(1,1) = 0`, hence `↑(z 1) = 0`.
  have he1 : extendedCochain s hs hdatum.choose hdatum.choose_spec.choose 1 = 0 := by
    have h := extendedCochain_coe_mem s hs hdatum.choose hdatum.choose_spec.choose hs1
      hdatum.choose_spec.choose_spec.2.1 (1 : H)
    simpa using h.trans (cocycles₁_map_one hdatum.choose)
  have hP11 : partialCoboundary s hs hdatum.choose hdatum.choose_spec.choose (1, 1) = 0 := by
    rw [partialCoboundary_apply, mul_one, he1]
    simp
  have hz1 : (↑(z (1 : G ⧸ H)) : A.V) = 0 := by
    have h := hinfz 1 1
    rw [hP11] at h
    simpa [map_one, Module.End.one_apply] using h
  -- The corrected global 1-cochain `X σ = y σ − ↑(z (σH))` is a genuine `G`-1-cocycle.
  have hXmem : (fun σ => extendedCochain s hs hdatum.choose hdatum.choose_spec.choose σ
      - (↑(z (mk' H σ)) : A.V)) ∈ cocycles₁ A := by
    rw [mem_cocycles₁_iff]
    intro a b
    have hP := partialCoboundary_apply s hs hdatum.choose hdatum.choose_spec.choose a b
    have hI := hinfz a b
    have key := hI.trans hP
    rw [map_sub]
    linear_combination (norm := module) key
  set X : cocycles₁ A :=
    ⟨fun σ => extendedCochain s hs hdatum.choose hdatum.choose_spec.choose σ
      - (↑(z (mk' H σ)) : A.V), hXmem⟩ with hXdef
  -- Restrict `X` to `H`; on `H` it equals the chosen cocycle `hdatum.choose`.
  have hxXmem : (fun τ : H => (X : G → A.V) (τ : G))
      ∈ cocycles₁ (Rep.res H.subtype A) := by
    rw [mem_cocycles₁_iff]
    intro a b
    change (X : G → A.V) ((a : G) * (b : G))
        = (Rep.res H.subtype A).ρ a ((X : G → A.V) (b : G)) + (X : G → A.V) (a : G)
    rw [(mem_cocycles₁_iff (X : G → A.V)).1 X.2 (a : G) (b : G)]
    rfl
  set xX : cocycles₁ (Rep.res H.subtype A) := ⟨_, hxXmem⟩ with hxXdef
  have hxXeq : xX = hdatum.choose := by
    apply Subtype.ext
    funext τ
    change extendedCochain s hs hdatum.choose hdatum.choose_spec.choose (τ : G)
        - (↑(z (mk' H (τ : G))) : A.V) = hdatum.choose τ
    rw [extendedCochain_coe_mem s hs hdatum.choose hdatum.choose_spec.choose hs1
        hdatum.choose_spec.choose_spec.2.1 τ,
      show mk' H (τ : G) = 1 from (QuotientGroup.eq_one_iff _).2 τ.2, hz1, sub_zero]
  -- `res [X] = [X|_H] = ξ.val`, so `resToInvariants [X] = ξ`.
  have hres : (res A H 1).hom (H1π A X) = H1π (Rep.res H.subtype A) xX := by
    rw [show res A H 1 = groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 from rfl,
      groupCohomology.H1π_comp_map_apply]
    congr 1
  refine ⟨H1π A X, ?_⟩
  apply Subtype.ext
  change (res A H 1).hom (H1π A X) = (ξ : (conjQuotientRepresentation A H 1).invariants).val
  rw [hres, hxXeq]
  exact hdatum.choose_spec.choose_spec.1

end ResTg

/-! ## The full five-term inflation–restriction sequence (Prop. 1.29)

Bundling all four interior-term exactness facts of blueprint.tex
`\label{foundations:inf-res}` into a single reusable statement:
```
0 → H¹(G/H, Aᴴ) --inf--> H¹(G, A) --res--> H¹(H, A)^{G/H}
    --tg--> H²(G/H, Aᴴ) --inf--> H²(G, A)
```
-/

section FiveTerm

open groupCohomology CategoryTheory

variable (A : Rep k G) (H : Subgroup G) [H.Normal]

/-- **The five-term inflation–restriction exact sequence** of blueprint.tex
`\label{foundations:inf-res}` (Prop. 1.29). This packages the exactness of the
whole sequence
```
0 → H¹(G/H, Aᴴ) --inf--> H¹(G, A) --res--> H¹(H, A)^{G/H}
    --tg--> H²(G/H, Aᴴ) --inf--> H²(G, A)
```
as the conjunction of the four interior-term facts:
* injectivity of inflation at the left `0 →` (`groupCohomology.H1InfRes`);
* exactness at `H¹(G, A)`, i.e. `im(inf) = ker(res)` (`groupCohomology.H1InfRes_exact`);
* exactness at `H¹(H, A)^{G/H}`, i.e. `im(res) = ker(tg)` (`resTgComplex_exact`);
* exactness at `H²(G/H, Aᴴ)`, i.e. `im(tg) = ker(inf₂)` (`tgInfComplex_exact`).

The four maps are, in order, `inf … 1`, `res … 1` corestricted to the
`G/H`-invariants (`resToInvariants`), `transgression`, and `inf … 2`; the two
short complexes carrying the interior maps are `resTgComplex` and
`tgInfComplex`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — full five-term sequence
theorem fiveTermInfRes_exact :
    Mono (groupCohomology.H1InfRes A H).f ∧
      (groupCohomology.H1InfRes A H).Exact ∧
        (resTgComplex A H).Exact ∧
          (tgInfComplex A H).Exact :=
  ⟨inferInstance, groupCohomology.H1InfRes_exact A H,
    resTgComplex_exact A H,
    tgInfComplex_exact A H⟩

end FiveTerm

/-! ## The degree-`n` inflation–restriction exact sequence (Prop. 1.29)

The higher-degree five-term inflation–restriction sequence of blueprint.tex
`\label{foundations:inf-res}` (Prop. 1.29). Fix `n ≥ 1`; under the vanishing
hypothesis `Hⁱ(H, A) = 0` for `1 ≤ i ≤ n-1`, the sequence
```
0 → Hⁿ(G/H, Aᴴ) --inf--> Hⁿ(G, A) --res--> Hⁿ(H, A)^{G/H}
    --tg--> Hⁿ⁺¹(G/H, Aᴴ) --inf--> Hⁿ⁺¹(G, A)
```
is exact. This section states the maps and the four interior-term exactness
facts; every proof is deferred to `foundations-15-3-3`.

The vanishing hypothesis `hvanish : Hⁱ(H, A) = 0 (1 ≤ i ≤ n-1)` is carried
EXACTLY as a parameter of every statement — it is required to construct the
degree-`n` transgression `TateCohomology.transgressionHigher`.
-/

section FiveTermHigher

open groupCohomology CategoryTheory

variable (A : Rep k G) (H : Subgroup G) [H.Normal]

/-- **`G/H`-invariance of the image of `resⁿ`** (`foundations:conj` triviality
clause of Prop. 1.29), degree-`n` analog of `TateCohomology.res_mem_invariants`:
for every class `x : Hⁿ(G, A)` the restricted class `resⁿ x` is fixed by the
`G/H`-action, i.e. it lies in `(conjQuotientRepresentation A H n).invariants`.
Elementwise form of `res_comp_conjEndo` (which is already general in `n`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); foundations:conj (Prop. 1.18)
theorem res_mem_invariantsHigher (n : ℕ) (x : groupCohomology A n) :
    (res A H n).hom x ∈ (conjQuotientRepresentation A H n).invariants := by
  -- Degree-`n` copy of `res_mem_invariants`: `res_comp_conjEndo` is already
  -- general in `n`, so the same elementwise argument works verbatim.
  rw [Representation.mem_invariants]
  intro g
  induction g using QuotientGroup.induction_on with
  | H σ =>
    rw [conjQuotientRepresentation_mk]
    have h := congrArg
      (fun m : groupCohomology A n ⟶ groupCohomology (Rep.res H.subtype A) n => m.hom x)
      (res_comp_conjEndo A H σ n)
    simpa using h

/-- **Corestriction of `resⁿ` to the `G/H`-invariants**
(`resToInvariantsHigher : Hⁿ(G, A) →ₗ[k] Hⁿ(H, A)^{G/H}`), the degree-`n`
analog of `TateCohomology.resToInvariants`, obtained from `res A H n` by
`res_mem_invariantsHigher`. This is the middle map `res` of the degree-`n`
five-term inflation–restriction sequence, landing in its true target, the
`G/H`-invariants domain `(conjQuotientRepresentation A H n).invariants`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
@[implicit_reducible]
noncomputable def resToInvariantsHigher (n : ℕ) :
    groupCohomology A n →ₗ[k] (conjQuotientRepresentation A H n).invariants where
  toFun x := ⟨(res A H n).hom x, res_mem_invariantsHigher A H n x⟩
  map_add' x y := by
    apply Subtype.ext
    simp
  map_smul' c x := by
    apply Subtype.ext
    simp

/-- **Underlying value of `resToInvariantsHigher`**: the corestricted restriction
is `resⁿ` on underlying classes. -/
@[simp] lemma resToInvariantsHigher_apply_val (n : ℕ) (x : groupCohomology A n) :
    (resToInvariantsHigher A H n x).val = (res A H n).hom x := rfl

/-- **`resToInvariantsHigher` at `n = 1` is the degree-1 corestriction.** Both
are the corestriction of `res A H 1` into `(conjQuotientRepresentation A H 1)`'s
invariants; they differ only in the (propositional) membership proof, hence are
definitionally equal. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — res corestriction agreement
theorem resToInvariantsHigher_one :
    resToInvariantsHigher A H 1 = resToInvariants A H := rfl

/-- **Map along the trivial homomorphism vanishes in positive degree.** For any
coefficient morphism `φ`, the map on `Hⁿ⁺¹` induced by the trivial homomorphism
`1 : M →* L` is zero, because it factors through the cohomology of the
subsingleton group `PUnit`, which is a zero object in positive degrees
(`isZero_groupCohomology_succ_of_subsingleton`). This is the general-degree
analog of Mathlib's degree-1 `groupCohomology.map₁_one`, used for `res ∘ inf = 0`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — trivial-hom map is zero in Hⁿ⁺¹
theorem map_one_succ_eq_zero {L M : Type u} [Group L] [Group M]
    {A' : Rep k L} {B' : Rep k M} (φ : Rep.res (1 : M →* L) A' ⟶ B') (n : ℕ) :
    groupCohomology.map (1 : M →* L) φ (n + 1) = 0 := by
  -- Factor `1 = (1 : PUnit →* L).comp (1 : M →* PUnit)` through `PUnit`.
  have h0 : groupCohomology.map (1 : PUnit →* L)
      (𝟙 (Rep.res (1 : PUnit →* L) A')) (n + 1) = 0 :=
    (isZero_groupCohomology_succ_of_subsingleton _ _).eq_zero_of_tgt _
  have key := groupCohomology.map_comp (1 : PUnit →* L) (1 : M →* PUnit)
    (𝟙 (Rep.res (1 : PUnit →* L) A')) φ (n + 1)
  rw [h0, CategoryTheory.Limits.zero_comp] at key
  exact key

/-- The short complex
```
Hⁿ(G/H, Aᴴ) --inf--> Hⁿ(G, A) --res--> Hⁿ(H, A)^{G/H}
```
around the term `Hⁿ(G, A)` of the degree-`n` five-term inflation–restriction
sequence. The first map is `TateCohomology.inf … n`, the second is
`resToInvariantsHigher` (corestriction of `resⁿ` into the `G/H`-invariants). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — degree-n inf/res complex
@[implicit_reducible]
noncomputable def infResComplexHigher (n : ℕ) (hn : 1 ≤ n)
    (hvanish : ∀ i, 1 ≤ i → i ≤ n - 1 →
      CategoryTheory.Limits.IsZero (groupCohomology (Rep.res H.subtype A) i)) :
    ShortComplex (ModuleCat k) :=
  ShortComplex.mk
    (inf A H n :
      groupCohomology (A.quotientToInvariants H) n ⟶ groupCohomology A n)
    (ModuleCat.ofHom (resToInvariantsHigher A H n) :
      groupCohomology A n ⟶
        ModuleCat.of k (conjQuotientRepresentation A H n).invariants)
    (by
      -- `res ∘ inf = 0`: since `inf ≡ map (mk' H)` and `res ≡ map H.subtype`, the
      -- composite is `map ((mk' H).comp H.subtype) = map 1`, which vanishes in
      -- positive degree by `map_one_succ_eq_zero`.
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hz : inf A H (m + 1) ≫ res A H (m + 1) = 0 := by
        rw [inf, res, ← groupCohomology.map_comp,
          groupCohomology.congr (QuotientGroup.mk'_comp_subtype H)
            (fun f φ => groupCohomology.map f φ (m + 1)),
          map_one_succ_eq_zero]
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      apply Subtype.ext
      change (res A H (m + 1)).hom ((inf A H (m + 1)).hom x) = (0 : groupCohomology _ _)
      have hx : (inf A H (m + 1) ≫ res A H (m + 1)).hom x
          = (0 : groupCohomology _ _ ⟶ groupCohomology _ _).hom x := by rw [hz]
      simpa using hx)

/-- **Restriction/δ dimension-shift compatibility square** (blueprint.tex
`\label{foundations:inf-res}`, Prop. 1.29): the corestricted restriction
`resToInvariantsHigher` commutes with the `G`-level and `G/H`-invariants
dimension-shift isomorphisms. For `n ≥ 1`, the square
```
Hⁿ⁺¹(G, A) --resToInvariantsHigher (n+1)--> Hⁿ⁺¹(H, A)^{G/H}
  ↑ δ_G (iso)                                 ↓ conjInvariantsDimShiftEquiv (iso)
Hⁿ(G, A₁)  --resToInvariantsHigher n-------> Hⁿ(H, A₁)^{G/H}
```
commutes, where `A₁ = shiftUp A`. Stated forward (feeding a source class
`y : Hⁿ(G, A₁)` through the `G`-level connecting iso
`dG := groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n+1)`), this reads
```
conjInvariantsDimShiftEquiv (resToInvariantsHigher A H (n+1) (dG y))
  = resToInvariantsHigher (shiftUp A) H n y.
```
The square commutes because restriction is a change-of-group map compatible with
the connecting maps `δ` of `shiftUpShortComplex A` over `G` and its
`H`-restriction over `H` (`res_comm_δ`: `res ∘ δ_G = δ_H ∘ res`, both isos here
by `shiftUp_δ_iso`/`shiftUp_δ_G_iso`), and `conjInvariantsDimShiftEquiv` is
precisely the corestriction of that `H`-level `δ⁻¹` into the `G/H`-invariants;
taking underlying values through the invariants inclusion reduces the claim to
the `res`/`δ_H` square. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — res/δ dimension-shift square
theorem conjInvariantsDimShiftEquiv_resToInvariantsHigher (n : ℕ) (hn : 0 < n)
    (y : groupCohomology (shiftUp A) n) :
    (conjInvariantsDimShiftEquiv A H n hn) (resToInvariantsHigher A H (n + 1)
        ((groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl).hom y))
      = resToInvariantsHigher (shiftUp A) H n y := by
  -- Single-step dimension-shift connecting maps as clean-typed `let`s so their
  -- `IsIso` witnesses (and `inv d`) resolve by exact match.
  let d : groupCohomology (Rep.res H.subtype (shiftUp A)) n
        ⟶ groupCohomology (Rep.res H.subtype A) (n + 1) :=
    groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) n (n + 1) rfl
  let dG : groupCohomology (shiftUp A) n ⟶ groupCohomology A (n + 1) :=
    groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl
  have hd : IsIso d := shiftUp_δ_iso A H n hn
  have hdG : IsIso dG := shiftUp_δ_G_iso A n hn
  -- `res ∘ δ = δ ∘ res` (unconditional group-changing δ-naturality).
  have square : res (shiftUp A) H n ≫ d = dG ≫ res A H (n + 1) :=
    res_comm_δ (shiftUpShortComplex_shortExact A) H n (n + 1) rfl
  -- Cancel `d` on the `H`-side: `δ_H⁻¹ ∘ resⁿ⁺¹ ∘ δ_G = resⁿ`.
  have square' : dG ≫ res A H (n + 1) ≫ inv d = res (shiftUp A) H n := by
    rw [← Category.assoc, ← square, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  -- Take underlying values through the invariants inclusion.
  apply Subtype.ext
  have hval := congrArg (fun φ => φ.hom y) square'
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hval
  rw [conjInvariantsDimShiftEquiv_apply_val, resToInvariantsHigher_apply_val,
    resToInvariantsHigher_apply_val]
  with_implicit exact hval

-- `Rep.quotientToInvariantsFunctor` is `@[implicit_reducible]` upstream (Mathlib v4.36); seal retired.
/-- **Recursion equation for `transgressionHigher` at `n = m + 2`.**
Unfolds the `noncomputable def TateCohomology.transgressionHigher` on its
`m + 2` branch, exposing the degree-`(m+2)` transgression for `A` as the
dimension-shift composite: the `G/H`-connecting iso
`shiftUpInvariants_δ` (in degree `m + 2`), the degree-`(m+1)` transgression for
the shifted module `shiftUp A`, and the `H`-level dimension-shift equivalence
`conjInvariantsDimShiftEquiv`.

The vanishing hypotheses on the right are pinned down EXACTLY as the definition
derives them: `hvanish 1 _ _` for the base vanishing `H¹(H, A) = 0` feeding
`shiftUpInvariants_δ`, and the shifted hypothesis `Hⁱ(H, shiftUp A) = 0`
(`1 ≤ i ≤ m`) obtained from `hvanish (i+1)` via the `H`-level dimension-shift iso
`shiftUp_δ_iso` (`shiftUpShortComplex_res_shortExact`), matching the internal
`hvanish'`. The assembly task can `rw` with this to turn the degree-`(m+2)`
complexes for `A` into the degree-`(m+1)` complexes for `shiftUp A` composed with
the connecting isomorphisms. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — tgₙ recursion, n = m+2
theorem transgressionHigher_succ (m : ℕ) (hn : 1 ≤ m + 2)
    (hvanish : ∀ i, 1 ≤ i → i ≤ (m + 2) - 1 →
      CategoryTheory.Limits.IsZero (groupCohomology (Rep.res H.subtype A) i)) :
    transgressionHigher A H (m + 2) hn hvanish
      = (shiftUpInvariants_δ A H (hvanish 1 (by omega) (by omega)) (m + 2)).hom
          ∘ₗ (transgressionHigher (shiftUp A) H (m + 1) (by omega)
              (fun i hi1 hi2 => by
                have hiso : IsIso (groupCohomology.δ (shiftUpShortComplex_res_shortExact A H)
                    i (i + 1) rfl) := shiftUp_δ_iso A H i (by omega)
                exact (hvanish (i + 1) (by omega) (by omega)).of_iso
                  (@asIso _ _ _ _ (groupCohomology.δ (shiftUpShortComplex_res_shortExact A H)
                    i (i + 1) rfl) hiso)) ∘ₗ
            (conjInvariantsDimShiftEquiv A H (m + 1) (by omega)).toLinearMap) := by
  rw [transgressionHigher]

/-- **Pointwise recursion equation for `transgressionHigher` at `n = m + 2`.**
The elementwise form of `transgressionHigher_succ`: the degree-`(m+2)`
transgression of `x` is `shiftUpInvariants_δ` applied to the degree-`(m+1)`
transgression (for `shiftUp A`) of the dimension shift
`conjInvariantsDimShiftEquiv x`. Consumers `rw` with this instead of unfolding
the `∘ₗ` composite, whose middle object is spelled
`(shiftUpInvariantsShortComplex A H).X₃` on one side and
`(shiftUp A).quotientToInvariants H` on the other (so `LinearMap.comp_apply`
does not fire). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — tgₙ recursion, n = m+2, pointwise
theorem transgressionHigher_succ_apply (m : ℕ) (hn : 1 ≤ m + 2)
    (hvanish : ∀ i, 1 ≤ i → i ≤ (m + 2) - 1 →
      CategoryTheory.Limits.IsZero (groupCohomology (Rep.res H.subtype A) i))
    (x : (conjQuotientRepresentation A H (m + 2)).invariants) :
    transgressionHigher A H (m + 2) hn hvanish x
      = (shiftUpInvariants_δ A H (hvanish 1 (by omega) (by omega)) (m + 2)).hom
          (transgressionHigher (shiftUp A) H (m + 1) (by omega)
            (fun i hi1 hi2 => by
              have hiso : IsIso (groupCohomology.δ (shiftUpShortComplex_res_shortExact A H)
                  i (i + 1) rfl) := shiftUp_δ_iso A H i (by omega)
              exact (hvanish (i + 1) (by omega) (by omega)).of_iso
                (@asIso _ _ _ _ (groupCohomology.δ (shiftUpShortComplex_res_shortExact A H)
                  i (i + 1) rfl) hiso))
            (conjInvariantsDimShiftEquiv A H (m + 1) (by omega) x)) := by
  rw [transgressionHigher_succ]
  rfl

/-- **The easy inclusion `im(resⁿ) ⊆ ker(tgⁿ)`** (blueprint.tex
`\label{foundations:inf-res}`, Prop. 1.29): for every class `x : Hⁿ(G, A)`, the
degree-`n` transgression of its corestricted restriction vanishes,
`tgⁿ (resⁿ x) = 0`.

Proved by induction on `n`, mirroring the recursion defining
`transgressionHigher`:
* `n = 1`: `transgressionHigher_one` reduces `tg₁` to the degree-1 transgression
  `TateCohomology.transgression`, and `resToInvariantsHigher A H 1 = resToInvariants A H`
  definitionally, so the degree-1 fact `transgression_resToInvariants` applies.
* `n = m + 2`: `tgₙ` is `δ_{G/H} ∘ tg_{m+1}(A₁) ∘ conjInvariantsDimShiftEquiv`.
  The load-bearing naturality is `res_comm_δ` (`res ∘ δ = δ ∘ res`): it forces the
  `H`-level dimension-shift `conjInvariantsDimShiftEquiv` applied to `resⁿ x` to
  equal `res_{m+1}(A₁)` of the `G`-level dimension shift `δ_G⁻¹ x`, i.e.
  `conjInvariantsDimShiftEquiv (resToInvariantsHigher A H (m+2) x)`
  `= resToInvariantsHigher (shiftUp A) H (m+1) ((inv δ_G) x)`. The induction
  hypothesis at `A₁ = shiftUp A`, degree `m+1`, then kills the inner
  transgression, and `δ_{G/H}` is linear so `δ_{G/H} 0 = 0`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — im resⁿ ⊆ ker tgⁿ (tgⁿ ∘ resⁿ = 0)
theorem transgressionHigher_resToInvariantsHigher (H : Subgroup G) [H.Normal] :
    (A : Rep k G) → (n : ℕ) → (hn : 1 ≤ n) →
    (hvanish : ∀ i, 1 ≤ i → i ≤ n - 1 →
      CategoryTheory.Limits.IsZero (groupCohomology (Rep.res H.subtype A) i)) →
    (x : groupCohomology A n) →
    transgressionHigher A H n hn hvanish (resToInvariantsHigher A H n x) = 0
  | _, 0, hn, _, _ => absurd hn (by omega)
  | A, 1, hn, hvanish, x => by
      rw [transgressionHigher_one, resToInvariantsHigher_one]
      exact transgression_resToInvariants A H x
  | A, (m + 2), hn, hvanish, x => by
      rw [transgressionHigher_succ_apply]
      -- Write `x = δ_G y` (`δ_G` is an iso, `shiftUp_δ_G_iso`); the dimension-shift square
      -- `conjInvariantsDimShiftEquiv_resToInvariantsHigher` then turns the inner argument into
      -- `res_{m+1}(A₁) y`, which the induction hypothesis kills.
      have := shiftUp_δ_G_iso A (m + 1) (by omega)
      obtain ⟨y, rfl⟩ : ∃ y, (groupCohomology.δ (shiftUpShortComplex_shortExact A)
          (m + 1) (m + 1 + 1) rfl).hom y = x :=
        ⟨(inv (groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1) (m + 1 + 1) rfl)).hom x,
          by simp⟩
      rw [conjInvariantsDimShiftEquiv_resToInvariantsHigher]
      refine Eq.trans (congrArg
        (fun t => (shiftUpInvariants_δ A H (hvanish 1 (by omega) (by omega)) (m + 2)).hom t)
        ?_) (map_zero _)
      exact transgressionHigher_resToInvariantsHigher H (shiftUp A) (m + 1) (by omega) _ _
  termination_by _ n => n

/-- The short complex
```
Hⁿ(G, A) --res--> Hⁿ(H, A)^{G/H} --tg--> Hⁿ⁺¹(G/H, Aᴴ)
```
around the middle term `Hⁿ(H, A)^{G/H}` of the degree-`n` five-term
inflation–restriction sequence. The first map is `resToInvariantsHigher`, the
second is the degree-`n` transgression `TateCohomology.transgressionHigher`
(which consumes the vanishing hypothesis `hvanish`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — degree-n res/tg complex
noncomputable def resTgComplexHigher (n : ℕ) (hn : 1 ≤ n)
    (hvanish : ∀ i, 1 ≤ i → i ≤ n - 1 →
      CategoryTheory.Limits.IsZero (groupCohomology (Rep.res H.subtype A) i)) :
    ShortComplex (ModuleCat k) :=
  ShortComplex.mk
    (ModuleCat.ofHom (resToInvariantsHigher A H n) :
      groupCohomology A n ⟶
        ModuleCat.of k (conjQuotientRepresentation A H n).invariants)
    (ModuleCat.ofHom (transgressionHigher A H n hn hvanish) :
      ModuleCat.of k (conjQuotientRepresentation A H n).invariants ⟶
        groupCohomology (A.quotientToInvariants H) (n + 1))
    (by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      exact transgressionHigher_resToInvariantsHigher H A n hn hvanish x)

/-- **`inf ∘ tg = 0` (degree `n`).** The easy inclusion `im(tg) ⊆ ker(inf)` of
exactness at `Hⁿ⁺¹(G/H, Aᴴ)`: applied to any invariant class `ξ`, the inflation
of the degree-`n` transgression vanishes. Proved by strong induction on `n`
matching the `transgressionHigher` recursion (`B` is generalized so the step may
recurse to `shiftUp B`):
* `n = 1`: reduce via `transgressionHigher_one` to the degree-1 fact
  `inf₂ (transgression ξ) = 0` (`inf_rawTransgression_eq_zero`);
* `n = m + 2`: unfold `transgressionHigher`, push `inf` through the `G/H`
  connecting map `δ_{G/H}` with the cross-group naturality square
  `inf_shiftUpInvariants_δ` (`foundations-15-3-3-1-2-1`), reducing the middle
  factor `inf(shiftUp B) ∘ tg_{m+1}(shiftUp B)` to the inductive hypothesis. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — inf ∘ tg = 0 (degree n)
theorem transgressionHigher_inf_apply_eq_zero :
    ∀ (B : Rep k G) (n : ℕ) (hn : 1 ≤ n)
      (hvanish : ∀ i, 1 ≤ i → i ≤ n - 1 →
        CategoryTheory.Limits.IsZero (groupCohomology (Rep.res H.subtype B) i))
      (ξ : (conjQuotientRepresentation B H n).invariants),
      (inf B H (n + 1)).hom (transgressionHigher B H n hn hvanish ξ) = 0 := by
  intro B n
  induction n using Nat.strong_induction_on generalizing B with
  | _ n IH =>
    match n, IH with
    | 0, _ => exact fun hn _ _ => absurd hn (by omega)
    | 1, _ =>
      intro hn hvanish ξ
      rw [transgressionHigher_one]
      exact inf_rawTransgression_eq_zero (transgressionSection H)
        (transgressionSection_spec H) _ _
        (exists_transgression_datum (transgressionSection H) (transgressionSection_spec H)
          (transgressionSection_one H) ξ).choose_spec.choose_spec.2.2
    | (m + 2), IH =>
      intro hn hvanish ξ
      have hvanish1 : CategoryTheory.Limits.IsZero
          (groupCohomology (Rep.res H.subtype B) 1) := hvanish 1 (by omega) (by omega)
      have hvanish' : ∀ i, 1 ≤ i → i ≤ (m + 1) - 1 →
          CategoryTheory.Limits.IsZero
            (groupCohomology (Rep.res H.subtype (shiftUp B)) i) := by
        intro i hi1 hi2
        have hiso : IsIso (groupCohomology.δ (shiftUpShortComplex_res_shortExact B H)
            i (i + 1) rfl) := shiftUp_δ_iso B H i (by omega)
        exact (hvanish (i + 1) (by omega) (by omega)).of_iso
          (@asIso _ _ _ _ (groupCohomology.δ (shiftUpShortComplex_res_shortExact B H)
            i (i + 1) rfl) hiso)
      -- the middle factor `inf(shiftUp B) ∘ tg_{m+1}(shiftUp B)` is the IH.
      have step : ∀ w, (inf (shiftUp B) H (m + 2)).hom
          (transgressionHigher (shiftUp B) H (m + 1) (by omega) hvanish' w) = 0 :=
        fun w => IH (m + 1) (by omega) (shiftUp B) (by omega) hvanish' w
      -- unfold `tg_{m+2}` and refold the leading `δ_{G/H} ≫ inf` as a categorical
      -- composite (defeq), so the cross-group naturality square applies.
      rw [transgressionHigher]
      change ((shiftUpInvariants_δ B H hvanish1 (m + 2)) ≫ inf B H (m + 2 + 1)).hom
          (transgressionHigher (shiftUp B) H (m + 1) (by omega) hvanish'
            ((conjInvariantsDimShiftEquiv B H (m + 1) (by omega)) ξ)) = 0
      rw [inf_shiftUpInvariants_δ B H hvanish1 (m + 2)]
      change (groupCohomology.δ (shiftUpShortComplex_shortExact B) (m + 2) (m + 2 + 1) rfl).hom
          ((inf (shiftUp B) H (m + 2)).hom
            (transgressionHigher (shiftUp B) H (m + 1) (by omega) hvanish'
              ((conjInvariantsDimShiftEquiv B H (m + 1) (by omega)) ξ))) = 0
      rw [step]
      exact map_zero _

/-- The short complex
```
Hⁿ(H, A)^{G/H} --tg--> Hⁿ⁺¹(G/H, Aᴴ) --inf--> Hⁿ⁺¹(G, A)
```
around the term `Hⁿ⁺¹(G/H, Aᴴ)` of the degree-`n` five-term
inflation–restriction sequence. The first map is the degree-`n` transgression
`TateCohomology.transgressionHigher`, the second is inflation
`TateCohomology.inf … (n+1)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — degree-n tg/inf complex
noncomputable def tgInfComplexHigher (n : ℕ) (hn : 1 ≤ n)
    (hvanish : ∀ i, 1 ≤ i → i ≤ n - 1 →
      CategoryTheory.Limits.IsZero (groupCohomology (Rep.res H.subtype A) i)) :
    ShortComplex (ModuleCat k) :=
  ShortComplex.mk
    (ModuleCat.ofHom (transgressionHigher A H n hn hvanish) :
      ModuleCat.of k (conjQuotientRepresentation A H n).invariants ⟶
        groupCohomology (A.quotientToInvariants H) (n + 1))
    (inf A H (n + 1) :
      groupCohomology (A.quotientToInvariants H) (n + 1) ⟶ groupCohomology A (n + 1))
    (by
      refine ModuleCat.hom_ext (LinearMap.ext fun ξ => ?_)
      exact transgressionHigher_inf_apply_eq_zero H A n hn hvanish ξ)

/-- **Inflation/δ dimension-shift compatibility square in `FiveTermHigher` form.**
The naturality square identifying the inflation map of the degree-`n` sequence
for `A₁ = shiftUp A` with that of the degree-`(n+1)` sequence for `A`, through
the `G/H`-level connecting iso `shiftUpInvariants_δ` (iso by
`isIso_shiftUpInvariants_δ`) and the `G`-level connecting iso
`groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n+1) rfl` (iso by
`TateCohomology.shiftUp_δ_G_iso` for `n ≥ 1`):
```
inf (A₁) H n ≫ δ_G = δ_{G/H} ≫ inf A H (n+1).
```
Since both connecting maps are isomorphisms (for `n ≥ 1`), this square is what
the dimension-shift induction uses to transport the inflation map across the
connecting isos (rearrange to `inf (A₁) H n = δ_{G/H} ≫ inf A H (n+1) ≫ δ_G⁻¹`
by inverting `δ_G`). It is the `FiveTermHigher`-facing form of the naturality
square `inf_shiftUpInvariants_δ`. The vanishing hypothesis
`hvanish1 : H¹(H, A) = 0` (needed to build `δ_{G/H}`) is carried EXACTLY. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); foundations:dim-shift
lemma inf_shiftUp_dimShift_square (n : ℕ)
    (hvanish1 : CategoryTheory.Limits.IsZero
      (groupCohomology (Rep.res H.subtype A) 1)) :
    inf (shiftUp A) H n
        ≫ groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl
      = shiftUpInvariants_δ A H hvanish1 n ≫ inf A H (n + 1) :=
  (inf_shiftUpInvariants_δ A H hvanish1 n).symm

/-! ### Base case `n = 1` of the degree-`n` inf–res sequence

The helper lemmas below establish the four exactness/mono facts of the Higher
complexes at `n = 1` by transport from the assembled degree-1 five-term sequence
(`foundations-15-2-4`). They are the base case consumed by the induction task
`foundations-15-3-3-3`. The vanishing hypothesis at `n = 1` is vacuous
(`1 ≤ i ≤ 0` is empty) but is kept as a parameter for uniformity with the
inductive statement. -/

/-- **Base case `n = 1`: `infⁿ` is a monomorphism.** Transport of
`groupCohomology.H1InfRes`; the first map of `infResComplexHigher A H 1` is definitionally
`inf A H 1 = (groupCohomology.H1InfRes A H).f`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — base case injectivity of inf
theorem infResComplexHigher_mono_one (hn : 1 ≤ 1)
    (hvanish : ∀ i, 1 ≤ i → i ≤ 1 - 1 →
      CategoryTheory.Limits.IsZero (groupCohomology (Rep.res H.subtype A) i)) :
    Mono (infResComplexHigher A H 1 hn hvanish).f :=
  -- Mathlib states this at `(H1InfRes A H).f`; the goal's spelling is defeq to it.
  (inferInstance : Mono (groupCohomology.H1InfRes A H).f)

/-- **Base case `n = 1`: exactness at `H¹(G, A)`, i.e. `im(inf) = ker(res)`.**
Transport of `groupCohomology.H1InfRes_exact` across the corestriction of `res` into the
`G/H`-invariants: since the invariants inclusion is injective, the kernel of
`resToInvariantsHigher A H 1` equals the kernel of `res A H 1`, so the exactness
of the degree-1 sequence supplies the required preimage. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — base case im inf = ker res
theorem infResComplexHigher_exact_one (hn : 1 ≤ 1)
    (hvanish : ∀ i, 1 ≤ i → i ≤ 1 - 1 →
      CategoryTheory.Limits.IsZero (groupCohomology (Rep.res H.subtype A) i)) :
    (infResComplexHigher A H 1 hn hvanish).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x₂ hx
  -- `hx : resToInvariantsHigher A H 1 x₂ = 0`; take underlying values to get
  -- `res A H 1 x₂ = 0`, then invoke the degree-1 exactness.
  have hres : (groupCohomology.H1InfRes A H).g x₂ = 0 := congrArg Subtype.val hx
  have hE := groupCohomology.H1InfRes_exact A H
  rw [ShortComplex.moduleCat_exact_iff] at hE
  obtain ⟨x₁, hx₁⟩ := hE x₂ hres
  exact ⟨x₁, hx₁⟩

/-- **Base case `n = 1`: exactness at `H¹(H, A)^{G/H}`, i.e.
`im(res) = ker(tg)`.** The Higher complex at `n = 1` equals the degree-1
`resTgComplex` (via `resToInvariantsHigher_one` and `transgressionHigher_one`),
so exactness is transported from `resTgComplex_exact`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — base case im res = ker tg
theorem resTgComplexHigher_exact_one (hn : 1 ≤ 1)
    (hvanish : ∀ i, 1 ≤ i → i ≤ 1 - 1 →
      CategoryTheory.Limits.IsZero (groupCohomology (Rep.res H.subtype A) i)) :
    (resTgComplexHigher A H 1 hn hvanish).Exact := by
  -- `resTgComplexHigher A H 1` is definitionally `resTgComplex A H`
  -- (`transgressionHigher` matches to `transgression` at `n = 1`, and
  -- `resToInvariantsHigher A H 1 = resToInvariants A H` by `rfl`).
  have heq : resTgComplexHigher A H 1 hn hvanish = resTgComplex A H := by
    simp only [resTgComplexHigher, resTgComplex, resToInvariantsHigher_one,
      transgressionHigher_one]
  rw [heq]; exact resTgComplex_exact A H

/-- **Base case `n = 1`: exactness at `H²(G/H, Aᴴ)`, i.e.
`im(tg) = ker(inf₂)`.** The Higher complex at `n = 1` equals the degree-1
`tgInfComplex` (via `transgressionHigher_one`, with `inf A H (1+1) = inf A H 2`
definitionally), so exactness is transported from `tgInfComplex_exact`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — base case im tg = ker inf₂
theorem tgInfComplexHigher_exact_one (hn : 1 ≤ 1)
    (hvanish : ∀ i, 1 ≤ i → i ≤ 1 - 1 →
      CategoryTheory.Limits.IsZero (groupCohomology (Rep.res H.subtype A) i)) :
    (tgInfComplexHigher A H 1 hn hvanish).Exact := by
  -- `tgInfComplexHigher A H 1` is definitionally `tgInfComplex A H`
  -- (`transgressionHigher` matches to `transgression` at `n = 1`, and
  -- `inf A H (1 + 1) = inf A H 2`).
  have heq : tgInfComplexHigher A H 1 hn hvanish = tgInfComplex A H := by
    simp only [tgInfComplexHigher, tgInfComplex, transgressionHigher_one]
  rw [heq]; exact tgInfComplex_exact A H

omit [H.Normal] in
/-- **Shifted vanishing hypothesis for the dimension-shift induction.** From
`Hⁱ(H, A) = 0` for `1 ≤ i ≤ n` deduce `Hⁱ(H, shiftUp A) = 0` for `1 ≤ i ≤ n-1`
via the `H`-level dimension-shift iso `shiftUp_δ_iso`. This is the exact
reduction performed internally by `transgressionHigher`'s `hvanish'`; since
`IsZero` is a `Prop`, the resulting function is definitionally equal to that
internal one (proof irrelevance). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); foundations:dim-shift
theorem shiftUp_hvanish_of (n : ℕ)
    (hvanish : ∀ i, 1 ≤ i → i ≤ (n + 1) - 1 →
      CategoryTheory.Limits.IsZero (groupCohomology (Rep.res H.subtype A) i)) :
    ∀ i, 1 ≤ i → i ≤ n - 1 →
      CategoryTheory.Limits.IsZero
        (groupCohomology (Rep.res H.subtype (shiftUp A)) i) := by
  intro i hi1 hi2
  have hiso : IsIso (groupCohomology.δ (shiftUpShortComplex_res_shortExact A H)
      i (i + 1) rfl) := shiftUp_δ_iso A H i (by omega)
  exact (hvanish (i + 1) (by omega) (by omega)).of_iso
    (@asIso _ _ _ _ (groupCohomology.δ (shiftUpShortComplex_res_shortExact A H)
      i (i + 1) rfl) hiso)

/-- **Restriction/δ dimension-shift square, `ShortComplex`-morphism form.** The
corestricted restriction commutes with the connecting isos: the `G`-level
dimension-shift `groupCohomology.δ` (degree `m+1 → m+2`) followed by `resToInvariantsHigher`
at degree `m+2` equals `resToInvariantsHigher` for `shiftUp A` at degree `m+1`
followed by the `H`-invariants dimension-shift `conjInvariantsDimShiftEquiv⁻¹`.
The elementwise statement is `conjInvariantsDimShiftEquiv_resToInvariantsHigher`.
-/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — res/δ square (morphism form)
theorem resToInvariantsHigher_dimShift_square (m : ℕ) :
    groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1) (m + 2) rfl
        ≫ ModuleCat.ofHom (resToInvariantsHigher A H (m + 2))
      = ModuleCat.ofHom (resToInvariantsHigher (shiftUp A) H (m + 1))
        ≫ (conjInvariantsDimShiftEquiv A H (m + 1) (by omega)).symm.toModuleIso.hom := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun y => ?_
  change (resToInvariantsHigher A H (m + 2))
      ((groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1) (m + 2) rfl).hom y)
    = (conjInvariantsDimShiftEquiv A H (m + 1) (by omega)).symm
        ((resToInvariantsHigher (shiftUp A) H (m + 1)) y)
  rw [← conjInvariantsDimShiftEquiv_resToInvariantsHigher A H (m + 1) (by omega) y,
    LinearEquiv.symm_apply_apply]

/-- **Transgression dimension-shift square, `ShortComplex`-morphism form.** The
degree-`(m+2)` transgression for `A` factors, through the connecting isos, as the
degree-`(m+1)` transgression for `shiftUp A`: precomposing with
`conjInvariantsDimShiftEquiv⁻¹` and postcomposing with the `G/H`-invariants
dimension-shift `shiftUpInvariants_δ` (degree `m+2`). This is the morphism-form
of the unfolding `transgressionHigher_succ`. The vanishing hypothesis is carried
EXACTLY. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — tg/δ square (morphism form)
theorem transgressionHigher_dimShift_square (m : ℕ) (hn : 1 ≤ m + 2)
    (hvanish : ∀ i, 1 ≤ i → i ≤ (m + 2) - 1 →
      CategoryTheory.Limits.IsZero (groupCohomology (Rep.res H.subtype A) i)) :
    (conjInvariantsDimShiftEquiv A H (m + 1) (by omega)).symm.toModuleIso.hom
        ≫ ModuleCat.ofHom (transgressionHigher A H (m + 2) hn hvanish)
      = ModuleCat.ofHom (transgressionHigher (shiftUp A) H (m + 1) (by omega)
            (shiftUp_hvanish_of A H (m + 1) hvanish))
        ≫ shiftUpInvariants_δ A H (hvanish 1 (by omega) (by omega)) (m + 2) := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
    ModuleCat.hom_ofHom, LinearEquiv.coe_coe]
  rw [transgressionHigher_succ A H m hn hvanish]
  change (shiftUpInvariants_δ A H (hvanish 1 (by omega) (by omega)) (m + 2)).hom
        ((transgressionHigher (shiftUp A) H (m + 1) (by omega)
            (shiftUp_hvanish_of A H (m + 1) hvanish))
          ((conjInvariantsDimShiftEquiv A H (m + 1) (by omega))
            ((conjInvariantsDimShiftEquiv A H (m + 1) (by omega)).symm x)))
      = (shiftUpInvariants_δ A H (hvanish 1 (by omega) (by omega)) (m + 2)).hom
          ((transgressionHigher (shiftUp A) H (m + 1) (by omega)
            (shiftUp_hvanish_of A H (m + 1) hvanish)) x)
  rw [LinearEquiv.apply_symm_apply]

/-- **Injectivity of inflation `infⁿ`** at the left `0 →` of the degree-`n`
five-term inflation–restriction sequence. Degree-`n` analog of
`groupCohomology.H1InfRes`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — injectivity of infⁿ
theorem infResComplexHigher_mono (n : ℕ) (hn : 1 ≤ n)
    (hvanish : ∀ i, 1 ≤ i → i ≤ n - 1 →
      CategoryTheory.Limits.IsZero (groupCohomology (Rep.res H.subtype A) i)) :
    Mono (infResComplexHigher A H n hn hvanish).f := by
  revert hn hvanish
  induction n using Nat.strong_induction_on generalizing A with
  | _ n IH =>
    match n, IH with
    | 0, _ => intro hn _; exact absurd hn (by omega)
    | 1, _ => intro hn hvanish; exact infResComplexHigher_mono_one A H hn hvanish
    | m + 2, IH =>
      intro hn hvanish
      have hvanish1 : CategoryTheory.Limits.IsZero
          (groupCohomology (Rep.res H.subtype A) 1) := hvanish 1 (by omega) (by omega)
      have hdG : IsIso (groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1) (m + 2) rfl) :=
        shiftUp_δ_G_iso A (m + 1) (by omega)
      have hδGH : IsIso (shiftUpInvariants_δ A H hvanish1 (m + 1)) :=
        isIso_shiftUpInvariants_δ A H hvanish1 (m + 1) (by omega)
      have hmono : Mono (infResComplexHigher (shiftUp A) H (m + 1) (by omega)
          (shiftUp_hvanish_of A H (m + 1) hvanish)).f :=
        IH (m + 1) (by omega) (shiftUp A) (by omega)
          (shiftUp_hvanish_of A H (m + 1) hvanish)
      let e : infResComplexHigher (shiftUp A) H (m + 1) (by omega)
            (shiftUp_hvanish_of A H (m + 1) hvanish)
          ≅ infResComplexHigher A H (m + 2) hn hvanish :=
        ShortComplex.isoMk
          (@asIso _ _ _ _ (shiftUpInvariants_δ A H hvanish1 (m + 1)) hδGH)
          (@asIso _ _ _ _ (groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1)
            (m + 2) rfl) hdG)
          (conjInvariantsDimShiftEquiv A H (m + 1) (by omega)).symm.toModuleIso
          (inf_shiftUpInvariants_δ A H hvanish1 (m + 1))
          (resToInvariantsHigher_dimShift_square A H m)
      exact ((MorphismProperty.monomorphisms (ModuleCat k)).arrow_mk_iso_iff
        (CategoryTheory.Arrow.isoMk (ShortComplex.π₁.mapIso e) (ShortComplex.π₂.mapIso e)
          e.hom.comm₁₂)).mp hmono

/-- **Exactness at `Hⁿ(G, A)`**: `im(infⁿ) = ker(resⁿ)`. Degree-`n` analog of
`groupCohomology.H1InfRes_exact`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — im infⁿ = ker resⁿ
theorem infResComplexHigher_exact (n : ℕ) (hn : 1 ≤ n)
    (hvanish : ∀ i, 1 ≤ i → i ≤ n - 1 →
      CategoryTheory.Limits.IsZero (groupCohomology (Rep.res H.subtype A) i)) :
    (infResComplexHigher A H n hn hvanish).Exact := by
  revert hn hvanish
  induction n using Nat.strong_induction_on generalizing A with
  | _ n IH =>
    match n, IH with
    | 0, _ => intro hn _; exact absurd hn (by omega)
    | 1, _ => intro hn hvanish; exact infResComplexHigher_exact_one A H hn hvanish
    | m + 2, IH =>
      intro hn hvanish
      have hvanish1 : CategoryTheory.Limits.IsZero
          (groupCohomology (Rep.res H.subtype A) 1) := hvanish 1 (by omega) (by omega)
      have hdG : IsIso (groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1) (m + 2) rfl) :=
        shiftUp_δ_G_iso A (m + 1) (by omega)
      have hδGH : IsIso (shiftUpInvariants_δ A H hvanish1 (m + 1)) :=
        isIso_shiftUpInvariants_δ A H hvanish1 (m + 1) (by omega)
      have hexact : (infResComplexHigher (shiftUp A) H (m + 1) (by omega)
          (shiftUp_hvanish_of A H (m + 1) hvanish)).Exact :=
        IH (m + 1) (by omega) (shiftUp A) (by omega)
          (shiftUp_hvanish_of A H (m + 1) hvanish)
      exact ShortComplex.exact_of_iso (ShortComplex.isoMk
        (@asIso _ _ _ _ (shiftUpInvariants_δ A H hvanish1 (m + 1)) hδGH)
        (@asIso _ _ _ _ (groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1)
          (m + 2) rfl) hdG)
        (conjInvariantsDimShiftEquiv A H (m + 1) (by omega)).symm.toModuleIso
        (inf_shiftUpInvariants_δ A H hvanish1 (m + 1))
        (resToInvariantsHigher_dimShift_square A H m)) hexact

/-- **Exactness at `Hⁿ(H, A)^{G/H}`**: `im(resⁿ) = ker(tgⁿ)`. Degree-`n` analog
of `resTgComplex_exact`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — im resⁿ = ker tgⁿ
theorem resTgComplexHigher_exact (n : ℕ) (hn : 1 ≤ n)
    (hvanish : ∀ i, 1 ≤ i → i ≤ n - 1 →
      CategoryTheory.Limits.IsZero (groupCohomology (Rep.res H.subtype A) i)) :
    (resTgComplexHigher A H n hn hvanish).Exact := by
  revert hn hvanish
  induction n using Nat.strong_induction_on generalizing A with
  | _ n IH =>
    match n, IH with
    | 0, _ => intro hn _; exact absurd hn (by omega)
    | 1, _ => intro hn hvanish; exact resTgComplexHigher_exact_one A H hn hvanish
    | m + 2, IH =>
      intro hn hvanish
      have hvanish1 : CategoryTheory.Limits.IsZero
          (groupCohomology (Rep.res H.subtype A) 1) := hvanish 1 (by omega) (by omega)
      have hdG : IsIso (groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1) (m + 2) rfl) :=
        shiftUp_δ_G_iso A (m + 1) (by omega)
      have hδGH : IsIso (shiftUpInvariants_δ A H hvanish1 (m + 2)) :=
        isIso_shiftUpInvariants_δ A H hvanish1 (m + 2) (by omega)
      have hexact : (resTgComplexHigher (shiftUp A) H (m + 1) (by omega)
          (shiftUp_hvanish_of A H (m + 1) hvanish)).Exact :=
        IH (m + 1) (by omega) (shiftUp A) (by omega)
          (shiftUp_hvanish_of A H (m + 1) hvanish)
      exact ShortComplex.exact_of_iso (ShortComplex.isoMk
        (@asIso _ _ _ _ (groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1)
          (m + 2) rfl) hdG)
        (conjInvariantsDimShiftEquiv A H (m + 1) (by omega)).symm.toModuleIso
        (@asIso _ _ _ _ (shiftUpInvariants_δ A H hvanish1 (m + 2)) hδGH)
        (resToInvariantsHigher_dimShift_square A H m)
        (transgressionHigher_dimShift_square A H m hn hvanish)) hexact

/-- **Exactness at `Hⁿ⁺¹(G/H, Aᴴ)`**: `im(tgⁿ) = ker(infⁿ⁺¹)`. Degree-`n`
analog of `tgInfComplex_exact`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — im tgⁿ = ker infⁿ⁺¹
theorem tgInfComplexHigher_exact (n : ℕ) (hn : 1 ≤ n)
    (hvanish : ∀ i, 1 ≤ i → i ≤ n - 1 →
      CategoryTheory.Limits.IsZero (groupCohomology (Rep.res H.subtype A) i)) :
    (tgInfComplexHigher A H n hn hvanish).Exact := by
  revert hn hvanish
  induction n using Nat.strong_induction_on generalizing A with
  | _ n IH =>
    match n, IH with
    | 0, _ => intro hn _; exact absurd hn (by omega)
    | 1, _ => intro hn hvanish; exact tgInfComplexHigher_exact_one A H hn hvanish
    | m + 2, IH =>
      intro hn hvanish
      have hvanish1 : CategoryTheory.Limits.IsZero
          (groupCohomology (Rep.res H.subtype A) 1) := hvanish 1 (by omega) (by omega)
      have hdG : IsIso (groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 2) (m + 3) rfl) :=
        shiftUp_δ_G_iso A (m + 2) (by omega)
      have hδGH : IsIso (shiftUpInvariants_δ A H hvanish1 (m + 2)) :=
        isIso_shiftUpInvariants_δ A H hvanish1 (m + 2) (by omega)
      have hexact : (tgInfComplexHigher (shiftUp A) H (m + 1) (by omega)
          (shiftUp_hvanish_of A H (m + 1) hvanish)).Exact :=
        IH (m + 1) (by omega) (shiftUp A) (by omega)
          (shiftUp_hvanish_of A H (m + 1) hvanish)
      exact ShortComplex.exact_of_iso (ShortComplex.isoMk
        (conjInvariantsDimShiftEquiv A H (m + 1) (by omega)).symm.toModuleIso
        (@asIso _ _ _ _ (shiftUpInvariants_δ A H hvanish1 (m + 2)) hδGH)
        (@asIso _ _ _ _ (groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 2)
          (m + 3) rfl) hdG)
        (transgressionHigher_dimShift_square A H m hn hvanish)
        (inf_shiftUpInvariants_δ A H hvanish1 (m + 2))) hexact

/-- **The degree-`n` five-term inflation–restriction exact sequence** of
blueprint.tex `\label{foundations:inf-res}` (Prop. 1.29). Under the vanishing
hypothesis `Hⁱ(H, A) = 0` for `1 ≤ i ≤ n-1` (carried EXACTLY as `hvanish`), the
sequence
```
0 → Hⁿ(G/H, Aᴴ) --inf--> Hⁿ(G, A) --res--> Hⁿ(H, A)^{G/H}
    --tg--> Hⁿ⁺¹(G/H, Aᴴ) --inf--> Hⁿ⁺¹(G, A)
```
is exact. This packages the four interior-term facts:
* injectivity of inflation at the left `0 →` (`infResComplexHigher_mono`);
* exactness at `Hⁿ(G, A)`, i.e. `im(infⁿ) = ker(resⁿ)`
  (`infResComplexHigher_exact`);
* exactness at `Hⁿ(H, A)^{G/H}`, i.e. `im(resⁿ) = ker(tgⁿ)`
  (`resTgComplexHigher_exact`);
* exactness at `Hⁿ⁺¹(G/H, Aᴴ)`, i.e. `im(tgⁿ) = ker(infⁿ⁺¹)`
  (`tgInfComplexHigher_exact`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — full degree-n sequence
theorem fiveTermInfResHigher_exact (n : ℕ) (hn : 1 ≤ n)
    (hvanish : ∀ i, 1 ≤ i → i ≤ n - 1 →
      CategoryTheory.Limits.IsZero (groupCohomology (Rep.res H.subtype A) i)) :
    Mono (infResComplexHigher A H n hn hvanish).f ∧
      (infResComplexHigher A H n hn hvanish).Exact ∧
        (resTgComplexHigher A H n hn hvanish).Exact ∧
          (tgInfComplexHigher A H n hn hvanish).Exact :=
  ⟨infResComplexHigher_mono A H n hn hvanish,
    infResComplexHigher_exact A H n hn hvanish,
    resTgComplexHigher_exact A H n hn hvanish,
    tgInfComplexHigher_exact A H n hn hvanish⟩

end FiveTermHigher

/-! ## Finiteness of the kernel of inflation (no vanishing hypothesis)

When the normal subgroup `H` is **finite** and every higher cohomology
`Hⁱ(H, A)` (`i ≥ 1`) is finite, the kernel of the ordinary-cohomology inflation
`infⁿ : Hⁿ(G/H, Aᴴ) → Hⁿ(G, A)` is finite for every `n ≥ 1`, *without* the
vanishing hypothesis of the five-term sequence.  Mathematically this is the
Lyndon–Hochschild–Serre edge/filtration statement: `ker(infⁿ)` is a subquotient
of `⊕_{p+q=n, q≥1} Hᵖ(G/H, Hq(H,A))`, each summand being a cohomology of the
finite quotient `G/H` with finite coefficients `Hq(H,A)` (`q ≥ 1`), hence finite;
finiteness is closed under subquotients.

The statement is committed faithfully here; its proof is scaffolded and deferred
to the child tasks of `class-formations-4-2-1-1-2-1-1-2-2-1`. -/
section FiniteKerInflation

/-- **Finiteness of the LHS `E₂`-terms `Hᵖ(G/H, Hq(H,A))`.**

For a finite group `G`, a normal subgroup `H ⊴ G`, and a `G`-representation `A`
with `Hq(H, A) = groupCohomology (Rep.res H.subtype A) q` finite (`q ≥ 1`), the
cohomology of the finite quotient `G/H` with coefficients in the
`G/H`-representation `conjQuotientRepresentation A H q` carried by `Hq(H, A)` is
finite in every degree `p`.

Route: `G/H` is finite because `G` is (`Finite` of a quotient group); the
coefficient module of `Rep.of (conjQuotientRepresentation A H q)` is
definitionally `groupCohomology (Rep.res H.subtype A) q`, finite by hypothesis;
conclude with `TateCohomology.finite_groupCohomology` (finite group, finite
coefficients). This is a reusable input to `finite_ker_inflation`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — finiteness of LHS E₂-terms
theorem finite_cohomology_conjQuotient (A : Rep k G) [Finite G]
    (H : Subgroup G) [H.Normal] (q : ℕ) (_hq : 1 ≤ q)
    [Finite (groupCohomology (Rep.res H.subtype A) q)] (p : ℕ) :
    Finite (groupCohomology (Rep.of (conjQuotientRepresentation A H q)) p) := by
  -- `G/H` is finite since `G` is.
  have : Finite (G ⧸ H) := Quotient.finite _
  -- The carrier of the `G/H`-representation is `Hq(H, A)`, finite by hypothesis.
  have : Finite (Rep.of (conjQuotientRepresentation A H q)).V :=
    inferInstanceAs (Finite (groupCohomology (Rep.res H.subtype A) q))
  exact finite_groupCohomology _ p

/-!
### Abstract finite-error transfer helpers

The assembly of `finite_ker_inflation_shift_step` from the two `G/H`-module short
exact sequences `(a)`, `(b)` needs to pass finiteness of a kernel across maps of
`k`-modules whose "error" (kernel/cokernel) is finite.  We isolate the two
module-theoretic closure facts here; they are `groupCohomology`-free and hence
reusable by any of the transfer steps.

Both are instances of the standard "finite in a 3-term exact sequence between
finite ends ⇒ finite middle" pattern (`AddMonoidHom.finite_iff_finite_ker_range`,
as in `groupCohomology.finite_of_neighbours`).
-/

/-- **Finite left end ⇒ finite kernel of the next map.** If `f g` is an exact
pair of `k`-linear maps (`range f = ker g`) and the source `X` is finite, then
`ker g` is finite: `ker g = range f` is a quotient image of the finite `X`.

This is the elementary end of the finite-error transfer used by the assembly:
in the LES of `(b)`, the term to the left of `Hⁿ(G/H, B) → Hⁿ(G/H, A₁ᴴ)` is a
(finite) `Hⁿ⁻¹(G/H, H¹(H,A))`, so the kernel of that map is finite. -/
theorem finite_ker_of_exact_finite_source {X Y Z : Type*}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module k X] [Module k Y] [Module k Z]
    (f : X →ₗ[k] Y) (g : Y →ₗ[k] Z) (hfg : Function.Exact f g) [Finite X] :
    Finite (LinearMap.ker g) := by
  have hker : LinearMap.ker g = LinearMap.range f := by
    rw [LinearMap.exact_iff] at hfg; exact hfg
  rw [hker]
  have hq : Finite (X ⧸ LinearMap.ker f) :=
    Finite.of_surjective (LinearMap.ker f).mkQ (LinearMap.ker f).mkQ_surjective
  exact Finite.of_equiv _ (f.quotKerEquivRange).toEquiv

/-- **Finite-kernel closure under composition.** If two `k`-linear maps `g`, `h`
each have a finite kernel, so does their composite `h ∘ₗ g`.

This is the closure lemma the assembly needs: in the exact sequence
`X → Y → Z` of `k`-modules with `X` finite and the relevant kernel of `Z`
finite, finiteness of a kernel passes across a finite error.  Concretely
`ker (h ∘ₗ g)` sits in a short exact sequence `0 → ker g → ker (h ∘ₗ g) → ker h`
(the right map is `g` restricted): both ends are finite, hence so is the middle.
The assembly applies this to the composite of the map induced by `B → A₁ᴴ` (whose
kernel is a finite `Hⁿ(G/H, H¹(H,A))`-subquotient) with the map whose kernel is
`ker(inf (shiftUp A) H n)`. -/
theorem finite_ker_comp_of_finite_ker {Y Z W : Type*}
    [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup W]
    [Module k Y] [Module k Z] [Module k W]
    (g : Y →ₗ[k] Z) (h : Z →ₗ[k] W)
    [Finite (LinearMap.ker g)] [Finite (LinearMap.ker h)] :
    Finite (LinearMap.ker (h ∘ₗ g)) := by
  -- `ψ : ker (h ∘ₗ g) →+ Z`, the restriction of `g`.
  set K := LinearMap.ker (h ∘ₗ g)
  let ψ : K →+ Z := (g.comp K.subtype).toAddMonoidHom
  rw [ψ.finite_iff_finite_ker_range]
  refine ⟨?_, ?_⟩
  · -- `ker ψ = { y ∈ ker (h ∘ₗ g) : g y = 0 }` injects into `ker g`.
    have hinj : Function.Injective
        (fun w : ψ.ker => (⟨((w.1 : K) : Y), by
          have : g ((w.1 : K) : Y) = 0 := w.2
          rw [LinearMap.mem_ker]; exact this⟩ : LinearMap.ker g)) := by
      intro a b hab
      have h1 : ((a.1 : K) : Y) = ((b.1 : K) : Y) :=
        congrArg (fun t : LinearMap.ker g => (t : Y)) hab
      exact Subtype.ext (Subtype.ext h1)
    exact Finite.of_injective _ hinj
  · -- `range ψ ⊆ ker h`, which is finite.
    have hsub : Function.Injective
        (fun w : ψ.range => (⟨(w.1 : Z), by
          obtain ⟨x, hx⟩ := w.2
          rw [LinearMap.mem_ker]
          have hgx : g ((x : K) : Y) = (w.1 : Z) := hx
          have hxK : (h ∘ₗ g) ((x : K) : Y) = 0 := x.2
          rw [← hgx, ← LinearMap.comp_apply]; exact hxK⟩ : LinearMap.ker h)) := by
      intro a b hab
      have h1 : (a.1 : Z) = (b.1 : Z) :=
        congrArg (fun t : LinearMap.ker h => (t : Z)) hab
      exact Subtype.ext h1
    exact Finite.of_injective _ hsub


/-- **The intermediate `G ⧸ H`-module `B` of the non-vanishing dimension shift.**
`B` is the image of `g : Iᴴ → A₁ᴴ` (`(shiftUpInvariantsShortComplex A H).g`), the
middle map of the `H`-invariants of the coinduced SES `0 → A → I → A₁ → 0`. By
unconditional middle-exactness of the invariants functor it coincides with
`ker` of the degree-0 connecting morphism `A₁ᴴ → H¹(H,A)`; it is the shared term
of the two short exact sequences `(a) 0 → Aᴴ → Iᴴ → B → 0` and
`(b) 0 → B → A₁ᴴ → H¹(H,A) → 0`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — intermediate module B of the shift
noncomputable abbrev invSESaB (A : Rep k G) (H : Subgroup G) [H.Normal] :
    Rep k (G ⧸ H) :=
  CategoryTheory.Limits.image (shiftUpInvariantsShortComplex A H).g

/-- **Short complex `(a) 0 → Aᴴ → Iᴴ → B → 0` of `G ⧸ H`-modules.**
Its `f` is the invariants of `A → I` (`(shiftUpInvariantsShortComplex A H).f`);
its `g` is the image factorisation `Iᴴ ↠ B` (`factorThruImage` of
`(shiftUpInvariantsShortComplex A H).g`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (a) of the non-vanishing shift
@[implicit_reducible]
noncomputable def invSESa (A : Rep k G) (H : Subgroup G) [H.Normal] :
    ShortComplex (Rep k (G ⧸ H)) where
  X₁ := (shiftUpInvariantsShortComplex A H).X₁
  X₂ := (shiftUpInvariantsShortComplex A H).X₂
  X₃ := invSESaB A H
  f := (shiftUpInvariantsShortComplex A H).f
  g := CategoryTheory.Limits.factorThruImage (shiftUpInvariantsShortComplex A H).g
  zero := by
    rw [← cancel_mono (CategoryTheory.Limits.image.ι
        (shiftUpInvariantsShortComplex A H).g), Category.assoc,
      CategoryTheory.Limits.image.fac, CategoryTheory.Limits.zero_comp]
    exact (shiftUpInvariantsShortComplex A H).zero

/-- **Short-exactness of `(a) 0 → Aᴴ → Iᴴ → B → 0`.**
`mono_f` is the unconditional left-exactness of the invariants functor
(`shiftUpInvariantsShortComplex_mono_f_and_exact`, NOT the vanishing-dependent
`shiftUpInvariantsShortComplex_shortExact`); `epi_g` is the image factorisation
being an epimorphism; exactness in the middle transfers from middle-exactness of
the invariants short complex through the image factorisation `g = factorThruImage
g ≫ image.ι g` (with `image.ι g` a mono). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — short-exactness of SES (a)
lemma invSESa_shortExact (A : Rep k G) (H : Subgroup G) [H.Normal] :
    (invSESa A H).ShortExact := by
  obtain ⟨hmono, hexact⟩ := shiftUpInvariantsShortComplex_mono_f_and_exact A H
  -- The comparison morphism `invSESa A H ⟶ shiftUpInvariantsShortComplex A H`
  -- (identity on `X₁`, `X₂`; `image.ι g` on `X₃`).
  let φ : invSESa A H ⟶ shiftUpInvariantsShortComplex A H :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := CategoryTheory.Limits.image.ι (shiftUpInvariantsShortComplex A H).g
      comm₁₂ := by simp [invSESa]
      comm₂₃ := by
        simp only [invSESa, Category.id_comp]
        exact (CategoryTheory.Limits.image.fac _).symm }
  have : IsIso φ.τ₁ := inferInstanceAs (IsIso (𝟙 _))
  have : Epi φ.τ₁ := inferInstance
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono φ.τ₃ :=
    inferInstanceAs (Mono (CategoryTheory.Limits.image.ι
      (shiftUpInvariantsShortComplex A H).g))
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hexact
  · exact hmono
  · dsimp only [invSESa]; infer_instance

/-- **The `G/H` connecting map of the non-vanishing SES `(a) 0 → Aᴴ → Iᴴ → B → 0`.**
The long exact sequence of `G ⧸ H`-cohomology of `(a)` (`invSESa`, short exact
unconditionally by `invSESa_shortExact`) yields the connecting homomorphism
```
δ_{G/H} : Hⁿ(G/H, B) → Hⁿ⁺¹(G/H, Aᴴ)
```
at each degree `n`. Unlike `shiftUpInvariants_δ` this carries **no** vanishing
hypothesis on `H¹(H, A)`: `(a)` is short exact by construction of `B` as the
image of `Iᴴ → A₁ᴴ`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — connecting map of SES (a)
@[implicit_reducible]
noncomputable def invSESa_δ (A : Rep k G) (H : Subgroup G) [H.Normal] (n : ℕ) :
    groupCohomology (invSESa A H).X₃ n ⟶
      groupCohomology (invSESa A H).X₁ (n + 1) :=
  groupCohomology.δ (invSESa_shortExact A H) n (n + 1) rfl

/-- **`δ_{G/H}` of `(a)` is an isomorphism for `n ≥ 1`.**
The middle term `Iᴴ = (Ind_G A)ᴴ` of `(a)` (`= (invSESa A H).X₂`, definitionally
`(shiftUpInvariantsShortComplex A H).X₂`) is `G ⧸ H`-induced
(`isInduced_quotientToInvariants_ind`), hence acyclic
(`isZero_groupCohomology_of_isInduced`). Exactness of the LES of `(a)` at the two
neighbouring `Iᴴ`-terms forces the connecting map to be both mono and epi
(`groupCohomology.isIso_δ_of_isZero`). This mirrors `isIso_shiftUpInvariants_δ`,
but needs no vanishing hypothesis because `(a)` is unconditionally short exact. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — dimension-shift iso of SES (a)
lemma isIso_invSESa_δ (A : Rep k G) (H : Subgroup G) [H.Normal]
    (n : ℕ) (hn : 0 < n) :
    CategoryTheory.IsIso (invSESa_δ A H n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hind : IsInduced ((invSESa A H).X₂) :=
    isInduced_quotientToInvariants_ind A H
  exact groupCohomology.isIso_δ_of_isZero (invSESa_shortExact A H) (m + 1)
    (isZero_groupCohomology_of_isInduced hind m)
    (isZero_groupCohomology_of_isInduced hind (m + 1))

/-- **Inflation compatibility square for SES `(a)`.**
The non-vanishing SES `(a) 0 → Aᴴ → Iᴴ → B → 0` (`invSESa`) at the `G ⧸ H`-level
maps, along `f = QuotientGroup.mk' H : G ↠ G/H` via the coefficient lifts
`Xᴴ ↪ X` (and, on the `B` term, the image inclusion `B ↪ A₁ᴴ` followed by the
`A₁ᴴ ↪ A₁` lift), into the `G`-level defining SES `0 → A → Ind_G A → A₁ → 0`
(`shiftUpShortComplex A`). Hence the connecting map `invSESa_δ` followed by
inflation `inf A H (n+1)` equals the inflation of the `B`-term followed by the
`G`-level connecting map. This is a direct instance of the general cross-group
`δ`-naturality `map_comm_δ`, analogous to `inf_shiftUpInvariants_δ` but for `(a)`
instead of `shiftUpInvariantsShortComplex`; the `B`-coefficient map is not a bare
invariants lift (`B` is a submodule of `A₁ᴴ`) so it appears as the explicit
composite `image.ι ≫ (A₁ᴴ ↪ A₁)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — inflation compatibility of SES (a)
lemma inf_invSESa_δ (A : Rep k G) (H : Subgroup G) [H.Normal] (n : ℕ) :
    invSESa_δ A H n ≫ inf A H (n + 1)
      = groupCohomology.map (QuotientGroup.mk' H)
          ((Rep.resFunctor (QuotientGroup.mk' H)).map
              (CategoryTheory.Limits.image.ι
                (shiftUpInvariantsShortComplex A H).g)
            ≫ Rep.ofHom ((shiftUpShortComplex A).X₃.ρ.quotientToInvariants_lift H)) n
          ≫ groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl :=
  (map_comm_δ (QuotientGroup.mk' H)
    (invSESa_shortExact A H)
    (shiftUpShortComplex_shortExact A)
    (Rep.ofHom ((shiftUpShortComplex A).X₁.ρ.quotientToInvariants_lift H))
    (Rep.ofHom ((shiftUpShortComplex A).X₂.ρ.quotientToInvariants_lift H))
    ((Rep.resFunctor (QuotientGroup.mk' H)).map
        (CategoryTheory.Limits.image.ι (shiftUpInvariantsShortComplex A H).g)
      ≫ Rep.ofHom ((shiftUpShortComplex A).X₃.ρ.quotientToInvariants_lift H))
    (quotientToInvariants_lift_naturality H (shiftUpShortComplex A).f)
    (by
      have hg : (invSESa A H).g = CategoryTheory.Limits.factorThruImage
          (shiftUpInvariantsShortComplex A H).g := rfl
      rw [hg]
      have hfac : CategoryTheory.Limits.factorThruImage
            (shiftUpInvariantsShortComplex A H).g
          ≫ CategoryTheory.Limits.image.ι
              (shiftUpInvariantsShortComplex A H).g
          = (shiftUpInvariantsShortComplex A H).g :=
        CategoryTheory.Limits.image.fac _
      have e := (Rep.resFunctor (QuotientGroup.mk' H)).map_comp
        (CategoryTheory.Limits.factorThruImage
          (shiftUpInvariantsShortComplex A H).g)
        (CategoryTheory.Limits.image.ι
          (shiftUpInvariantsShortComplex A H).g)
      have key : (Rep.resFunctor (QuotientGroup.mk' H)).map
            (CategoryTheory.Limits.factorThruImage
              (shiftUpInvariantsShortComplex A H).g)
          ≫ (Rep.resFunctor (QuotientGroup.mk' H)).map
              (CategoryTheory.Limits.image.ι
                (shiftUpInvariantsShortComplex A H).g)
          = (Rep.resFunctor (QuotientGroup.mk' H)).map
              (shiftUpInvariantsShortComplex A H).g :=
        e.symm.trans (congrArg (Rep.resFunctor (QuotientGroup.mk' H)).map hfac)
      rw [← Category.assoc]
      exact (congrArg (fun m => m ≫ Rep.ofHom
          ((shiftUpShortComplex A).X₃.ρ.quotientToInvariants_lift H)) key).trans
        (quotientToInvariants_lift_naturality H (shiftUpShortComplex A).g))
    n (n + 1) rfl).symm

/-- **Degree-`0` `G/H`-equivariance of the `H⁰(H, -) ≅ (-)ᴴ` identification.**

For `X : Rep k G`, the natural isomorphism `resH0NatIso` identifies
`H⁰(H, Res_H X)` with the underlying module of the `G ⧸ H`-invariants
`Xᴴ = X.quotientToInvariants H`.  Under this identification the conjugation
endomorphism `σ_* = conjEndo X H σ 0` on `H⁰(H, Res_H X)` corresponds to the
residual `G ⧸ H`-action `⟦σ⟧ ↦ X.ρ σ` on `Xᴴ`:
```
σ_* ≫ (H⁰(H, Res_H X) ≅ Xᴴ) = (H⁰(H, Res_H X) ≅ Xᴴ) ≫ (Xᴴ-action of ⟦σ⟧).
```
This is the degree-`0` companion of `conjEndo_comm_shiftUp_δ`; both feed the
equivariance of `invConnecting`.  Proof: cancel the mono
`(shortComplexH0 (Res_H X)).f` (the invariants inclusion `Xᴴ ↪ X`), transport the
`eqToHom` of `conjSubgroup H σ = H` through `H0Iso`, apply
`groupCohomology.map_H0Iso_hom_f` to reduce `conj` to its coefficient map
`x ↦ σ · x`, which is exactly how the residual action acts on invariants. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — degree-0 equivariance of H⁰(H,-) ≅ (-)ᴴ
theorem resH0NatIso_hom_conjEndo_comm (X : Rep k G) (H : Subgroup G) [H.Normal]
    (σ : G) :
    conjEndo X H σ 0 ≫ (resH0NatIso H).hom.app X
      = (resH0NatIso H).hom.app X
          ≫ ModuleCat.ofHom ((X.quotientToInvariants H).ρ (σ : G ⧸ H)) := by
  simp only [resH0NatIso]
  -- Present both `H0Iso.hom` occurrences at their native codomain
  -- `ModuleCat.of k (Res_H X)ᴴ` (defeq to the `quotientToInvariants` object), so the
  -- invariants inclusion `shortComplexH0.f` is composable for the mono cancellation.
  change conjEndo X H σ 0 ≫ (groupCohomology.H0Iso (Rep.res H.subtype X)).hom
      = (groupCohomology.H0Iso (Rep.res H.subtype X)).hom
          ≫ ModuleCat.ofHom ((X.ρ.quotientToInvariants H) (σ : G ⧸ H))
  -- Cancel the invariants inclusion, phrased as `ModuleCat.ofHom subtype` so its
  -- domain matches `H0Iso.hom`'s codomain literally (avoiding a defeq barrier at the
  -- `shortComplexH0.X₁` projection that would block `Category.assoc`).
  have : Mono (ModuleCat.ofHom (Rep.res H.subtype X).ρ.invariants.subtype) :=
    (ModuleCat.mono_iff_injective _).mpr (Submodule.injective_subtype _)
  refine (cancel_mono (ModuleCat.ofHom (Rep.res H.subtype X).ρ.invariants.subtype)).mp ?_
  simp only [conjEndo, Category.assoc]
  -- Transport the `eqToHom` of `conjSubgroup H σ = H` across `H0Iso.hom ≫ subtype`.
  have key : ∀ (K : Subgroup G) (_ : K = H)
      (p : groupCohomology (Rep.res K.subtype X) 0 = groupCohomology (Rep.res H.subtype X) 0),
      eqToHom p ≫ (groupCohomology.H0Iso (Rep.res H.subtype X)).hom
            ≫ ModuleCat.ofHom (Rep.res H.subtype X).ρ.invariants.subtype
        = (groupCohomology.H0Iso (Rep.res K.subtype X)).hom
            ≫ ModuleCat.ofHom (Rep.res K.subtype X).ρ.invariants.subtype := by
    rintro K rfl p
    simp
  rw [key (conjSubgroup H σ) (conjSubgroup_eq_self H σ)]
  -- `conj = groupCohomology.map`; reduce it via `map_H0Iso_hom_f_apply`.
  rw [show conj X H σ 0 = groupCohomology.map (conjHom H σ) (conjCoeff X H σ) 0 from rfl]
  -- Go elementwise: `map_H0Iso_hom_f` and the goal agree only up to Mathlib's `H0` vs
  -- `groupCohomology _ 0` object labels, which plain `rw` cannot see through;
  -- on elements both are the same function.
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  refine
    (groupCohomology.map_H0Iso_hom_f_apply (conjHom H σ) (conjCoeff X H σ) x).trans ?_
  -- On invariants the conjugation coefficient `v ↦ σ · v` is the residual `G ⧸ H`-action of `⟦σ⟧`.
  simp only [ModuleCat.hom_ofHom, Representation.ofQuotient_coe_apply,
    Representation.subrepresentation_apply, LinearMap.coe_restrict_apply, Submodule.coe_subtype]
  rfl

/-- **The degree-`0` `G/H`-equivariant connecting morphism `A₁ᴴ ⟶ H¹(H, A)`.**

Taking `H`-invariants of the defining SES `0 → A → Ind_G A → A₁ → 0` (restricted
to `H`) produces, via the degree-`0`→`1` connecting map
`δ⁰ = groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) 0 1 rfl : H⁰(H, A₁) ⟶ H¹(H, A)`
precomposed with the identification `A₁ᴴ ≅ H⁰(H, A₁)` (`resH0NatIso`, i.e.
`groupCohomology.H0Iso` applied termwise), a morphism of the underlying
`k`-modules
```
A₁ᴴ = (shiftUpInvariantsShortComplex A H).X₃  ⟶  H¹(H, A) = groupCohomology (Res_H A) 1.
```
Both `A₁ᴴ` (with its residual `G ⧸ H`-action from `quotientToInvariantsFunctor`)
and `H¹(H, A)` (with its `conjQuotientRepresentation A H 1` structure) are
`G ⧸ H`-modules, and this map is `G ⧸ H`-equivariant — the degree-`0` analogue of
`conjEndo_comm_shiftUp_δ`. That equivariance is proved via
`resH0NatIso_hom_conjEndo_comm` (identifying the residual action on `A₁ᴴ` with the
degree-`0` conjugation `σ_*` under `H⁰(H, A₁) ≅ A₁ᴴ`) composed with
`conjEndo_comm_shiftUp_δ` at `n = 0`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); foundations:conj (Prop. 1.18)
noncomputable def invConnecting (A : Rep k G) (H : Subgroup G) [H.Normal] :
    (shiftUpInvariantsShortComplex A H).X₃ ⟶
      Rep.of (conjQuotientRepresentation A H 1) :=
  Rep.ofHom
    { toLinearMap := ((resH0NatIso H).inv.app ((shiftUpShortComplex A).X₃) ≫
        groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) 0 1 rfl).hom
      isIntertwining' := fun g => by
        refine QuotientGroup.induction_on g fun σ => ?_
        rw [conjQuotientRepresentation_mk]
        -- Abstract the connecting map `D` first (so the unfolding below leaves it intact), then
        -- unfold `shiftUpShortComplex` and refold `shiftUp`: every `(shiftUpShortComplex A).X₃`
        -- occurrence then reads `shiftUp A`, so the categorical morphisms below fold into the goal.
        set D : groupCohomology (Rep.res H.subtype (shiftUp A)) 0 ⟶
            groupCohomology (Rep.res H.subtype A) 1 :=
          groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) 0 1 rfl with hD
        dsimp only [shiftUpShortComplex, ← shiftUp.eq_1]
        -- `M` and `H0h` are typed with the `groupCohomology _ 0` (co)domain so that the
        -- categorical rewrites below stay type-correct at `instances` transparency.
        set M : ModuleCat.of k ((shiftUp A).quotientToInvariants H).V ⟶
            groupCohomology (Rep.res H.subtype (shiftUp A)) 0 :=
          (resH0NatIso H).inv.app (shiftUp A) with hM
        set H0h : groupCohomology (Rep.res H.subtype (shiftUp A)) 0 ⟶
            ModuleCat.of k ((shiftUp A).quotientToInvariants H).V :=
          (resH0NatIso H).hom.app (shiftUp A) with hH0h
        set ρσ := ModuleCat.ofHom (((shiftUp A).quotientToInvariants H).ρ (σ : G ⧸ H))
          with hρσ
        have step1 : conjEndo (shiftUp A) H σ 0 ≫ H0h = H0h ≫ ρσ :=
          resH0NatIso_hom_conjEndo_comm (shiftUp A) H σ
        have hMH : M ≫ H0h = 𝟙 _ := (resH0NatIso H).inv_hom_id_app (shiftUp A)
        have hHM : H0h ≫ M = 𝟙 _ := (resH0NatIso H).hom_inv_id_app (shiftUp A)
        have inv1 : ρσ ≫ M = M ≫ conjEndo (shiftUp A) H σ 0 := by
          calc ρσ ≫ M
              = (M ≫ H0h) ≫ ρσ ≫ M := by rw [hMH, Category.id_comp]
            _ = M ≫ (H0h ≫ ρσ) ≫ M := by simp only [Category.assoc]
            _ = M ≫ (conjEndo (shiftUp A) H σ 0 ≫ H0h) ≫ M := by rw [step1]
            _ = M ≫ conjEndo (shiftUp A) H σ 0 ≫ H0h ≫ M := by simp only [Category.assoc]
            _ = M ≫ conjEndo (shiftUp A) H σ 0 := by rw [hHM, Category.comp_id]
        have step2 : conjEndo (shiftUp A) H σ 0 ≫ D = D ≫ conjEndo A H σ 1 :=
          (conjEndo_comm_shiftUp_δ A H σ 0).symm
        have heq : ρσ ≫ (M ≫ D) = (M ≫ D) ≫ conjEndo A H σ 1 := by
          rw [← Category.assoc, inv1, Category.assoc, step2, ← Category.assoc]
        have hfin := congrArg (fun m => ModuleCat.Hom.hom m) heq
        simp only [ModuleCat.hom_comp] at hfin
        exact hfin }

/-- The underlying `k`-linear map of `invConnecting`: `resH0NatIso⁻¹` followed by the
degree-`0` connecting map of the `H`-restricted defining SES. The intended unfolding
point of `invConnecting` (its `api-lemma` verdict). -/
lemma invConnecting_forget₂_moduleCat_map (A : Rep k G) (H : Subgroup G) [H.Normal] :
    (forget₂ (Rep k (G ⧸ H)) (ModuleCat k)).map (invConnecting A H) =
      (resH0NatIso H).inv.app ((shiftUpShortComplex A).X₃) ≫
        groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) 0 1 rfl :=
  rfl

/-- **`invConnecting` is an epimorphism.** Since `Ind_G A` is coinduced, the
degree-`1` cohomology `H¹(H, Ind_G A) = 0` vanishes, so the connecting map
`δ⁰ : H⁰(H, A₁) ⟶ H¹(H, A)` of the restricted defining SES is surjective
(`shiftUp_δ_surjective`). Precomposing with the isomorphism `A₁ᴴ ≅ H⁰(H, A₁)`
keeps the underlying `k`-linear map surjective, and `Rep.epi_iff_surjective`
upgrades that to `Epi` in `Rep k (G ⧸ H)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); foundations:dim-shift
lemma invConnecting_epi (A : Rep k G) (H : Subgroup G) [H.Normal] :
    CategoryTheory.Epi (invConnecting A H) := by
  rw [Rep.epi_iff_surjective]
  have h1 : Function.Surjective
      ⇑(groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) 0 1 rfl).hom :=
    (ModuleCat.epi_iff_surjective _).mp (shiftUp_δ_surjective A H)
  have h2 : Function.Surjective
      ⇑((resH0NatIso H).inv.app ((shiftUpShortComplex A).X₃)).hom := by
    have : CategoryTheory.IsIso
        ((resH0NatIso H).inv.app ((shiftUpShortComplex A).X₃)) := inferInstance
    exact (ModuleCat.epi_iff_surjective _).mp inferInstance
  exact h1.comp h2

set_option backward.isDefEq.respectTransparency false in
/-- **Short complex `(b) 0 → B → A₁ᴴ → H¹(H,A) → 0` of `G ⧸ H`-modules.**
`X₁ = B = invSESaB A H` (the image of `g : Iᴴ → A₁ᴴ`), `X₂ = A₁ᴴ =
(shiftUpInvariantsShortComplex A H).X₃`, `X₃ = Rep.of (conjQuotientRepresentation
A H 1) = H¹(H,A)`. Its `f` is the image inclusion `B ↪ A₁ᴴ` (`image.ι` of
`(shiftUpInvariantsShortComplex A H).g`) and its `g` is the degree-`0` connecting
morphism `invConnecting A H`. The complex condition `f ≫ g = 0` holds because
`im(Iᴴ → A₁ᴴ) = ker(invConnecting)` by middle-exactness of the `H`-invariants
4-term sequence (the LES of the `H`-restricted defining SES is exact at
`H⁰(H,A₁)`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — SES (b) of the non-vanishing shift
@[implicit_reducible]
noncomputable def invSESb (A : Rep k G) (H : Subgroup G) [H.Normal] :
    ShortComplex (Rep k (G ⧸ H)) where
  X₁ := invSESaB A H
  X₂ := (shiftUpInvariantsShortComplex A H).X₃
  X₃ := Rep.of (conjQuotientRepresentation A H 1)
  f := CategoryTheory.Limits.image.ι (shiftUpInvariantsShortComplex A H).g
  g := invConnecting A H
  zero := by
    -- Reduce to `g ≫ invConnecting = 0` via the epi `factorThruImage g`
    -- (`factorThruImage g ≫ image.ι g = g`), then use exactness at `H⁰(H,A₁)`.
    -- blueprint.tex foundations:inf-res (Prop. 1.29)
    rw [← cancel_epi (CategoryTheory.Limits.factorThruImage
        (shiftUpInvariantsShortComplex A H).g), ← Category.assoc,
      CategoryTheory.Limits.image.fac, Limits.comp_zero]
    -- Goal: `(shiftUpInvariantsShortComplex A H).g ≫ invConnecting A H = 0`.
    -- The invariants functor `forget₂ (Rep k (G ⧸ H)) (ModuleCat k)` is faithful, so it
    -- suffices to check the equality on underlying `k`-linear maps.
    apply (forget₂ (Rep k (G ⧸ H)) (ModuleCat k)).map_injective
    rw [Functor.map_comp, Functor.map_zero]
    -- `M ≫ D` is the underlying map of `invConnecting`; `hcd` is the LES complex
    -- condition `H⁰(g) ≫ δ = 0` for the `H`-restricted defining SES.
    set M := (resH0NatIso H).inv.app ((shiftUpShortComplex A).X₃) with hMdef
    set D := groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) 0 1 rfl with hDdef
    have hFinv : (forget₂ (Rep k (G ⧸ H)) (ModuleCat k)).map (invConnecting A H)
        = M ≫ D := by
      rw [hMdef, hDdef]
      exact invConnecting_forget₂_moduleCat_map A H
    rw [hFinv]
    -- `resH0NatIso` naturality applied to `g : Ind_G A → A₁`: the invariants map `g`
    -- corresponds to `groupCohomology.map` on `H⁰(H, -)`.
    have nat := (resH0NatIso H).hom.naturality ((shiftUpShortComplex A).g)
    have hom₃M :
        (resH0NatIso H).hom.app ((shiftUpShortComplex A).X₃) ≫ M = 𝟙 _ := by
      rw [hMdef]; exact (resH0NatIso H).hom_inv_id_app _
    have hcd : (Rep.resFunctor H.subtype ⋙ groupCohomology.functor k H 0).map
          ((shiftUpShortComplex A).g) ≫ D = 0 := by
      rw [hDdef]
      exact (groupCohomology.map_cochainsFunctor_shortExact
        (shiftUpShortComplex_res_shortExact A H)).comp_δ 0 1 rfl
    have : CategoryTheory.IsIso
        ((resH0NatIso H).hom.app ((shiftUpShortComplex A).X₂)) := inferInstance
    -- The key complex condition, phrased through the composite functor (all types
    -- line up syntactically here); the goal follows by faithful-functor defeq.
    have hkey : (Rep.quotientToInvariantsFunctor k H ⋙
          forget₂ (Rep k (G ⧸ H)) (ModuleCat k)).map ((shiftUpShortComplex A).g) ≫ M ≫ D
        = 0 := by
      refine (cancel_epi ((resH0NatIso H).hom.app ((shiftUpShortComplex A).X₂))).1 ?_
      rw [← Category.assoc, ← nat, Category.assoc,
        ← Category.assoc ((resH0NatIso H).hom.app ((shiftUpShortComplex A).X₃)) M D,
        hom₃M, Category.id_comp, hcd]
      exact (Limits.comp_zero).symm
    exact hkey

/-- **The `H`-invariants middle short complex `Iᴴ → A₁ᴴ → H¹(H,A)`.**
Unlike `invSESb` (whose `X₁` is the image `B`), this uses the full incoming map
`g = (shiftUpInvariantsShortComplex A H).g : Iᴴ → A₁ᴴ` and the connecting map
`invConnecting A H`. Its middle exactness (`im g = ker(invConnecting)`) is exactly
middle-exactness of the invariants 4-term sequence; short-exactness of `invSESb`
follows by comparing `B = image g` with `Iᴴ` via `factorThruImage`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — invariants middle short complex
@[implicit_reducible]
noncomputable def invMidComplex (A : Rep k G) (H : Subgroup G) [H.Normal] :
    ShortComplex (Rep k (G ⧸ H)) where
  X₁ := (shiftUpInvariantsShortComplex A H).X₂
  X₂ := (shiftUpInvariantsShortComplex A H).X₃
  X₃ := Rep.of (conjQuotientRepresentation A H 1)
  f := (shiftUpInvariantsShortComplex A H).g
  g := invConnecting A H
  zero := by
    -- `g ≫ invConnecting = 0` from the already-proven complex condition of `invSESb`
    -- (`image.ι g ≫ invConnecting = 0`) and `factorThruImage g ≫ image.ι g = g`.
    have h : CategoryTheory.Limits.image.ι (shiftUpInvariantsShortComplex A H).g
        ≫ invConnecting A H = 0 := (invSESb A H).zero
    rw [← CategoryTheory.Limits.image.fac (shiftUpInvariantsShortComplex A H).g,
      Category.assoc, h, Limits.comp_zero]

/-- **Middle-exactness of the invariants short complex `Iᴴ → A₁ᴴ → H¹(H,A)`.**
The LES of the `H`-restricted defining SES `0 → A → Ind_G A → A₁ → 0` is exact at
`H⁰(H,A₁)` (`groupCohomology.mapShortComplex₃_exact` at `(i,j) = (0,1)`:
`H⁰(H,I) →g* H⁰(H,A₁) →δ⁰ H¹(H,A)`). Transport this exactness through the natural
iso `resH0NatIso H` (identifying `H⁰(H,-)` with the invariants module, `g*` with
`(shiftUpInvariantsShortComplex A H).g` and `δ⁰` with `invConnecting`), then reflect
it into `Rep k (G ⧸ H)` via the faithful `forget₂`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — middle-exactness of invariants sequence
lemma invMidComplex_exact (A : Rep k G) (H : Subgroup G) [H.Normal] :
    (invMidComplex A H).Exact := by
  let F : Rep k (G ⧸ H) ⥤ ModuleCat k := forget₂ (Rep k (G ⧸ H)) (ModuleCat k)
  have hSE : ((shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).ShortExact :=
    shiftUpShortComplex_res_shortExact A H
  rw [← ShortComplex.exact_map_iff_of_faithful (invMidComplex A H) F]
  -- `F(invConnecting) = M ≫ D` where `M = (resH0NatIso).inv.app X₃`, `D = δ⁰`.
  set M := (resH0NatIso H).inv.app ((shiftUpShortComplex A).X₃) with hMdef
  set D := groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) 0 1 rfl with hDdef
  have hFinv : F.map (invConnecting A H) = M ≫ D := by
    rw [hMdef, hDdef]
    simp only [F, invConnecting]
    rfl
  -- Iso `(invMidComplex A H).map F ≅ mapShortComplex₃ hSE (0)(1)`.
  let e : (invMidComplex A H).map F ≅
      groupCohomology.mapShortComplex₃ hSE (i := 0) (j := 1) rfl :=
    ShortComplex.isoMk
      (((resH0NatIso H).app ((shiftUpShortComplex A).X₂)).symm)
      (((resH0NatIso H).app ((shiftUpShortComplex A).X₃)).symm)
      (Iso.refl _)
      (((resH0NatIso H).inv.naturality ((shiftUpShortComplex A).g)).symm)
      (by
        -- `M ≫ mapShortComplex₃.g = (F.map invConnecting) ≫ 𝟙`; both sides are `M ≫ D`.
        rw [Iso.refl_hom]
        exact hFinv.symm)
  exact ShortComplex.exact_of_iso e.symm
    (groupCohomology.mapShortComplex₃_exact hSE (i := 0) (j := 1) rfl)

/-- **Short-exactness of `(b) 0 → B → A₁ᴴ → H¹(H,A) → 0`.**
`mono_f` is `image.ι` being a monomorphism; `epi_g` is `invConnecting_epi`;
exactness in the middle (`im(B ↪ A₁ᴴ) = ker(invConnecting)`) transfers from
middle-exactness of the `H`-invariants 4-term sequence — the LES of the
`H`-restricted defining SES `0 → A → Ind_G A → A₁ → 0` is exact at `H⁰(H,A₁)`,
transported through `resH0NatIso`, and `B` is by construction the image of the
incoming map `Iᴴ → A₁ᴴ`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — short-exactness of SES (b)
lemma invSESb_shortExact (A : Rep k G) (H : Subgroup G) [H.Normal] :
    (invSESb A H).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · -- exactness at `A₁ᴴ`: `im(B ↪ A₁ᴴ) = ker(invConnecting)`. Compare `invMidComplex`
    -- (whose `X₁ = Iᴴ`, exact by `invMidComplex_exact`) with `invSESb` (whose `X₁ = B
    -- = image g`) via `φ` with `τ₁ = factorThruImage g` (epi), `τ₂ = τ₃ = 𝟙`.
    -- blueprint.tex foundations:inf-res (Prop. 1.29)
    let φ : invMidComplex A H ⟶ invSESb A H :=
      { τ₁ := CategoryTheory.Limits.factorThruImage
          (shiftUpInvariantsShortComplex A H).g
        τ₂ := 𝟙 _
        τ₃ := 𝟙 _
        comm₁₂ := by
          simp only [invMidComplex, invSESb, Category.comp_id,
            CategoryTheory.Limits.image.fac]
        comm₂₃ := by simp only [invMidComplex, invSESb, Category.comp_id, Category.id_comp] }
    have : CategoryTheory.Epi φ.τ₁ :=
      inferInstanceAs (CategoryTheory.Epi (CategoryTheory.Limits.factorThruImage _))
    have : CategoryTheory.IsIso φ.τ₂ := inferInstanceAs (CategoryTheory.IsIso (𝟙 _))
    have : CategoryTheory.Mono φ.τ₃ := inferInstanceAs (CategoryTheory.Mono (𝟙 _))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 (invMidComplex_exact A H)
  · exact inferInstanceAs (Mono (CategoryTheory.Limits.image.ι
      (shiftUpInvariantsShortComplex A H).g))
  · exact invConnecting_epi A H

/-- **Finite-error transfer from SES (b): `Hⁿ(G/H, B) → Hⁿ(G/H, A₁ᴴ)` has finite
kernel.**

Applying `G/H`-cohomology to `(b) 0 → B → A₁ᴴ → H¹(H,A) → 0` (`invSESb`,
short-exact by `invSESb_shortExact`) gives the long exact sequence, exact in
particular at `Hⁿ(G/H, B)`:
```
Hⁿ⁻¹(G/H, H¹(H,A)) →[δ] Hⁿ(G/H, B) → Hⁿ(G/H, A₁ᴴ)
```
(the segment `mapShortComplex₁`, exact by `groupCohomology.mapShortComplex₁_exact`).  The left term
`Hⁿ⁻¹(G/H, H¹(H,A))` — here `n = m + 1`, so the degree is `m` — is FINITE by
`finite_cohomology_conjQuotient` (`H¹(H,A)` a finite `G/H`-module, `G/H` finite
from `[Finite G]`).  Hence, by `finite_ker_of_exact_finite_source`, the kernel of
the induced map `Hⁿ(G/H, B) → Hⁿ(G/H, A₁ᴴ)` (= `.g` of the exact segment,
induced by the inclusion `B ↪ A₁ᴴ`) is finite.

This is the finite-error transfer fact the `finite_ker_inflation_shift_step`
assembly consumes: `Hⁿ(G/H, B)` and `Hⁿ(G/H, A₁ᴴ)` agree up to a finite error,
and the closure across that error is handled by `finite_ker_comp_of_finite_ker`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — finite-error transfer from SES (b)
theorem finite_ker_cohomologyMap_invSESb_f (A : Rep k G) [Finite G]
    (H : Subgroup G) [H.Normal] (m : ℕ)
    [Finite (groupCohomology (Rep.res H.subtype A) 1)] :
    Finite (LinearMap.ker
      (groupCohomology.mapShortComplex₁ (invSESb_shortExact A H)
        (i := m) (j := m + 1) rfl).g.hom) := by
  -- The left end `Hᵐ(G/H, H¹(H,A))` of the exact segment is finite.
  have : Finite (groupCohomology (invSESb A H).X₃ m) := by
    dsimp only [invSESb]
    exact finite_cohomology_conjQuotient A H 1 le_rfl m
  have : Finite
      (groupCohomology.mapShortComplex₁ (invSESb_shortExact A H)
        (i := m) (j := m + 1) rfl).X₁ :=
    inferInstanceAs (Finite (groupCohomology (invSESb A H).X₃ m))
  -- Exactness of `Hᵐ(H¹(H,A)) →[δ] Hᵐ⁺¹(B) → Hᵐ⁺¹(A₁ᴴ)`.
  have hexact :=
    groupCohomology.mapShortComplex₁_exact (invSESb_shortExact A H) (i := m) (j := m + 1) rfl
  have hfe : Function.Exact
      (groupCohomology.mapShortComplex₁ (invSESb_shortExact A H)
        (i := m) (j := m + 1) rfl).f.hom
      (groupCohomology.mapShortComplex₁ (invSESb_shortExact A H)
        (i := m) (j := m + 1) rfl).g.hom := by
    rw [LinearMap.exact_iff]; exact hexact.moduleCat_range_eq_ker.symm
  exact finite_ker_of_exact_finite_source _ _ hfe

/-- **One dimension-shift reduction step for `ker(inflation)`.**

The single (spectral-sequence-free) homological reduction underlying
`finite_ker_inflation`: finiteness of `ker(inf (shiftUp A) H n)` implies
finiteness of `ker(inf A H (n+1))`, under `[Finite G]` and the finiteness
hypotheses on the `Hⁱ(H, A)`.

Mathematical content (see task class-formations-4-2-1-1-2-1-1-2-2-1-2-2 and
parent notes). Because Mathlib has **no** Lyndon–Hochschild–Serre spectral
sequence, the LHS edge/filtration bound is built by hand via one coinduced
dimension shift. Taking `H`-invariants of the coinduced SES
`0 → A → I → A₁ → 0` (`A₁ = shiftUp A`, `I` acyclic over `G`, `H`, and — after
taking `H`-invariants — over `G/H`) yields the 4-term exact sequence of
`G/H`-modules `0 → Aᴴ → Iᴴ → A₁ᴴ → H¹(H,A) → 0` (since `H¹(H,I)=0`). This does
**not** reuse `shiftUpInvariantsShortComplex` (which assumes `H¹(H,A)=0`); it
splits instead into `(a) 0 → Aᴴ → Iᴴ → B → 0` and
`(b) 0 → B → A₁ᴴ → H¹(H,A) → 0` with `H¹(H,A)` a FINITE `G/H`-module. The
`G/H`-cohomology LES of `(a)` (`Iᴴ` acyclic) gives `Hⁿ(G/H,B) ≅ Hⁿ⁺¹(G/H,Aᴴ)`
(`n ≥ 1`); the LES of `(b)` relates `Hⁿ(G/H,B)` to `Hⁿ(G/H,A₁ᴴ)` with FINITE
error terms `Hⁱ(G/H,H¹(H,A))`. Combined with the inflation-compatibility square
`inf_shiftUpInvariants_δ`, this exhibits `ker(inf A H (n+1))` as built from
`ker(inf (shiftUp A) H n)` and a finite subquotient of `Hⁱ(G/H,H¹(H,A))`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — one dimension-shift step for ker(inf)
theorem finite_ker_inflation_shift_step (A : Rep k G) [Finite G]
    (H : Subgroup G) [H.Normal] [Finite ↥H]
    (n : ℕ) (_hn : 1 ≤ n)
    (_hfin : ∀ i : ℕ, 1 ≤ i →
      Finite (groupCohomology (Rep.res H.subtype A) i))
    (_hker : Finite (LinearMap.ker (inf (shiftUp A) H n).hom)) :
    Finite (LinearMap.ker (inf A H (n + 1)).hom) := by
  -- Write `n = m + 1`.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 _hn)
  -- Local helper: an injective `k`-linear map has finite kernel (`ker = ⊥`).
  have fin_ker_inj : ∀ {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
      [Module k X] [Module k Y] (φ : X →ₗ[k] Y),
      Function.Injective φ → Finite (LinearMap.ker φ) := by
    intro X Y _ _ _ _ φ hφ
    rw [LinearMap.ker_eq_bot.2 hφ]; infer_instance
  -- Local helper: an iso in `ModuleCat k` has injective underlying map.
  have inj_of_iso : ∀ {M N : ModuleCat.{u} k} (φ : M ⟶ N) [CategoryTheory.IsIso φ],
      Function.Injective φ.hom := by
    intro M N φ _
    have h : (CategoryTheory.inv φ).hom.comp φ.hom = LinearMap.id := by
      rw [← ModuleCat.hom_comp, CategoryTheory.IsIso.hom_inv_id, ModuleCat.hom_id]
    refine Function.LeftInverse.injective (g := (CategoryTheory.inv φ).hom) ?_
    intro x
    have := congrArg (fun t : _ →ₗ[k] _ => t x) h
    simp
  -- Local helper: finite kernels are closed under categorical composition (`ModuleCat k`).
  have fin_ker_comp_cat : ∀ {M N O : ModuleCat.{u} k} (α : M ⟶ N) (β : N ⟶ O),
      Finite (LinearMap.ker α.hom) → Finite (LinearMap.ker β.hom) →
      Finite (LinearMap.ker (α ≫ β).hom) := by
    intro M N O α β hα hβ
    have := hα; have := hβ
    rw [ModuleCat.hom_comp]
    exact finite_ker_comp_of_finite_ker α.hom β.hom
  -- Local helper: precomposing by an iso preserves finiteness of the cokernel-side kernel.
  have fin_ker_precomp_iso : ∀ {M N O : ModuleCat.{u} k} (α : M ⟶ N) (β : N ⟶ O)
      [CategoryTheory.IsIso α],
      Finite (LinearMap.ker (α ≫ β).hom) → Finite (LinearMap.ker β.hom) := by
    intro M N O α β _ hfin
    have hb : β.hom = (α ≫ β).hom.comp (CategoryTheory.inv α).hom := by
      rw [ModuleCat.hom_comp, LinearMap.comp_assoc]
      have hid : α.hom.comp (CategoryTheory.inv α).hom = LinearMap.id := by
        rw [← ModuleCat.hom_comp, CategoryTheory.IsIso.inv_hom_id, ModuleCat.hom_id]
      rw [hid, LinearMap.comp_id]
    rw [hb]
    have : Finite (LinearMap.ker (CategoryTheory.inv α).hom) :=
      fin_ker_inj _ (inj_of_iso (CategoryTheory.inv α))
    have : Finite (LinearMap.ker (α ≫ β).hom) := hfin
    exact finite_ker_comp_of_finite_ker (CategoryTheory.inv α).hom (α ≫ β).hom
  -- The `(a)`-connecting map is an iso for `n = m + 1 ≥ 1`.
  have hEiso : CategoryTheory.IsIso (invSESa_δ A H (m + 1)) :=
    isIso_invSESa_δ A H (m + 1) (Nat.succ_pos m)
  -- The `G`-level connecting map `δ_G` is an iso for `n ≥ 1` (`Ind_G A` acyclic).
  have hDiso : CategoryTheory.IsIso
      (groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1) (m + 1 + 1) rfl) :=
    shiftUp_δ_G_iso A (m + 1) (Nat.succ_pos m)
  -- `H¹(H, A)` is finite (needed for the SES `(b)` error term).
  have : Finite (groupCohomology (Rep.res H.subtype A) 1) := _hfin 1 le_rfl
  -- `Pcat` = the `G/H`-cohomology map `Hⁿ(G/H, B) → Hⁿ(G/H, A₁ᴴ)` induced by `B ↪ A₁ᴴ`
  -- (the `.g` of the exact segment of the SES `(b)` LES), finite kernel by (b)-transfer.
  set Pcat := (groupCohomology.mapShortComplex₁ (invSESb_shortExact A H)
      (i := m) (j := m + 1) rfl).g with hPcatdef
  -- Compatibility: `map(mk') coeff = Pcat ≫ inf (shiftUp A) H (m+1)` by functoriality
  -- of `groupCohomology.map` (`map_comp`, `id.comp mk' = mk'`, `Pcat = map(id) (B↪A₁ᴴ)`).
  have hdec : groupCohomology.map (QuotientGroup.mk' H)
        ((Rep.resFunctor (QuotientGroup.mk' H)).map
            (CategoryTheory.Limits.image.ι (shiftUpInvariantsShortComplex A H).g)
          ≫ Rep.ofHom ((shiftUpShortComplex A).X₃.ρ.quotientToInvariants_lift H)) (m + 1)
      = Pcat ≫ inf (shiftUp A) H (m + 1) :=
    groupCohomology.map_comp (MonoidHom.id (G ⧸ H)) (QuotientGroup.mk' H)
      (CategoryTheory.Limits.image.ι (shiftUpInvariantsShortComplex A H).g)
      (Rep.ofHom ((shiftUpShortComplex A).X₃.ρ.quotientToInvariants_lift H)) (m + 1)
  -- Combine with the compatibility square `inf_invSESa_δ`.
  have key :
      invSESa_δ A H (m + 1) ≫ inf A H (m + 1 + 1)
        = (Pcat ≫ inf (shiftUp A) H (m + 1))
          ≫ groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1) (m + 1 + 1) rfl := by
    rw [inf_invSESa_δ A H (m + 1)]
    exact congrArg
      (fun t => t ≫
        groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1) (m + 1 + 1) rfl) hdec
  -- Kernel finiteness of the constituent maps.
  have hP : Finite (LinearMap.ker Pcat.hom) := finite_ker_cohomologyMap_invSESb_f A H m
  have hQ : Finite (LinearMap.ker (inf (shiftUp A) H (m + 1)).hom) := _hker
  have hD : Finite (LinearMap.ker
      (groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1) (m + 1 + 1) rfl).hom) :=
    fin_ker_inj _
      (inj_of_iso (groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1) (m + 1 + 1) rfl))
  -- Assemble finiteness of `ker (R_cat.hom)` where `R_cat = (Pcat ≫ inf(shiftUp)) ≫ δ_G`.
  have hPQ : Finite (LinearMap.ker
      (Pcat ≫ inf (shiftUp A) H (m + 1)).hom) :=
    fin_ker_comp_cat Pcat (inf (shiftUp A) H (m + 1)) hP hQ
  have hR : Finite (LinearMap.ker
      ((Pcat ≫ inf (shiftUp A) H (m + 1))
        ≫ groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1) (m + 1 + 1) rfl).hom) :=
    fin_ker_comp_cat _ _ hPQ hD
  -- Transport across `key` and peel the `(a)` iso.
  have hcomp : Finite (LinearMap.ker
      (invSESa_δ A H (m + 1) ≫ inf A H (m + 1 + 1)).hom) := by
    rw [key]; exact hR
  exact fin_ker_precomp_iso (invSESa_δ A H (m + 1)) (inf A H (m + 1 + 1)) hcomp

/-- **Finiteness of the kernel of inflation (Lyndon–Hochschild–Serre).**

For a finite normal subgroup `H ⊴ G` and a `G`-representation `A`, if every
higher cohomology `Hⁱ(H, A)` of `H` (`i ≥ 1`) is finite, then the kernel of the
ordinary-cohomology inflation `infⁿ : Hⁿ(G/H, Aᴴ) → Hⁿ(G, A)` is finite for
every `n ≥ 1`.

Unlike the five-term inflation–restriction machinery in this file, this carries
**no vanishing hypothesis** on the `Hⁱ(H, A)`; the kernel is instead controlled
as a subquotient of the LHS `E₂`-terms `Hᵖ(G/H, Hq(H,A))` (`q ≥ 1`).

Faithfulness note: the finiteness hypothesis `[Finite G]` is **load-bearing** and
is added relative to the raw signature suggested in the parent task.  Each LHS
`E₂`-term `Hᵖ(G/H, Hq(H,A))` is a cohomology of the *quotient* `G/H`; it is finite
only when `G/H` is finite.  For an infinite quotient the kernel of inflation can
fail to be finite, so `[Finite G]` (whence `G/H` is finite) is required for the
statement to be true.  The downstream caller (a finite Galois group in the
class-formations development) supplies it.

Proof: induction on `n` (`= m + 1`), generalising the coefficient `A`.  The base
`n = 1` is `groupCohomology.H1InfRes` (kernel `= ⊥`); the step reduces `ker(inf A H (m+2))`
to `ker(inf (shiftUp A) H (m+1))` via `finite_ker_inflation_shift_step`, whose
finiteness precondition at `shiftUp A` transfers from that at `A` through the
`H`-level dimension-shift iso `shiftUp_δ_iso`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — LHS kernel-of-inflation finiteness
theorem finite_ker_inflation (A : Rep k G) [Finite G]
    (H : Subgroup G) [H.Normal] [Finite ↥H]
    (n : ℕ) (_hn : 1 ≤ n)
    (_hfin : ∀ i : ℕ, 1 ≤ i → Finite (groupCohomology (Rep.res H.subtype A) i)) :
    Finite (LinearMap.ker (inf A H n).hom) := by
  -- Local helper: an iso in `ModuleCat k` has injective underlying map.
  have inj_of_iso : ∀ {M N : ModuleCat.{u} k} (φ : M ⟶ N) [CategoryTheory.IsIso φ],
      Function.Injective φ.hom := by
    intro M N φ _
    have h : (CategoryTheory.inv φ).hom.comp φ.hom = LinearMap.id := by
      rw [← ModuleCat.hom_comp, CategoryTheory.IsIso.hom_inv_id, ModuleCat.hom_id]
    refine Function.LeftInverse.injective (g := (CategoryTheory.inv φ).hom) ?_
    intro x
    have := congrArg (fun t : _ →ₗ[k] _ => t x) h
    simp
  -- Reduce to a clean statement at degree `m + 1` (`m = n - 1`), generalising the
  -- coefficient module `A` (and its finiteness hypothesis) so the induction can
  -- recurse over `shiftUp A`.
  suffices key : ∀ (m : ℕ) (A : Rep k G),
      (∀ i : ℕ, 1 ≤ i → Finite (groupCohomology (Rep.res H.subtype A) i)) →
      Finite (LinearMap.ker (inf A H (m + 1)).hom) by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact key m A _hfin
  intro m
  induction m with
  | zero =>
    -- **Base `n = 1`.** `inf A H 1 = (groupCohomology.H1InfRes A H).f` is a monomorphism, so its
    -- kernel is `⊥` (subsingleton, hence finite).
    intro A _hfin
    have : Mono (inf A H 1) := (inferInstance : Mono (groupCohomology.H1InfRes A H).f)
    have h : LinearMap.ker (inf A H (0 + 1)).hom = ⊥ :=
      ModuleCat.ker_eq_bot_of_mono (inf A H 1)
    rw [h]; infer_instance
  | succ p ih =>
    -- **Step `n = (p + 1) + 1`.** Feed the induction hypothesis at `shiftUp A`
    -- to the dimension-shift reduction `finite_ker_inflation_shift_step`.
    intro A hfin
    -- The finiteness precondition at `shiftUp A` transfers from `A` via the
    -- `H`-level dimension-shift iso `Hⁱ(H, shiftUp A) ≅ Hⁱ⁺¹(H, A)`.
    have hfin_shift : ∀ i : ℕ, 1 ≤ i →
        Finite (groupCohomology (Rep.res H.subtype (shiftUp A)) i) := by
      intro i hi
      have hiso :
        IsIso (groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) i (i + 1) rfl) :=
        shiftUp_δ_iso A H i (by omega)
      -- `Finite` of the codomain `Hⁱ⁺¹(H, A)` (written via `.X₁`, defeq to `Rep.res H.subtype A`).
      have : Finite (groupCohomology
          (((shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).X₁) (i + 1)) :=
        hfin (i + 1) (by omega)
      exact Finite.of_injective _
        (inj_of_iso (groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) i (i + 1) rfl))
    have hker : Finite (LinearMap.ker (inf (shiftUp A) H (p + 1)).hom) :=
      ih (shiftUp A) hfin_shift
    exact finite_ker_inflation_shift_step A H (p + 1) (by omega) hfin hker

end FiniteKerInflation

section FunctorialKerInflation

open CategoryTheory.Limits

/-!
### Functorial (natural-in-`A`) inflation and its kernel

The finiteness API above (`finite_ker_inflation`) controls `ker(inf A H n)` only
via `Finite (LinearMap.ker (inf A H n).hom)`, which is not functorial in `A` and
therefore cannot be pushed through a filtered colimit of coefficient modules (as
needed by the profinite layer transport, task
`triviality-2-3-1-1-1-3-1-1-1-3-2-2-2`).  We first repackage inflation as a
genuine natural transformation of functors `Rep k G ⥤ ModuleCat k` and expose the
*natural-in-`A`* kernel object `A ↦ ker (inf A H n)` as a functor.  The eventual
natural mono of this kernel functor into the lower cohomologies `Hⁱ(H, A)`
(`1 ≤ i ≤ n-1`) — the colimit-usable form of the LHS dimension-shift edge — is
the remaining part of this deliverable (task
`triviality-2-3-1-1-1-3-1-1-1-3-2-2-1`, in progress), to be built as the
categorical upgrade of `finite_ker_inflation_shift_step`.
-/

set_option backward.isDefEq.respectTransparency false in
/-- **The natural-in-`A` kernel-of-inflation functor.**

`A ↦ ker (inf A H n)`, packaged as a functor `Rep k G ⥤ ModuleCat k` (the
pointwise kernel of Mathlib's inflation natural transformation
`groupCohomology.infNatTrans H n`, whose `app A` is definitionally `inf A H n`).
This is the
functorial upgrade of the finiteness invariant `Finite (ker (inf A H n).hom)`
controlled by `finite_ker_inflation`; unlike the latter it is natural in the
coefficients and hence can be transported through a diagram/colimit of `A`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — natural-in-A kernel of inflation
@[implicit_reducible]
noncomputable def kerInflationFunctor (H : Subgroup G) [H.Normal] (n : ℕ) :
    Rep k G ⥤ ModuleCat k where
  obj A := kernel (inf A H n)
  map {A A'} φ :=
    kernel.map (inf A H n) (inf A' H n)
      ((Rep.quotientToInvariantsFunctor (k := k) H ⋙ groupCohomology.functor k (G ⧸ H) n).map φ)
      ((groupCohomology.functor k G n).map φ)
      ((groupCohomology.infNatTrans (k := k) H n).naturality φ).symm
  map_id A := by
    refine (cancel_mono (kernel.ι (inf A H n))).1 ?_
    simp only [kernel.lift_ι, Category.id_comp, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  map_comp {A A' A''} φ ψ := by
    refine (cancel_mono (kernel.ι (inf A'' H n))).1 ?_
    simp only [kernel.map, kernel.lift_ι, kernel.lift_ι_assoc, Category.assoc,
      CategoryTheory.Functor.comp_map, groupCohomology.functor_map,
      CategoryTheory.Functor.map_comp, groupCohomology.map_id_comp]

@[simp] lemma kerInflationFunctor_obj (H : Subgroup G) [H.Normal] (n : ℕ) (A : Rep k G) :
    (kerInflationFunctor H n).obj A = kernel (inf A H n) := rfl

/-- The `i`-th lower-cohomology *factor* functor, `A ↦ Hⁱ⁺¹(H, A)`, for the
coefficient degree `i + 1`.  As `i` ranges over `Fin (n-1)` this covers exactly
the degrees `1 ≤ i+1 ≤ n-1`.  It is the composite of restriction to `H` and
Mathlib's degree-`(i+1)` group-cohomology functor. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — lower Hⁱ(H,·) factor
noncomputable def lowerCohomologyFactor (H : Subgroup G) (i : ℕ) :
    Rep k G ⥤ ModuleCat k :=
  Rep.resFunctor H.subtype ⋙ groupCohomology.functor k H (i + 1)

@[simp] lemma lowerCohomologyFactor_obj (H : Subgroup G) (i : ℕ) (A : Rep k G) :
    (lowerCohomologyFactor H i).obj A = groupCohomology (Rep.res H.subtype A) (i + 1) := rfl

/-- **The natural-in-`A` target functor of the ker-inflation mono.**

`A ↦ ∏_{i=1}^{n-1} Hⁱ(H, A)`, the finite product (in the functor category
`Rep k G ⥤ ModuleCat k`, computed pointwise) of the lower cohomology factors
`lowerCohomologyFactor H i` for `i : Fin (n-1)` (degrees `1 ≤ i+1 ≤ n-1`).

This is a genuinely faithful target: it is assembled *only* from the lower
cohomologies `groupCohomology (Rep.res H.subtype A) i` with `1 ≤ i ≤ n-1`, and
because the product's projections are the factor evaluations, the object being
`0` forces every `Hⁱ(H, A) = 0` for `1 ≤ i ≤ n-1` — the hypothesis under which
the sibling deliverable exhibits `ker (inf A H n) = 0`.

* Base `n = 1` (and `n = 0`): `Fin (n-1)` is empty, so the product is the
  terminal/zero object — the zero functor, matching `ker (inf A H 1) = ⊥`.

Naturality in `A` and the functor laws are inherited from the functor-category
product; `[Finite G]` is deliberately kept out of the definition. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — natural-in-A target of ker(inf) mono
noncomputable def lowerCohomologyTarget (H : Subgroup G) (n : ℕ) :
    Rep k G ⥤ ModuleCat k :=
  ∏ᶜ (fun i : Fin (n - 1) => lowerCohomologyFactor (k := k) H i.val)

/-!
### The `Q` factor of the dimension-shift reduction, natural in `A`

We reuse `TateCohomology.shiftUpFunctor : Rep k G ⥤ Rep k G` (packaging
`shiftUp` on objects and `shiftUpMap` on morphisms, with its functor laws proved
in `TateCohomology.DimensionShiftFunctor`) to whisker Mathlib's inflation
natural transformation against `A ↦ shiftUp A`, exposing the composite factor `Q`
as a genuine natural transformation of functors `Rep k G ⥤ ModuleCat k`.
-/

/-- **The composite factor `Q` of the dimension-shift reduction, natural in `A`.**

`A ↦ inf (shiftUp A) H (m + 1)`, packaged as a genuine natural transformation of
functors `Rep k G ⥤ ModuleCat k`, obtained by whiskering Mathlib's inflation
natural transformation `groupCohomology.infNatTrans H (m + 1)` (whose `app B` is
definitionally `inf B H (m + 1)`) with `shiftUpFunctor` on the left.

Its domain is `shiftUpFunctor ⋙ (Rep.quotientToInvariantsFunctor H ⋙
groupCohomology.functor k (G ⧸ H) (m+1))`, i.e. `A ↦ Hᵐ⁺¹(G/H, (shiftUp A)ᴴ)`,
and its codomain is `shiftUpFunctor ⋙ groupCohomology.functor k G (m+1)`, i.e.
`A ↦ Hᵐ⁺¹(G, shiftUp A)`.  By construction `app A` is definitionally
`inf (shiftUp A) H (m + 1)` — the factor `Q` of the kernel-of-composite reduction
(`kerInfShift*`).  No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — natural-in-A Q = inf (shiftUp A) H (m+1)
@[implicit_reducible]
noncomputable def infShiftUpNatTrans (H : Subgroup G) [H.Normal] (m : ℕ) :
    shiftUpFunctor ⋙ Rep.quotientToInvariantsFunctor (k := k) H
        ⋙ groupCohomology.functor k (G ⧸ H) (m + 1)
      ⟶ shiftUpFunctor ⋙ groupCohomology.functor k G (m + 1) :=
  CategoryTheory.Functor.whiskerLeft shiftUpFunctor
    (groupCohomology.infNatTrans (k := k) H (m + 1))

/-- `infShiftUpNatTrans H m` evaluated at `A` is definitionally the factor
`Q A = inf (shiftUp A) H (m + 1)`. -/
@[simp] lemma infShiftUpNatTrans_app (H : Subgroup G) [H.Normal] (m : ℕ) (A : Rep k G) :
    (infShiftUpNatTrans H m).app A = inf (shiftUp A) H (m + 1) := rfl

/-- **The composite factor `Pcat` of the dimension-shift reduction.**

The `G/H`-cohomology map `Hᵐ(G/H, B) → Hᵐ(G/H, A₁ᴴ)` induced by the inclusion
`B ↪ A₁ᴴ` (the `.g` of the exact segment of the LES of the invariants SES `(b)`
`0 → B → A₁ᴴ → H¹(H, A) → 0`).  This is the categorical map `Pcat` appearing in
the compatibility square `key` of `finite_ker_inflation_shift_step` (:3481); it is
exposed here so that its kernel — a subobject of `Hᵐ(G/H, H¹(H, A))` — is
available to the kernel-of-composite reduction.  No finiteness hypothesis. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — Pcat factor of the dim-shift reduction
@[implicit_reducible]
noncomputable def kerInfShiftPcat (A : Rep k G) (H : Subgroup G) [H.Normal] (m : ℕ) :
    (groupCohomology.mapShortComplex₁ (invSESb_shortExact A H) (i := m) (j := m + 1) rfl).X₂ ⟶
      (groupCohomology.mapShortComplex₁ (invSESb_shortExact A H) (i := m) (j := m + 1) rfl).X₃ :=
  (groupCohomology.mapShortComplex₁ (invSESb_shortExact A H) (i := m) (j := m + 1) rfl).g

/-- **The compatibility square of the dimension-shift reduction, categorically.**

The content of `key` from `finite_ker_inflation_shift_step` (:3481), stated as a
standalone categorical identity in `ModuleCat k` and unconditional in `A` (no
`[Finite G]`): postcomposing the `(a)`-connecting iso `invSESa_δ` with inflation
factors through `Pcat`, inflation at `shiftUp A`, and the `G`-level connecting
iso `δ_G`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — compatibility square of the dim-shift reduction
lemma kerInfShift_key (A : Rep k G) (H : Subgroup G) [H.Normal] (m : ℕ) :
    invSESa_δ A H (m + 1) ≫ inf A H (m + 1 + 1)
      = (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1))
        ≫ groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1) (m + 1 + 1) rfl := by
  have hdec : groupCohomology.map (QuotientGroup.mk' H)
        ((Rep.resFunctor (QuotientGroup.mk' H)).map
            (CategoryTheory.Limits.image.ι (shiftUpInvariantsShortComplex A H).g)
          ≫ Rep.ofHom ((shiftUpShortComplex A).X₃.ρ.quotientToInvariants_lift H)) (m + 1)
      = kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1) :=
    groupCohomology.map_comp (MonoidHom.id (G ⧸ H)) (QuotientGroup.mk' H)
      (CategoryTheory.Limits.image.ι (shiftUpInvariantsShortComplex A H).g)
      (Rep.ofHom ((shiftUpShortComplex A).X₃.ρ.quotientToInvariants_lift H)) (m + 1)
  rw [inf_invSESa_δ A H (m + 1)]
  exact congrArg
    (fun t => t ≫ groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1) (m + 1 + 1) rfl) hdec

/-!
### Natural-in-`A` packaging of the dimension-shift factors (components 2 & 3)

The compatibility square `kerInfShift_key` is built from four per-`A` morphisms; we
package those that only depend on the `shiftUpFunctor`/`infNatTrans`/`groupCohomology.δ`
functorial substrate as genuine natural transformations between functors
`Rep k G ⥤ ModuleCat k`.  The `kerInfShiftPcat` NatTrans (functoriality of
`invSESb`/`mapShortComplex₁` in `A`, task
`triviality-2-3-1-1-1-3-1-1-1-3-2-2-1-2-1-3-1`) is now built below as
`kerInfShiftPcatNatTrans` (via the natural inclusion `invSESbFNatTrans : B ↪ A₁ᴴ`
whiskered against the `G/H`-cohomology functor).  The natural upgrade of
`kerInfShift_key` itself (task `triviality-2-3-1-1-1-3-1-1-1-3-2-2-1-2-1-3-2`) is
deferred to the child task recorded there.
-/

/-!
**Component 2 (natural in `A`): inflation at `shiftUp A`.**

`A ↦ inf (shiftUp A) H (m+1)` is already packaged above as `infShiftUpNatTrans`
(the whiskering of Mathlib's inflation natural transformation
`groupCohomology.infNatTrans H (m+1)` by the dimension-shift functor
`shiftUpFunctor`), with `infShiftUpNatTrans_app : app A = inf (shiftUp A) H (m+1)`.
We reuse that declaration here rather than re-introduce it.
-/

/-- **Component 3 (natural in `A`): the `G`-level connecting map `δ_G`.**

`A ↦ δ_G := groupCohomology.δ (shiftUpShortComplex_shortExact A) (m+1) (m+2) rfl`, packaged as
a natural transformation `shiftUpFunctor ⋙ Hᵐ⁺¹(G, -) ⟶ Hᵐ⁺²(G, -)`.  Naturality
is the connecting-map naturality `groupCohomology.δ_naturality` applied to the morphism of
shift-up short exact sequences `shiftUpShortComplexHom f` (whose `τ₁ = f` and
`τ₃ = shiftUpMap f = shiftUpFunctor.map f`).  For `n ≥ 1` each component is an iso
(`shiftUp_δ_G_iso`), so this is a natural iso in the relevant degrees. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); foundations:les (Thm. 1.7) — natural-in-A δ_G
@[implicit_reducible]
noncomputable def shiftUpδGNatTrans (H : Subgroup G) [H.Normal] (m : ℕ) :
    shiftUpFunctor ⋙ groupCohomology.functor k G (m + 1)
      ⟶ groupCohomology.functor k G (m + 2) where
  app A := groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1) (m + 1 + 1) rfl
  naturality {A B} f := by
    have h := groupCohomology.δ_naturality (shiftUpShortComplex_shortExact A)
      (shiftUpShortComplex_shortExact B) (shiftUpShortComplexHom f) (m + 1) (m + 1 + 1) rfl
    simp only [Functor.comp_map, groupCohomology.functor_map, shiftUpFunctor_map,
      shiftUpShortComplexHom_τ₁, shiftUpShortComplexHom_τ₃] at h ⊢
    exact h.symm

@[simp] lemma shiftUpδGNatTrans_app (H : Subgroup G) [H.Normal] (m : ℕ) (A : Rep k G) :
    (shiftUpδGNatTrans (k := k) (G := G) H m).app A
      = groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1) (m + 1 + 1) rfl := rfl

/-- **The natural-in-`A` (pointwise) kernel iso of the dimension-shift reduction.**

The categorical upgrade of the iso-peeling in `finite_ker_inflation_shift_step`
(:3481): for `n = m + 2`, the kernel of inflation `inf A H (m+2)` is isomorphic
to the kernel of the composite `Pcat ≫ inf (shiftUp A) H (m+1)`.  Built by peeling
the pre/post isos `invSESa_δ` (via `kernelIsIsoComp`) and `δ_G` (via
`kernelCompMono`, `δ_G` being a mono because it is an iso) around the
compatibility square `kerInfShift_key`.  Unconditional in `A` — `[Finite G]` is
kept out; it is the domain `(kerInflationFunctor H (m+2)).obj A` on the left. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — kernel iso of the dim-shift reduction
@[implicit_reducible]
noncomputable def kerInflationShiftIso (A : Rep k G) (H : Subgroup G) [H.Normal] (m : ℕ) :
    kernel (inf A H (m + 1 + 1)) ≅
      kernel (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1)) := by
  haveI hE : CategoryTheory.IsIso (invSESa_δ A H (m + 1)) :=
    isIso_invSESa_δ A H (m + 1) (Nat.succ_pos m)
  haveI hD : CategoryTheory.IsIso
      (groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1) (m + 1 + 1) rfl) :=
    shiftUp_δ_G_iso A (m + 1) (Nat.succ_pos m)
  haveI hDmono :
    Mono (groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1) (m + 1 + 1) rfl) :=
    @CategoryTheory.IsIso.mono_of_iso _ _ _ _ _ hD
  exact (kernelIsIsoComp (invSESa_δ A H (m + 1)) (inf A H (m + 1 + 1))).symm
    ≪≫ kernelIsoOfEq (kerInfShift_key A H m)
    ≪≫ @kernelCompMono _ _ _ _ _ _
        (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1))
        (groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1) (m + 1 + 1) rfl) _ hDmono

/-!
### The kernel-of-composite short exact sequence of the dimension-shift reduction

With `Pcat = kerInfShiftPcat A H m` and `Q = inf (shiftUp A) H (m + 1)`, we expose
the left-exact kernel-of-composite sequence

  `0 → kernel Pcat → kernel (Pcat ≫ Q) → kernel Q`.

This is the kernel part of Mathlib's long exact sequence
`kernelCokernelCompSequence Pcat Q` for the kernel/cokernel of a composition in an
abelian category (`CategoryTheory.kernelCokernelCompSequence_exact`).  Combined
with the pointwise iso `kerInflationShiftIso` it presents
`kernel (inf A H (m+2))` as a subobject of an extension of
`kernel Pcat ⊆ Hᵐ(G/H, H¹(H, A))` by
`kernel Q = (kerInflationFunctor H (m+1)).obj (shiftUp A)`, feeding the recursion.
No `[Finite G]`: the reduction is unconditional.
-/

/-- The canonical mono `kernel Pcat → kernel (Pcat ≫ Q)`: an element killed by
`Pcat` is killed by the composite `Pcat ≫ Q`.  This is `map' 0 1` of Mathlib's
`kernelCokernelCompSequence`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — mono ker Pcat → ker (Pcat ≫ Q)
@[implicit_reducible]
noncomputable def kerInfShiftKerCompMono (A : Rep k G) (H : Subgroup G) [H.Normal] (m : ℕ) :
    kernel (kerInfShiftPcat A H m) ⟶
      kernel (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1)) :=
  kernel.map (kerInfShiftPcat A H m)
    (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1))
    (𝟙 _) (inf (shiftUp A) H (m + 1)) (by simp)

instance kerInfShiftKerCompMono_mono (A : Rep k G) (H : Subgroup G) [H.Normal] (m : ℕ) :
    Mono (kerInfShiftKerCompMono A H m) := by
  have fac : kerInfShiftKerCompMono A H m
      ≫ kernel.ι (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1))
      = kernel.ι (kerInfShiftPcat A H m) := by
    simp [kerInfShiftKerCompMono]
  exact mono_of_mono_fac fac

/-- The induced map `kernel (Pcat ≫ Q) → kernel Q`: `Pcat` sends an element killed
by `Pcat ≫ Q` to an element killed by `Q`.  Its codomain is definitionally
`kernel Q = (kerInflationFunctor H (m+1)).obj (shiftUp A)`.  This is `map' 1 2` of
Mathlib's `kernelCokernelCompSequence`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — induced map ker (Pcat ≫ Q) → ker Q
@[implicit_reducible]
noncomputable def kerInfShiftKerCompπ (A : Rep k G) (H : Subgroup G) [H.Normal] (m : ℕ) :
    kernel (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1)) ⟶
      kernel (inf (shiftUp A) H (m + 1)) :=
  kernel.map (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1))
    (inf (shiftUp A) H (m + 1)) (kerInfShiftPcat A H m) (𝟙 _)
    (Category.comp_id (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1)))

/-- The codomain of `kerInfShiftKerCompπ` is the kernel-of-inflation functor at
`shiftUp A` in degree `m + 1`. -/
lemma kerInfShiftKerCompπ_codomain (A : Rep k G) (H : Subgroup G) [H.Normal] (m : ℕ) :
    kernel (inf (shiftUp A) H (m + 1))
      = (kerInflationFunctor H (m + 1)).obj (shiftUp A) := rfl

-- Declared seam (dashboard/annotations.json, cause `upstream`): elaborating the `cancel_mono`
-- rewrite and the closing `kernel.condition` needs Mathlib's `kernel` /
-- `HomologicalComplex.HomologySequence.snakeInput` / `groupCohomology` to unfold; no `CFT.*`
-- definition is load-bearing any more (`TateCohomology.shiftUpShortComplex` is
-- `@[implicit_reducible]`).
attribute [local implicit_reducible] HomologicalComplex.homologyFunctor CategoryTheory.ShortComplex.SnakeInput.L₂' HomologicalComplex.HomologySequence.snakeInput groupCohomology.cochainsFunctor in
/-- The composite `kerInfShiftKerCompMono ≫ kerInfShiftKerCompπ = 0`. -/
lemma kerInfShiftKerComp_comp_zero (A : Rep k G) (H : Subgroup G) [H.Normal] (m : ℕ) :
    kerInfShiftKerCompMono A H m ≫ kerInfShiftKerCompπ A H m = 0 := by
  rw [← cancel_mono (kernel.ι (inf (shiftUp A) H (m + 1)))]
  simp only [kerInfShiftKerCompMono, kerInfShiftKerCompπ, Category.assoc,
    kernel.lift_ι, kernel.lift_ι_assoc, Category.comp_id, zero_comp]
  exact kernel.condition (kerInfShiftPcat A H m)

/-- **The kernel-of-composite short complex** `kernel Pcat → kernel (Pcat ≫ Q) →
kernel Q` of the dimension-shift reduction (the kernel part of Mathlib's
`kernelCokernelCompSequence`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — kernel-of-composite short complex
noncomputable def kerInfShiftKerCompShortComplex
    (A : Rep k G) (H : Subgroup G) [H.Normal] (m : ℕ) : ShortComplex (ModuleCat k) :=
  ShortComplex.mk (kerInfShiftKerCompMono A H m) (kerInfShiftKerCompπ A H m)
    (kerInfShiftKerComp_comp_zero A H m)

@[simp] lemma kerInfShiftKerCompShortComplex_f
    (A : Rep k G) (H : Subgroup G) [H.Normal] (m : ℕ) :
    (kerInfShiftKerCompShortComplex A H m).f = kerInfShiftKerCompMono A H m := rfl

@[simp] lemma kerInfShiftKerCompShortComplex_g
    (A : Rep k G) (H : Subgroup G) [H.Normal] (m : ℕ) :
    (kerInfShiftKerCompShortComplex A H m).g = kerInfShiftKerCompπ A H m := rfl

/-- **Left-exactness of the kernel-of-composite sequence.**

`0 → kernel Pcat → kernel (Pcat ≫ Q) → kernel Q` is exact: the mono
`kerInfShiftKerCompMono` is `Mono` (instance above) and the sequence is exact at
the middle `kernel (Pcat ≫ Q)`.  Transferred from
`CategoryTheory.kernelCokernelCompSequence_exact`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — exactness at ker (Pcat ≫ Q)
lemma kerInfShiftKerComp_exact (A : Rep k G) (H : Subgroup G) [H.Normal] (m : ℕ) :
    (kerInfShiftKerCompShortComplex A H m).Exact := by
  have hseq := (kernelCokernelCompSequence_exact (kerInfShiftPcat A H m)
      (inf (shiftUp A) H (m + 1))).exact' 0 1 2
  refine (ShortComplex.exact_iff_of_iso ?_).2 hseq
  exact (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [kerInfShiftKerCompShortComplex, kerInfShiftKerCompMono])
    (by simp [kerInfShiftKerCompShortComplex, kerInfShiftKerCompπ])).symm

/-!
### The `(a)`-SES connecting map `invSESa_δ` as a natural transformation / iso

We upgrade the per-`A` categorical connecting map `invSESa_δ A H n` (iso for
`n ≥ 1` by `isIso_invSESa_δ`) to a natural transformation — in fact a natural
isomorphism for `n ≥ 1` — between honest functors `Rep k G ⥤ ModuleCat k`.

The two functors are the per-`A` source and target of `invSESa_δ`:
`invSESaδSourceFunctor H n : A ↦ Hⁿ(G/H, (invSESa A H).X₃) = Hⁿ(G/H, B)` and
`invSESaδTargetFunctor H n : A ↦ Hⁿ⁺¹(G/H, (invSESa A H).X₁) = Hⁿ⁺¹(G/H, Aᴴ)`,
both obtained by whiskering the group-cohomology functors against the functorial
`(a)`-SES `invSESaFunctor : Rep k G ⥤ ShortComplex (Rep k (G ⧸ H))`.

Naturality is the naturality of the LES connecting map `groupCohomology.δ`
(`groupCohomology.δ_naturality`) evaluated on the functorial `(a)`-SES morphism
`invSESaHom`.  `[Finite G]` is deliberately kept out.
-/

/-- **The defining dimension-shift SES `0 → A → Ind_G A → A₁ → 0` as a functor.**
`A ↦ shiftUpShortComplex A`, with the morphism map `shiftUpShortComplexHom`
(functoriality of `shiftUp`/`indMap`). This packages the per-`A` short complex as
an honest functor `Rep k G ⥤ ShortComplex (Rep k G)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); foundations:dim-shift (Prop.)
@[implicit_reducible]
noncomputable def shiftUpShortComplexFunctor : Rep k G ⥤ ShortComplex (Rep k G) where
  obj A := shiftUpShortComplex A
  map f := shiftUpShortComplexHom f
  map_id A := by
    refine ShortComplex.hom_ext _ _ rfl ?_ ?_
    · exact indFunctor.map_id A
    · exact shiftUpMap_id A
  map_comp f g := by
    refine ShortComplex.hom_ext _ _ rfl ?_ ?_
    · exact indFunctor.map_comp f g
    · exact shiftUpMap_comp f g

/-- **The `H`-invariants of the dimension-shift SES as a functor.**
`A ↦ shiftUpInvariantsShortComplex A H = (shiftUpShortComplex A).map
(quotientToInvariantsFunctor)`, packaged as a functor
`Rep k G ⥤ ShortComplex (Rep k (G ⧸ H))` by whiskering
`shiftUpShortComplexFunctor` with `Q.mapShortComplex` for
`Q = Rep.quotientToInvariantsFunctor k H`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
@[implicit_reducible]
noncomputable def shiftUpInvariantsSCFunctor (H : Subgroup G) [H.Normal] :
    Rep k G ⥤ ShortComplex (Rep k (G ⧸ H)) :=
  shiftUpShortComplexFunctor ⋙ (Rep.quotientToInvariantsFunctor (k := k) H).mapShortComplex

@[simp] lemma shiftUpInvariantsSCFunctor_obj (H : Subgroup G) [H.Normal] (A : Rep k G) :
    (shiftUpInvariantsSCFunctor (k := k) H).obj A = shiftUpInvariantsShortComplex A H := rfl

/-- The arrow-category morphism between the `g`-maps of
`shiftUpInvariantsShortComplex A H` and `shiftUpInvariantsShortComplex A' H`
induced by `φ : A ⟶ A'` (the `g`-square of the functorial morphism
`shiftUpInvariantsSCFunctor.map φ`). Feeding it to `image.map` gives the induced
map on the intermediate modules `B = image g`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
noncomputable def invSESaArrow (H : Subgroup G) [H.Normal] {A A' : Rep k G} (φ : A ⟶ A') :
    Arrow.mk ((shiftUpInvariantsShortComplex A H).g) ⟶
      Arrow.mk ((shiftUpInvariantsShortComplex A' H).g) :=
  Arrow.homMk' ((shiftUpInvariantsSCFunctor H).map φ).τ₂
    ((shiftUpInvariantsSCFunctor H).map φ).τ₃
    ((shiftUpInvariantsSCFunctor H).map φ).comm₂₃

/-- **Functoriality of the `(a)`-SES `0 → Aᴴ → Iᴴ → B → 0` in `A`.**
The morphism `invSESa A H ⟶ invSESa A' H` induced by `φ : A ⟶ A'`: on `X₁`, `X₂`
it is the functorial `H`-invariants of `φ`/`Ind_G φ`, and on the intermediate
module `X₃ = B = image g` it is `image.map` of the induced arrow (functoriality
of the image). The `g`-compatibility `comm₂₃` is exactly `image.factor_map`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
@[implicit_reducible]
noncomputable def invSESaHom (H : Subgroup G) [H.Normal] {A A' : Rep k G} (φ : A ⟶ A') :
    invSESa A H ⟶ invSESa A' H where
  τ₁ := ((shiftUpInvariantsSCFunctor H).map φ).τ₁
  τ₂ := ((shiftUpInvariantsSCFunctor H).map φ).τ₂
  τ₃ := image.map (invSESaArrow H φ)
  comm₁₂ := ((shiftUpInvariantsSCFunctor H).map φ).comm₁₂
  comm₂₃ := (image.factor_map (invSESaArrow H φ)).symm

@[simp] lemma invSESaHom_τ₁ (H : Subgroup G) [H.Normal] {A A' : Rep k G} (φ : A ⟶ A') :
    (invSESaHom H φ).τ₁ = ((shiftUpInvariantsSCFunctor H).map φ).τ₁ := rfl

@[simp] lemma invSESaHom_τ₂ (H : Subgroup G) [H.Normal] {A A' : Rep k G} (φ : A ⟶ A') :
    (invSESaHom H φ).τ₂ = ((shiftUpInvariantsSCFunctor H).map φ).τ₂ := rfl

@[simp] lemma invSESaHom_τ₃ (H : Subgroup G) [H.Normal] {A A' : Rep k G} (φ : A ⟶ A') :
    (invSESaHom H φ).τ₃ = image.map (invSESaArrow H φ) := rfl

/-- **The `(a)`-SES as a functor** `A ↦ invSESa A H`,
`Rep k G ⥤ ShortComplex (Rep k (G ⧸ H))`, packaging `invSESaHom` on morphisms.
The functor laws on `X₁`, `X₂` are those of `shiftUpInvariantsSCFunctor`; on the
intermediate `X₃ = B` they are `image.map_id` / `image.map_comp` (functoriality
of the image). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
@[implicit_reducible]
noncomputable def invSESaFunctor (H : Subgroup G) [H.Normal] :
    Rep k G ⥤ ShortComplex (Rep k (G ⧸ H)) where
  obj A := invSESa A H
  map φ := invSESaHom H φ
  map_id A := by
    refine ShortComplex.hom_ext _ _ ?_ ?_ ?_
    · rw [invSESaHom_τ₁, CategoryTheory.Functor.map_id, ShortComplex.id_τ₁, ShortComplex.id_τ₁]
      with_implicit rfl
    · rw [invSESaHom_τ₂, CategoryTheory.Functor.map_id, ShortComplex.id_τ₂, ShortComplex.id_τ₂]
      with_implicit rfl
    · have harr : invSESaArrow H (𝟙 A)
          = 𝟙 (Arrow.mk ((shiftUpInvariantsShortComplex A H).g)) := by
        refine Arrow.hom_ext _ _ ?_ ?_
        · simp only [invSESaArrow, Arrow.homMk'_left, CategoryTheory.Functor.map_id,
            ShortComplex.id_τ₂, Arrow.id_left]
          with_implicit rfl
        · simp only [invSESaArrow, Arrow.homMk'_right, CategoryTheory.Functor.map_id,
            ShortComplex.id_τ₃, Arrow.id_right]
          with_implicit rfl
      rw [invSESaHom_τ₃, harr, image.map_id, ShortComplex.id_τ₃]
      with_implicit rfl
  map_comp {A A' A''} φ ψ := by
    refine ShortComplex.hom_ext _ _ ?_ ?_ ?_
    · rw [invSESaHom_τ₁, CategoryTheory.Functor.map_comp, ShortComplex.comp_τ₁,
        ShortComplex.comp_τ₁, invSESaHom_τ₁, invSESaHom_τ₁]
    · rw [invSESaHom_τ₂, CategoryTheory.Functor.map_comp, ShortComplex.comp_τ₂,
        ShortComplex.comp_τ₂, invSESaHom_τ₂, invSESaHom_τ₂]
    · have harr : invSESaArrow H (φ ≫ ψ)
          = invSESaArrow H φ ≫ invSESaArrow H ψ := by
        refine Arrow.hom_ext _ _ ?_ ?_
        · simp only [invSESaArrow, Arrow.comp_left, Arrow.homMk'_left,
            CategoryTheory.Functor.map_comp, ShortComplex.comp_τ₂]
        · simp only [invSESaArrow, Arrow.comp_right, Arrow.homMk'_right,
            CategoryTheory.Functor.map_comp, ShortComplex.comp_τ₃]
      rw [invSESaHom_τ₃, harr, image.map_comp, ShortComplex.comp_τ₃, invSESaHom_τ₃,
        invSESaHom_τ₃]

@[simp] lemma invSESaFunctor_obj (H : Subgroup G) [H.Normal] (A : Rep k G) :
    (invSESaFunctor (k := k) H).obj A = invSESa A H := rfl

/-- **Source functor of the `(a)`-SES connecting map** `A ↦ Hⁿ(G/H, B)`, i.e.
the per-`A` domain of `invSESa_δ A H n`, as the functor
`invSESaFunctor ⋙ π₃ ⋙ Hⁿ(G/H, -)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
@[implicit_reducible]
noncomputable def invSESaδSourceFunctor (H : Subgroup G) [H.Normal] (n : ℕ) :
    Rep k G ⥤ ModuleCat k :=
  invSESaFunctor H ⋙ ShortComplex.π₃ ⋙ groupCohomology.functor k (G ⧸ H) n

/-- **Target functor of the `(a)`-SES connecting map** `A ↦ Hⁿ⁺¹(G/H, Aᴴ)`, i.e.
the per-`A` codomain of `invSESa_δ A H n`, as the functor
`invSESaFunctor ⋙ π₁ ⋙ Hⁿ⁺¹(G/H, -)` (with `(invSESa A H).X₁ = Aᴴ`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
@[implicit_reducible]
noncomputable def invSESaδTargetFunctor (H : Subgroup G) [H.Normal] (n : ℕ) :
    Rep k G ⥤ ModuleCat k :=
  invSESaFunctor H ⋙ ShortComplex.π₁ ⋙ groupCohomology.functor k (G ⧸ H) (n + 1)

set_option backward.isDefEq.respectTransparency false in
/-- **The `(a)`-SES connecting map `invSESa_δ` as a natural transformation.**
The natural transformation `invSESaδSourceFunctor H n ⟶ invSESaδTargetFunctor H n`
of functors `Rep k G ⥤ ModuleCat k` whose component at `A` is (definitionally)
`invSESa_δ A H n`. Naturality is `groupCohomology.δ_naturality` applied to the functorial
`(a)`-SES morphism `invSESaHom`. No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — connecting map of SES (a), natural in A
@[implicit_reducible]
noncomputable def invSESaδNatTrans (H : Subgroup G) [H.Normal] (n : ℕ) :
    invSESaδSourceFunctor (k := k) H n ⟶ invSESaδTargetFunctor (k := k) H n where
  app A := invSESa_δ A H n
  naturality {A A'} φ := by
    dsimp only [invSESaδSourceFunctor, invSESaδTargetFunctor, Functor.comp_map,
      Functor.comp_obj]
    rw [ShortComplex.π₃_map, ShortComplex.π₁_map, groupCohomology.functor_map,
      groupCohomology.functor_map]
    exact (groupCohomology.δ_naturality (invSESa_shortExact A H) (invSESa_shortExact A' H)
      (invSESaHom H φ) n (n + 1) rfl).symm

@[simp] lemma invSESaδNatTrans_app (H : Subgroup G) [H.Normal] (n : ℕ) (A : Rep k G) :
    (invSESaδNatTrans H n).app A = invSESa_δ A H n := rfl

/-- **The `(a)`-SES connecting map `invSESa_δ` as a natural isomorphism** for
`n ≥ 1`.  Each component `invSESa_δ A H n` is an iso by `isIso_invSESa_δ` (the
middle term `Iᴴ` is `G/H`-induced, hence acyclic), so the natural transformation
`invSESaδNatTrans` is a natural isomorphism via `NatIso.isIso_of_isIso_app`. No
`[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — connecting map of SES (a) is a NatIso
noncomputable def invSESaδNatIso (H : Subgroup G) [H.Normal] (n : ℕ) (hn : 0 < n) :
    invSESaδSourceFunctor (k := k) H n ≅ invSESaδTargetFunctor (k := k) H n := by
  haveI : ∀ A : Rep k G, IsIso ((invSESaδNatTrans H n).app A) :=
    fun A => isIso_invSESa_δ A H n hn
  haveI : IsIso (invSESaδNatTrans (k := k) H n) := NatIso.isIso_of_isIso_app _
  exact asIso (invSESaδNatTrans (k := k) H n)

/-- **Naturality in `A` of the `H`-invariants dimension-shift short complex.**
A `G`-module map `φ : A ⟶ A'` induces the morphism of `G ⧸ H`-invariants short
complexes `shiftUpInvariantsShortComplex A H ⟶ shiftUpInvariantsShortComplex A' H`,
by applying `Rep.quotientToInvariantsFunctor k H` termwise to the shift-up
short-complex morphism `shiftUpShortComplexHom φ`.  This packages the `X₂ = A₁ᴴ`
component (and its ambient short complex) of the eventual naturality in `A` of the
non-vanishing invariants split; it is the substrate for making `invSESb` — hence
`kerInfShiftPcat` — natural in `A`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — naturality of the invariants short complex
noncomputable def shiftUpInvariantsShortComplexHom {A A' : Rep k G} (φ : A ⟶ A')
    (H : Subgroup G) [H.Normal] :
    shiftUpInvariantsShortComplex A H ⟶ shiftUpInvariantsShortComplex A' H :=
  (Rep.quotientToInvariantsFunctor k H).mapShortComplex.map (shiftUpShortComplexHom φ)

@[simp] lemma shiftUpInvariantsShortComplexHom_τ₃ {A A' : Rep k G} (φ : A ⟶ A')
    (H : Subgroup G) [H.Normal] :
    (shiftUpInvariantsShortComplexHom φ H).τ₃
      = (Rep.quotientToInvariantsFunctor k H).map (shiftUpMap φ) := rfl

/-!
### Functoriality of the SES `(b)` terms in `A` and the `kerInfShiftPcat` NatTrans

We package `kerInfShiftPcat A H m` — the `.g` of `mapShortComplex₁ (invSESb_shortExact
A H) rfl`, i.e. the `G/H`-cohomology map `Hᵐ⁺¹(G/H, B) → Hᵐ⁺¹(G/H, A₁ᴴ)` induced by
the `(b)`-SES inclusion `B ↪ A₁ᴴ` — as a genuine natural transformation of functors
`Rep k G ⥤ ModuleCat k`.

The inclusion `(invSESb A H).f = image.ι (shiftUpInvariantsShortComplex A H).g` is the
`.f` of the short exact sequence `(b)`; its source `B = (invSESb A H).X₁ = invSESaB A H`
and target `A₁ᴴ = (invSESb A H).X₂ = (shiftUpInvariantsShortComplex A H).X₃` are the
`X₃` terms of the already-functorial `(a)`-SES `invSESaFunctor` and the invariants short
complex `shiftUpInvariantsSCFunctor` respectively.  Naturality of `B ↪ A₁ᴴ` in `A` is
the functoriality of the image inclusion (`image.map_ι`) applied to the `g`-square
`invSESaArrow`.  Whiskering the resulting `.f`-natural transformation against
`groupCohomology.functor k (G/H) (m+1)` produces `kerInfShiftPcat` as a NatTrans; by
construction its `app A` is definitionally `kerInfShiftPcat A H m` (`= mapShortComplex₁
… |>.g = homologyMap (cochainsMap id (invSESb A H).f) (m+1)`), and the source/target
functors' objects are definitionally `mapShortComplex₁ (invSESb_shortExact A H) rfl |>.X₂`
and `… .X₃`.
-/

/-- **The left term `B` of the `(b)`-SES as a functor** `A ↦ (invSESb A H).X₁ =
invSESaB A H`, `Rep k G ⥤ Rep k (G ⧸ H)`.  Definitionally `invSESaFunctor H ⋙ π₃`
(the `X₃ = B = image g` of the functorial `(a)`-SES). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
@[implicit_reducible]
noncomputable def invSESbX₁Functor (H : Subgroup G) [H.Normal] :
    Rep k G ⥤ Rep k (G ⧸ H) :=
  invSESaFunctor (k := k) H ⋙ ShortComplex.π₃

@[simp] lemma invSESbX₁Functor_obj (H : Subgroup G) [H.Normal] (A : Rep k G) :
    (invSESbX₁Functor (k := k) H).obj A = (invSESb A H).X₁ := rfl

/-- **The middle term `A₁ᴴ` of the `(b)`-SES as a functor** `A ↦ (invSESb A H).X₂ =
(shiftUpInvariantsShortComplex A H).X₃`, `Rep k G ⥤ Rep k (G ⧸ H)`.  Definitionally
`shiftUpInvariantsSCFunctor H ⋙ π₃`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
@[implicit_reducible]
noncomputable def invSESbX₂Functor (H : Subgroup G) [H.Normal] :
    Rep k G ⥤ Rep k (G ⧸ H) :=
  shiftUpInvariantsSCFunctor (k := k) H ⋙ ShortComplex.π₃

@[simp] lemma invSESbX₂Functor_obj (H : Subgroup G) [H.Normal] (A : Rep k G) :
    (invSESbX₂Functor (k := k) H).obj A = (invSESb A H).X₂ := rfl

/-- **The `(b)`-SES inclusion `B ↪ A₁ᴴ`, natural in `A`.**  The natural
transformation `invSESbX₁Functor H ⟶ invSESbX₂Functor H` whose component at `A` is
`(invSESb A H).f = image.ι (shiftUpInvariantsShortComplex A H).g`.  Naturality is the
functoriality of the image inclusion `image.map_ι` for the `g`-square `invSESaArrow`
(`image.map (invSESaArrow H φ) = (invSESaHom H φ).τ₃` is the induced map on
`B = image g`).  This is the `.f`/`comm₁₂` datum of the (functorial) morphism of
short exact sequences `invSESb A H ⟶ invSESb A' H`; it is exactly the piece needed to
push `kerInfShiftPcat` through `groupCohomology.functor`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — the inclusion B ↪ A₁ᴴ natural in A
@[implicit_reducible]
noncomputable def invSESbFNatTrans (H : Subgroup G) [H.Normal] :
    invSESbX₁Functor (k := k) H ⟶ invSESbX₂Functor (k := k) H where
  app A := (invSESb A H).f
  naturality {A A'} φ := by
    simp only [invSESbX₁Functor, invSESbX₂Functor, Functor.comp_map,
      ShortComplex.π₃_map, invSESaFunctor_obj]
    exact CategoryTheory.Limits.image.map_ι (invSESaArrow H φ)

@[simp] lemma invSESbFNatTrans_app (H : Subgroup G) [H.Normal] (A : Rep k G) :
    (invSESbFNatTrans (k := k) H).app A = (invSESb A H).f := rfl

/-- **`kerInfShiftPcat` as a natural transformation in `A`.**

The per-`A` morphism `kerInfShiftPcat A H m` (definitionally
`mapShortComplex₁ (invSESb_shortExact A H) rfl |>.g`, the `G/H`-cohomology map
`Hᵐ⁺¹(G/H, B) → Hᵐ⁺¹(G/H, A₁ᴴ)` induced by the `(b)`-SES inclusion `B ↪ A₁ᴴ`),
packaged as a natural transformation between the two functors `Rep k G ⥤ ModuleCat k`
`A ↦ (mapShortComplex₁ (invSESb_shortExact A H) rfl).X₂ = Hᵐ⁺¹(G/H, B)` and
`A ↦ (mapShortComplex₁ (invSESb_shortExact A H) rfl).X₃ = Hᵐ⁺¹(G/H, A₁ᴴ)` (see the
`_source_obj`/`_target_obj` identities below).

Built by whiskering the inclusion natural transformation `invSESbFNatTrans` (the `.f`
of the functorial SES `(b)`) against Mathlib's degree-`(m+1)` `G/H`-cohomology functor
`groupCohomology.functor k (G ⧸ H) (m+1)`.  Its `app A` is definitionally
`kerInfShiftPcat A H m` (`kerInfShiftPcatNatTrans_app`); naturality is the
`groupCohomology.functor`-image of the `comm₁₂` square of the SES-`(b)` morphism.  No
`[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — kerInfShiftPcat natural in A
@[implicit_reducible]
noncomputable def kerInfShiftPcatNatTrans (H : Subgroup G) [H.Normal] (m : ℕ) :
    invSESbX₁Functor (k := k) H ⋙ groupCohomology.functor k (G ⧸ H) (m + 1)
      ⟶ invSESbX₂Functor (k := k) H ⋙ groupCohomology.functor k (G ⧸ H) (m + 1) :=
  CategoryTheory.Functor.whiskerRight (invSESbFNatTrans (k := k) H)
    (groupCohomology.functor k (G ⧸ H) (m + 1))

/-- `kerInfShiftPcatNatTrans H m` evaluated at `A` is definitionally the per-`A`
morphism `kerInfShiftPcat A H m`. -/
@[simp] lemma kerInfShiftPcatNatTrans_app (H : Subgroup G) [H.Normal] (m : ℕ) (A : Rep k G) :
    (kerInfShiftPcatNatTrans (k := k) H m).app A = kerInfShiftPcat A H m := rfl

/-- The source functor of `kerInfShiftPcatNatTrans H m` has, at `A`, object the `X₂` of
`mapShortComplex₁ (invSESb_shortExact A H) rfl` (i.e. `Hᵐ⁺¹(G/H, B)`) — confirming the
NatTrans lives between exactly the two `mapShortComplex₁` functors of the deliverable. -/
lemma kerInfShiftPcatNatTrans_source_obj (H : Subgroup G) [H.Normal] (m : ℕ) (A : Rep k G) :
    (invSESbX₁Functor (k := k) H ⋙ groupCohomology.functor k (G ⧸ H) (m + 1)).obj A
      = (groupCohomology.mapShortComplex₁ (invSESb_shortExact A H)
          (i := m) (j := m + 1) rfl).X₂ := rfl

/-- The target functor of `kerInfShiftPcatNatTrans H m` has, at `A`, object the `X₃` of
`mapShortComplex₁ (invSESb_shortExact A H) rfl` (i.e. `Hᵐ⁺¹(G/H, A₁ᴴ)`). -/
lemma kerInfShiftPcatNatTrans_target_obj (H : Subgroup G) [H.Normal] (m : ℕ) (A : Rep k G) :
    (invSESbX₂Functor (k := k) H ⋙ groupCohomology.functor k (G ⧸ H) (m + 1)).obj A
      = (groupCohomology.mapShortComplex₁ (invSESb_shortExact A H)
          (i := m) (j := m + 1) rfl).X₃ := rfl

/-!
### The compatibility square `kerInfShift_key`, natural in `A`

We upgrade the per-`A` categorical identity `kerInfShift_key A H m` to an equality
of *natural transformations* between the functors `Rep k G ⥤ ModuleCat k`

  `A ↦ Hᵐ⁺¹(G/H, B)`   (source)   and   `A ↦ Hᵐ⁺²(G, A)`   (target).

Both sides of `kerInfShift_key` are assembled from the natural-in-`A` components
built above:

* **LHS** `A ↦ invSESa_δ A H (m+1) ≫ inf A H (m+2)` is
  `invSESaδNatTrans H (m+1) ≫ groupCohomology.infNatTrans H (m+2)`
  (the `(a)`-SES connecting map followed by Mathlib's inflation NatTrans, whose
  `app A` are `invSESa_δ A H (m+1)` and `inf A H (m+2)`).  Its source functor
  `invSESaδSourceFunctor H (m+1) = invSESaFunctor H ⋙ π₃ ⋙ Hᵐ⁺¹(G/H,-)` is
  definitionally `invSESbX₁Functor H ⋙ Hᵐ⁺¹(G/H,-)` and its target middle functor
  `invSESaδTargetFunctor H (m+1) = invSESaFunctor H ⋙ π₁ ⋙ Hᵐ⁺²(G/H,-)` is
  definitionally the source `quotientToInvariantsFunctor H ⋙ Hᵐ⁺²(G/H,-)` of
  `infNatTrans H (m+2)` (since `(invSESa A H).X₁ = Aᴴ` and
  `(shiftUpShortComplexHom φ).τ₁ = φ`).

* **RHS** `A ↦ (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m+1)) ≫ δ_G` is
  `kerInfShiftPcatNatTrans H m ≫ infShiftUpNatTrans H m ≫ shiftUpδGNatTrans H m`
  (component 1: `kerInfShiftPcat`; component 2: `inf (shiftUp -) H (m+1)`;
  component 3: `δ_G = groupCohomology.δ …`).  The middle functors line up definitionally:
  the target of `kerInfShiftPcatNatTrans` (`invSESbX₂Functor H ⋙ Hᵐ⁺¹(G/H,-)`) is
  the source of `infShiftUpNatTrans` (`shiftUpFunctor ⋙ quotientToInvariantsFunctor
  H ⋙ Hᵐ⁺¹(G/H,-)`), and the target of `infShiftUpNatTrans`
  (`shiftUpFunctor ⋙ Hᵐ⁺¹(G,-)`) is the source of `shiftUpδGNatTrans`.

The NatTrans equality reduces, componentwise (`NatTrans.ext`), to
`kerInfShift_key A H m` (up to the associativity `Category.assoc`); this is the
compatibility square natural in `A`, ready to feed the `kernel.map` naturality
squares that assemble the target NatIso in the parent task.
-/

/-- **The LHS of the compatibility square, natural in `A`.**
`A ↦ invSESa_δ A H (m+1) ≫ inf A H (m+2)`, as a natural transformation
`invSESaδSourceFunctor H (m+1) ⟶ Hᵐ⁺²(G,-)`, assembled from the `(a)`-connecting
NatTrans `invSESaδNatTrans` and Mathlib's inflation NatTrans
`groupCohomology.infNatTrans` in degree `m+2`.  No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — LHS of the compatibility square, natural in A
@[implicit_reducible]
noncomputable def kerInfShiftKeyLHSNatTrans (H : Subgroup G) [H.Normal] (m : ℕ) :
    invSESaδSourceFunctor (k := k) H (m + 1) ⟶ groupCohomology.functor k G (m + 2) :=
  invSESaδNatTrans H (m + 1) ≫ groupCohomology.infNatTrans (k := k) H (m + 2)

@[simp] lemma kerInfShiftKeyLHSNatTrans_app (H : Subgroup G) [H.Normal] (m : ℕ) (A : Rep k G) :
    (kerInfShiftKeyLHSNatTrans (k := k) H m).app A
      = invSESa_δ A H (m + 1) ≫ inf A H (m + 1 + 1) := rfl

/-- **The RHS of the compatibility square, natural in `A`.**
`A ↦ (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m+1)) ≫ δ_G`, as a natural
transformation with the *same* source/target functors as
`kerInfShiftKeyLHSNatTrans`, assembled from the three components
`kerInfShiftPcatNatTrans` (component 1), `infShiftUpNatTrans` (component 2) and
`shiftUpδGNatTrans` (component 3).  No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — RHS of the compatibility square, natural in A
@[implicit_reducible]
noncomputable def kerInfShiftKeyRHSNatTrans (H : Subgroup G) [H.Normal] (m : ℕ) :
    invSESaδSourceFunctor (k := k) H (m + 1) ⟶ groupCohomology.functor k G (m + 2) :=
  kerInfShiftPcatNatTrans (k := k) H m ≫ infShiftUpNatTrans H m ≫ shiftUpδGNatTrans H m

@[simp] lemma kerInfShiftKeyRHSNatTrans_app (H : Subgroup G) [H.Normal] (m : ℕ) (A : Rep k G) :
    (kerInfShiftKeyRHSNatTrans (k := k) H m).app A
      = kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1)
        ≫ groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1) (m + 1 + 1) rfl := rfl

-- Declared seam (dashboard/annotations.json, cause `upstream`): the `change` to the componentwise
-- identity unfolds Mathlib's `groupCohomology.functor` / `cochainsFunctor` /
-- `HomologicalComplex.homologyFunctor`; the `CFT.*` wrappers (`shiftUpFunctor`,
-- `shiftUpShortComplex`) are `@[implicit_reducible]`.
attribute [local implicit_reducible] HomologicalComplex.homologyFunctor CategoryTheory.ShortComplex.SnakeInput.L₂' HomologicalComplex.HomologySequence.snakeInput CategoryTheory.ShortComplex.π₃ groupCohomology.infNatTrans groupCohomology.cochainsFunctor in
/-- **The compatibility square of the dimension-shift reduction, natural in `A`.**

The categorical upgrade of `kerInfShift_key A H m` from a per-`A` identity to an
equality of natural transformations between the functors `Rep k G ⥤ ModuleCat k`
`invSESaδSourceFunctor H (m+1)` (`= A ↦ Hᵐ⁺¹(G/H, B)`) and
`groupCohomology.functor k G (m+2)` (`= A ↦ Hᵐ⁺²(G, A)`).  The LHS composite
`invSESaδNatTrans ≫ infNatTrans` equals the RHS composite
`kerInfShiftPcatNatTrans ≫ infShiftUpNatTrans ≫ shiftUpδGNatTrans`; componentwise
(`NatTrans.ext`) this is exactly `kerInfShift_key A H m`.  No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — compatibility square natural in A
theorem kerInfShiftKey_natTrans (H : Subgroup G) [H.Normal] (m : ℕ) :
    kerInfShiftKeyLHSNatTrans (k := k) H m = kerInfShiftKeyRHSNatTrans (k := k) H m := by
  refine NatTrans.ext (funext fun A => ?_)
  change invSESa_δ A H (m + 1) ≫ inf A H (m + 1 + 1)
      = kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1)
        ≫ groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1) (m + 1 + 1) rfl
  rw [kerInfShift_key A H m, Category.assoc]

/-!
### The `H¹(H, ·)` factor as a functorial `G ⧸ H`-module (`X₃` of `invSESb`)

The residual `G ⧸ H`-conjugation module `A ↦ Rep.of (conjQuotientRepresentation A H n)`
(the `X₃ = Hⁿ(H, A)` term of `invSESb`) is natural in the coefficient module `A`:
a `G`-map `φ : A ⟶ A'` induces the genuine group-cohomology functoriality map
`Hⁿ(H, A) ⟶ Hⁿ(H, A')`, which commutes with the residual conjugation action.
The underlying `k`-linear map is the *real* cohomology map, not a placeholder.
-/

/-- **Transport of the group-cohomology functoriality map across a subgroup
equality.** For `K = K'` and `φ : A ⟶ A'`, the functoriality map
`Hⁿ(K, A) ⟶ Hⁿ(K, A')` transported (via the `eqToHom`s induced by `K = K'`)
matches the corresponding map over `K'`.  Proved by substituting `K = K'`, after
which both `eqToHom`s collapse to the identity.  This is the coefficient-module
naturality companion of `conj_eqToHom_transport`. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — naturality of the cohomology map in the subgroup
theorem groupCohomology_map_res_eqToHom_transport {A A' : Rep k G} (φ : A ⟶ A')
    {K K' : Subgroup G} (h : K = K') (n : ℕ) :
    groupCohomology.map (MonoidHom.id K) ((Rep.resFunctor K.subtype).map φ) n
        ≫ eqToHom (show groupCohomology (Rep.res K.subtype A') n
            = groupCohomology (Rep.res K'.subtype A') n by rw [h])
      = eqToHom (show groupCohomology (Rep.res K.subtype A) n
            = groupCohomology (Rep.res K'.subtype A) n by rw [h])
        ≫ groupCohomology.map (MonoidHom.id K') ((Rep.resFunctor K'.subtype).map φ) n := by
  subst h; simp

/-- **Naturality of the conjugation endomorphism `σ_*` in the coefficient module.**

For a normal `H ⊴ G`, `σ : G`, `n : ℕ` and a `G`-map `φ : A ⟶ A'`, the
group-cohomology functoriality map `Hⁿ(H, A) ⟶ Hⁿ(H, A')` intertwines the
conjugation endomorphisms `conjEndo A H σ n` and `conjEndo A' H σ n`.  Proved from
naturality of the conjugation map in `A` (`conj_naturality`) together with the
subgroup-equality transport `groupCohomology_map_res_eqToHom_transport`
(`conjEndo = conj ≫ eqToHom (conjSubgroup_eq_self …)`). -/
-- blueprint.tex foundations:conj (Prop. 1.18) — σ_* is natural in the coefficient module
theorem conjEndo_naturality {A A' : Rep k G} (φ : A ⟶ A') (H : Subgroup G) [H.Normal]
    (σ : G) (n : ℕ) :
    groupCohomology.map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map φ) n
        ≫ conjEndo A' H σ n
      = conjEndo A H σ n
        ≫ groupCohomology.map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map φ) n := by
  simp only [conjEndo]
  rw [← Category.assoc, conj_naturality φ H σ n, Category.assoc,
    groupCohomology_map_res_eqToHom_transport φ (conjSubgroup_eq_self H σ) n,
    ← Category.assoc]

/-- **The `H¹(H, ·)` factor of `invSESb`, natural in `A`.**

Given `φ : A ⟶ A'`, the `G ⧸ H`-module map
`Rep.of (conjQuotientRepresentation A H n) ⟶ Rep.of (conjQuotientRepresentation A' H n)`
whose underlying `k`-linear map is the genuine group-cohomology functoriality map
`Hⁿ(H, A) ⟶ Hⁿ(H, A')` (i.e.
`(Rep.resFunctor H.subtype ⋙ groupCohomology.functor k H n).map φ`).  The
intertwining obligation with the residual `G ⧸ H`-conjugation action is
`conjEndo_naturality`.  For `n = 1` this is the `X₃` factor of `invSESb`.  No
`[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); foundations:conj (Prop. 1.18)
noncomputable def conjQuotientHom {A A' : Rep k G} (φ : A ⟶ A') (H : Subgroup G) [H.Normal]
    (n : ℕ) :
    Rep.of (conjQuotientRepresentation A H n) ⟶ Rep.of (conjQuotientRepresentation A' H n) :=
  Rep.ofHom
    { toLinearMap :=
        ((Rep.resFunctor H.subtype ⋙ groupCohomology.functor k H n).map φ).hom
      isIntertwining' := fun g => by
        refine QuotientGroup.induction_on g fun σ => ?_
        rw [conjQuotientRepresentation_mk, conjQuotientRepresentation_mk]
        have h2 := congrArg (fun m => ModuleCat.Hom.hom m) (conjEndo_naturality φ H σ n)
        simp only [ModuleCat.hom_comp] at h2
        exact h2.symm }

/-- The underlying `k`-linear map of `conjQuotientHom` is the genuine
group-cohomology functoriality map `Hⁿ(H, A) ⟶ Hⁿ(H, A')`. -/
@[simp] lemma conjQuotientHom_hom {A A' : Rep k G} (φ : A ⟶ A') (H : Subgroup G) [H.Normal]
    (n : ℕ) :
    (conjQuotientHom φ H n).hom.toLinearMap
      = ((Rep.resFunctor H.subtype ⋙ groupCohomology.functor k H n).map φ).hom := rfl

/-- **The `H¹(H, ·)`-factor functor** `A ↦ Rep.of (conjQuotientRepresentation A H n)`,
`Rep k G ⥤ Rep k (G ⧸ H)`, with morphism part `conjQuotientHom`.  Its functor laws
are inherited from the group-cohomology functor `Rep.resFunctor H.subtype ⋙
groupCohomology.functor k H n` via `conjQuotientHom_hom`.  No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); foundations:conj (Prop. 1.18)
@[implicit_reducible]
noncomputable def conjQuotientFunctor (H : Subgroup G) [H.Normal] (n : ℕ) :
    Rep k G ⥤ Rep k (G ⧸ H) where
  obj A := Rep.of (conjQuotientRepresentation A H n)
  map φ := conjQuotientHom φ H n
  map_id A := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    rw [conjQuotientHom_hom, CategoryTheory.Functor.map_id]
    rfl
  map_comp {A A' A''} φ ψ := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    rw [conjQuotientHom_hom, CategoryTheory.Functor.map_comp]
    rfl

@[simp] lemma conjQuotientFunctor_obj (H : Subgroup G) [H.Normal] (n : ℕ) (A : Rep k G) :
    (conjQuotientFunctor H n).obj A = Rep.of (conjQuotientRepresentation A H n) := rfl

@[simp] lemma conjQuotientFunctor_map {A A' : Rep k G} (φ : A ⟶ A') (H : Subgroup G) [H.Normal]
    (n : ℕ) :
    (conjQuotientFunctor H n).map φ = conjQuotientHom φ H n := rfl

/-- **Naturality in `A` of the degree-`0` connecting morphism `invConnecting`.**

The degree-`0` `G ⧸ H`-equivariant connecting map `A₁ᴴ ⟶ H¹(H, A)` is natural in
the coefficient module `A`: a `G`-map `φ : A ⟶ A'` induces the commuting square
```
     A₁ᴴ  ──invConnecting A H──▶  H¹(H, A)
      │                              │
(shiftUpMap φ)ᴴ                conjQuotientHom φ H 1
      ▼                              ▼
     A'₁ᴴ ──invConnecting A' H─▶  H¹(H, A')
```
i.e.
`(shiftUpInvariantsShortComplexHom φ H).τ₃ ≫ invConnecting A' H
  = invConnecting A H ≫ conjQuotientHom φ H 1`.

Proof: reduce to the underlying `k`-modules via the faithful
`forget₂ (Rep k (G ⧸ H)) (ModuleCat k)` (`map_injective`), then factor the square
as (a) naturality of `resH0NatIso.inv` at `shiftUpMap φ` (identifying `A₁ᴴ` with
`H⁰(H, A₁)`), and (b) naturality of the long-exact-sequence connecting map
`groupCohomology.δ` (`groupCohomology.δ_naturality`) for the morphism of `H`-restricted defining
SESs
`(Rep.resFunctor H.subtype).mapShortComplex.map (shiftUpShortComplexHom φ)`
(the degree-`0` companion of `conjEndo_comm_shiftUp_δ`).  This is the crux of
`invSESb` naturality.  No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem invConnectingNaturality {A A' : Rep k G} (φ : A ⟶ A')
    (H : Subgroup G) [H.Normal] :
    (shiftUpInvariantsShortComplexHom φ H).τ₃ ≫ invConnecting A' H
      = invConnecting A H ≫ conjQuotientHom φ H 1 := by
  apply (forget₂ (Rep k (G ⧸ H)) (ModuleCat k)).map_injective
  rw [Functor.map_comp, Functor.map_comp]
  -- Underlying `k`-linear maps of the two connecting morphisms `M ≫ δ⁰`.
  have hcA : (forget₂ (Rep k (G ⧸ H)) (ModuleCat k)).map (invConnecting A H)
      = (resH0NatIso H).inv.app (shiftUp A)
        ≫ groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) 0 1 rfl :=
    invConnecting_forget₂_moduleCat_map A H
  have hcA' : (forget₂ (Rep k (G ⧸ H)) (ModuleCat k)).map (invConnecting A' H)
      = (resH0NatIso H).inv.app (shiftUp A')
        ≫ groupCohomology.δ (shiftUpShortComplex_res_shortExact A' H) 0 1 rfl :=
    invConnecting_forget₂_moduleCat_map A' H
  -- Underlying map of the `H¹(H, ·)` component: the genuine cohomology map.
  have hcj : (forget₂ (Rep k (G ⧸ H)) (ModuleCat k)).map (conjQuotientHom φ H 1)
      = groupCohomology.map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map φ) 1 := by
    rw [Rep.forget₂_moduleCat_map, conjQuotientHom_hom, Functor.comp_map,
      groupCohomology.functor_map, ModuleCat.ofHom_hom]
  -- Underlying map of the `X₃` invariants component: `forget₂ (quotientToInv.map (shiftUpMap φ))`.
  have hτ : (forget₂ (Rep k (G ⧸ H)) (ModuleCat k)).map ((shiftUpInvariantsShortComplexHom φ H).τ₃)
      = (Rep.quotientToInvariantsFunctor k H ⋙ forget₂ (Rep k (G ⧸ H)) (ModuleCat k)).map
          (shiftUpMap φ) := by
    rw [shiftUpInvariantsShortComplexHom_τ₃]; rfl
  rw [hcA, hcA', hcj, hτ]
  -- (a) Naturality of `resH0NatIso.inv` at `shiftUpMap φ` (identifying `A₁ᴴ` with `H⁰(H, A₁)`).
  have hnat := (resH0NatIso H).inv.naturality (shiftUpMap φ)
  have hg0eq : (Rep.resFunctor H.subtype ⋙ groupCohomology.functor k H 0).map (shiftUpMap φ)
      = groupCohomology.map (MonoidHom.id H)
          ((Rep.resFunctor H.subtype).map (shiftUpMap φ)) 0 := rfl
  rw [hg0eq] at hnat
  -- (b) Naturality of the LES connecting map `groupCohomology.δ` for the `H`-restricted
  -- defining-SES morphism.
  have hles := groupCohomology.δ_naturality (shiftUpShortComplex_res_shortExact A H)
    (shiftUpShortComplex_res_shortExact A' H)
    ((Rep.resFunctor H.subtype).mapShortComplex.map (shiftUpShortComplexHom φ)) 0 1 rfl
  have hF1 : ((Rep.resFunctor H.subtype).mapShortComplex.map (shiftUpShortComplexHom φ)).τ₁
      = (Rep.resFunctor H.subtype).map φ := rfl
  have hF3 : ((Rep.resFunctor H.subtype).mapShortComplex.map (shiftUpShortComplexHom φ)).τ₃
      = (Rep.resFunctor H.subtype).map (shiftUpMap φ) := rfl
  rw [hF1, hF3] at hles
  -- Assemble (a) + (b) into the naturality square (all intermediate identifications are `rfl`).
  calc
    (Rep.quotientToInvariantsFunctor k H ⋙ forget₂ (Rep k (G ⧸ H)) (ModuleCat k)).map
          (shiftUpMap φ)
        ≫ ((resH0NatIso H).inv.app (shiftUp A')
          ≫ groupCohomology.δ (shiftUpShortComplex_res_shortExact A' H) 0 1 rfl)
      = ((Rep.quotientToInvariantsFunctor k H ⋙ forget₂ (Rep k (G ⧸ H)) (ModuleCat k)).map
            (shiftUpMap φ)
          ≫ (resH0NatIso H).inv.app (shiftUp A'))
          ≫ groupCohomology.δ (shiftUpShortComplex_res_shortExact A' H) 0 1 rfl :=
        (Category.assoc _ _ _).symm
    _ = ((resH0NatIso H).inv.app (shiftUp A)
          ≫ groupCohomology.map (MonoidHom.id H)
              ((Rep.resFunctor H.subtype).map (shiftUpMap φ)) 0)
          ≫ groupCohomology.δ (shiftUpShortComplex_res_shortExact A' H) 0 1 rfl :=
        congrArg (· ≫ groupCohomology.δ (shiftUpShortComplex_res_shortExact A' H) 0 1 rfl) hnat
    _ = (resH0NatIso H).inv.app (shiftUp A)
          ≫ (groupCohomology.map (MonoidHom.id H)
                ((Rep.resFunctor H.subtype).map (shiftUpMap φ)) 0
              ≫ groupCohomology.δ (shiftUpShortComplex_res_shortExact A' H) 0 1 rfl) :=
        Category.assoc _ _ _
    _ = (resH0NatIso H).inv.app (shiftUp A)
          ≫ (groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) 0 1 rfl
              ≫ groupCohomology.map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map φ) 1) :=
        (congrArg ((resH0NatIso H).inv.app (shiftUp A) ≫ ·) hles).symm
    _ = ((resH0NatIso H).inv.app (shiftUp A)
            ≫ groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) 0 1 rfl)
          ≫ groupCohomology.map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map φ) 1 :=
        (Category.assoc _ _ _).symm

/-!
### The natural-in-`A` kernel iso of the dimension-shift reduction

With all three ingredient natural transformations (`invSESaδNatTrans`,
`kerInfShiftPcatNatTrans`, `infShiftUpNatTrans`, `shiftUpδGNatTrans`) and the
natural compatibility square `kerInfShiftKey_natTrans` in hand, we upgrade the
pointwise iso `kerInflationShiftIso A H m` to a genuine natural isomorphism of
functors `Rep k G ⥤ ModuleCat k`, between `kerInflationFunctor H (m+2)` and the
pointwise-kernel functor `kerInfShiftCompFunctor H m` of
`A ↦ kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m+1)`.  Naturality is derived from
the `kernel.map`/`kernelIsoOfEq`/`kernelCompMono` peeling of `kerInflationShiftIso`
together with the inverse-naturality of the `(a)`-connecting `NatIso`
(`invSESaδNatTrans`), exactly the categorical isos of the pointwise iso.  No
`[Finite G]`.
-/

/-- Compatibility of the functoriality map of `kerInflationFunctor` with the
kernel inclusion: `map φ ≫ ι = ι ≫ (lower `G/H`-cohomology-of-invariants map)`.
Definitionally `kernel.lift_ι` (the map is `kernel.map`, i.e. a `kernel.lift`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
@[reassoc]
lemma kerInflationFunctor_map_comp_ι (H : Subgroup G) [H.Normal] (n : ℕ)
    {A A' : Rep k G} (φ : A ⟶ A') :
    (kerInflationFunctor (k := k) H n).map φ ≫ kernel.ι (inf A' H n)
      = kernel.ι (inf A H n)
        ≫ (Rep.quotientToInvariantsFunctor (k := k) H
            ⋙ groupCohomology.functor k (G ⧸ H) n).map φ :=
  kernel.lift_ι _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- **The natural-in-`A` target (pointwise) kernel functor of the dim-shift
reduction.** `A ↦ kernel (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1))`,
the pointwise kernel of the composite natural transformation
`kerInfShiftPcatNatTrans H m ≫ infShiftUpNatTrans H m` (whose `app A` is
definitionally `kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1)`).  The
functoriality map is the induced `kernel.map` between the two composite kernels;
naturality of the composite NatTrans provides the required square.  This is the
codomain of `kerInflationShiftIso`, packaged as a functor `Rep k G ⥤ ModuleCat k`.
No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — target kernel functor of the dim-shift reduction
@[implicit_reducible]
noncomputable def kerInfShiftCompFunctor (H : Subgroup G) [H.Normal] (m : ℕ) :
    Rep k G ⥤ ModuleCat k where
  obj A := kernel (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1))
  map {A A'} φ :=
    kernel.map _ _
      ((invSESbX₁Functor (k := k) H ⋙ groupCohomology.functor k (G ⧸ H) (m + 1)).map φ)
      ((shiftUpFunctor ⋙ groupCohomology.functor k G (m + 1)).map φ)
      ((kerInfShiftPcatNatTrans (k := k) H m ≫ infShiftUpNatTrans H m).naturality φ).symm
  map_id A := by
    refine (cancel_mono (kernel.ι _)).1 ?_
    simp only [kernel.lift_ι, Category.id_comp, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  map_comp {A A' A''} φ ψ := by
    refine (cancel_mono (kernel.ι _)).1 ?_
    simp only [kernel.map, kernel.lift_ι, kernel.lift_ι_assoc, Category.assoc,
      CategoryTheory.Functor.map_comp]

@[simp] lemma kerInfShiftCompFunctor_obj (H : Subgroup G) [H.Normal] (m : ℕ) (A : Rep k G) :
    (kerInfShiftCompFunctor (k := k) H m).obj A
      = kernel (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1)) := rfl

/-- Compatibility of the functoriality map of `kerInfShiftCompFunctor` with the
kernel inclusion.  Definitionally `kernel.lift_ι`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
@[reassoc]
lemma kerInfShiftCompFunctor_map_comp_ι (H : Subgroup G) [H.Normal] (m : ℕ)
    {A A' : Rep k G} (φ : A ⟶ A') :
    (kerInfShiftCompFunctor (k := k) H m).map φ
        ≫ kernel.ι (kerInfShiftPcat A' H m ≫ inf (shiftUp A') H (m + 1))
      = kernel.ι (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1))
        ≫ (invSESbX₁Functor (k := k) H ⋙ groupCohomology.functor k (G ⧸ H) (m + 1)).map φ :=
  kernel.lift_ι _ _ _

-- Declared seam (dashboard/annotations.json, cause `upstream`): the `slice_lhs`/`kernel.lift_ι`
-- peeling is elaborated against Mathlib's `kernel` / `SnakeInput.L₂'` / `groupCohomology`
-- spellings; no `CFT.*` definition is load-bearing any more.
set_option backward.isDefEq.respectTransparency false in
/-- The forward map of `kerInflationShiftIso`, postcomposed with the kernel
inclusion of the RHS composite and then with the `(a)`-connecting iso
`invSESa_δ`, peels to the domain kernel inclusion `ι (inf A H (m+2))`.  This
isolates the single non-`kernel.ι`/non-`invSESa_δ` content of the pointwise iso;
stated without `CategoryTheory.inv` so it elaborates unconditionally, and drives
the naturality square. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
@[reassoc]
lemma kerInflationShiftIso_hom_comp_ι_δ (A : Rep k G) (H : Subgroup G) [H.Normal] (m : ℕ) :
    (kerInflationShiftIso A H m).hom
        ≫ kernel.ι (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1))
        ≫ invSESa_δ A H (m + 1)
      = kernel.ι (inf A H (m + 2)) := by
  have hE : CategoryTheory.IsIso (invSESa_δ A H (m + 1)) :=
    isIso_invSESa_δ A H (m + 1) (Nat.succ_pos m)
  have hD : CategoryTheory.IsIso
      (groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1) (m + 1 + 1) rfl) :=
    shiftUp_δ_G_iso A (m + 1) (Nat.succ_pos m)
  have hDmono :
    Mono (groupCohomology.δ (shiftUpShortComplex_shortExact A) (m + 1) (m + 1 + 1) rfl) :=
    @CategoryTheory.IsIso.mono_of_iso _ _ _ _ _ hD
  -- Peel the pre/post categorical isos; the trailing `invSESa_δ` cancels the `inv`
  -- exposed by `kernelIsIsoComp_inv` via `IsIso.inv_hom_id`.  Each `kernel.lift ≫ ι`
  -- reduction is isolated with `slice_lhs` (the special `hasKernel_iso_comp`
  -- instance on `invSESa_δ ≫ inf` blocks whole-chain `rw`/`simp`).
  unfold kerInflationShiftIso
  simp only [Iso.trans_hom, Iso.symm_hom, kernelCompMono_hom, kernelIsIsoComp_inv,
    Category.assoc]
  -- The six `erw`s below are kept: each passes as plain `rw` only under this declaration's
  -- flag, and each fails the strict re-test (`set_option backward.isDefEq.respectTransparency
  -- true in with_implicit rw [_]`): the pattern meets Mathlib's `kernel`/`inv` instance
  -- arguments and the `(Rep.quotientToInvariantsFunctor k H).obj A` object label (upstream).
  slice_lhs 3 4 => rw [kernel.lift_ι]
  slice_lhs 2 3 => rw [kernelIsoOfEq_hom_comp_ι]
  slice_lhs 1 2 => rw [kernel.lift_ι]
  rw [Category.assoc]
  rw [CategoryTheory.IsIso.inv_hom_id]
  rw [Category.comp_id]

/-- **Naturality square of the dimension-shift kernel iso.**

The naturality identity making the pointwise isos `kerInflationShiftIso A H m`
assemble into a natural transformation: for `φ : A ⟶ A'`,
`(kerInflationFunctor H (m+2)).map φ ≫ (iso A').hom = (iso A).hom ≫
(kerInfShiftCompFunctor H m).map φ`.

Proved by cancelling the mono composite `kernel.ι (kerInfShiftPcat A' H m ≫
inf (shiftUp A') H (m+1)) ≫ invSESa_δ A' H (m+1)` (kernel inclusion of the RHS
composite, then the iso `(a)`-connecting map), then peeling both sides to
`kernel.ι (inf A H (m+2)) ≫ (quotientToInvariants ⋙ Hᵐ⁺²(G/H,-)).map φ` via
`kerInflationShiftIso_hom_comp_ι_δ`, `kerInflationFunctor_map_comp_ι`,
`kerInfShiftCompFunctor_map_comp_ι` and the forward naturality
`(invSESaδNatTrans H (m+1)).naturality φ`.

The delicate point is the `kerInfShiftPcat`/`inf (shiftUp -)` defeq boundary
(codomain `(mapShortComplex₁ (invSESb_shortExact A') rfl).X₃` vs domain
`(shiftUp A').quotientToInvariants H`): reassociating *across* the seam composite
`ι (Pcat ≫ inf) ≫ invSESa_δ` via `rw`/`erw [Category.assoc]` re-typechecks the
boundary and exceeds 800000 heartbeats.  We avoid it entirely by working in term
mode (ELABORATION.md technique 11): the seam is written *once* (grouped) as the
`cancel_mono` argument, and every subsequent step only regroups *around* the
grouped seam with `Category.assoc`/`congrArg` — feeding the pre-elaborated peeling
and functoriality lemmas — so no rewrite motive ever re-forms the seam. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — naturality of the dim-shift kernel iso
theorem kerInflationShiftNatIso_naturality (H : Subgroup G) [H.Normal] (m : ℕ)
    {A A' : Rep k G} (φ : A ⟶ A') :
    (kerInflationFunctor (k := k) H (m + 2)).map φ ≫ (kerInflationShiftIso A' H m).hom
      = (kerInflationShiftIso A H m).hom ≫ (kerInfShiftCompFunctor (k := k) H m).map φ := by
  have hE' : CategoryTheory.IsIso (invSESa_δ A' H (m + 1)) :=
    isIso_invSESa_δ A' H (m + 1) (Nat.succ_pos m)
  have hm1 : Mono (kernel.ι
      (kerInfShiftPcat A' H m ≫ inf (shiftUp A') H (m + 1))) := inferInstance
  have hm2 : Mono (invSESa_δ A' H (m + 1)) := inferInstance
  have : Mono (kernel.ι (kerInfShiftPcat A' H m ≫ inf (shiftUp A') H (m + 1))
      ≫ invSESa_δ A' H (m + 1)) := CategoryTheory.mono_comp' hm1 hm2
  -- The forward naturality of the `(a)`-connecting iso, in the exact
  -- `invSESbX₁Functor` shape produced by `kerInfShiftCompFunctor_map_comp_ι`
  -- (which is definitionally `invSESaδSourceFunctor`) and the
  -- `quotientToInvariants` shape produced by `kerInflationFunctor_map_comp_ι`.
  have htail :
      (invSESbX₁Functor (k := k) H ⋙ groupCohomology.functor k (G ⧸ H) (m + 1)).map φ
            ≫ invSESa_δ A' H (m + 1)
        = invSESa_δ A H (m + 1)
          ≫ (Rep.quotientToInvariantsFunctor (k := k) H
              ⋙ groupCohomology.functor k (G ⧸ H) (m + 2)).map φ :=
    (invSESaδNatTrans (k := k) H (m + 1)).naturality φ
  -- Peel both sides against the (mono) composite `ι P' ≫ δa'` — the exact seam
  -- term of the already-typechecked `kerInflationShiftIso_hom_comp_ι_δ`.  We keep
  -- that seam *grouped* throughout and only regroup around it (never re-form it by
  -- reassociating across the defeq boundary), so every `rw` motive stays cheap.
  refine (cancel_mono (kernel.ι
      (kerInfShiftPcat A' H m ≫ inf (shiftUp A') H (m + 1))
        ≫ invSESa_δ A' H (m + 1))).1 ?_
  have factL :
      ((kerInflationFunctor (k := k) H (m + 2)).map φ ≫ (kerInflationShiftIso A' H m).hom)
          ≫ (kernel.ι (kerInfShiftPcat A' H m ≫ inf (shiftUp A') H (m + 1))
              ≫ invSESa_δ A' H (m + 1))
        = kernel.ι (inf A H (m + 2))
          ≫ (Rep.quotientToInvariantsFunctor (k := k) H
              ⋙ groupCohomology.functor k (G ⧸ H) (m + 2)).map φ :=
    -- Term-mode (technique 11): regroup around the seam with `Category.assoc`,
    -- then feed the pre-elaborated peeling lemma to `congrArg` so no `rw` motive
    -- ever re-typechecks across the `ι P' ≫ δa'` defeq boundary.
    (Category.assoc _ _ _).trans <|
      (congrArg (fun t => (kerInflationFunctor (k := k) H (m + 2)).map φ ≫ t)
          (kerInflationShiftIso_hom_comp_ι_δ A' H m)).trans
        (kerInflationFunctor_map_comp_ι H (m + 2) φ)
  have factR :
      ((kerInflationShiftIso A H m).hom ≫ (kerInfShiftCompFunctor (k := k) H m).map φ)
          ≫ (kernel.ι (kerInfShiftPcat A' H m ≫ inf (shiftUp A') H (m + 1))
              ≫ invSESa_δ A' H (m + 1))
        = kernel.ι (inf A H (m + 2))
          ≫ (Rep.quotientToInvariantsFunctor (k := k) H
              ⋙ groupCohomology.functor k (G ⧸ H) (m + 2)).map φ :=
    -- Same term-mode peel on the RHS: regroup, apply the (reassoc) functoriality
    -- of `kerInfShiftCompFunctor`, then the forward naturality `htail`, then the
    -- (reassoc) peeling lemma — all via `congrArg`, never crossing the seam.
    (Category.assoc _ _ _).trans <|
      (congrArg (fun t => (kerInflationShiftIso A H m).hom ≫ t)
          (kerInfShiftCompFunctor_map_comp_ι_assoc (k := k) H m φ
            (invSESa_δ A' H (m + 1)))).trans <|
        (congrArg (fun t => (kerInflationShiftIso A H m).hom
              ≫ kernel.ι (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1)) ≫ t)
            htail).trans
          (kerInflationShiftIso_hom_comp_ι_δ_assoc A H m _)
  exact factL.trans factR.symm

/-- **The natural-in-`A` kernel iso of the dimension-shift reduction.**

The natural isomorphism `kerInflationFunctor H (m+2) ≅ kerInfShiftCompFunctor H m`
of functors `Rep k G ⥤ ModuleCat k`, whose component at `A` is (definitionally)
the pointwise iso `kerInflationShiftIso A H m` (recall `m + 2 = m + 1 + 1`), i.e.
`ker (inf A H (m+2)) ≅ ker (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m+1))`.
Naturality is `kerInflationShiftNatIso_naturality`.  The components are exactly
the categorical isos of the pointwise iso — no bare bijection, no lost
naturality.  No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — dim-shift kernel iso, natural in A
@[implicit_reducible]
noncomputable def kerInflationShiftNatIso (H : Subgroup G) [H.Normal] (m : ℕ) :
    kerInflationFunctor (k := k) H (m + 2) ≅ kerInfShiftCompFunctor (k := k) H m :=
  NatIso.ofComponents (fun A => kerInflationShiftIso A H m)
    (fun {_ _} φ => kerInflationShiftNatIso_naturality H m φ)

/-- `kerInflationShiftNatIso H m` evaluated at `A` is definitionally the pointwise
iso `kerInflationShiftIso A H m`. -/
@[simp] lemma kerInflationShiftNatIso_hom_app (H : Subgroup G) [H.Normal] (m : ℕ) (A : Rep k G) :
    (kerInflationShiftNatIso (k := k) H m).hom.app A = (kerInflationShiftIso A H m).hom := rfl

/-! ### The full morphism of short exact sequences `(b)` and its consequences

With the three coefficient-level naturality pieces now in hand — the image factor
`τ₁` (`invSESaHom`/`invSESbFNatTrans`), the middle factor
`τ₂ = (shiftUpInvariantsShortComplexHom φ H).τ₃`, and the `H¹(H,·)` factor
`τ₃ = conjQuotientHom φ H 1` — we assemble the genuine morphism of short exact
sequences `(b)` induced by `φ : A ⟶ A'`.  The two commuting squares are exactly the
sibling naturality lemmas: `comm₁₂` is the naturality of the inclusion
`invSESbFNatTrans` (`image.map_ι`) and `comm₂₃` is `invConnectingNaturality`.

This is the explicit `invSESbHom` requested by the deliverable; the natural-in-`A`
form of the `.g`-factor `kerInfShiftPcat` was already delivered — more directly —
by `kerInfShiftPcatNatTrans` (whiskering `invSESbFNatTrans` against
`groupCohomology.functor`, needing only the `.f`/`comm₁₂` datum). -/

/-- **The morphism of `(b)`-short-exact-sequences induced by `φ : A ⟶ A'`.**
`τ₁` = the induced map on the image `B = image g` (`image.map (invSESaArrow H φ)`,
compatible with `image.ι` via `image.map_ι`); `τ₂` = the `X₃ = A₁ᴴ` component of the
invariants short-complex morphism `shiftUpInvariantsShortComplexHom φ H`; `τ₃` = the
`H¹(H,·)` functoriality map `conjQuotientHom φ H 1`.  `comm₁₂` is the naturality of
the inclusion natural transformation `invSESbFNatTrans` and `comm₂₃` is
`invConnectingNaturality`.  No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — morphism of SES (b) natural in A
noncomputable def invSESbHom {A A' : Rep k G} (φ : A ⟶ A')
    (H : Subgroup G) [H.Normal] :
    invSESb A H ⟶ invSESb A' H where
  τ₁ := CategoryTheory.Limits.image.map (invSESaArrow H φ)
  τ₂ := (shiftUpInvariantsShortComplexHom φ H).τ₃
  τ₃ := conjQuotientHom φ H 1
  comm₁₂ := (invSESbFNatTrans (k := k) H).naturality φ
  comm₂₃ := invConnectingNaturality φ H

@[simp] lemma invSESbHom_τ₁ {A A' : Rep k G} (φ : A ⟶ A') (H : Subgroup G) [H.Normal] :
    (invSESbHom φ H).τ₁ = CategoryTheory.Limits.image.map (invSESaArrow H φ) := rfl

@[simp] lemma invSESbHom_τ₂ {A A' : Rep k G} (φ : A ⟶ A') (H : Subgroup G) [H.Normal] :
    (invSESbHom φ H).τ₂ = (shiftUpInvariantsShortComplexHom φ H).τ₃ := rfl

@[simp] lemma invSESbHom_τ₃ {A A' : Rep k G} (φ : A ⟶ A') (H : Subgroup G) [H.Normal] :
    (invSESbHom φ H).τ₃ = conjQuotientHom φ H 1 := rfl

/-- The middle (`X₂`) factor of `invSESbHom` agrees with the `X₂`-functor's map
`(invSESbX₂Functor H).map φ`, confirming `invSESbHom`'s `τ₂` is the same coefficient
map that `kerInfShiftPcatNatTrans` transports.  Definitionally `rfl`. -/
lemma invSESbHom_τ₂_eq_functor_map {A A' : Rep k G} (φ : A ⟶ A')
    (H : Subgroup G) [H.Normal] :
    (invSESbHom φ H).τ₂ = (invSESbX₂Functor (k := k) H).map φ := rfl

/-- The image (`X₁`) factor of `invSESbHom` agrees with the `X₁`-functor's map
`(invSESbX₁Functor H).map φ` (the induced map on `B = image g`).  Definitionally
`rfl`. -/
lemma invSESbHom_τ₁_eq_functor_map {A A' : Rep k G} (φ : A ⟶ A')
    (H : Subgroup G) [H.Normal] :
    (invSESbHom φ H).τ₁ = (invSESbX₁Functor (k := k) H).map φ := rfl

/-!
### The kernel-of-composite short exact sequence, natural in `A`

With the factors `Pcat = kerInfShiftPcatNatTrans H m` and `Q = infShiftUpNatTrans H m`
now available as natural transformations of functors `Rep k G ⥤ ModuleCat k`, we
assemble the pointwise-kernel functors `A ↦ kernel (Pcat A)` and
`A ↦ kernel (Pcat A ≫ Q A)` (mirroring `kerInflationFunctor`), lift the per-`A`
maps `kerInfShiftKerCompMono`/`…π` to natural transformations, and package the
natural-in-`A` kernel-of-composite short complex.  The codomain kernel functor
`A ↦ kernel (Q A)` is definitionally `shiftUpFunctor ⋙ kerInflationFunctor H (m+1)`
(`kerInfShiftKerCompπ_codomain`).  No `[Finite G]`: the whole reduction is
unconditional.
-/

/-- **The composite factor `Pcat ≫ Q`, natural in `A`.**  The vertical composite
`kerInfShiftPcatNatTrans H m ≫ infShiftUpNatTrans H m`, whose `app A` is
definitionally `kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m+1)` — the map whose
kernel is the middle term of the kernel-of-composite SES.  Its source functor is
`invSESbX₁Functor H ⋙ Hᵐ⁺¹(G/H,-)` and its target is
`shiftUpFunctor ⋙ Hᵐ⁺¹(G,-)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — Pcat ≫ Q natural in A
noncomputable def kerInfShiftCompNatTrans (H : Subgroup G) [H.Normal] (m : ℕ) :
    invSESbX₁Functor (k := k) H ⋙ groupCohomology.functor k (G ⧸ H) (m + 1)
      ⟶ shiftUpFunctor ⋙ groupCohomology.functor k G (m + 1) :=
  kerInfShiftPcatNatTrans (k := k) H m ≫ infShiftUpNatTrans H m

@[simp] lemma kerInfShiftCompNatTrans_app (H : Subgroup G) [H.Normal] (m : ℕ) (A : Rep k G) :
    (kerInfShiftCompNatTrans (k := k) H m).app A
      = kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- **The natural-in-`A` kernel functor of `Pcat`:** `A ↦ kernel (kerInfShiftPcat A H m)`.
Mirrors `kerInflationFunctor`: the morphism part is `kernel.map …` using the
naturality square of `kerInfShiftPcatNatTrans`.  No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — natural-in-A kernel of Pcat
@[implicit_reducible]
noncomputable def kerInfShiftKerPcatFunctor (H : Subgroup G) [H.Normal] (m : ℕ) :
    Rep k G ⥤ ModuleCat k where
  obj A := kernel (kerInfShiftPcat A H m)
  map {A A'} φ :=
    kernel.map (kerInfShiftPcat A H m) (kerInfShiftPcat A' H m)
      ((invSESbX₁Functor (k := k) H ⋙ groupCohomology.functor k (G ⧸ H) (m + 1)).map φ)
      ((invSESbX₂Functor (k := k) H ⋙ groupCohomology.functor k (G ⧸ H) (m + 1)).map φ)
      ((kerInfShiftPcatNatTrans (k := k) H m).naturality φ).symm
  map_id A := by
    refine (cancel_mono (kernel.ι (kerInfShiftPcat A H m))).1 ?_
    simp only [kernel.lift_ι, Category.id_comp, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  map_comp {A A' A''} φ ψ := by
    refine (cancel_mono (kernel.ι (kerInfShiftPcat A'' H m))).1 ?_
    simp only [kernel.lift_ι, kernel.lift_ι_assoc, Category.assoc,
      CategoryTheory.Functor.map_comp]

@[simp] lemma kerInfShiftKerPcatFunctor_obj (H : Subgroup G) [H.Normal] (m : ℕ) (A : Rep k G) :
    (kerInfShiftKerPcatFunctor H m).obj A = kernel (kerInfShiftPcat A H m) := rfl

/-- Compatibility of the functoriality map of `kerInfShiftKerPcatFunctor` with the
kernel inclusion: `map φ ≫ ι = ι ≫ (lower source-`B`-term cohomology map)`.
Definitionally `kernel.lift_ι` (the map is `kernel.map`, i.e. a `kernel.lift`).
Analogue of `kerInflationFunctor_map_comp_ι`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — kerInfShiftKerPcat functoriality vs. kernel.ι
@[reassoc]
lemma kerInfShiftKerPcatFunctor_map_comp_ι (H : Subgroup G) [H.Normal] (m : ℕ)
    {A A' : Rep k G} (φ : A ⟶ A') :
    (kerInfShiftKerPcatFunctor (k := k) H m).map φ ≫ kernel.ι (kerInfShiftPcat A' H m)
      = kernel.ι (kerInfShiftPcat A H m)
        ≫ (invSESbX₁Functor (k := k) H ⋙ groupCohomology.functor k (G ⧸ H) (m + 1)).map φ :=
  kernel.lift_ι _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- **The natural-in-`A` kernel functor of the composite `Pcat ≫ Q`:**
`A ↦ kernel (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m+1))` — the middle term of
the kernel-of-composite SES.  Its morphism part is `kernel.map …` using the
naturality square of the composite `kerInfShiftCompNatTrans`.  No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — natural-in-A kernel of Pcat ≫ Q
@[implicit_reducible]
noncomputable def kerInfShiftKerCompFunctor (H : Subgroup G) [H.Normal] (m : ℕ) :
    Rep k G ⥤ ModuleCat k where
  obj A := kernel (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1))
  map {A A'} φ :=
    kernel.map (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1))
      (kerInfShiftPcat A' H m ≫ inf (shiftUp A') H (m + 1))
      ((invSESbX₁Functor (k := k) H ⋙ groupCohomology.functor k (G ⧸ H) (m + 1)).map φ)
      ((shiftUpFunctor ⋙ groupCohomology.functor k G (m + 1)).map φ)
      ((kerInfShiftCompNatTrans (k := k) H m).naturality φ).symm
  map_id A := by
    refine (cancel_mono (kernel.ι (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1)))).1 ?_
    simp only [kernel.lift_ι, Category.id_comp, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  map_comp {A A' A''} φ ψ := by
    refine (cancel_mono
      (kernel.ι (kerInfShiftPcat A'' H m ≫ inf (shiftUp A'') H (m + 1)))).1 ?_
    simp only [kernel.lift_ι, kernel.lift_ι_assoc, Category.assoc,
      CategoryTheory.Functor.map_comp]

@[simp] lemma kerInfShiftKerCompFunctor_obj (H : Subgroup G) [H.Normal] (m : ℕ) (A : Rep k G) :
    (kerInfShiftKerCompFunctor H m).obj A
      = kernel (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1)) := rfl

/-- The codomain kernel functor `A ↦ kernel (Q A)` of the SES is definitionally
`shiftUpFunctor ⋙ kerInflationFunctor H (m+1)` (objectwise
`kerInfShiftKerCompπ_codomain`). -/
lemma kerInfShiftKerCompCodomainFunctor_obj (H : Subgroup G) [H.Normal] (m : ℕ) (A : Rep k G) :
    (shiftUpFunctor ⋙ kerInflationFunctor H (m + 1)).obj A
      = kernel (inf (shiftUp A) H (m + 1)) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- **The natural-in-`A` codomain kernel functor `A ↦ kernel (Q A)`:**
`A ↦ kernel (inf (shiftUp A) H (m+1))`, packaged as a functor `Rep k G ⥤ ModuleCat k`
with morphism part `kernel.map …` using the naturality square of the `Q` natural
transformation `infShiftUpNatTrans`.  It is definitionally equal to
`shiftUpFunctor ⋙ kerInflationFunctor H (m+1)` (`kerInfShiftKerQFunctor_eq`); we use
this explicit presentation so its `map` reduces cleanly for the `π`-naturality
square.  No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — natural-in-A kernel of Q
@[implicit_reducible]
noncomputable def kerInfShiftKerQFunctor (H : Subgroup G) [H.Normal] (m : ℕ) :
    Rep k G ⥤ ModuleCat k where
  obj A := kernel (inf (shiftUp A) H (m + 1))
  map {A A'} φ :=
    kernel.map (inf (shiftUp A) H (m + 1)) (inf (shiftUp A') H (m + 1))
      ((invSESbX₂Functor (k := k) H ⋙ groupCohomology.functor k (G ⧸ H) (m + 1)).map φ)
      ((shiftUpFunctor ⋙ groupCohomology.functor k G (m + 1)).map φ)
      ((infShiftUpNatTrans (k := k) H m).naturality φ).symm
  map_id A := by
    refine (cancel_mono (kernel.ι (inf (shiftUp A) H (m + 1)))).1 ?_
    simp only [kernel.lift_ι, Category.id_comp, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  map_comp {A A' A''} φ ψ := by
    refine (cancel_mono (kernel.ι (inf (shiftUp A'') H (m + 1)))).1 ?_
    simp only [kernel.lift_ι, kernel.lift_ι_assoc, Category.assoc,
      CategoryTheory.Functor.map_comp]

@[simp] lemma kerInfShiftKerQFunctor_obj (H : Subgroup G) [H.Normal] (m : ℕ) (A : Rep k G) :
    (kerInfShiftKerQFunctor H m).obj A = kernel (inf (shiftUp A) H (m + 1)) := rfl

/-- The codomain kernel functor `kerInfShiftKerQFunctor` is definitionally equal to
`shiftUpFunctor ⋙ kerInflationFunctor H (m+1)` (the `Q`-kernel is the inflation kernel
at `shiftUp A` in degree `m+1`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
lemma kerInfShiftKerQFunctor_eq (H : Subgroup G) [H.Normal] (m : ℕ) :
    kerInfShiftKerQFunctor (k := k) H m = shiftUpFunctor ⋙ kerInflationFunctor (k := k) H (m + 1) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **The natural mono `A ↦ (kerInfShiftKerCompMono A H m)`.**  The per-`A` mono
`kernel (Pcat A) → kernel (Pcat A ≫ Q A)` lifted to a natural transformation
`kerInfShiftKerPcatFunctor H m ⟶ kerInfShiftKerCompFunctor H m`; naturality is the
`kernel.map` functoriality (both sides equalize `kernel.ι (Pcat A) ≫ (source map)`).
No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — kerInfShiftKerCompMono natural in A
@[implicit_reducible]
noncomputable def kerInfShiftKerCompMonoNatTrans (H : Subgroup G) [H.Normal] (m : ℕ) :
    kerInfShiftKerPcatFunctor (k := k) H m ⟶ kerInfShiftKerCompFunctor (k := k) H m where
  app A := kerInfShiftKerCompMono A H m
  naturality {A A'} φ := by
    refine (cancel_mono
      (kernel.ι (kerInfShiftPcat A' H m ≫ inf (shiftUp A') H (m + 1)))).1 ?_
    simp only [kerInfShiftKerPcatFunctor, kerInfShiftKerCompFunctor, kerInfShiftKerCompMono,
      Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc, Category.comp_id]

@[simp] lemma kerInfShiftKerCompMonoNatTrans_app
    (H : Subgroup G) [H.Normal] (m : ℕ) (A : Rep k G) :
    (kerInfShiftKerCompMonoNatTrans H m).app A = kerInfShiftKerCompMono A H m := rfl

set_option backward.isDefEq.respectTransparency false in
/-- **The natural induced map `A ↦ (kerInfShiftKerCompπ A H m)`.**  The per-`A` map
`kernel (Pcat A ≫ Q A) → kernel (Q A)` lifted to a natural transformation
`kerInfShiftKerCompFunctor H m ⟶ kerInfShiftKerQFunctor H m` (codomain
`= A ↦ kernel (Q A)`, definitionally `shiftUpFunctor ⋙ kerInflationFunctor H (m+1)`
via `kerInfShiftKerQFunctor_eq`).  Naturality reduces, via `kernel.map`
functoriality, to the naturality square of `kerInfShiftPcatNatTrans`.  No
`[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — kerInfShiftKerCompπ natural in A
@[implicit_reducible]
noncomputable def kerInfShiftKerCompπNatTrans (H : Subgroup G) [H.Normal] (m : ℕ) :
    kerInfShiftKerCompFunctor (k := k) H m ⟶ kerInfShiftKerQFunctor (k := k) H m where
  app A := kerInfShiftKerCompπ A H m
  naturality {A A'} φ := by
    refine (cancel_mono (kernel.ι (inf (shiftUp A') H (m + 1)))).1 ?_
    -- Pcat naturality square: `srcP.map φ ≫ Pcat A' = Pcat A ≫ tgtP.map φ`.
    have hnat := (kerInfShiftPcatNatTrans (k := k) H m).naturality φ
    simp only [kerInfShiftPcatNatTrans_app] at hnat
    -- Reduce every `kernel.map` leg against `kernel.ι` (`kernel.lift_ι`); both sides collapse to
    -- `kernel.ι (Pcat A ≫ Q A) ≫ srcP.map φ ≫ Pcat A'` and `… ≫ Pcat A ≫ srcQ.map φ`.
    simp only [kerInfShiftKerCompFunctor, kerInfShiftKerQFunctor, kerInfShiftKerCompπ,
      kernel.lift_ι, kernel.lift_ι_assoc, Category.assoc]
    exact congrArg
      (kernel.ι (kerInfShiftPcat A H m ≫ inf (shiftUp A) H (m + 1)) ≫ ·) hnat

@[simp] lemma kerInfShiftKerCompπNatTrans_app
    (H : Subgroup G) [H.Normal] (m : ℕ) (A : Rep k G) :
    (kerInfShiftKerCompπNatTrans H m).app A = kerInfShiftKerCompπ A H m := rfl

/-- `kerInfShiftKerCompMonoNatTrans ≫ kerInfShiftKerCompπNatTrans = 0` as natural
transformations; componentwise this is `kerInfShiftKerComp_comp_zero`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
lemma kerInfShiftKerCompNatTrans_comp_zero (H : Subgroup G) [H.Normal] (m : ℕ) :
    kerInfShiftKerCompMonoNatTrans (k := k) H m ≫ kerInfShiftKerCompπNatTrans (k := k) H m = 0 := by
  refine NatTrans.ext (funext fun A => ?_)
  simp only [NatTrans.comp_app, kerInfShiftKerCompMonoNatTrans_app,
    kerInfShiftKerCompπNatTrans_app, CategoryTheory.Limits.zero_app]
  exact kerInfShiftKerComp_comp_zero A H m

/-- **The natural-in-`A` kernel-of-composite short complex** in the functor category
`Rep k G ⥤ ModuleCat k`:
`kerInfShiftKerPcatFunctor → kerInfShiftKerCompFunctor → (shiftUpFunctor ⋙ kerInflationFunctor)`,
i.e. `A ↦ (kernel Pcat → kernel (Pcat ≫ Q) → kernel Q)`.  Its evaluation at each `A`
is `kerInfShiftKerCompShortComplex A H m`, which is exact
(`kerInfShiftKerComp_exact`).  No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — kernel-of-composite short complex natural in A
noncomputable def kerInfShiftKerCompShortComplexFunctor (H : Subgroup G) [H.Normal] (m : ℕ) :
    ShortComplex (Rep k G ⥤ ModuleCat k) :=
  ShortComplex.mk (kerInfShiftKerCompMonoNatTrans (k := k) H m)
    (kerInfShiftKerCompπNatTrans (k := k) H m)
    (kerInfShiftKerCompNatTrans_comp_zero (k := k) H m)

@[simp] lemma kerInfShiftKerCompShortComplexFunctor_f (H : Subgroup G) [H.Normal] (m : ℕ) :
    (kerInfShiftKerCompShortComplexFunctor (k := k) H m).f
      = kerInfShiftKerCompMonoNatTrans (k := k) H m := rfl

@[simp] lemma kerInfShiftKerCompShortComplexFunctor_g (H : Subgroup G) [H.Normal] (m : ℕ) :
    (kerInfShiftKerCompShortComplexFunctor (k := k) H m).g
      = kerInfShiftKerCompπNatTrans (k := k) H m := rfl

/-- **Evaluation of the natural-in-`A` short complex at `A` is (isomorphic to) the
per-`A` short complex.**  The image of `kerInfShiftKerCompShortComplexFunctor H m`
under the evaluation functor at `A` is `kerInfShiftKerCompShortComplex A H m` up to
the identity isomorphism on each term (`.f`/`.g` agree definitionally with
`kerInfShiftKerCompMono`/`…π`). -/
noncomputable def kerInfShiftKerCompShortComplexFunctor_evalIso
    (H : Subgroup G) [H.Normal] (m : ℕ) (A : Rep k G) :
    (kerInfShiftKerCompShortComplexFunctor H m).map
        ((CategoryTheory.evaluation (Rep k G) (ModuleCat k)).obj A)
      ≅ kerInfShiftKerCompShortComplex A H m :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by aesop_cat) (by aesop_cat)

/-- **Objectwise exactness of the natural-in-`A` short complex.**  For every `A`,
the evaluation of `kerInfShiftKerCompShortComplexFunctor H m` at `A` is exact —
this is `kerInfShiftKerComp_exact A H m` transported across the evaluation
isomorphism above.  This is the natural-in-`A` exactness form directly consumable
by the recursion assembly. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — exactness of the natural-in-A short complex
lemma kerInfShiftKerCompShortComplexFunctor_eval_exact
    (H : Subgroup G) [H.Normal] (m : ℕ) (A : Rep k G) :
    ((kerInfShiftKerCompShortComplexFunctor H m).map
        ((CategoryTheory.evaluation (Rep k G) (ModuleCat k)).obj A)).Exact :=
  (ShortComplex.exact_iff_of_iso
    (kerInfShiftKerCompShortComplexFunctor_evalIso H m A)).2 (kerInfShiftKerComp_exact A H m)

/-! ### The recursive inflation-kernel short exact sequence, natural in `A`

Splicing the natural iso `kerInflationShiftNatIso H m`
(`kerInflationFunctor H (m+2) ≅ kerInfShiftKerCompFunctor H m`, the middle term of
the kernel-of-composite short complex) into the natural kernel-of-composite short
exact sequence `kerInfShiftKerCompShortComplexFunctor H m`, we obtain the
*recursive* natural short exact sequence
`0 → kerInfShiftKerPcatFunctor H m → kerInflationFunctor H (m+2) →
  (shiftUpFunctor ⋙ kerInflationFunctor H (m+1)) → 0`,
whose middle term is literally the inflation-kernel functor in degree `m + 2` and
whose codomain is (definitionally, `kerInfShiftKerQFunctor_eq`) the
inflation-kernel functor in degree `m + 1` at `shiftUp A`.  This is the engine of
the recursion on `n`: it reduces the (filtered-)colimit vanishing of
`ker (inf ·, m+2)` to that of `ker Pcat` (controlled by `H¹(H, ·)`) and of
`ker (inf (shiftUp ·), m+1)`.  No `[Finite G]`: the whole reduction is
unconditional.

**Faithfulness note — why this, and not a mono into `lowerCohomologyTarget`.**
The product target `lowerCohomologyTarget H n = ∏ᵢ Hⁱ(H, ·)` (child `-1-1`) is a
valid *vanishing witness* (its being `0` forces each `Hⁱ(H, ·) = 0`), but
`ker (inf ·, n)` is NOT a subobject of it for `n ≥ 3`.  By the Hochschild–Serre
filtration of `Hⁿ(G, ·)`, `ker (inf ·, n)` is a subquotient assembled from the
terms `Hᵖ(G/H, Hq(H, ·))` (`q ≥ 1`); concretely the recursion here routes its
degree-`1` contribution through `ker Pcat ⊆ Hᵐ(G/H, H¹(H, ·))` with
`m = n - 2 ≥ 1`, and there is no natural map `Hᵐ(G/H, H¹(H, ·)) → H¹(H, ·)`.
(For `n = 2`, i.e. `m = 0`, one has `H⁰(G/H, H¹(H, ·)) = H¹(H, ·)^{G/H} ↪ H¹(H, ·)`,
so the product mono *does* exist — but only there.)  Hence a componentwise mono
`kerInflationFunctor H n ⟶ lowerCohomologyTarget H n` does not exist in general;
the faithful, constructible replacement is this natural short exact sequence,
which the colimit consumer (`triviality-…-2-2-2`) combines with AB5 exactness of
filtered `colim`. -/

/-- The dimension-shift natural iso `kerInflationShiftNatIso H m` retargeted to the
middle term `kerInfShiftKerCompFunctor H m` of the natural kernel-of-composite short
complex.  `kerInfShiftKerCompFunctor H m` and `kerInfShiftCompFunctor H m` (the
codomain of `kerInflationShiftNatIso`) are definitionally equal (identical `obj`,
and `map` differing only by a proof-irrelevant `kernel.map` argument); the
`eqToIso` bridge makes the identification syntactic so the splice below typechecks
under the file's reduced-transparency setting. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
@[implicit_reducible]
noncomputable def kerInflationRecMiddleIso (H : Subgroup G) [H.Normal] (m : ℕ) :
    kerInflationFunctor (k := k) H (m + 2) ≅ kerInfShiftKerCompFunctor (k := k) H m :=
  kerInflationShiftNatIso (k := k) H m ≪≫
    eqToIso (rfl : kerInfShiftCompFunctor (k := k) H m = kerInfShiftKerCompFunctor (k := k) H m)

/-- **The recursion mono `ker Pcat ↪ ker (inf ·, m+2)`, natural in `A`.**  The
natural mono `kerInfShiftKerCompMonoNatTrans H m` (`ker Pcat → ker (Pcat ≫ Q)`)
postcomposed with the inverse of the dimension-shift natural iso
`kerInflationRecMiddleIso H m`.  Objectwise a monomorphism
(`kerInflationRecMonoNatTrans_app_mono`).  No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — recursion mono ker Pcat ↪ ker(inf n), natural
@[implicit_reducible]
noncomputable def kerInflationRecMonoNatTrans (H : Subgroup G) [H.Normal] (m : ℕ) :
    kerInfShiftKerPcatFunctor (k := k) H m ⟶ kerInflationFunctor (k := k) H (m + 2) :=
  kerInfShiftKerCompMonoNatTrans (k := k) H m ≫ (kerInflationRecMiddleIso (k := k) H m).inv

/-- **The recursion projection `ker (inf ·, m+2) → ker (inf (shiftUp ·), m+1)`,
natural in `A`.**  The dimension-shift natural iso `kerInflationShiftNatIso H m`
followed by `kerInfShiftKerCompπNatTrans H m` (`ker (Pcat ≫ Q) → ker Q`).  Its
codomain `kerInfShiftKerQFunctor H m` is definitionally
`shiftUpFunctor ⋙ kerInflationFunctor H (m+1)` (`kerInfShiftKerQFunctor_eq`).  No
`[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — recursion projection natural in A
@[implicit_reducible]
noncomputable def kerInflationRecπNatTrans (H : Subgroup G) [H.Normal] (m : ℕ) :
    kerInflationFunctor (k := k) H (m + 2) ⟶ kerInfShiftKerQFunctor (k := k) H m :=
  (kerInflationRecMiddleIso (k := k) H m).hom ≫ kerInfShiftKerCompπNatTrans (k := k) H m

/-- `kerInflationRecMonoNatTrans ≫ kerInflationRecπNatTrans = 0` (the two adjacent
recursion maps compose to zero); the middle `kerInflationShiftNatIso` cancels. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
lemma kerInflationRec_comp_zero (H : Subgroup G) [H.Normal] (m : ℕ) :
    kerInflationRecMonoNatTrans (k := k) H m ≫ kerInflationRecπNatTrans (k := k) H m = 0 := by
  unfold kerInflationRecMonoNatTrans kerInflationRecπNatTrans
  rw [Category.assoc, ← Category.assoc (kerInflationRecMiddleIso (k := k) H m).inv,
    Iso.inv_hom_id, Category.id_comp]
  exact kerInfShiftKerCompNatTrans_comp_zero (k := k) H m

/-- **The recursive inflation-kernel short exact sequence, natural in `A`**, in the
functor category `Rep k G ⥤ ModuleCat k`:
`kerInfShiftKerPcatFunctor H m → kerInflationFunctor H (m+2) →
(shiftUpFunctor ⋙ kerInflationFunctor H (m+1))`, i.e.
`A ↦ (ker Pcat → ker (inf A (m+2)) → ker (inf (shiftUp A) (m+1)))`.  It is
isomorphic (`kerInflationRecShortComplexFunctor_iso`) to the kernel-of-composite
short complex, hence objectwise exact
(`kerInflationRecShortComplexFunctor_eval_exact`) with objectwise-mono left map.
No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — recursive inflation-kernel SES natural in A
@[implicit_reducible]
noncomputable def kerInflationRecShortComplexFunctor (H : Subgroup G) [H.Normal] (m : ℕ) :
    ShortComplex (Rep k G ⥤ ModuleCat k) :=
  ShortComplex.mk (kerInflationRecMonoNatTrans (k := k) H m)
    (kerInflationRecπNatTrans (k := k) H m)
    (kerInflationRec_comp_zero (k := k) H m)

@[simp] lemma kerInflationRecShortComplexFunctor_f (H : Subgroup G) [H.Normal] (m : ℕ) :
    (kerInflationRecShortComplexFunctor (k := k) H m).f
      = kerInflationRecMonoNatTrans (k := k) H m :=
  rfl

@[simp] lemma kerInflationRecShortComplexFunctor_g (H : Subgroup G) [H.Normal] (m : ℕ) :
    (kerInflationRecShortComplexFunctor (k := k) H m).g
      = kerInflationRecπNatTrans (k := k) H m :=
  rfl

/-- The recursive SES is isomorphic to the kernel-of-composite SES
`kerInfShiftKerCompShortComplexFunctor H m` via the identity on the outer terms and
the dimension-shift natural iso `kerInflationShiftNatIso H m` on the middle term. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
noncomputable def kerInflationRecShortComplexFunctor_iso (H : Subgroup G) [H.Normal] (m : ℕ) :
    kerInflationRecShortComplexFunctor (k := k) H m
      ≅ kerInfShiftKerCompShortComplexFunctor (k := k) H m :=
  ShortComplex.isoMk (Iso.refl _) (kerInflationRecMiddleIso (k := k) H m) (Iso.refl _)
    (by
      change 𝟙 (kerInfShiftKerPcatFunctor (k := k) H m)
            ≫ kerInfShiftKerCompMonoNatTrans (k := k) H m
          = (kerInfShiftKerCompMonoNatTrans (k := k) H m
              ≫ (kerInflationRecMiddleIso (k := k) H m).inv)
            ≫ (kerInflationRecMiddleIso (k := k) H m).hom
      rw [Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (by
      change (kerInflationRecMiddleIso (k := k) H m).hom ≫ kerInfShiftKerCompπNatTrans (k := k) H m
          = ((kerInflationRecMiddleIso (k := k) H m).hom
              ≫ kerInfShiftKerCompπNatTrans (k := k) H m)
            ≫ 𝟙 (kerInfShiftKerQFunctor (k := k) H m)
      rw [Category.comp_id])

/-- **Objectwise exactness of the recursive inflation-kernel SES.**  For every `A`,
the evaluation of `kerInflationRecShortComplexFunctor H m` at `A` is exact —
transported across `kerInflationRecShortComplexFunctor_iso` from
`kerInfShiftKerCompShortComplexFunctor_eval_exact`.  This is the natural-in-`A`
exactness form directly consumable by the colimit transport. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — objectwise exactness of the recursive SES
lemma kerInflationRecShortComplexFunctor_eval_exact
    (H : Subgroup G) [H.Normal] (m : ℕ) (A : Rep k G) :
    ((kerInflationRecShortComplexFunctor H m).map
        ((CategoryTheory.evaluation (Rep k G) (ModuleCat k)).obj A)).Exact :=
  (ShortComplex.exact_iff_of_iso
    (((CategoryTheory.evaluation (Rep k G) (ModuleCat k)).obj A).mapShortComplex.mapIso
      (kerInflationRecShortComplexFunctor_iso H m))).2
    (kerInfShiftKerCompShortComplexFunctor_eval_exact H m A)

/-- The left map of the recursive SES is objectwise a monomorphism: composite of
the mono `kerInfShiftKerCompMono` and the iso `(kerInflationShiftNatIso).inv`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
instance kerInflationRecMonoNatTrans_app_mono
    (H : Subgroup G) [H.Normal] (m : ℕ) (A : Rep k G) :
    Mono ((kerInflationRecMonoNatTrans (k := k) H m).app A) := by
  simp only [kerInflationRecMonoNatTrans, NatTrans.comp_app, kerInfShiftKerCompMonoNatTrans_app]
  have : IsIso ((kerInflationRecMiddleIso (k := k) H m).inv.app A) := by
    rw [show (kerInflationRecMiddleIso (k := k) H m).inv
          = (kerInflationRecMiddleIso (k := k) H m).symm.hom from rfl]
    infer_instance
  exact mono_comp' (kerInfShiftKerCompMono_mono A H m) inferInstance

/-- **Base case of the recursion:** the inflation-kernel functor vanishes in
degree `1`.  `inf A H 1` is a monomorphism (`groupCohomology.H1InfRes`), so its kernel is a
zero object, for every `A`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — base case ker(inf ·, 1) = 0
lemma isZero_kerInflationFunctor_obj_one (H : Subgroup G) [H.Normal] (A : Rep k G) :
    CategoryTheory.Limits.IsZero ((kerInflationFunctor (k := k) H 1).obj A) := by
  have : Mono (inf A H 1) := (inferInstance : Mono (groupCohomology.H1InfRes A H).f)
  exact isZero_kernel_of_mono (inf A H 1)

/-! ### The connecting map `δ` as an epimorphism onto `kernel (kerInfShiftPcat)`

Applying `G/H`-cohomology to the invariants SES `(b) 0 → B → A₁ᴴ → H¹(H,A) → 0`
(`invSESb`, short-exact by `invSESb_shortExact`) gives the LES segment
```
Hᵐ(G/H, H¹(H,A)) --δ--> Hᵐ⁺¹(G/H, B) --g = kerInfShiftPcat--> Hᵐ⁺¹(G/H, A₁ᴴ)
```
(`mapShortComplex₁ (invSESb_shortExact A H) (i := m) (j := m+1) rfl`), exact at the
middle by `groupCohomology.mapShortComplex₁_exact`.  Here `δ = .f`,
`kerInfShiftPcat A H m = .g`, and
`H¹(H,A) = Rep.of (conjQuotientRepresentation A H 1) = (invSESb A H).X₃`, so
`Hᵐ(G/H, H¹(H,A)) = .X₁`.  Exactness gives `range δ = ker (kerInfShiftPcat)`, i.e.
`δ` factors as an *epimorphism* onto the categorical kernel of `kerInfShiftPcat`.
The layer child transports this epi across the finite-layer diagram.
-/

/-- **The LES connecting map `δ` factored through `kernel (kerInfShiftPcat A H m)`.**

The connecting map `δ : Hᵐ(G/H, H¹(H,A)) → Hᵐ⁺¹(G/H, B)` (the `.f` of the exact
segment `mapShortComplex₁ (invSESb_shortExact A H) rfl`) composes to zero with
`kerInfShiftPcat A H m` (the `.g`, via the complex condition `.zero`), so it
factors through the categorical kernel via `kernel.lift`.  The source is
`Hᵐ(G/H, H¹(H,A)) = (groupCohomology.functor k (G⧸H) m).obj
(Rep.of (conjQuotientRepresentation A H 1))` and the target is
`kernel (kerInfShiftPcat A H m) = (kerInfShiftKerPcatFunctor H m).obj A`.  No
`[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — δ factors through ker(kerInfShiftPcat)
noncomputable def kerInfShiftLeftEpi (A : Rep k G) (H : Subgroup G) [H.Normal] (m : ℕ) :
    (groupCohomology.functor k (G ⧸ H) m).obj (Rep.of (conjQuotientRepresentation A H 1))
      ⟶ kernel (kerInfShiftPcat A H m) :=
  kernel.lift (kerInfShiftPcat A H m)
    (groupCohomology.mapShortComplex₁ (invSESb_shortExact A H) (i := m) (j := m + 1) rfl).f
    (groupCohomology.mapShortComplex₁ (invSESb_shortExact A H) (i := m) (j := m + 1) rfl).zero

/-- `kerInfShiftLeftEpi A H m` composed with the kernel inclusion is the connecting
map `δ = .f` of the exact segment.  Definitionally `kernel.lift_ι`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — kerInfShiftLeftEpi ≫ ι = δ
@[reassoc]
lemma kerInfShiftLeftEpi_comp_ι (A : Rep k G) (H : Subgroup G) [H.Normal] (m : ℕ) :
    kerInfShiftLeftEpi A H m ≫ kernel.ι (kerInfShiftPcat A H m)
      = (groupCohomology.mapShortComplex₁ (invSESb_shortExact A H)
          (i := m) (j := m + 1) rfl).f :=
  kernel.lift_ι _ _ _

/-- **`kerInfShiftLeftEpi A H m` is an epimorphism.**  From exactness of the LES
segment at `Hᵐ⁺¹(G/H, B)` (`groupCohomology.mapShortComplex₁_exact`), the map `δ` factors as an epi
onto
`kernel (kerInfShiftPcat A H m)` (`ShortComplex.Exact.epi_kernelLift`); equivalently
`range δ = ker (kerInfShiftPcat)`.  No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — δ ↠ ker(kerInfShiftPcat)
instance kerInfShiftLeftEpi_epi (A : Rep k G) (H : Subgroup G) [H.Normal] (m : ℕ) :
    Epi (kerInfShiftLeftEpi A H m) :=
  (groupCohomology.mapShortComplex₁_exact (invSESb_shortExact A H) (i := m)
    (j := m + 1) rfl).epi_kernelLift

set_option backward.isDefEq.respectTransparency false in
/-- **The epimorphism `δ ↠ ker (kerInfShiftPcat)`, natural in `A`.**

A natural transformation between the functors `Rep k G ⥤ ModuleCat k`
`A ↦ Hᵐ(G/H, Rep.of (conjQuotientRepresentation A H 1))`
(`= conjQuotientFunctor H 1 ⋙ groupCohomology.functor k (G⧸H) m`) and
`A ↦ kernel (kerInfShiftPcat A H m)` (`= kerInfShiftKerPcatFunctor H m`), whose
`app A` is `kerInfShiftLeftEpi A H m` (objectwise an epi by
`kerInfShiftLeftEpi_epi`).  Naturality is the naturality of the LES connecting map
`δ` along the SES morphism `invSESbHom φ H` (`groupCohomology.δ_naturality`): the `.f`
(`= δ`) component of `mapShortComplex₁` is natural, and the kernel-inclusion
compatibility `kerInfShiftKerPcatFunctor_map_comp_ι` transports it to the kernel.
This is the natural-in-`A` form the layer child transports across the finite-layer
diagram.  No `[Finite G]`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — δ ↠ ker(kerInfShiftPcat) natural in A
noncomputable def kerInfShiftLeftEpiNatTrans (H : Subgroup G) [H.Normal] (m : ℕ) :
    conjQuotientFunctor (k := k) H 1 ⋙ groupCohomology.functor k (G ⧸ H) m
      ⟶ kerInfShiftKerPcatFunctor (k := k) H m where
  app A := kerInfShiftLeftEpi A H m
  naturality {A A'} φ := by
    apply (cancel_mono (kernel.ι (kerInfShiftPcat A' H m))).1
    -- Collapse both `kernel.lift`/`kernel.map` legs against `kernel.ι`; the goal becomes
    -- the naturality square of the connecting map `δ = .f` along `invSESbHom φ H`.
    simp only [Category.assoc, kerInfShiftLeftEpi_comp_ι, kerInfShiftKerPcatFunctor_map_comp_ι,
      kerInfShiftLeftEpi_comp_ι_assoc, Functor.comp_map, groupCohomology.functor_map,
      conjQuotientFunctor_map]
    have hnat := groupCohomology.δ_naturality (invSESb_shortExact A H) (invSESb_shortExact A' H)
      (invSESbHom φ H) m (m + 1) rfl
    rw [invSESbHom_τ₃, invSESbHom_τ₁_eq_functor_map] at hnat
    exact hnat.symm

@[simp] lemma kerInfShiftLeftEpiNatTrans_app (H : Subgroup G) [H.Normal] (m : ℕ) (A : Rep k G) :
    (kerInfShiftLeftEpiNatTrans (k := k) H m).app A = kerInfShiftLeftEpi A H m := rfl

instance kerInfShiftLeftEpiNatTrans_app_epi (H : Subgroup G) [H.Normal] (m : ℕ) (A : Rep k G) :
    Epi ((kerInfShiftLeftEpiNatTrans (k := k) H m).app A) := by
  rw [kerInfShiftLeftEpiNatTrans_app]; exact kerInfShiftLeftEpi_epi A H m

end FunctorialKerInflation

end TateCohomology
