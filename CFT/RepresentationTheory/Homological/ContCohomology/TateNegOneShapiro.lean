/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual (task p15-finite-refactor-6-1; operator STANDING
-- generalization commit 2343add70): this file is in the irreducible Tate-norm defeq cone
-- anchored by the kept-[Fintype] Foundations bridges CompleteResolutionTateBridge{Zero,NegOne};
-- migrating it to [Finite]+ofFinite breaks those defeq consumers in-session (machine-checked
-- 2026, TateCohomologyZero->CompleteResolutionTateBridgeZero:93,185). Collected by -6-4/-10 sweep.
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ModifiedHomologyZero

public import CFT.RepresentationTheory.Homological.TateCohomology.TateChangeOfGroup

public import Mathlib.RepresentationTheory.Coinduced

/-!
# Degree-`(-1)` Tate-Shapiro / coinduction norm-kernel map

This module supplies the concrete degree-`(-1)` (`H₀`) action of the *inverse*
Tate-Shapiro / resolution-independence isomorphism
`Ĥ⁻¹(H, B) ≅ Ĥ⁻¹(G, Coind^{↥H}_G B)` on the modified-homology presentation
`{}_{N}(-)/I(-)` of `ModifiedHomologyZero.lean`.

For `B : Rep k ↥H` (with `H : Subgroup G`, `G` finite, `↥H` finite) the map
realising the *inverse* of `tateCohomologyCoindIso B (-1)`
(`CFT/Foundations/TateChangeOfGroup.lean`) at cycle level is the **Shapiro
concentration map**
`shapiroCoeff B : B.V →ₗ[k] (Rep.coind H.subtype B).V`,
`b ↦ (x ↦ if x ∈ H then B.ρ ⟨x, ·⟩ b else 0)`.

This is the canonical `k[H]`-linear section `B → Coind^{↥H}_G B` of the counit
`ε = coindResTrace`-flavour evaluation; concretely it sends `b` to the function
concentrated on the coset `H·1`.  On modified homology this realises the
inverse Shapiro iso `Θ⁻¹(H, B) → Θ⁻¹(G, Coind B)`, matching the orientation of
the bridge lemma required by `profinite-cohom-18-5-2-1-1-3-1-1`
(`normKer B → normKer (Coind B)`).

## Nodes

* `shapiroCoeff B` — the concentration map `B.V →ₗ[k] (Coind B).V`.
* `shapiroCoeff_coe_apply` — its explicit value.
* `shapiroCoeff_norm_apply` — the norm identity
  `(N_G (shapiroCoeff B b))(x) = N_H b`, keyed on the coset reindexing.
* `shapiroNegOneNormKer B` — the induced `k`-linear map
  `normKer B →ₗ[k] normKer (Coind B)` (norm compatibility `N_H b = 0 ⟹ N_G` of
  the concentrated function is the zero function).
* `shapiroNegOneNormKer_augmentation_le` — the `Submodule.mapQ` well-definedness
  side condition (`I_H B ↦ I_G (Coind B)`).
* `shapiroNegOne_conj` — the degree-`(-1)` Shapiro/coind bridge lemma: the
  conjugated inverse of `restrictedTateComplexHomologyIso A H (-1)` equals the
  `Submodule.mapQ` induced by `shapiroNegOneNormKer (Rep.res H.subtype A)`.
  Its statement and proof live in the downstream module
  `CFT/ProfiniteCohomology/TateNegOneShapiroConj.lean` (it consumes the read-off
  and presentation identities from modules that import this one).
  -- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — degree-(-1) Tate-Shapiro
-/

@[expose] public section

open CategoryTheory Rep Representation groupCohomology groupHomology
open TateCohomology


namespace ContinuousCohomology

universe u

variable {k : Type u} {G : Type u} [CommRing k] [Group G] [Fintype G]
variable {H : Subgroup G} [Fintype ↥H]

open scoped Classical in
/-- **The Shapiro concentration map** `B.V → (Coind^{↥H}_G B).V`.

`b ↦ (x ↦ if h : x ∈ H then B.ρ ⟨x, h⟩ b else 0)`: the function on `G` supported
on the subgroup `H`, whose value at `h ∈ H` is `B.ρ h b`.  This is the canonical
`k[H]`-linear section of the counit; it is `H`-equivariant in the coinduction
sense (`f (h₀ x) = B.ρ h₀ (f x)` for `h₀ : ↥H`), hence lands in
`Representation.coindV H.subtype B.ρ`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — inverse Tate-Shapiro section
noncomputable def shapiroCoeff (B : Rep k ↥H) :
    B.V →ₗ[k] (Rep.coind H.subtype B).V := by
  refine LinearMap.codRestrict (Representation.coindV H.subtype B.ρ)
    { toFun := fun b => fun x => if h : x ∈ H then B.ρ ⟨x, h⟩ b else 0
      map_add' := by intro b b'; funext x; by_cases h : x ∈ H <;> simp [h]
      map_smul' := by intro c b; funext x; by_cases h : x ∈ H <;> simp [h] }
    (fun b => ?_)
  rw [Representation.mem_coindV]
  intro g₀ x
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hx : x ∈ H
  · have hgx : (H.subtype g₀ * x) ∈ H := H.mul_mem g₀.property hx
    rw [dite_eq_left hgx, dite_eq_left hx]
    have heq : (⟨H.subtype g₀ * x, hgx⟩ : ↥H) = g₀ * ⟨x, hx⟩ := by
      apply Subtype.ext; rfl
    rw [heq, map_mul, mul_apply_eq_comp]
  · have hgx : (H.subtype g₀ * x) ∉ H := by
      intro hc
      apply hx
      have : x = (H.subtype g₀)⁻¹ * (H.subtype g₀ * x) := by group
      rw [this]
      exact H.mul_mem (H.inv_mem g₀.property) hc
    rw [dite_eq_right hgx, dite_eq_right hx, map_zero]

open scoped Classical in
omit [Fintype G] [Fintype ↥H] in
@[simp]
lemma shapiroCoeff_coe_apply (B : Rep k ↥H) (b : B.V) (x : G) :
    (shapiroCoeff B b : G → B.V) x =
      if h : x ∈ H then B.ρ ⟨x, h⟩ b else 0 := rfl

open scoped Classical in
/-- **The coset-sum evaluation of the concentrated function equals `N_H b`.**

For every `x : G`, `∑_{y : G} (shapiroCoeff B b) y = N_H b`, the `↥H`-norm of
`b`.  The sum over `G` collapses to the sum over `H` because the concentrated
function vanishes off `H`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — N_G∘(section) = N_H shadow
lemma shapiroCoeff_sum (B : Rep k ↥H) (b : B.V) :
    ∑ y : G, (shapiroCoeff B b : G → B.V) y = Representation.norm B.ρ b := by
  have hfilter : ∑ y : G, (shapiroCoeff B b : G → B.V) y
      = ∑ y ∈ Finset.univ.filter (· ∈ H), (shapiroCoeff B b : G → B.V) y := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases hy : y ∈ H
    · rw [ite_eq_left hy]
    · rw [ite_eq_right hy, shapiroCoeff_coe_apply, dite_eq_right hy]
  rw [hfilter]
  rw [Finset.sum_subtype (p := (· ∈ H)) (Finset.univ.filter (· ∈ H))
      (fun x => by simp) (fun y => (shapiroCoeff B b : G → B.V) y)]
  · rw [Representation.norm, LinearMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [shapiroCoeff_coe_apply, dite_eq_left a.property]

/-- **The norm of a concentrated function is constant equal to `N_H b`.**

`(N_G (shapiroCoeff B b))(x) = N_H b` for every `x : G`: the `G`-action on
`Coind` is right translation, so `N_G` sends `f` to the constant function
`x ↦ ∑_{y} f(y)`, and `∑_y (shapiroCoeff B b) y = N_H b` by `shapiroCoeff_sum`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20)
lemma shapiroCoeff_norm_apply (B : Rep k ↥H) (b : B.V) (x : G) :
    ((Representation.norm (Rep.coind H.subtype B).ρ) (shapiroCoeff B b) : G → B.V) x
      = Representation.norm B.ρ b := by
  have hsum : (Representation.norm (Rep.coind H.subtype B).ρ) (shapiroCoeff B b)
      = ∑ g : G, (Rep.coind H.subtype B).ρ g (shapiroCoeff B b) := by
    rw [Representation.norm, LinearMap.sum_apply]
  rw [hsum, Submodule.coe_sum, Finset.sum_apply]
  -- each term `((coind).ρ g w).1 x = w.1 (x * g)` (right translation)
  have hterm : ∀ g : G,
      ((Rep.coind H.subtype B).ρ g (shapiroCoeff B b) : G → B.V) x
        = (shapiroCoeff B b : G → B.V) (x * g) := fun g => rfl
  rw [Finset.sum_congr rfl (fun g _ => hterm g)]
  rw [Fintype.sum_bijective (x * ·) (Group.mulLeft_bijective x)
    (fun g => (shapiroCoeff B b : G → B.V) (x * g))
    (fun y => (shapiroCoeff B b : G → B.V) y) (fun g => rfl)]
  exact shapiroCoeff_sum B b

/-- **The degree-`(-1)` Tate-Shapiro norm-kernel map** `{}_{N_H}B → {}_{N_G}(Coind B)`.

The concentration map `shapiroCoeff B` carries the `↥H`-norm kernel into the
`G`-norm kernel: if `N_H b = 0` then `N_G (shapiroCoeff B b)` is the zero
function (`shapiroCoeff_norm_apply`), hence `0` in `Coind B`.  This is the
concrete cycle-level action of the *inverse* Tate-Shapiro iso on the
modified-homology presentation. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — degree-(-1) inverse Tate-Shapiro
@[implicit_reducible]
noncomputable def shapiroNegOneNormKer (B : Rep k ↥H) :
    normKer B →ₗ[k] normKer (Rep.coind H.subtype B) :=
  (shapiroCoeff B ∘ₗ (normKer B).subtype).codRestrict (normKer (Rep.coind H.subtype B))
    (fun x => by
      have hx : Representation.norm B.ρ (x : B.V) = 0 :=
        LinearMap.mem_ker.1
          (show (x : B.V) ∈ LinearMap.ker (Representation.norm B.ρ) from x.property)
      change shapiroCoeff B (x : B.V)
        ∈ LinearMap.ker (Representation.norm (Rep.coind H.subtype B).ρ)
      rw [LinearMap.mem_ker]
      -- an element of `coindV` is zero iff its underlying function is zero
      apply Subtype.ext
      funext g
      change ((Representation.norm (Rep.coind H.subtype B).ρ)
          (shapiroCoeff B (x : B.V)) : G → B.V) g = (0 : G → B.V) g
      rw [shapiroCoeff_norm_apply, hx]
      rfl)

@[simp]
lemma shapiroNegOneNormKer_coe (B : Rep k ↥H) (x : normKer B) :
    (shapiroNegOneNormKer B x : (Rep.coind H.subtype B).V) = shapiroCoeff B (x : B.V) := rfl

open scoped Classical in
omit [Fintype G] [Fintype ↥H] in
/-- **`shapiroCoeff` intertwines the `↥H`-action with the `G`-action through the
inclusion.**  For `h : ↥H`, `shapiroCoeff B (B.ρ h b) = (Coind B).ρ (↑h) (shapiroCoeff B b)`:
both concentrate on `H`, and the coinduction action is right translation by `↑h`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20)
lemma shapiroCoeff_rho (B : Rep k ↥H) (h : ↥H) (b : B.V) :
    shapiroCoeff B (B.ρ h b)
      = (Rep.coind H.subtype B).ρ (H.subtype h) (shapiroCoeff B b) := by
  apply Subtype.ext
  funext x
  -- both sides through the `@[simp]` API lemma `shapiroCoeff_coe_apply`, so that the
  -- concentration map itself is never unfolded here (PORT_STANDARD §2)
  have hrt : ((Rep.coind H.subtype B).ρ (H.subtype h) (shapiroCoeff B b) : G → B.V) x
      = (shapiroCoeff B b : G → B.V) (x * H.subtype h) := rfl
  rw [hrt, shapiroCoeff_coe_apply, shapiroCoeff_coe_apply]
  by_cases hx : x ∈ H
  · have hxh : (x * H.subtype h) ∈ H := H.mul_mem hx h.property
    rw [dite_eq_left hx, dite_eq_left hxh]
    have heq : (⟨x * H.subtype h, hxh⟩ : ↥H) = ⟨x, hx⟩ * h := Subtype.ext rfl
    rw [heq, map_mul, mul_apply_eq_comp]
  · have hxh : (x * H.subtype h) ∉ H := by
      intro hc
      apply hx
      have : x = (x * H.subtype h) * (H.subtype h)⁻¹ := by group
      rw [this]
      exact H.mul_mem hc (H.inv_mem h.property)
    rw [dite_eq_right hx, dite_eq_right hxh]

omit [Fintype G] [Fintype ↥H] in
/-- **`shapiroCoeff` carries the augmentation `I_H B` into `I_G (Coind B)`.**
A generator `B.ρ h b - b` of `I_H B` maps to
`(Coind B).ρ (↑h) (shapiroCoeff B b) - shapiroCoeff B b ∈ I_G (Coind B)`
by `shapiroCoeff_rho`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20)
lemma shapiroCoeff_coinvariantsKer_le (B : Rep k ↥H) :
    Representation.Coinvariants.ker B.ρ ≤
      Submodule.comap (shapiroCoeff B)
        (Representation.Coinvariants.ker (Rep.coind H.subtype B).ρ) := by
  rw [Representation.Coinvariants.ker, Submodule.span_le]
  rintro _ ⟨⟨h, b⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, shapiroCoeff_rho]
  exact Representation.Coinvariants.sub_mem_ker (H.subtype h) (shapiroCoeff B b)

/-- **`Submodule.mapQ` well-definedness for the degree-`(-1)` Tate-Shapiro bridge.**

`shapiroNegOneNormKer B` carries the augmentation part `(I_H B).comap {}_{N_H}B`
into `(I_G (Coind B)).comap {}_{N_G}(Coind B)`, so it descends via
`Submodule.mapQ` to the modified-homology quotients
`{}_{N_H}B / I_H B → {}_{N_G}(Coind B) / I_G (Coind B)`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — mapQ well-definedness
lemma shapiroNegOneNormKer_augmentation_le (B : Rep k ↥H) :
    (Representation.Coinvariants.ker B.ρ).comap (normKer B).subtype ≤
      Submodule.comap (shapiroNegOneNormKer B)
        ((Representation.Coinvariants.ker (Rep.coind H.subtype B).ρ).comap
          (normKer (Rep.coind H.subtype B)).subtype) := by
  intro x hx
  rw [Submodule.mem_comap, Submodule.subtype_apply] at hx
  rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.subtype_apply,
    shapiroNegOneNormKer_coe]
  exact shapiroCoeff_coinvariantsKer_le B hx

-- The degree-`(-1)` Shapiro/coind bridge lemma `shapiroNegOne_conj` was moved to the
-- downstream module `CFT/ProfiniteCohomology/TateNegOneShapiroConj.lean`: its proof needs
-- the concrete read-off `shapiroNegOne_readOff` and the presentation identities, which live
-- in modules importing this one, so the theorem cannot be stated here without a cycle.

end ContinuousCohomology
