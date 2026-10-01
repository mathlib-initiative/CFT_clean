/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.Tate
import CFT.Cup.Tate
import CFT.Cyclic.Augmentation
import Mathlib.Data.ZMod.Basic
import Mathlib.RepresentationTheory.Homological.FiniteCyclic
import Mathlib.CategoryTheory.Abelian.ShortExact

/-!
# Cyclic groups: the four-term sequence, `Ĥ²(G,ℤ)`, and low-degree Tate groups

This module scaffolds the cup-independent nodes of the cyclic periodicity section
(`blueprint.tex` `sec:cyclic`).  It works over the base ring `k = ℤ`, i.e. in
`Rep ℤ G` for a finite *cyclic* commutative group `G` with a fixed generator `σ`.

We import — never redefine — the foundations Tate API
(`tateCohomology`, `TateCohomology.δ`, `tateCohomologyIsoNormQuotient`,
`tateCohomologyNegOneIso`) and the cyclic augmentation API
(`CFT.Cyclic.augmentationIdeal`).

## Main scaffolded nodes

* `CFT.Cyclic.fourTermExact_*` — blueprint `cyclic:four-term`: exactness of
  `0 → ℤ →(μ) ℤ[G] →(σ-1) ℤ[G] →(ε) ℤ → 0` for finite cyclic `G`, with the three
  maps `muHom`, `dHom`, `eps` built as genuine `Rep ℤ G` morphisms.
* `CFT.Cyclic.deltaSq` / `cyclic_H2Z_deltaSq_isIso` / `cyclic_H2Z_isCyclic` —
  blueprint `cyclic:H2Z`: `Ĥ²(G,ℤ)` is cyclic of order `n = #G`, and the iterated
  connecting map `δ² : Ĥ⁰(G,ℤ) ≅ Ĥ²(G,ℤ)` of the four-term sequence is an iso.
* `CFT.Cyclic.cyclic_low_degree_H0` / `cyclic_low_degree_Hneg1` — blueprint
  `cyclic:low-degree`: `Ĥ⁰(G,A) = Aᴳ/N_G A` and `Ĥ⁻¹(G,A) = ₙA/(σ-1)A`, with
  `Aᴳ = ker(σ-1)` and `I_G A = (σ-1)A`.

Proofs are deferred to the follow-up tasks `cyclic-4-1` (four-term exactness),
`cyclic-4-2` (H2Z) and `cyclic-6` (low-degree); the cup-dependent nodes `cyclic:periodicity` and
`cyclic:hexagon` are scaffolded separately in `cyclic-3-2`.
-/

open CategoryTheory CategoryTheory.Limits

namespace CFT.Cyclic

open CFT.Foundations

/-- `Fintype` from `Finite`, module-local: Mathlib's Tate API binds `[Fintype G]` while this
module works with `[Finite G]` (replaces a file-level `attribute [local instance]`). -/
private noncomputable local instance instFintypeOfFiniteCyclicPeriodicity (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

section RepExact

universe u

variable {k H : Type u} [CommRing k] [Group H]

/-- Exactness of a short complex in `Rep k G` is reflected from the underlying
modules through the faithful, exact forgetful functor `Rep k G ⥤ ModuleCat k`:
it suffices that the underlying `k`-linear maps have `range = ker`.  Stated over a
general base ring `k` (with `k` and `G` in the *same* universe) so that the
`ModuleCat` forgetful functor elaborates cleanly; it is then applied at `k = ℤ`
below, where writing `forget₂ (Rep ℤ G) (ModuleCat ℤ)` directly fails to
synthesise the concrete-category `FunLike` instance because of the `Module ℤ`
diamond. -/
lemma rep_exact_of_range_eq_ker {S : ShortComplex (Rep k H)}
    (h : LinearMap.range S.f.hom.toLinearMap = LinearMap.ker S.g.hom.toLinearMap) :
    S.Exact := by
  apply (forget₂ (Rep k H) (ModuleCat k)).reflects_exact_of_faithful
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  exact h

/-- Epi in `Rep k H` from surjectivity of the underlying `k`-linear map, reflected
through the faithful forgetful functor `Rep k H ⥤ ModuleCat k` (same universe/diamond
constraints as `rep_exact_of_range_eq_ker`). -/
lemma rep_epi_of_surjective {X Y : Rep k H} (f : X ⟶ Y)
    (h : Function.Surjective f.hom.toLinearMap) : Epi f := by
  apply (forget₂ (Rep k H) (ModuleCat k)).epi_of_epi_map
  rw [ModuleCat.epi_iff_surjective]
  exact h

end RepExact

variable {G : Type} [CommGroup G] [Finite G]

section FourTerm

/-- Blueprint `cyclic:four-term`: the augmentation `ε : ℤ[G] → ℤ`, as the
`Rep ℤ G` morphism `leftRegular ℤ G ⟶ trivial ℤ G ℤ` sending `single g r ↦ r`.
This is `Rep.leftRegularHom` at the trivial representation and `x = 1`. -/
-- blueprint.tex cyclic:four-term (Prop. \ref{cyclic:H2Z})
-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]`, transparent wrapper
-- (verdict: dashboard/definitions/CFT.Cyclic.<name>.json).
@[implicit_reducible]
noncomputable def eps : Rep.leftRegular ℤ G ⟶ Rep.trivial ℤ G ℤ :=
  Rep.leftRegularHom (Rep.trivial ℤ G ℤ) (1 : ℤ)

omit [Finite G] in
@[simp]
theorem eps_single (g : G) (r : ℤ) :
    (eps (G := G)).hom (MonoidAlgebra.single g r) = r := by
  simp [eps]

/-- Blueprint `cyclic:four-term`: the middle map "multiplication by `σ - 1`" of the
four-term sequence, realised as the `Rep ℤ G` endomorphism `ρ(σ) - 1` of the left
regular representation.  It is an intertwining map because `G` is commutative
(`ρ(σ)∘ρ(g) = ρ(σg) = ρ(gσ) = ρ(g)∘ρ(σ)`). -/
-- blueprint.tex cyclic:four-term (Prop. \ref{cyclic:H2Z})
noncomputable def dHom (σ : G) : Rep.leftRegular ℤ G ⟶ Rep.leftRegular ℤ G :=
  Rep.ofHom <| Representation.IntertwiningMap.mk ((Rep.leftRegular ℤ G).ρ σ - 1)
    (fun g => by
      refine LinearMap.ext fun v => ?_
      change ((Rep.leftRegular ℤ G).ρ σ - 1) ((Rep.leftRegular ℤ G).ρ g v)
          = (Rep.leftRegular ℤ G).ρ g (((Rep.leftRegular ℤ G).ρ σ - 1) v)
      simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
        mul_comm])

omit [Finite G] in
theorem dHom_apply (σ : G) (v : Rep.leftRegular ℤ G) :
    (dHom σ).hom v = (Rep.leftRegular ℤ G).ρ σ v - v := rfl

/-- Blueprint `cyclic:four-term`: the norm element `N_G = 1 + σ + ⋯ + σⁿ⁻¹ =
∑_{g ∈ G} g ∈ ℤ[G]`, realised as `ρ.norm (single 1 1)` for the left regular
representation. -/
-- blueprint.tex cyclic:four-term (Prop. \ref{cyclic:H2Z})
noncomputable def normElt : Rep.leftRegular ℤ G :=
  (Rep.leftRegular ℤ G).ρ.norm (MonoidAlgebra.single 1 1)

/-- Blueprint `cyclic:four-term`: the map `μ : ℤ → ℤ[G]`, `μ(a) = a · N_G`, as the
`Rep ℤ G` morphism `trivial ℤ G ℤ ⟶ leftRegular ℤ G`.  It is intertwining because
`N_G` is `G`-invariant (`ρ g N_G = N_G`, `Representation.self_norm_apply`). -/
-- blueprint.tex cyclic:four-term (Prop. \ref{cyclic:H2Z})
noncomputable def muHom : Rep.trivial ℤ G ℤ ⟶ Rep.leftRegular ℤ G :=
  Rep.ofHom <| Representation.IntertwiningMap.mk
    (LinearMap.toSpanSingleton ℤ _ (normElt (G := G)))
    (fun g => by
      refine LinearMap.ext fun a => ?_
      change LinearMap.toSpanSingleton ℤ _ (normElt (G := G))
            ((Rep.trivial ℤ G ℤ).ρ g a)
          = (Rep.leftRegular ℤ G).ρ g
            (LinearMap.toSpanSingleton ℤ _ (normElt (G := G)) a)
      simp only [Representation.trivial_apply, LinearMap.toSpanSingleton_apply, map_smul]
      congr 1
      exact ((Rep.leftRegular ℤ G).ρ.self_norm_apply g (MonoidAlgebra.single 1 1)).symm)

theorem muHom_apply (a : ℤ) :
    (muHom (G := G)).hom a = a • normElt (G := G) := rfl

omit [Finite G] in
/-- The augmentation kills the image of `σ - 1`: `ε ∘ (σ - 1) = 0`.  (This is one
half of exactness at the second middle term; it is what lets `σ - 1` corestrict to
the augmentation ideal `I_G = ker ε`.) -/
-- blueprint.tex cyclic:four-term (Prop. \ref{cyclic:H2Z})
theorem dHom_comp_eps (σ : G) : dHom σ ≫ eps = 0 := by
  apply Rep.hom_ext
  refine Representation.IntertwiningMap.ext ?_
  refine LinearMap.ext fun v => ?_
  change (eps (G := G)).hom ((dHom σ).hom v) = 0
  rw [dHom_apply, map_sub, Rep.hom_comm_apply eps σ v, Representation.trivial_apply,
    sub_self]

/-- The augmentation ideal `I_G = ker ε ⊆ ℤ[G]`, as a `Rep ℤ G` object (the
categorical kernel of the augmentation `ε`).  This is the common middle term of the
two spliced short exact sequences. -/
-- blueprint.tex cyclic:four-term (Prop. \ref{cyclic:H2Z})
noncomputable abbrev IG : Rep ℤ G := kernel (eps (G := G))

/-- `σ - 1` corestricted to the augmentation ideal `I_G = ker ε`, using
`dHom_comp_eps`.  This is the surjection `ℤ[G] ↠ I_G` of the first spliced SES. -/
-- blueprint.tex cyclic:four-term (Prop. \ref{cyclic:H2Z})
noncomputable def dCorestrict (σ : G) : Rep.leftRegular ℤ G ⟶ IG (G := G) :=
  kernel.lift (eps (G := G)) (dHom σ) (dHom_comp_eps σ)

omit [Finite G] in
theorem dCorestrict_comp_ι (σ : G) :
    dCorestrict σ ≫ kernel.ι (eps (G := G)) = dHom σ :=
  kernel.lift_ι _ _ _

/-- `μ` lands in `ker(σ-1) = ℤ·N_G`: `(σ - 1) ∘ μ = 0`, since `ρ σ N_G = N_G`. -/
-- blueprint.tex cyclic:four-term (Prop. \ref{cyclic:H2Z})
theorem muHom_comp_dHom (σ : G) : muHom (G := G) ≫ dHom σ = 0 := by
  apply Rep.hom_ext
  refine Representation.IntertwiningMap.ext ?_
  refine LinearMap.ext fun a => ?_
  change (dHom σ).hom ((muHom (G := G)).hom a) = 0
  rw [muHom_apply, dHom_apply, map_smul]
  have h : (Rep.leftRegular ℤ G).ρ σ (normElt (G := G)) = normElt (G := G) := by
    rw [normElt]
    exact (Rep.leftRegular ℤ G).ρ.self_norm_apply σ (MonoidAlgebra.single 1 1)
  rw [h, sub_self]

/-- Consequence: `μ` composed with the corestricted `σ-1` is also zero. -/
theorem muHom_comp_dCorestrict (σ : G) : muHom (G := G) ≫ dCorestrict σ = 0 := by
  refine (cancel_mono (kernel.ι (eps (G := G)))).1 ?_
  rw [Category.assoc, dCorestrict_comp_ι, muHom_comp_dHom, zero_comp]

/-- Blueprint `cyclic:four-term`: the first spliced short exact sequence
`0 → ℤ →(μ) ℤ[G] →(σ-1) I_G → 0`. -/
-- blueprint.tex cyclic:four-term (Prop. \ref{cyclic:H2Z})
-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]`, transparent wrapper
-- (verdict: dashboard/definitions/CFT.Cyclic.<name>.json).
@[implicit_reducible]
noncomputable def sesLeft (σ : G) : ShortComplex (Rep ℤ G) :=
  ShortComplex.mk (muHom (G := G)) (dCorestrict σ) (muHom_comp_dCorestrict σ)

/-- Blueprint `cyclic:four-term`: the second spliced short exact sequence
`0 → I_G →(ι) ℤ[G] →(ε) ℤ → 0`. -/
-- blueprint.tex cyclic:four-term (Prop. \ref{cyclic:H2Z})
-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]`, transparent wrapper
-- (verdict: dashboard/definitions/CFT.Cyclic.<name>.json).
@[implicit_reducible]
noncomputable def sesRight : ShortComplex (Rep ℤ G) :=
  ShortComplex.mk (kernel.ι (eps (G := G))) (eps (G := G)) (kernel.condition _)

/-- `N_G = ∑_{g ∈ G} g` as an explicit element of `ℤ[G]`. -/
theorem normElt_eq : (normElt (G := G)) = ∑ g : G, MonoidAlgebra.single g (1 : ℤ) := by
  rw [normElt, Representation.norm, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Representation.ofMulAction_single]
  congr 1
  simp

omit [Finite G] in
/-- The underlying `ℤ`-linear map of the augmentation `ε` is the augmentation
`linearCombination (fun _ => 1) : ℤ[G] → ℤ` of Mathlib's finite-cyclic API. -/
theorem eps_hom_toLinearMap :
    (eps (G := G)).hom.toLinearMap = Finsupp.linearCombination ℤ (fun _ : G => (1 : ℤ)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap := by
  refine MonoidAlgebra.lhom_ext' fun g => LinearMap.ext fun r => ?_
  change (eps (G := G)).hom (MonoidAlgebra.single g r) = _
  rw [eps_single]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, MonoidAlgebra.lsingle_apply,
    MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single, smul_eq_mul, mul_one]

/-- The underlying `ℤ`-linear map of `μ` is `a ↦ a • N_G`. -/
theorem muHom_hom_toLinearMap :
    (muHom (G := G)).hom.toLinearMap = LinearMap.toSpanSingleton ℤ _ (normElt (G := G)) := rfl

/-- The image of `μ` (i.e. `ℤ·N_G`) equals the image of the norm endomorphism
`N = ∑_g ρ(g)` on `ℤ[G]`. -/
theorem range_muHom_eq_range_norm :
    LinearMap.range (muHom (G := G)).hom.toLinearMap
      = LinearMap.range (Rep.norm (Rep.leftRegular ℤ G)).hom.toLinearMap := by
  rw [muHom_hom_toLinearMap]
  apply le_antisymm
  · rintro x ⟨a, rfl⟩
    refine ⟨MonoidAlgebra.single (1 : G) a, ?_⟩
    change (Rep.leftRegular ℤ G).ρ.norm (MonoidAlgebra.single 1 a)
        = LinearMap.toSpanSingleton ℤ _ (normElt (G := G)) a
    rw [LinearMap.toSpanSingleton_apply, normElt, ← map_smul, MonoidAlgebra.smul_single',
      mul_one]
  · rintro x ⟨y, rfl⟩
    refine ⟨Finsupp.linearCombination ℤ (fun _ : G => (1 : ℤ)) y.coeff, ?_⟩
    change LinearMap.toSpanSingleton ℤ _ (normElt (G := G))
          (Finsupp.linearCombination ℤ (fun _ : G => (1 : ℤ)) y.coeff)
        = (Rep.leftRegular ℤ G).ρ.norm y
    rw [LinearMap.toSpanSingleton_apply, normElt]
    conv_rhs => rw [Representation.leftRegular_norm_apply]
    rfl

variable (σ : G)

omit [Finite G] in
/-- The underlying `ℤ`-linear map of `σ - 1` is `ρ(σ) - id`, i.e. Mathlib's
`applyAsHom (leftRegular ℤ G) σ - 𝟙`. -/
theorem dHom_hom_toLinearMap :
    (dHom σ).hom.toLinearMap
      = ((Rep.leftRegular ℤ G).applyAsHom σ - 𝟙 (Rep.leftRegular ℤ G)).hom.toLinearMap := by
  refine LinearMap.ext fun v => ?_
  change (dHom σ).hom v = ((Rep.leftRegular ℤ G).applyAsHom σ - 𝟙 (Rep.leftRegular ℤ G)).hom v
  rw [dHom_apply, Rep.sub_hom]
  change (Rep.leftRegular ℤ G).ρ σ v - v = ((Rep.leftRegular ℤ G).applyAsHom σ).hom v - _
  rw [Rep.applyAsHom_apply]
  rfl

omit [Finite G] in
/-- Blueprint `cyclic:four-term`: `ε` is an epimorphism. -/
-- blueprint.tex cyclic:four-term (Prop. \ref{cyclic:H2Z})
theorem epi_eps : Epi (eps (G := G)) := by
  rw [Rep.epi_iff_surjective]
  intro a
  exact ⟨MonoidAlgebra.single 1 a, eps_single 1 a⟩

omit [Finite G] in
/-- Blueprint `cyclic:four-term`: the second spliced sequence
`0 → I_G → ℤ[G] → ℤ → 0` is short exact.  (`ι` is the kernel inclusion, `ε` is
surjective.) -/
-- blueprint.tex cyclic:four-term (Prop. \ref{cyclic:H2Z})
theorem sesRight_shortExact : (sesRight (G := G)).ShortExact where
  exact := ShortComplex.kernelSequence_exact _
  mono_f := by dsimp [sesRight]; infer_instance
  epi_g := epi_eps

/-- Blueprint `cyclic:four-term`: exactness at the first middle term of
`0 → ℤ →(μ) ℤ[G] →(σ-1) ℤ[G] →(ε) ℤ → 0`, i.e. `ker(σ-1) = im μ`. -/
-- blueprint.tex cyclic:four-term (Prop. \ref{cyclic:H2Z})
theorem fourTerm_exact_left (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    (ShortComplex.mk (muHom (G := G)) (dHom σ) (muHom_comp_dHom σ)).Exact := by
  apply rep_exact_of_range_eq_ker
  change LinearMap.range (muHom (G := G)).hom.toLinearMap
      = LinearMap.ker (dHom σ).hom.toLinearMap
  rw [range_muHom_eq_range_norm,
    Rep.FiniteCyclicGroup.leftRegular.range_norm_eq_ker_applyAsHom_sub ℤ σ hσ,
    dHom_hom_toLinearMap]

/-- Blueprint `cyclic:four-term`: exactness at the second middle term of
`0 → ℤ →(μ) ℤ[G] →(σ-1) ℤ[G] →(ε) ℤ → 0`, i.e. `ker ε = im(σ-1) = I_G`. -/
-- blueprint.tex cyclic:four-term (Prop. \ref{cyclic:H2Z})
theorem fourTerm_exact_right (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    (ShortComplex.mk (dHom σ) (eps (G := G)) (dHom_comp_eps σ)).Exact := by
  apply rep_exact_of_range_eq_ker
  change LinearMap.range (dHom σ).hom.toLinearMap
      = LinearMap.ker (eps (G := G)).hom.toLinearMap
  rw [dHom_hom_toLinearMap, eps_hom_toLinearMap,
    Rep.FiniteCyclicGroup.leftRegular.range_applyAsHom_sub_eq_ker_linearCombination ℤ σ hσ]

/-- Blueprint `cyclic:four-term`: `μ` is a monomorphism (`N_G ≠ 0` in the
torsion-free `ℤ[G]`). -/
-- blueprint.tex cyclic:four-term (Prop. \ref{cyclic:H2Z})
theorem mono_muHom : Mono (muHom (G := G)) := by
  rw [Rep.mono_iff_injective]
  intro a b h
  have hcard : (Fintype.card G : ℤ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have key : ∀ c : ℤ, (eps (G := G)).hom ((muHom (G := G)).hom c) = c * Fintype.card G := by
    intro c
    rw [muHom_apply, map_smul, normElt_eq, map_sum]
    have hsum : ∑ x : G, (eps (G := G)).hom (MonoidAlgebra.single x (1 : ℤ))
        = (Fintype.card G : ℤ) := by
      calc ∑ x : G, (eps (G := G)).hom (MonoidAlgebra.single x (1 : ℤ))
          = ∑ _x : G, (1 : ℤ) := Finset.sum_congr rfl (fun x _ => eps_single x (1 : ℤ))
        _ = (Fintype.card G : ℤ) := by simp
    rw [hsum, smul_eq_mul]
  have hab : a * Fintype.card G = b * Fintype.card G := by
    rw [← key a, ← key b, h]
  exact mul_right_cancel₀ hcard hab

/-- Blueprint `cyclic:four-term`: the corestriction `σ-1 : ℤ[G] ↠ I_G` is an
epimorphism (equivalently, exactness of the four-term sequence at the second
middle term, `fourTerm_exact_right`, via `exact_iff_epi_kernel_lift`). -/
theorem epi_dCorestrict (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    Epi (dCorestrict σ) :=
  (ShortComplex.exact_iff_epi_kernel_lift
    (ShortComplex.mk (dHom σ) (eps (G := G)) (dHom_comp_eps σ))).1 (fourTerm_exact_right σ hσ)

/-- Blueprint `cyclic:four-term`: the first spliced sequence
`0 → ℤ → ℤ[G] → I_G → 0` is short exact.  (`μ` is injective since `N_G ≠ 0`;
`σ-1` corestricts to a surjection onto `I_G = ker ε` with kernel `ℤ·N_G = im μ`.) -/
-- blueprint.tex cyclic:four-term (Prop. \ref{cyclic:H2Z})
theorem sesLeft_shortExact (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    (sesLeft (G := G) σ).ShortExact where
  exact := by
    -- Compare with the four-term middle-exactness `mk μ (σ-1)`: the two short
    -- complexes agree via `τ₁ = τ₂ = id` and `τ₃ = ι : I_G ↪ ℤ[G]` (mono), so
    -- exactness transfers by `exact_iff_of_epi_of_isIso_of_mono`.
    let φ : sesLeft (G := G) σ ⟶
        ShortComplex.mk (muHom (G := G)) (dHom σ) (muHom_comp_dHom σ) :=
      { τ₁ := 𝟙 _
        τ₂ := 𝟙 _
        τ₃ := kernel.ι (eps (G := G))
        comm₁₂ := by simp [sesLeft]
        comm₂₃ := by simp [sesLeft, dCorestrict_comp_ι] }
    have : Epi φ.τ₁ := by change Epi (𝟙 (Rep.trivial ℤ G ℤ)); infer_instance
    have : IsIso φ.τ₂ := by change IsIso (𝟙 (Rep.leftRegular ℤ G)); infer_instance
    have : Mono φ.τ₃ := by change Mono (kernel.ι (eps (G := G))); infer_instance
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (fourTerm_exact_left σ hσ)
  mono_f := mono_muHom
  epi_g := epi_dCorestrict σ hσ

end FourTerm

section H2Z

variable (σ : G) (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)

/-- The group ring `ℤ[G] = Rep.leftRegular ℤ G` is an *induced* module: it is the
induced module of the trivial `G`-module `ℤ` (`Ind_G(ℤ) ≅ ℤ[G]`,
`CFT.Foundations.indTrivialIso`).  This is the common middle term of both
spliced short exact sequences of the four-term sequence. -/
-- blueprint.tex cyclic:H2Z (Prop.); foundations:ind-acyclic (Prop. 1.10)
theorem isInduced_leftRegular : CFT.Foundations.IsInduced (Rep.leftRegular ℤ G) :=
  (CFT.Foundations.isInduced_ind (Rep.trivial ℤ G ℤ)).of_iso
    CFT.Foundations.indTrivialIso.symm

/-- `ℤ[G] = Rep.leftRegular ℤ G` is Tate-acyclic in every degree: `Ĥⁿ(G, ℤ[G]) = 0`.
This is `isZero_tateCohomology_of_isInduced` applied to `isInduced_leftRegular`. -/
-- blueprint.tex cyclic:H2Z (Prop.); foundations:ind-acyclic (Prop. 1.10)
theorem isZero_tateCohomology_leftRegular (n : ℤ) :
    IsZero (tateCohomology (Rep.leftRegular ℤ G) n) :=
  CFT.Foundations.isZero_tateCohomology_of_isInduced isInduced_leftRegular n

/-- Blueprint `cyclic:H2Z`: the iterated connecting homomorphism
`δ² : Ĥ⁰(G,ℤ) ⟶ Ĥ²(G,ℤ)` of the four-term sequence, as the composite of the two
Tate connecting maps of the spliced short exact sequences `sesRight` and `sesLeft`
through the common middle term `I_G`. -/
-- blueprint.tex cyclic:H2Z (Prop.)
-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]`, transparent wrapper
-- (verdict: dashboard/definitions/CFT.Cyclic.<name>.json).
@[implicit_reducible]
noncomputable def deltaSq :
    tateCohomology (Rep.trivial ℤ G ℤ) 0 ⟶ tateCohomology (Rep.trivial ℤ G ℤ) 2 :=
  TateCohomology.δ (sesRight_shortExact (G := G)) 0 ≫ TateCohomology.δ (sesLeft_shortExact σ hσ) 1

/-- Blueprint `cyclic:H2Z`: the iterated connecting map
`δ² : Ĥ⁰(G,ℤ) = ℤ/nℤ ≅ Ĥ²(G,ℤ)` is an isomorphism (both spliced sequences have the
induced, Tate-acyclic module `ℤ[G]` on their flanks). -/
-- blueprint.tex cyclic:H2Z (Prop.)
theorem cyclic_H2Z_deltaSq_isIso : IsIso (deltaSq σ hσ) := by
  -- Each `TateCohomology.δ` is an isomorphism because its middle term `ℤ[G]` is Tate-acyclic:
  -- the source neighbour zero forces `Mono` (via `TateCohomology.exact₃`) and the target
  -- neighbour zero forces `Epi` (via `TateCohomology.exact₁`), so `isIso_of_mono_of_epi`.
  -- This is the `tateShiftUpStepIso` template from `DimensionShift.lean`.
  have e1 : IsIso (TateCohomology.δ (sesRight_shortExact (G := G)) 0) := by
    have hmono : Mono (TateCohomology.δ (sesRight_shortExact (G := G)) 0) :=
      (TateCohomology.exact₃ (sesRight_shortExact (G := G)) 0).mono_g
        ((isZero_tateCohomology_leftRegular (G := G) 0).eq_of_src _ _)
    have hepi : Epi (TateCohomology.δ (sesRight_shortExact (G := G)) 0) :=
      (TateCohomology.exact₁ (sesRight_shortExact (G := G)) 0).epi_f
        ((isZero_tateCohomology_leftRegular (G := G) 1).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  have e2 : IsIso (TateCohomology.δ (sesLeft_shortExact σ hσ) 1) := by
    have hmono : Mono (TateCohomology.δ (sesLeft_shortExact σ hσ) 1) :=
      (TateCohomology.exact₃ (sesLeft_shortExact σ hσ) 1).mono_g
        ((isZero_tateCohomology_leftRegular (G := G) 1).eq_of_src _ _)
    have hepi : Epi (TateCohomology.δ (sesLeft_shortExact σ hσ) 1) :=
      (TateCohomology.exact₁ (sesLeft_shortExact σ hσ) 1).epi_f
        ((isZero_tateCohomology_leftRegular (G := G) 2).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  rw [deltaSq]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ e1 e2

/-- Blueprint `cyclic:H2Z`: for finite cyclic `G` of order `n = #G`, `Ĥ²(G,ℤ)` is
cyclic of order `n`, i.e. isomorphic to `ℤ/nℤ`.  (Via `δ²` and
`Ĥ⁰(G,ℤ) = ℤ^G/N_G ℤ = ℤ/nℤ`.) -/
-- blueprint.tex cyclic:H2Z (Prop.)
theorem cyclic_H2Z_isCyclic (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    Nonempty (tateCohomology (Rep.trivial ℤ G ℤ) 2 ≅
      ModuleCat.of ℤ (ZMod (Nat.card G))) :=
  -- `Ĥ²(G,ℤ) ≅ Ĥ⁰(G,ℤ)` (inverse of the periodicity iso `δ²`), and
  -- `Ĥ⁰(G,ℤ) ≅ ℤᴳ/N_G ℤ = cokernel(N_G) ≅ ℤ/(#G)ℤ = ZMod (#G)`.
  by
    have := cyclic_H2Z_deltaSq_isIso σ hσ
    exact ⟨(asIso (deltaSq σ hσ)).symm ≪≫
      CFT.Foundations.tateCohomologyIsoNormQuotient (Rep.trivial ℤ G ℤ) ≪≫
      CFT.Foundations.cokernelTateH0NormTrivialIsoZMod G⟩

end H2Z

section TensorSES

open MonoidalCategory

/-!
### Tensoring the two cyclic short exact sequences by an arbitrary `A`

Blueprint `cyclic:periodicity`, Step 2.  Applying `- ⊗ A` (the monoidal
`tensorRight A : Rep ℤ G ⥤ Rep ℤ G`, diagonal `G`-action) to the two spliced
short exact sequences `sesLeft`/`sesRight` of `cyclic:four-term` yields two short
exact sequences of `G`-modules with intermediate coefficient the *tensor*
`I_G ⊗ A` (not the submodule `I_G A ⊆ A`).

`- ⊗ A` is **not** exact over `ℤ` in general; exactness here is derived from the
fact that both underlying `ℤ`-module sequences are **`ℤ`-split** (all three terms
`ℤ`, `ℤ[G]`, `I_G = ker ε` are `ℤ`-free).  We exhibit the underlying `ℤ`-linear
splittings explicitly (a retraction of `μ` for `sesLeft`, a section of `ε` for
`sesRight`), map them through the additive functor `- ⊗ A.V` on `ModuleCat ℤ`,
and reflect the resulting short-exactness back through the faithful, exact
forgetful functor `forget₂ (Rep ℤ G) (ModuleCat ℤ)`.
-/

/-!
The generic-base-ring helpers below are stated over an arbitrary `CommRing k`
(with `k` and the group `H` in the *same* universe) so that the forgetful functor
`forget₂ (Rep k H) (ModuleCat k)` elaborates cleanly.  Writing
`forget₂ (Rep ℤ G) (ModuleCat ℤ)` directly fails to synthesise the
concrete-category `FunLike`/morphism instances because of the `Module ℤ` diamond
(`AddCommGroup.toIntModule` vs `A.hV2`); see the `cyclic-4-1` notes.  The
`ℤ`-specific deliverables are obtained by instantiating these helpers at `k = ℤ`,
supplying the retraction/section as bare `ℤ`-linear maps (never mentioning
`forget₂`). -/

section Generic

universe u

variable {k H : Type u} [CommRing k] [Group H]

/-- **Reflection helper.** If the underlying `k`-module sequence of a short
complex `S` in `Rep k H` admits a `k`-splitting `sM`, then `S ⊗ A` is short exact
for every `A`: map the splitting through the additive functor `- ⊗ A.V` on
`ModuleCat k` (a split short complex maps to a split, hence short exact, short
complex), transport it along the natural iso `(- ⊗ A) ⋙ forget₂ ≅ forget₂ ⋙ (- ⊗
A.V)`, and reflect short-exactness through the faithful, exact `forget₂`. -/
-- blueprint.tex cyclic:periodicity (Step 2)
theorem tensorRight_shortExact_of_forgetSplitting (A : Rep k H)
    {S : ShortComplex (Rep k H)}
    (sM : (S.map (forget₂ (Rep k H) (ModuleCat k))).Splitting) :
    (S.map (tensorRight A)).ShortExact := by
  apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
    (forget₂ (Rep k H) (ModuleCat k))
  -- `(- ⊗ A) ⋙ forget₂ ≅ forget₂ ⋙ (- ⊗ A.V)` (tensor computed on modules).
  have e : tensorRight A ⋙ forget₂ (Rep k H) (ModuleCat k) ≅
      forget₂ (Rep k H) (ModuleCat k) ⋙ tensorRight (ModuleCat.of k A.V) :=
    NatIso.ofComponents (fun X => Iso.refl _) (by
      intro X Y f
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      rfl)
  -- Map the splitting through the additive `- ⊗ A.V`, then transport along `e`.
  have sT := sM.map (tensorRight (ModuleCat.of k A.V))
  exact (sT.ofIso (S.mapNatIso e).symm).shortExact

/-- Build a `k`-splitting of `S.map (forget₂ …)` from a `k`-linear retraction `r`
of the underlying map `S.f` (with `S` short exact). -/
noncomputable def forgetSplitting_of_retraction {S : ShortComplex (Rep k H)} (hS : S.ShortExact)
    (r : (S.map (forget₂ (Rep k H) (ModuleCat k))).X₂ ⟶
         (S.map (forget₂ (Rep k H) (ModuleCat k))).X₁)
    (hr : (S.map (forget₂ (Rep k H) (ModuleCat k))).f ≫ r = 𝟙 _) :
    (S.map (forget₂ (Rep k H) (ModuleCat k))).Splitting :=
  ShortComplex.Splitting.ofExactOfRetraction
    (S.map (forget₂ (Rep k H) (ModuleCat k)))
    (hS.map_of_exact (forget₂ (Rep k H) (ModuleCat k))).exact
    r hr
    (hS.map_of_exact (forget₂ (Rep k H) (ModuleCat k))).epi_g

/-- Build a `k`-splitting of `S.map (forget₂ …)` from a `k`-linear section `s`
of the underlying map `S.g` (with `S` short exact). -/
noncomputable def forgetSplitting_of_section {S : ShortComplex (Rep k H)} (hS : S.ShortExact)
    (s : S.X₃.V →ₗ[k] S.X₂.V) (hs : S.g.hom.toLinearMap ∘ₗ s = LinearMap.id) :
    (S.map (forget₂ (Rep k H) (ModuleCat k))).Splitting :=
  ShortComplex.Splitting.ofExactOfSection
    (S.map (forget₂ (Rep k H) (ModuleCat k)))
    (hS.map_of_exact (forget₂ (Rep k H) (ModuleCat k))).exact
    (ModuleCat.ofHom s)
    (by
      change ModuleCat.ofHom s ≫ (forget₂ (Rep k H) (ModuleCat k)).map S.g = 𝟙 _
      rw [Rep.forget₂_moduleCat_map, ← ModuleCat.ofHom_comp, hs]
      rfl)
    (hS.map_of_exact (forget₂ (Rep k H) (ModuleCat k))).mono_f

end Generic

variable (σ : G)

/-- Blueprint `cyclic:periodicity` (Step 2): `sesLeft ⊗ A` is short exact,
i.e. `0 → ℤ⊗A → ℤ[G]⊗A → I_G⊗A → 0` is a short exact sequence of `G`-modules.
The underlying `ℤ`-module sequence `0 → ℤ →(μ) ℤ[G] → I_G → 0` splits over `ℤ` via
the retraction of `μ` given by the coefficient at `1 ∈ G` (`μ(a) = a·N_G` and
`N_G = ∑_g g` has `1`-coefficient `1`, so `(μ a) 1 = a`). -/
-- blueprint.tex cyclic:periodicity (Step 2); cyclic:four-term
theorem sesLeftTensor_shortExact (A : Rep ℤ G)
    (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    ((sesLeft (G := G) σ).map (tensorRight A)).ShortExact :=
  tensorRight_shortExact_of_forgetSplitting A
    (forgetSplitting_of_retraction (sesLeft_shortExact σ hσ)
      (ModuleCat.ofHom ((Finsupp.lapply (1 : G) : (G →₀ ℤ) →ₗ[ℤ] ℤ) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap))
      (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        have h1 : (sesLeft (G := G) σ).f.hom.toLinearMap (1 : ℤ) = normElt (G := G) := by
          change (muHom (G := G)).hom.toLinearMap (1 : ℤ) = _
          rw [muHom_hom_toLinearMap, LinearMap.toSpanSingleton_apply, one_smul]
        change ((Finsupp.lapply (1 : G) : (G →₀ ℤ) →ₗ[ℤ] ℤ) ∘ₗ
            (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap)
          ((sesLeft (G := G) σ).f.hom.toLinearMap (1 : ℤ)) = 1
        rw [h1, LinearMap.comp_apply, LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply,
          Finsupp.lapply_apply, normElt_eq, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        simp [MonoidAlgebra.coeff_single]))

omit [Finite G] in
/-- Blueprint `cyclic:periodicity` (Step 2): `sesRight ⊗ A` is short exact,
i.e. `0 → I_G⊗A → ℤ[G]⊗A → ℤ⊗A → 0` is a short exact sequence of `G`-modules.
The underlying `ℤ`-module sequence `0 → I_G →(ι) ℤ[G] →(ε) ℤ → 0` splits over `ℤ`
via the section of `ε` given by `n ↦ single 1 n` (`ε (single 1 n) = n`). -/
-- blueprint.tex cyclic:periodicity (Step 2); cyclic:four-term
theorem sesRightTensor_shortExact (A : Rep ℤ G) :
    ((sesRight (G := G)).map (tensorRight A)).ShortExact :=
  tensorRight_shortExact_of_forgetSplitting A
    (forgetSplitting_of_section (sesRight_shortExact (G := G))
      (MonoidAlgebra.lsingle (1 : G) : ℤ →ₗ[ℤ] MonoidAlgebra ℤ G)
      (by
        apply LinearMap.ext_ring
        change (eps (G := G)).hom.toLinearMap
          ((MonoidAlgebra.lsingle (1 : G) : ℤ →ₗ[ℤ] MonoidAlgebra ℤ G) 1) = 1
        rw [eps_hom_toLinearMap, MonoidAlgebra.lsingle_apply]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply,
          MonoidAlgebra.coeff_single, Finsupp.linearCombination_single, smul_eq_mul, mul_one]))

/-!
### The iterated connecting map `δ² : Ĥⁱ(A) ≅ Ĥⁱ⁺²(A)` for arbitrary `A`

Blueprint `cyclic:periodicity`, Step 2 (the dimension-shift iso `foundations:dim-shift`
for shift by `2`).  The two tensored short exact sequences share the common middle
term `ℤ[G] ⊗ A = leftRegular ⊗ A`, which is *induced* (hence Tate-acyclic), so each
of the two Tate connecting maps is an isomorphism; their composite (with the outer
terms `ℤ ⊗ A` identified with `A` via the left unitor `λ_ A`) is `δ²`. -/

/-- The common middle term `ℤ[G] ⊗ A = leftRegular ⊗ A` of the two tensored short
exact sequences is *induced*: via the braiding `leftRegular ⊗ A ≅ A ⊗ leftRegular`
and `indTensorIso A : Ind_G(A) ≅ A ⊗ leftRegular`, it is isomorphic to `Ind_G(A)`. -/
-- blueprint.tex cyclic:periodicity (Step 2); foundations:ind-acyclic
theorem isInduced_leftRegular_tensor (A : Rep ℤ G) :
    CFT.Foundations.IsInduced (Rep.leftRegular ℤ G ⊗ A) :=
  ⟨A, ⟨(β_ (Rep.leftRegular ℤ G) A) ≪≫ (CFT.Foundations.indTensorIso A).symm⟩⟩

/-- `ℤ[G] ⊗ A = leftRegular ⊗ A` is Tate-acyclic in every degree
(`isZero_tateCohomology_of_isInduced` applied to `isInduced_leftRegular_tensor`). -/
-- blueprint.tex cyclic:periodicity (Step 2); foundations:ind-acyclic
theorem isZero_tateCohomology_leftRegular_tensor (A : Rep ℤ G) (n : ℤ) :
    IsZero (tateCohomology (Rep.leftRegular ℤ G ⊗ A) n) :=
  CFT.Foundations.isZero_tateCohomology_of_isInduced (isInduced_leftRegular_tensor A) n

/-- Blueprint `cyclic:periodicity` (Step 2): the iterated Tate connecting map
`δ² : Ĥⁱ(G,A) ⟶ Ĥⁱ⁺²(G,A)`, the composite of the two Tate connecting maps of the
tensored short exact sequences `sesRight ⊗ A` and `sesLeft ⊗ A` through the common
middle term `I_G ⊗ A`, with the outer terms `ℤ ⊗ A` identified with `A` via the
left unitor `λ_ A`.  This is the dimension-shift iso `foundations:dim-shift` for a
shift by `2`. -/
-- blueprint.tex cyclic:periodicity (Step 2); foundations:dim-shift
noncomputable def deltaSqCoeff (A : Rep ℤ G) (i : ℤ)
    (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    tateCohomology A i ⟶ tateCohomology A (i + 2) :=
  (tateCohomologyFunctor i).map (λ_ A).inv ≫
    TateCohomology.δ (sesRightTensor_shortExact (G := G) A) i ≫
    TateCohomology.δ (sesLeftTensor_shortExact σ A hσ) (i + 1) ≫
    (eqToHom (show tateCohomology
          (((sesLeft (G := G) σ).map (tensorRight A)).X₁) (i + 1 + 1)
        = tateCohomology
          (((sesLeft (G := G) σ).map (tensorRight A)).X₁) (i + 2)
        by rw [show (i + 1 + 1 : ℤ) = i + 2 by ring])) ≫
    (tateCohomologyFunctor (i + 2)).map (λ_ A).hom

/-- Blueprint `cyclic:periodicity` (Step 2): `δ²` is an isomorphism for every `A`
and every `i`.  Each of the two Tate connecting maps is an iso because the common
middle term `ℤ[G] ⊗ A` is Tate-acyclic (`isZero_tateCohomology_leftRegular_tensor`);
this is the `tateShiftUpStepIso` template of `DimensionShift.lean`
(`TateCohomology.exact₁`/`TateCohomology.exact₃` + `isIso_of_mono_of_epi`). -/
-- blueprint.tex cyclic:periodicity (Step 2); foundations:dim-shift, foundations:tate-les
theorem isIso_deltaSqCoeff (A : Rep ℤ G) (i : ℤ)
    (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    IsIso (deltaSqCoeff σ A i hσ) := by
  -- `TateCohomology.δ` of `sesRight ⊗ A` (degree `i`): iso since the middle term is acyclic.
  have hR : IsIso (TateCohomology.δ (sesRightTensor_shortExact (G := G) A) i) := by
    have hmono : Mono (TateCohomology.δ (sesRightTensor_shortExact (G := G) A) i) :=
      (TateCohomology.exact₃ (sesRightTensor_shortExact (G := G) A) i).mono_g
        ((isZero_tateCohomology_leftRegular_tensor A i).eq_of_src _ _)
    have hepi : Epi (TateCohomology.δ (sesRightTensor_shortExact (G := G) A) i) :=
      (TateCohomology.exact₁ (sesRightTensor_shortExact (G := G) A) i).epi_f
        ((isZero_tateCohomology_leftRegular_tensor A (i + 1)).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  -- `TateCohomology.δ` of `sesLeft ⊗ A` (degree `i+1`): iso for the same reason.
  have hL : IsIso (TateCohomology.δ (sesLeftTensor_shortExact σ A hσ) (i + 1)) := by
    have hmono : Mono (TateCohomology.δ (sesLeftTensor_shortExact σ A hσ) (i + 1)) :=
      (TateCohomology.exact₃ (sesLeftTensor_shortExact σ A hσ) (i + 1)).mono_g
        ((isZero_tateCohomology_leftRegular_tensor A (i + 1)).eq_of_src _ _)
    have hepi : Epi (TateCohomology.δ (sesLeftTensor_shortExact σ A hσ) (i + 1)) :=
      (TateCohomology.exact₁ (sesLeftTensor_shortExact σ A hσ) (i + 1)).epi_f
        ((isZero_tateCohomology_leftRegular_tensor A (i + 1 + 1)).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  rw [deltaSqCoeff]
  exact IsIso.comp_isIso' inferInstance
    (IsIso.comp_isIso' hR
      (IsIso.comp_isIso' hL
        (IsIso.comp_isIso' inferInstance
          (Functor.map_isIso (tateCohomologyFunctor (i + 2)) (λ_ A).hom))))

/-- Blueprint `cyclic:periodicity` (Step 2): `δ²` bundled as an isomorphism
`Ĥⁱ(G,A) ≅ Ĥⁱ⁺²(G,A)`, for use by `cyclic-5-2`. -/
-- blueprint.tex cyclic:periodicity (Step 2); foundations:dim-shift
noncomputable def deltaSqCoeffIso (A : Rep ℤ G) (i : ℤ)
    (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    tateCohomology A i ≅ tateCohomology A (i + 2) :=
  haveI := isIso_deltaSqCoeff σ A i hσ
  asIso (deltaSqCoeff σ A i hσ)

end TensorSES

section LowDegree

variable {V : Type} [AddCommGroup V] [Module ℤ V] (ρ : Representation ℤ G V)
  (σ : G)

omit [Finite G] in
/-- Blueprint `cyclic:low-degree` (cyclic identification, degree 0):
`Aᴳ = ker(σ - 1)`, because `σ` generates `G` (a vector is `G`-invariant iff it is
fixed by the generator `σ`).  This is the cyclic-specific input that turns the
general degree-0 Tate identification `Ĥ⁰(G,A) ≅ Aᴳ/N_G A`
(`tateCohomologyIsoNormQuotient`) into the explicit cyclic formula. -/
-- blueprint.tex cyclic:low-degree (Prop.)
theorem cyclic_invariants_eq_ker (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    ρ.invariants = LinearMap.ker (ρ σ - LinearMap.id) := by
  ext x
  rw [Representation.mem_invariants_iff_of_forall_mem_zpowers ρ σ hσ, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

/-- Blueprint `cyclic:low-degree` (cyclic identification, degree -1):
`I_G A = (σ - 1)A`, i.e. the augmentation submodule is the image of `σ - 1`
(`cyclic:augmentation`).  Combined with the general degree-(-1) identification
`Ĥ⁻¹(G,A) ≅ ₙA/I_G A` (`tateCohomologyNegOneIso`) this yields the explicit cyclic
formula `Ĥ⁻¹(G,A) = ₙA/(σ-1)A`.  (Cf. Mathlib
`Representation.FiniteCyclicGroup.coinvariantsKer_eq_range`.) -/
-- blueprint.tex cyclic:low-degree (Prop.), cyclic:augmentation
theorem cyclic_augSubmodule_eq_range (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    Representation.Coinvariants.ker ρ = LinearMap.range (ρ σ - LinearMap.id) :=
  Representation.FiniteCyclicGroup.coinvariantsKer_eq_range ρ σ hσ

/-- Blueprint `cyclic:low-degree`: `Ĥ⁰(G,A) = Aᴳ/N_G A`, realised (via foundations
`tateCohomologyIsoNormQuotient`) as the cokernel of the norm `N_G : A_G → Aᴳ`;
`Aᴳ = ker(σ-1)` by `cyclic_invariants_eq_ker` and `N_G A` is its norm image. -/
-- blueprint.tex cyclic:low-degree (Prop.)
theorem cyclic_low_degree_H0 (A : Rep ℤ G) :
    Nonempty (tateCohomology A 0 ≅
      Limits.cokernel (CFT.Foundations.tateH0Norm A)) :=
  ⟨CFT.Foundations.tateCohomologyIsoNormQuotient A⟩

/-- Blueprint `cyclic:low-degree`: `Ĥ⁻¹(G,A) = ₙA/(σ-1)A`, realised (via foundations
`tateCohomologyNegOneIso`) as the kernel of the norm `N_G : A_G → Aᴳ`, i.e.
`ₙA/I_G A`; `I_G A = (σ-1)A` by `cyclic_augSubmodule_eq_range`. -/
-- blueprint.tex cyclic:low-degree (Prop.)
theorem cyclic_low_degree_Hneg1 (A : Rep ℤ G) :
    Nonempty (tateCohomology A (-1) ≅
      Limits.kernel (CFT.Foundations.tateH0Norm A)) :=
  ⟨CFT.Foundations.tateCohomologyNegOneIso A⟩

end LowDegree

section UnitScalar

/-- Blueprint `cyclic:periodicity` (Step 3), from `foundations:annihilation`:
since `n = #G` annihilates every Tate cohomology group
(`CFT.Foundations.card_smul_tateCohomology`), a scalar `m : ℤ` that is a **unit
modulo `n`** acts invertibly on `Ĥⁱ(G,A)`, i.e. the endomorphism `m • 𝟙` is an
isomorphism.

Proof: the `ℤ`-action on `Ĥⁱ(G,A)` factors through `ZMod n` because `n • x = 0`
for all `x`; pick an integer `m'` lifting the inverse of `m` in `ZMod n`, so
`m * m' ≡ 1 (mod n)`, i.e. `m * m' = 1 + n * k`.  Then `(m • 𝟙) ≫ (m' • 𝟙) =
(m * m') • 𝟙 = 𝟙 + (n * k) • 𝟙 = 𝟙`, since `n • 𝟙 = 0`.  Hence `m • 𝟙` has
two-sided inverse `m' • 𝟙`. -/
-- blueprint.tex foundations:annihilation (Prop. 1.15); cyclic:periodicity (Step 3)
theorem isIso_zsmul_tateCohomology (A : Rep ℤ G) (i : ℤ) (m : ℤ)
    (hm : IsUnit (m : ZMod (Fintype.card G))) :
    IsIso (m • 𝟙 (tateCohomology A i)) := by
  set X := tateCohomology A i with hX
  set n : ℕ := Fintype.card G with hn
  have : Nonempty G := ⟨1⟩
  have : NeZero n := ⟨Fintype.card_pos.ne'⟩
  -- `n • 𝟙 X = 0` as a morphism, from `card_smul_tateCohomology`.
  have hn0 : (n : ℤ) • 𝟙 X = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [ModuleCat.hom_zsmul, ModuleCat.hom_id, natCast_zsmul]
    exact CFT.Foundations.card_smul_tateCohomology A i x
  -- Lift the inverse of `m` in `ZMod n` to an integer `m'` with `m * m' ≡ 1`.
  set c : ZMod n := (↑hm.unit⁻¹ : ZMod n) with hc
  have hmc : (m : ZMod n) * c = 1 := by
    have h1 : hm.unit * hm.unit⁻¹ = 1 := mul_inv_cancel _
    calc (m : ZMod n) * c = (↑hm.unit : ZMod n) * (↑hm.unit⁻¹ : ZMod n) := by
              rw [hc, hm.unit_spec]
      _ = ↑(hm.unit * hm.unit⁻¹) := (Units.val_mul _ _).symm
      _ = 1 := by rw [h1, Units.val_one]
  set m' : ℤ := (c.val : ℤ) with hm'
  have hcast : ((m' : ℤ) : ZMod n) = c := by
    rw [hm', Int.cast_natCast]
    exact ZMod.natCast_rightInverse c
  have hdvd : (n : ℤ) ∣ (m * m' - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [hcast]
    rw [hmc, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  -- `(m * m') • 𝟙 X = 𝟙 X`.
  have hmm : (m * m') • 𝟙 X = 𝟙 X := by
    have hsum : m * m' = 1 + (n : ℤ) * k := by linarith [hk]
    rw [hsum, add_smul, one_smul, mul_comm (n : ℤ) k, mul_smul, hn0, smul_zero, add_zero]
  refine ⟨⟨m' • 𝟙 X, ?_, ?_⟩⟩
  · rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.comp_id, smul_smul, hmm]
  · rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.comp_id, smul_smul, mul_comm,
      hmm]

end UnitScalar

section Periodicity

open MonoidalCategory
open CFT.Cup

/-!
### Blueprint `cyclic:periodicity`: 2-periodicity via cup with a generator `χ`

We do NOT weaken these statements to a bare "there exists an iso": the
load-bearing content of the blueprint theorem is that the period-`2` isomorphism
**is** cup with `χ`, so the definitions and statements below mention the Tate cup
product `CFT.Cup.tateCup` explicitly.

`χ` is an arbitrary generator of `Ĥ²(G,ℤ)`, taken here as an element of the Tate
cohomology of the **monoidal unit** `𝟙_ (Rep ℤ G)` (the trivial `ℤ`-linear
representation on `ℤ`), so that the canonical pairing `ℤ ⊗ A ≅ A` is the left
unitor `λ_ A` of `Rep ℤ G`.  "Generator" is `Submodule.span ℤ {χ} = ⊤`.
-/

variable (χ : tateCohomology (𝟙_ (Rep ℤ G)) 2)

/-- The canonical generator `1 ∈ Ĥ⁰(G,ℤ)`: the class of the invariant `1 ∈ ℤ = ℤᴳ`
of the trivial module `𝟙_ (Rep ℤ G) = Rep.trivial ℤ G ℤ` (image of the invariant
`1` under `Aᴳ ≅ H⁰ ↠ Ĥ⁰`). -/
-- blueprint.tex cyclic:periodicity (Step 1)
noncomputable def tateOne :
    tateCohomology (Rep.trivial ℤ G ℤ) 0 :=
  (CFT.Foundations.tateH0ToTateZero (Rep.trivial ℤ G ℤ)).hom
    ((groupCohomology.H0Iso (Rep.trivial ℤ G ℤ)).inv.hom
      ⟨(1 : ℤ), by rw [Representation.mem_invariants]; intro g; simp⟩)

/-- Blueprint `cyclic:periodicity` (Step 1): the distinguished class
`δ²(1) ∈ Ĥ²(𝟙_ (Rep ℤ G))`, the image under the iterated connecting map `δ²`
(`deltaSq`) of the canonical generator `1 ∈ Ĥ⁰(G,ℤ)` (`tateOne`).  Here
`𝟙_ (Rep ℤ G) = Rep.trivial ℤ G ℤ` is the monoidal-unit identification. -/
-- blueprint.tex cyclic:periodicity (Step 1); cyclic:H2Z
-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]`, transparent wrapper
-- (verdict: dashboard/definitions/CFT.Cyclic.<name>.json).
@[implicit_reducible]
noncomputable def chi0 (σ : G) (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    tateCohomology (𝟙_ (Rep ℤ G)) 2 :=
  (deltaSq σ hσ).hom tateOne

/-- A linear/epi map sends an additive-`ℤ` generator to a generator: if
`Submodule.span ℤ {a} = ⊤` and `f` is an epimorphism of `ℤ`-modules, then
`Submodule.span ℤ {f a} = ⊤`.  (An iso is in particular epi.) -/
private lemma span_singleton_map_eq_top {X Y : ModuleCat ℤ} (f : X ⟶ Y) [Epi f]
    {a : X} (ha : Submodule.span ℤ ({a} : Set X) = ⊤) :
    Submodule.span ℤ ({f.hom a} : Set Y) = ⊤ := by
  have hrange : LinearMap.range f.hom = ⊤ := (ModuleCat.epi_iff_range_eq_top f).mp ‹Epi f›
  rw [← Set.image_singleton, ← Submodule.map_span, ha, Submodule.map_top, hrange]

/-- Blueprint `cyclic:periodicity` (Step 1): the distinguished class `tateOne`
generates `Ĥ⁰(G,ℤ)`.  `tateOne` is the image of the generator `1 ∈ ℤ = ℤᴳ` of
the invariants under the iso `H0Iso.inv` (`Aᴳ ≅ H⁰`) followed by the surjection
`tateH0ToTateZero` (`H⁰ ↠ Ĥ⁰`); each map carries a generator to a generator. -/
-- blueprint.tex cyclic:periodicity (Step 1); cyclic:H2Z
theorem span_tateOne :
    Submodule.span ℤ ({tateOne} : Set (tateCohomology (Rep.trivial ℤ G ℤ) 0)) = ⊤ := by
  have hmem : (1 : ℤ) ∈ (Rep.trivial ℤ G ℤ).ρ.invariants := by
    rw [Representation.mem_invariants]; intro g; simp
  -- `1` generates the invariants object `ℤᴳ = ℤ`.
  have hbase : Submodule.span ℤ
      ({(⟨(1 : ℤ), hmem⟩ : (Rep.trivial ℤ G ℤ).ρ.invariants)} : Set _) = ⊤ := by
    rw [Submodule.eq_top_iff']
    rintro ⟨v, hv⟩
    rw [Submodule.mem_span_singleton]
    exact ⟨v, by apply Subtype.ext; simp⟩
  -- Push through `H0Iso.inv` (an iso, hence epi).
  have : Epi (groupCohomology.H0Iso (Rep.trivial ℤ G ℤ)).inv := inferInstance
  have h1 := span_singleton_map_eq_top (groupCohomology.H0Iso (Rep.trivial ℤ G ℤ)).inv hbase
  -- Push through the surjection `H⁰ ↠ Ĥ⁰`.
  have : Epi (CFT.Foundations.tateH0ToTateZero (Rep.trivial ℤ G ℤ)) :=
    (CFT.Foundations.tateTyingExactRight (Rep.trivial ℤ G ℤ)).2
  exact span_singleton_map_eq_top (CFT.Foundations.tateH0ToTateZero (Rep.trivial ℤ G ℤ)) h1

/-- Blueprint `cyclic:periodicity` (Step 1): the distinguished class `chi0 = δ²(1)`
generates `Ĥ²(G,ℤ)`.  `chi0` is the image of the generator `tateOne` under the
isomorphism `deltaSq` (`cyclic_H2Z_deltaSq_isIso`), which carries a generator to a
generator. -/
-- blueprint.tex cyclic:periodicity (Step 1); cyclic:H2Z
theorem span_chi0 (σ : G) (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    Submodule.span ℤ ({chi0 σ hσ} : Set _) = ⊤ := by
  have : IsIso (deltaSq σ hσ) := cyclic_H2Z_deltaSq_isIso σ hσ
  have : Epi (deltaSq σ hσ) := inferInstance
  exact span_singleton_map_eq_top (deltaSq σ hσ) span_tateOne

/-- In a `ℤ`-module generated by `a`, every element is a `zsmul` multiple of `a`.  The span
membership yields the `ModuleCat` module smul; it is converted once to the group `zsmul`
(`Int.cast_smul_eq_zsmul`, `Int.cast_id`), which is what `addOrderOf`/`zmultiples` use.
(Extracted from `exists_unit_smul_chi0`, which needs it three times.) -/
private lemma exists_zsmul_eq_of_span_eq_top {M : ModuleCat ℤ} {a : M}
    (ha : Submodule.span ℤ ({a} : Set M) = ⊤) (x : M) : ∃ m : ℤ, m • a = x := by
  have hx : x ∈ Submodule.span ℤ ({a} : Set M) := by rw [ha]; trivial
  obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1 hx
  exact ⟨m, by rw [← Int.cast_smul_eq_zsmul (R := ℤ) m a, Int.cast_id]; exact hm⟩

/-- Blueprint `cyclic:periodicity`: `Ĥ²(G,ℤ)` is cyclic of order `n = #G` with
distinguished generator `chi0`, so **any** generator `χ` is `m • chi0` with `m` a
unit mod `n`.  Route: `χ ∈ ⊤ = span {chi0}` gives `χ = m • chi0`; `chi0 ∈ ⊤ =
span {χ}` gives `chi0 = m' • χ`, whence `(m'·m − 1) • chi0 = 0`; since `chi0`
generates the cyclic group of order `n` its `addOrderOf` is `n`, so `n ∣ m'·m − 1`,
i.e. `m` is a unit mod `n`. -/
-- blueprint.tex cyclic:periodicity (Step 1); cyclic:H2Z
theorem exists_unit_smul_chi0 (σ : G) (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
    (hχ : Submodule.span ℤ ({χ} : Set _) = ⊤) :
    ∃ m : ℤ, χ = m • chi0 σ hσ ∧ IsUnit (m : ZMod (Fintype.card G)) := by
  -- Span memberships go through `exists_zsmul_eq_of_span_eq_top`, which returns the group
  -- `zsmul` that `addOrderOf`/`zmultiples` use.
  have hc0 : Submodule.span ℤ ({chi0 σ hσ} : Set _) = ⊤ := span_chi0 σ hσ
  obtain ⟨m, hm⟩ := exists_zsmul_eq_of_span_eq_top hc0 χ
  obtain ⟨m', hm'⟩ := exists_zsmul_eq_of_span_eq_top hχ (chi0 σ hσ)
  refine ⟨m, hm.symm, ?_⟩
  -- `(m'·m − 1) • chi0 = 0`.
  have hzero : (m' * m - 1) • chi0 σ hσ = 0 := by
    have hloop : chi0 σ hσ = (m' * m) • chi0 σ hσ := by rw [mul_zsmul, hm, hm']
    rw [sub_zsmul, one_zsmul, ← hloop, add_neg_cancel]
  -- `chi0` generates the cyclic group of order `n = #G`, so `addOrderOf chi0 = #G`.
  have horder : addOrderOf (chi0 σ hσ) = Fintype.card G := by
    have hz : AddSubgroup.zmultiples (chi0 σ hσ) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      exact (AddSubgroup.mem_zmultiples_iff).2 (exists_zsmul_eq_of_span_eq_top hc0 x)
    obtain ⟨e⟩ := cyclic_H2Z_isCyclic σ hσ
    calc addOrderOf (chi0 σ hσ)
        = Nat.card (AddSubgroup.zmultiples (chi0 σ hσ)) := (Nat.card_zmultiples _).symm
      _ = Nat.card (tateCohomology (𝟙_ (Rep ℤ G)) 2) := by
            rw [hz]; exact Nat.card_congr (AddSubgroup.topEquiv).toEquiv
      _ = Fintype.card G := by
            have hcard : Nat.card (tateCohomology (𝟙_ (Rep ℤ G)) 2)
                = Nat.card (ZMod (Nat.card G)) := Nat.card_congr e.toLinearEquiv.toEquiv
            rw [hcard, Nat.card_zmod, Nat.card_eq_fintype_card]
  -- Hence `#G ∣ m'·m − 1`, so `m` is a unit mod `#G`.
  have hdvd : (Fintype.card G : ℤ) ∣ (m' * m - 1) := by
    rw [← horder]
    exact (addOrderOf_dvd_iff_zsmul_eq_zero).2 hzero
  have hcast : ((m' * m - 1 : ℤ) : ZMod (Fintype.card G)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd
  rw [Int.cast_sub, Int.cast_mul, Int.cast_one, sub_eq_zero] at hcast
  have hmul : (m : ZMod (Fintype.card G)) * (m' : ZMod (Fintype.card G)) = 1 := by
    rw [mul_comm]; exact hcast
  exact ⟨Units.mkOfMulEqOne _ _ hmul, Units.val_mkOfMulEqOne hmul⟩

/-- The morphism `ℤ = 𝟙_ (ModuleCat ℤ) ⟶ Ĥ²(G,ℤ)` picking out the class `χ`
(`1 ↦ χ`), used to phrase "cup with `χ`" as a composite of the Tate cup product
`tateCup`. -/
-- blueprint.tex cyclic:periodicity (Thm.)
-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]`, transparent wrapper
-- (verdict: dashboard/definitions/CFT.Cyclic.<name>.json).
@[implicit_reducible]
noncomputable def chiHom :
    𝟙_ (ModuleCat ℤ) ⟶ tateCohomology (𝟙_ (Rep ℤ G)) 2 :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ χ)

/-- Blueprint `cyclic:periodicity`: **cup with `χ`**, the period-`2` map
`χ ∪ (-) : Ĥⁱ(G,A) ⟶ Ĥⁱ⁺²(G,A)`.  It is built from the Tate cup product
`CFT.Cup.tateCup` at the pairing `𝟙_ ⊗ A ≅ A` (the left unitor `λ_ A`) and
bidegree `(2, i)`, with `χ` inserted via `chiHom`.  The degree bookkeeping
`2 + i = i + 2` is absorbed by `eqToHom`. -/
-- blueprint.tex cyclic:periodicity (Thm.)
-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]`, transparent wrapper
-- (verdict: dashboard/definitions/CFT.Cyclic.<name>.json).
@[implicit_reducible]
noncomputable def cupWithChi (A : Rep ℤ G) (i : ℤ) :
    tateCohomology A i ⟶ tateCohomology A (i + 2) :=
  (λ_ (tateCohomology A i)).inv ≫
    MonoidalCategory.whiskerRight (chiHom χ) (tateCohomology A i) ≫
    tateCup (𝟙_ (Rep ℤ G)) A A (λ_ A).hom 2 i ≫
    eqToHom (by rw [show (2 + i : ℤ) = i + 2 by ring])

/-- ℤ-linearity of `cupWithChi` in the cup class: `cupWithChi (m • χ) A i = m • cupWithChi χ A i`.
Used to reduce isomorphy at `χ` to isomorphy at a generator scaled by a unit. -/
-- blueprint.tex cyclic:periodicity (Thm.)
lemma cupWithChi_zsmul (m : ℤ) (A : Rep ℤ G) (i : ℤ) :
    cupWithChi (m • χ) A i = m • cupWithChi χ A i := by
  have hchi : chiHom (m • χ) = m • chiHom χ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change r • (m • χ) = m • (r • χ)
    rw [smul_comm]
  -- whiskering on the right is additive, so it commutes with `zsmul`
  have hwhisk :
      MonoidalCategory.whiskerRight (m • chiHom χ) (tateCohomology A i)
        = m • MonoidalCategory.whiskerRight (chiHom χ) (tateCohomology A i) := by
    let F : (𝟙_ (ModuleCat ℤ) ⟶ tateCohomology (𝟙_ (Rep ℤ G)) 2) →+
        (𝟙_ (ModuleCat ℤ) ⊗ tateCohomology A i ⟶
          tateCohomology (𝟙_ (Rep ℤ G)) 2 ⊗ tateCohomology A i) :=
      { toFun := fun f => MonoidalCategory.whiskerRight f (tateCohomology A i)
        map_zero' := MonoidalPreadditive.zero_whiskerRight
        map_add' := fun f g => MonoidalPreadditive.add_whiskerRight f g }
    exact F.map_zsmul m (chiHom χ)
  unfold cupWithChi
  rw [hchi, hwhisk]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul]

/-- `ℤ`-span maps commute with post-composition: the hom `1 ↦ f a` is the hom `1 ↦ a`
followed by `f`. -/
private lemma ofHom_toSpanSingleton_comp {M N : ModuleCat ℤ} (f : M ⟶ N) (a : M) :
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ N (f.hom a))
      = ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ M a) ≫ f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  exact (f.hom.map_smul r a).symm

/-- Compatibility of the degree-`eqToHom` isomorphism with an induced map: for
`p = q`, transporting along `p ⤳ q` commutes with `(tateCohomologyFunctor -).map f`.
Proved by `subst`, reducing the `eqToHom`s to identities.  (Placed here so it is in
scope for `cupWithChi_deltaSqClass` and its deferred coherence step.) -/
theorem eqToHom_tateMap_comm {X Y : Rep ℤ G} (f : X ⟶ Y) {p q : ℤ} (hpq : p = q) :
    eqToHom (congrArg (tateCohomology X) hpq) ≫
        (tateCohomologyFunctor q).map f
      = (tateCohomologyFunctor p).map f ≫
        eqToHom (congrArg (tateCohomology Y) hpq) := by
  subst hpq; simp

private theorem tateDelta_eqToHom_comm {S : ShortComplex (Rep ℤ G)} (hS : S.ShortExact)
    {p q : ℤ} (hpq : p = q) :
    eqToHom (congrArg (tateCohomology S.X₃) hpq) ≫ TateCohomology.δ hS q
      = TateCohomology.δ hS p ≫
        eqToHom (congrArg (tateCohomology S.X₁) (show p + 1 = q + 1 by rw [hpq])) := by
  subst hpq; simp

/-- Generic (non-`congrArg`) form of `tateDelta_eqToHom_comm`: the leading `eqToHom`
is an arbitrary degree/object coercion `h`, so the lemma fires on `eqToHom`s that
arose by `eqToHom_trans` merging (whose head is `Eq.trans`, not `congrArg`) and on
object spellings that agree only up to defeq. -/
private theorem eqToHom_comp_tateδ {S : ShortComplex (Rep ℤ G)} (hS : S.ShortExact)
    {p q : ℤ} (hpq : p = q)
    {h : tateCohomology S.X₃ p = tateCohomology S.X₃ q} :
    eqToHom h ≫ TateCohomology.δ hS q
      = TateCohomology.δ hS p ≫
        eqToHom (show tateCohomology S.X₁ (p + 1)
            = tateCohomology S.X₁ (q + 1) by rw [hpq]) := by
  subst hpq; simp

/-- Generic (non-`congrArg`) form of `eqToHom_tateMap_comm`. -/
private theorem eqToHom_comp_tateMap {X Y : Rep ℤ G} (f : X ⟶ Y) {p q : ℤ} (hpq : p = q)
    {h : tateCohomology X p = tateCohomology X q} :
    eqToHom h ≫ (tateCohomologyFunctor q).map f
      = (tateCohomologyFunctor p).map f ≫
        eqToHom (show tateCohomology Y p
            = tateCohomology Y q by rw [hpq]) := by
  subst hpq; simp

/-- `tateCup` along a post-composed pairing `φ ≫ ψ` is `tateCup` along `φ` followed by the
map induced by `ψ`: the functoriality clause `IsTateCup.functorial` with identities on the
two factors (extracted from `cupWithChi_deltaSqClass`, which uses it twice). -/
private lemma tateCup_comp_pairing {X A B C : Rep ℤ G} (φ : X ⊗ A ⟶ B) (ψ : B ⟶ C) (p q : ℤ) :
    tateCup X A C (φ ≫ ψ) p q
      = tateCup X A B φ p q ≫ (tateCohomologyFunctor (p + q)).map ψ := by
  have h := (tateCup_isTateCup (k := ℤ) (G := G)).functorial (𝟙 X) (𝟙 A) ψ φ (φ ≫ ψ)
    (by simp) p q
  rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    MonoidalCategory.id_tensorHom_id, Category.id_comp] at h

/-- The canonical generator `tateOne` of `Ĥ⁰(G,ℤ)` is the fundamental class
`CFT.Cup.tateFundamentalClass` of the monoidal unit (`𝟙_ (Rep ℤ G) = Rep.trivial ℤ G ℤ`):
the two definitions have the same body. -/
private lemma tateOne_eq_tateFundamentalClass :
    tateOne (G := G) = tateFundamentalClass (k := ℤ) (G := G) :=
  rfl

/-- Blueprint `cyclic:periodicity` Step 1 (`cup:delta`, Tate form `cup:tate`
(iii)/(iv)): the iterated connecting map `δ²` on `Ĥⁱ(G,A)` for arbitrary `A`
(`deltaSqCoeff`) is *cup product with the class* `δ²(1) ∈ Ĥ²(𝟙_ (Rep ℤ G))`
(`chi0`).  Proof: apply the first-slot (iii)/second-slot (iv) `δ`-compatibility of
the Tate cup product twice to the tensored four-term sequences
`sesRightTensor`/`sesLeftTensor` with the pairing `ℤ ⊗ A ≅ A` (left unitor
`λ_ A`), reducing `χ₀ ∪ (-)` in bidegree `(2,i)` through the two connecting maps
to the degree-`(0,i)` cup, closed by the degree-`0` identification. -/
-- blueprint.tex cyclic:periodicity (Step 1); cup:tate (iii)/(iv), cup:delta
-- Length (~100 lines; PORT_STANDARD rule 7).  Necessary?  Mostly: it chains two first-slot
-- `δ`-compatibilities (`hL`, `hR`), two pairing-functorialities and the left unitor, and each
-- needs its object/degree spelling restated (`hbridge*`, `hL2`, `hR2`) before the `reassoc`
-- rewrites can fire.  Extracted: `tateCup_comp_pairing` (used twice), `eqToHom_tateMap_comm`,
-- `tateDelta_eqToHom_comm`, `eqToHom_comp_tateδ`, `eqToHom_comp_tateMap`.  Construction
-- problem?  Yes, the remaining length is spelling glue: `deltaSq` is stated on
-- `Rep.trivial ℤ G ℤ` while the cup product lives on `𝟙_ (Rep ℤ G)`, and the tensored
-- sequences' objects (`(S.map (tensorRight A)).Xᵢ`) differ from `Xᵢ ⊗ A` only by defeq, so the
-- `eqToHom` bridges (proved by `rfl`) and the three `erw`s carry that mismatch.  Restating
-- `deltaSq` over `𝟙_` is a statement change, out of scope for the port.  Strategy: direct,
-- not circular (no lemma here is proved from this theorem).
theorem cupWithChi_deltaSqClass (σ : G) (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
    (A : Rep ℤ G) (i : ℤ) :
    cupWithChi (chi0 σ hσ) A i = deltaSqCoeff σ A i hσ := by
  have hchi : chiHom (chi0 σ hσ) = oneHom (k := ℤ) (G := G) ≫ deltaSq σ hσ := by
    rw [oneHom, ← tateOne_eq_tateFundamentalClass]
    exact ofHom_toSpanSingleton_comp (deltaSq σ hσ) tateOne
  have hfun2 : tateCup (𝟙_ (Rep ℤ G)) A A (λ_ A).hom 2 i
      = tateCup (𝟙_ (Rep ℤ G)) A (𝟙_ (Rep ℤ G) ⊗ A) (𝟙 (𝟙_ (Rep ℤ G) ⊗ A)) 2 i
        ≫ (tateCohomologyFunctor (2 + i)).map (λ_ A).hom := by
    have h := tateCup_comp_pairing (𝟙 (𝟙_ (Rep ℤ G) ⊗ A)) (λ_ A).hom 2 i
    rwa [Category.id_comp] at h
  have hfun0 : tateCup (𝟙_ (Rep ℤ G)) A (𝟙_ (Rep ℤ G) ⊗ A) (𝟙 (𝟙_ (Rep ℤ G) ⊗ A)) 0 i
      = tateCup (𝟙_ (Rep ℤ G)) A A (λ_ A).hom 0 i
        ≫ (tateCohomologyFunctor (0 + i)).map (λ_ A).inv := by
    have h := tateCup_comp_pairing (λ_ A).hom (λ_ A).inv 0 i
    rwa [Iso.hom_inv_id] at h
  have hlu : (λ_ (tateCohomology A i)).inv ≫
        MonoidalCategory.whiskerRight (oneHom (k := ℤ) (G := G))
          (tateCohomology A i) ≫
        tateCup (𝟙_ (Rep ℤ G)) A A (λ_ A).hom 0 i
      = eqToHom (congrArg (tateCohomology A) (show i = 0 + i by rw [zero_add])) := by
    have h := tateCup_left_unitor (k := ℤ) (G := G) A i
    rw [← Category.assoc, ← Category.assoc, comp_eqToHom_iff] at h
    simpa using h
  have hL := (tateCup_isTateCup (k := ℤ) (G := G)).delta_left
    (sesLeft_shortExact σ hσ) (sesLeftTensor_shortExact σ A hσ) A
    (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) 1 i
  rw [MonoidalCategory.tensorHom_id] at hL
  have hR := (tateCup_isTateCup (k := ℤ) (G := G)).delta_left
    (sesRight_shortExact (G := G)) (sesRightTensor_shortExact (G := G) A) A
    (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) 0 i
  rw [MonoidalCategory.tensorHom_id] at hR
  -- Restate hL/hR with the common `𝟙_`/`IG` object spelling (defeq) so the two
  -- δ-moves glue syntactically at the shared middle term `IG = kernel ε`.  Two
  -- degree/object `eqToHom` bridges are inserted at the `δ²` junctions so the
  -- `reassoc` rewrites' motives typecheck (the objects agree only up to defeq).
  have hbridge0 : tateCohomology (𝟙_ (Rep ℤ G)) 0
      = tateCohomology ((sesRight (G := G)).X₃) 0 := rfl
  have hbridge : tateCohomology ((sesRight (G := G)).X₁) (0 + 1)
      = tateCohomology ((sesLeft σ).X₃) 1 := rfl
  have hbridgeF : tateCohomology ((sesLeft σ).X₁) (1 + 1)
      = tateCohomology (Rep.trivial ℤ G ℤ) 2 := rfl
  have hbridgeL : tateCohomology ((sesLeft σ).X₃ ⊗ A) (1 + i)
      = tateCohomology (((sesLeft σ).map (tensorRight A)).X₃) (1 + i) := rfl
  have hbridgeR : tateCohomology (𝟙_ (Rep ℤ G) ⊗ A) (0 + i)
      = tateCohomology (((sesRight (G := G)).map (tensorRight A)).X₃) (0 + i) := rfl
  have hbridgeL2 : tateCohomology (((sesLeft σ).map (tensorRight A)).X₁) ((1 + i) + 1)
      = tateCohomology (𝟙_ (Rep ℤ G) ⊗ A) (2 + i) := by
    rw [show (1 + i) + 1 = 2 + i by ring]; rfl
  have hbridgeR2 : tateCohomology (((sesRight (G := G)).map (tensorRight A)).X₁) ((0 + i) + 1)
      = tateCohomology ((sesLeft σ).X₃ ⊗ A) (1 + i) := by
    rw [show (0 + i) + 1 = 1 + i by ring]; rfl
  have deltaSq_eq : deltaSq σ hσ
      = eqToHom hbridge0 ≫ TateCohomology.δ (sesRight_shortExact (G := G)) 0 ≫ eqToHom hbridge ≫
          TateCohomology.δ (sesLeft_shortExact σ hσ) 1 ≫ eqToHom hbridgeF := rfl
  have hL2 : TateCohomology.δ (sesLeft_shortExact σ hσ) 1 ▷ tateCohomology A i ≫
        eqToHom hbridgeF ▷ tateCohomology A i ≫
        tateCup (𝟙_ (Rep ℤ G)) A (𝟙_ (Rep ℤ G) ⊗ A) (𝟙 (𝟙_ (Rep ℤ G) ⊗ A)) 2 i
      = tateCup ((sesLeft σ).X₃) A ((sesLeft σ).X₃ ⊗ A) (𝟙 ((sesLeft σ).X₃ ⊗ A)) 1 i ≫
          eqToHom hbridgeL ≫
          TateCohomology.δ (sesLeftTensor_shortExact σ A hσ) (1 + i) ≫
          eqToHom hbridgeL2 := by
    rw [eqToHom_whiskerRight]; exact hL
  have hR2 : eqToHom hbridge0 ▷ tateCohomology A i ≫
        TateCohomology.δ (sesRight_shortExact (G := G)) 0 ▷ tateCohomology A i ≫
        eqToHom hbridge ▷ tateCohomology A i ≫
        tateCup ((sesLeft σ).X₃) A ((sesLeft σ).X₃ ⊗ A) (𝟙 ((sesLeft σ).X₃ ⊗ A)) 1 i
      = tateCup (𝟙_ (Rep ℤ G)) A (𝟙_ (Rep ℤ G) ⊗ A) (𝟙 (𝟙_ (Rep ℤ G) ⊗ A)) 0 i ≫
          eqToHom hbridgeR ≫
          TateCohomology.δ (sesRightTensor_shortExact (G := G) A) (0 + i) ≫
          eqToHom hbridgeR2 := by
    rw [eqToHom_whiskerRight, eqToHom_whiskerRight]; exact hR
  rw [cupWithChi, hchi, deltaSq_eq]
  simp only [MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]
  rw [hfun2]
  simp only [Category.assoc]
  rw [reassoc_of% hL2, reassoc_of% hR2, hfun0]
  simp only [Category.assoc]
  rw [reassoc_of% hlu]
  rw [reassoc_of% (eqToHom_tateMap_comm (λ_ A).inv (show (i:ℤ) = 0 + i by rw [zero_add]))]
  rw [show eqToHom (congrArg (tateCohomology (𝟙_ (Rep ℤ G) ⊗ A))
          (show (i:ℤ) = 0 + i by rw [zero_add]))
        = eqToHom (congrArg (tateCohomology
          (((sesRight (G := G)).map (tensorRight A)).X₃)) (show (i:ℤ) = 0 + i by rw [zero_add]))
      from rfl,
    show eqToHom hbridgeR
        = 𝟙 (tateCohomology (((sesRight (G := G)).map (tensorRight A)).X₃) (0 + i))
      from rfl,
    show eqToHom hbridgeL
        = 𝟙 (tateCohomology (((sesLeft σ).map (tensorRight A)).X₃) (1 + i))
      from rfl]
  -- `erw`: `rw [Category.id_comp]` fails here (dashboard/tools/sweep_erw.py), the `𝟙` objects
  -- are the `rfl`-bridged spellings above and match the lemma only up to defeq.
  erw [Category.id_comp, Category.id_comp]
  rw [deltaSqCoeff]
  -- Pure `eqToHom`/degree coherence: slide each degree coercion past the two Tate
  -- connecting maps and the two functor images of `λ_ A`.  `erw` (not `rw`/`simp`) is
  -- required because the tensor objects `𝟙_ ⊗ A` / `(sesRight.map _).X₃` etc. agree
  -- only up to the `ℤ`-`Semiring` instance diamond, which `rw`/`simp` matching (at
  -- `instances` transparency) will not see through; `erw` unifies at higher transparency.
  erw [reassoc_of% (tateDelta_eqToHom_comm (sesRightTensor_shortExact (G := G) A)
    (show (i:ℤ) = 0 + i by rw [zero_add]))]
  simp only [eqToHom_trans_assoc]
  erw [reassoc_of% (eqToHom_comp_tateδ (sesLeftTensor_shortExact σ A hσ)
    (show (i + 1:ℤ) = 1 + i by ring))]
  simp only [eqToHom_trans_assoc]
  rw [reassoc_of% (eqToHom_comp_tateMap (λ_ A).hom (show (i + 1 + 1:ℤ) = 2 + i by ring)),
    eqToHom_comp_tateMap (λ_ A).hom (show (i + 1 + 1:ℤ) = i + 2 by ring)]
  simp only [eqToHom_trans]

/-- Blueprint `cyclic:periodicity`: for `G` finite cyclic (generator `σ`) and any
generator `χ ∈ Ĥ²(G,ℤ)`, cup with `χ` is an isomorphism
`χ ∪ (-) : Ĥⁱ(G,A) ≅ Ĥⁱ⁺²(G,A)` for every `A : Rep ℤ G` and every `i ∈ ℤ`. -/
-- blueprint.tex cyclic:periodicity (Thm.)
theorem cyclic_periodicity (σ : G) (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
    (hχ : Submodule.span ℤ ({χ} : Set _) = ⊤) (A : Rep ℤ G) (i : ℤ) :
    IsIso (cupWithChi χ A i) := by
  -- `χ = m • chi0` with `m` a unit mod `#G` (cyclic-5-2-3-2).
  obtain ⟨m, hχeq, hm⟩ := exists_unit_smul_chi0 χ σ hσ hχ
  -- `cupWithChi χ = m • cupWithChi chi0 = m • deltaSqCoeff = (m • 𝟙) ≫ deltaSqCoeff`.
  have hrw : cupWithChi χ A i
      = (m • 𝟙 (tateCohomology A i)) ≫ deltaSqCoeff σ A i hσ := by
    rw [hχeq, cupWithChi_zsmul (chi0 σ hσ) m A i, cupWithChi_deltaSqClass,
      Preadditive.zsmul_comp, Category.id_comp]
  rw [hrw]
  -- both factors are isos (cyclic-5-2-2 and cyclic-5-1-2), so is the composite.
  have := isIso_zsmul_tateCohomology A i m hm
  have := isIso_deltaSqCoeff σ A i hσ
  infer_instance

/-- Iterating the period-`2` isomorphism `cupWithChi` (an iso by
`cyclic_periodicity`) `i` times (in either direction) gives, for every base
degree `j`, an isomorphism `Ĥ^{j+2i}(G,A) ≅ Ĥ^{j}(G,A)`.  Induction on the
integer `i`. -/
-- blueprint.tex cyclic:periodicity (Thm.), Step 4
theorem tateCohomology_periodic_iso (σ : G) (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
    (hχ : Submodule.span ℤ ({χ} : Set _) = ⊤) (A : Rep ℤ G) (j i : ℤ) :
    Nonempty (tateCohomology A (j + 2 * i) ≅
      tateCohomology A j) := by
  induction i using Int.induction_on with
  | zero => exact ⟨eqToIso (by rw [show (j + 2 * (0 : ℤ)) = j from by ring])⟩
  | succ n ih =>
      obtain ⟨e⟩ := ih
      have := cyclic_periodicity χ σ hσ hχ A (j + 2 * (n : ℤ))
      have hd : (j + 2 * ((n : ℤ) + 1)) = (j + 2 * (n : ℤ)) + 2 := by ring
      exact ⟨eqToIso (by rw [hd]) ≪≫
        (asIso (cupWithChi χ A (j + 2 * (n : ℤ)))).symm ≪≫ e⟩
  | pred n ih =>
      obtain ⟨e⟩ := ih
      have := cyclic_periodicity χ σ hσ hχ A (j + 2 * (-(n : ℤ) - 1))
      have hd : (j + 2 * (-(n : ℤ) - 1)) + 2 = j + 2 * (-(n : ℤ)) := by ring
      exact ⟨asIso (cupWithChi χ A (j + 2 * (-(n : ℤ) - 1))) ≪≫
        eqToIso (by rw [hd]) ≪≫ e⟩

/-- Blueprint `cyclic:periodicity`: the even periodic value
`Ĥ^{2i}(G,A) ≅ Aᴳ/N_G A`, realised (via `cyclic_low_degree_H0`) as the cokernel
of the norm `N_G : A_G → Aᴳ`.  (Iterate the period-`2` isomorphism `cupWithChi`
down to degree `0`.) -/
-- blueprint.tex cyclic:periodicity (Thm.)
theorem cyclic_periodicity_even (σ : G) (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
    (hχ : Submodule.span ℤ ({χ} : Set _) = ⊤) (A : Rep ℤ G) (i : ℤ) :
    Nonempty (tateCohomology A (2 * i) ≅
      Limits.cokernel (CFT.Foundations.tateH0Norm A)) := by
  obtain ⟨e⟩ := tateCohomology_periodic_iso χ σ hσ hχ A 0 i
  obtain ⟨f⟩ := cyclic_low_degree_H0 A
  exact ⟨eqToIso (by congr 1; ring) ≪≫ e ≪≫ f⟩

/-- Blueprint `cyclic:periodicity`: the odd periodic value
`Ĥ^{2i-1}(G,A) ≅ ₙA/I_G A`, realised (via `cyclic_low_degree_Hneg1`) as the
kernel of the norm `N_G : A_G → Aᴳ`.  (Iterate the period-`2` isomorphism down to
degree `-1`.) -/
-- blueprint.tex cyclic:periodicity (Thm.)
theorem cyclic_periodicity_odd (σ : G) (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
    (hχ : Submodule.span ℤ ({χ} : Set _) = ⊤) (A : Rep ℤ G) (i : ℤ) :
    Nonempty (tateCohomology A (2 * i - 1) ≅
      Limits.kernel (CFT.Foundations.tateH0Norm A)) := by
  obtain ⟨e⟩ := tateCohomology_periodic_iso χ σ hσ hχ A (-1) i
  obtain ⟨f⟩ := cyclic_low_degree_Hneg1 A
  exact ⟨eqToIso (by congr 1; ring) ≪≫ e ≪≫ f⟩

end Periodicity

section Hexagon

open MonoidalCategory
open CFT.Cup

/-!
### Blueprint `cyclic:hexagon`: the exact hexagon

For `G` finite cyclic, a chosen generator `χ ∈ Ĥ²(G,ℤ)`, and a short exact
sequence `0 → A → B → C → 0` of `G`-modules (`S : ShortComplex (Rep ℤ G)` with
`hS : S.ShortExact`), the six Tate groups `Ĥ⁰(G,{A,B,C})`, `Ĥ⁻¹(G,{A,B,C})`
form a `6`-term cyclic exact sequence.  All arrows are canonical (induced by
`A → B → C` via `tateCohomologyFunctor`, or a Tate connecting map `δ = TateCohomology.δ`)
except the corner `Ĥ⁰(G,C) → Ĥ⁻¹(G,A)`, which is `(χ ∪ (-))⁻¹ ∘ δ`.
-/

variable (χ : tateCohomology (𝟙_ (Rep ℤ G)) 2)
  (σ : G) (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
  (hχ : Submodule.span ℤ ({χ} : Set _) = ⊤)
  {S : ShortComplex (Rep ℤ G)} (hS : S.ShortExact)

/-- The Tate cohomology functors preserve zero morphisms (they are homology
functors composed with the additive `tateComplexFunctor`). -/
instance tateCohomologyFunctor_preservesZero (n : ℤ) :
    (tateCohomologyFunctor (R := ℤ) (G := G) n).PreservesZeroMorphisms := by
  unfold tateCohomologyFunctor
  infer_instance

open MonoidalCategory in
/-- Blueprint `cyclic:hexagon` / `cup:functorial`: **cup with `χ` commutes with the
maps induced by a morphism `f : A ⟶ B`**.  This is the naturality that lets the
periodicity isomorphism `cupWithChi` be folded into the exact hexagon; it is the
functoriality clause `IsTateCup.functorial` of the Tate cup product applied to the
unitor square `(𝟙_ ◁ f) ≫ λ_ = λ_ ≫ f`. -/
-- blueprint.tex cyclic:hexagon (Prop.); cup:tate (i)
theorem cupWithChi_naturality {A B : Rep ℤ G} (f : A ⟶ B) (i : ℤ) :
    cupWithChi χ A i ≫ (tateCohomologyFunctor (i + 2)).map f
      = (tateCohomologyFunctor i).map f ≫ cupWithChi χ B i := by
  have hfun := (tateCup_isTateCup (k := ℤ) (G := G)).functorial
    (𝟙 (𝟙_ (Rep ℤ G))) f f (λ_ A).hom (λ_ B).hom
    (by rw [MonoidalCategory.id_tensorHom]; exact MonoidalCategory.leftUnitor_naturality f) 2 i
  rw [CategoryTheory.Functor.map_id, MonoidalCategory.id_tensorHom] at hfun
  -- hfun : (H²(𝟙_) ◁ (F i).map f) ≫ tateCup B … = tateCup A … ≫ (F (2+i)).map f
  simp only [cupWithChi, Category.assoc]
  rw [eqToHom_tateMap_comm f (show (2 + i : ℤ) = i + 2 by ring), ← reassoc_of% hfun,
    ← Category.assoc (chiHom χ ▷ _), ← MonoidalCategory.whisker_exchange, Category.assoc,
    ← MonoidalCategory.leftUnitor_inv_naturality_assoc]

/-- Cyclic-order map `Ĥ⁰(G,A) → Ĥ⁰(G,B)`, induced by `A → B` (`S.f`). -/
-- blueprint.tex cyclic:hexagon (Prop.)
-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]`, transparent wrapper
-- (verdict: dashboard/definitions/CFT.Cyclic.<name>.json).
@[implicit_reducible]
noncomputable def hexM1 (hS : S.ShortExact) :
    tateCohomology S.X₁ 0 ⟶ tateCohomology S.X₂ 0 :=
  have _ := hS
  (tateCohomologyFunctor 0).map S.f

/-- Cyclic-order map `Ĥ⁰(G,B) → Ĥ⁰(G,C)`, induced by `B → C` (`S.g`). -/
-- blueprint.tex cyclic:hexagon (Prop.)
-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]`, transparent wrapper
-- (verdict: dashboard/definitions/CFT.Cyclic.<name>.json).
@[implicit_reducible]
noncomputable def hexM2 (hS : S.ShortExact) :
    tateCohomology S.X₂ 0 ⟶ tateCohomology S.X₃ 0 :=
  have _ := hS
  (tateCohomologyFunctor 0).map S.g

/-- The corner map `Ĥ⁰(G,C) → Ĥ⁻¹(G,A)` of the hexagon: the composite
`(χ ∪ (-))⁻¹ ∘ δ`, where `δ = TateCohomology.δ hS 0 : Ĥ⁰(G,C) → Ĥ¹(G,A)` and
`χ ∪ (-) : Ĥ⁻¹(G,A) ≅ Ĥ¹(G,A)` is the periodicity isomorphism `cupWithChi`
(invertible by `cyclic_periodicity`).  This is the one non-canonical arrow. -/
-- blueprint.tex cyclic:hexagon (Prop.)
-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]`, transparent wrapper
-- (verdict: dashboard/definitions/CFT.Cyclic.<name>.json).
@[implicit_reducible]
noncomputable def hexCorner :
    tateCohomology S.X₃ 0 ⟶ tateCohomology S.X₁ (-1) :=
  haveI : IsIso (cupWithChi χ S.X₁ (-1)) := cyclic_periodicity χ σ hσ hχ S.X₁ (-1)
  TateCohomology.δ hS 0 ≫ eqToHom (by rw [show (0 + 1 : ℤ) = -1 + 2 by ring]) ≫
    inv (cupWithChi χ S.X₁ (-1))

/-- Cyclic-order map `Ĥ⁻¹(G,A) → Ĥ⁻¹(G,B)`, induced by `A → B` (`S.f`). -/
-- blueprint.tex cyclic:hexagon (Prop.)
-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]`, transparent wrapper
-- (verdict: dashboard/definitions/CFT.Cyclic.<name>.json).
@[implicit_reducible]
noncomputable def hexM4 (hS : S.ShortExact) :
    tateCohomology S.X₁ (-1) ⟶ tateCohomology S.X₂ (-1) :=
  have _ := hS
  (tateCohomologyFunctor (-1)).map S.f

/-- Cyclic-order map `Ĥ⁻¹(G,B) → Ĥ⁻¹(G,C)`, induced by `B → C` (`S.g`). -/
-- blueprint.tex cyclic:hexagon (Prop.)
-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]`, transparent wrapper
-- (verdict: dashboard/definitions/CFT.Cyclic.<name>.json).
@[implicit_reducible]
noncomputable def hexM5 (hS : S.ShortExact) :
    tateCohomology S.X₂ (-1) ⟶ tateCohomology S.X₃ (-1) :=
  have _ := hS
  (tateCohomologyFunctor (-1)).map S.g

/-- Cyclic-order map `Ĥ⁻¹(G,C) → Ĥ⁰(G,A)`, the Tate connecting map
`δ = TateCohomology.δ hS (-1)`. -/
-- blueprint.tex cyclic:hexagon (Prop.)
-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]`, transparent wrapper
-- (verdict: dashboard/definitions/CFT.Cyclic.<name>.json).
@[implicit_reducible]
noncomputable def hexM6 :
    tateCohomology S.X₃ (-1) ⟶ tateCohomology S.X₁ 0 :=
  TateCohomology.δ hS (-1) ≫ eqToHom (by rw [show (-1 + 1 : ℤ) = 0 by ring])

/-- Blueprint `cyclic:hexagon` (composition zero at `Ĥ⁰(G,B)`). -/
-- blueprint.tex cyclic:hexagon (Prop.)
theorem hexM1_comp_hexM2 : hexM1 hS ≫ hexM2 hS = 0 := by
  rw [hexM1, hexM2, ← Functor.map_comp, S.zero, Functor.map_zero]

/-- Blueprint `cyclic:hexagon` (composition zero at `Ĥ⁰(G,C)`). -/
-- blueprint.tex cyclic:hexagon (Prop.)
theorem hexM2_comp_hexCorner : hexM2 hS ≫ hexCorner χ σ hσ hχ hS = 0 := by
  rw [hexM2, hexCorner, ← Category.assoc, TateCohomology.map_δ, zero_comp]

/-- Blueprint `cyclic:hexagon` (composition zero at `Ĥ⁻¹(G,A)`). -/
-- blueprint.tex cyclic:hexagon (Prop.)
theorem hexCorner_comp_hexM4 : hexCorner χ σ hσ hχ hS ≫ hexM4 hS = 0 := by
  have ha : IsIso (cupWithChi χ S.X₁ (-1)) := cyclic_periodicity χ σ hσ hχ S.X₁ (-1)
  have hb : IsIso (cupWithChi χ S.X₂ (-1)) := cyclic_periodicity χ σ hσ hχ S.X₂ (-1)
  have hnat := cupWithChi_naturality χ S.f (-1)
  have hinv : inv (cupWithChi χ S.X₁ (-1)) ≫
        (tateCohomologyFunctor (-1)).map S.f
      = (tateCohomologyFunctor (-1 + 2)).map S.f ≫
        inv (cupWithChi χ S.X₂ (-1)) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, hnat, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  rw [hexCorner, hexM4]
  simp only [Category.assoc, hinv]
  rw [← Category.assoc (eqToHom _), eqToHom_tateMap_comm S.f (show (0 : ℤ) + 1 = -1 + 2 by ring)]
  simp only [← Category.assoc, TateCohomology.δ_map, zero_comp]

/-- Blueprint `cyclic:hexagon` (composition zero at `Ĥ⁻¹(G,B)`). -/
-- blueprint.tex cyclic:hexagon (Prop.)
theorem hexM4_comp_hexM5 : hexM4 hS ≫ hexM5 hS = 0 := by
  rw [hexM4, hexM5, ← Functor.map_comp, S.zero, Functor.map_zero]

/-- Blueprint `cyclic:hexagon` (composition zero at `Ĥ⁻¹(G,C)`). -/
-- blueprint.tex cyclic:hexagon (Prop.)
theorem hexM5_comp_hexM6 : hexM5 hS ≫ hexM6 hS = 0 := by
  rw [hexM5, hexM6, ← Category.assoc, TateCohomology.map_δ, zero_comp]

/-- Blueprint `cyclic:hexagon` (composition zero at `Ĥ⁰(G,A)`). -/
-- blueprint.tex cyclic:hexagon (Prop.)
theorem hexM6_comp_hexM1 : hexM6 hS ≫ hexM1 hS = 0 := by
  rw [hexM6, hexM1, Category.assoc,
    eqToHom_tateMap_comm S.f (show ((-1 : ℤ) + 1) = 0 by ring), ← Category.assoc,
    TateCohomology.δ_map, zero_comp]

/-- Blueprint `cyclic:hexagon`: exactness at `Ĥ⁰(G,A)`. -/
-- blueprint.tex cyclic:hexagon (Prop.)
theorem hexagon_exact_H0_A :
    (ShortComplex.mk _ _ (hexM6_comp_hexM1 hS)).Exact := by
  refine ShortComplex.exact_of_iso (ShortComplex.isoMk (Iso.refl _)
    (eqToIso (show tateCohomology S.X₁ ((-1 : ℤ) + 1)
      = tateCohomology S.X₁ 0 by rw [show ((-1 : ℤ) + 1) = 0 by ring]))
    (eqToIso (show tateCohomology S.X₂ ((-1 : ℤ) + 1)
      = tateCohomology S.X₂ 0 by rw [show ((-1 : ℤ) + 1) = 0 by ring]))
    ?_ ?_)
    (TateCohomology.exact₁ hS (-1))
  · simp [hexM6]
  · simp

/-- Blueprint `cyclic:hexagon`: exactness at `Ĥ⁰(G,B)`. -/
-- blueprint.tex cyclic:hexagon (Prop.)
theorem hexagon_exact_H0_B :
    (ShortComplex.mk _ _ (hexM1_comp_hexM2 hS)).Exact := by
  refine ShortComplex.exact_of_iso (ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_)
    ((TateCohomology.map_tateComplexFunctor_shortExact hS).homology_exact₂ (i := 0))
  · simp [hexM1]
  · simp [hexM2]

/-- Blueprint `cyclic:hexagon`: exactness at `Ĥ⁰(G,C)`. -/
-- blueprint.tex cyclic:hexagon (Prop.)
theorem hexagon_exact_H0_C :
    (ShortComplex.mk _ _ (hexM2_comp_hexCorner χ σ hσ hχ hS)).Exact := by
  have : IsIso (cupWithChi χ S.X₁ (-1)) := cyclic_periodicity χ σ hσ hχ S.X₁ (-1)
  refine ShortComplex.exact_of_iso ?_ (TateCohomology.exact₃ hS 0)
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    ((eqToIso (show tateCohomology S.X₁ ((0 : ℤ) + 1)
        = tateCohomology S.X₁ (-1 + 2) by rw [show ((0 : ℤ) + 1) = -1 + 2 by ring])
      ≪≫ (asIso (cupWithChi χ S.X₁ (-1))).symm :
        tateCohomology S.X₁ ((0 : ℤ) + 1)
          ≅ tateCohomology S.X₁ (-1)) ) ?_ ?_
  · simp [hexM2]
  · simp [hexCorner, asIso]

/-- Blueprint `cyclic:hexagon`: exactness at `Ĥ⁻¹(G,A)`. -/
-- blueprint.tex cyclic:hexagon (Prop.)
theorem hexagon_exact_Hneg1_A :
    (ShortComplex.mk _ _ (hexCorner_comp_hexM4 χ σ hσ hχ hS)).Exact := by
  have ha : IsIso (cupWithChi χ S.X₁ (-1)) := cyclic_periodicity χ σ hσ hχ S.X₁ (-1)
  have hb : IsIso (cupWithChi χ S.X₂ (-1)) := cyclic_periodicity χ σ hσ hχ S.X₂ (-1)
  have hnat := cupWithChi_naturality χ S.f (-1)
  have hinv : inv (cupWithChi χ S.X₁ (-1)) ≫
        (tateCohomologyFunctor (-1)).map S.f
      = (tateCohomologyFunctor (-1 + 2)).map S.f ≫
        inv (cupWithChi χ S.X₂ (-1)) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, hnat, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  refine ShortComplex.exact_of_iso ?_ (TateCohomology.exact₁ hS 0)
  refine ShortComplex.isoMk (Iso.refl _)
    ((eqToIso (show tateCohomology S.X₁ ((0 : ℤ) + 1)
        = tateCohomology S.X₁ (-1 + 2) by rw [show ((0 : ℤ) + 1) = -1 + 2 by ring])
      ≪≫ (asIso (cupWithChi χ S.X₁ (-1))).symm :
        tateCohomology S.X₁ ((0 : ℤ) + 1)
          ≅ tateCohomology S.X₁ (-1)))
    ((eqToIso (show tateCohomology S.X₂ ((0 : ℤ) + 1)
        = tateCohomology S.X₂ (-1 + 2) by rw [show ((0 : ℤ) + 1) = -1 + 2 by ring])
      ≪≫ (asIso (cupWithChi χ S.X₂ (-1))).symm :
        tateCohomology S.X₂ ((0 : ℤ) + 1)
          ≅ tateCohomology S.X₂ (-1))) ?_ ?_
  · simp [hexCorner, asIso]
  · simp only [hexM4, eqToIso.hom, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc]
    rw [hinv, ← Category.assoc (eqToHom _),
      eqToHom_tateMap_comm S.f (show (0 : ℤ) + 1 = -1 + 2 by ring), Category.assoc]

/-- Blueprint `cyclic:hexagon`: exactness at `Ĥ⁻¹(G,B)`. -/
-- blueprint.tex cyclic:hexagon (Prop.)
theorem hexagon_exact_Hneg1_B :
    (ShortComplex.mk _ _ (hexM4_comp_hexM5 hS)).Exact := by
  refine ShortComplex.exact_of_iso (ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_)
    ((TateCohomology.map_tateComplexFunctor_shortExact hS).homology_exact₂ (i := -1))
  · simp [hexM4]
  · simp [hexM5]

/-- Blueprint `cyclic:hexagon`: exactness at `Ĥ⁻¹(G,C)`. -/
-- blueprint.tex cyclic:hexagon (Prop.)
theorem hexagon_exact_Hneg1_C :
    (ShortComplex.mk _ _ (hexM5_comp_hexM6 hS)).Exact := by
  refine ShortComplex.exact_of_iso (ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (eqToIso (show tateCohomology S.X₁ ((-1 : ℤ) + 1)
      = tateCohomology S.X₁ 0 by rw [show ((-1 : ℤ) + 1) = 0 by ring]))
    ?_ ?_)
    (TateCohomology.exact₃ hS (-1))
  · simp [hexM5]
  · simp [hexM6]

end Hexagon

end CFT.Cyclic
