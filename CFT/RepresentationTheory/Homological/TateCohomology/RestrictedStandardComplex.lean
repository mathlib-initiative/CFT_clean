/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual: see gate p15-finite-refactor-1-2-gate (2026-07-25).
module

public import Mathlib.RepresentationTheory.Homological.Resolution
public import Mathlib.RepresentationTheory.Rep.Res

/-!
# Foundations: the restricted standard resolution `Res^G_H X_.(G)`

This module isolates the *object* `restrictedStandardComplex` — the positive part
`X_n = Z[G^{n+1}]` of the complete standard resolution restricted along
`Z[H] -> Z[G]` — together with the degreewise finitely generated `Z[H]`-freeness
of its terms.  It is factored out of `CFT/Foundations/TateChangeOfGroup.lean` so
that the `CompleteResolution` instances (`CompleteResolutionInstancesRestricted`)
and the Tate/complete-standard chain bridges can depend on it *without* forming
an import cycle with `TateChangeOfGroup` (which in turn consumes those bridges to
fill `tateCohomologyCoindIso`).

-- blueprint.tex foundations:restr-complete (Lemma 1.19)
-/

@[expose] public section

open CategoryTheory

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-- The **restricted standard resolution** `Res^G_H X_.(G)` -- the positive part
`X_n = Z[G^{n+1}]` of the complete standard resolution
(`foundations:tate-def`, Mathlib `Rep.standardComplex`) viewed over `Z[H]` by
restriction of scalars along `Z[H] -> Z[G]` (functorially, `Rep.resFunctor
H.subtype`, which is additive so acts on chain complexes).  This is the object
whose completeness (Lemma 1.19) is established here. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
-- PORT (PORT_STANDARD.md rule 3 / §5): transparent wrapper — the image of Mathlib's
-- `Rep.standardComplex k G` under the functor composite
-- `(Rep.resFunctor H.subtype).mapHomologicalComplex _`.
-- Verdict: dashboard/definitions/TateCohomology.restrictedStandardComplex.json.
@[implicit_reducible]
noncomputable def restrictedStandardComplex (H : Subgroup G) :
    ChainComplex (Rep k H) ℕ :=
  ((Rep.resFunctor H.subtype).mapHomologicalComplex _).obj (Rep.standardComplex k G)

/-- **Ingredient 1 -- degreewise finitely generated `Z[H]`-free.**  Each term
`X_n = Z[G^{n+1}]` of `Res^G_H X_.(G)` is finitely generated free over `Z[H]`,
because `G^{n+1}` is a free `H`-set (with basis a set of `H`-orbit
representatives) and `G` is finite.  Freeness is expressed through the
`MonoidAlgebra k H`-module `Representation.asModule` underlying the
representation `X_n` restricted to `H`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) -- free Gamma-set gives free module
theorem ofMulAction_asModule_free_finite {Γ Y : Type u} [Group Γ] [MulAction Γ Y]
    [Finite Y] (hfree : ∀ (g : Γ) (y : Y), g • y = y → g = 1) :
    Module.Free (MonoidAlgebra k Γ) (Representation.ofMulAction k Γ Y).asModule ∧
      Module.Finite (MonoidAlgebra k Γ) (Representation.ofMulAction k Γ Y).asModule := by
  classical
  -- `Ω` is the set of `Γ`-orbits on `Y`.
  let Ω := MulAction.orbitRel.Quotient Γ Y
  have : Finite Ω :=
    Finite.of_surjective _ (Quotient.mk''_surjective (s₁ := MulAction.orbitRel Γ Y))
  have : Fintype Ω := Fintype.ofFinite Ω
  -- The equivariant bijection `Ω × Γ ≃ Y`, `(ω, g) ↦ g • ω.out`, coming from the
  -- fact that a free `Γ`-set is `Γ`-isomorphic to `Ω × Γ` (translation on `Γ`).
  let f : Ω × Γ → Y := fun p => p.2 • (p.1 : Ω).out
  have hmksmul : ∀ (g : Γ) (y : Y), (Quotient.mk'' (g • y) : Ω) = Quotient.mk'' y :=
    fun g y => Quotient.sound' (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit y g))
  have horbit : ∀ p : Ω × Γ, (Quotient.mk'' (f p) : Ω) = p.1 := by
    rintro ⟨ω, g⟩
    simp only [f]
    rw [hmksmul g ω.out, Quotient.out_eq']
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨ω, g⟩ ⟨ω', g'⟩ h
      have hω : ω = ω' := by
        have e1 := horbit (ω, g)
        have e2 := horbit (ω', g')
        rw [h] at e1
        rw [e2] at e1
        exact e1.symm
      subst hω
      have heq : g • (ω : Ω).out = g' • (ω : Ω).out := h
      have h1 : (g'⁻¹ * g) • (ω : Ω).out = (ω : Ω).out := by
        rw [mul_smul, heq, ← mul_smul, inv_mul_cancel, one_smul]
      have h2 := hfree _ _ h1
      exact Prod.ext rfl (inv_mul_eq_one.mp h2).symm
    · intro y
      have hrel : MulAction.orbitRel Γ Y (Quotient.mk'' y : Ω).out y := by
        have : (Quotient.mk'' (Quotient.mk'' y : Ω).out : Ω) = Quotient.mk'' y := by
          rw [Quotient.out_eq']
        exact Quotient.eq''.mp this
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hrel
      obtain ⟨h, hh⟩ := hrel
      refine ⟨(Quotient.mk'' y, h⁻¹), ?_⟩
      change h⁻¹ • (Quotient.mk'' y : Ω).out = y
      rw [← hh, ← mul_smul, inv_mul_cancel, one_smul]
  let e : Ω × Γ ≃ Y := Equiv.ofBijective f hbij
  -- Underlying `k`-linear equivalence `(Ω →₀ Γ →₀ k) ≃ₗ[k] (Y →₀ k)`.
  let E₀ : (Ω →₀ MonoidAlgebra k Γ) ≃ₗ[k] MonoidAlgebra k Y :=
    (Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv k)).trans
      (((Finsupp.curryLinearEquiv k).symm.trans (Finsupp.domLCongr e)).trans
        (MonoidAlgebra.coeffLinearEquiv k).symm)
  have hcurry : ∀ (ω : Ω) (h : Γ) (r : k),
      (Finsupp.curryLinearEquiv k).symm (Finsupp.single ω (Finsupp.single h r))
        = Finsupp.single (ω, h) r := by
    intro ω h r
    apply (Finsupp.curryLinearEquiv k).injective
    rw [LinearEquiv.apply_symm_apply]
    simp [Finsupp.curryLinearEquiv, Finsupp.curry_single]
  have key : ∀ (ω : Ω) (h : Γ) (r : k),
      E₀ (Finsupp.single ω (MonoidAlgebra.single h r))
        = MonoidAlgebra.single (h • (ω : Ω).out) r := by
    intro ω h r
    have he : e (ω, h) = h • (ω : Ω).out := rfl
    apply (MonoidAlgebra.coeffLinearEquiv k).injective
    simp only [E₀, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      Finsupp.mapRange.linearEquiv_apply,
      Finsupp.mapRange_single, MonoidAlgebra.coeffLinearEquiv_apply,
      MonoidAlgebra.coeff_single, hcurry, Finsupp.domLCongr_single, he]
  -- The equivariance of `E₀`, hence a representation isomorphism `free k Γ Ω ≅ ofMulAction`.
  let φ : (Representation.free k Γ Ω).Equiv (Representation.ofMulAction k Γ Y) :=
    Representation.Equiv.mk E₀ <| by
      intro g
      refine Finsupp.lhom_ext' fun ω => MonoidAlgebra.lhom_ext' fun h => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_toLinearMap,
        MonoidAlgebra.lsingle_apply, Representation.free_single_single, key,
        Representation.ofMulAction_single, mul_smul]
  let iso : Rep.of (Representation.free k Γ Ω) ≅ Rep.of (Representation.ofMulAction k Γ Y) :=
    Rep.mkIso φ
  let LE : (Representation.free k Γ Ω).asModule ≃ₗ[MonoidAlgebra k Γ]
      (Representation.ofMulAction k Γ Y).asModule :=
    (Rep.toModuleMonoidAlgebra.mapIso iso).toLinearEquiv
  have : Module.Free (MonoidAlgebra k Γ) (Representation.free k Γ Ω).asModule :=
    Representation.free_asModule_free k Γ Ω
  have : Module.Finite (MonoidAlgebra k Γ) (Representation.free k Γ Ω).asModule :=
    Module.Finite.of_basis (Representation.freeAsModuleBasis k Γ Ω)
  exact ⟨Module.Free.of_equiv LE, Module.Finite.equiv LE⟩

-- blueprint.tex foundations:restr-complete (Lemma 1.19) -- free-H-set implies Z[H]-free
theorem restrictedStandardComplex_free (H : Subgroup G) (n : ℕ) :
    Module.Free (MonoidAlgebra k ↥H)
        (((restrictedStandardComplex (k := k) H).X n).ρ.asModule) ∧
      Module.Finite (MonoidAlgebra k ↥H)
        (((restrictedStandardComplex (k := k) H).X n).ρ.asModule) := by
  have hfree : ∀ (g : ↥H) (y : Fin (n + 1) → G), g • y = y → g = 1 := by
    intro g y hy
    have h0 : (g : G) * y 0 = y 0 := congrFun hy 0
    have : (g : G) = 1 :=
      mul_right_cancel (b := y 0) (h0.trans (one_mul (y 0)).symm)
    exact Subtype.ext this
  exact ofMulAction_asModule_free_finite (k := k)
    (Γ := ↥H) (Y := Fin (n + 1) → G) hfree

end TateCohomology
