/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryaginNat

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateNonposResidualNTRecon

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationCupProjectionNakayama


/-!
# Change-of-group inflation + forward-morphism Nakayama–Tate Pontryagin naturality

This module supplies the **route-2 change-of-group core primitive** requested by
task `class-formations-8-1-1-1-2-1-3-1-2-1-1-1-3-4-2-1-1`: a finite Nakayama–Tate
Pontryagin duality naturality connecting the class-module duality at `C` over `Γ`
and at the native class module `D` over `Γ'`, routed through the composite
Hom-side transition

  `inf : Ĥⁱ(Γ, Hom(A,C)) ⟶ Ĥⁱ(Γ', Hom(res A, res C))`  (`finiteHeartHomInflationMul`)
  `φ_* : Ĥⁱ(Γ', Hom(res A, res C)) ⟶ Ĥⁱ(Γ', Hom(res A, D))`  (`classModuleTateHomMapMor φ`)

for an **honest forward morphism** `φ : Rep.res π C ⟶ D` over `Γ'`.

**Why this file exists (the false-hypothesis refutation).**  The existing inflation
naturality `nakayamaTatePontryaginEquiv_inflation_naturality`
(`FiniteNakayamaTatePontryaginNat.lean`) and the fixed-group morphism primitive
`nakayamaTatePontryaginEquiv_classModuleMor_naturality`
(`NakayamaTateNonposResidualNTRecon.lean`) BOTH require the middle module
`Rep.res π C` to be a class module (`IsClassModule (Rep.res π C)`).  For a genuine
non-`U`-fixed formation module this is FALSE: `ker π` acts trivially on `res π C`,
so `Ĥ¹(ker π, (res π C)^{...}) = Hom(ker π, C^U) ≠ 0` in general (see the task
`notes:`).  Neither existing primitive can therefore be applied with `res π C` in
the middle.

**The route taken here.**  The whole-group invariant `invTop` is applied ONLY at
the genuine class modules `C` (over `Γ`) and `D` (over `Γ'`) — NEVER at `res π C`.
The genuinely-new invariant-map primitive `invTop_infMor_eq` computes
`zmodQZ_{Γ'} ∘ invTop_D ∘ (φ_* ∘ inf)` directly by cyclicity, absorbing the
morphism multiplicity into the inflation multiplicity `#ker π`: the fundamental-
class compatibility hypothesis `hgamma` carries the COMBINED factor
`(φ_* ∘ inf)(γ_C) = #ker π • γ_D`, and — exactly as in `invTop_inf_eq` — the
`#ker π` cancels against the `zmodQZ` normalisation change `#Γ' = #Γ · #ker π`, so
the final duality naturality is **on the nose** (no residual multiplicity), unlike
the fixed-group morphism primitive which is genuinely up-to-`n`.

Source anchors: `blueprint.tex cf:nakayama-tate-profinite`, `cf:inv-map` (ii),
`foundations:inf-res` (Prop. 1.29), `tn:nakayama-tate` (dual form),
`tn:cup-delta-gamma` (inv).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology
open TateCohomology TateCohomology ClassFieldTheory ContinuousCohomology

namespace ClassFieldTheory

-- Finite refactor (FACT-1): route every `Fintype` requirement through the single
-- canonical `Fintype.ofFinite` term so raw Tate references stay defeq to the
-- migrated upstream `[Finite G]` objects.
-- A named private local instance replaces port-source's file-level
-- `attribute [local instance] Fintype.ofFinite` (PORT_STANDARD rule 1).
noncomputable local instance instFintypeOfFiniteInflFwdMorNTNat (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

universe u

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]
  [DecidableEq Γ'] [DecidableEq Γ]

variable (C : Rep ℤ Γ) (c : cocycles₂ C)

/-! ## The combined invariant-map primitive (inflation ∘ forward morphism) -/

/-- **Invariant-map compatibility of the inflation-then-forward-morphism composite**
(route-2 core, `cf:inv-map` (ii) / `foundations:inf-res`).  For a surjection
`π : Γ' ↠ Γ`, a class module `C` on `Γ` (cocycle `c`) and a class module `D` on
`Γ'` (cocycle `cD`) connected by a `Γ'`-morphism `φ : Rep.res π C ⟶ D`, the
composite degree-`2` map `φ_* ∘ inf : Ĥ²(Γ, C) → Ĥ²(Γ', D)` intertwines the two
whole-group invariant maps `invTop`, read as `ℚ/ℤ`-valued invariants via `zmodQZ`:

  `zmodQZ_{Γ'}(invTop_D((φ_* ∘ inf) x)) = zmodQZ_{Γ}(invTop_C x)`.

Crucially `invTop` is applied ONLY at the genuine class modules `C` and `D` — never
at the non-class middle `res π C`.  The compatibility hypothesis `hgamma` carries
the COMBINED fundamental-class relation `(φ_* ∘ inf)(γ_C) = #ker π • γ_D`; the
`#ker π` cancels against `#Γ' = #Γ · #ker π` exactly as in `invTop_inf_eq`. -/
-- blueprint.tex cf:inv-map (ii) / foundations:inf-res — inflation+forward-morphism inv compat
theorem invTop_infMor_eq (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (D : Rep ℤ Γ') (cD : cocycles₂ D)
    (hD : IsClassModule D)
    (hδ : IsFundamentalClass D (tateClassOfCocycle D cD))
    (φ : Rep.res π C ⟶ D)
    (hgamma : ((tateCohomologyFunctor (R := ℤ) (G := Γ') 2).map φ).hom
        ((tateSurjInflation π C 2 (le_refl 2)).hom (tateClassOfCocycle C c))
        = (Nat.card ↥π.ker) • tateClassOfCocycle D cD)
    (x : ↥(tateCohomology C 2)) :
    zmodQZ (G := Γ')
        (invTop D cD hD hδ
          (((tateCohomologyFunctor (R := ℤ) (G := Γ') 2).map φ).hom
            ((tateSurjInflation π C 2 (le_refl 2)).hom x)))
      = zmodQZ (G := Γ) (invTop C c hC hγ x) := by
  classical
  -- Cyclicity: `x = m • γ_C` since `γ_C` generates `Ĥ²(Γ,C)` (`hγ`).
  have hx : x ∈ AddSubgroup.zmultiples (tateClassOfCocycle C c) := by
    rw [(isFundamentalClass_iff C _).mp hγ]; exact AddSubgroup.mem_top x
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
  rw [← hm]
  rw [map_zsmul (tateSurjInflation π C 2 (le_refl 2)).hom,
    map_zsmul ((tateCohomologyFunctor (R := ℤ) (G := Γ') 2).map φ).hom, hgamma,
    map_zsmul (invTop D cD hD hδ), map_nsmul (invTop D cD hD hδ),
    invTop_tateClass D cD hD hδ,
    map_zsmul (invTop C c hC hγ), invTop_tateClass C c hC hγ]
  -- Both invariants are now integer/nat multiples of `1`; rewrite as integer casts.
  have eL : (m • ((Nat.card ↥π.ker) • (1 : ZMod (Nat.card Γ'))))
      = (((m * (Nat.card ↥π.ker : ℤ)) : ℤ) : ZMod (Nat.card Γ')) := by
    rw [zsmul_eq_mul, nsmul_eq_mul]; push_cast; ring
  have eR : (m • (1 : ZMod (Nat.card Γ))) = ((m : ℤ) : ZMod (Nat.card Γ)) := by
    rw [zsmul_eq_mul, mul_one]
  rw [eL, eR, zmodQZ_intCast, zmodQZ_intCast]
  -- Reduce to `(m·#ker)/#Γ' = m/#Γ`, using `#Γ' = #Γ · #ker`.
  congr 1
  have hker : (Nat.card ↥π.ker : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := ↥π.ker)).ne'
  have hΓ : (Nat.card Γ : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Γ)).ne'
  have hcard : (Nat.card Γ' : ℚ) = (Nat.card Γ : ℚ) * (Nat.card ↥π.ker : ℚ) := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
    rw [Nat.card_congr (kerQuotEquiv π hπ).toEquiv] at h
    exact_mod_cast h
  rw [hcard]
  push_cast
  field_simp

/-! ## Private `eqToHom` glue helpers -/

/-- **`eqToHom`/degree-transport naturality of `(tateCohomologyFunctor -).map`.**
Local copy of the (private) `tateFunctor_map_comm_eqToHom` of
`NakayamaTateNonposResidualNTRecon.lean`, stated over an arbitrary finite group so
that it applies to the target group `Γ'` here. Immediate by `subst`. -/
private lemma tateFunctor_map_comm_eqToHom'
    {G : Type} [Group G] [Finite G]
    {C₁ C₂ : Rep ℤ G} (f : C₁ ⟶ C₂) {d e : ℤ} (hde : d = e)
    (w : ↥(tateCohomology C₁ d)) :
    (eqToHom (show tateCohomology C₂ d = tateCohomology C₂ e
          by rw [hde])).hom
        (((tateCohomologyFunctor (R := ℤ) (G := G) d).map f).hom w)
      = ((tateCohomologyFunctor (R := ℤ) (G := G) e).map f).hom
          ((eqToHom (show tateCohomology C₁ d = tateCohomology C₁ e
            by rw [hde])).hom w) := by
  subst hde
  simp

/-- **Cancellation of a pair of inverse `eqToHom` casts on Tate cohomology.**
Glue used to collapse the composite of the outer degree cast introduced by
`tateFunctor_map_comm_eqToHom'` against the leading cast of
`nakayamaPairing_inf_eq`. -/
private lemma eqToHom_hom_cancel {X Y : ModuleCat ℤ} (h1 : X = Y) (h2 : Y = X)
    (z : Y) : (eqToHom h1).hom ((eqToHom h2).hom z) = z := by
  subst h1; simp

/-! ## The `zmodQZ`/cup content of the change-of-group naturality (reduction) -/

/-- **`zmodQZ`/cup-pairing content of the inflation+forward-morphism naturality**
(route-2 core, strictly-smaller obligation isolated by the machine-checked
reduction of `nakayamaTateDualIso_infMor_naturality`).  After the character-value
unfolding `nakayamaTateDualIso_toAddEquiv_apply` on both sides and stripping the
injective `qModAddCircleEquiv` bookkeeping, the naturality square reduces to this
pure statement about the Nakayama cup pairing and the invariant maps `invTop` at
the genuine class modules `C` and `D` (never at `res π C`), read via `zmodQZ`.

The remaining content is exactly the composition of:
* the morphism cup-pairing naturality `nakayamaPairing_classModuleMor_eq` (for
  `φ` over `Γ'`, no multiplicity);
* the inflation cup-pairing projection `nakayamaPairing_inf_eq` (moving `inf`
  outside the pairing against the A-side deflation);
* the combined invariant-map primitive `invTop_infMor_eq` (the `#ker`-cancelling
  step, proved in this file).

The isolated obligation is the `eqToHom`/degree-bookkeeping glue that threads these
three lemmas together; all Pontryagin-dual and `CharacterModule` bookkeeping is
already discharged by the glue lemmas below.  Proof deferred to
`class-formations-8-1-1-1-2-1-3-1-2-1-1-1-3-4-2-1-1-1`. -/
-- blueprint.tex cf:nakayama-tate-profinite + cf:inv-map (ii) — change-of-group cup/invTop content
theorem nakayamaTateDualIso_infMor_zmodQZ_content (π : Γ' →* Γ)
    (hπ : Function.Surjective π)
    (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (D : Rep ℤ Γ') (cD : cocycles₂ D)
    (hD : IsClassModule D)
    (hδ : IsFundamentalClass D (tateClassOfCocycle D cD))
    (φ : Rep.res π C ⟶ D)
    (hgamma : ((tateCohomologyFunctor (R := ℤ) (G := Γ') 2).map φ).hom
        ((tateSurjInflation π C 2 (le_refl 2)).hom (tateClassOfCocycle C c))
        = (Nat.card ↥π.ker) • tateClassOfCocycle D cD)
    (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A]
    (i : ℤ) (hi : 2 ≤ i)
    (x : Multiplicative ↥(tateCohomology ((Rep.ihom A).obj C) i))
    (y : ↥(tateCohomology (Rep.res π A) (2 - i))) :
    zmodQZ (G := Γ') (invTop D cD hD hδ
        ((eqToHom (show tateCohomology D (i + (2 - i)) =
            tateCohomology D 2 from by norm_num)).hom
          ((nakayamaPairing D (Rep.res π A) i).hom
            ((classModuleTateHomMapMor φ (Rep.res π A) i).hom
                (Multiplicative.toAdd (finiteHeartHomInflationMul C π A i hi x)) ⊗ₜ[ℤ] y))))
      = zmodQZ (G := Γ) (invTop C c hC hγ
        ((eqToHom (show tateCohomology C (i + (2 - i)) =
            tateCohomology C 2 from by norm_num)).hom
          ((nakayamaPairing C A i).hom
            (Multiplicative.toAdd x ⊗ₜ[ℤ]
              (finiteHeartADeflation π hπ A i hi).hom.toAddMonoidHom y)))) := by
  classical
  -- The genuine `C`-side class value `w_C = eqToHom(pairing_C(x ⊗ deflation y)) ∈ Ĥ²(Γ,C)`.
  -- Step (1)+(2): rewrite the LHS `invTop D` argument into the composite
  -- `(φ_* ∘ inf_C)(w_C)`, applied to the genuine class value `w_C`.
  have key :
      (eqToHom (show tateCohomology D (i + (2 - i)) =
            tateCohomology D 2 from by norm_num)).hom
          ((nakayamaPairing D (Rep.res π A) i).hom
            ((classModuleTateHomMapMor φ (Rep.res π A) i).hom
                (Multiplicative.toAdd (finiteHeartHomInflationMul C π A i hi x)) ⊗ₜ[ℤ] y))
        = ((tateCohomologyFunctor (R := ℤ) (G := Γ') 2).map φ).hom
            ((tateSurjInflation π C 2 (le_refl 2)).hom
              ((eqToHom (show tateCohomology C (i + (2 - i)) =
                  tateCohomology C 2 from by norm_num)).hom
                ((nakayamaPairing C A i).hom
                  (Multiplicative.toAdd x ⊗ₜ[ℤ]
                    (finiteHeartADeflation π hπ A i hi).hom.toAddMonoidHom y)))) := by
    -- (1) move `φ_*` outside `pairing_D`, then commute the outer `eqToHom` past `(tate φ)`.
    rw [nakayamaPairing_classModuleMor_eq φ (Rep.res π A) i
      (Multiplicative.toAdd (finiteHeartHomInflationMul C π A i hi x)) y]
    rw [tateFunctor_map_comm_eqToHom' φ (show i + (2 - i) = 2 by ring)
      ((nakayamaPairing (Rep.res π C) (Rep.res π A) i).hom
        (Multiplicative.toAdd (finiteHeartHomInflationMul C π A i hi x) ⊗ₜ[ℤ] y))]
    congr 1
    -- (2) inflation cup projection, then cancel the pair of inverse degree casts.
    rw [nakayamaPairing_inf_eq C π hπ A i hi x y]
    exact eqToHom_hom_cancel _ _ _
  rw [key]
  -- Step (3): the combined invariant-map primitive (the `#ker`-cancelling step).
  exact invTop_infMor_eq C c π hπ hC hγ D cD hD hδ φ hgamma
    ((eqToHom (show tateCohomology C (i + (2 - i)) =
        tateCohomology C 2 from by norm_num)).hom
      ((nakayamaPairing C A i).hom
        (Multiplicative.toAdd x ⊗ₜ[ℤ]
          (finiteHeartADeflation π hπ A i hi).hom.toAddMonoidHom y)))

/-! ## The `CharacterModule`- and Pontryagin-level deliverables (glue) -/

-- `respectTransparency.types`: `nakayamaTateDualIso`'s `CharacterModule` carrier seam
-- (`rw [AddMonoidHom.comp_apply]` finds no occurrence without it).
set_option backward.isDefEq.respectTransparency.types false in
/-- **`CharacterModule`-level inflation+forward-morphism naturality of
`nakayamaTateDualIso`** (route-2 core, mathematical content stripped of Pontryagin
bookkeeping).  The `CharacterModule`-form duality iso for `(D, cD)` precomposed with
the Hom-side composite transition `φ_* ∘ inf` equals the one for `(C, c)`
precomposed with the A-side deflation — ON THE NOSE (the `#ker` multiplicity of
`invTop_infMor_eq` has already cancelled).  Proven as glue: the character-value
lemma `nakayamaTateDualIso_toAddEquiv_apply` on both sides reduces to the content
lemma `nakayamaTateDualIso_infMor_zmodQZ_content`. -/
-- blueprint.tex cf:nakayama-tate-profinite (dual form) — change-of-group content lemma
theorem nakayamaTateDualIso_infMor_naturality (π : Γ' →* Γ)
    (hπ : Function.Surjective π)
    (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (D : Rep ℤ Γ') (cD : cocycles₂ D)
    (hD : IsClassModule D)
    (hδ : IsFundamentalClass D (tateClassOfCocycle D cD))
    (φ : Rep.res π C ⟶ D)
    (hgamma : ((tateCohomologyFunctor (R := ℤ) (G := Γ') 2).map φ).hom
        ((tateSurjInflation π C 2 (le_refl 2)).hom (tateClassOfCocycle C c))
        = (Nat.card ↥π.ker) • tateClassOfCocycle D cD)
    (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A]
    (i : ℤ) (hi : 2 ≤ i)
    (x : Multiplicative ↥(tateCohomology ((Rep.ihom A).obj C) i)) :
    (nakayamaTateDualIso D cD hD hδ (Rep.res π A) i).toLinearEquiv.toAddEquiv
        ((classModuleTateHomMapMor φ (Rep.res π A) i).hom
          (Multiplicative.toAdd (finiteHeartHomInflationMul C π A i hi x)))
      = ((nakayamaTateDualIso C c hC hγ A i).toLinearEquiv.toAddEquiv
          (Multiplicative.toAdd x)).comp
          (finiteHeartADeflation π hπ A i hi).hom.toAddMonoidHom := by
  classical
  refine AddMonoidHom.ext fun y => ?_
  rw [AddMonoidHom.comp_apply]
  have hL := nakayamaTateDualIso_toAddEquiv_apply D cD hD hδ (Rep.res π A) i
    ((classModuleTateHomMapMor φ (Rep.res π A) i).hom
      (Multiplicative.toAdd (finiteHeartHomInflationMul C π A i hi x))) y
  have hR := nakayamaTateDualIso_toAddEquiv_apply C c hC hγ A i (Multiplicative.toAdd x)
    ((finiteHeartADeflation π hπ A i hi).hom.toAddMonoidHom y)
  exact hL.trans ((congrArg qModAddCircleEquiv
    (nakayamaTateDualIso_infMor_zmodQZ_content C c π hπ hC hγ D cD hD hδ φ hgamma
      A i hi x y)).trans hR.symm)

/-- **Pontryagin-form inflation+forward-morphism naturality of
`nakayamaTatePontryaginEquiv`** (the route-2 change-of-group core deliverable).
For a surjection `π : Γ' ↠ Γ`, a class module `C` on `Γ` and a class module `D` on
`Γ'` connected by an honest forward morphism `φ : Rep.res π C ⟶ D`, with the
COMBINED fundamental-class relation `(φ_* ∘ inf)(γ_C) = #ker π • γ_D`, the finite
Nakayama–Tate Pontryagin heart equivalences intertwine the Hom-side composite
transition `φ_* ∘ inf` with the Pontryagin dual of the A-side deflation:

  `nakayamaTatePontryaginEquiv_{Γ',D} ∘ (φ_* ∘ inf)`
    `= PontryaginDual.map (deflation) ∘ nakayamaTatePontryaginEquiv_{Γ,C}`.

The duality is applied ONLY at the genuine class modules `C` and `D` — NEVER at the
non-class middle `res π C`, and the statement carries NO `IsClassModule (res π C)`
hypothesis.  The equality is on the nose (the morphism multiplicity is absorbed by
the `#ker` cancellation of `invTop_infMor_eq`).  Proven as glue from
`nakayamaTateDualIso_infMor_naturality`. -/
-- blueprint.tex cf:nakayama-tate-profinite (dual form) + cf:inv-map (ii) + foundations:inf-res
theorem nakayamaTatePontryaginEquiv_infMor_naturality (π : Γ' →* Γ)
    (hπ : Function.Surjective π)
    (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (D : Rep ℤ Γ') (cD : cocycles₂ D)
    (hD : IsClassModule D)
    (hδ : IsFundamentalClass D (tateClassOfCocycle D cD))
    (φ : Rep.res π C ⟶ D)
    (hgamma : ((tateCohomologyFunctor (R := ℤ) (G := Γ') 2).map φ).hom
        ((tateSurjInflation π C 2 (le_refl 2)).hom (tateClassOfCocycle C c))
        = (Nat.card ↥π.ker) • tateClassOfCocycle D cD)
    (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A]
    (i : ℤ) (hi : 2 ≤ i)
    (x : Multiplicative ↥(tateCohomology ((Rep.ihom A).obj C) i)) :
    nakayamaTatePontryaginEquiv D cD hD hδ (Rep.res π A) i
        (Multiplicative.ofAdd
          ((classModuleTateHomMapMor φ (Rep.res π A) i).hom
            (Multiplicative.toAdd (finiteHeartHomInflationMul C π A i hi x))))
      = PontryaginDual.map (finiteHeartADeflationCMH π hπ A i hi)
          (nakayamaTatePontryaginEquiv C c hC hγ A i x) := by
  classical
  have hfin : Finite ↥(tateCohomology A (2 - i)) :=
    (tn_nakayama_tate_finite C c hC hγ A i).2
  have hfin' : Finite ↥(tateCohomology (Rep.res π A) (2 - i)) :=
    (tn_nakayama_tate_finite D cD hD hδ (Rep.res π A) i).2
  set g : ↥(tateCohomology (Rep.res π A) (2 - i)) →+
      ↥(tateCohomology A (2 - i)) :=
    (finiteHeartADeflation π hπ A i hi).hom.toAddMonoidHom with hg
  rw [nakayamaTatePontryaginEquiv_apply_eq_characterModule,
    nakayamaTatePontryaginEquiv_apply_eq_characterModule]
  rw [show finiteHeartADeflationCMH π hπ A i hi = multiplicativeCtsHom g from
    ContinuousMonoidHom.ext fun _ => by
      rw [finiteHeartADeflationCMH, ContinuousCohomology.layerHomToMulCont_apply]; rfl]
  rw [← characterModulePontryaginDualEquiv_naturality g
    ((nakayamaTateDualIso C c hC hγ A i).toLinearEquiv.toAddEquiv (Multiplicative.toAdd x))]
  exact congrArg (characterModulePontryaginDualEquiv _)
    (congrArg Multiplicative.ofAdd
      (nakayamaTateDualIso_infMor_naturality C c π hπ hC hγ D cD hD hδ φ hgamma A i hi x))

end ClassFieldTheory
