/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.FiniteNakayamaTatePontryaginNatDefl
import CFT.ClassFormations.InflationForwardMorphismNTNat

/-!
# Change-of-group deflation + forward-morphism Nakayama–Tate Pontryagin naturality

This module supplies the **`i ≤ 0` combined change-of-group primitive** requested
by task `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-2-1`: the deflation transpose
of the positive-degree combined inflation+forward-morphism primitive
`nakayamaTatePontryaginEquiv_infMor_naturality`
(`InflationForwardMorphismNTNat.lean`).

**Why this file exists.**  The landed nonpos deflation tool
`nakayamaTatePontryaginEquiv_deflation_naturality`
(`FiniteNakayamaTatePontryaginNatDefl.lean`) applies the finite-group Nakayama–Tate
Pontryagin duality at the middle module `Rep.res π C` and therefore REQUIRES
`IsClassModule (Rep.res π C)` (hypothesis `hC'`).  For a genuine (non-`W`-fixed)
formation class module `C` on the cofinal `trivializingProperty A` subsystem this is
FALSE: `res q̄ C^W ≠ C^V` as class modules, so the deflation tool cannot be used
hfixC-free.  This is the EXACT obstruction the positive-degree workers routed around
with the combined inflation+forward-morphism primitive
`nakayamaTatePontryaginEquiv_infMor_naturality`, which applies duality ONLY at the
genuine class modules `C`/`D` and threads the change-of-group through an honest
forward morphism `φ : Rep.res π C ⟶ D` plus the COMBINED fundamental-class relation
`hgamma : (φ_* ∘ inf)(γ_C) = #ker π • γ_D`.

**The route taken here** mirrors `InflationForwardMorphismNTNat.lean`,
deflation-swapped.  The whole-group invariant `invTop` is applied ONLY at the
genuine class modules `C` (over `Γ`) and `D` (over `Γ'`) — NEVER at `res π C`.  The
combined invariant-map primitive `invTop_infMor_eq` (`InflationForwardMorphismNTNat`)
is REUSED verbatim (degree-`2` fundamental-class relation, direction-independent);
the `#ker π` cancellation of `invTop_infMor_eq` makes the final duality naturality
**on the nose** (no residual multiplicity).  The `zmodQZ`/cup content lemma composes:

* `nakayamaPairing_classModuleMor_eq` (φ over Γ', no multiplicity) — SAME as pos;
* `nakayamaPairing_defl_eq` (the `i ≤ 0` deflation cup projection,
  `FiniteNakayamaTatePontryaginNatDefl.lean`) — REPLACES the pos
  `nakayamaPairing_inf_eq`;
* `invTop_infMor_eq` — REUSED verbatim.

Source anchors: `blueprint.tex cf:nakayama-tate-profinite`, `cf:inv-map` (ii),
`foundations:inf-res` (Prop. 1.29), `tn:nakayama-tate` (dual form),
`tn:cup-delta-gamma` (inv).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology
open CFT.Foundations CFT.TateNakayama CFT.FiniteReciprocity CFT.ProfiniteCohomology

namespace CFT.ClassFormations
-- Route P (p15-finite-refactor-8-3): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- A named private local instance replaces port-source's file-level
-- `attribute [local instance] Fintype.ofFinite` (PORT_STANDARD rule 1).
private noncomputable local instance instFintypeOfFiniteDeflFwdMorNTNat
    (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

universe u

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]
  [DecidableEq Γ'] [DecidableEq Γ]

variable (C : Rep ℤ Γ) (c : cocycles₂ C)

/-! ## Private `eqToHom` glue helper -/

/-- **`eqToHom`/degree-transport naturality of `(tateCohomologyFunctor -).map`.**
Local copy of the (private) `tateFunctor_map_comm_eqToHom'` of
`InflationForwardMorphismNTNat.lean`, stated over an arbitrary finite group so that
it applies to the target group `Γ'` here.  Immediate by `subst`. -/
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

/-! ## The `zmodQZ`/cup content of the change-of-group naturality (reduction) -/

/-- **`zmodQZ`/cup-pairing content of the deflation+forward-morphism naturality**
(`i ≤ 0` combined change-of-group core, deflation transpose of
`nakayamaTateDualIso_infMor_zmodQZ_content`).  After the character-value unfolding
`nakayamaTateDualIso_toAddEquiv_apply` on both sides and stripping the injective
`qModAddCircleEquiv` bookkeeping, the deflation-side naturality square reduces to
this pure statement about the Nakayama cup pairing and the invariant maps `invTop`
at the genuine class modules `C` and `D` (never at `res π C`), read via `zmodQZ`.

The remaining content is exactly the composition of:
* the morphism cup-pairing naturality `nakayamaPairing_classModuleMor_eq` (for `φ`
  over `Γ'`, no multiplicity);
* the deflation cup-pairing projection `nakayamaPairing_defl_eq` (moving the
  Hom-side deflation outside the pairing against the A-side inflation);
* the combined invariant-map primitive `invTop_infMor_eq` (the `#ker`-cancelling
  step, `InflationForwardMorphismNTNat.lean`, reused verbatim). -/
-- blueprint.tex cf:nakayama-tate-profinite + cf:inv-map (ii) — change-of-group cup/invTop content
theorem nakayamaTateDualIso_deflMor_zmodQZ_content (π : Γ' →* Γ)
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
    (i : ℤ) (hi : i ≤ 0)
    (x : Multiplicative ↥(tateCohomology
        ((Rep.ihom (Rep.res π A)).obj (Rep.res π C)) i))
    (y : ↥(tateCohomology A (2 - i))) :
    zmodQZ (G := Γ) (invTop C c hC hγ
        ((eqToHom (show tateCohomology C (i + (2 - i)) =
            tateCohomology C 2 from by norm_num)).hom
          ((nakayamaPairing C A i).hom
            (Multiplicative.toAdd (finiteHeartHomDeflationMul C π hπ A i hi x) ⊗ₜ[ℤ] y))))
      = zmodQZ (G := Γ') (invTop D cD hD hδ
        ((eqToHom (show tateCohomology D (i + (2 - i)) =
            tateCohomology D 2 from by norm_num)).hom
          ((nakayamaPairing D (Rep.res π A) i).hom
            ((classModuleTateHomMapMor φ (Rep.res π A) i).hom
                (Multiplicative.toAdd x) ⊗ₜ[ℤ]
              (finiteHeartAInflation π A i hi).hom.toAddMonoidHom y)))) := by
  classical
  -- The genuine `C`-side class value `w_C = eqToHom(pairing_C(defl x ⊗ y)) ∈ Ĥ²(Γ,C)`.
  -- Rewrite the RHS `invTop D` argument into the composite `(φ_* ∘ inf_C)(w_C)`.
  have key :
      (eqToHom (show tateCohomology D (i + (2 - i)) =
            tateCohomology D 2 from by norm_num)).hom
          ((nakayamaPairing D (Rep.res π A) i).hom
            ((classModuleTateHomMapMor φ (Rep.res π A) i).hom
                (Multiplicative.toAdd x) ⊗ₜ[ℤ]
              (finiteHeartAInflation π A i hi).hom.toAddMonoidHom y))
        = ((tateCohomologyFunctor (R := ℤ) (G := Γ') 2).map φ).hom
            ((tateSurjInflation π C 2 (le_refl 2)).hom
              ((eqToHom (show tateCohomology C (i + (2 - i)) =
                  tateCohomology C 2 from by norm_num)).hom
                ((nakayamaPairing C A i).hom
                  (Multiplicative.toAdd (finiteHeartHomDeflationMul C π hπ A i hi x)
                    ⊗ₜ[ℤ] y)))) := by
    -- (1) move `φ_*` outside `pairing_D`, then commute the outer `eqToHom` past `(tate φ)`.
    rw [nakayamaPairing_classModuleMor_eq φ (Rep.res π A) i
      (Multiplicative.toAdd x) ((finiteHeartAInflation π A i hi).hom.toAddMonoidHom y)]
    rw [tateFunctor_map_comm_eqToHom' φ (show i + (2 - i) = 2 by ring)
      ((nakayamaPairing (Rep.res π C) (Rep.res π A) i).hom
        (Multiplicative.toAdd x ⊗ₜ[ℤ]
          (finiteHeartAInflation π A i hi).hom.toAddMonoidHom y))]
    congr 1
    -- (2) deflation cup projection (transpose of `nakayamaPairing_inf_eq`).
    exact (nakayamaPairing_defl_eq C π hπ A i hi x y).symm
  rw [key]
  -- The combined invariant-map primitive (the `#ker`-cancelling step), reused verbatim.
  exact (invTop_infMor_eq C c π hπ hC hγ D cD hD hδ φ hgamma
    ((eqToHom (show tateCohomology C (i + (2 - i)) =
        tateCohomology C 2 from by norm_num)).hom
      ((nakayamaPairing C A i).hom
        (Multiplicative.toAdd (finiteHeartHomDeflationMul C π hπ A i hi x) ⊗ₜ[ℤ] y)))).symm

/-! ## The `CharacterModule`- and Pontryagin-level deliverables (glue) -/

-- `respectTransparency.types`: `nakayamaTateDualIso`'s `CharacterModule` carrier seam
-- (`rw [AddMonoidHom.comp_apply]` finds no occurrence without it).
set_option backward.isDefEq.respectTransparency.types false in
/-- **`CharacterModule`-level deflation+forward-morphism naturality of
`nakayamaTateDualIso`** (`i ≤ 0` combined change-of-group core, mathematical content
stripped of Pontryagin bookkeeping).  The `CharacterModule`-form duality iso for
`(C, c)` over `Γ` precomposed with the Hom-side deflation
`finiteHeartHomDeflationMul` equals the one for `(D, cD)` over `Γ'` (precomposed via
the forward morphism `φ_*`) composed with the A-side inflation — ON THE NOSE (the
`#ker` multiplicity of `invTop_infMor_eq` has already cancelled).  Proven as glue:
the character-value lemma `nakayamaTateDualIso_toAddEquiv_apply` on both sides
reduces to the content lemma `nakayamaTateDualIso_deflMor_zmodQZ_content`. -/
-- blueprint.tex cf:nakayama-tate-profinite (dual form) — change-of-group content lemma
theorem nakayamaTateDualIso_deflMor_naturality (π : Γ' →* Γ)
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
    (i : ℤ) (hi : i ≤ 0)
    (x : Multiplicative ↥(tateCohomology
        ((Rep.ihom (Rep.res π A)).obj (Rep.res π C)) i)) :
    (nakayamaTateDualIso C c hC hγ A i).toLinearEquiv.toAddEquiv
        (Multiplicative.toAdd (finiteHeartHomDeflationMul C π hπ A i hi x))
      = ((nakayamaTateDualIso D cD hD hδ (Rep.res π A) i).toLinearEquiv.toAddEquiv
          ((classModuleTateHomMapMor φ (Rep.res π A) i).hom
            (Multiplicative.toAdd x))).comp
          (finiteHeartAInflation π A i hi).hom.toAddMonoidHom := by
  classical
  refine AddMonoidHom.ext fun y => ?_
  rw [AddMonoidHom.comp_apply]
  have hL := nakayamaTateDualIso_toAddEquiv_apply C c hC hγ A i
    (Multiplicative.toAdd (finiteHeartHomDeflationMul C π hπ A i hi x)) y
  have hR := nakayamaTateDualIso_toAddEquiv_apply D cD hD hδ (Rep.res π A) i
    ((classModuleTateHomMapMor φ (Rep.res π A) i).hom (Multiplicative.toAdd x))
    ((finiteHeartAInflation π A i hi).hom.toAddMonoidHom y)
  exact hL.trans ((congrArg qModAddCircleEquiv
    (nakayamaTateDualIso_deflMor_zmodQZ_content C c π hπ hC hγ D cD hD hδ φ hgamma
      A i hi x y)).trans hR.symm)

/-- **Pontryagin-form deflation+forward-morphism naturality of
`nakayamaTatePontryaginEquiv`** (the `i ≤ 0` combined change-of-group core
deliverable).  For a surjection `π : Γ' ↠ Γ`, a class module `C` on `Γ` and a class
module `D` on `Γ'` connected by an honest forward morphism `φ : Rep.res π C ⟶ D`,
with the COMBINED fundamental-class relation `(φ_* ∘ inf)(γ_C) = #ker π • γ_D`, the
finite Nakayama–Tate Pontryagin heart equivalences intertwine the Hom-side
deflation `finiteHeartHomDeflationMul` (at `C`) with the Pontryagin dual of the
A-side inflation, applied to the `φ_*`-transport of the `D`-side heart:

  `nakayamaTatePontryaginEquiv_{Γ,C} ∘ finiteHeartHomDeflationMul`
    `= PontryaginDual.map (inflation) ∘ nakayamaTatePontryaginEquiv_{Γ',D} ∘ φ_*`.

The duality is applied ONLY at the genuine class modules `C` and `D` — NEVER at the
non-class middle `res π C`, and the statement carries NO `IsClassModule (res π C)`
hypothesis.  The equality is on the nose (the morphism multiplicity is absorbed by
the `#ker` cancellation of `invTop_infMor_eq`).  Proven as glue from
`nakayamaTateDualIso_deflMor_naturality`. -/
-- blueprint.tex cf:nakayama-tate-profinite (dual form) + cf:inv-map (ii) + foundations:inf-res
theorem nakayamaTatePontryaginEquiv_deflMor_naturality (π : Γ' →* Γ)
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
    (i : ℤ) (hi : i ≤ 0)
    (x : Multiplicative ↥(tateCohomology
        ((Rep.ihom (Rep.res π A)).obj (Rep.res π C)) i)) :
    nakayamaTatePontryaginEquiv C c hC hγ A i
        (finiteHeartHomDeflationMul C π hπ A i hi x)
      = PontryaginDual.map (finiteHeartAInflationCMH π A i hi)
          (nakayamaTatePontryaginEquiv D cD hD hδ (Rep.res π A) i
            (Multiplicative.ofAdd
              ((classModuleTateHomMapMor φ (Rep.res π A) i).hom
                (Multiplicative.toAdd x)))) := by
  classical
  have hfin : Finite ↥(tateCohomology A (2 - i)) :=
    (tn_nakayama_tate_finite C c hC hγ A i).2
  have hfin' : Finite ↥(tateCohomology (Rep.res π A) (2 - i)) :=
    (tn_nakayama_tate_finite D cD hD hδ (Rep.res π A) i).2
  set g : ↥(tateCohomology A (2 - i)) →+
      ↥(tateCohomology (Rep.res π A) (2 - i)) :=
    (finiteHeartAInflation π A i hi).hom.toAddMonoidHom with hg
  rw [show nakayamaTatePontryaginEquiv C c hC hγ A i
        (finiteHeartHomDeflationMul C π hπ A i hi x)
      = characterModulePontryaginDualEquiv _
          (Multiplicative.ofAdd
            ((nakayamaTateDualIso C c hC hγ A i).toLinearEquiv.toAddEquiv
              (Multiplicative.toAdd (finiteHeartHomDeflationMul C π hπ A i hi x)))) from rfl,
    show nakayamaTatePontryaginEquiv D cD hD hδ (Rep.res π A) i
        (Multiplicative.ofAdd
          ((classModuleTateHomMapMor φ (Rep.res π A) i).hom (Multiplicative.toAdd x)))
      = characterModulePontryaginDualEquiv _
          (Multiplicative.ofAdd
            ((nakayamaTateDualIso D cD hD hδ (Rep.res π A) i).toLinearEquiv.toAddEquiv
              ((classModuleTateHomMapMor φ (Rep.res π A) i).hom
                (Multiplicative.toAdd x)))) from rfl]
  rw [show finiteHeartAInflationCMH π A i hi = multiplicativeCtsHom g by
    apply ContinuousMonoidHom.ext; intro _; rfl]
  rw [← characterModulePontryaginDualEquiv_naturality g
    ((nakayamaTateDualIso D cD hD hδ (Rep.res π A) i).toLinearEquiv.toAddEquiv
      ((classModuleTateHomMapMor φ (Rep.res π A) i).hom (Multiplicative.toAdd x)))]
  exact congrArg (characterModulePontryaginDualEquiv _)
    (congrArg Multiplicative.ofAdd
      (nakayamaTateDualIso_deflMor_naturality C c π hπ hC hγ D cD hD hδ φ hgamma A i hi x))

end CFT.ClassFormations
