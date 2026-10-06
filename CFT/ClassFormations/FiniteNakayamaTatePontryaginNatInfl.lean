/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.DeflationCupProjectionNakayama

/-!
# Change-of-group inflation naturality of the finite Nakayama–Tate heart (content)

This module discharges the `zmodQZ`/cup-pairing content of the finite-heart
inflation naturality and, on top of it, the `CharacterModule`- and full
Pontryagin-dual forms of the change-of-group (inflation / deflation-dual)
naturality of `CFT.ClassFormations.nakayamaTatePontryaginEquiv`.

**Home.**  These three theorems are re-homed here (rather than in
`CFT/ClassFormations/FiniteNakayamaTatePontryaginNat.lean`, where the scaffold
`nakayamaTateDualIso_inflation_zmodQZ_content` originally carried the
`sorry -- proof: class-formations-8-3-1-1-1-1-1-4-1-2-1-1`) because their proof
consumes the inflation cup-pairing projection formula
`CFT.ClassFormations.nakayamaPairing_inf_eq`, which lives downstream in
`DeflationCupProjectionNakayama.lean` (its proof consumes `deflCupAt_all`, whose
`DeflationCupProjection*` home imports `FiniteNakayamaTatePontryaginNat.lean`).
Proving the content lemma in that module would therefore create an import cycle;
placing the three inflation-naturality theorems here — strictly downstream of both
`nakayamaPairing_inf_eq` and the invariant-map compatibility `invTop_inf_eq` — is
the acyclic home.  The definitions they consume (`tateSurjInflation`,
`finiteHeartHomInflationMul`, `finiteHeartADeflation`, `finiteHeartADeflationCMH`,
`invTop_inf_eq`, `nakayamaTateDualIso_toAddEquiv_apply`) all remain upstream in
`FiniteNakayamaTatePontryaginNat.lean`.

The mathematical content follows the blueprint `rem:finrec-inflation-lean`: the
naturality is proved DIRECTLY from the deflation–cup identity, **not** by
transporting the subgroup res/cor engine `tn_nakayama_tate_naturality` (that route
was refuted; see `class-formations-8-3-1-1-1-1-1-4-1-2-1-1-1-1`).

Source anchors: `blueprint.tex tn:nakayama-tate` (dual form), `tn:cup-delta-gamma`,
`eq:finrec-infl-cup`, `eq:finrec-infl-inv`, `eq:finrec-infl-gamma`,
`foundations:inf-res` (Prop. 1.29).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology
open CFT.Foundations CFT.TateNakayama CFT.FiniteReciprocity CFT.ProfiniteCohomology

namespace CFT.ClassFormations

-- Finite refactor (p15-finite-refactor-1-1-1, FACT-1): uniform Fintype.ofFinite
-- A named private local instance replaces port-source's file-level
-- `attribute [local instance] Fintype.ofFinite` (PORT_STANDARD rule 1).
private noncomputable local instance instFintypeOfFiniteFiniteNakayamaTatePontryaginNatInfl
    (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

universe u

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]
  [DecidableEq Γ'] [DecidableEq Γ]

variable (C : Rep ℤ Γ) (c : cocycles₂ C)

/-- **`zmodQZ`-level cup/invariant-map content of the inflation naturality**
(strictly-smaller obligation isolated by the machine-checked reduction of
`nakayamaTateDualIso_inflation_naturality`).  After the character-value
unfolding `nakayamaTateDualIso_toAddEquiv_apply` on both sides and stripping the
injective `qModAddCircleEquiv` bookkeeping, the naturality square reduces to this
pure statement about the Nakayama cup pairing and the invariant map `invTop`,
read as `ℚ/ℤ`-valued invariants via `zmodQZ`:

  `zmodQZ_{Γ'}(invTop_{Γ'}(inf α ∪_{Γ'} y))`
    `= zmodQZ_{Γ}(invTop_{Γ}(α ∪_{Γ} deflation y))`,

where `inf α = Multiplicative.toAdd (finiteHeartHomInflationMul C π A i hi x)` is
the (coefficient-reconciled) Hom-side inflation of `α = toAdd x` and
`deflation y = finiteHeartADeflation π hπ A i hi (y)`.  All reference to
`nakayamaTateDualIso`, `CharacterModule`, and the codomain identifications has
been discharged; the remaining content is exactly (a) the general-`(i, A)`
deflation–cup identity `nakayamaPairing_inf_eq` (the bidegree-`(i, 2-i)` version of
the blueprint `eq:finrec-infl-cup` / `CFT.FiniteReciprocity.infl_cup`) and (b) the
invariant-map inflation compatibility `invTop_inf_eq` (`eq:finrec-infl-inv`).
PER THE BLUEPRINT (`rem:finrec-inflation-lean`) THIS IS PROVED DIRECTLY FROM THE
DEFLATION–CUP IDENTITY, **not** by transporting the subgroup res/cor engine
`tn_nakayama_tate_naturality` (that route — and the deflation↔corestriction bridge
it needed — is refuted; see `class-formations-8-3-1-1-1-1-1-4-1-2-1-1-1-1`).
NOTE: consuming `invTop_inf_eq` requires the fundamental-class inflation relation
`eq:finrec-infl-gamma` (`inf(γ_Γ) = #ker · γ_{Γ'}`) as a hypothesis, now carried
here as the explicit `hgamma` (surjection form of `InflGammaRel`, matching the
blueprint `prop:finrec-inflation` and the sibling `invTop_inf_eq`; supplied in the
class-formation setting via `cf:inv-map`).  It is threaded through the downstream
chain (`nakayamaTateDualIso_inflation_naturality`, the Pontryagin-dual naturality).
Proved (task `class-formations-8-3-1-1-1-1-1-4-1-2-1-1`): rewrite by
`nakayamaPairing_inf_eq` (deflation–cup identity), collapse the degree-cast
`eqToHom`s, and close with `invTop_inf_eq` (fed the fundamental-class inflation
relation `hgamma`, `eq:finrec-infl-gamma`). -/
-- blueprint.tex tn:nakayama-tate (dual form) + tn:cup-delta-gamma (inv) — cup/invTop content
theorem nakayamaTateDualIso_inflation_zmodQZ_content (π : Γ' →* Γ)
    (hπ : Function.Surjective π)
    (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (c' : cocycles₂ (Rep.res π C))
    (hC' : IsClassModule (Rep.res π C))
    (hγ' : IsFundamentalClass (Rep.res π C) (tateClassOfCocycle (Rep.res π C) c'))
    (hgamma : (tateSurjInflation π C 2 (le_refl 2)).hom (tateClassOfCocycle C c)
        = (Nat.card ↥π.ker) • tateClassOfCocycle (Rep.res π C) c')
    (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A]
    (i : ℤ) (hi : 2 ≤ i)
    (x : Multiplicative ↥(tateCohomology ((Rep.ihom A).obj C) i))
    (y : ↥(tateCohomology (Rep.res π A) (2 - i))) :
    zmodQZ (G := Γ') (invTop (Rep.res π C) c' hC' hγ'
        ((eqToHom (show tateCohomology (Rep.res π C) (i + (2 - i)) =
            tateCohomology (Rep.res π C) 2 from by norm_num)).hom
          ((nakayamaPairing (Rep.res π C) (Rep.res π A) i).hom
            (Multiplicative.toAdd (finiteHeartHomInflationMul C π A i hi x) ⊗ₜ[ℤ] y))))
      = zmodQZ (G := Γ) (invTop C c hC hγ
        ((eqToHom (show tateCohomology C (i + (2 - i)) =
            tateCohomology C 2 from by norm_num)).hom
          ((nakayamaPairing C A i).hom
            (Multiplicative.toAdd x ⊗ₜ[ℤ]
              (finiteHeartADeflation π hπ A i hi).hom.toAddMonoidHom y)))) := by
  classical
  -- The degree-2 class `P = α ∪_Γ deflation y` on the `Γ` side (the argument of
  -- the RHS invariant map, which is `invTop_inf_eq`'s test element `x`).
  have key := invTop_inf_eq C c π hπ hC hγ c' hC' hγ' hgamma
    ((eqToHom (show tateCohomology C (i + (2 - i)) =
        tateCohomology C 2 from by norm_num)).hom
      ((nakayamaPairing C A i).hom
        (Multiplicative.toAdd x ⊗ₜ[ℤ]
          (finiteHeartADeflation π hπ A i hi).hom.toAddMonoidHom y)))
  -- `key : zmodQZ_{Γ'}(invTop_{Γ'}(inf P)) = zmodQZ_{Γ}(invTop_{Γ}(P))`, and
  -- `invTop_{Γ}(P)` is exactly the RHS of the goal; reduce to matching the `Γ'`
  -- invariant-map arguments `inf α ∪_{Γ'} y` vs `inf P`.
  refine Eq.trans ?_ key
  refine congrArg (fun w => zmodQZ (G := Γ')
    (invTop (Rep.res π C) c' hC' hγ' w)) ?_
  -- Deflation–cup identity (`eq:finrec-infl-cup` at bidegree `(i, 2-i)`):
  -- `inf α ∪_{Γ'} y = inf_C (α ∪_Γ deflation y)` modulo degree bookkeeping.
  rw [nakayamaPairing_inf_eq C π hπ A i hi x y]
  -- Collapse the two `(i+(2-i)) = 2` degree-cast `eqToHom`s on the `Γ'` side; both
  -- sides then read `(eqToHom ≫ tateSurjInflation).hom (nakayamaPairing …)`.
  simp only [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl,
    Category.assoc, Category.comp_id]

set_option backward.isDefEq.respectTransparency.types false in
/-- **CharacterModule-level inflation naturality of `nakayamaTateDualIso`**
(the mathematical content of deliverable 4, stripped of all Pontryagin-dual
bookkeeping).  For a surjection `π : Γ' ↠ Γ`, `i ≥ 2`, class module `C` on `Γ`
inflated to `Γ'`, and a `ℤ`-free f.g. `A`, the `CharacterModule`-form Nakayama–Tate
duality iso `nakayamaTateDualIso` intertwines the Hom-side inflation
`finiteHeartHomInflationMul` with **precomposition by the A-side deflation**
`finiteHeartADeflation` on characters:

  `D_{Γ'} (inf α) = (D_Γ α).comp (deflation)`.

Equivalently, this is the naturality square of `nakayamaTateDualIso` across the
surjection: it reduces, via the tautological naturality of
`characterModulePontryaginDualEquiv`, to the full Pontryagin statement
`nakayamaTatePontryaginEquiv_inflation_naturality`.  Its own proof is (a)
naturality of the adjoint/cup pairing across `π` and (b) the invariant-map
inflation compatibility `invTop_inf_eq`.  Proved via the content lemma
`nakayamaTateDualIso_inflation_zmodQZ_content` (task
`class-formations-8-3-1-1-1-1-1-4-1-2-1`). -/
-- blueprint.tex tn:nakayama-tate (dual form) + tn:cup-delta-gamma (inv) — content lemma
theorem nakayamaTateDualIso_inflation_naturality (π : Γ' →* Γ)
    (hπ : Function.Surjective π)
    (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (c' : cocycles₂ (Rep.res π C))
    (hC' : IsClassModule (Rep.res π C))
    (hγ' : IsFundamentalClass (Rep.res π C) (tateClassOfCocycle (Rep.res π C) c'))
    (hgamma : (tateSurjInflation π C 2 (le_refl 2)).hom (tateClassOfCocycle C c)
        = (Nat.card ↥π.ker) • tateClassOfCocycle (Rep.res π C) c')
    (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A]
    (i : ℤ) (hi : 2 ≤ i)
    (x : Multiplicative ↥(tateCohomology ((Rep.ihom A).obj C) i)) :
    (nakayamaTateDualIso (Rep.res π C) c' hC' hγ' (Rep.res π A) i).toLinearEquiv.toAddEquiv
        (Multiplicative.toAdd (finiteHeartHomInflationMul C π A i hi x))
      = ((nakayamaTateDualIso C c hC hγ A i).toLinearEquiv.toAddEquiv
          (Multiplicative.toAdd x)).comp
          (finiteHeartADeflation π hπ A i hi).hom.toAddMonoidHom := by
  classical
  -- Both sides are `CharacterModule` elements (`· →+ AddCircle 1`); test on `y`.
  refine AddMonoidHom.ext fun y => ?_
  rw [AddMonoidHom.comp_apply]
  -- Unfold both character values via the (heavy but definitional) character-value
  -- lemma; combine by `Eq.trans` (up-to-defeq on the application coercion, unlike
  -- the syntactic `rw`) with the injective-`qModAddCircleEquiv` strip of the
  -- residual `zmodQZ`/cup content (the strictly-smaller isolated obligation).
  have hL := nakayamaTateDualIso_toAddEquiv_apply (Rep.res π C) c' hC' hγ' (Rep.res π A) i
    (Multiplicative.toAdd (finiteHeartHomInflationMul C π A i hi x)) y
  have hR := nakayamaTateDualIso_toAddEquiv_apply C c hC hγ A i (Multiplicative.toAdd x)
    ((finiteHeartADeflation π hπ A i hi).hom.toAddMonoidHom y)
  exact hL.trans ((congrArg qModAddCircleEquiv
    (nakayamaTateDualIso_inflation_zmodQZ_content C c π hπ hC hγ c' hC' hγ' hgamma
      A i hi x y)).trans
      hR.symm)

/-- **Change-of-group (inflation / deflation-dual) naturality of the finite heart**
(deliverable 4, `tn:nakayama-tate` dual form).  For a surjection `π : Γ' ↠ Γ`,
`i ≥ 2`, a class module `C` on `Γ` (with fundamental cocycle `c`) inflated to `Γ'`
(with its own fundamental cocycle `c'`), and a `ℤ`-free f.g. `A` on `Γ` inflated to
`Γ'`, the finite-group Nakayama–Tate Pontryagin heart equivalences intertwine the
Hom-side **inflation** with the Pontryagin dual of the A-side **deflation**:

  `nakayamaTatePontryaginEquiv_{Γ'} ∘ finiteHeartHomInflationMul`
    `= PontryaginDual.map (finiteHeartADeflationCMH) ∘ nakayamaTatePontryaginEquiv_{Γ}`.

Both `[Module.Free ℤ A]` and `[Module.Finite ℤ A]` are carried exactly.  This is the
faithful-action base case matching `relativeHomFixedLayerPontryaginEquiv`, consumed
by the inductive-lift child `class-formations-8-3-1-1-1-1-1-4-2`.  Proved via
`nakayamaTateDualIso_inflation_naturality`. -/
-- blueprint.tex tn:nakayama-tate (dual form) + foundations:inf-res (Prop. 1.29)
theorem nakayamaTatePontryaginEquiv_inflation_naturality (π : Γ' →* Γ)
    (hπ : Function.Surjective π)
    (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (c' : cocycles₂ (Rep.res π C))
    (hC' : IsClassModule (Rep.res π C))
    (hγ' : IsFundamentalClass (Rep.res π C) (tateClassOfCocycle (Rep.res π C) c'))
    (hgamma : (tateSurjInflation π C 2 (le_refl 2)).hom (tateClassOfCocycle C c)
        = (Nat.card ↥π.ker) • tateClassOfCocycle (Rep.res π C) c')
    (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A]
    (i : ℤ) (hi : 2 ≤ i)
    (x : Multiplicative ↥(tateCohomology ((Rep.ihom A).obj C) i)) :
    nakayamaTatePontryaginEquiv (Rep.res π C) c' hC' hγ' (Rep.res π A) i
        (finiteHeartHomInflationMul C π A i hi x)
      = PontryaginDual.map (finiteHeartADeflationCMH π hπ A i hi)
          (nakayamaTatePontryaginEquiv C c hC hγ A i x) := by
  classical
  -- Both A-side Tate layers are finite (needed for `characterModulePontryaginDualEquiv`).
  have hfin : Finite ↥(tateCohomology A (2 - i)) :=
    (tn_nakayama_tate_finite C c hC hγ A i).2
  have hfin' : Finite ↥(tateCohomology (Rep.res π A) (2 - i)) :=
    (tn_nakayama_tate_finite (Rep.res π C) c' hC' hγ' (Rep.res π A) i).2
  -- The A-side deflation as an additive-group hom on the Tate layers.
  set g : ↥(tateCohomology (Rep.res π A) (2 - i)) →+
      ↥(tateCohomology A (2 - i)) :=
    (finiteHeartADeflation π hπ A i hi).hom.toAddMonoidHom with hg
  -- Unfold `nakayamaTatePontryaginEquiv` on both sides through its definitional
  -- factorisation `characterModulePontryaginDualEquiv ∘ (ofAdd ∘ nakayamaTateDualIso)`.
  rw [show nakayamaTatePontryaginEquiv (Rep.res π C) c' hC' hγ' (Rep.res π A) i
        (finiteHeartHomInflationMul C π A i hi x)
      = characterModulePontryaginDualEquiv _
          (Multiplicative.ofAdd
            ((nakayamaTateDualIso (Rep.res π C) c' hC' hγ' (Rep.res π A) i).toLinearEquiv.toAddEquiv
              (Multiplicative.toAdd (finiteHeartHomInflationMul C π A i hi x)))) from rfl,
    show nakayamaTatePontryaginEquiv C c hC hγ A i x
      = characterModulePontryaginDualEquiv _
          (Multiplicative.ofAdd
            ((nakayamaTateDualIso C c hC hγ A i).toLinearEquiv.toAddEquiv
              (Multiplicative.toAdd x))) from rfl]
  -- The bundled deflation continuous hom is `multiplicativeCtsHom g` (same underlying
  -- monoid hom, continuity automatic on discrete layers).
  rw [show finiteHeartADeflationCMH π hπ A i hi = multiplicativeCtsHom g by
    apply ContinuousMonoidHom.ext; intro _; rfl]
  -- Tautological naturality of the finite Pontryagin bridge: move `PontryaginDual.map`
  -- across `characterModulePontryaginDualEquiv` to precomposition by `g` on characters.
  rw [← characterModulePontryaginDualEquiv_naturality g
    ((nakayamaTateDualIso C c hC hγ A i).toLinearEquiv.toAddEquiv (Multiplicative.toAdd x))]
  -- Both sides are now `characterModulePontryaginDualEquiv _ (ofAdd (…))`; the equiv is
  -- injective, so the goal reduces to the CharacterModule-level content lemma.
  exact congrArg (characterModulePontryaginDualEquiv _)
    (congrArg Multiplicative.ofAdd
      (nakayamaTateDualIso_inflation_naturality C c π hπ hC hγ c' hC' hγ' hgamma A i hi x))

end CFT.ClassFormations
