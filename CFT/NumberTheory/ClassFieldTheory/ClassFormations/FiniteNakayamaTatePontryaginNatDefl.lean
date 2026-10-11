/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryaginNat

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationCupProjectionNakayama


/-!
# Nonpos-degree change-of-quotient (deflation / inflation-dual) naturality of the finite heart

This module provides the **`i ≤ 0`** change-of-quotient naturality of the
finite-group Nakayama–Tate Pontryagin heart
`ClassFieldTheory.nakayamaTatePontryaginEquiv`
(`FiniteNakayamaTatePontryagin.lean`), the transpose (opposite variances, opposite
degree regime) of the landed `i ≥ 2` tool
`ClassFieldTheory.nakayamaTatePontryaginEquiv_inflation_naturality`
(`FiniteNakayamaTatePontryaginNat.lean`).

Fix a **surjection of finite discrete groups** `π : Γ' ↠ Γ`, a class module `C`
on `Γ` (with fundamental cocycle) inflated to `Γ'` (`Rep.res π C`), and a
finitely-generated `ℤ`-free `A` on `Γ` inflated to `Γ'` (`Rep.res π A`).  For
`i ≤ 0` the heart equiv intertwines

* on the Hom side, the honest **deflation** `Ĥⁱ(Γ', Hom(A,C)) → Ĥⁱ(Γ, Hom(A,C))`
  (finer→coarser, the `tateProfiniteDiagram`-style quotient deflation at `i ≤ 0`),
  coefficient-reconciled through `resIhomIso`, with
* on the A side, the Pontryagin dual of the honest **inflation**
  `Ĥ²⁻ⁱ(Γ, A) → Ĥ²⁻ⁱ(Γ', A)` (degree `2 - i ≥ 2`, `tateSurjInflation`).

This is exactly the OPPOSITE pairing to the `i ≥ 2` tool (which pairs the Hom-side
inflation with the dual of the A-side deflation): the NT Pontryagin duality is
contravariantly symmetric under `i ↔ 2 - i`, so the deflation regime is the
transpose of the inflation regime.

## Main definitions

* `finiteHeartAInflation` — the A-side inflation `Ĥ²⁻ⁱ(Γ, A) ⟶ Ĥ²⁻ⁱ(Γ', Rep.res π A)`
  at degree `2 - i ≥ 2` (`tateSurjInflation` at coefficient `A`).
* `finiteHeartAInflationCMH` — that inflation as a `ContinuousMonoidHom` on the
  `Multiplicative` layers (for Pontryagin dualization).
* `finiteHeartHomDeflation` — the honest Hom-side quotient deflation
  `Ĥⁱ(Γ', Rep.res π Hom(A,C)) ⟶ Ĥⁱ(Γ, Hom(A,C))`, `i ≤ 0`.
* `finiteHeartHomDeflationMul` — that deflation, coefficient-reconciled through
  `resIhomIso`, as a `MonoidHom` on the `Multiplicative` layers.

## Main statements

* `nakayamaTateDualIso_deflation_zmodQZ_content` — the `zmodQZ`-level cup/invariant
  content of the deflation naturality (proof deferred to a child).
* `nakayamaTateDualIso_deflation_naturality` — the `CharacterModule`-level content
  lemma, PROVEN via the character-value reduction consuming the `zmodQZ` content.
* `nakayamaTatePontryaginEquiv_deflation_naturality` — the main deliverable, PROVEN
  via the Pontryagin-bridge reduction consuming the `CharacterModule` content lemma.

Source anchors: `blueprint.tex tn:nakayama-tate` (dual form), `tn:cup-delta-gamma`,
`foundations:inf-res` (Prop. 1.29).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology
open TateCohomology TateCohomology ClassFieldTheory ContinuousCohomology

namespace ClassFieldTheory

-- Route P (p15-finite-refactor-8-2): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- A named private local instance replaces port-source's file-level
-- `attribute [local instance] Fintype.ofFinite` (PORT_STANDARD rule 1).
noncomputable local instance instFintypeOfFiniteFiniteNakayamaTatePontryaginNatDefl
    (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

universe u

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]
  [DecidableEq Γ'] [DecidableEq Γ]

variable (C : Rep ℤ Γ) (c : cocycles₂ C)

/-! ## A-side inflation (degree `2 - i ≥ 2`) -/

/-- **A-side inflation of the finite heart** (`i ≤ 0`, so `2 - i ≥ 2`).  For a
surjection `π : Γ' ↠ Γ` and a `ℤ`-free f.g. `A` on `Γ`, this is the honest
group-cohomology inflation `Ĥ²⁻ⁱ(Γ, A) ⟶ Ĥ²⁻ⁱ(Γ', Rep.res π A)`, i.e.
`tateSurjInflation` at the coefficient `A` and degree `2 - i`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — A-side inflation at degree 2 - i
-- PORT (PORT_STANDARD.md rule 2): `@[implicit_reducible]` — a transparent alias of
-- `tateSurjInflation` at the coefficient `A` and degree `2 - i`.
@[implicit_reducible]
noncomputable def finiteHeartAInflation (π : Γ' →* Γ) (A : Rep ℤ Γ)
    (i : ℤ) (hi : i ≤ 0) :
    tateCohomology A (2 - i) ⟶
      tateCohomology (Rep.res π A) (2 - i) :=
  tateSurjInflation π A (2 - i) (by omega)

/-- **The A-side inflation bundled as a `ContinuousMonoidHom`** on the
`Multiplicative` layer groups (for Pontryagin dualization).  Continuity is
automatic because both Tate layers are finite discrete. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — inflation as a continuous group hom
noncomputable def finiteHeartAInflationCMH (π : Γ' →* Γ) (A : Rep ℤ Γ)
    (i : ℤ) (hi : i ≤ 0) :
    ContinuousMonoidHom
      (Multiplicative ↥(tateCohomology A (2 - i)))
      (Multiplicative ↥(tateCohomology (Rep.res π A) (2 - i))) :=
  ContinuousCohomology.layerHomToMulCont (finiteHeartAInflation π A i hi)

/-! ## Hom-side deflation (degree `i ≤ 0`) -/

set_option backward.isDefEq.respectTransparency.types false in
/-- **Honest Hom-side deflation of the finite heart** (`i ≤ 0`).  For a surjection
`π : Γ' ↠ Γ` and a `ℤ`-free f.g. `A` on `Γ`, this is the genuine quotient
**deflation** `Ĥⁱ(Γ', Rep.res π Hom(A,C)) ⟶ Ĥⁱ(Γ, Hom(A,C))` — the
norm/fibre-sum transfer for the normal subgroup `ker π ⊴ Γ'` — mirroring
`finiteHeartADeflation` but at the Hom coefficient and degree regime `i ≤ 0`.

It is the honest Tate deflation `ContinuousCohomology.deflation
(Rep.res π Hom(A,C)) π.ker i` transported back to `Ĥⁱ(Γ, Hom(A,C))` along the
compatible pair `(kerQuotEquiv π hπ, resFixedTrivIso π (kerQuotEquiv π hπ) _)`. -/
-- blueprint.tex tn:nakayama-tate (dual form) — Hom-side quotient deflation (norm over ker π)
-- PORT (PORT_STANDARD.md rule 2): `port-source` spelled out the composite
-- `deflation ≫ (tateCohomologyIsoOfCompatiblePair …).inv` with an inline proof of
-- `kerQuotEquiv_mk`; that composite *is* `tateSurjDeflation` at the coefficient
-- `(Rep.ihom A).obj C` (the two differ only in a proof argument), so the body is now that
-- alias, tagged `@[implicit_reducible]` as a transparent wrapper: consumers reach
-- `tateSurjDeflation` (and its API) without a default-transparency unfolding.
@[implicit_reducible]
noncomputable def finiteHeartHomDeflation (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (A : Rep ℤ Γ) (i : ℤ) (hi : i ≤ 0) :
    tateCohomology (Rep.res π ((Rep.ihom A).obj C)) i ⟶
      tateCohomology ((Rep.ihom A).obj C) i :=
  tateSurjDeflation π hπ ((Rep.ihom A).obj C) i hi

/-- **Hom-side deflation reconciled from `Hom(res π A, res π C)`** (bridge to the
Γ'-side heart equiv).  The Γ'-side heart lives on the coefficient
`Hom(Rep.res π A, Rep.res π C)`; precomposing with the `res`/`ihom` reconciliation
`(resIhomIso π A C).inv` (at `k := ℤ`) reindexes it to `Rep.res π Hom(A,C)`, the
source of `finiteHeartHomDeflation`.  Packaged as a `MonoidHom` on the
`Multiplicative` layer groups. -/
-- blueprint.tex tn:nakayama-tate (dual form) — Hom-side deflation, coefficient reconciled
-- PORT (PORT_STANDARD.md rule 2): `@[implicit_reducible]` — a transparent wrapper,
-- `AddMonoidHom.toMultiplicative` of the known composite
-- `map resIhomIso.inv ≫ finiteHeartHomDeflation`.
@[implicit_reducible]
noncomputable def finiteHeartHomDeflationMul (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (A : Rep ℤ Γ) (i : ℤ) (hi : i ≤ 0) :
    Multiplicative ↥(tateCohomology
        ((Rep.ihom (Rep.res π A)).obj (Rep.res π C)) i) →*
      Multiplicative ↥(tateCohomology ((Rep.ihom A).obj C) i) :=
  AddMonoidHom.toMultiplicative
    (((tateCohomologyFunctor i).map (resIhomIso (k := ℤ) π A C).inv ≫
      finiteHeartHomDeflation C π hπ A i hi).hom.toAddMonoidHom)

/-! ## Deflation cup-pairing transport (transpose of `nakayamaPairing_inf_eq`) -/

omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- **Deflation cup-pairing transport** (`tn:nakayama-tate` dual form; the `i ≤ 0`
transpose of `nakayamaPairing_inf_eq`, `FiniteNakayamaTatePontryaginNat.lean:469`).

For the surjection `π : Γ' ↠ Γ` and `i ≤ 0`, this is the **projection formula for
the deflation/inflation pair across `π`** at the level of the Nakayama cup pairing,
in the OPPOSITE variance to the inflation case: pairing the coefficient-reconciled
Hom-side *deflation* `defl α = Multiplicative.toAdd (finiteHeartHomDeflationMul C π
hπ A i hi x)` against `y ∈ Ĥ²⁻ⁱ(Γ, A)` over `Γ`, then transferring the degree-`2`
result to `Γ'` by the `C`-side inflation `tateSurjInflation π C 2`, equals the
`Γ'`-side pairing of `α = toAdd x` against the A-side *inflation*
`inflation y = finiteHeartAInflation π A i hi y`:

  `inf_C (defl α ∪_Γ y) = α ∪_{Γ'} inflation y`   (in `Ĥ²(Γ', Rep.res π C)`),

read through the degree bookkeeping `i + (2 - i) = 2`.  Composing with
`invTop_{Γ'}`/`zmodQZ` and the invariant-map inflation compatibility
`invTop_inf_eq` (consumed in the deflation-swapped orientation) then yields the
`nakayamaTateDualIso_deflation_zmodQZ_content` in one step.

PROOF ROUTE — CORRECTED (this session; mirrors the inflation-side correction
`class-formations-8-3-1-1-1-1-1-4-1-2-1-1-1-1`).  This is the general-`(i, A)`
bidegree, deflation-orientation version of the blueprint **deflation–cup identity**
`eq:finrec-infl-cup` (`ClassFieldTheory.infl_cup`, `Inflation.lean:780`), NOT
a transport of a Tate–Nakayama res/cor square.  Per `rem:finrec-inflation-lean`
(blueprint, verbatim): the inflation/deflation naturality "is **not** a transport
of a Tate–Nakayama square (the engine `tn:nakayama-tate` carries only res/cor
naturality). It is proved directly … via the deflation–cup identity
`eq:finrec-infl-cup` …".  Do NOT route through the SUBGROUP res/cor projection
formula `tn_nakayama_tate_naturality`, and do NOT introduce any
deflation↔corestriction bridge (that identity is type-incompatible and refuted;
see the notes of `class-formations-8-3-1-1-1-1-1-4-1-2-1-1-1`).  Concretely:
consume the generalized `ClassFieldTheory.infl_cup` at the Hom-coefficient
bidegree `(i, 2 - i)` (task `class-formations-8-3-1-1-1-1-1-4-1-2-1-1-2-1`, shared
with the inflation side).  Proof deferred to
`class-formations-8-3-1-1-1-1-1-4-1-3-1-1`. -/
-- blueprint.tex tn:nakayama-tate (dual form) — deflation cup-pairing projection formula across π
theorem nakayamaPairing_defl_eq (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A]
    (i : ℤ) (hi : i ≤ 0)
    (x : Multiplicative ↥(tateCohomology
        ((Rep.ihom (Rep.res π A)).obj (Rep.res π C)) i))
    (y : ↥(tateCohomology A (2 - i))) :
    (tateSurjInflation π C 2 (le_refl 2)).hom
        ((eqToHom (show tateCohomology C (i + (2 - i)) =
            tateCohomology C 2 from by norm_num)).hom
          ((nakayamaPairing C A i).hom
            (Multiplicative.toAdd (finiteHeartHomDeflationMul C π hπ A i hi x) ⊗ₜ[ℤ] y)))
      = (eqToHom (show tateCohomology (Rep.res π C) (i + (2 - i)) =
            tateCohomology (Rep.res π C) 2 from by norm_num)).hom
          ((nakayamaPairing (Rep.res π C) (Rep.res π A) i).hom
            (Multiplicative.toAdd x ⊗ₜ[ℤ]
              (finiteHeartAInflation π A i hi).hom.toAddMonoidHom y)) := by
  classical
  -- Reconcile the coefficient-reconciled Hom-side deflation with the honest surjection
  -- deflation `tateSurjDeflation` of `α' = map(resIhomIso⁻¹)(toAdd x)`; then apply the
  -- transposed general-bidegree deflation–cup identity `nakayamaPairing_defl_eq_core`.
  have hdefl : Multiplicative.toAdd (finiteHeartHomDeflationMul C π hπ A i hi x)
      = (tateSurjDeflation π hπ ((Rep.ihom A).obj C) i hi).hom
          (((tateCohomologyFunctor i).map (resIhomIso (k := ℤ) π A C).inv).hom
            (Multiplicative.toAdd x)) := rfl
  rw [hdefl]
  exact nakayamaPairing_defl_eq_core C π hπ A i hi (Multiplicative.toAdd x) y

/-! ## The `zmodQZ`-level cup/invariant content (deferred) -/

/-- **`zmodQZ`-level cup/invariant-map content of the deflation naturality**
(strictly-smaller obligation isolated by the machine-checked reduction of
`nakayamaTateDualIso_deflation_naturality`).  After the character-value unfolding
`nakayamaTateDualIso_toAddEquiv_apply` on both sides and stripping the injective
`qModAddCircleEquiv` bookkeeping, the naturality square reduces to this pure
statement about the Nakayama cup pairing and the invariant map `invTop`, read as
`ℚ/ℤ`-valued invariants via `zmodQZ`:

  `zmodQZ_{Γ}(invTop_{Γ}(defl α ∪_{Γ} y))`
    `= zmodQZ_{Γ'}(invTop_{Γ'}(α ∪_{Γ'} inflation y))`,

where `defl α = Multiplicative.toAdd (finiteHeartHomDeflationMul C π hπ A i hi x)`
is the (coefficient-reconciled) Hom-side deflation of `α = toAdd x` and
`inflation y = finiteHeartAInflation π A i hi (y)`.  All reference to
`nakayamaTateDualIso`, `CharacterModule`, and the codomain identifications has been
discharged; the remaining content is exactly (a) the general-`(i, A)` deflation–cup
projection formula `nakayamaPairing_defl_eq` (the transpose/`i ≤ 0` version of
`nakayamaPairing_inf_eq`, i.e. the bidegree-`(i, 2-i)` version of the blueprint
`eq:finrec-infl-cup` / `ClassFieldTheory.infl_cup`) and (b) the invariant-map
inflation compatibility `invTop_inf_eq` (`eq:finrec-infl-inv`), consumed in the
deflation-swapped orientation.
PER THE BLUEPRINT (`rem:finrec-inflation-lean`) THIS IS PROVED DIRECTLY FROM THE
DEFLATION–CUP IDENTITY, **not** by transporting the subgroup res/cor engine
`tn_nakayama_tate_naturality` (that route — and the deflation↔corestriction bridge
it needed — is refuted; see `class-formations-8-3-1-1-1-1-1-4-1-2-1-1-1-1` and the
notes of this file's task).
NOTE: consuming `invTop_inf_eq` requires the fundamental-class inflation relation
`eq:finrec-infl-gamma` (`inf(γ_Γ) = #ker · γ_{Γ'}`) as a hypothesis, now carried
here as the explicit `hgamma` (surjection form of `InflGammaRel`, matching the
blueprint `prop:finrec-inflation` and the sibling `invTop_inf_eq`; supplied in the
class-formation setting via `cf:inv-map`).  It is threaded through the downstream
chain (`nakayamaTateDualIso_deflation_naturality`, the Pontryagin-dual naturality)
exactly as the inflation side (`class-formations-8-3-1-1-1-1-1-4-1-2-1-1-3`) does.
Proof deferred to
`class-formations-8-3-1-1-1-1-1-4-1-3-1`. -/
-- blueprint.tex tn:nakayama-tate (dual form) + tn:cup-delta-gamma (inv) — cup/invTop content
theorem nakayamaTateDualIso_deflation_zmodQZ_content (π : Γ' →* Γ)
    (hπ : Function.Surjective π)
    (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (c' : cocycles₂ (Rep.res π C))
    (hC' : IsClassModule (Rep.res π C))
    (hγ' : IsFundamentalClass (Rep.res π C) (tateClassOfCocycle (Rep.res π C) c'))
    (hgamma : (tateSurjInflation π C 2 (le_refl 2)).hom (tateClassOfCocycle C c)
        = (Nat.card ↥π.ker) • tateClassOfCocycle (Rep.res π C) c')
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
      = zmodQZ (G := Γ') (invTop (Rep.res π C) c' hC' hγ'
        ((eqToHom (show tateCohomology (Rep.res π C) (i + (2 - i)) =
            tateCohomology (Rep.res π C) 2 from by norm_num)).hom
          ((nakayamaPairing (Rep.res π C) (Rep.res π A) i).hom
            (Multiplicative.toAdd x ⊗ₜ[ℤ]
              (finiteHeartAInflation π A i hi).hom.toAddMonoidHom y)))) := by
  classical
  -- The degree-2 class `P_Γ = defl α ∪_Γ y` on the `Γ` side (the LHS argument of
  -- the invariant map, which is `invTop_inf_eq`'s test element `x`).
  have key := invTop_inf_eq C c π hπ hC hγ c' hC' hγ' hgamma
    ((eqToHom (show tateCohomology C (i + (2 - i)) =
        tateCohomology C 2 from by norm_num)).hom
      ((nakayamaPairing C A i).hom
        (Multiplicative.toAdd (finiteHeartHomDeflationMul C π hπ A i hi x) ⊗ₜ[ℤ] y)))
  -- `key : zmodQZ_{Γ'}(invTop_{Γ'}(inf P_Γ)) = zmodQZ_{Γ}(invTop_{Γ}(P_Γ))`; the RHS
  -- of `key` is exactly the LHS of the goal, so consume it in the swapped orientation
  -- (deflation vs inflation direction) via `key.symm`.
  refine Eq.trans key.symm ?_
  refine congrArg (fun w => zmodQZ (G := Γ')
    (invTop (Rep.res π C) c' hC' hγ' w)) ?_
  -- Deflation–cup identity (`eq:finrec-infl-cup` at bidegree `(i, 2-i)`, transpose):
  -- `inf_C (defl α ∪_Γ y) = α ∪_{Γ'} inflation y` modulo degree bookkeeping.
  exact nakayamaPairing_defl_eq C π hπ A i hi x y

/-! ## The `CharacterModule`-level content lemma (proven via reduction) -/

set_option backward.isDefEq.respectTransparency.types false in
/-- **CharacterModule-level deflation naturality of `nakayamaTateDualIso`**
(the mathematical content of the deliverable, stripped of all Pontryagin-dual
bookkeeping).  For a surjection `π : Γ' ↠ Γ`, `i ≤ 0`, class module `C` on `Γ`
inflated to `Γ'`, and a `ℤ`-free f.g. `A`, the `CharacterModule`-form Nakayama–Tate
duality iso `nakayamaTateDualIso` intertwines the Hom-side deflation
`finiteHeartHomDeflationMul` with **precomposition by the A-side inflation**
`finiteHeartAInflation` on characters:

  `D_{Γ} (defl α) = (D_{Γ'} α).comp (inflation)`.

Machine-checked via the character-value lemma `nakayamaTateDualIso_toAddEquiv_apply`
on both sides plus the injective-`qModAddCircleEquiv` strip of the residual
`zmodQZ`/cup content `nakayamaTateDualIso_deflation_zmodQZ_content`. -/
-- blueprint.tex tn:nakayama-tate (dual form) + tn:cup-delta-gamma (inv) — content lemma
theorem nakayamaTateDualIso_deflation_naturality (π : Γ' →* Γ)
    (hπ : Function.Surjective π)
    (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (c' : cocycles₂ (Rep.res π C))
    (hC' : IsClassModule (Rep.res π C))
    (hγ' : IsFundamentalClass (Rep.res π C) (tateClassOfCocycle (Rep.res π C) c'))
    (hgamma : (tateSurjInflation π C 2 (le_refl 2)).hom (tateClassOfCocycle C c)
        = (Nat.card ↥π.ker) • tateClassOfCocycle (Rep.res π C) c')
    (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A]
    (i : ℤ) (hi : i ≤ 0)
    (x : Multiplicative ↥(tateCohomology
        ((Rep.ihom (Rep.res π A)).obj (Rep.res π C)) i)) :
    (nakayamaTateDualIso C c hC hγ A i).toLinearEquiv.toAddEquiv
        (Multiplicative.toAdd (finiteHeartHomDeflationMul C π hπ A i hi x))
      = ((nakayamaTateDualIso (Rep.res π C) c' hC' hγ' (Rep.res π A) i).toLinearEquiv.toAddEquiv
          (Multiplicative.toAdd x)).comp
          (finiteHeartAInflation π A i hi).hom.toAddMonoidHom := by
  classical
  -- Both sides are `CharacterModule` elements (`· →+ AddCircle 1`); test on `y`.
  refine AddMonoidHom.ext fun y => ?_
  rw [AddMonoidHom.comp_apply]
  -- Unfold both character values via the (heavy but definitional) character-value
  -- lemma; combine by `Eq.trans` with the injective-`qModAddCircleEquiv` strip of
  -- the residual `zmodQZ`/cup content (the strictly-smaller isolated obligation).
  have hL := nakayamaTateDualIso_toAddEquiv_apply C c hC hγ A i
    (Multiplicative.toAdd (finiteHeartHomDeflationMul C π hπ A i hi x)) y
  have hR := nakayamaTateDualIso_toAddEquiv_apply (Rep.res π C) c' hC' hγ' (Rep.res π A) i
    (Multiplicative.toAdd x) ((finiteHeartAInflation π A i hi).hom.toAddMonoidHom y)
  exact hL.trans ((congrArg qModAddCircleEquiv
    (nakayamaTateDualIso_deflation_zmodQZ_content C c π hπ hC hγ c' hC' hγ' hgamma
      A i hi x y)).trans
      hR.symm)

/-! ## The main deliverable (proven via reduction) -/

/-- **Nonpos-degree change-of-quotient (deflation / inflation-dual) naturality of
the finite heart** (`tn:nakayama-tate` dual form, `i ≤ 0`).  For a surjection
`π : Γ' ↠ Γ`, `i ≤ 0`, a class module `C` on `Γ` (with fundamental cocycle `c`)
inflated to `Γ'` (with its own fundamental cocycle `c'`), and a `ℤ`-free f.g. `A`
on `Γ` inflated to `Γ'`, the finite-group Nakayama–Tate Pontryagin heart
equivalences intertwine the Hom-side **deflation** with the Pontryagin dual of the
A-side **inflation**:

  `nakayamaTatePontryaginEquiv_{Γ} ∘ finiteHeartHomDeflationMul`
    `= PontryaginDual.map (finiteHeartAInflationCMH) ∘ nakayamaTatePontryaginEquiv_{Γ'}`.

Both `[Module.Free ℤ A]` and `[Module.Finite ℤ A]` are carried exactly.  This is the
transpose (opposite variances, opposite degree regime) of the `i ≥ 2` tool
`nakayamaTatePontryaginEquiv_inflation_naturality`, and is the `i ≤ 0` cofinal
factor consumed by the relative-NT naturality thread. -/
-- blueprint.tex tn:nakayama-tate (dual form) + foundations:inf-res (Prop. 1.29)
theorem nakayamaTatePontryaginEquiv_deflation_naturality (π : Γ' →* Γ)
    (hπ : Function.Surjective π)
    (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (c' : cocycles₂ (Rep.res π C))
    (hC' : IsClassModule (Rep.res π C))
    (hγ' : IsFundamentalClass (Rep.res π C) (tateClassOfCocycle (Rep.res π C) c'))
    (hgamma : (tateSurjInflation π C 2 (le_refl 2)).hom (tateClassOfCocycle C c)
        = (Nat.card ↥π.ker) • tateClassOfCocycle (Rep.res π C) c')
    (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A]
    (i : ℤ) (hi : i ≤ 0)
    (x : Multiplicative ↥(tateCohomology
        ((Rep.ihom (Rep.res π A)).obj (Rep.res π C)) i)) :
    nakayamaTatePontryaginEquiv C c hC hγ A i
        (finiteHeartHomDeflationMul C π hπ A i hi x)
      = PontryaginDual.map (finiteHeartAInflationCMH π A i hi)
          (nakayamaTatePontryaginEquiv (Rep.res π C) c' hC' hγ' (Rep.res π A) i x) := by
  classical
  -- Both A-side Tate layers are finite (needed for `characterModulePontryaginDualEquiv`).
  have hfin : Finite ↥(tateCohomology A (2 - i)) :=
    (tn_nakayama_tate_finite C c hC hγ A i).2
  have hfin' : Finite ↥(tateCohomology (Rep.res π A) (2 - i)) :=
    (tn_nakayama_tate_finite (Rep.res π C) c' hC' hγ' (Rep.res π A) i).2
  -- The A-side inflation as an additive-group hom on the Tate layers.
  set g : ↥(tateCohomology A (2 - i)) →+
      ↥(tateCohomology (Rep.res π A) (2 - i)) :=
    (finiteHeartAInflation π A i hi).hom.toAddMonoidHom with hg
  -- Unfold `nakayamaTatePontryaginEquiv` on both sides through its definitional
  -- factorisation `characterModulePontryaginDualEquiv ∘ (ofAdd ∘ nakayamaTateDualIso)`.
  rw [nakayamaTatePontryaginEquiv_apply_eq_characterModule,
    nakayamaTatePontryaginEquiv_apply_eq_characterModule]
  -- The bundled inflation continuous hom is `multiplicativeCtsHom g` (same underlying
  -- monoid hom, continuity automatic on discrete layers).
  rw [show finiteHeartAInflationCMH π A i hi = multiplicativeCtsHom g from
    ContinuousMonoidHom.ext fun _ => by
      rw [finiteHeartAInflationCMH, ContinuousCohomology.layerHomToMulCont_apply]; rfl]
  -- Tautological naturality of the finite Pontryagin bridge: move `PontryaginDual.map`
  -- across `characterModulePontryaginDualEquiv` to precomposition by `g` on characters.
  rw [← characterModulePontryaginDualEquiv_naturality g
    ((nakayamaTateDualIso (Rep.res π C) c' hC' hγ' (Rep.res π A) i).toLinearEquiv.toAddEquiv
      (Multiplicative.toAdd x))]
  -- Both sides are now `characterModulePontryaginDualEquiv _ (ofAdd (…))`; the equiv is
  -- injective, so the goal reduces to the CharacterModule-level content lemma.
  exact congrArg (characterModulePontryaginDualEquiv _)
    (congrArg Multiplicative.ofAdd
      (nakayamaTateDualIso_deflation_naturality C c π hπ hC hγ c' hC' hγ' hgamma A i hi x))

end ClassFieldTheory
