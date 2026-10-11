/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationCupProjectionGenuineDecoupled


/-!
# The `(0, 2)` base slot of the DECOUPLED genuine deflation–cup predicate

This module discharges the base slot
`deflCupGenuine'_base : DeflCupGenuineAt' π hπ 0 2`
of the decoupled genuine deflation–cup predicate `DeflCupGenuineAt'`
(`DeflationCupProjectionGenuineDecoupled.lean`).

Unlike the coupled base `deflCupGenuine_base`
(`DeflationCupProjectionGenuine.lean`, uniform in a single `Γ`-module `A` shared
across both cup slots), this base is stated over an **independent** genuine first
slot `(B, Bbar, χ)`, an independent inflated second slot `A`, a genuine target
`(D, Dbar, chiD)`, and a **general pairing** `phibar : Bbar ⊗ A ⟶ Dbar` /
`φ' : B ⊗ res π A ⟶ D` linked by the fixed-layer pairing-compatibility datum
`hcompat`.  It therefore supersedes the coupled base: once it lands, the coupled
base is no longer on the critical path (its retirement is handled by the re-scope
task `-4`).

## Route

The proof descends from `ClassFieldTheory.infl_cup`
(`FiniteReciprocity/Inflation.lean`, already general in the deflated `Γ'`-module
`B` but stated with the trivial `ℤ`-pairing and the `Ĥ⁰` degree-`0` Tate slot),
via the profinite deflation–cup core `ContinuousCohomology.tateCup_deflation_cup`
(`ProfiniteCup/Basic.lean`, `prop:profinite-cup-deflation-cup`), which is general
in **both** cup slots and carries the general fixed-layer pairing through
`tensorCoeff ≫ fixedRepMap φ'`.  The genuine output inflation
`RelativeInflation.tateInflation π.ker D 2` is reconciled with the core's
`tateInf` via `tateInflation_hom_eq_tateInf_hom`
(`DeflationCupProjectionGenuine.lean`), and the general pairing is reconciled via
the pairing-compatibility datum `hcompat` and the fixed-layer bridge
`evalPairing_genuineFixed_bridge`.

Source anchors: `blueprint.tex eq:finrec-infl-cup`, `rem:finrec-inflation-lean`,
`tn:nakayama-tate` (dual form), `cf:inv-map` (ii).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology
open TateCohomology TateCohomology ClassFieldTheory ContinuousCohomology groupCohomology

namespace ClassFieldTheory

/-- Mathlib's `tateCohomology` needs `Fintype`; the binders here are `[Finite _]`. Replaces
port-source's file-level `attribute [local instance] Fintype.ofFinite` (rule 1). -/
noncomputable local instance instFintypeOfFiniteDeflationCupProjectionGenuineDecoupledBase
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]
  [DecidableEq Γ'] [DecidableEq Γ]

-- blueprint.tex foundations:tate-def (Def. 1.11) — Fintype-instance transport of Ĥⁿ≅Hⁿ
/-- **Instance-transport of the `Ĥⁿ ≅ Hⁿ` comparison iso across `Subsingleton`-equal
`Fintype G` instances.**  `tateCohomology A n` depends on the ambient
`Fintype G` instance (through the norm map), whereas `groupCohomology A n` does not.
Hence for two `Subsingleton`-equal instances `i j : Fintype G` the two comparison
isos `tateCohomologyIsoGroupCohomology` land in the *same* `groupCohomology A n`
codomain and agree after transporting the source class through the `eqToHom` cast
`Ĥⁿ_i ≅ Ĥⁿ_j`.  Proof: `Subsingleton.elim` makes `i = j`, then `cases` substitutes
and the `eqToHom` collapses.  This is the reusable resolution of the
`Fintype (Γ' ⧸ π.ker)` instance diamond (predicate binder vs. the derived quotient
instance baked by `tateInf`/`tateInflation`) that blocks the output-inflation step of
`deflCupGenuine'_base`. -/
-- Finite refactor (FACT-1): after the `[Fintype G] → [Finite G]` migration,
-- `TateCohomology.tateCohomology`/`tateCohomologyIsoGroupCohomology` no longer depend on
-- any `Fintype G` instance (only on the subsingleton `[Finite G]`), so the two-instance
-- transport this lemma once performed is now the identity. The explicit `(i j : Fintype G)`
-- arguments are retained (unused) so downstream call sites need no change.
theorem tateCohomologyIsoGroupCohomology_fintype_hom_transport {k G : Type}
    [CommRing k] [Group G] [Finite G] (_i _j : Fintype G) (A : Rep k G) (n : ℕ) [NeZero n]
    (z : @tateCohomology k G _ _ (Fintype.ofFinite G) A (n : ℤ)) :
    (TateCohomology.tateCohomologyIsoGroupCohomology A n).hom z
      = (TateCohomology.tateCohomologyIsoGroupCohomology A n).hom
          ((eqToHom (rfl :
              @tateCohomology k G _ _ (Fintype.ofFinite G) A (n : ℤ)
                = @tateCohomology k G _ _ (Fintype.ofFinite G) A (n : ℤ))).hom z) := by
  simp

-- blueprint.tex cup:tate (Def.) — Fintype-instance transport of a Tate cocycle class
/-- **Instance-transport of a Tate cocycle class across `Subsingleton`-equal `Fintype G`
instances.**  `groupCohomology.tateCocycleClass B q y hy` lives in `TateCohomology.tateCohomology`,
which depends on the ambient `Fintype G` instance.  For two `Subsingleton`-equal
instances `i j : Fintype G`, the class built at `i` transports across the `eqToHom`
cast `Ĥ_i ≅ Ĥ_j` to the class built at `j`.  Proof: `Subsingleton.elim` collapses the
instances, then the `eqToHom` is the identity.  Companion of
`tateCohomologyIsoGroupCohomology_fintype_hom_transport`, consumed by
`deflGenuine_output_inflation_tateCocycleClass` to move the derived-instance transport
produced by `deflGenuine_output_inflation` back to a cocycle class that
`tateInf_tateCocycleClass` accepts. -/
-- Finite refactor (FACT-1): as above, `tateCocycleClass` no longer depends on a
-- `Fintype G` instance, so the transport `h` is between identical types and the
-- `eqToHom` is the identity.
theorem tateCocycleClass_fintype_transport {k G : Type} [CommRing k] [Group G] [Finite G]
    (_i _j : Fintype G) (A : Rep k G) (q : ℕ) [NeZero q]
    (y : (Fin q → G) → A) (hy : inhomogeneousCochains.d A q y = 0)
    (h : @tateCohomology k G _ _ (Fintype.ofFinite G) A (q : ℤ)
        = @tateCohomology k G _ _ (Fintype.ofFinite G) A (q : ℤ)) :
    (eqToHom h).hom (groupCohomology.tateCocycleClass A q y hy)
      = groupCohomology.tateCocycleClass A q y hy := by
  simp

-- blueprint.tex foundations:inf (Def. 1.15) — output-inflation bridge, predicate-binder instance
omit [Finite Γ] [DecidableEq Γ'] [DecidableEq Γ] in
-- `hπ` is part of the port-source statement (rule 5) but unused by the proof.
set_option linter.unusedVariables false in
/-- **Output-inflation bridge (predicate-binder form).**  The genuine-fine relative
Tate inflation `RelativeInflation.tateInflation π.ker M n` and the profinite normal-
subgroup Tate inflation `ContinuousCohomology.tateInf M π.ker (n : ℤ)` agree, *both*
read at the ambient explicit `[Finite (Γ' ⧸ π.ker)]` binder instance.  This is the
call-site restatement of `tateInflation_hom_eq_tateInf_hom` in a context that
carries the explicit `[Finite (Γ' ⧸ π.ker)]` binder of `DeflCupGenuineAt'` — so
both its LHS `tateInflation` and its RHS `tateInf` are forced onto that single
binder instance, dissolving the `Fintype (Γ' ⧸ π.ker)` diamond that blocked the
output-inflation step of `deflCupGenuine'_base`.  The `tateCohomologyIsoGroupCohomology`
instance-transport lemma is what lets the underlying reconciliation see through the
binder-vs-derived instance gap. -/
theorem deflGenuine_output_inflation (π : Γ' →* Γ) (hπ : Function.Surjective π)
    [Finite (Γ' ⧸ π.ker)] (M : Rep ℤ Γ') (n : ℕ) [NeZero n]
    (z : tateCohomology (Rep.quotientToInvariants M π.ker) (n : ℤ)) :
    (RelativeInflation.tateInflation π.ker M n).hom z
      = (ContinuousCohomology.tateInf M π.ker (n : ℤ)
          (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n))).hom
            ((eqToHom (show tateCohomology (Rep.quotientToInvariants M π.ker) (n : ℤ)
                = (@tateCohomologyFunctor ℤ (Γ' ⧸ π.ker) _ _
                    _ (n : ℤ)).obj
                    (Rep.quotientToInvariants M π.ker)
                from rfl)).hom z) := by
  -- Unfold both inflations to the ordinary `inf`/`infNatTrans` sandwiched between
  -- comparison isos.  The outer `(isoGC M n).inv` and the middle ordinary inflation
  -- are defeq on both sides; the only residual is the INNER comparison iso
  -- `(isoGC (Rep.quotientToInvariants M π.ker) n)` read at the binder vs. the derived quotient
  -- `Fintype` instance, which is discharged by the instance-transport lemma.
  simp only [RelativeInflation.tateInflation, RelativeInflation.inflation,
    ContinuousCohomology.tateInf, Int.toNat_natCast, eqToHom_refl, Category.id_comp,
    Category.comp_id, ModuleCat.comp_apply]
  exact congrArg
    (fun a => (TateCohomology.tateCohomologyIsoGroupCohomology M n).inv.hom
      ((TateCohomology.inf M π.ker n).hom a))
    (tateCohomologyIsoGroupCohomology_fintype_hom_transport
      (Fintype.ofFinite _) (Fintype.ofFinite _) (Rep.quotientToInvariants M π.ker) n z)

-- blueprint.tex foundations:inf (Def. 1.15) — output-inflation on a degree-2 cocycle class
omit [Finite Γ] [DecidableEq Γ'] [DecidableEq Γ] in
/-- **Output-inflation bridge on a degree-`2` cocycle class (call-site form).**
The genuine-fine relative Tate inflation `RelativeInflation.tateInflation π.ker M`,
read at the ambient degree `(0 + 2).toNat` (the form produced by the `(0, 2)`-cup at
the call site of `deflCupGenuine'_base`), sends the fixed-layer cocycle class
`tateCocycleClass (Rep.quotientToInvariants M π.ker) 2 y hy` to the inflated cocycle class
`tateCocycleClass M 2 (infCochain M π.ker 2 y)`.  This combines
`deflGenuine_output_inflation` (which dissolves the `Fintype (Γ' ⧸ π.ker)` diamond)
with `ContinuousCohomology.tateInf_tateCocycleClass`.  Crucially the class argument is
provided *explicitly* as `tateCocycleClass (Rep.quotientToInvariants M π.ker) 2 y hy` (whose type
is at the literal degree `2`, defeq to `↑((0 + 2).toNat)`), so its LHS matches the
`deflCupGenuine'_base` goal subterm syntactically — sidestepping the degree-cast
`rw`-matching failure recorded in the task notes. -/
theorem deflGenuine_output_inflation_tateCocycleClass
    (π : Γ' →* Γ) (hπ : Function.Surjective π) [Finite (Γ' ⧸ π.ker)]
    [NeZero ((0 : ℤ) + 2).toNat]
    (M : Rep ℤ Γ') (y : (Fin 2 → Γ' ⧸ π.ker) → (Rep.quotientToInvariants M π.ker))
    (hy : inhomogeneousCochains.d (Rep.quotientToInvariants M π.ker) 2 y = 0) :
    (RelativeInflation.tateInflation π.ker M ((0 : ℤ) + 2).toNat).hom
        (groupCohomology.tateCocycleClass (Rep.quotientToInvariants M π.ker) 2 y hy)
      = groupCohomology.tateCocycleClass M 2 (ContinuousCohomology.infCochain M π.ker 2 y)
          (ContinuousCohomology.infCochain_isCocycle M π.ker 2 y hy) := by
  -- Normalise the output-inflation degree `(0 + 2).toNat` to the literal `2`
  -- (defeq) so the class degree and the inflation degree agree syntactically.
  change (RelativeInflation.tateInflation π.ker M 2).hom
      (groupCohomology.tateCocycleClass (Rep.quotientToInvariants M π.ker) 2 y hy) = _
  rw [deflGenuine_output_inflation π hπ M 2
    (groupCohomology.tateCocycleClass (Rep.quotientToInvariants M π.ker) 2 y hy)]
  -- The residual `tateInf` is applied to the derived-instance transport of the
  -- binder-instance cocycle class; transport it back to a cocycle class, then apply
  -- `tateInf_tateCocycleClass`.
  rw [tateCocycleClass_fintype_transport (Fintype.ofFinite _) (Fintype.ofFinite _)
    (Rep.quotientToInvariants M π.ker) 2 y hy]
  exact ContinuousCohomology.tateInf_tateCocycleClass M π.ker 2 (by decide) y hy

-- blueprint.tex foundations:inf (Def. 1.15) — surjective inflation on a degree-2 cocycle class
omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- **Surjective inflation on a degree-`2` cocycle class (call-site form).**
`tateSurjInflation_tateCocycleClass_gen` at `n = 2`, stated at the integer literal degree
`2` that the `(0, 2)`-cup produces in `deflCupGenuine'_base` (the general lemma reads the
degree as the cast `((2 : ℕ) : ℤ)`, which keyed `rw` does not match against `2`). -/
theorem tateSurjInflation_two_tateCocycleClass (π : Γ' →* Γ) (M : Rep ℤ Γ)
    (y : (Fin 2 → Γ) → M) (hy : inhomogeneousCochains.d M 2 y = 0) :
    (tateSurjInflation π M 2 (le_refl 2)).hom (groupCohomology.tateCocycleClass M 2 y hy)
      = groupCohomology.tateCocycleClass (Rep.res π M) 2
          (groupCohomology.pull π (𝟙 (Rep.res π M)) 2 y)
          (groupCohomology.d_pull_eq_zero π (𝟙 (Rep.res π M)) 2 y hy) :=
  tateSurjInflation_tateCocycleClass_gen π M 2 le_rfl y hy

-- blueprint.tex cup:tate-explicit (p = 0 branch) — explicit `(0, 2)` cup on cocycle classes
/-- **Explicit `(0, 2)` cup (call-site form).**  `groupCohomology.tateCup_explicit_p0` at `q = 2`,
stated at the integer literal second-slot degree `2` of the `(0, 2)`-cup in
`deflCupGenuine'_base` (the general lemma reads it as the cast `((2 : ℕ) : ℤ)`, which keyed
`rw` does not match against `2`), with the output class written as a `tateCocycleClass`. -/
theorem tateCup_explicit_p0_two {k G : Type} [CommRing k] [Group G] [Finite G]
    (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) (x : A.ρ.invariants)
    (y : (Fin 2 → G) → B) (hy : inhomogeneousCochains.d B 2 y = 0) :
    (groupCohomology.tateCup (k := k) (G := G) A B C φ 0 2).hom
        (groupCohomology.tateH0Class A x ⊗ₜ[k] groupCohomology.tateCocycleClass B 2 y hy) =
      haveI : NeZero (0 + 2) := ⟨by decide⟩
      have hcocycle : inhomogeneousCochains.d C (0 + 2)
          (fun g => φ.hom (groupCohomology.cupCochain A B 0 2 (fun _ => (x : A)) y g)) = 0 := by
        have hx0 : (inhomogeneousCochains.d A 0).hom (fun _ => (x : A)) = 0 := by
          ext g
          simp [inhomogeneousCochains.d, x.2 (g 0), Pi.zero_apply (M := fun _ => A)]
        exact groupCohomology.d_cochain_comp_eq_zero φ _
          (groupCohomology.cupCochain_cocycle A B 0 2 (fun _ => (x : A)) y hx0 hy)
      (eqToHom (congrArg (tateCohomology C)
          (by norm_num : ((0 + 2 : ℕ) : ℤ) = (0 : ℤ) + 2))).hom
        (groupCohomology.tateCocycleClass C (0 + 2)
          (fun g => φ.hom (groupCohomology.cupCochain A B 0 2 (fun _ => (x : A)) y g)) hcocycle) :=
  groupCohomology.tateCup_explicit_p0 A B C φ x 2 y hy

-- blueprint.tex foundations:conj (Prop. 1.18) -- degree-0 inv companion of the compatible-pair iso
/-- **Inverse-direction degree-`0` companion of the compatible-pair Tate iso on an
`H0` class.**  The inverse `(tateCohomologyIsoOfCompatiblePair e phi 0).inv` sends
the invariant class `tateH0Class A y` back to `tateH0Class B x`, whenever the
invariant representatives are matched by the coefficient iso (`(y : A.V) = phi.hom x`).
This is the `.inv` restatement of `tateCohomologyIsoOfCompatiblePair_hom_tateH0Class`
(`DeflationCupProjection.lean`), obtained by `Iso.inv_hom_id`.  It is the reusable
degree-`0` LHS-first-factor conversion consumed by `deflCupGenuine'_base`: after
`deflation_tateH0Class`, the deflated genuine class appears as
`(isoOCP chi 0).inv (tateH0Class (Rep.quotientToInvariants B pi.ker) (invariantsInclToFixed x0))`,
which this lemma turns into `tateH0Class Bbar xbar` for the chi-matched invariant. -/
theorem tateCohomologyIsoOfCompatiblePair_inv_tateH0Class
    {k : Type} {H1 H2 : Type} [CommRing k] [Group H1] [Group H2] [Finite H1] [Finite H2]
    (e : H1 ≃* H2) {A : Rep k H1} {B : Rep k H2}
    (φ : Rep.res e.toMonoidHom B ≅ A) (x : B.ρ.invariants) (y : A.ρ.invariants)
    (hy : (y : A.V) = φ.hom.hom (x : B.V)) :
    (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ 0).inv
        (groupCohomology.tateH0Class A y)
      = groupCohomology.tateH0Class B x := by
  have h := tateCohomologyIsoOfCompatiblePair_hom_tateH0Class e φ x y hy
  exact (congrArg
      (fun t => (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ 0).inv t) h).symm.trans
    (Iso.hom_inv_id_apply (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ 0)
      (groupCohomology.tateH0Class B x))

-- blueprint.tex foundations:conj — invariant matched across a compatible-pair coefficient iso
/-- **Existence of a matched invariant across a compatible-pair coefficient iso.**
For a group isomorphism `e : H₁ ≃* H₂` and a coefficient iso
`φ : Rep.res e B ≅ A` (`A` over `H₁`, `B` over `H₂`), every `H₁`-invariant
`y : A.ρ.invariants` is the `φ.hom`-image of an `H₂`-invariant `x : B.ρ.invariants`.
Take `x := φ.inv.hom y`: it is `Rep.res e B`-invariant because Rep morphisms
commute with the action (`Rep.hom_comm_apply`), hence `B`-invariant since `e` is
onto `H₂`; and `φ.hom (φ.inv y) = y` by `Iso.inv_hom_id`.  This supplies the
χ-matched invariant `x̄ : Bbar.ρ.invariants` consumed (with
`tateCohomologyIsoOfCompatiblePair_inv_tateH0Class`) by `deflCupGenuine'_base`. -/
theorem exists_invariant_of_compatiblePair
    {k : Type} {H₁ H₂ : Type} [CommRing k] [Group H₁] [Group H₂]
    (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (y : A.ρ.invariants) :
    ∃ x : B.ρ.invariants, (y : A.V) = φ.hom.hom (x : B.V) := by
  refine ⟨⟨φ.inv.hom (y : A.V), ?_⟩, ?_⟩
  · intro g
    obtain ⟨h, rfl⟩ := e.surjective g
    have hcomm := Rep.hom_comm_apply φ.inv h (y : A.V)
    -- `(Rep.res e B).ρ h = B.ρ (e h)` definitionally; rewrite via `hcomm` then invariance of `y`
    have : B.ρ (e h) (φ.inv.hom (y : A.V)) = φ.inv.hom (A.ρ h (y : A.V)) := hcomm.symm
    rw [this, y.2 h]
  · have h := Iso.inv_hom_id_apply φ (y : A.V)
    exact h.symm

-- blueprint.tex foundations:conj — degree-`0` inner-factor conversion (derived quotient Fintype)
omit [Finite Γ'] [DecidableEq Γ'] [DecidableEq Γ] in
/-- **Inner-factor conversion for the genuine-deflation goal (derived-instance form).**
This is `tateCohomologyIsoOfCompatiblePair_inv_tateH0Class` specialised to the
compatible pair `(kerQuotEquiv π hπ, χ)` at degree `0`, but stated in a context
**without** an explicit `[Finite (Γ' ⧸ π.ker)]` binder.  It therefore bakes the
same *derived* `Fintype (Γ' ⧸ π.ker)` instance (synthesised from `[Finite Γ']`)
that `genuineDeflation` bakes at its own definition site — resolving the instance
diamond that blocked rewriting the LHS first factor of `deflCupGenuine'_base`:
inside that theorem the explicit `[Finite (Γ' ⧸ π.ker)]` binder shadows the
derived one, so a locally-built equation carries the wrong (though
`Subsingleton`-equal) instance and fails to match `rw`. -/
theorem deflGenuine_inner_factor {k : Type} [CommRing k]
    (π : Γ' →* Γ) (hπ : Function.Surjective π)
    {Abar : Rep k (Γ' ⧸ π.ker)} {Bbar : Rep k Γ}
    (φ : Rep.res (kerQuotEquiv π hπ).toMonoidHom Bbar ≅ Abar) (y : Abar.ρ.invariants) :
    (TateCohomology.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ) φ 0).inv
        (groupCohomology.tateH0Class Abar y)
      = groupCohomology.tateH0Class Bbar
          (Classical.choose (exists_invariant_of_compatiblePair (kerQuotEquiv π hπ) φ y)) :=
  tateCohomologyIsoOfCompatiblePair_inv_tateH0Class (kerQuotEquiv π hπ) φ
    (Classical.choose (exists_invariant_of_compatiblePair (kerQuotEquiv π hπ) φ y)) y
    (Classical.choose_spec (exists_invariant_of_compatiblePair (kerQuotEquiv π hπ) φ y))

-- blueprint.tex eq:finrec-infl-cup — pointwise cochain identity of the `(0, 2)` base slot
omit [Finite Γ'] [Finite Γ] [DecidableEq Γ'] [DecidableEq Γ] in
-- Upstream seam (dashboard/annotations.json `::upstream::`): `hcompat`'s two sides are typed
-- over `res e Bbar ⊗ res e A` vs `res e (Bbar ⊗ A)`, defeq only through Mathlib's monoidal
-- structure on `Rep.res`; `pull`/`resFixedTrivIso` are consumed through their apply lemmas.
/-- **Cochain core of the base slot `(0, 2)`.**  For the `χ`-matched invariant `xbar` of
`x₀` (`hxbar_def`, the choice made by `exists_invariant_of_compatiblePair`) and any
`2`-cochain `yc`, the inflation of the `chiD`-transported downstairs cup cochain
`phibar ∘ (xbar ∪ yc)` is the upstairs cup cochain `φ' ∘ (x₀ ∪ pull yc)`.  The
`infCochain`/`pull` scaffolding and both degree-`(0, 2)` cups are collapsed
(`pairing_cupCochain_zero`/`leftCupHom`), leaving the fixed-layer pairing identity `hcompat`.
Extracted from `deflCupGenuine'_base` (long-proof rule). -/
-- Long proof (≈60 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly: one `funext`, the quotient relabel `hg`, two cup collapses,
--   then the pairing reconciliation through `hcompat`; six of the lines are the `Module ℤ` pins
--   (`hV2` vs `AddCommGroup.toIntModule`, BUMP.md §A.1), an rc3 Mathlib design point.
-- * Extract / fix a construction?  This proof *is* the extraction from `deflCupGenuine'_base`
--   (which was > 100 lines).  `hg` (`kerQuotEquiv π hπ ∘ mk' = π`) is four lines and local.
-- * Suboptimal or circular?  No: a straight cochain-level computation.
theorem deflCupGenuine'_base_cochain_eq (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (B : Rep ℤ Γ') (Bbar : Rep ℤ Γ)
    (χ : Rep.res (kerQuotEquiv π hπ).toMonoidHom Bbar ≅ Rep.quotientToInvariants B π.ker)
    (A : Rep ℤ Γ) (D : Rep ℤ Γ') (Dbar : Rep ℤ Γ)
    (chiD : Rep.res (kerQuotEquiv π hπ).toMonoidHom Dbar ≅ Rep.quotientToInvariants D π.ker)
    (phibar : Bbar ⊗ A ⟶ Dbar) (φ' : B ⊗ Rep.res π A ⟶ D)
    (hcompat :
      MonoidalCategory.tensorHom χ.hom
          (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A).hom
        ≫ ContinuousCohomology.tensorCoeff B (Rep.res π A) π.ker
        ≫ ContinuousCohomology.fixedRepMap (B ⊗ Rep.res π A) D φ' π.ker
      = (Rep.resFunctor (kerQuotEquiv π hπ).toMonoidHom).map phibar ≫ chiD.hom)
    (x₀ : B.ρ.invariants) (xbar : Bbar.ρ.invariants)
    (hxbar_def : xbar = Classical.choose
      (exists_invariant_of_compatiblePair (kerQuotEquiv π hπ) χ
        (ContinuousCohomology.invariantsInclToFixed B π.ker x₀)))
    (yc : (Fin 2 → Γ) → A) :
    ContinuousCohomology.infCochain D π.ker 2
        (groupCohomology.pull (kerQuotEquiv π hπ).toMonoidHom chiD.hom 2 fun g =>
          phibar.hom (((groupCohomology.cupCochain Bbar A 0 2) fun _ => (xbar : Bbar)) yc g))
      = fun g => φ'.hom (((groupCohomology.cupCochain B (Rep.res π A) 0 2) fun _ => (x₀ : B))
          (groupCohomology.pull π (𝟙 (Rep.res π A)) 2 yc) g) := by
  -- **Machine-checked reduction.**  Reduce the degree-`2` inflated-cup cochain
  -- identity, pointwise, to a single *fixed-layer scalar pairing* identity.  The
  -- cochain scaffolding is discharged here: `infCochain`/`pull` are unfolded, the
  -- quotient labels `e [g i] = π (g i)` are relabelled, and BOTH degree-`(0,2)`
  -- cup cochains are collapsed through `pairing_cupCochain_zero`/`leftCupHom`.
  funext g
  simp only [ContinuousCohomology.infCochain]
  rw [groupCohomology.pull_apply]
  -- Relabel the quotient group elements `e [g i] = π (g i)`.
  have hg : (fun i => (kerQuotEquiv π hπ).toMonoidHom
        (QuotientGroup.mk' π.ker (g i))) = (fun i => π (g i)) := by
    funext i
    rw [QuotientGroup.mk'_apply]
    exact kerQuotEquiv_mk π hπ (g i)
  rw [hg]
  -- Collapse the `p = 0` cups through the pairings on both sides.
  rw [groupCohomology.pairing_cupCochain_zero, groupCohomology.leftCupHom_hom_apply,
    groupCohomology.pairing_cupCochain_zero, groupCohomology.leftCupHom_hom_apply,
    groupCohomology.pull_apply]
  -- Remaining, strictly-smaller obligation (no cochains/cups left): the pointwise
  -- fixed-layer pairing reconciliation `quotientToInvariants_lift ∘ chiD ∘ phibar`
  -- on `xbar ⊗ w` equals `φ'` on `x₀ ⊗ w`, via `hcompat` + the χ-match
  -- `χ.hom xbar = invariantsInclToFixed x₀`.
  -- The χ-match: the underlying vector of `χ.hom xbar` in `fixedRep B π.ker` is `x₀`.
  have hspec := Classical.choose_spec (exists_invariant_of_compatiblePair
    (kerQuotEquiv π hπ) χ (ContinuousCohomology.invariantsInclToFixed B π.ker x₀))
  rw [← hxbar_def] at hspec
  -- Fold the goal's LHS `chiD.hom (phibar t)` into the composite morphism
  -- `((resFunctor e).map phibar ≫ chiD.hom) t`, keeping the goal's own tensor `t`.
  have hres : ∀ z : (Bbar ⊗ A : Rep ℤ Γ),
      ((Rep.resFunctor (kerQuotEquiv π hπ).toMonoidHom).map phibar) z = phibar z :=
    fun _ => rfl
  simp only [Representation.IntertwiningMap.toLinearMap_apply]
  rw [← hres, ← Rep.comp_apply, ← hcompat]
  -- Peeling the tensor factors below re-synthesises `Module ℤ` on the `res`/`fixedRep`
  -- carriers; the `⊗ₜ` elaborator defaults to `AddCommGroup.toIntModule`, which is only
  -- propositionally (not definitionally) equal to each `Rep`'s structure field `hV2`.
  -- Pin every carrier's `Module ℤ` to its `hV2`/submodule instance to kill the diamond.
  let : Module ℤ ↑(Rep.quotientToInvariants B π.ker) :=
    (Rep.quotientToInvariants B π.ker).hV2
  let : Module ℤ ↑(Rep.quotientToInvariants (Rep.res π A) π.ker) :=
    (Rep.quotientToInvariants (Rep.res π A) π.ker).hV2
  let : Module ℤ ↑(Rep.res (kerQuotEquiv π hπ).toMonoidHom Bbar) :=
    (Rep.res (kerQuotEquiv π hπ).toMonoidHom Bbar).hV2
  let : Module ℤ ↑(Rep.res (kerQuotEquiv π hπ).toMonoidHom A) :=
    (Rep.res (kerQuotEquiv π hπ).toMonoidHom A).hV2
  let : Module ℤ ↑D := D.hV2
  let : Module ℤ ↥(Representation.invariants (MonoidHom.comp D.ρ π.ker.subtype)) :=
    (Representation.invariants (MonoidHom.comp D.ρ π.ker.subtype)).module
  -- only the first `Rep.comp_apply` and `tensor_apply` need `erw`: the element is typed over
  -- `res e (Bbar ⊗ A)`, the composite out of `res e Bbar ⊗ res e A` (`hcompat`); annotated
  -- `upstream` in dashboard/annotations.json (`::erw=::deflCupGenuine'_base_cochain_eq`, `::1`).
  erw [Rep.comp_apply]
  rw [Rep.comp_apply]
  erw [Representation.IntertwiningMap.tensor_apply]
  rw [← hspec]
  have hqf : ∀ Z : ↑(Rep.quotientToInvariants (B ⊗ Rep.res π A) π.ker),
      (Rep.Hom.hom (Rep.ofHom (D.ρ.quotientToInvariants_lift π.ker)))
          ((ConcreteCategory.hom (fixedRepMap (B ⊗ Rep.res π A) D φ' π.ker)) Z)
        = (Rep.Hom.hom φ') (Z : ↑(B ⊗ Rep.res π A)) := fun _ => rfl
  rw [hqf, tensorCoeff_hom_apply_tmul, Rep.id_apply, resFixedTrivIso_hom_hom_apply]
  rfl

-- blueprint.tex eq:finrec-infl-cup — DECOUPLED genuine deflation–cup base slot `(0, 2)`
omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- **Base slot `DeflCupGenuineAt' π hπ 0 2`.**  The decoupled genuine
deflation–cup projection identity at bidegree `(0, 2)` with the general pairing.
This is the decoupled, general-`B`/general-pairing analogue of the coupled base
`deflCupGenuine_base` and of the non-genuine `inflCupProj_gen`
(`DeflationCupProjection.lean`); it descends from
`ClassFieldTheory.infl_cup` via the profinite deflation–cup core
`ContinuousCohomology.tateCup_deflation_cup`, reconciling the genuine output
inflation `RelativeInflation.tateInflation π.ker D 2` with the core's `tateInf`
(`tateInflation_hom_eq_tateInf_hom`) and the general pairing with the fixed-layer
bridge (`evalPairing_genuineFixed_bridge`, `hcompat`).

The pointwise cochain core is `deflCupGenuine'_base_cochain_eq`. -/
-- Long proof (≈45 lines, half comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  It is a linear chain of API rewrites (representatives, deflation
--   of an `H⁰` class, explicit `(0, 2)` cups on both sides, compatible-pair transport, output
--   inflation), each one line plus its comment.
-- * Extract / fix a construction?  Done: the cochain core is `deflCupGenuine'_base_cochain_eq`,
--   and `genuineDeflation` is tagged `@[implicit_reducible]` (transparent composite).
-- * Suboptimal or circular?  No.
theorem deflCupGenuine'_base (π : Γ' →* Γ) (hπ : Function.Surjective π)
    [Finite (Γ' ⧸ π.ker)] :
    DeflCupGenuineAt' π hπ 0 2 (le_refl 0) (le_refl 2) (by norm_num) := by
  intro B Bbar χ A _ _ D Dbar chiD phibar φ' hcompat x y
  -- Represent the degree-`0` genuine class `x` by a `Γ'`-invariant of `B` and the
  -- degree-`2` class `y` by an inhomogeneous `2`-cocycle on `Γ` (`A`-valued).
  obtain ⟨x₀, rfl⟩ := ContinuousCohomology.exists_tateH0Class B x
  obtain ⟨yc, hyc, rfl⟩ := ContinuousCohomology.exists_tateCocycleClass A 2 y
  -- Unfold the generic genuine deflation to the honest Tate deflation over `π.ker`
  -- transported through the compatible pair `(kerQuotEquiv, χ)`, and evaluate it on
  -- the degree-`0` genuine class via `deflation_tateH0Class`.
  simp only [genuineDeflation, ModuleCat.comp_apply]
  rw [ContinuousCohomology.deflation_tateH0Class]
  -- Convert the LHS first factor to `tateH0Class Bbar xbar` for the χ-matched
  -- invariant `xbar`, routed through `deflGenuine_inner_factor`, which bakes the
  -- DERIVED `Fintype (Γ' ⧸ π.ker)` instance (the one `genuineDeflation` uses) so
  -- `rw` matches the deflated goal subterm.
  rw [deflGenuine_inner_factor π hπ χ
    (ContinuousCohomology.invariantsInclToFixed B π.ker x₀)]
  -- RHS reduction (machine-checked, landed): push the honest degree-`2` inflation
  -- through the `A`-cocycle class (`tateSurjInflation_two_tateCocycleClass`), then
  -- make the `Γ'`-cup explicit at the native `(0, 2)` orientation
  -- (`tateCup_explicit_p0_two`; both restated at the goal's literal degree `2`, so plain
  -- `rw` matches).  The RHS is now the explicit cocycle class
  -- `tateCocycleClass D (0 + 2) (fun g => φ'.hom (cupCochain B (res π A) 0 2 …))`.
  rw [tateSurjInflation_two_tateCocycleClass π A yc hyc]
  rw [tateCup_explicit_p0_two B (Rep.res π A) D φ' x₀
    (groupCohomology.pull π (𝟙 (Rep.res π A)) 2 yc)
    (groupCohomology.d_pull_eq_zero π (𝟙 (Rep.res π A)) 2 yc hyc)]
  -- Make the LHS `Γ`-cup explicit at the native `(0, 2)` orientation.
  set xbar := Classical.choose (exists_invariant_of_compatiblePair (kerQuotEquiv π hπ) χ
    (ContinuousCohomology.invariantsInclToFixed B π.ker x₀)) with hxbar_def
  rw [tateCup_explicit_p0_two Bbar A Dbar phibar xbar yc hyc]
  -- Push the `chiD` compatible-pair transport onto the cochain, turning the LHS
  -- inner class into a `tateCocycleClass (Rep.quotientToInvariants D π.ker) 2 (pull …)`.
  -- `erw`: the match K-reduces two `eqToHom` degree casts (annotated `upstream`,
  -- `::erw=::deflCupGenuine'_base`).
  erw [tateCohomologyIsoOfCompatiblePair_hom_tateCocycleClass (kerQuotEquiv π hπ) chiD
    (fun g => phibar.hom (((groupCohomology.cupCochain Bbar A 0 2) fun _ => (xbar : Bbar)) yc g))]
  have : NeZero ((0 : ℤ) + 2).toNat := ⟨by decide⟩
  -- Output-inflation reconciliation `tateInflation ⇝ tateInf` followed by
  -- `tateInf_tateCocycleClass`: the LHS is now the inflated cocycle class
  -- `tateCocycleClass D 2 (infCochain D π.ker 2 (pull chiD ∘ phibar-cup))`, while the
  -- RHS is the `φ'`-cup cocycle class under a defeq degree cast `↑(0+2) = (0:ℤ)+2`.
  rw [deflGenuine_output_inflation_tateCocycleClass π hπ D _ _]
  -- The pointwise cochain identity reconciling the downstairs transported pairing
  -- `chiD ∘ phibar` (inflated) with the upstairs pairing `φ'`.
  have hcochain_eq := deflCupGenuine'_base_cochain_eq π hπ B Bbar χ A D Dbar chiD phibar φ'
    hcompat x₀ xbar hxbar_def yc
  -- Both sides are degree-`2` Tate cocycle classes over `D`; the RHS degree-cast
  -- `eqToHom` is defeq to the identity (`↑(0+2)` and `(0:ℤ)+2` are defeq).  Reduce to
  -- `hcochain_eq` via `tateCocycleClass_congr`.
  exact ClassFieldTheory.tateCocycleClass_congr D 2 _ _ hcochain_eq

-- blueprint.tex eq:finrec-infl-cup — COUPLED genuine deflation–cup base slot `(0, 2)`
omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- **Base slot `DeflCupGenuineAt π hπ 0 2`** (coupled/general-pairing form).
The genuine deflation–cup projection identity at bidegree `(0, 2)` with the
general (evaluation) pairing, in the *coupled* predicate `DeflCupGenuineAt`
(defined in `DeflationCupProjectionGenuine.lean`).

This is discharged by the fully-proved coupled/decoupled reconciliation
`deflCupGenuineAt'_coupled` (which reconciles the two predicates via the genuine
pairing bridges `genuinePhiOfPsi_evalPairing_bridge` /
`evalPairing_genuineFixed_bridge`, with no `sorry`/axiom) fed the decoupled base
`deflCupGenuine'_base`.  The remaining mathematical content — the decoupled
representative-cochain core — lives in `deflCupGenuine'_base` and is owned by task
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-5-1-3-1-2-3-2`; this reduction is
machine-checked.  It lives here (rather than beside `DeflCupGenuineAt` in
`DeflationCupProjectionGenuine.lean`) because the coupled↔decoupled bridge is
downstream of that module (an import cycle otherwise). -/
theorem deflCupGenuine_base (π : Γ' →* Γ) (hπ : Function.Surjective π)
    [Finite (Γ' ⧸ π.ker)] :
    DeflCupGenuineAt π hπ 0 2 (le_refl 0) (le_refl 2) (by norm_num) :=
  deflCupGenuineAt'_coupled π hπ 0 2 (le_refl 0) (le_refl 2) (by norm_num)
    (deflCupGenuine'_base π hπ)

end ClassFieldTheory
