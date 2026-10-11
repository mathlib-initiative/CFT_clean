/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryagin

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation

public import CFT.RepresentationTheory.Homological.ContCohomology.PontryaginColimitLimit

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupIso

public import CFT.RepresentationTheory.Homological.TateCohomology.InflationRestrictionGroupChange


/-!
# Change-of-group (inflation / deflation-dual) naturality of the finite heart

This module is the **statements-first scaffold** for the change-of-group
naturality of the finite-group Nakayama–Tate Pontryagin heart
`ClassFieldTheory.nakayamaTatePontryaginEquiv`
(`FiniteNakayamaTatePontryagin.lean`).

Fix a **surjection of finite discrete groups** `π : Γ' ↠ Γ`, a class module `C`
on `Γ` (with fundamental cocycle) inflated to `Γ'` (`Rep.res π C`), and a
finitely-generated `ℤ`-free `A` on `Γ` inflated to `Γ'` (`Rep.res π A`).  The
heart equiv intertwines

* on the Hom side, the honest **inflation** `groupCohomology.map π (𝟙 …)`
  transported through the Tate–group comparison iso
  (`finiteHeartHomInflation`, mirroring
  `ClassFieldTheory.homLayerReducedInflation` abstractly), with
* on the A side, the Pontryagin dual of the honest **deflation**
  (norm / quotient-corestriction) `Ĥ²⁻ⁱ(Γ', A) → Ĥ²⁻ⁱ(Γ, A)`.

## Main definitions

* `tateSurjInflation` — the honest inflation `Ĥⁱ(Γ, M) ⟶ Ĥⁱ(Γ', Rep.res π M)`
  for a surjection `π` and `i ≥ 2` (ordinary `groupCohomology.map π (𝟙 …)`
  transported through `tateCohomologyIsoGroupCohomology`).
* `finiteHeartHomInflation` — `tateSurjInflation` at the Hom coefficient
  `Hom(A,C)` (deliverable 1).
* `kerQuotEquiv` — the kernel quotient iso `(Γ' ⧸ ker π) ≃* Γ`, infrastructure for
  the A-side deflation transport (deliverable 2).

## Main statements (proofs deferred to `class-formations-8-3-1-1-1-1-1-4-1-2`)

* `invTop_inf_eq` — the invariant-map inflation compatibility at degree `2`
  (deliverable 3).

The remaining pieces of deliverables 2 and 4 (`finiteHeartADeflation` and
`nakayamaTatePontryaginEquiv_inflation_naturality`) require two coefficient
reconciliation isomorphisms that already exist in the layer/subgroup form
elsewhere in the library and should be reused; see the hand-off note below.

Source anchors: `blueprint.tex tn:nakayama-tate` (dual form), `tn:cup-delta-gamma`,
`foundations:inf-res` (Prop. 1.29).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology
open TateCohomology TateCohomology ClassFieldTheory ContinuousCohomology

namespace ClassFieldTheory

-- `Fintype` out of `[Finite]` (`tateCohomology`): `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids. A
-- named `local instance` is `instanceReducible`, so the statements stay defeq-interchangeable
-- with the `Fintype.ofFinite _` spelling of the neighbouring modules.
noncomputable local instance instFintypeOfFiniteFiniteNakayamaTatePontryaginNat
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

-- Route P (p15-finite-refactor-8-1): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]
  [DecidableEq Γ'] [DecidableEq Γ]

/-! ## Hom-side inflation (deliverable 1) -/

/-- **Honest Tate-level inflation across a surjection** `π : Γ' ↠ Γ`
(`foundations:inf-res`, Prop. 1.29).  For `i ≥ 2` and a `Γ`-module `M`, the
change-of-group map `Ĥⁱ(Γ, M) ⟶ Ĥⁱ(Γ', Rep.res π M)` is the ordinary
group-cohomology inflation `groupCohomology.map π (𝟙 (Rep.res π M)) i.toNat`
(valid since `i ≥ 2 ⇒ NeZero i.toNat`) transported through the Tate–group
comparison iso `tateCohomologyIsoGroupCohomology` at both endpoints, with the
degree relabel `(i.toNat : ℤ) = i`.  This is the abstract-`π` analogue of
`ClassFieldTheory.homLayerReducedInflation`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — Tate inflation across a surjection
noncomputable def tateSurjInflation (π : Γ' →* Γ) (M : Rep ℤ Γ) (i : ℤ) (hi : 2 ≤ i) :
    tateCohomology M i ⟶ tateCohomology (Rep.res π M) i := by
  classical
  haveI : NeZero i.toNat := ⟨by omega⟩
  have hdeg : ((i.toNat : ℤ)) = i := Int.toNat_of_nonneg (by omega)
  exact eqToHom (show tateCohomology M i
          = tateCohomology M (i.toNat : ℤ) by rw [hdeg]) ≫
    (TateCohomology.tateCohomologyIsoGroupCohomology M i.toNat).hom ≫
    groupCohomology.map π (𝟙 (Rep.res π M)) i.toNat ≫
    (TateCohomology.tateCohomologyIsoGroupCohomology (Rep.res π M) i.toNat).inv ≫
    eqToHom (show tateCohomology (Rep.res π M) (i.toNat : ℤ)
          = tateCohomology (Rep.res π M) i by rw [hdeg])

omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- `tateSurjInflation` commutes with the degree-relabel `eqToHom`s (a degree cast `u = v`).
Extracted from the identical `infEq` steps of the `deflCupProj_*` proofs. -/
theorem tateSurjInflation_eqToHom_apply (π : Γ' →* Γ) (M : Rep ℤ Γ) {u v : ℤ} (huv : u = v)
    (hu : 2 ≤ u) (hv : 2 ≤ v) (t : tateCohomology M u) :
    (tateSurjInflation π M v hv).hom ((eqToHom (congrArg (tateCohomology M) huv)).hom t)
      = (eqToHom (congrArg (tateCohomology (Rep.res π M)) huv)).hom
          ((tateSurjInflation π M u hu).hom t) := by
  subst huv; simp

variable (C : Rep ℤ Γ) (c : cocycles₂ C)

/-- **Hom-side inflation of the finite heart** (deliverable 1).  For a surjection
`π : Γ' ↠ Γ`, `i ≥ 2`, class-module coefficients `C` and `ℤ`-free `A` on `Γ`,
this is the honest inflation on the Tate Hom layer
`Ĥⁱ(Γ, Hom(A,C)) ⟶ Ĥⁱ(Γ', Rep.res π Hom(A,C))`, i.e. `tateSurjInflation` at the
coefficient `(Rep.ihom A).obj C`. -/
-- blueprint.tex tn:nakayama-tate (dual form) — Hom-side inflation
-- PORT (PORT_STANDARD.md rule 2): `@[implicit_reducible]` — a transparent alias of
-- `tateSurjInflation` at the coefficient `(Rep.ihom A).obj C`.
@[implicit_reducible]
noncomputable def finiteHeartHomInflation (π : Γ' →* Γ) (A : Rep ℤ Γ)
    (i : ℤ) (hi : 2 ≤ i) :
    tateCohomology ((Rep.ihom A).obj C) i ⟶
      tateCohomology (Rep.res π ((Rep.ihom A).obj C)) i :=
  tateSurjInflation π ((Rep.ihom A).obj C) i hi

/-! ## A-side deflation infrastructure (deliverable 2) -/

/-- **Kernel quotient isomorphism** `(Γ' ⧸ ker π) ≃* Γ` for a surjection `π`.
Honest infrastructure for the A-side deflation transport (deliverable 2). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — first isomorphism theorem
noncomputable def kerQuotEquiv (π : Γ' →* Γ) (hπ : Function.Surjective π) :
    (Γ' ⧸ π.ker) ≃* Γ :=
  QuotientGroup.quotientKerEquivOfSurjective π hπ

/-- **Restriction / internal-hom reconciliation** across a group hom `π : Γ' →* Γ`
(iso (b) of the hand-off).  Restricting the internal hom `Hom(A,C)` along `π`
agrees with the internal hom of the restrictions:
`Rep.res π (Hom(A,C)) ≅ Hom(Rep.res π A, Rep.res π C)`.  Both sides have the
same underlying `k`-module `A.V →ₗ[k] C.V`; the underlying linear equivalence is
the identity, and `Γ'`-equivariance is the pointwise identity of the two
conjugation actions (using `map_inv π`).

Stated **generically over the ground ring `k`** on purpose: for `k = ℤ` a
specialised `LinearEquiv.refl ℤ _` would trigger the `Rep ℤ`
`AddCommGroup.toIntModule`-vs-`LinearMap.module` instance diamond, but with `k`
kept a variable `LinearEquiv.refl k _` is unambiguous, and the `k := ℤ`
instance is fixed once here rather than re-synthesised at each use site. -/
-- blueprint.tex tn:nakayama-tate (dual form) — res commutes with internal hom
-- PORT (PORT_STANDARD.md rule 2): `@[implicit_reducible]` — a transparent iso relabel,
-- `Rep.mkIso` of `LinearEquiv.refl` (the two sides share the carrier `A.V →ₗ C.V`).
@[implicit_reducible]
noncomputable def resIhomIso {k : Type} [CommRing k] {H H' : Type} [Group H] [Group H']
    (π : H' →* H) (A B : Rep k H) :
    Rep.res π ((Rep.ihom A).obj B) ≅
      (Rep.ihom (Rep.res π A)).obj (Rep.res π B) :=
  Rep.mkIso <| Representation.Equiv.mk (LinearEquiv.refl k _) (fun g => by
    -- `((ihom A).obj B).ρ (π g) f` is *defeq* to `B.ρ (π g) ∘ₗ f ∘ₗ A.ρ (π g)⁻¹`
    -- (`ihom_obj_ρ_apply` is `rfl`) and `⇑(LinearEquiv.refl)` is defeq to the
    -- identity, so both sides of the intertwining identity reduce definitionally
    -- to the same shape *except* for `π g⁻¹` vs `(π g)⁻¹`, bridged by `map_inv`.
    refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    simp only [MonoidHom.comp_apply, Representation.linHom_apply, LinearMap.comp_apply, map_inv]
    rfl)

/-- **Underlying-vector action of `resIhomIso` (forward).**  `resIhomIso` is the
identity on the underlying internal-hom vector (`LinearEquiv.refl`). -/
lemma resIhomIso_hom_hom_apply {k : Type} [CommRing k] {H H' : Type} [Group H] [Group H']
    (π : H' →* H) (A B : Rep k H)
    (g : (Rep.res π ((Rep.ihom A).obj B)).V) :
    (resIhomIso π A B).hom.hom g = g := rfl

/-- **Trivial-kernel coefficient descent** (iso (a) of the hand-off).  For a group
hom `π : H' →* H` and any group isomorphism `e : (H' ⧸ ker π) ≃* H` compatible
with `π` on the quotient (`he : e [x] = π x`), the `ker π`-fixed points of the
inflated module `Rep.res π A` — over which `ker π` acts *trivially*, so the
invariants are all of `A` — identify, after relabeling `H' ⧸ ker π` back to `H`
along `e`, with `A` itself:
`Rep.res e.toMonoidHom A ≅ Rep.quotientToInvariants (Rep.res π A) π.ker`.

The underlying `k`-linear equivalence is the identity of `A.V` (codomain-restricted
to the invariants, valid because `π (ker) = 1`); `H`-equivariance is the pointwise
identity `A.ρ (e [γ']) = A.ρ (π γ')` supplied by `he`.  Stated generically over the
ground ring `k` (as with `resIhomIso`) to keep the module instances unambiguous. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — trivial-kernel descent of the inflated module
noncomputable def resFixedTrivIso {k : Type} [CommRing k] {H H' : Type}
    [Group H] [Group H'] (π : H' →* H) (e : (H' ⧸ π.ker) ≃* H)
    (he : ∀ x : H', e (QuotientGroup.mk x) = π x) (A : Rep k H) :
    Rep.res e.toMonoidHom A ≅ Rep.quotientToInvariants (Rep.res π A) π.ker := by
  refine Rep.mkIso (Representation.Equiv.mk ?_ ?_)
  · -- underlying `k`-linear equivalence `A.V ≃ₗ invariants((Rep.res π A).ρ|_{ker π})`
    refine
      { toFun := fun a => ⟨a, fun s => ?_⟩
        map_add' := fun a b => rfl
        map_smul' := fun r a => rfl
        invFun := fun x => x.1
        left_inv := fun a => rfl
        right_inv := fun x => Subtype.ext rfl }
    -- `ker π` acts trivially on `Rep.res π A`, so every `a` is invariant
    have hs : π (s : H') = 1 := s.2
    change (Rep.res π A).ρ (s : H') a = a
    rw [Rep.res_obj_ρ, MonoidHom.comp_apply, hs, map_one]
    rfl
  · -- `H`-equivariance (via `he`, after relabeling the quotient)
    intro g
    refine QuotientGroup.induction_on g fun γ' => ?_
    refine LinearMap.ext fun a => ?_
    apply Subtype.ext
    change A.ρ (e (QuotientGroup.mk γ')) a = (Rep.res π A).ρ γ' a
    rw [he, Rep.res_obj_ρ, MonoidHom.comp_apply]

/-- **Underlying-vector action of `resFixedTrivIso` (forward).**  The forward map of the
trivial-kernel descent is the identity on vectors, codomain-restricted to the invariants.
The API consumers use instead of unfolding `resFixedTrivIso`. -/
lemma resFixedTrivIso_hom_hom_apply {k : Type} {H H' : Type}
    [Group H] [Group H'] [CommRing k] (π : H' →* H) (e : (H' ⧸ π.ker) ≃* H)
    (he : ∀ x : H', e (QuotientGroup.mk x) = π x) (A : Rep k H)
    (a : (Rep.res e.toMonoidHom A).V) :
    ((resFixedTrivIso π e he A).hom.hom a).1 = a := rfl

/-- **Underlying-vector action of `resFixedTrivIso` (inverse).**  The inverse of the
trivial-kernel descent is the identity on vectors (`invFun = .1`). -/
lemma resFixedTrivIso_inv_hom_apply {k : Type} {H H' : Type}
    [Group H] [Group H'] [CommRing k] (π : H' →* H) (e : (H' ⧸ π.ker) ≃* H)
    (he : ∀ x : H', e (QuotientGroup.mk x) = π x) (A : Rep k H)
    (v : (Rep.quotientToInvariants (Rep.res π A) π.ker).V) :
    (resFixedTrivIso π e he A).inv.hom v = v.1 := rfl

/-- **Honest A-side deflation of the finite heart** (deliverable 2).  For a
surjection `π : Γ' ↠ Γ`, `i ≥ 2` (so `2 - i ≤ 0`), and a `ℤ`-free f.g. `A` on `Γ`
inflated to `Γ'`, this is the genuine quotient **deflation**
`Ĥ²⁻ⁱ(Γ', Rep.res π A) ⟶ Ĥ²⁻ⁱ(Γ, A)` — the norm/fibre-sum transfer for the
normal subgroup `ker π ⊴ Γ'` — **not** the subgroup corestriction `tateCor`.

It is the honest Tate deflation `ContinuousCohomology.deflation (Rep.res π A)
π.ker (2 - i)` (`Ĥ²⁻ⁱ(Γ', Rep.res π A) ⟶ Ĥ²⁻ⁱ(Γ' ⧸ ker π, (Rep.res π A)^{ker π})`)
transported back to `Ĥ²⁻ⁱ(Γ, A)` along the compatible pair
`(kerQuotEquiv π hπ, resFixedTrivIso π (kerQuotEquiv π hπ) _)`. -/
-- blueprint.tex tn:nakayama-tate (dual form) — A-side quotient deflation (norm over ker π)
noncomputable def finiteHeartADeflation (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A] (i : ℤ) (hi : 2 ≤ i) :
    tateCohomology (Rep.res π A) (2 - i) ⟶
      tateCohomology A (2 - i) :=
  ContinuousCohomology.deflation (Rep.res π A) π.ker (2 - i) (by omega) ≫
    (TateCohomology.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ)
      (resFixedTrivIso π (kerQuotEquiv π hπ)
        -- BUMP (A.1): `Equiv.coe_fn_mk` no longer fires on the `quotientKerEquivOfRightInverse`
        -- structure literal; the equation `kerQuotEquiv π hπ [x] = π x` is `rfl`
        -- (`QuotientGroup.kerLift_mk` is `rfl`).
        (fun x => QuotientGroup.kerLift_mk π x) A) (2 - i)).inv

/-- **The A-side deflation bundled as a `ContinuousMonoidHom`** on the
`Multiplicative` layer groups (deliverable 2, for Pontryagin dualization).
Continuity is automatic because both Tate layers are finite discrete. -/
-- blueprint.tex tn:nakayama-tate (dual form) — deflation as a continuous group hom
noncomputable def finiteHeartADeflationCMH (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A] (i : ℤ) (hi : 2 ≤ i) :
    ContinuousMonoidHom
      (Multiplicative ↥(tateCohomology (Rep.res π A) (2 - i)))
      (Multiplicative ↥(tateCohomology A (2 - i))) :=
  ContinuousCohomology.layerHomToMulCont (finiteHeartADeflation π hπ A i hi)

/-- **Hom-side inflation reconciled to `Hom(res π A, res π C)`** (deliverable 4
bridge).  The honest Hom-side inflation `finiteHeartHomInflation` lands in
`Ĥⁱ(Γ', Rep.res π Hom(A,C))`; post-composing with the `res`/`ihom` reconciliation
`resIhomIso` (at `k := ℤ`) reindexes the coefficient to
`Hom(Rep.res π A, Rep.res π C)`, the coefficient of the Γ'-side heart equiv.
Packaged as a `MonoidHom` on the `Multiplicative` layer groups. -/
-- blueprint.tex tn:nakayama-tate (dual form) — Hom-side inflation, coefficient reconciled
-- PORT (PORT_STANDARD.md rule 2): `@[implicit_reducible]` — a transparent wrapper,
-- `AddMonoidHom.toMultiplicative` of the known composite
-- `finiteHeartHomInflation ≫ map resIhomIso`.
@[implicit_reducible]
noncomputable def finiteHeartHomInflationMul (π : Γ' →* Γ) (A : Rep ℤ Γ)
    (i : ℤ) (hi : 2 ≤ i) :
    Multiplicative ↥(tateCohomology ((Rep.ihom A).obj C) i) →*
      Multiplicative ↥(tateCohomology
        ((Rep.ihom (Rep.res π A)).obj (Rep.res π C)) i) :=
  AddMonoidHom.toMultiplicative
    ((finiteHeartHomInflation C π A i hi ≫
      (tateCohomologyFunctor i).map
        (resIhomIso (k := ℤ) π A C).hom).hom.toAddMonoidHom)

/-- **Codomain-identification value** (`codEquiv` of `nakayamaTateDualIso`),
factored as a standalone `rfl`-lemma so its (cheap) definitional unfolding is owned
here and does not have to be re-`whnf`'d inside the character-value computation.  For a
`ModuleCat` morphism `P : X ⟶ (ℚ/ℤ)[#G]` (an element of the internal-hom object), the
composite `homLinearEquiv ≪≫ₗ torsionArrowEquiv ≪≫ₗ qArrowCharacterModuleEquiv` evaluated at `P`
and then at `y : X` is just `qModAddCircleEquiv` of the underlying value `P.hom y`
included into `ℚ/ℤ`. -/
private lemma codEquiv_apply {G : Type} [Group G] [Finite G] (X : Type)
    [AddCommGroup X] [Module ℤ X] (hX : ∀ x : X, (Nat.card G : ℤ) • x = 0)
    (P : ModuleCat.of ℤ X ⟶ ModuleCat.of ℤ
      (Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (Nat.card G : ℤ)))
    (y : X) :
    ((ModuleCat.homLinearEquiv ≪≫ₗ
        (torsionArrowEquiv (G := G) X hX ≪≫ₗ qArrowCharacterModuleEquiv X)) P) y
      = qModAddCircleEquiv (↑(P.hom y) : ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) := rfl

set_option linter.unusedDecidableInType false in
/-- **Subtype value of `invTop › zmodQZTorsionEquiv`**, factored as a `rfl`-lemma so
the (cheap) unfolding of the `AddEquiv.toLinearEquiv`/`AddEquiv.trans` codomain
identification is owned here.  The underlying `ℚ/ℤ`-value of `(e › zmodQZTorsionEquiv) z`
is `zmodQZ (e z)`. -/
private lemma zmodQZTorsionEquiv_coe {G : Type} [Group G] [Finite G] [DecidableEq G]
    (a : ZMod (Nat.card G)) :
    ((zmodQZTorsionEquiv (G := G) a : Submodule.torsionBy ℤ
        (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (Nat.card G : ℤ)) :
        ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) = zmodQZ (G := G) a := rfl

-- The flag is load-bearing for seamcheck, not for elaboration.  Since the `codEquiv` step of
-- `nakayamaTateDualIso` is typed at `CharacterModule X` (`qArrowCharacterModuleEquiv`, task
-- port-debt-classformations-finitenakayamatatepontryaginnat-2) the proof elaborates without it,
-- at the price of two more `erw [ModuleCat.ihom_map_apply]` (the `ihom`-object carrier only
-- matches `ModuleCat.of R (M ⟶ N)` after unfolding Mathlib's `ihom`), but the resulting term is a
-- hidden `ours` seam: the closing `erw [ModuleCat.hom_comp, LinearMap.comp_apply]` matches only
-- by unfolding our `nakayamaAdjoint` curry at default transparency.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Character-value computation of `nakayamaTateDualIso`** (pure definitional
unfolding of the curry-adjoint `nakayamaAdjoint` and the codomain identifications
`homLinearEquiv`/`torsionArrowEquiv`/`qArrowCharacterModuleEquiv`/`zmodQZTorsionEquiv`).  The
exact general-`(i, A)` analogue of `ClassFieldTheory.tnZeroDual_hom_apply`:
the character `(nakayamaTateDualIso D d hD hδ A i).toLinearEquiv.toAddEquiv α`
evaluated at `y` is `qModAddCircleEquiv ∘ zmodQZ ∘ invTop` of the Nakayama cup
pairing at `α ⊗ y`.  No new mathematics — conceptually the same `rfl` as
`tnZeroDual_hom_apply`, but at general `(i, A)` the raw `rfl` unfolding of the
`nakayamaAdjoint` curry through the whole composite exceeds the elaboration
budget, so a heartbeat-safe stepwise unfolding proof is deferred to the child
`class-formations-8-3-1-1-1-1-1-4-1-2-1-2`.  Ascribed to the `→+`-form so the
application coercion matches the one `AddMonoidHom.ext` produces at the use
site. -/
-- blueprint.tex tn:nakayama-tate (dual form) — curry unfolding of nakayamaTateDualIso
lemma nakayamaTateDualIso_toAddEquiv_apply {G : Type} [Group G] [Finite G]
    [DecidableEq G] (D : Rep ℤ G) (d : cocycles₂ D) (hD : IsClassModule D)
    (hδ : IsFundamentalClass D (tateClassOfCocycle D d))
    (A : Rep ℤ G) [Module.Free ℤ A] (i : ℤ)
    (α : ↥(tateCohomology ((Rep.ihom A).obj D) i))
    (y : ↥(tateCohomology A (2 - i))) :
    ((nakayamaTateDualIso D d hD hδ A i).toLinearEquiv.toAddEquiv α :
        ↥(tateCohomology A (2 - i)) →+ AddCircle (1 : ℚ)) y
      = qModAddCircleEquiv
          (zmodQZ (G := G) (invTop D d hD hδ
            ((eqToHom (show tateCohomology D (i + (2 - i)) =
                tateCohomology D 2 from by norm_num)).hom
              ((nakayamaPairing D A i).hom (α ⊗ₜ[ℤ] y))))) := by
  have step1 : ((nakayamaTateDualIso D d hD hδ A i).toLinearEquiv.toAddEquiv α :
        ↥(tateCohomology A (2 - i)) →+ AddCircle (1 : ℚ)) y
      = (nakayamaTateDualIso D d hD hδ A i).hom.hom α y := rfl
  rw [step1]
  unfold nakayamaTateDualIso
  simp only [Iso.trans_hom, asIso_hom, CategoryTheory.Functor.mapIso_hom,
    LinearEquiv.toModuleIso_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_ofHom]
  -- `erw`: `rw` finds no instance: the goal holds `(codEquiv.toModuleIso).hom` between the
  -- objects `(ihom X).obj T`, the lemma (and `LinearEquiv.toModuleIso_hom`) between
  -- `ModuleCat.of ℤ _` objects (checked 2026-10, tasks l48-2 and
  -- port-debt-…-finitenakayamatatepontryaginnat-1/-2).
  erw [codEquiv_apply]
  refine congrArg qModAddCircleEquiv ?_
  rw [ModuleCat.ihom_map_apply]
  -- `erw` on `hom_comp` / `coe_toLinearEquiv` only: their `rw` motive is not type-correct, the
  -- subterm sits at `ModuleCat.of ℤ ↑(tateCohomology A (2 - i))` with the `homologyData.left`
  -- instance; the other four rewrites go through as `rw`.
  erw [ModuleCat.hom_comp]
  rw [LinearMap.comp_apply, ModuleCat.hom_ofHom]
  erw [AddEquiv.coe_toLinearEquiv]
  rw [AddEquiv.trans_apply, zmodQZTorsionEquiv_coe]
  refine congrArg (fun t => zmodQZ (G := G) (invTop D d hD hδ t)) ?_
  -- The remaining `W = W₀` compares the two codomain-degree relabellings `i + (2 - i) = 2`
  -- of the same underlying pairing value.  Push the `eqToIso` past evaluation, then compute
  -- the curry-adjoint via `monoidalClosed_curry` and the braiding.
  have hd : tateCohomology D (i + (2 - i)) = tateCohomology D 2 := by
    norm_num
  rw [CategoryTheory.eqToIso.hom,
    (by rw [eqToHom_map] :
      (eqToHom (by rw [hd]) :
          (ihom (tateCohomology A (2 - i))).obj
              (tateCohomology D (i + (2 - i))) ⟶
            (ihom (tateCohomology A (2 - i))).obj
              (tateCohomology D 2))
        = (ihom (tateCohomology A (2 - i))).map (eqToHom hd)),
    ModuleCat.ihom_map_apply]
  -- After pushing the relabel through `ihom.map`, both sides are the same `eqToHom`
  -- transport of the curry-adjoint value; `erw` closes it by `monoidalClosed_curry`/braiding
  -- definitional unfolding (now cheap, the outer identifications having been peeled).
  erw [ModuleCat.hom_comp, LinearMap.comp_apply]

/-- **Applied form of the finite Nakayama–Tate Pontryagin equivalence**
(`cf:nakayama-tate-profinite`, finite layer; `tn:nakayama-tate` Pontryagin-dual
form).  The character `nakayamaTatePontryaginEquiv D d hD hδ A i z`, evaluated at
`y`, is the `Circle`-valued pairing `(z, y) ↦ inv(z ∪ y)`: cup the two classes to
`Ĥ²(G, D)` via `nakayamaPairing` (= `groupCohomology.tateCup` of the evaluation pairing,
blueprint `tn:nakayama-tate` cup form), apply the invariant map `invTop`
(`tn:cup-delta-gamma`), read the result into `ℚ/ℤ` through the same
`zmodQZ`/`qModAddCircleEquiv` torsion identification the definition uses, and
transport that `ℚ/ℤ`-character into `Circle` by `qCircleHom` (the finite
`CharacterModule → PontryaginDual` reconciliation of
`characterModulePontryaginDualEquiv`, `foundations:H-2-ab`).

This is honest definitional unfolding of the composite
`AddEquiv.toMultiplicative (nakayamaTateDualIso …) ≫ characterModulePontryaginDualEquiv`
reduced to the already-established character-value computation
`nakayamaTateDualIso_toAddEquiv_apply`; it isolates the "NT side = `inv ∘ cup`"
content the finite-layer reconciliation crux needs. -/
-- blueprint.tex cf:nakayama-tate-profinite / tn:nakayama-tate
-- (Pontryagin form: NT = inv ∘ tateCup(evalPairing))
theorem nakayamaTatePontryaginEquiv_apply {G : Type} [Group G] [Finite G]
    [DecidableEq G] (D : Rep ℤ G) (d : cocycles₂ D) (hD : IsClassModule D)
    (hδ : IsFundamentalClass D (tateClassOfCocycle D d))
    (A : Rep ℤ G) [Module.Free ℤ A] [Module.Finite ℤ A] (i : ℤ)
    (z : Multiplicative ↥(tateCohomology ((Rep.ihom A).obj D) i))
    (y : Multiplicative ↥(tateCohomology A (2 - i))) :
    (nakayamaTatePontryaginEquiv D d hD hδ A i z) y
      = ContinuousCohomology.qCircleHom (Multiplicative.ofAdd
          (qModAddCircleEquiv (zmodQZ (G := G) (invTop D d hD hδ
            ((eqToHom (show tateCohomology D (i + (2 - i)) =
                tateCohomology D 2 from by norm_num)).hom
              ((nakayamaPairing D A i).hom (z.toAdd ⊗ₜ[ℤ] y.toAdd))))))) := by
  rw [nakayamaTatePontryaginEquiv_apply_eq_qCircleHom, nakayamaTateDualIso_toAddEquiv_apply]

/-! ### Deliverable 4 — the faithful heart naturality (proof to `-1-2`) -/

/-! ## Invariant-map inflation compatibility (deliverable 3) -/

/-- **Invariant-map inflation compatibility at degree `2`** (deliverable 3,
`tn:cup-delta-gamma` / `eq:finrec-infl-inv`).  For a surjection `π : Γ' ↠ Γ` and a
class module `C` on `Γ` (with fundamental cocycle `c`), inflated to `Γ'` with its
own fundamental cocycle `c'`, the whole-group invariant maps
`invTop_{Γ'} : Ĥ²(Γ', Rep.res π C) ≃+ ZMod (#Γ')` and
`invTop_{Γ} : Ĥ²(Γ, C) ≃+ ZMod (#Γ)` are compatible with degree-`2` inflation
`inf = tateSurjInflation π C 2`, when both are read as `ℚ/ℤ`-valued invariants
via `zmodQZ` (`(1/#·)ℤ/ℤ ⊆ ℚ/ℤ`):

  `zmodQZ_{Γ'} (invTop_{Γ'} (inf x)) = zmodQZ_{Γ} (invTop_{Γ} x)`.

**Compatibility hypothesis `hgamma` (blueprint `eq:finrec-infl-gamma`, mandatory).**
Because `invTop_{Γ'}` is normalised by the *chosen* fundamental cocycle `c'`
(`invTop_{Γ'}(γ_{Γ'}) = 1`), the bare identity is **false** for an arbitrary
generator `c'`: the left side then reads `#ker · a⁻¹ / #Γ'` where `[c'] = a·β'`
(`a` a unit mod `#Γ'`, `β'` the canonical inflation-compatible fundamental class),
which equals `1/#Γ = #ker/#Γ'` only when `a ≡ 1 (mod #Γ)` — see the refutation in
the task `class-formations-8-3-1-1-1-1-1-4-1-2-2` notes (`ℤ/8 ↠ ℤ/4`, `a = 3`:
`3/4 ≠ 1/4`).  The genuine content is the fundamental-class inflation relation
`inf(γ_Γ) = #ker · γ_{Γ'}`, carried here as the explicit hypothesis `hgamma`,
exactly as the blueprint's own `eq:finrec-infl-inv`
(`ClassFieldTheory.infl_inv`) carries `InflGammaRel` (`eq:finrec-infl-gamma`).

This is the change-of-group analogue (across a surjection) of the subgroup
identity `ClassFieldTheory.invTop_res_eq_inv`
(`zmodQZ_invTop_tateCor`) and the group-iso naturality
`ClassFieldTheory.invTop_naturality`. -/
-- blueprint.tex tn:cup-delta-gamma (inv) / eq:finrec-infl-inv — inflation compatibility of inv
theorem invTop_inf_eq (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (c' : cocycles₂ (Rep.res π C))
    (hC' : IsClassModule (Rep.res π C))
    (hγ' : IsFundamentalClass (Rep.res π C) (tateClassOfCocycle (Rep.res π C) c'))
    (hgamma : (tateSurjInflation π C 2 (le_refl 2)).hom (tateClassOfCocycle C c)
        = (Nat.card ↥π.ker) • tateClassOfCocycle (Rep.res π C) c')
    (x : ↥(tateCohomology C 2)) :
    zmodQZ (G := Γ')
        (invTop (Rep.res π C) c' hC' hγ'
          ((tateSurjInflation π C 2 (le_refl 2)).hom x))
      = zmodQZ (G := Γ) (invTop C c hC hγ x) := by
  classical
  -- **Cyclicity reduction.**  `γ_Γ = tateClassOfCocycle C c` generates `Ĥ²(Γ,C)`
  -- (`hγ`), so `x = m • γ_Γ`; every map below is additive, so both sides reduce
  -- to the base case `x = γ_Γ`.
  have hx : x ∈ AddSubgroup.zmultiples (tateClassOfCocycle C c) := by
    rw [(isFundamentalClass_iff C _).mp hγ]; exact AddSubgroup.mem_top x
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
  rw [← hm]
  -- LHS: `inf(m•γ_Γ) = m • inf(γ_Γ) = m • (#ker • γ_{Γ'})` (`hgamma`), then
  -- `invTop_{Γ'}(γ_{Γ'}) = 1`.  RHS: `invTop_Γ(γ_Γ) = 1`.
  rw [map_zsmul (tateSurjInflation π C 2 (le_refl 2)).hom, hgamma,
    map_zsmul (invTop (Rep.res π C) c' hC' hγ'),
    map_nsmul (invTop (Rep.res π C) c' hC' hγ'),
    invTop_tateClass (Rep.res π C) c' hC' hγ',
    map_zsmul (invTop C c hC hγ), invTop_tateClass C c hC hγ]
  -- Both invariants are now integer/nat multiples of `1`; rewrite as integer casts.
  have eL : (m • ((Nat.card ↥π.ker) • (1 : ZMod (Nat.card Γ'))))
      = (((m * (Nat.card ↥π.ker : ℤ)) : ℤ) : ZMod (Nat.card Γ')) := by
    rw [zsmul_eq_mul, nsmul_eq_mul]; push_cast; ring
  have eR : (m • (1 : ZMod (Nat.card Γ))) = ((m : ℤ) : ZMod (Nat.card Γ)) := by
    rw [zsmul_eq_mul, mul_one]
  rw [eL, eR, zmodQZ_intCast, zmodQZ_intCast]
  -- Reduce to the rational identity `(m·#ker)/#Γ' = m/#Γ`, using `#Γ' = #Γ · #ker`.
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


omit [Finite Γ] [DecidableEq Γ'] [DecidableEq Γ] in
/-- **Bridge (1): surjection-side pairing ↔ ker-π subgroup restricted pairing.**
The surjection analogue of `ClassFieldTheory.nakayamaPairing_res_eq_nakayamaPairingRes`
(`Naturality.lean:467`, whose subgroup proof is `rfl`).  Generically in the class
module `C`, the ℤ-free f.g. module `A` on `Γ`, and the symbolic degree `i`, the
`↥π.ker`-group Nakayama cup pairing of the *twice-restricted* inflated modules
`nakayamaPairing (Rep.res π.ker.subtype (Rep.res π C)) (Rep.res π.ker.subtype (Rep.res π A)) i`
(`Ĥⁱ(↥π.ker, res res Hom(A,C)) ⊗ Ĥ²⁻ⁱ(↥π.ker, res res A) ⟶ Ĥ²(↥π.ker, res res C)`)
coincides with the ker-π **subgroup restricted** pairing over `↥π.ker ⊆ Γ'`,
`nakayamaPairingRes (Rep.res π C) (Rep.res π A) π.ker i`.

Both sides are `tateCup` of the *same* evaluation pairing: the source/target
objects agree definitionally (`Rep.res π.ker.subtype ((Rep.ihom (Rep.res π A)).obj
(Rep.res π C)) = (Rep.ihom (Rep.res π.ker.subtype (Rep.res π A))).obj
(Rep.res π.ker.subtype (Rep.res π C))` — both compute `Hom(res res A, res res C)`
with the conjugation-by-`res` action, cf. `resIhomIso`), and the restricted
evaluation pairing agrees, `(Rep.resFunctor π.ker.subtype).map (evalPairing
(Rep.res π A) (Rep.res π C)) = evalPairing (Rep.res π.ker.subtype (Rep.res π A))
(Rep.res π.ker.subtype (Rep.res π C))`, since `resFunctor` is strict monoidal on
carriers.  This is the generic, coefficient-independent piece that both content
lemmas (inflation `-2-1-1`, deflation `-3-1`) consume; it is NOT specialised to
the Hom coefficient (contrast `nakayamaTateDualIso_toAddEquiv_apply`). -/
-- blueprint.tex tn:nakayama-tate-naturality — surjection-side pairing ↔ nakayamaPairingRes on π.ker
theorem nakayamaPairing_res_eq_nakayamaPairingRes_surj (π : Γ' →* Γ)
    (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A] (i : ℤ) :
    letI : Fintype ↥π.ker := Fintype.ofFinite _
    nakayamaPairing (Rep.res π.ker.subtype (Rep.res π C))
        (Rep.res π.ker.subtype (Rep.res π A)) i
      = nakayamaPairingRes (Rep.res π C) (Rep.res π A) π.ker i := by
  let : Fintype ↥π.ker := Fintype.ofFinite _
  rfl

-- `nakayamaPairing_inf_eq` (the inflation cup-pairing projection formula
-- `inf α ∪ y = inf_C (α ∪ defl y)`) is proved in
-- `CFT/ClassFormations/DeflationCupProjectionNakayama.lean`, downstream of this
-- file: its proof consumes `deflCupAt_all`, whose `DeflationCupProjection*` home
-- imports this module, so proving it here would create an import cycle.

/-! ## Change-of-group inflation naturality — moved downstream

The three inflation-naturality theorems
`nakayamaTateDualIso_inflation_zmodQZ_content`,
`nakayamaTateDualIso_inflation_naturality`, and
`nakayamaTatePontryaginEquiv_inflation_naturality` live in
`CFT/ClassFormations/FiniteNakayamaTatePontryaginNatInfl.lean` (strictly
downstream of this file).  Their proof consumes `nakayamaPairing_inf_eq`
(`DeflationCupProjectionNakayama.lean`, itself downstream of this module via
`deflCupAt_all`), so stating them here would create an import cycle. -/
/-! ## Inflation factorization through the genuine group-cohomology inflation
(bridge (2), task `class-formations-8-3-1-1-1-1-1-4-1-4-2`)

The honest quotient inflation `tateSurjInflation π M i` (from the quotient `Γ`
UP into `Γ'`) is identified — through the first-isomorphism-theorem
identification `Γ ≅ Γ'/ker π` — with the **genuine group-cohomology inflation**
`TateCohomology.inf (Rep.res π M) π.ker i.toNat` (`ChangeOfGroup.lean:102`),
transported to Tate degree.  This is the honest inflation object the Hom-side
content lemmas need; there is NO Tate-level inflation for positive degree in the
library, so `inf` is the only available inflation object.  (The original
deliverable's "↔ tateRes π.ker" phrasing was type-impossible — inflation goes UP
into `Γ'`, subgroup restriction goes DOWN into `↥π.ker`; see the task notes.) -/

omit [Finite Γ'] [Finite Γ] [DecidableEq Γ'] [DecidableEq Γ] in
/-- Compatibility of `kerQuotEquiv` with the canonical quotient map:
`kerQuotEquiv π hπ [x] = π x`.  Extracted from the inline proof already used in
`finiteHeartADeflation`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — first isomorphism theorem compatibility
lemma kerQuotEquiv_mk (π : Γ' →* Γ) (hπ : Function.Surjective π) (x : Γ') :
    kerQuotEquiv π hπ (QuotientGroup.mk x) = π x :=
  -- BUMP (A.1): `Equiv.coe_fn_mk` no longer fires on the `quotientKerEquivOfRightInverse`
  -- structure literal; the statement is `rfl` (`QuotientGroup.kerLift_mk` is `rfl`).
  QuotientGroup.kerLift_mk π x

omit [Finite Γ'] [Finite Γ] [DecidableEq Γ'] [DecidableEq Γ] in
/-- `π` factors as `(kerQuotEquiv π hπ).toMonoidHom ∘ (mk' ker π)` — the first
isomorphism theorem, as a `MonoidHom` equality. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — first isomorphism theorem factorization
lemma comp_kerQuotEquiv_mk' (π : Γ' →* Γ) (hπ : Function.Surjective π) :
    (kerQuotEquiv π hπ).toMonoidHom.comp (QuotientGroup.mk' π.ker) = π := by
  ext x
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, MulEquiv.coe_toMonoidHom]
  exact kerQuotEquiv_mk π hπ x

omit [Finite Γ'] [Finite Γ] [DecidableEq Γ'] [DecidableEq Γ] in
/-- **Group-cohomology inflation factorization** (bridge (2), group level).  The
inflation `groupCohomology.map π (𝟙 (Rep.res π M))` (from the quotient `Γ` up to
`Γ'`) factors, through the first-isomorphism identification `Γ ≅ Γ'/ker π`, as the
coefficient relabel `map (kerQuotEquiv).toMonoidHom (resFixedTrivIso).hom`
followed by the genuine group-cohomology inflation `inf (Rep.res π M) π.ker`.

Proof: `π = e.toMonoidHom ∘ mk' π.ker`, so `map_comp` splits the composite;
`groupCohomology.map_congr` closes the identification because the two coefficient morphisms
compose to the identity on underlying vectors. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — inflation factorization (group level)
lemma map_id_eq_map_resFixedTriv_comp_inf (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (M : Rep ℤ Γ) (n : ℕ) :
    groupCohomology.map π (𝟙 (Rep.res π M)) n
      = groupCohomology.map (kerQuotEquiv π hπ).toMonoidHom
          (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) M).hom n
        ≫ TateCohomology.inf (Rep.res π M) π.ker n := by
  rw [← groupCohomology.map_comp]
  refine groupCohomology.map_congr (φ := 𝟙 (Rep.res π M)) (comp_kerQuotEquiv_mk' π hπ).symm
    ?_ n
  ext a
  simp only [Rep.hom_id, Representation.IntertwiningMap.toLinearMap_id, LinearMap.id_coe, id_eq,
    Rep.hom_comp, ConcreteCategory.hom_ofHom, Representation.IntertwiningMap.comp_toLinearMap,
    Rep.resMap_hom_toLinearMap, LinearMap.coe_comp, Submodule.coe_subtype,
    Representation.IntertwiningMap.coe_toLinearMap, Function.comp_apply]
  exact (resFixedTrivIso_hom_hom_apply π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) M a).symm

omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- **Inflation factorization** (bridge (2), Tate level).  The honest Tate
quotient inflation `tateSurjInflation π M i` factors, through the compatible-pair
Tate iso `Φ = tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ) resFixedTrivIso`,
as `Φ.hom` followed by the Tate transport (via the comparison isos
`tateCohomologyIsoGroupCohomology`) of the genuine group-cohomology inflation
`inf (Rep.res π M) π.ker i.toNat`.

The `[NeZero i.toNat]` instance is available from `2 ≤ i` at every use site
(`haveI : NeZero i.toNat := ⟨by omega⟩`); it is required to *name* the positive-degree
Tate ≅ group-cohomology comparison isos in the statement. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — inflation factorization (Tate level)
theorem tateSurjInflation_eq_infFactor (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (M : Rep ℤ Γ) (i : ℤ) (hi : 2 ≤ i) [NeZero i.toNat] :
    tateSurjInflation π M i hi
      = eqToHom (show tateCohomology M i
            = tateCohomology M (i.toNat : ℤ) by
              rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i)]) ≫
          (TateCohomology.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ)
            (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) M)
            (i.toNat : ℤ)).hom ≫
          ((TateCohomology.tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants (Rep.res π M) π.ker) i.toNat).hom ≫
            TateCohomology.inf (Rep.res π M) π.ker i.toNat ≫
            (TateCohomology.tateCohomologyIsoGroupCohomology (Rep.res π M) i.toNat).inv) ≫
          eqToHom (show tateCohomology (Rep.res π M) (i.toNat : ℤ)
            = tateCohomology (Rep.res π M) i by
              rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i)]) := by
  have hint := TateCohomology.tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology
    (kerQuotEquiv π hπ) (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) M) i.toNat
  -- Transform the RHS: intertwine `Φ.hom ≫ isoGC.hom` back to `isoGC.hom ≫ map e φ`,
  -- then re-fuse `map e φ ≫ inf` into `map π 𝟙` via the group-level factorization.
  rw [tateSurjInflation, map_id_eq_map_resFixedTriv_comp_inf π hπ M i.toNat]
  simp only [Category.assoc]
  rw [reassoc_of% hint]

end ClassFieldTheory
