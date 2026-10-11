/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryaginNat

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateSurjInflationDelta

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.FunctorialTate

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateExplicit

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.Inflation

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.NaturalityGroupIso

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Basic


/-!
# The deflation–cup projection identity (uniform-in-modules Tate predicate)

For a **surjection of finite discrete groups** `π : Γ' ↠ Γ` (so `Δ = ker π`,
`Γ' ⧸ Δ ≅ Γ`), the change-of-quotient naturality of the Nakayama–Tate finite
heart is governed — per blueprint `rem:finrec-inflation-lean` — by the
**deflation–cup projection identity** `eq:finrec-infl-cup`, *not* by any
transport of a Tate–Nakayama res/cor square.  This module provides the
**uniform-in-modules** predicate

  `DeflCupAt π hπ p q hp hq hpq`,

capturing the Tate deflation–cup projection identity at integer bidegree `(p, q)`
(with `2 ≤ p`, `q ≤ 0`, `2 ≤ p + q`) — honest inflation `tateSurjInflation` on
the `X`/`Z` (first / target) slots and quotient **deflation** `tateSurjDeflation`
on the `Y` (second) slot:

  `tateCup (res φ) (inf x) y = inf_Z (tateCup φ x (defl y))`  in `Ĥ^{p+q}(Γ', res Z)`.

It mirrors `groupCohomology.TateCorProjAt` (`CFT/Cup/FunctorialTate.lean`), the analogous
corestriction-projection predicate, so that the dimension-shift descent steps
(`class-formations-8-3-1-1-1-1-1-4-1-2-1-1-2-1-4`) can consume the Tate-cup
`δ`-machinery (`IsTateCup.delta_left` / `IsTateCup.delta_right`, `cupH_delta_left`
/ `cupH_delta_right`) exactly as `groupCohomology.tateCup_cor_proj` does.

## Main definitions

* `tateSurjDeflation` — the honest quotient deflation `Ĥ^q(Γ', res π Y) ⟶ Ĥ^q(Γ, Y)`
  at general Tate degree `q ≤ 0` (the `Y`-slot map; the general-degree, no
  `Module.Free`/`Module.Finite` sibling of
  `ClassFieldTheory.finiteHeartADeflation`).
* `DeflCupAt` — the uniform-in-modules deflation–cup projection predicate.

## Main statements (base case)

* `DeflCupAt` base slot (`deflCupAt` scaffolding): the degree-`0` deflation-slot
  case, reconciling `ClassFieldTheory.infl_cup` to the surjection framework.

Source anchors: `blueprint.tex eq:finrec-infl-cup`, `rem:finrec-inflation-lean`,
`prop:finrec-inflation`, `foundations:inf-res` (Prop. 1.29).
-/

@[expose] public section

open CategoryTheory MonoidalCategory groupCohomology
open TateCohomology TateCohomology ClassFieldTheory ContinuousCohomology groupCohomology

namespace ClassFieldTheory

-- `Fintype` out of `[Finite]` (`tateCohomology`, `TateCohomology.δ`): `port-source` carried a
-- file-level `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1)
-- forbids. A named local instance is `instanceReducible`, so statements stay defeq-interchangeable
-- with the `Fintype.ofFinite _` spelling of the neighbouring modules.
noncomputable local instance instFintypeOfFiniteDeflationCupProjection
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]

/-! ## The `Y`-slot quotient deflation at general Tate degree -/

/-- **Honest quotient deflation across a surjection** `π : Γ' ↠ Γ` at general Tate
degree `q ≤ 0` (`prop:finrec-inflation`, right vertical / `eq:finrec-infl-cup`).
For a `Γ`-module `Y` inflated to `Γ'` (`Rep.res π Y`), this is the genuine quotient
**deflation** `Ĥ^q(Γ', Rep.res π Y) ⟶ Ĥ^q(Γ, Y)` — the norm/fibre-sum transfer for
the normal subgroup `ker π ⊴ Γ'` — **not** the subgroup corestriction `tateCor`.

It is the honest Tate deflation `ContinuousCohomology.deflation (Rep.res π Y)
π.ker q` transported back to `Ĥ^q(Γ, Y)` along the compatible pair
`(kerQuotEquiv π hπ, resFixedTrivIso π (kerQuotEquiv π hπ) _)`.  This is the
general-degree, coefficient-unconstrained sibling of
`ClassFieldTheory.finiteHeartADeflation` (which specialises `q = 2 - i` and
carries `[Module.Free ℤ Y]`/`[Module.Finite ℤ Y]`). -/
-- blueprint.tex eq:finrec-infl-cup — A-side quotient deflation (norm over ker π), general degree
noncomputable def tateSurjDeflation (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (Y : Rep ℤ Γ) (q : ℤ) (hq : q ≤ 0) :
    tateCohomology (Rep.res π Y) q ⟶ tateCohomology Y q :=
  ContinuousCohomology.deflation (Rep.res π Y) π.ker q hq ≫
    (TateCohomology.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ)
      (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) Y) q).inv

/-- `tateSurjDeflation` specialises `finiteHeartADeflation` at `q = 2 - i`:
for a `ℤ`-free finite `Γ`-module `A` and `i ≥ 2`, the two agree definitionally. -/
-- blueprint.tex eq:finrec-infl-cup — reconciliation with the heart-side deflation
theorem tateSurjDeflation_eq_finiteHeartADeflation (π : Γ' →* Γ)
    (hπ : Function.Surjective π) (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A]
    (i : ℤ) (hi : 2 ≤ i) :
    tateSurjDeflation π hπ A (2 - i) (by omega) = finiteHeartADeflation π hπ A i hi :=
  rfl

/-! ## The uniform-in-modules deflation–cup projection predicate -/

-- blueprint.tex eq:finrec-infl-cup — deflation–cup projection identity, uniform in `X Y Z φ`
/-- **`DeflCupAt π hπ p q hp hq hpq`** asserts the Tate deflation–cup projection
identity at integer bidegree `(p, q)` (`2 ≤ p`, `q ≤ 0`, `2 ≤ p + q`) *uniformly*
over all `Γ`-modules `X Y Z` and pairings `φ : X ⊗ Y ⟶ Z`:

  `tateCup (res φ) (inf x) y = inf_Z (tateCup φ x (defl y))`   in `Ĥ^{p+q}(Γ', res Z)`,

where `inf = tateSurjInflation` on the `X`/`Z` slots and `defl =
tateSurjDeflation` on the `Y` slot.  This uniformity is what lets the
dimension-shift descent feed the `(p, q)` hypothesis at the shifted modules, in
exact analogy with `groupCohomology.TateCorProjAt`.  The slot orientation (inflation on
the first slot, deflation on the second) matches the finite-heart consumer
`ClassFieldTheory.nakayamaPairing_inf_eq`
(`nakayamaPairing = tateCup Hom(A,C) A C (evalPairing) i (2-i)`). -/
@[implicit_reducible]
def DeflCupAt (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (p q : ℤ) (hp : 2 ≤ p) (hq : q ≤ 0) (hpq : 2 ≤ p + q) : Prop :=
  ∀ (X Y Z : Rep ℤ Γ) (φ : X ⊗ Y ⟶ Z)
    (x : tateCohomology X p)
    (y : tateCohomology (Rep.res π Y) q),
    (tateCup (Rep.res π X) (Rep.res π Y) (Rep.res π Z)
        ((Rep.resFunctor π).map φ) p q).hom
        ((tateSurjInflation π X p hp).hom x ⊗ₜ[ℤ] y)
      = (tateSurjInflation π Z (p + q) hpq).hom
          ((tateCup X Y Z φ p q).hom (x ⊗ₜ[ℤ] (tateSurjDeflation π hπ Y q hq).hom y))

/-! ## Base slot: the deflation–cup identity in the surjection framework -/

/-- **`zrepResKerIso` — the trivial-`ℤ`-module relabel across `kerQuotEquiv`.**
Restricting the trivial `Γ`-module `ℤ` along the kernel-quotient iso
`kerQuotEquiv π hπ : (Γ' ⧸ ker π) ≃* Γ` gives the trivial `(Γ' ⧸ ker π)`-module
`ℤ`.  Both sides are `Rep.trivial ℤ · ℤ`, so the underlying `ℤ`-linear map is the
identity and equivariance is the pointwise identity of two trivial actions.  This
is the compatible-coefficient half needed to relabel `β ∈ Ĥ²(Γ, ℤ)` to
`β_i ∈ Ĥ²(Γ' ⧸ ker π, ℤ)` for feeding `infl_cup`.  It is the inverse of
`ClassFieldTheory.zrepCompatIso` at `kerQuotEquiv π hπ` (an implicit-reducible
relabel). -/
-- blueprint.tex rem:finrec-inflation-lean ((ℤ) relabel across kerQuotEquiv)
@[implicit_reducible]
noncomputable def zrepResKerIso (π : Γ' →* Γ) (hπ : Function.Surjective π) :
    Rep.res (kerQuotEquiv π hπ).toMonoidHom (Zrep (G := Γ))
      ≅ (Zrep (G := Γ' ⧸ π.ker)) :=
  (zrepCompatIso (kerQuotEquiv π hπ)).symm

omit [Finite Γ'] [Finite Γ] in
/-- **Underlying map of `zrepResKerIso`**: the identity of `ℤ` (`LinearEquiv.refl`).  The
API consumers use instead of unfolding the iso. -/
theorem zrepResKerIso_hom_hom_apply (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (x : (Rep.res (kerQuotEquiv π hπ).toMonoidHom (Zrep (G := Γ))).V) :
    (zrepResKerIso π hπ).hom.hom x = x :=
  rfl

/-- **Unfolding API for `tateSurjInflation` at the literal degree `2`** (the numeral `2 : ℤ`
is not syntactically `((2 : ℕ) : ℤ)`, so `tateSurjInflation_natCast` does not rewrite it). -/
theorem tateSurjInflation_two (π : Γ' →* Γ) (M : Rep ℤ Γ) :
    tateSurjInflation π M 2 (le_refl 2)
      = (TateCohomology.tateCohomologyIsoGroupCohomology M 2).hom
        ≫ groupCohomology.map π (𝟙 (Rep.res π M)) 2
        ≫ (TateCohomology.tateCohomologyIsoGroupCohomology (Rep.res π M) 2).inv :=
  rfl

-- blueprint.tex foundations:inf-res (Prop. 1.29) — cochain form of `tateSurjInflation` at degree 2
/-- **Cochain form of `tateSurjInflation` at Tate degree `2`.**  For a group hom
`π : Γ' →* Γ`, `M : Rep ℤ Γ` and an inhomogeneous `2`-cocycle `y : (Fin 2 → Γ) → M`,
the honest surjection inflation sends the Tate class of `y` to the Tate class of
the pulled-back cochain `σ ↦ y (π ∘ σ)` (`groupCohomology.pull` along `π`, identity
coefficient).  This unfolds `tateSurjInflation` (`groupCohomology.map π 𝟙`
transported through the `Ĥ² ≅ H²` comparison isos) and applies
`groupCohomology.map_π_cocyclesMk`. -/
theorem tateSurjInflation_tateCocycleClass (π : Γ' →* Γ) (M : Rep ℤ Γ)
    (y : (Fin 2 → Γ) → M) (hy : inhomogeneousCochains.d M 2 y = 0) :
    (tateSurjInflation π M 2 (le_refl 2)).hom (groupCohomology.tateCocycleClass M 2 y hy)
      = groupCohomology.tateCocycleClass (Rep.res π M) 2
          (groupCohomology.pull π (𝟙 (Rep.res π M)) 2 y)
          (groupCohomology.d_pull_eq_zero π (𝟙 (Rep.res π M)) 2 y hy) := by
  rw [tateSurjInflation_two]
  simp only [groupCohomology.tateCocycleClass, ModuleCat.comp_apply]
  rw [Iso.inv_hom_id_apply, groupCohomology.map_π_cocyclesMk]

-- blueprint.tex foundations:inf-res (Prop. 1.29) — cochain form of `tateSurjInflation`
-- at any degree ≥ 2
/-- **Cochain form of `tateSurjInflation` at arbitrary positive Tate degree `n ≥ 2`**
(route-A ingredient (iii), general-degree generalization of
`tateSurjInflation_tateCocycleClass`).  For a group hom `π : Γ' →* Γ`,
`M : Rep ℤ Γ`, a natural number `n ≥ 2` and an inhomogeneous `n`-cocycle
`y : (Fin n → Γ) → M`, the honest surjection inflation (realized in this positive
degree by the contravariant group-cohomology change-of-group map
`groupCohomology.map π (𝟙 (Rep.res π M)) n` — i.e. the pull-back along `π` /
`groupCohomology.cochainsMap π`) sends the Tate class of `y` to the Tate class of
the pulled-back cochain `σ ↦ y (π ∘ σ)` (`groupCohomology.pull` along `π`, identity
coefficient).  Proof: unfold `tateSurjInflation` (noting `(n : ℤ).toNat = n`
definitionally, so the internal degree relabels are identities) to
`groupCohomology.map π 𝟙` transported through the `Ĥⁿ ≅ Hⁿ` comparison isos, then
apply `groupCohomology.map_π_cocyclesMk`.  This is the inflation cochain leg the deflation–cup
assembly pushes through the first (`X`, `p ≥ 2`) and output (`Z`, `p + q ≥ 2`)
cup slots. -/
theorem tateSurjInflation_tateCocycleClass_gen (π : Γ' →* Γ) (M : Rep ℤ Γ)
    (n : ℕ) (hn : 2 ≤ n) (y : (Fin n → Γ) → M)
    (hy : inhomogeneousCochains.d M n y = 0) :
    haveI : NeZero n := ⟨by omega⟩
    (tateSurjInflation π M (n : ℤ) (by exact_mod_cast hn)).hom
        (groupCohomology.tateCocycleClass M n y hy)
      = groupCohomology.tateCocycleClass (Rep.res π M) n
          (groupCohomology.pull π (𝟙 (Rep.res π M)) n y)
          (groupCohomology.d_pull_eq_zero π (𝟙 (Rep.res π M)) n y hy) := by
  have : NeZero n := ⟨by omega⟩
  rw [tateSurjInflation_natCast]
  simp only [groupCohomology.tateCocycleClass, ModuleCat.comp_apply]
  rw [Iso.inv_hom_id_apply, groupCohomology.map_π_cocyclesMk]

-- blueprint.tex foundations:conj (Prop. 1.18) — cochain form of the compatible-pair Tate iso, deg 2
/-- **Cochain form of the compatible-pair Tate iso `tateCohomologyIsoOfCompatiblePair`
at degree `2`.**  For a group isomorphism `e : H₁ ≃* H₂`, a compatible coefficient
iso `φ : Rep.res e B ≅ A`, and an inhomogeneous `2`-cocycle `y : (Fin 2 → H₂) → B`,
the induced Tate iso sends the class of `y` to the class of the relabeled cochain
`groupCohomology.pull e.toMonoidHom φ.hom 2 y` (reindex the group arguments by `e`, then
apply the coefficient map `φ`).  Obtained by transporting
`tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology` (which reduces the
Tate iso to `groupCohomology.map e φ`) through `groupCohomology.map_π_cocyclesMk`. -/
theorem tateCohomologyIsoOfCompatiblePair_hom_tateCocycleClass
    {H₁ H₂ : Type} [Group H₁] [Group H₂] [Finite H₁] [Finite H₂]
    (e : H₁ ≃* H₂) {A : Rep ℤ H₁} {B : Rep ℤ H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A)
    (y : (Fin 2 → H₂) → B) (hy : inhomogeneousCochains.d B 2 y = 0) :
    (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ 2).hom
        (groupCohomology.tateCocycleClass B 2 y hy)
      = groupCohomology.tateCocycleClass A 2
          (groupCohomology.pull e.toMonoidHom φ.hom 2 y)
          (groupCohomology.d_pull_eq_zero e.toMonoidHom φ.hom 2 y hy) := by
  have hcmp := TateCohomology.tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology
    e φ 2
  have happ := congrArg
    (fun m : tateCohomology B 2 ⟶ _ => m.hom (groupCohomology.tateCocycleClass B 2 y hy))
    hcmp
  simp only [ModuleCat.comp_apply, groupCohomology.tateCocycleClass] at happ
  rw [Iso.inv_hom_id_apply, groupCohomology.map_π_cocyclesMk] at happ
  have hgoal := congrArg
    (fun t => (TateCohomology.tateCohomologyIsoGroupCohomology A 2).inv.hom t) happ
  simp only at hgoal
  rw [Iso.hom_inv_id_apply] at hgoal
  simp only [groupCohomology.tateCocycleClass]
  exact hgoal

-- blueprint.tex eq:finrec-infl-cup — LHS reconciliation (norm-quotient z bridge + ℤ-slot inflation)
/-- **`inflCupSurj_lhs` — LHS reconciliation of `inflCupSurj` to `infl_cup`.**
Rewrites the surjection-framework left cup
`z ∪ inf β` (with `inf = tateSurjInflation`, `defl` implicit) into the
`infl_cup` presentation: `z` transported to the norm-quotient cokernel via
`tateCohomologyIsoNormQuotient` (piece 1, an `inv_hom` collapse) and the
ℤ-inflation `tateInfZ2 π.ker` applied to the relabeled class `β_i` (piece 2, the
`tateInfZ2 π.ker` ⇝ `tateSurjInflation π Zrep 2` identity, both `TateCohomology.inf …
2` of `Zrep` differing only by the `kerQuotEquiv` relabel on the source).  Carries
no cup-identity content — pure transport bookkeeping, strictly smaller than
`inflCupSurj`. -/
theorem inflCupSurj_lhs (π : Γ' →* Γ) (hπ : Function.Surjective π) (Z : Rep ℤ Γ)
    (z : tateCohomology (Rep.res π Z) 0)
    (β : tateCohomology (Zrep (G := Γ)) 2) :
    (nakayamaCup (Rep.res π Z)).hom
        (z ⊗ₜ[ℤ] (tateSurjInflation π (Zrep (G := Γ)) 2 (by norm_num)).hom β)
      = (nakayamaCup (Rep.res π Z)).hom
          ((tateCohomologyIsoNormQuotient (Rep.res π Z)).inv.hom
              ((tateCohomologyIsoNormQuotient (Rep.res π Z)).hom.hom z)
            ⊗ₜ[ℤ] (tateInfZ2 π.ker).hom
              ((TateCohomology.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ)
                  (zrepResKerIso π hπ) 2).hom β)) := by
  -- Represent `β` by an inhomogeneous `2`-cocycle on `Γ`.
  obtain ⟨βc, hβc, rfl⟩ := ContinuousCohomology.exists_tateCocycleClass (Zrep : Rep ℤ Γ) 2 β
  -- Piece 1: the norm-quotient `inv ∘ hom` collapses on `z`.
  rw [Iso.hom_inv_id_apply]
  -- Piece 2: reconcile the two ℤ-slot inflations on the cocycle class.
  refine congrArg (nakayamaCup (Rep.res π Z)).hom ?_
  rw [tateSurjInflation_tateCocycleClass,
    tateCohomologyIsoOfCompatiblePair_hom_tateCocycleClass, tateInfZ2_tateCocycleClass]
  -- The two ℤ-slot cochains coincide: `σ ↦ βc (π ∘ σ)` either way
  -- (`kerQuotEquiv (mk x) = π x`; both coefficient maps act as the identity).
  refine congrArg (fun w => z ⊗ₜ[ℤ] w) ?_
  refine tateCocycleClass_congr _ 2 _ _ ?_
  funext σ
  rw [pull_apply, pull_apply]
  simp only [Rep.hom_id, Representation.IntertwiningMap.toLinearMap_id,
    LinearMap.id_coe, id_eq, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, kerQuotEquiv_mk,
    Representation.IntertwiningMap.coe_toLinearMap]
  exact (zrepResKerIso_hom_hom_apply π hπ _).symm

/-- **`deflCoeffIso π hπ Z n` — the deflation-side coefficient iso.**  The
compatible-pair Tate isomorphism `Ĥⁿ(Γ, Z) ≅ Ĥⁿ(Γ' ⧸ ker π, (res π Z)^{ker π})`
built from the SAME pair `(kerQuotEquiv π hπ, resFixedTrivIso π (kerQuotEquiv π hπ) _ Z)`
that already sits inside `tateSurjDeflation`/`finiteHeartADeflation`.  Named so that
the three RHS-reconciliation pieces below and the glue all refer to one syntactic
term, and so that its `.inv` post-composed with `ContinuousCohomology.deflation` is
*definitionally* `tateSurjDeflation`. -/
-- blueprint.tex eq:finrec-infl-cup — deflation-side coefficient iso (shared compatible pair κ)
noncomputable def deflCoeffIso (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (Z : Rep ℤ Γ) (n : ℤ) :
    tateCohomology Z n ≅
      tateCohomology ((Rep.res π Z).quotientToInvariants π.ker) n :=
  TateCohomology.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ)
    (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) Z) n

/-- **`deflCoeffIso` as a compatible-pair iso**, with the pair's hypothesis spelled by the
named lemma `kerQuotEquiv_mk`.  The API consumers rewrite with instead of unfolding. -/
theorem deflCoeffIso_eq (π : Γ' →* Γ) (hπ : Function.Surjective π) (Z : Rep ℤ Γ) (n : ℤ) :
    deflCoeffIso π hπ Z n
      = TateCohomology.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ)
          (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) Z) n :=
  rfl

/-- **`tateSurjDeflation` through `deflCoeffIso`**: the honest deflation followed by the
inverse of the deflation-side coefficient iso (the two share the compatible pair).  The API
consumers rewrite with instead of unfolding either definition. -/
theorem tateSurjDeflation_eq_deflation_comp_deflCoeffIso_inv (π : Γ' →* Γ)
    (hπ : Function.Surjective π) (Y : Rep ℤ Γ) (q : ℤ) (hq : q ≤ 0) :
    tateSurjDeflation π hπ Y q hq
      = ContinuousCohomology.deflation (Rep.res π Y) π.ker q hq ≫ (deflCoeffIso π hπ Y q).inv :=
  rfl

-- blueprint.tex eq:finrec-infl-cup — piece 4 (outer inflation: tateInf2 ⇝ tateSurjInflation)
/-- **`inflCupSurj_inflBridge` — piece 4 (outer inflation).**  The section-fixed
Tate-degree-`2` inflation `tateInf2 (res π Z) π.ker` (inflation along
`mk' : Γ' ↠ Γ' ⧸ ker π`) equals the surjection-framework inflation
`tateSurjInflation π Z 2` (inflation along `π`) precomposed with the
deflation-side coefficient iso `deflCoeffIso`.  Both are `TateCohomology.inf … 2`
transported through `tateCohomologyIsoGroupCohomology`, differing only by the
`kerQuotEquiv` relabel of the source `Ĥ²` and the coefficient iso `κ`. -/
theorem inflCupSurj_inflBridge (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (Z : Rep ℤ Γ)
    (w : tateCohomology ((Rep.res π Z).quotientToInvariants π.ker) 2) :
    (tateInf2 (Rep.res π Z) π.ker).hom w
      = (tateSurjInflation π Z 2 (by norm_num)).hom ((deflCoeffIso π hπ Z 2).inv.hom w) := by
  -- Length (rule 6): necessary (~40 lines: reduce to `κ.hom u`, then one cocycle computation);
  -- no reusable piece to extract; direct, not circular.
  -- It suffices to prove the identity on `w = κ.hom u` for `u : Ĥ²(Γ, Z)`; the
  -- original goal follows by taking `u = κ.inv w` and collapsing `κ.hom (κ.inv w) = w`.
  suffices h : ∀ u, (tateInf2 (Rep.res π Z) π.ker).hom ((deflCoeffIso π hπ Z 2).hom.hom u)
      = (tateSurjInflation π Z 2 (by norm_num)).hom u by
    have hh := h ((deflCoeffIso π hπ Z 2).inv.hom w)
    rwa [Iso.inv_hom_id_apply] at hh
  intro u
  -- Represent `u` by an inhomogeneous `2`-cocycle on `Γ`.
  obtain ⟨y, hy, rfl⟩ := ContinuousCohomology.exists_tateCocycleClass Z 2 u
  -- The pulled-back (inflated) cochain on `Γ'`, computed two ways.
  set c₂ := groupCohomology.pull (kerQuotEquiv π hπ).toMonoidHom
      (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) Z).hom 2 y with hc₂
  -- Both inflations produce the cochain `σ ↦ y (π ∘ σ)` (the ℤ-relabel `kerQuotEquiv`
  -- and the trivial-kernel coefficient descent both act as the identity on values).
  have hcoch : (fun σ => (c₂ (fun i => QuotientGroup.mk (σ i))).1)
      = groupCohomology.pull π (𝟙 (Rep.res π Z)) 2 y := by
    funext σ
    rw [hc₂, groupCohomology.pull_apply, groupCohomology.pull_apply]
    simp only [MulEquiv.coe_toMonoidHom, kerQuotEquiv_mk, Rep.hom_id,
      Representation.IntertwiningMap.toLinearMap_id, LinearMap.id_coe, id_eq,
      Representation.IntertwiningMap.coe_toLinearMap]
    exact resFixedTrivIso_hom_hom_apply π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) Z _
  have hc₂d : inhomogeneousCochains.d ((Rep.res π Z).quotientToInvariants π.ker) 2 c₂ = 0 :=
    groupCohomology.d_pull_eq_zero _ _ 2 y hy
  have hinfl : inhomogeneousCochains.d (Rep.res π Z) 2
      (fun σ => (c₂ (fun i => QuotientGroup.mk (σ i))).1) = 0 := by
    rw [hcoch]; exact groupCohomology.d_pull_eq_zero π (𝟙 (Rep.res π Z)) 2 y hy
  -- Coefficient-iso `κ.hom` on the class sends it to the class of `c₂`.
  have e_pair : (deflCoeffIso π hπ Z 2).hom.hom (groupCohomology.tateCocycleClass Z 2 y hy)
      = groupCohomology.tateCocycleClass ((Rep.res π Z).quotientToInvariants π.ker) 2 c₂ hc₂d := by
    rw [deflCoeffIso_eq]
    exact tateCohomologyIsoOfCompatiblePair_hom_tateCocycleClass (kerQuotEquiv π hπ)
      (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) Z) y hy
  -- `tateInf2` on the `c₂`-class gives the inflated class `σ ↦ (c₂ σ̄).1`.
  have e_inf : (tateInf2 (Rep.res π Z) π.ker).hom
        (groupCohomology.tateCocycleClass ((Rep.res π Z).quotientToInvariants π.ker) 2 c₂ hc₂d)
      = groupCohomology.tateCocycleClass (Rep.res π Z) 2
          (fun σ => (c₂ (fun i => QuotientGroup.mk (σ i))).1) hinfl :=
    tateInf2_tateCocycleClass (Rep.res π Z) π.ker c₂ hc₂d hinfl
  rw [e_pair, e_inf, tateSurjInflation_tateCocycleClass]
  -- The two cochains coincide (`hcoch`), so the classes agree.
  exact tateCocycleClass_congr (Rep.res π Z) 2 hinfl
    (groupCohomology.d_pull_eq_zero π (𝟙 (Rep.res π Z)) 2 y hy) hcoch

-- blueprint.tex eq:finrec-infl-cup — piece 3
-- (deflation slot: FiniteReciprocity ⇝ ProfiniteCohomology)
/-- **`inflCupSurj_deflBridge` — piece 3 (deflation slot).**  The
`ClassFieldTheory.deflation`-cokernel value (deflation of the cokernel of
`tateH0Norm`, read back to `Ĥ⁰` via `tateCohomologyIsoNormQuotient` on both ends)
equals the honest degree-`0` Tate deflation `ContinuousCohomology.deflation …
0`.  This is the load-bearing `Ĥ⁰_T`-presentation identity between the
cokernel-of-`tateH0Norm` presentation and the `deflationTateZero` presentation. -/
theorem inflCupSurj_deflBridge (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (Z : Rep ℤ Γ) (z : tateCohomology (Rep.res π Z) 0) :
    (tateCohomologyIsoNormQuotient
            ((Rep.res π Z).quotientToInvariants π.ker)).inv.hom
        ((ClassFieldTheory.deflation (Rep.res π Z) π.ker).hom
          ((tateCohomologyIsoNormQuotient (Rep.res π Z)).hom.hom z))
      = (ContinuousCohomology.deflation (Rep.res π Z) π.ker 0 (le_refl 0)).hom z := by
  -- `hπ` is kept for the statement (`port-source`'s binder; binder names are text, TechDebt §21).
  have _ := hπ
  -- Represent `z` by an invariant `b ∈ (res π Z)^{Γ'}` (as in the `infl_cup` proof).
  obtain ⟨b, rfl⟩ := ContinuousCohomology.exists_tateH0Class (Rep.res π Z) z
  -- RHS: degree-`0` deflation on the invariant-represented class is the identity on `b`
  -- (`deflation_tateH0Class`: `def(tateH0Class b) = tateH0Class (invariantsInclToFixed b)`).
  rw [ContinuousCohomology.deflation_tateH0Class]
  -- Step-5 identity reconciling the two `H⁰`-coefficient identities `(B^Δ)^{Γ/Δ} = B^Γ`:
  -- the `ClassFieldTheory.invariantsQuotientId` (inflation-degree-`0` iso) inverse on
  -- `(H0Iso B).inv b` is the `invariantsInclToFixed` identity `A^G ↪ (A^U)^{G/U}`.
  have step5 :
      (ClassFieldTheory.invariantsQuotientId (Rep.res π Z) π.ker).inv.hom
          ((groupCohomology.H0Iso (Rep.res π Z)).inv.hom b)
        = (groupCohomology.H0Iso
              ((Rep.res π Z).quotientToInvariants π.ker)).inv.hom
            (ContinuousCohomology.invariantsInclToFixed (Rep.res π Z) π.ker b) := by
    have hE : ClassFieldTheory.invariantsQuotientId (Rep.res π Z) π.ker =
        groupCohomology.H0Iso ((Rep.res π Z).quotientToInvariants π.ker) ≪≫
          ClassFieldTheory.invariantsQuotientIso (Rep.res π Z) π.ker ≪≫
            (groupCohomology.H0Iso (Rep.res π Z)).symm := by
      apply Iso.ext
      change TateCohomology.inf (Rep.res π Z) π.ker 0 = _
      simp only [Iso.trans_hom, Iso.symm_hom]
      exact ClassFieldTheory.inf_zero_eq (Rep.res π Z) π.ker
    have hinv : (ClassFieldTheory.invariantsQuotientId (Rep.res π Z) π.ker).inv =
        (groupCohomology.H0Iso (Rep.res π Z)).hom ≫
          (ClassFieldTheory.invariantsQuotientIso (Rep.res π Z) π.ker).inv ≫
            (groupCohomology.H0Iso ((Rep.res π Z).quotientToInvariants π.ker)).inv := by
      rw [hE, Iso.trans_inv, Iso.trans_inv, Iso.symm_inv, Category.assoc]
    rw [hinv]
    simp only [ModuleCat.comp_apply, Iso.inv_hom_id_apply]
    rfl
  -- LHS: transport `tateH0Class B b` to the norm-quotient cokernel presentation
  -- (`tateCohomologyIsoNormQuotient_inv_cokernelπ_H0Iso_inv`), collapse the `hom ∘ inv`,
  -- apply the cokernel-representative description of `def` (`deflation_apply_π`), use step 5,
  -- and read back to `Ĥ⁰(K)` via the same norm-quotient bridge.
  rw [← groupCohomology.tateCohomologyIsoNormQuotient_inv_cokernelπ_H0Iso_inv (Rep.res π Z) b,
    Iso.inv_hom_id_apply, ClassFieldTheory.deflation_apply_π, step5,
    groupCohomology.tateCohomologyIsoNormQuotient_inv_cokernelπ_H0Iso_inv]

-- blueprint.tex eq:finrec-infl-cup — piece 5 (cup coefficient functoriality across κ)
/-- **`inflCupSurj_cupBridge` — piece 5 (cup coefficient functoriality).**  The
quotient-group cup `nakayamaCup ((res π Z)^{ker π})` relabels to the `Γ`-side cup
`nakayamaCup Z` through the deflation-side coefficient iso `deflCoeffIso` on the
`C`-slot (degrees `0` and `2`) and the ℤ-relabel `zrepResKerIso` on the ℤ-slot —
i.e. naturality of `groupCohomology.tateCup` in the coefficient module applied to the
compatible pair `κ` (`trivPairing` is natural).  The ℤ-slot relabel on the input
`(zrepResKerIso) 2` cancels against the compatible-pair inverse, leaving `b`. -/
theorem inflCupSurj_cupBridge (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (Z : Rep ℤ Γ)
    (a : tateCohomology ((Rep.res π Z).quotientToInvariants π.ker) 0)
    (b : tateCohomology (Zrep (G := Γ)) 2) :
    (deflCoeffIso π hπ Z 2).inv.hom
        ((nakayamaCup ((Rep.res π Z).quotientToInvariants π.ker)).hom
          (a ⊗ₜ[ℤ] (TateCohomology.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ)
              (zrepResKerIso π hπ) 2).hom b))
      = (nakayamaCup Z).hom ((deflCoeffIso π hπ Z 0).inv.hom a ⊗ₜ[ℤ] b) := by
  -- Length (rule 6): necessary (~40 lines: two slot relabels + `tateCup_compatiblePair`);
  -- no extraction (the `hφ` square has no second consumer); direct, not circular.
  -- The quotient-group cup relabels to the `Γ`-side cup through the compatible
  -- pair `κ = (kerQuotEquiv, resFixedTrivIso)` (C-slot) and `zrepResKerIso`
  -- (ℤ-slot), by naturality of `groupCohomology.tateCup` in the coefficient module
  -- (`tateCup_compatiblePair`) applied to the trivial pairing (which is natural,
  -- `cupCoeff_trivPairing_groupIso`).
  set e := kerQuotEquiv π hπ with he_def
  set φA := resFixedTrivIso π e (kerQuotEquiv_mk π hπ) Z with hφA_def
  -- `deflCoeffIso` in compatible-pair form (proof irrelevance on the `he` field).
  have hdc : ∀ n, deflCoeffIso π hπ Z n
      = TateCohomology.tateCohomologyIsoOfCompatiblePair e φA n := deflCoeffIso_eq π hπ Z
  -- The ℤ-slot relabel `zrepResKerIso` is the `zrepCompatIso` identity relabel.
  have hzz : (zrepResKerIso π hπ).hom = (zrepCompatIso e).symm.hom := rfl
  -- `hφ`: the trivial-pairing square feeding `tateCup_compatiblePair`.
  have hφ : groupCohomology.cupCoeff e.toMonoidHom Z (Zrep (G := Γ))
        ((Rep.res π Z).quotientToInvariants π.ker) (Zrep (G := Γ' ⧸ π.ker))
        φA.hom (zrepResKerIso π hπ).hom
      ≫ trivPairing ((Rep.res π Z).quotientToInvariants π.ker)
      = (Rep.resFunctor e.toMonoidHom).map (trivPairing Z) ≫ φA.hom := by
    have h := ClassFieldTheory.cupCoeff_trivPairing_groupIso (e := e)
      (C₂ := Z) (C₁ := (Rep.res π Z).quotientToInvariants π.ker) φA.symm
    simpa only [hzz, Iso.symm_symm_eq] using h
  -- Compatible-pair (group-relabel) naturality of the Tate cup at degrees `(0, 2)`.
  have hcup := groupCohomology.tateCup_compatiblePair (k := ℤ) e
    Z (Zrep (G := Γ)) Z
    ((Rep.res π Z).quotientToInvariants π.ker) (Zrep (G := Γ' ⧸ π.ker))
    ((Rep.res π Z).quotientToInvariants π.ker)
    φA (zrepResKerIso π hπ) φA
    (trivPairing Z) (trivPairing ((Rep.res π Z).quotientToInvariants π.ker))
    hφ 0 2
  -- The `nakayamaCup` on the quotient side relabels to the `Γ`-side `nakayamaCup`.
  -- The trailing degree cast `0 + 2 = 2` from `nakayamaCup` is definitional.
  have star : nakayamaCup ((Rep.res π Z).quotientToInvariants π.ker)
      = MonoidalCategory.tensorHom
          (TateCohomology.tateCohomologyIsoOfCompatiblePair e φA 0).inv
          (TateCohomology.tateCohomologyIsoOfCompatiblePair e (zrepResKerIso π hπ) 2).inv
        ≫ nakayamaCup Z
          ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair e φA 2).hom := by
    simp only [nakayamaCup]
    rw [hcup]
    simp only [Category.assoc]
    congr 1
  -- Finish elementwise.
  simp only [hdc]
  rw [star]
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.inv_hom_apply]

-- blueprint.tex eq:finrec-infl-cup — RHS reconciliation (deflation/tateInf2/coeff iso ⇝ surj API)
/-- **`inflCupSurj_rhs` — RHS reconciliation of `inflCupSurj` to `infl_cup`.**
Rewrites the surjection-framework right cup
`inf (defl z ∪ β)` (with `inf = tateSurjInflation`, `defl = tateSurjDeflation`)
into the `infl_cup` presentation on the quotient-invariants module
`(res π Z).quotientToInvariants π.ker`: the outer inflation
`tateInf2 (res π Z) π.ker` ⇝ `tateSurjInflation π Z 2` (piece 4, `kerQuotEquiv`
relabel on the source), the deflation slot
`(tateCohomologyIsoNormQuotient _).inv ∘ deflation (res π Z) π.ker` ⇝
`tateSurjDeflation π hπ Z 0` (piece 3, the `ClassFieldTheory.deflation`-cokernel
vs `ContinuousCohomology.deflation`-Ĥ⁰ bridge + compatible-pair transport), and the
cup coefficient `(res π Z).quotientToInvariants π.ker ≅ Z` via the compatible pair
`(kerQuotEquiv, resFixedTrivIso)` (piece 5, `nakayamaCup` coefficient
functoriality).  Carries no cup-identity content — pure transport bookkeeping,
strictly smaller than `inflCupSurj`. -/
theorem inflCupSurj_rhs (π : Γ' →* Γ) (hπ : Function.Surjective π) (Z : Rep ℤ Γ)
    (z : tateCohomology (Rep.res π Z) 0)
    (β : tateCohomology (Zrep (G := Γ)) 2) :
    (tateSurjInflation π Z 2 (by norm_num)).hom
          ((nakayamaCup Z).hom
            ((tateSurjDeflation π hπ Z 0 (le_refl 0)).hom z ⊗ₜ[ℤ] β))
      = (tateInf2 (Rep.res π Z) π.ker).hom
          ((nakayamaCup ((Rep.res π Z).quotientToInvariants π.ker)).hom
            ((tateCohomologyIsoNormQuotient
                  ((Rep.res π Z).quotientToInvariants π.ker)).inv.hom
                ((ClassFieldTheory.deflation (Rep.res π Z) π.ker).hom
                  ((tateCohomologyIsoNormQuotient (Rep.res π Z)).hom.hom z))
              ⊗ₜ[ℤ] (TateCohomology.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ)
                  (zrepResKerIso π hπ) 2).hom β)) := by
  -- Machine-checked reduction: rewrite the RHS through the three transport pieces
  -- (outer inflation, cup coefficient functoriality, deflation slot); the result
  -- is definitionally the LHS since `tateSurjDeflation = deflation ≫ (deflCoeffIso).inv`.
  rw [inflCupSurj_inflBridge π hπ Z, inflCupSurj_cupBridge π hπ Z,
    inflCupSurj_deflBridge π hπ Z]
  -- Remaining: `tateSurjDeflation = deflation ≫ (deflCoeffIso).inv` on the deflation slot.
  rw [tateSurjDeflation_eq_deflation_comp_deflCoeffIso_inv, ModuleCat.comp_apply]

-- blueprint.tex eq:finrec-infl-cup — base slot (ℤ/trivPairing, degree-0 deflation slot),
-- the surjection-framework restatement of `ClassFieldTheory.infl_cup`.
/-- **`inflCupSurj` — the deflation–cup identity, base slot, in the surjection
framework.**  For a surjection `π : Γ' ↠ Γ` (so `Δ = ker π`, `Γ' ⧸ Δ ≅ Γ`), a
`Γ`-module `Z`, a class `z ∈ Ĥ⁰(Γ', res π Z)` and `β ∈ Ĥ²(Γ, ℤ)`,

  `z ∪ inf β  =  inf (defl z ∪ β)`   in `Ĥ²(Γ', res π Z)`,

where the cups are the trivial-pairing `nakayamaCup`s, `inf = tateSurjInflation`
and `defl = tateSurjDeflation` (on the degree-`0` Tate slot).  Proved by a
**machine-checked reduction**: the LHS and RHS reconciliation lemmas
`inflCupSurj_lhs` / `inflCupSurj_rhs` rewrite both sides into the
`ClassFieldTheory.infl_cup` presentation (instantiated at `G := Γ'`,
`H := π.ker`, `B := Rep.res π Z`), whose cup-identity content then closes the
goal.  Slot orientation is `infl_cup`'s native `(0,2)` (deflation slot first,
inflation slot second); the braiding to `DeflCupAt`'s orientation and the
coefficient generalization `trivPairing`(ℤ) → generic `φ` are handled inside the
descent (`class-formations-8-3-1-1-1-1-1-4-1-2-1-1-2-1-4`). -/
theorem inflCupSurj (π : Γ' →* Γ) (hπ : Function.Surjective π) (Z : Rep ℤ Γ)
    (z : tateCohomology (Rep.res π Z) 0)
    (β : tateCohomology (Zrep (G := Γ)) 2) :
    (nakayamaCup (Rep.res π Z)).hom
        (z ⊗ₜ[ℤ] (tateSurjInflation π (Zrep (G := Γ)) 2 (by norm_num)).hom β)
      = (tateSurjInflation π Z 2 (by norm_num)).hom
          ((nakayamaCup Z).hom
            ((tateSurjDeflation π hπ Z 0 (le_refl 0)).hom z ⊗ₜ[ℤ] β)) := by
  rw [inflCupSurj_lhs π hπ Z z β, inflCupSurj_rhs π hπ Z z β]
  exact infl_cup (B := Rep.res π Z) (H := π.ker)
    ((tateCohomologyIsoNormQuotient (Rep.res π Z)).hom.hom z)
    ((TateCohomology.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ)
        (zrepResKerIso π hπ) 2).hom β)

/-! ## Descent steps, double induction, and the general-bidegree deflation–cup lemma

From the base slot (`deflCupAt_base`, `DeflCupAt π hπ 2 0`) the two
dimension-shift descent steps (`deflCupAt_step_left`, shifting the inflation
`X`-slot up; `deflCupAt_step_right`, shifting the deflation `Y`-slot down) reach
every bidegree `(i, 2 - i)` for `i ≥ 2` by a single induction on `i`
(`deflCupAt_all`).  The induction combinator itself is a **machine-checked
reduction**: it performs the ascent structure of part 2 of task
`class-formations-8-3-1-1-1-1-1-4-1-2-1-1-2-1-4`, leaving as the remaining
obligations exactly the base slot (child `...-4-1`) and the two descent steps
(children `...-4-2`, `...-4-3`).  Mirrors the `cupH_cor_proj_all` /
`tateCup_cor_proj_all` ascent (`CFT/Cup/Functorial.lean`,
`CFT/Cup/FunctorialTate.lean`). -/

-- blueprint.tex eq:finrec-infl-cup — DeflCupAt is proof-irrelevant in its degree side-conditions
/-- Transport `DeflCupAt` across a degree equality on the `Y`-slot.  `DeflCupAt`
is a `Prop` and its three degree side-conditions (`hp`, `hq`, `hpq`) are
proof-irrelevant, so once the two `Y`-degrees are shown equal the identity
transports directly. -/
theorem deflCupAt_congr_deg (π : Γ' →* Γ) (hπ : Function.Surjective π)
    {p q q' : ℤ} {hp : 2 ≤ p} {hq : q ≤ 0} {hpq : 2 ≤ p + q}
    {hp' : 2 ≤ p} {hq' : q' ≤ 0} {hpq' : 2 ≤ p + q'} (e : q = q')
    (h : DeflCupAt π hπ p q hp hq hpq) : DeflCupAt π hπ p q' hp' hq' hpq' := by
  subst e; exact h

-- blueprint.tex eq:finrec-infl-cup — Γ-invariance of a Γ'-invariant of `Rep.res π A` (π onto)
/-- **Transport a `Γ'`-invariant of `Rep.res π A` to a `Γ`-invariant of `A`.**  For a
*surjection* `π : Γ' ↠ Γ`, a vector fixed by all of `Γ'` acting through `Rep.res π A`
(i.e. through `A.ρ ∘ π`) is fixed by all of `Γ`, since every `γ = π g'` is hit.  This
is the coefficient half of `tateSurjDeflation_tateH0Class`: the degree-`0` deflation
is induced by the identity on invariants, and `(Rep.res π A)^{Γ'} = A^Γ`. -/
-- Stated for a general coefficient ring `k` to avoid the `ℤ`-module instance diamond
-- that arises from writing `(Rep.res π A).ρ.invariants` at `k = ℤ` in a fresh binder.
noncomputable def resInvariantToInvariant {k : Type} [CommRing k] {H₁ H₂ : Type}
    [Group H₁] [Group H₂] (π : H₁ →* H₂) (hπ : Function.Surjective π)
    (A : Rep k H₂) (α : (Rep.res π A).ρ.invariants) : A.ρ.invariants :=
  ⟨α.1, by
    rw [Representation.mem_invariants]
    intro γ
    obtain ⟨g', rfl⟩ := hπ γ
    exact α.2 g'⟩

/-- **Underlying vector of `resInvariantToInvariant`**: the same vector.  The API consumers use
instead of unfolding the definition. -/
theorem resInvariantToInvariant_coe {k : Type} [CommRing k] {H₁ H₂ : Type}
    [Group H₁] [Group H₂] (π : H₁ →* H₂) (hπ : Function.Surjective π)
    (A : Rep k H₂) (α : (Rep.res π A).ρ.invariants) :
    ((resInvariantToInvariant π hπ A α : A.ρ.invariants) : A.V) = (α : (Rep.res π A).V) :=
  rfl

-- blueprint.tex foundations:conj (Prop. 1.18) — degree-`0` form of the compatible-pair Tate iso
/-- **Degree-`0` companion to `tateCohomologyIsoOfCompatiblePair_hom_tateCocycleClass`.**
For a group isomorphism `e : H₁ ≃* H₂`, a compatible coefficient iso
`φ : Rep.res e B ≅ A`, and an invariant `x ∈ B^{H₂}`, the compatible-pair Tate
isomorphism at degree `0` sends the invariant-represented class `tateH0Class B x` to
`tateH0Class A y`, where `y ∈ A^{H₁}` is the same underlying vector transported by the
coefficient map `φ.hom` (`(y : A.V) = φ.hom.hom (x : B.V)`).  The degree-`0` comparison
is the tying surjection `Ĥ⁰ = H⁰/N` (`tateH0ToTateZero`) rather than a plain comparison
iso; assembled from `tateH0ToTateZero_comp_tateCohomologyIsoOfCompatiblePair_zero` (the
group-relabel half) and `tateH0ToTateZero_naturality` (the coefficient half), read off on
invariants via `groupCohomology.map_H0Iso_hom_f` / `map_id_comp_H0Iso_hom`. -/
theorem tateCohomologyIsoOfCompatiblePair_hom_tateH0Class
    {k : Type} [CommRing k] {H₁ H₂ : Type} [Group H₁] [Group H₂] [Finite H₁] [Finite H₂]
    (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (x : B.ρ.invariants) (y : A.ρ.invariants)
    (hy : (y : A.V) = φ.hom.hom (x : B.V)) :
    (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ 0).hom
        (groupCohomology.tateH0Class B x)
      = groupCohomology.tateH0Class A y := by
  -- Length (rule 6): necessary? yes — the degree-0 compatible-pair iso is not a plain comparison
  -- iso but factors through the tying surjection `Ĥ⁰ = H⁰/N`, so the coefficient half, the
  -- group-relabel half and the evaluation on invariants are three distinct steps. Extraction:
  -- `hsplit` (splitting the compatible-pair iso into relabel ≫ coefficient map) is the only
  -- reusable piece and has no second consumer in this tree. Strategy: direct, not circular.
  -- Coefficient half at degree `0` (naturality of the tying surjection `Ĥ⁰ = H⁰/N`).
  have hcoeff : TateCohomology.tateH0ToTateZero (Rep.res e.toMonoidHom B)
        ≫ (tateCohomologyFunctor 0).map φ.hom
      = groupCohomology.map (MonoidHom.id H₁) φ.hom 0
        ≫ TateCohomology.tateH0ToTateZero A :=
    (TateCohomology.tateH0ToTateZero_naturality φ.hom).symm
  -- Split the compatible-pair iso into the identity-coefficient relabel and the coeff map
  -- (coefficient-module naturality of `tateCohomologyIsoOfCompatiblePair`).
  have hsplit : (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ 0).hom
      = (TateCohomology.tateCohomologyIsoOfCompatiblePair e
            (Iso.refl (Rep.res e.toMonoidHom B)) 0).hom
        ≫ (tateCohomologyFunctor 0).map φ.hom := by
    have hnat := TateCohomology.tateCohomologyIsoOfCompatiblePair_naturality e
      (Iso.refl (Rep.res e.toMonoidHom B)) φ (𝟙 B) φ.hom
      (by rw [CategoryTheory.Functor.map_id, Iso.refl_hom]) 0
    simp only [CategoryTheory.Functor.map_id, Category.id_comp] at hnat
    exact hnat
  -- Assemble the morphism identity.
  have hmor : TateCohomology.tateH0ToTateZero B
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ 0).hom
      = TateCohomology.relabelH0 e B
        ≫ groupCohomology.map (MonoidHom.id H₁) φ.hom 0
        ≫ TateCohomology.tateH0ToTateZero A := by
    rw [hsplit, ← Category.assoc,
      TateCohomology.tateH0ToTateZero_comp_tateCohomologyIsoOfCompatiblePair_zero e B,
      Category.assoc, hcoeff]
  -- Evaluate on the invariant representative `x`.
  rw [groupCohomology.tateH0Class, groupCohomology.tateH0Class]
  have happ := congrArg
    (fun m : groupCohomology.H0 B ⟶ tateCohomology A 0 =>
      m.hom ((groupCohomology.H0Iso B).inv.hom x)) hmor
  simp only [ModuleCat.comp_apply] at happ
  refine happ.trans ?_
  refine congrArg (fun t => (TateCohomology.tateH0ToTateZero A).hom t) ?_
  -- Remaining: the invariant-relabel identity in `H⁰`.
  apply (ModuleCat.mono_iff_injective (groupCohomology.H0Iso A).hom).1 inferInstance
  -- `(H0Iso A).hom ∘ (coeff map)` = `(invariantsFunctor.map φ.hom) ∘ (H0Iso (res e B)).hom`;
  -- and `(H0Iso A).hom ((H0Iso A).inv y) = y`.
  rw [← ConcreteCategory.comp_apply, groupCohomology.map_id_comp_H0Iso_hom,
    ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  -- Reduce to underlying vectors: the coeff map applies `φ.hom`, the relabel is the identity.
  -- (`invariantsFunctor.map φ.hom` is Mathlib's `codRestrict` of `φ.hom`; the `congrArg` reads
  -- it off definitionally -- the `upstream` row of this theorem in `dashboard/annotations.json`.)
  apply Subtype.ext
  rw [hy]
  refine congrArg (fun v => (Rep.Hom.hom φ.hom) v) ?_
  -- `(H0Iso (res e B)).hom (relabelH0 e B (H0Iso B).inv x)` has underlying vector `x`.
  have hf := groupCohomology.map_H0Iso_hom_f_apply (f := e.toMonoidHom)
    (φ := 𝟙 (Rep.res e.toMonoidHom B)) ((groupCohomology.H0Iso B).inv.hom x)
  simp only [Rep.hom_id, Iso.inv_hom_id_apply,
    groupCohomology.shortComplexH0_f] at hf
  exact hf

-- blueprint.tex profinite-cohom:deflation — degree-`0` (invariant) form of the honest deflation
-- The `Rep`-carried `ℤ`-module structure `Rep.hV2` is forced as the ambient instance
-- so that the fresh `(Rep.res π A).ρ.invariants` binder does not synthesize the
-- competing `AddCommGroup.toIntModule` diamond (the two `Module ℤ` structures are
-- defeq — `Module ℤ` is a subsingleton — but the binder elaborator must be pinned).
section

/-- **Degree-`0` deflation on an invariant class (the `q = 0` base of ingredient (ii)).**
For a surjection `π : Γ' ↠ Γ` and a `Γ`-module `A`, the honest quotient deflation
`tateSurjDeflation π hπ A 0` at Tate degree `0` sends the invariant-represented class
`tateH0Class (Rep.res π A) α` (for `α ∈ (Rep.res π A)^{Γ'}`) to the invariant class
`tateH0Class A (resInvariantToInvariant π hπ A α)` of the same underlying vector
regarded in `A^Γ`.  This is the degree-`0` cochain-level compatibility of deflation
with the invariant model: `tateSurjDeflation` is `deflation ≫ (compatible-pair iso).inv`,
`deflation_tateH0Class` rewrites the honest deflation to the identity-on-invariants
`invariantsInclToFixed`, and the compatible-pair `.inv` relabels the fixed vector back
to `A^Γ` via the degree-`0` companion
`tateCohomologyIsoOfCompatiblePair_hom_tateH0Class`.  It is the reusable `q = 0` base
of route-A ingredient (ii)
(`class-formations-8-3-1-1-1-1-1-4-1-2-1-1-2-1-4-3-2`), and was previously proved
inline as `hdefl` inside `inflCupProj`. -/
theorem tateSurjDeflation_tateH0Class (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (A : Rep ℤ Γ) (α : (Rep.res π A).ρ.invariants) :
    (tateSurjDeflation π hπ A 0 (le_refl 0)).hom
        (groupCohomology.tateH0Class (Rep.res π A) α)
      = groupCohomology.tateH0Class A (resInvariantToInvariant π hπ A α) := by
  have hcomp := tateCohomologyIsoOfCompatiblePair_hom_tateH0Class
    (kerQuotEquiv π hπ)
    (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A)
    (resInvariantToInvariant π hπ A α)
    (ContinuousCohomology.invariantsInclToFixed (Rep.res π A) π.ker α)
    (Subtype.ext (by
      rw [resFixedTrivIso_hom_hom_apply, resInvariantToInvariant_coe]
      rfl))
  rw [tateSurjDeflation_eq_deflation_comp_deflCoeffIso_inv, deflCoeffIso_eq, ModuleCat.comp_apply,
    ContinuousCohomology.deflation_tateH0Class, ← hcomp, Iso.hom_inv_id_apply]

end

-- blueprint.tex foundations:inf-res (Prop. 1.29) — inflation commutes with the Tate degree cast
/-- **Inflation commutes with `tateDegCast`.**  For a degree equality `m = n`
(both `≥ 2`), the honest surjection inflation `tateSurjInflation π Z` intertwines
the Tate degree casts on `Z` and on `Rep.res π Z`.  This is the output-slot
degree-reconciliation half of route-A ingredient (iii): it lets the `Z`-slot
inflation leg (`tateSurjInflation_comp_tateδ`) be transported across the
dimension-shift degree relabel `(p + q) + 1 = (p + 1) + q`.  Proof is a
`subst` on the degree equality. -/
theorem tateDegCast_tateSurjInflation (π : Γ' →* Γ) (Z : Rep ℤ Γ)
    (m n : ℤ) (hmn : m = n) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (t : tateCohomology Z m) :
    (tateDegCast (Rep.res π Z) hmn).hom ((tateSurjInflation π Z m hm).hom t)
      = (tateSurjInflation π Z n hn).hom ((tateDegCast Z hmn).hom t) := by
  subst hmn
  simp only [tateDegCast_refl, ModuleCat.id_apply]

omit [Finite Γ'] [Finite Γ] in
/-- The constant `0`-cochain attached to an invariant `x ∈ Aᴳ` is a `0`-cocycle (`d₀` vanishes
because `A.ρ (g 0) x = x`).  Module-local twin of the private lemma of the same name in
`CFT/Cup/TateExplicit.lean` (private there; making it public would change a landed
signature). -/
private theorem d_const_invariant_eq_zero {G : Type} [Group G] (A : Rep ℤ G)
    (x : A.ρ.invariants) :
    (inhomogeneousCochains.d A 0).hom (fun _ => (x : A)) = 0 := by
  ext g
  simp only [inhomogeneousCochains.d, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk,
    x.2 (g 0), Pi.zero_apply (M := fun _ => A), Fin.sum_univ_succ, Fin.sum_univ_zero,
    add_zero, Fin.val_zero, zero_add, pow_one, neg_one_smul, add_neg_cancel]

set_option backward.isDefEq.respectTransparency false in
-- blueprint.tex eq:finrec-infl-cup — generic-module, generic-degree deflation–cup projection,
-- native `(0, n)` slot
/-- **`inflCupProj_gen` — the deflation–cup projection identity at the native
`(0, n)` orientation for a *generic* module in the inflation slot and *generic*
degree `n ≥ 2`.**  The general-degree generalization of `inflCupProj` (its `n = 2`
instance): for a surjection `π : Γ' ↠ Γ`, modules `A B C`, a pairing
`φ : A ⊗ B ⟶ C`, a class `a ∈ Ĥ⁰(Γ', res A)` and `b ∈ Ĥⁿ(Γ, B)`,

  `a ∪ inf b  =  inf (defl a ∪ b)`   in `Ĥⁿ(Γ', res C)`,

with deflation `tateSurjDeflation` on the degree-`0` `A`-slot (first) and honest
inflation `tateSurjInflation` on the degree-`n` `B`-slot (second).  Proof mirrors
`inflCupProj`: represent `a`/`b` by an invariant / `n`-cocycle
(`exists_tateH0Class` / `exists_tateCocycleClass`), push the honest
inflation/deflation through via `tateSurjInflation_tateCocycleClass_gen`
(general-degree) / `tateSurjDeflation_tateH0Class`, make both cups explicit with
`tateCup_explicit_p0` at degree `n`, and reduce to the cochain-level identity of
the two explicit `p = 0` cup cochains (`pairing_cupCochain_zero`).  The residual
degree-`(0 + n)` bookkeeping (the `eqToHom`/`tateDegCast` degree casts that no
longer collapse by `Nat.reduceAdd` when `n` is a variable) is discharged with
`tateDegCast_tateSurjInflation`. -/
theorem inflCupProj_gen (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (n : ℕ) (hn : 2 ≤ n)
    (A B C : Rep ℤ Γ) (φ : A ⊗ B ⟶ C)
    (a : tateCohomology (Rep.res π A) 0)
    (b : tateCohomology B (n : ℤ)) :
    (tateCup (Rep.res π A) (Rep.res π B) (Rep.res π C)
        ((Rep.resFunctor π).map φ) 0 (n : ℤ)).hom
        (a ⊗ₜ[ℤ] (tateSurjInflation π B (n : ℤ) (by exact_mod_cast hn)).hom b)
      = (tateSurjInflation π C (0 + (n : ℤ)) (by omega)).hom
          ((tateCup A B C φ 0 (n : ℤ)).hom
            ((tateSurjDeflation π hπ A 0 (le_refl 0)).hom a ⊗ₜ[ℤ] b)) := by
  -- Length (rule 6): necessary? yes — representatives, the two explicit `p = 0` cups, the two
  -- cocycle side conditions `hL`/`hR` that `tateCocycleClass` demands, the cochain identity,
  -- and the `(0 + n : ℕ) = 0 + (n : ℤ)` degree cast. Extracted already:
  -- `tateDegCast_tateSurjInflation`, `d_const_invariant_eq_zero`, and the `n = 2` instance
  -- `inflCupProj` now reuses this proof instead of duplicating it. Strategy: direct.
  have : NeZero n := ⟨by omega⟩
  obtain ⟨α, rfl⟩ := ContinuousCohomology.exists_tateH0Class (Rep.res π A) a
  obtain ⟨βc, hβc, rfl⟩ := ContinuousCohomology.exists_tateCocycleClass B n b
  have hdefl := tateSurjDeflation_tateH0Class π hπ A α
  rw [tateSurjInflation_tateCocycleClass_gen π B n hn βc hβc, hdefl]
  have hLHS := groupCohomology.tateCup_explicit_p0 (Rep.res π A) (Rep.res π B) (Rep.res π C)
    ((Rep.resFunctor π).map φ) α n (groupCohomology.pull π (𝟙 (Rep.res π B)) n βc)
    (groupCohomology.d_pull_eq_zero π (𝟙 (Rep.res π B)) n βc hβc)
  have hRHS := groupCohomology.tateCup_explicit_p0 A B C φ (resInvariantToInvariant π hπ A α) n
    βc hβc
  rw [hLHS, hRHS]
  set α' := resInvariantToInvariant π hπ A α with hα'
  have hx0A := d_const_invariant_eq_zero A α'
  have hx0resA := d_const_invariant_eq_zero (Rep.res π A) α
  have hR : inhomogeneousCochains.d C (0 + n)
      (fun g => φ.hom (groupCohomology.cupCochain A B 0 n (fun _ => (α' : A)) βc g)) = 0 :=
    groupCohomology.d_cochain_comp_eq_zero φ
      (groupCohomology.cupCochain A B 0 n (fun _ => (α' : A)) βc)
      (groupCohomology.cupCochain_cocycle A B 0 n (fun _ => (α' : A)) βc hx0A hβc)
  have hL : inhomogeneousCochains.d (Rep.res π C) (0 + n)
      (fun g => ((Rep.resFunctor π).map φ).hom
        (groupCohomology.cupCochain (Rep.res π A) (Rep.res π B) 0 n (fun _ => (α : Rep.res π A))
          (groupCohomology.pull π (𝟙 (Rep.res π B)) n βc) g)) = 0 :=
    groupCohomology.d_cochain_comp_eq_zero ((Rep.resFunctor π).map φ)
      (groupCohomology.cupCochain (Rep.res π A) (Rep.res π B) 0 n (fun _ => (α : Rep.res π A))
        (groupCohomology.pull π (𝟙 (Rep.res π B)) n βc))
      (groupCohomology.cupCochain_cocycle (Rep.res π A) (Rep.res π B) 0 n
        (fun _ => (α : Rep.res π A))
        (groupCohomology.pull π (𝟙 (Rep.res π B)) n βc) hx0resA
        (groupCohomology.d_pull_eq_zero π (𝟙 (Rep.res π B)) n βc hβc))
  have : NeZero (0 + n) := ⟨by omega⟩
  -- The core identity at ℕ-degree `0 + n` (the outer inflation pushed through the
  -- explicit RHS cocycle class, matched against the explicit LHS cocycle class).
  have hcore : groupCohomology.tateCocycleClass (Rep.res π C) (0 + n)
        (fun g => ((Rep.resFunctor π).map φ).hom
          (groupCohomology.cupCochain (Rep.res π A) (Rep.res π B) 0 n (fun _ => (α : Rep.res π A))
            (groupCohomology.pull π (𝟙 (Rep.res π B)) n βc) g)) hL
      = (tateSurjInflation π C ((0 + n : ℕ) : ℤ) (by exact_mod_cast (show 2 ≤ 0 + n by omega))).hom
          (groupCohomology.tateCocycleClass C (0 + n)
            (fun g => φ.hom (groupCohomology.cupCochain A B 0 n (fun _ => (α' : A)) βc g)) hR) := by
    rw [tateSurjInflation_tateCocycleClass_gen π C (0 + n) (by omega)
          (fun g => φ.hom (groupCohomology.cupCochain A B 0 n (fun _ => (α' : A)) βc g)) hR]
    refine ClassFieldTheory.tateCocycleClass_congr (Rep.res π C) (0 + n) _ _ ?_
    funext g
    simp only [groupCohomology.pull_apply, groupCohomology.pairing_cupCochain_zero,
      groupCohomology.leftCupHom_hom_apply]
    rw [groupCohomology.cupCochain_apply]
    have hpre : groupCohomology.cupPrefix 0 n g = 1 := by simp [groupCohomology.cupPrefix]
    simp only [hpre, map_one, Module.End.one_apply, groupCohomology.pull_apply, Rep.hom_id,
      Representation.IntertwiningMap.toLinearMap_id, LinearMap.id_coe, id_eq, hα',
      resInvariantToInvariant_coe]
    rfl
  -- Both explicit cup classes are wrapped in a Tate degree cast `((0+n:ℕ):ℤ) = (0:ℤ)+n`.
  -- Fold each side to a `tateCocycleClass` under one `tateDegCast` (defeq to the raw
  -- `eqToHom`), pull the outer inflation across the RHS cast
  -- (`tateDegCast_tateSurjInflation`), and apply `hcore`.
  change (tateDegCast (Rep.res π C)
        (show ((0 + n : ℕ) : ℤ) = 0 + (n : ℤ) by push_cast; ring)).hom
        (groupCohomology.tateCocycleClass (Rep.res π C) (0 + n)
          (fun g => ((Rep.resFunctor π).map φ).hom
            (groupCohomology.cupCochain (Rep.res π A) (Rep.res π B) 0 n (fun _ => (α : Rep.res π A))
              (groupCohomology.pull π (𝟙 (Rep.res π B)) n βc) g)) hL)
      = (tateSurjInflation π C (0 + (n : ℤ)) (by omega)).hom
          ((tateDegCast C
              (show ((0 + n : ℕ) : ℤ) = 0 + (n : ℤ) by push_cast; ring)).hom
            (groupCohomology.tateCocycleClass C (0 + n)
              (fun g => φ.hom (groupCohomology.cupCochain A B 0 n (fun _ => (α' : A)) βc g)) hR))
  rw [← tateDegCast_tateSurjInflation π C _ _
        (show ((0 + n : ℕ) : ℤ) = 0 + (n : ℤ) by push_cast; ring)
        (by exact_mod_cast (show 2 ≤ 0 + n by omega)) (by omega)]
  exact congrArg
    (fun t => (tateDegCast (Rep.res π C)
      (show ((0 + n : ℕ) : ℤ) = 0 + (n : ℤ) by push_cast; ring)).hom t) hcore

-- blueprint.tex eq:finrec-infl-cup — generic-module deflation–cup projection, native `(0, 2)` slot
/-- **`inflCupProj` — the deflation–cup projection identity at the native `(0, 2)`
orientation for a *generic* module in the inflation slot.**  For a surjection
`π : Γ' ↠ Γ`, modules `A B C` and a pairing `φ : A ⊗ B ⟶ C`, a class
`a ∈ Ĥ⁰(Γ', res A)` and `b ∈ Ĥ²(Γ, B)`,

  `a ∪ inf b  =  inf (defl a ∪ b)`   in `Ĥ²(Γ', res C)`,

with deflation `tateSurjDeflation` on the degree-`0` `A`-slot (first), honest
inflation `tateSurjInflation` on the degree-`2` `B`-slot (second), and the outer
inflation `tateSurjInflation π C` on the target.  This is exactly the already-proved
`inflCupSurj` **generalised from the `B = ℤ` / `trivPairing` inflation slot to a
generic module `B` and pairing `φ`** — the residual content of the deflation-cup
base slot after the graded-commutativity braiding has been discharged (see
`deflCupAt_base`).  It plays the exact role of `groupCohomology.tateCup_cor_proj` in the
corestriction case (cf. `TateCohomology.tn_nakayama_tate_naturality`).  Proof
deferred to child `class-formations-8-3-1-1-1-1-1-4-1-2-1-1-2-1-4-1-1`. -/
theorem inflCupProj (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (A B C : Rep ℤ Γ) (φ : A ⊗ B ⟶ C)
    (a : tateCohomology (Rep.res π A) 0)
    (b : tateCohomology B 2) :
    (tateCup (Rep.res π A) (Rep.res π B) (Rep.res π C)
        ((Rep.resFunctor π).map φ) 0 2).hom
        (a ⊗ₜ[ℤ] (tateSurjInflation π B 2 (by norm_num)).hom b)
      = (tateSurjInflation π C (0 + 2) (by norm_num)).hom
          ((tateCup A B C φ 0 2).hom
            ((tateSurjDeflation π hπ A 0 (le_refl 0)).hom a ⊗ₜ[ℤ] b)) := by
  -- The `n = 2` instance of `inflCupProj_gen` (the casts `((2 : ℕ) : ℤ) = 2` are
  -- literal-level, so the statement is the generic one verbatim).
  exact inflCupProj_gen π hπ 2 le_rfl A B C φ a b

-- blueprint.tex eq:finrec-infl-cup — base slot `(2, 0)` (DeflCupAt orientation, generic pairing)
/-- **Base slot `DeflCupAt π hπ 2 0`.**  The deflation–cup projection identity at
bidegree `(2, 0)`, uniformly over all `Γ`-modules `X Y Z` and pairings
`φ : X ⊗ Y ⟶ Z` — inflation `tateSurjInflation` on the `X`/`Z` slots (degree 2),
deflation `tateSurjDeflation` on the `Y` slot (degree 0).  This is the base of the
double-induction ascent; it is the DeflCupAt-orientation, generic-pairing restatement
of the already-proved `inflCupSurj`.

**Machine-checked reduction** (mirrors `TateCohomology.tn_nakayama_tate_naturality`,
`Theorem.lean`): graded-commutativity of the Tate cup product
(`groupCohomology.tateCup_graded_comm`) moves the special factors to the front on both cups
(the sign `(-1)^{2·0} = 1` is trivial), turning the `(2, 0)` deflation-slot
orientation into the native `(0, 2)` orientation of `inflCupProj`; the restricted
swapped pairing equals `res` of the swapped pairing because `Rep.res` is a braided
monoidal functor (`hψ`, `Rep.hom_ext; rfl`); the residual generic-module `(0, 2)`
projection identity is `inflCupProj` (child `…-4-1-1`), and a degree-cast
reconciliation (`infEq`) matches the outer inflation. -/
theorem deflCupAt_base (π : Γ' →* Γ) (hπ : Function.Surjective π) :
    DeflCupAt π hπ 2 0 (le_refl 2) (le_refl 0) (by norm_num) := by
  intro X Y Z φ x y
  -- `Rep.res` is a braided monoidal functor: the restricted swapped pairing is
  -- the restriction of the swapped pairing (both have underlying `TensorProduct.comm`).
  have hψ : (β_ (Rep.res π Y) (Rep.res π X)).hom ≫ (Rep.resFunctor π).map φ
      = (Rep.resFunctor π).map ((β_ Y X).hom ≫ φ) := by
    apply Rep.hom_ext; rfl
  -- Degree-cast compatibility of the outer inflation.
  have infEq : ∀ {m n : ℤ} (h : m = n) (hm : 2 ≤ m) (hn : 2 ≤ n)
      (t : tateCohomology Z m),
      (eqToHom (congrArg (tateCohomology (Rep.res π Z)) h)).hom
          ((tateSurjInflation π Z m hm).hom t)
        = (tateSurjInflation π Z n hn).hom
            ((eqToHom (congrArg (tateCohomology Z) h)).hom t) := by
    intro m n h hm hn t; subst h; rfl
  -- Move the special factors to the front by graded commutativity on both cups.
  rw [tateCup_graded_comm (Rep.res π X) (Rep.res π Y) (Rep.res π Z)
        ((Rep.resFunctor π).map φ) 2 0,
      tateCup_graded_comm X Y Z φ 2 0, hψ]
  -- The sign `(-1)^{(2*0).natAbs} = 1`; push the composite and braiding through.
  simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply,
    Int.mul_zero, Int.natAbs_zero, pow_zero]
  -- Apply the native-orientation generic-module projection identity.
  rw [inflCupProj π hπ Y X Z ((β_ Y X).hom ≫ φ) y x,
    infEq (show (0 : ℤ) + 2 = 2 + 0 by ring) (by norm_num) (by norm_num),
    LinearMap.map_smul]

-- blueprint.tex eq:finrec-infl-cup — base slot `(p, 0)` for generic `p ≥ 2` (DeflCupAt orientation)
/-- **Generic base slot `DeflCupAt π hπ p 0` for `p ≥ 2`.**  The deflation–cup
projection identity at bidegree `(p, 0)`, uniformly over all `Γ`-modules `X Y Z`
and pairings `φ : X ⊗ Y ⟶ Z` — inflation `tateSurjInflation` on the `X`/`Z` slots
(degree `p`), deflation `tateSurjDeflation` on the `Y` slot (degree `0`).  The
general-degree generalization of `deflCupAt_base` (its `p = 2` instance): the
`q = 0` branch of the deflation–cup leg for arbitrary `p ≥ 2`, dispatched to by the
deflation–cup assembly.  **Machine-checked reduction** (mirrors `deflCupAt_base`):
graded-commutativity of the Tate cup (`groupCohomology.tateCup_graded_comm`, sign
`(-1)^{p·0} = 1`) turns the `(p, 0)` deflation-slot orientation into the native
`(0, p)` orientation of `inflCupProj_gen`; the restricted swapped pairing equals
`res` of the swapped pairing (`Rep.res` braided monoidal, `hψ`); the residual
generic-module `(0, p)` projection identity is `inflCupProj_gen`, and a degree-cast
reconciliation (`infEq`) matches the outer inflation. -/
theorem deflCupAt_base_gen (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (p : ℕ) (hp : 2 ≤ p) :
    DeflCupAt π hπ (p : ℤ) 0 (by exact_mod_cast hp) (le_refl 0) (by omega) := by
  intro X Y Z φ x y
  -- `Rep.res` is a braided monoidal functor: the restricted swapped pairing is
  -- the restriction of the swapped pairing (both have underlying `TensorProduct.comm`).
  have hψ : (β_ (Rep.res π Y) (Rep.res π X)).hom ≫ (Rep.resFunctor π).map φ
      = (Rep.resFunctor π).map ((β_ Y X).hom ≫ φ) := by
    apply Rep.hom_ext; rfl
  -- Degree-cast compatibility of the outer inflation.
  have infEq : ∀ {m n : ℤ} (h : m = n) (hm : 2 ≤ m) (hn : 2 ≤ n)
      (t : tateCohomology Z m),
      (eqToHom (congrArg (tateCohomology (Rep.res π Z)) h)).hom
          ((tateSurjInflation π Z m hm).hom t)
        = (tateSurjInflation π Z n hn).hom
            ((eqToHom (congrArg (tateCohomology Z) h)).hom t) := by
    intro m n h hm hn t; subst h; rfl
  -- Move the special factors to the front by graded commutativity on both cups.
  rw [tateCup_graded_comm (Rep.res π X) (Rep.res π Y) (Rep.res π Z)
        ((Rep.resFunctor π).map φ) (p : ℤ) 0,
      tateCup_graded_comm X Y Z φ (p : ℤ) 0, hψ]
  -- The sign `(-1)^{(p*0).natAbs} = 1`; push the composite and braiding through.
  simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply,
    Int.mul_zero, Int.natAbs_zero, pow_zero]
  -- Apply the native-orientation generic-module, generic-degree projection identity.
  rw [inflCupProj_gen π hπ p hp Y X Z ((β_ Y X).hom ≫ φ) y x,
    infEq (show (0 : ℤ) + (p : ℤ) = (p : ℤ) + 0 by ring) (by omega) (by omega),
    LinearMap.map_smul]

-- The three helper lemmas below are stated for a *general* coefficient ring `k`
-- and general groups (not the ambient `ℤ`/`Γ`), then instantiated at `k = ℤ`,
-- `f = π`.  This mirrors `resFunctor_map_tensorHom`/`shiftUpPairingLeft_res_ladder_*`
-- in `CFT/Cup/FunctorialTate.lean`: specialising `k = ℤ` inside the proof would
-- otherwise hit the integer-module diamond on the restricted tensor carrier.
section LadderHelpers
variable {k : Type} [CommRing k] {G' G : Type} [Group G'] [Group G]
  [Finite G]

omit [Finite G] in
-- blueprint.tex cup:tate (Prop. 2.13)(iii); foundations:dim-shift
/-- Restriction along a group hom `f : G' →* G` is strict monoidal on underlying
modules, so `Rep.resFunctor f` commutes with `tensorHom` (both sides carry the
same `TensorProduct.map` on carriers).  General-hom analogue of the subgroup
`resFunctor_map_tensorHom` in `CFT/Cup/FunctorialTate.lean`. -/
private lemma resFunctorπ_map_tensorHom (f : G' →* G) {A A' B B' : Rep k G}
    (g : A ⟶ A') (h : B ⟶ B') :
    (Rep.resFunctor f).map (MonoidalCategory.tensorHom g h)
      = MonoidalCategory.tensorHom ((Rep.resFunctor f).map g)
          ((Rep.resFunctor f).map h) := by
  apply Rep.hom_ext
  rfl

-- blueprint.tex cup:tate (Prop. 2.13)(iii); foundations:dim-shift
/-- **Inflated first-slot ladder square (SES injection `f`)**: the image under
`Rep.resFunctor f` of `shiftUp_ladder_left_f`, in the `tensorHom` shape consumed
by `IsTateCup.delta_left` over `G'` (the honest-inflation analogue of
`shiftUpPairingLeft_res_ladder_f` in `CFT/Cup/FunctorialTate.lean`, with the
group hom `f : G' →* G` in place of a subgroup inclusion). -/
private lemma shiftUpPairingLeft_resπ_ladder_f (f : G' →* G)
    (X Y Z : Rep k G) (φ : X ⊗ Y ⟶ Z) :
    MonoidalCategory.tensorHom
        (((shiftUpShortComplex X).map (Rep.resFunctor f)).f) (𝟙 (Rep.res f Y))
      ≫ (Rep.resFunctor f).map (indPairingLeft X Y Z φ)
    = (Rep.resFunctor f).map φ
      ≫ ((shiftUpShortComplex Z).map (Rep.resFunctor f)).f := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  have key := congr(($(shiftUp_ladder_left_f X Y Z φ)).hom.toLinearMap (a ⊗ₜ[k] b))
  simp only [ShortComplex.map_f, shiftUpShortComplex,
    Rep.hom_comp_toLinearMap, LinearMap.comp_apply, Rep.hom_whiskerRight] at key ⊢
  exact key

-- blueprint.tex cup:tate (Prop. 2.13)(iii); foundations:dim-shift
/-- **Inflated first-slot ladder square (SES projection `g`)**: the image under
`Rep.resFunctor f` of `shiftUp_ladder_left_g`, in the `tensorHom` shape consumed
by `IsTateCup.delta_left` over `G'`. -/
private lemma shiftUpPairingLeft_resπ_ladder_g (f : G' →* G)
    (X Y Z : Rep k G) (φ : X ⊗ Y ⟶ Z) :
    (Rep.resFunctor f).map (indPairingLeft X Y Z φ)
      ≫ ((shiftUpShortComplex Z).map (Rep.resFunctor f)).g
    = MonoidalCategory.tensorHom
        (((shiftUpShortComplex X).map (Rep.resFunctor f)).g) (𝟙 (Rep.res f Y))
      ≫ (Rep.resFunctor f).map (shiftUpPairingLeft X Y Z φ) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  have key := congr(($((shiftUp_ladder_left_g X Y Z φ).symm)).hom.toLinearMap (a ⊗ₜ[k] b))
  simp only [ShortComplex.map_g, shiftUpShortComplex,
    Rep.hom_comp_toLinearMap, LinearMap.comp_apply, Rep.hom_whiskerRight] at key ⊢
  exact key

end LadderHelpers

-- blueprint.tex foundations:inf-res (Prop. 1.29); eq:finrec-infl-cup — X-slot inflation
-- crosses the mixed Tate cup (route-A ingredient (iii))
/-- **`X`-slot inflation–cup compatibility (route-A ingredient (iii), first slot
`p ≥ 2`).**  For `x' : Ĥ^p(shiftUp X)` and `y : Ĥ^q(Rep.res π Y)`, the honest
inflation of the dimension-shifted class `tateδ x' : Ĥ^{p+1}(X)`, cupped over `Γ'`
with `y` through the mixed Tate cup, equals — up to the output dimension-shift
`tateδ` and the degree cast `(p + q) + 1 = (p + 1) + q` — the `Γ'`-cup of the
inflated `x'` with `y` at the shifted first slot.  This is the inflation leg of the
deflation–cup descent in the `X`-slot: it moves `tateSurjInflation` across
`tateCup` in the first factor via `IsTateCup.delta_left` over `Γ'` (with the
pulled-back SESs `resFunctor_map_shortExact π (shiftUpShortComplex_shortExact ·)`
and the inflated ladder squares `shiftUpPairingLeft_resπ_ladder_f/g`) together with
the δ-naturality sibling `tateSurjInflation_comp_tateδ`.  Extracted from the inline
first-slot argument of `deflCupAt_step_left`. -/
theorem tateSurjInflation_tateCup_left_step (π : Γ' →* Γ)
    (X Y Z : Rep ℤ Γ) (φ : X ⊗ Y ⟶ Z) (p q : ℤ) (hp : 2 ≤ p)
    (x' : tateCohomology (shiftUp X) p)
    (y : tateCohomology (Rep.res π Y) q) :
    (tateCup (Rep.res π X) (Rep.res π Y) (Rep.res π Z)
          ((Rep.resFunctor π).map φ) (p + 1) q).hom
        ((tateSurjInflation π X (p + 1) (by omega)).hom
            ((TateCohomology.δ (shiftUpShortComplex_shortExact X) p).hom x') ⊗ₜ[ℤ] y)
      = (tateDegCast (Rep.res π Z)
            (show ((p + q) + 1 : ℤ) = (p + 1) + q by ring)).hom
          ((TateCohomology.δ ((Rep.shortExact_res π).2 (shiftUpShortComplex_shortExact Z))
                (p + q)).hom
            ((tateCup (Rep.res π (shiftUp X)) (Rep.res π Y) (Rep.res π (shiftUp Z))
                ((Rep.resFunctor π).map (shiftUpPairingLeft X Y Z φ)) p q).hom
              ((tateSurjInflation π (shiftUp X) p hp).hom x' ⊗ₜ[ℤ] y))) := by
  set a := (tateSurjInflation π (shiftUp X) p hp).hom x' with ha_def
  have hinfX : (TateCohomology.δ ((Rep.shortExact_res π).2
        (shiftUpShortComplex_shortExact X)) p).hom a
      = (tateSurjInflation π X (p + 1) (by omega)).hom
          ((TateCohomology.δ (shiftUpShortComplex_shortExact X) p).hom x') := by
    have hc := congr($(tateSurjInflation_comp_tateδ π
      (shiftUpShortComplex_shortExact X) p hp) x')
    simp only [ModuleCat.comp_apply] at hc
    exact hc
  have hdlG' := (tateCup_isTateCup (k := ℤ) (G := Γ')).delta_left
    ((Rep.shortExact_res π).2 (shiftUpShortComplex_shortExact X))
    ((Rep.shortExact_res π).2 (shiftUpShortComplex_shortExact Z))
    (Rep.res π Y)
    ((Rep.resFunctor π).map (indPairingLeft X Y Z φ))
    ((Rep.resFunctor π).map φ)
    ((Rep.resFunctor π).map (shiftUpPairingLeft X Y Z φ))
    (shiftUpPairingLeft_resπ_ladder_f π X Y Z φ)
    (shiftUpPairingLeft_resπ_ladder_g π X Y Z φ) p q
  have hdlG'_el := congr($hdlG' (a ⊗ₜ[ℤ] y))
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at hdlG'_el
  rw [hinfX] at hdlG'_el
  exact hdlG'_el

-- blueprint.tex eq:finrec-infl-cup — first-slot (X, inflation) dimension-shift descent step
/-- **Left descent step (`X`-slot dimension shift `p → p + 1`).**  Given the
deflation–cup projection identity `DeflCupAt` at bidegree `(p, q)` uniformly in the
modules, deduce it at `(p + 1, q)` (same `q`, so `p + q` increases by one).  Route:
first-slot dimension-shift SES `0 → X → Ind_Γ X → shiftUp X → 0` (over `Γ`, whose
middle is Tate-acyclic so `tateδ` is an iso), writing `x = tateδ x'`; then move
`tateδ` across the honest inflation `tateSurjInflation` via the δ-naturality
sibling `tateSurjInflation_comp_tateδ`, across both Tate cups via
`IsTateCup.delta_left` (over `Γ'` on the LHS, over `Γ` on the RHS), and feed the
`DeflCupAt` hypothesis at the shifted first-slot modules `(shiftUp X, Y,
shiftUp Z)`.  Mirrors `tateCup_cor_proj_step_left_mpr`. -/
theorem deflCupAt_step_left (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (p q : ℤ) (hp : 2 ≤ p) (hq : q ≤ 0) (hpq : 2 ≤ p + q)
    (h : DeflCupAt π hπ p q hp hq hpq) :
    DeflCupAt π hπ (p + 1) q (by omega) hq (by omega) := by
  -- Length (rule 6): necessary? yes — one dimension shift needs the δ-surjectivity lift, the
  -- inflation/δ naturality on both modules (`hinfX`, `hinfZ`), the `delta_left` axiom of the
  -- Tate cup over `Γ'` (`hA`) and over `Γ` (`hB`), and the induction hypothesis (`hH`); each
  -- `have` is one cited lemma evaluated at an element. Extraction: the right-step sibling lives
  -- downstream with a different SES, so no shared lemma here. Strategy: mirrors
  -- `tateCup_cor_proj_step_left_mpr`, not circular.
  intro X Y Z φ x y
  have hSX := shiftUpShortComplex_shortExact X
  have hSZ := shiftUpShortComplex_shortExact Z
  have hisoX : IsIso (TateCohomology.δ hSX p) :=
    isIso_tateδ_of_acyclic_middle hSX
      (fun n => TateCohomology.isZero_tateCohomology_ind_full X n) p
  obtain ⟨x', hx'⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi (TateCohomology.δ hSX p)) x
  set a := (tateSurjInflation π (shiftUp X) p (by omega)).hom x' with ha_def
  set w := (tateCup (shiftUp X) Y (shiftUp Z) (shiftUpPairingLeft X Y Z φ) p q).hom
      (x' ⊗ₜ[ℤ] (tateSurjDeflation π hπ Y q hq).hom y) with hw_def
  have hinfX : (TateCohomology.δ ((Rep.shortExact_res π).2 hSX) p).hom a
      = (tateSurjInflation π X (p + 1) (by omega)).hom x := by
    have hc := congr($(tateSurjInflation_comp_tateδ π hSX p hp) x')
    simp only [ModuleCat.comp_apply] at hc
    rw [hx'] at hc
    exact hc
  have hinfZ : (TateCohomology.δ ((Rep.shortExact_res π).2 hSZ) (p + q)).hom
        ((tateSurjInflation π (shiftUp Z) (p + q) hpq).hom w)
      = (tateSurjInflation π Z ((p + q) + 1) (by omega)).hom
          ((TateCohomology.δ hSZ (p + q)).hom w) := by
    have hc := congr($(tateSurjInflation_comp_tateδ π hSZ (p + q) hpq) w)
    simp only [ModuleCat.comp_apply] at hc
    exact hc
  have hA : (tateCup (Rep.res π X) (Rep.res π Y) (Rep.res π Z)
          ((Rep.resFunctor π).map φ) (p + 1) q).hom
        ((tateSurjInflation π X (p + 1) (by omega)).hom x ⊗ₜ[ℤ] y)
      = (tateDegCast (Rep.res π Z)
            (show ((p + q) + 1 : ℤ) = (p + 1) + q by ring)).hom
          ((TateCohomology.δ ((Rep.shortExact_res π).2 hSZ) (p + q)).hom
            ((tateCup (Rep.res π (shiftUp X)) (Rep.res π Y) (Rep.res π (shiftUp Z))
                ((Rep.resFunctor π).map (shiftUpPairingLeft X Y Z φ)) p q).hom
              (a ⊗ₜ[ℤ] y))) := by
    have hdlG' := (tateCup_isTateCup (k := ℤ) (G := Γ')).delta_left
      ((Rep.shortExact_res π).2 hSX) ((Rep.shortExact_res π).2 hSZ)
      (Rep.res π Y)
      ((Rep.resFunctor π).map (indPairingLeft X Y Z φ))
      ((Rep.resFunctor π).map φ)
      ((Rep.resFunctor π).map (shiftUpPairingLeft X Y Z φ))
      (shiftUpPairingLeft_resπ_ladder_f π X Y Z φ)
      (shiftUpPairingLeft_resπ_ladder_g π X Y Z φ) p q
    have hdlG'_el := congr($hdlG' (a ⊗ₜ[ℤ] y))
    simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      ModuleCat.id_apply] at hdlG'_el
    rw [hinfX] at hdlG'_el
    exact hdlG'_el
  have hH : (tateCup (Rep.res π (shiftUp X)) (Rep.res π Y) (Rep.res π (shiftUp Z))
          ((Rep.resFunctor π).map (shiftUpPairingLeft X Y Z φ)) p q).hom (a ⊗ₜ[ℤ] y)
      = (tateSurjInflation π (shiftUp Z) (p + q) hpq).hom w :=
    h (shiftUp X) Y (shiftUp Z) (shiftUpPairingLeft X Y Z φ) x' y
  have hB : (tateCup X Y Z φ (p + 1) q).hom
        (x ⊗ₜ[ℤ] (tateSurjDeflation π hπ Y q hq).hom y)
      = (tateDegCast Z
            (show ((p + q) + 1 : ℤ) = (p + 1) + q by ring)).hom
          ((TateCohomology.δ hSZ (p + q)).hom w) := by
    have hdlG := (tateCup_isTateCup (k := ℤ) (G := Γ)).delta_left hSX hSZ Y
      (indPairingLeft X Y Z φ) φ (shiftUpPairingLeft X Y Z φ)
      (by simpa [shiftUpShortComplex, shiftUp, MonoidalCategory.tensorHom_id] using
        shiftUp_ladder_left_f X Y Z φ)
      (by simpa [shiftUpShortComplex, shiftUp, MonoidalCategory.tensorHom_id] using
        (shiftUp_ladder_left_g X Y Z φ).symm) p q
    have hdlG_el := congr($hdlG (x' ⊗ₜ[ℤ] (tateSurjDeflation π hπ Y q hq).hom y))
    simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      ModuleCat.id_apply] at hdlG_el
    rw [hx'] at hdlG_el
    exact hdlG_el
  rw [hA, hH, hinfZ, hB]
  exact tateDegCast_tateSurjInflation π Z ((p + q) + 1) ((p + 1) + q) (by ring) (by omega)
    (by omega) ((TateCohomology.δ hSZ (p + q)).hom w)

-- The right-descent step `deflCupAt_step_right` and the culminating
-- general-bidegree theorem `deflCupAt_all` are proved downstream in
-- `CFT/ClassFormations/DeflationCupProjectionLeg.lean`: the chosen route discharges
-- every `q ≤ 0` bidegree directly (`deflCupAt_leg`, a three-branch case split on `q`
-- dispatching to `deflCupAt_base_gen` / `deflCupAt_negOne` / `deflCupAt_negSucc`),
-- which requires the negative-degree branch files
-- (`DeflationCupProjectionNegOne`, `DeflationCupProjectionNegSucc`) that import THIS
-- file — so they cannot live here without an import cycle.
-- (task class-formations-8-3-1-1-1-1-1-4-1-2-1-1-2-1-4-3-2-2-4)

end ClassFieldTheory
