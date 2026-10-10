/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationCupProjection

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationCupProjectionNegOne

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationSurjNegCochain


/-!
# The general `q ≤ 0` deflation cochain form (assembly)

blueprint.tex `profinite-cohom:deflation`; `eq:finrec-infl-cup`.

This module assembles the **general `q ≤ 0` deflation cochain form** — the
deflation analog of `tateSurjInflation_tateCocycleClass_gen`
(`DeflationCupProjection.lean`) and the parent lemma of the three Tate-degree
branches
(`class-formations-8-3-1-1-1-1-1-4-1-2-1-1-2-1-4-3-2-1`, decomposed into
`…-4-3-2-1-1` (`q = -1`), `…-4-3-2-1-2` (`q ≤ -2`), and this assembly
`…-4-3-2-1-3`).

## The uniform reduction, and why the concrete model is branch-dependent

For **every** Tate degree `q ≤ 0` the honest surjection deflation
`tateSurjDeflation π hπ Y q` factors — by definition
(`DeflationCupProjection.lean`) — as the subgroup-quotient deflation
`ContinuousCohomology.deflation (Rep.res π Y) π.ker q` for the normal subgroup
`ker π ⊴ Γ'`, followed by the compatible-pair `.inv` coefficient relabel back to
`Y` along `(kerQuotEquiv π hπ, resFixedTrivIso …)`.  That relabel iso is here
named uniformly `surjDeflCompatIso π hπ Y q` (the `q = -1` instance is definitionally
`negOneKerCompatIso π hπ Y`), and the uniform class-level reduction is
`tateSurjDeflation_apply_gen`:

  `(tateSurjDeflation π hπ Y q hq).hom c
      = (surjDeflCompatIso π hπ Y q).inv.hom
          ((ContinuousCohomology.deflation (Rep.res π Y) π.ker q hq).hom c)`.

This is the shared first step of all three branch lemmas.  The **concrete chain
model** of the inner subgroup-quotient deflation, however, is genuinely different
in each Tate degree — invariants at `q = 0`, the coefficient norm on
norm-kernels-mod-augmentation at `q = -1`, inhomogeneous chains
(`deflationChainsTerm`) at `q ≤ -2` — so there is no single uniform-representative
statement below this reduction (a single `∀ q ≤ 0` lemma cannot carry three
different representative types in its conclusion).  The concrete chain model in
each branch is therefore supplied by the already-landed per-branch lemmas, which
together form the branch-dispatch interface:

  * `q = 0`   → `tateSurjDeflation_tateH0Class` (invariant model);
  * `q = -1`  → `tateSurjDeflation_negOne_apply` (`coeffNormNormKer` model);
  * `q ≤ -2`  → `tateSurjDeflation_tateNegClass` (`deflationChainsTerm` model).

The Step-4 leg assembly
(`class-formations-8-3-1-1-1-1-1-4-1-2-1-1-2-1-4-3-2-2`) case-splits `q` itself, so
it consumes the uniform reduction `tateSurjDeflation_apply_gen` together with the
per-branch concrete lemmas named above; no downstream restatement is required.

## Main statements

* `surjDeflCompatIso` — the uniform (all `q`) compatible-pair relabel iso.
* `tateSurjDeflation_apply_gen` — the uniform class-level reduction of the honest
  surjection deflation to the subgroup-quotient deflation plus relabel.
* `tateSurjDeflation_eq_gen` — its morphism-level companion.
-/

@[expose] public section

open CategoryTheory MonoidalCategory groupCohomology
open TateCohomology ContinuousCohomology

namespace ClassFieldTheory
-- Route P (p15-finite-refactor-8-3): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- A named private local instance replaces port-source's file-level
-- `attribute [local instance] Fintype.ofFinite` (PORT_STANDARD rule 1).
noncomputable local instance instFintypeOfFiniteDCPGen (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

universe u

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]
  [DecidableEq Γ'] [DecidableEq Γ]

/-- The uniform (all Tate degrees `q`) compatible-pair relabel iso
`Ĥ^q(Γ, Y) ≅ Ĥ^q(Γ' ⧸ ker π, (Rep.res π Y)^{ker π})` along
`(kerQuotEquiv π hπ, resFixedTrivIso …)` — the exact relabel appearing inside the
definition of `tateSurjDeflation`.  Its `q = -1` instance is definitionally
`negOneKerCompatIso π hπ Y`. -/
-- A transparent wrapper: an iso relabel, `tateCohomologyIsoOfCompatiblePair` at known
-- arguments (the compatibility proof is the API lemma `kerQuotEquiv_mk`).  Tagged
-- `implicit_reducible` so that unfolding it is not a seam (PORT_STANDARD.md rule 2).
@[implicit_reducible]
noncomputable def surjDeflCompatIso (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (Y : Rep ℤ Γ) (q : ℤ) :
    tateCohomology Y q ≅
      tateCohomology (Rep.quotientToInvariants (Rep.res π Y) π.ker) q :=
  TateCohomology.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ)
    (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) Y) q

omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- `surjDeflCompatIso` at `q = -1` is definitionally the `q = -1` branch's relabel
iso `negOneKerCompatIso`. -/
theorem surjDeflCompatIso_negOne (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (Y : Rep ℤ Γ) :
    surjDeflCompatIso π hπ Y (-1) = negOneKerCompatIso π hπ Y := rfl

-- blueprint.tex eq:finrec-infl-cup — general `q ≤ 0` reduction of the honest surjection deflation
omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- **General `q ≤ 0` reduction of the honest surjection deflation (morphism form).**
For a surjection `π : Γ' ↠ Γ` and a `Γ`-module `Y`, at any Tate degree `q ≤ 0` the
honest quotient deflation `tateSurjDeflation π hπ Y q` equals the subgroup-quotient
deflation `ContinuousCohomology.deflation (Rep.res π Y) π.ker q` (for the normal
subgroup `ker π ⊴ Γ'`) followed by the compatible-pair `.inv` relabel
`surjDeflCompatIso π hπ Y q` back to `Y`.  This is the uniform skeleton shared by
all three Tate-degree branches; the concrete chain model of the inner deflation is
branch-dependent (see the module docstring). -/
theorem tateSurjDeflation_eq_gen (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (Y : Rep ℤ Γ) (q : ℤ) (hq : q ≤ 0) :
    tateSurjDeflation π hπ Y q hq
      = ContinuousCohomology.deflation (Rep.res π Y) π.ker q hq
        ≫ (surjDeflCompatIso π hπ Y q).inv := by
  rw [tateSurjDeflation]
  rfl

-- blueprint.tex eq:finrec-infl-cup — general `q ≤ 0` reduction of the honest surjection deflation
omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- **General `q ≤ 0` reduction of the honest surjection deflation (class form).**
Element-level reading of `tateSurjDeflation_eq_gen`: on any class
`c ∈ Ĥ^q(Γ', Rep.res π Y)` at Tate degree `q ≤ 0`, the honest surjection deflation
is the subgroup-quotient deflation `ContinuousCohomology.deflation (Rep.res π Y)
π.ker q` applied to `c`, relabeled back to `Y` by the compatible-pair `.inv`
(`surjDeflCompatIso`).  This is the shared first step of the three branch cochain
forms and the uniform reduction consumed by the Step-4 leg assembly. -/
theorem tateSurjDeflation_apply_gen (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (Y : Rep ℤ Γ) (q : ℤ) (hq : q ≤ 0)
    (c : tateCohomology (Rep.res π Y) q) :
    (tateSurjDeflation π hπ Y q hq).hom c
      = (surjDeflCompatIso π hπ Y q).inv.hom
          ((ContinuousCohomology.deflation (Rep.res π Y) π.ker q hq).hom c) := by
  have happ := congrArg
    (fun m : tateCohomology (Rep.res π Y) q ⟶
        tateCohomology Y q => m.hom c) (tateSurjDeflation_eq_gen π hπ Y q hq)
  simpa only [ModuleCat.comp_apply] using happ

end ClassFieldTheory
