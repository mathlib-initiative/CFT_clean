/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

public import CFT.RepresentationTheory.Homological.TateCohomology.TateChangeOfGroup

public import CFT.RepresentationTheory.Homological.TateCohomology.TateResCorBridge

public import CFT.RepresentationTheory.Homological.TateCohomology.InflationRestriction

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.Theorem

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers


/-!
# Relative Tate–Nakayama theory: class-module fundamental cocycle

For a **finite** group `Γ`, a normal subgroup `N ⊴ Γ`, and a coefficient module
`M : Rep ℤ Γ`, this module records the `N`-invariant coefficient
`M^N = Rep.quotientToInvariants M N` (as a `Γ/N`-representation) and the one
class-module helper still consumed downstream:
`exists_fundamentalCocycle_of_isClassModule`.

## History

Earlier revisions of this module hosted an abstract Hochschild–Serre finiteness
*sandwich* (`finite_fixedRep_tate_of_HS` / `finite_fixedRep_tate_of_HS_nonpos`)
together with relative inflation/restriction scaffolding
(`relInfl`/`relRes`/`finite_ker_relInfl`).  The non-positive-degree sandwich was
**not provable from its stated hypotheses**; the relative `N`-fixed Hom-layer
finiteness is instead proved directly by the route-B′ induction on `|Γ|` in
`ClassFieldTheory.finite_relativeHomFixedLayer`
(`CFT/ClassFormations/RelativeHomTN.lean`).  The now-dead sandwich and inflation
scaffolding (and their committed `sorry`) have been removed; only the
fundamental-cocycle extraction below survives.

## Reuse

* `M^N` as a `Γ/N`-representation is Mathlib's `Rep.quotientToInvariants`.
* `exists_fundamentalCocycle_of_isClassModule` reuses the class-module axioms
  (`Ĥ²(G,C) ≅ ZMod (#G)` cyclic) and `groupCohomology.H2π` epi.
-/

@[expose] public section

open CategoryTheory

namespace ClassFieldTheory.RelativeTateNakayama

-- `k = ℤ : Type 0` forces the coefficient/group universes to agree, so `Γ : Type`.
variable {Γ : Type} [Group Γ] [Finite Γ]
  (N : Subgroup Γ) [N.Normal] [Finite ↥N] [Finite (Γ ⧸ N)]
  (M : Rep ℤ Γ) (i : ℤ)

/-- The `N`-invariants `M^N` of the coefficient module `M`, carrying the induced
`Γ/N`-action. Thin alias for Mathlib's `Rep.quotientToInvariants`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — the invariant coefficient `Aᴴ`
noncomputable abbrev fixedRep : Rep ℤ (Γ ⧸ N) := M.quotientToInvariants N

/-!
## Layer 3: the fundamental-cocycle extraction for a class module

The relative `N`-fixed Hom-layer finiteness
`Θⁱ(Γ/N, Hom_ℤ(A,D)^N)` finite for `i ≤ 0` is proved (route B′, induction on
`|Γ|`) in `ClassFieldTheory.finite_relativeHomFixedLayer`
(`CFT/ClassFormations/RelativeHomTN.lean`); it no longer routes through an
abstract Hochschild–Serre finiteness sandwich (the former
`finite_fixedRep_tate_of_HS`/`finite_fixedRep_tate_of_HS_nonpos`, which was not
provable from its stated hypotheses, has been removed together with the dead
`finite_ker_relInfl`/`relInfl`/`relRes` scaffolding).

What remains here is the one still-consumed helper: the extraction of a
*fundamental cocycle* representing the cyclic generator of `Ĥ²`, which a class
module always admits — `exists_fundamentalCocycle_of_isClassModule` below (a class
module has `Ĥ²(G,C) ≅ ZMod (#G)` cyclic, and every degree-2 Tate class is
represented by a `2`-cocycle since `H2π` is epi).  It feeds the finite
Tate–Nakayama theorem `TateCohomology.tn_nakayama_tate_finite` at the base case
and faithful sub-case of the route-B′ induction
(`CFT/ClassFormations/RelativeTNFaithful.lean`).
-/

set_option linter.unusedDecidableInType false in
open scoped groupCohomology in
/-- **Fundamental cocycle of a class module.** A class module `C` has
`Ĥ²(G, C) ≅ ZMod (#G)`, which is cyclic, so it has a generating fundamental
class; and every degree-2 Tate cohomology class is represented by a `2`-cocycle
(`groupCohomology.H2π` is epi). Hence there is a `2`-cocycle `c` whose Tate class
`γ = [c]` is a fundamental class. This is the input both applications of
`tn_nakayama_tate_finite` require. -/
-- blueprint.tex tn:class-module (Def.) — a class module admits a fundamental cocycle.
theorem exists_fundamentalCocycle_of_isClassModule
    {G : Type} [Group G] [Finite G] [DecidableEq G]
    (C : Rep ℤ G) (hC : TateCohomology.IsClassModule C) :
    ∃ c : groupCohomology.cocycles₂ C,
      TateCohomology.IsFundamentalClass C (TateCohomology.tateClassOfCocycle C c) := by
  classical
  -- (ii) at `H = ⊤`: `Ĥ²(⊤, Res^G_⊤ C) ≃+ ZMod (#⊤)`, cyclic of order `#G`.
  let : Fintype G := Fintype.ofFinite _
  let : Fintype ↥(⊤ : Subgroup G) := Fintype.ofFinite _
  obtain ⟨_, ⟨e⟩⟩ := (TateCohomology.isClassModule_iff C).mp hC ⊤
  -- Transport cyclicity across the ⊤-restriction iso: `Ĥ²(G, C)` is additively cyclic.
  have e2 : ↥(tateCohomology (Rep.res (⊤ : Subgroup G).subtype C) 2)
      ≃+ ↥(tateCohomology C 2) :=
    (TateCohomology.tateCohomologyResTopIso C 2).toLinearEquiv.toAddEquiv
  have hcyc : IsAddCyclic ↥(tateCohomology C 2) :=
    isAddCyclic_of_surjective (e.symm.trans e2) (e.symm.trans e2).surjective
  -- A cyclic group has a generator: a fundamental class `γ` with `zmultiples γ = ⊤`.
  obtain ⟨γ, hγ⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp hcyc
  -- Every degree-2 class is represented by a `2`-cocycle: `H2π` is epi (surjective),
  -- and the Tate–group comparison iso is bijective (`tateClassOfCocycle` bridge).
  have hsurj : Function.Surjective ⇑(groupCohomology.H2π C).hom :=
    (ModuleCat.epi_iff_surjective (groupCohomology.H2π C)).1 inferInstance
  obtain ⟨c, hc⟩ :=
    hsurj ((TateCohomology.tateCohomologyIsoGroupCohomology C 2).hom.hom γ)
  refine ⟨c, ?_⟩
  have hγc : TateCohomology.tateClassOfCocycle C c = γ := by
    rw [TateCohomology.tateClassOfCocycle, hc, ModuleCat.inv_hom_apply]
  rw [TateCohomology.isFundamentalClass_iff, hγc, hγ]

-- NOTE: the finiteness corollary for `M = Hom_ℤ(A, D)` is NOT duplicated here.
-- Its single source of truth is `ClassFieldTheory.finite_relativeHomFixedLayer`
-- (`CFT/ClassFormations/RelativeHomTN.lean`, task `class-formations-4-2-1-1-2-1`),
-- which performs the same Hochschild–Serre finiteness transport directly against
-- the two open helpers above (`finite_fixedRep_tate_of_HS` and
-- `exists_fundamentalCocycle_of_isClassModule`).  A separate forwarding corollary
-- here would be a byte-identical duplicate statement, so it is intentionally omitted.

end ClassFieldTheory.RelativeTateNakayama
