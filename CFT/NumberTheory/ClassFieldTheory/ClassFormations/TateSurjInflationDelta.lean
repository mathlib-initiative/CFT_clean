/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryaginNat

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeCompat

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupCohomologyDelta


/-!
# δ-naturality of `tateSurjInflation` across a dimension-shift short exact sequence

This module establishes that the honest Tate-level inflation across a surjection
`ClassFieldTheory.tateSurjInflation π M i`
(`FiniteNakayamaTatePontryaginNat.lean:78`) commutes with the Tate connecting
homomorphism `TateCohomology.δ` along a short exact sequence of `Γ`-modules
`0 → M' → M → M'' → 0` (pulled back to `Γ'` along `Rep.res π`), in the
positive Tate range `i ≥ 2`.

Concretely, for a short exact sequence `S : ShortComplex (Rep ℤ Γ)` and a Tate
degree `i ≥ 2`, the square

```
Ĥⁱ(Γ, S.X₃)  --TateCohomology.δ-->  Ĥⁱ⁺¹(Γ, S.X₁)
     |                         |
  inf_{X₃}                  inf_{X₁}
     v                         v
Ĥⁱ(Γ', res S.X₃) --TateCohomology.δ--> Ĥⁱ⁺¹(Γ', res S.X₁)
```

commutes (`tateSurjInflation_comp_tateδ`).

## Route

`tateSurjInflation` is (a degree-relabelled transport of) the ordinary
change-of-group map `groupCohomology.map π (𝟙 _)`.  We reduce the Tate square to
the group-cohomology δ-naturality of that map along the short exact sequence,
which is exactly `TateCohomology.map_comm_δ` (the general δ-naturality of
`groupCohomology.map` along an arbitrary group hom, specialised to the identity
coefficient morphisms), and use the Tate ↔ group-cohomology δ comparison
`TateCohomology.tateδ_comp_isoGroupCohomology` at both endpoints.  This does not
route through any res/cor transport.

Source anchors: `blueprint.tex foundations:inf-res` (Prop. 1.29, inflation across
a surjection), `blueprint.tex foundations:tate-les` (Thm. 1.12, the Tate
connecting map and its naturality).
-/

@[expose] public section

open CategoryTheory groupCohomology
open TateCohomology

namespace ClassFieldTheory

universe u

-- `Fintype` out of `[Finite]` (`tateCohomology`, `TateCohomology.δ`): `port-source` carried a
-- file-level `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1)
-- forbids. A named local instance is `instanceReducible`, so statements stay defeq-interchangeable
-- with the `Fintype.ofFinite _` spelling of the neighbouring modules.
noncomputable local instance instFintypeOfFiniteTateSurjInflationDelta
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

-- Route P (p15-finite-refactor-8-1): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]

/-- Unfolding of `tateSurjInflation` at a natural-number degree `n ≥ 2`: it is
the ordinary change-of-group map `groupCohomology.map π (𝟙 _) n` conjugated by the
positive-range Tate ↔ group-cohomology comparison isomorphisms (the degree
relabels `((↑n).toNat : ℤ) = ↑n` collapse to identities). -/
theorem tateSurjInflation_natCast (π : Γ' →* Γ) (M : Rep ℤ Γ) (n : ℕ) [NeZero n]
    (hn : 2 ≤ (n : ℤ)) :
    tateSurjInflation π M (n : ℤ) hn
      = (tateCohomologyIsoGroupCohomology M n).hom
          ≫ groupCohomology.map π (𝟙 (Rep.res π M)) n
          ≫ (tateCohomologyIsoGroupCohomology (Rep.res π M) n).inv := by
  rw [tateSurjInflation]
  simp only [Int.toNat_natCast, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **δ-naturality of `tateSurjInflation` across a dimension-shift SES.**
For a surjection `π : Γ' →* Γ`, a short exact sequence `S` of `Γ`-modules, and a
Tate degree `i ≥ 2`, the honest inflation `tateSurjInflation` commutes with the
Tate connecting homomorphism `TateCohomology.δ`:

```
tateSurjInflation π S.X₃ i hi ≫ TateCohomology.δ (res S) i
  = TateCohomology.δ S i ≫ tateSurjInflation π S.X₁ (i+1) _
```

This is the `C/Z`-slot δ-naturality step needed by the general-bidegree
deflation-cup descent.  Proved by reducing to the group-cohomology δ-naturality
`map_comm_δ` of the underlying `groupCohomology.map π (𝟙 _)`, transported through
the Tate ↔ group-cohomology comparison `tateδ_comp_isoGroupCohomology`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) / foundations:tate-les (Thm. 1.12)
theorem tateSurjInflation_comp_tateδ (π : Γ' →* Γ)
    {S : ShortComplex (Rep ℤ Γ)} (hS : S.ShortExact) (i : ℤ) (hi : 2 ≤ i) :
    tateSurjInflation π S.X₃ i hi ≫ TateCohomology.δ ((Rep.shortExact_res π).2 hS) i
      = TateCohomology.δ hS i ≫ tateSurjInflation π S.X₁ (i + 1) (by omega) := by
  -- Length (~60 lines): necessary — reduce to `ℕ` degrees, then transport Mathlib's
  -- `map_comm_δ` through the Tate ↔ group-cohomology comparison at both endpoints; the
  -- `have`s are the two comparison squares (`tateδ_comp_isoGroupCohomology`) and their
  -- rearrangements, roughly half of it comments. A general lemma ("a map of `groupCohomology`
  -- commuting with δ commutes with `TateCohomology.δ` in degrees ≥ 1") would be the
  -- extraction; this is its only consumer here, so it is left in place. Direct, not circular.
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) :=
    ⟨i.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hn : 2 ≤ n := by exact_mod_cast hi
  have : NeZero n := ⟨by omega⟩
  have : NeZero (n + 1) := ⟨by omega⟩
  have hn1 : (2 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 2 ≤ n + 1)
  -- Group-cohomology δ-naturality of the change-of-group map along the SES.
  have GC := map_comm_δ (k := ℤ) π hS ((Rep.shortExact_res π).2 hS)
      (𝟙 (Rep.res π S.X₁)) (𝟙 (Rep.res π S.X₂)) (𝟙 (Rep.res π S.X₃))
      (by aesop_cat) (by aesop_cat)
      n (n + 1) rfl
  -- Tate ↔ group-cohomology δ comparison at both endpoints; the degree-relabel
  -- `eqToHom` in the comparison is between defeq types (`↑n + 1 = ↑(n+1)`), so it
  -- drops out (`cmpS`/`cmpY` typecheck against the eqToHom-free forms).
  have cmpS : (tateCohomologyIsoGroupCohomology S.X₃ n).hom
        ≫ groupCohomology.δ hS n (n + 1) rfl
      = TateCohomology.δ hS (n : ℤ) ≫ (tateCohomologyIsoGroupCohomology S.X₁ (n + 1)).hom :=
    tateδ_comp_isoGroupCohomology hS n
  -- `cmpY` in the natural `S.map (Rep.resFunctor π)` object form (internally
  -- consistent iso terms); the degree-relabel `eqToHom` drops out by defeq.
  have cmpY : (tateCohomologyIsoGroupCohomology (S.map (Rep.resFunctor π)).X₃ n).hom
        ≫ groupCohomology.δ ((Rep.shortExact_res π).2 hS) n (n + 1) rfl
      = TateCohomology.δ ((Rep.shortExact_res π).2 hS) (n : ℤ)
          ≫ (tateCohomologyIsoGroupCohomology (S.map (Rep.resFunctor π)).X₁ (n + 1)).hom :=
    tateδ_comp_isoGroupCohomology ((Rep.shortExact_res π).2 hS) n
  -- The eqToHom-free rearrangement `eY` of the res-side comparison, first in the
  -- natural `S.map (Rep.resFunctor π)` object form and then re-typed to the
  -- `Rep.res π ·` form (definitionally equal, `(S.map (resFunctor π)).Xᵢ =
  -- Rep.res π S.Xᵢ`) used by the unfolded inflation.
  have eY_nat : (tateCohomologyIsoGroupCohomology (S.map (Rep.resFunctor π)).X₃ n).inv
        ≫ TateCohomology.δ ((Rep.shortExact_res π).2 hS) (n : ℤ)
        ≫ (tateCohomologyIsoGroupCohomology (S.map (Rep.resFunctor π)).X₁ (n + 1)).hom
      = groupCohomology.δ ((Rep.shortExact_res π).2 hS) n (n + 1) rfl := by
    rw [← cmpY, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have eY : (tateCohomologyIsoGroupCohomology (Rep.res π S.X₃) n).inv
        ≫ TateCohomology.δ ((Rep.shortExact_res π).2 hS) (n : ℤ)
        ≫ (tateCohomologyIsoGroupCohomology (Rep.res π S.X₁) (n + 1)).hom
      = groupCohomology.δ ((Rep.shortExact_res π).2 hS) n (n + 1) rfl := eY_nat
  -- Unfold both inflations into ordinary change-of-group maps.
  have hX1inf : tateSurjInflation π S.X₁ ((n : ℤ) + 1) (by omega)
      = (tateCohomologyIsoGroupCohomology S.X₁ (n + 1)).hom
        ≫ groupCohomology.map π (𝟙 (Rep.res π S.X₁)) (n + 1)
        ≫ (tateCohomologyIsoGroupCohomology (Rep.res π S.X₁) (n + 1)).inv :=
    tateSurjInflation_natCast π S.X₁ (n + 1) hn1
  rw [tateSurjInflation_natCast π S.X₃ n hi, hX1inf]
  -- The unfolded inflation presents objects as `Rep.res π S.Xᵢ` while the res-side
  -- connecting map presents them as `(S.map (Rep.resFunctor π)).Xᵢ`; these agree
  -- reducibly on this pin, so plain `rw` gets past the bridges (port-source needed the
  -- extended rewrite).
  rw [← reassoc_of% cmpS, ← reassoc_of% GC]
  -- Goal: `I3hom ≫ gmap₃ ≫ I3'inv ≫ TateCohomology.δ hY = I3hom ≫ gmap₃ ≫ les_δ hY ≫ I1'inv`.
  -- The connecting-map square, solved for the res-side `TateCohomology.δ`; the trailing
  -- `↑(n+1)`-degree identity is discharged by `rw`'s closing `rfl` (`↑n+1 = ↑(n+1)`).
  have hFin : (tateCohomologyIsoGroupCohomology (Rep.res π S.X₃) n).inv
        ≫ TateCohomology.δ ((Rep.shortExact_res π).2 hS) (n : ℤ)
      = groupCohomology.δ ((Rep.shortExact_res π).2 hS) n (n + 1) rfl
          ≫ (tateCohomologyIsoGroupCohomology (Rep.res π S.X₁) (n + 1)).inv := by
    rw [Iso.eq_comp_inv, Category.assoc]
    exact eY
  simp only [Category.assoc]
  -- `rw [hFin]` closes the goal itself (its trailing `rfl` discharges the
  -- `↑n + 1 = ↑(n + 1)` degree identity).
  rw [hFin]

end ClassFieldTheory
