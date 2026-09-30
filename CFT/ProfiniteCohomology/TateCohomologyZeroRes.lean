/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.TateCohomologyZeroCoind


/-!
# Degree-0 `tateZeroπ`-form of the subgroup Tate restriction

This module records the degree-`0` `tateZeroπ`-form naturality of the subgroup
Tate restriction `CFT.Foundations.tateRes`, mirroring the existing degree-0
coefficient bridges in `TateCohomologyZeroNat.lean`
(`tateZeroπ_comp_tateCohomologyFunctor_map`) and the degree-0 Tate–Shapiro bridge
in `TateCohomologyZeroCoind.lean` (`tateZeroπ_comp_tateCohomologyCoindIso`).

## Main declarations

* `invariantsResSubgroupMap` — the natural inclusion `A^G ↪ A^H` (a `G`-invariant
  vector is `H`-invariant), the subgroup analogue of
  `RestrictionLimit.invariants_le_res`.
* `tateZeroπ_comp_tateRes` — the degree-`0` `tateZeroπ`-form of `tateRes`:
    `tateZeroπ A ≫ tateRes A H 0
       = ModuleCat.ofHom (invariantsResSubgroupMap A H) ≫ tateZeroπ (Rep.res H.subtype A)`.

This is the missing prerequisite for discharging the degree-`0` clause
`deflation_comp_tateRes_layer_zero`.
-/

universe u

open CategoryTheory Rep Representation
open CFT.Foundations

namespace CFT.ProfiniteCohomology

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (same idiom as `CFT/ProfiniteCohomology/TateNormSnakeMorphism.lean`).
noncomputable local instance instFintypeOfFiniteTateZeroRes (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — invariants restrict along a subgroup
omit [Finite G] in
/-- A `G`-invariant vector is `H`-invariant: `A^G ≤ A^H`.  Subgroup analogue of
`CFT.ProfiniteCohomology.invariants_le_res`. -/
theorem invariants_le_subgroup_res (A : Rep k G) (H : Subgroup G) :
    A.ρ.invariants ≤ (Rep.res H.subtype A).ρ.invariants := by
  intro x hx
  rw [Representation.mem_invariants] at hx ⊢
  intro h
  exact hx (H.subtype h)

/-- The natural inclusion `A^G ↪ A^H` of invariants along the subgroup `H ≤ G`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — degree-0 shadow of `tateRes`
noncomputable def invariantsResSubgroupMap (A : Rep k G) (H : Subgroup G) :
    A.ρ.invariants →ₗ[k] (Rep.res H.subtype A).ρ.invariants :=
  Submodule.inclusion (invariants_le_subgroup_res A H)

omit [Finite G] in
@[simp]
lemma invariantsResSubgroupMap_coe (A : Rep k G) (H : Subgroup G)
    (x : A.ρ.invariants) :
    (invariantsResSubgroupMap A H x : A.V) = (x : A.V) := rfl

-- Performance: measured proof cost ~450 heartbeats (`hygiene-heartbeats-20`);
-- the former `maxHeartbeats 1000000` override was retired (default budget suffices).
-- The `respectTransparency false` toggle below is still needed for the cross-
-- definitional `tateRes`/Shapiro-bridge matching.
set_option backward.isDefEq.respectTransparency false in
/-- **Degree-0 `tateZeroπ`-form of the subgroup Tate restriction.**  The canonical
degree-`0` surjection `tateZeroπ` intertwines the subgroup Tate restriction
`CFT.Foundations.tateRes A H 0` with the invariants inclusion
`invariantsResSubgroupMap A H : A^G ↪ A^H`.

`tateRes A H 0` unfolds (over `Rep k G`) to
`homologyMap (restrictedRes A H) 0 ≫ (restrictedTateComplexHomologyIso A H 0).hom`,
where `restrictedRes A H = tateComplex.map η` for the unit
`η := (resCoindAdjunction k H.subtype).unit.app A : A ⟶ Coind (Res A)`, and
`restrictedTateComplexHomologyIso A H 0 = tateCohomologyCoindIso (Res A) 0`
definitionally.  Substituting the degree-`0` coefficient bridge
`tateZeroπ_comp_tateCohomologyFunctor_map η` and the degree-`0` Tate–Shapiro
bridge `tateZeroπ_comp_tateCohomologyCoindIso` (evaluation-at-`1` = `shEval1`)
reduces the claim to the pointwise identity
`shEval1 H (Res A) (coeffInvariantsMap η x) = x` for `x ∈ A^G`, which holds since
the coind unit satisfies `(η x).1 1 = (Res A).ρ 1 x = x`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20); foundations:shapiro (Prop. 1.13)
theorem tateZeroπ_comp_tateRes (A : Rep k G) (H : Subgroup G) [Finite ↥H] :
    tateZeroπ A ≫ CFT.Foundations.tateRes A H 0
      = ModuleCat.ofHom (invariantsResSubgroupMap A H) ≫
          tateZeroπ (Rep.res H.subtype A) := by
  set η : A ⟶ Rep.coind H.subtype (Rep.res H.subtype A) :=
    (Rep.resCoindAdjunction k H.subtype).unit.app A with hη
  -- Unfold `tateRes` in degree `0` into the coefficient functor map of the unit
  -- followed by the (definitionally equal) degree-`0` Tate–Shapiro bridge.
  have hunfold : CFT.Foundations.tateRes A H 0
      = (_root_.tateCohomologyFunctor 0).map η
        ≫ (tateCohomologyCoindIso (Rep.res H.subtype A) 0).hom := rfl
  rw [hunfold, ← Category.assoc,
    tateZeroπ_comp_tateCohomologyFunctor_map η, Category.assoc,
    tateZeroπ_comp_tateCohomologyCoindIso H (Rep.res H.subtype A),
    ← Category.assoc]
  -- Reduce to the linear-map identity `shEval1 ∘ coeffInvariantsMap η = incl`.
  congr 1
  rw [← ModuleCat.ofHom_comp]
  congr 1
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  -- `shEval1 (coeffInvariantsMap η x)` reads off `(η x).1 1`, which equals `x`.
  rw [invariantsResSubgroupMap_coe, LinearMap.comp_apply, shEval1_coe_apply,
    coeffInvariantsMap_coe, hη]
  change ((resCoindToHom H.subtype A (Rep.res H.subtype A) (𝟙 _)).hom (x : A.V) : G → A.V) 1
      = (x : A.V)
  rw [resCoindToHom_hom_apply_coe]
  simp

end CFT.ProfiniteCohomology
