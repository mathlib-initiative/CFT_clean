/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateShapiroNegDeltaRHS

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyCoindDeltaLHS

public import CFT.RepresentationTheory.Homological.ContCohomology.TateShapiroNegBaseDegOne

public import CFT.RepresentationTheory.Homological.ContCohomology.CorLayerCoinvShortComplex

public import CFT.RepresentationTheory.Homological.TateCohomology.HomologyDimensionShiftRes


/-!
# Dimension-shift induction: equality of the two Shapiro composites in all degrees

This file discharges part (b) of the uniqueness/dimension-shift engine (task
`profinite-cohom-18-2-4-1-1-1-3-1-2-1-3-2-2`): the group-changing Shapiro/duality
compatibility square

    homologyCoindLHS (Res A) i n hmn
      = (tateSh K (Res A) i).hom ≫ (tateNegIsoHomology (Res A) i n hmn).hom,   i = -(n+1)

for **all** `n ≥ 1`, from the two single-step δ-squares of part (a) and the base
degree `n = 1` of part (b's) seed.

## Strategy (the `tateCor_tateSh_eq` template, homology flavour)

The proof is a degree induction on `n`, **quantified over the coefficient `G`-rep
`A`**, using the *restriction of a whole-group dimension-shift short exact
sequence* as the shifting SES:

    `S := (shiftDownShortComplex A).map (Rep.resFunctor K.subtype)`
       :  `0 → (shiftDown A)|_K → (Ind_G A)|_K → A|_K → 0`   (over `K`)

so that `S.X₃ = Res A` and `S.X₁ = Res (shiftDown A)` are **again restrictions of
`G`-reps**.  Both single-step δ-squares (`homologyCoindLHS_δ_square`,
`tateSh_comp_tateNegIsoHomology_delta_square`) apply to this `S`, and they share the
Tate connecting map `tateδ hcoind (-(n+2))` on the left and the group-homology
connecting map `groupHomology.δ hS (n+1) n` on the right.

The key economy over `isTateCup_step_left`: we never need the Tate connecting map
to be an isomorphism.  The two squares are pasted onto the inductive hypothesis
`LHS(S.X₁, n) = RHS(S.X₁, n)`, and the shared **right** factor
`groupHomology.δ hS (n+1) n` is a *monomorphism* — its middle term
`(Ind_G A)|_K` is `K`-homology-acyclic (`shiftDown_δ_res_mono`,
`isZero_groupHomology_ind`) — so a single `cancel_mono` upgrades agreement at
degree `n` on `S.X₁` to agreement at degree `n+1` on `S.X₃ = Res A`.

Because the shifting SES stays inside `{Res A : A a G-rep}`, the seeding base case
is exactly `tateSh_comp_homologyCoindIso_base_deg_one` (stated for every `G`-rep
`A`); no general-coefficient base case is required.

-- blueprint.tex foundations:shapiro (Prop 1.13) / foundations:tate-les (Thm 1.12)
-/

@[expose] public section

open CategoryTheory Rep Representation TateCohomology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules.
noncomputable local instance instFintypeOfFiniteHomologyCoindTateShDimShift (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-- **All-degrees crux (LHS-composite form).**

For every `G`-rep `A`, subgroup `K` and degree `n = m + 1 ≥ 1` with `i = -(n+1)`,
the LHS Shapiro composite `homologyCoindLHS (Res A) i n` equals the RHS Shapiro
composite `(tateSh K (Res A) i).hom ≫ (tateNegIsoHomology (Res A) i n).hom`.

This is proved by induction on `m`, using the restriction of the whole-group
shiftDown SES; see the module docstring. -/
-- blueprint.tex foundations:shapiro (Prop 1.13) / foundations:tate-les (Thm 1.12)
theorem homologyCoindLHS_eq_tateSh_composite (K : Subgroup G) [Finite ↥K] :
    ∀ (m : ℕ) (A : Rep k G) (i : ℤ) (hmn : i = -((↑(m + 1) : ℤ) + 1)),
      homologyCoindLHS (Rep.res K.subtype A) i (m + 1) hmn
        = (tateSh K (Rep.res K.subtype A) i).hom
          ≫ (tateNegIsoHomology (Rep.res K.subtype A) i (m + 1) hmn).hom := by
  intro m
  induction m with
  | zero =>
    intro A i hmn
    -- Base case `n = 1`, `i = -2`.
    have hi : i = -2 := by rw [hmn]; norm_num
    subst hi
    -- `homologyCoindLHS (Res A) (-2) 1 _` is the base-case LHS once
    -- `homologyCoindIsoM K (Res A) 1 = homologyCoindIso A K 1` (`homologyCoindIsoM_res`).
    rw [homologyCoindLHS, homologyCoindIsoM_res]
    exact tateSh_comp_homologyCoindIso_base_deg_one A K
  | succ m ih =>
    intro A i hmn
    -- Reindex the target degree `n+1 = m+2` to the δ-square's `S.X₃` index `-(m+1+2)`.
    have hi : i = -((↑(m + 1) : ℤ) + 2) := by rw [hmn]; push_cast; ring
    subst hi
    -- The restriction of the whole-group shiftDown SES to `K`.
    have hS : ((shiftDownShortComplex A).map (Rep.resFunctor K.subtype)).ShortExact :=
      shiftDownShortComplex_res_shortExact A K
    have hcoind : (((shiftDownShortComplex A).map (Rep.resFunctor K.subtype)).map
        (Rep.coindFunctor k K.subtype)).ShortExact :=
      coindRes_shortExact (shiftDownShortComplex_shortExact A) K
    have hind : (((shiftDownShortComplex A).map (Rep.resFunctor K.subtype)).map
        (Rep.indFunctor k K.subtype)).ShortExact :=
      indFunctor_map_shortExact hS
    -- The two single-step δ-squares over `S` at the lower degree `m + 1`.
    have hrhs := tateSh_comp_tateNegIsoHomology_delta_square K hS hcoind (m + 1)
    have hlhs := homologyCoindLHS_δ_square hS hcoind hind (m + 1)
    -- Inductive hypothesis at the coefficient `shiftDown A`, degree `m + 1`,
    -- and at the δ-square's `S.X₁` index `-(m+1+2)+1`.
    have ih_inst := ih (shiftDown A) (-((↑(m + 1) : ℤ) + 2) + 1) (by push_cast; ring)
    -- The shared right factor `groupHomology.δ hS (m+2) (m+1)` is a monomorphism.
    have : Mono (groupHomology.δ hS (m + 1 + 1) (m + 1) rfl) :=
      shiftDown_δ_res_mono A K (m + 1)
    -- Paste the two squares onto `ih_inst` and cancel the shared mono `δ`.
    have key := hlhs.symm.trans
      ((congrArg (fun z => TateCohomology.δ hcoind (-((↑(m + 1) : ℤ) + 2)) ≫ z)
        ih_inst).trans hrhs)
    exact (cancel_mono (groupHomology.δ hS (m + 1 + 1) (m + 1) rfl)).mp key

/-- **All-degrees crux (the reusable lemma consumed by
`profinite-cohom-18-2-4-1-1-1-3-1-2-1-3`).**

For every `G`-rep `A`, subgroup `K`, and degree `n ≥ 1` with `i = -(n+1)`:

    (tateNegIsoHomology (Coind_K^G (Res A)) i n hmn).hom ≫ (homologyCoindIso A K n).hom
      = (tateSh K (Res A) i).hom ≫ (tateNegIsoHomology (Res A) i n hmn).hom.

This is exactly the statement of the `sorry` in
`ContinuousCohomology.homologyCoindIso_comp_tateNegIsoHomology`
(`HomologyRestrictionBridge.lean`), which task
`profinite-cohom-18-2-4-1-1-1-3-1-2-1-3` discharges by `exact`-ing this lemma. -/
-- blueprint.tex foundations:shapiro (Prop 1.13) / foundations:tate-les (Thm 1.12)
theorem homologyCoindIso_comp_tateNegIsoHomology_all (K : Subgroup G) [Finite ↥K]
    (A : Rep k G) (i : ℤ) (n : ℕ) (hmn : i = -((n : ℤ) + 1)) [NeZero n] :
    (tateNegIsoHomology (Rep.coind K.subtype (Rep.res K.subtype A)) i n hmn).hom
        ≫ (homologyCoindIso A K n).hom
      = (tateSh K (Rep.res K.subtype A) i).hom
        ≫ (tateNegIsoHomology (Rep.res K.subtype A) i n hmn).hom := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  -- `homologyCoindLHS (Res A) i (m+1) hmn` unfolds to the goal's LHS once
  -- `homologyCoindIsoM K (Res A) (m+1) = homologyCoindIso A K (m+1)` (`homologyCoindIsoM_res`).
  rw [← homologyCoindIsoM_res]
  exact homologyCoindLHS_eq_tateSh_composite K m A i hmn

end ContinuousCohomology
