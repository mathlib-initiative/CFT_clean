/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

public import CFT.RepresentationTheory.Homological.TateCohomology.TateConnectingReprNeg

public import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree

/-!
# Concrete representative bottom map for `TateCohomology.δ (-2)` at the negative seam

This module scaffolds the one-degree-lower analogue of the `-1 → 0` seam bottom
map of `CFT/Foundations/TateConnectingReprNeg.lean` (`negSeamBottomMap` /
`negSeamBottom` / `tateNegSeamBottom`), realising the blueprint `δ` recipe across
Tate degrees `-2 → -1` (blueprint.tex `\label{thm:finrec-explicit}`,
`\label{foundations:cochain-complex}`).

* **Source model** `Ĥ⁻²(S.X₃)` is read via group homology `H₁`
  (`tateCohomologyIsoGroupHomology S.X₃ (-2) 1`); a representative is a `1`-cycle
  `z ∈ groupHomology.cycles₁ S.X₃ ⊆ (G →₀ S.X₃)`.
* **Target model** `Ĥ⁻¹(S.X₁)` is read via the concrete norm-kernel model
  `tateCohomologyNegOneIsoKerNorm` / `normCoinvariantsToInvariants`, i.e.
  `ker (N_G : (S.X₁)_G → (S.X₁)ᴳ)`.

The recipe, one degree lower than `TateConnectingReprNeg.lean`:

1. lift a `1`-cycle `z ∈ cycles₁ S.X₃` termwise along the set-theoretic section
   `negSeamSection hS` of `S.g` to `c ∈ (G →₀ S.X₂)` (`negTwoSeamLift`);
2. apply the chain differential `d₁₀ S.X₂ : (G →₀ S.X₂) → S.X₂`
   (`groupHomology.d₁₀`), giving `d₁₀ c ∈ S.X₂` (`negTwoSeamDiff`);
3. since `z ∈ cycles₁ S.X₃` means `d₁₀ z = 0`, and `S.g` commutes with `d₁₀`,
   `S.g (d₁₀ c) = 0`, so `d₁₀ c` pulls back along the mono `S.f` (`negSeam_exact`)
   to `a ∈ S.X₁` (`negTwoSeamPullback`);
4. the class `mk a ∈ (S.X₁)_G` lands in `ker N_G` — because
   `N_G (S.f a) = N_G (d₁₀ c) = 0` (the norm kills every `d₁₀`-boundary) and `S.f`
   is injective — and is the image (`negTwoSeamBottomMap`).

The recipe-step defs and their honest supporting facts (`S.g (d₁₀ c) = 0`,
`mk a ∈ ker N_G`) are fully proved here — they are short chain-level
computations. The genuine well-definedness / `k`-linearity diagram-chase content
(the analogues of `negSeam_pullback_diff_mem_norm_range` /
`negSeam_cokernel_pi_norm_range`, plus the new obligation that the map kills
`boundaries₁ S.X₃`, i.e. descends through `H1π`) is fully proved here via the core
diagram-chase lemma `negTwoSeam_diff_mem_coinvKer` and the lift-independence lemma
`negTwoSeamPullback_mk_eq` (task `finrec-3-3-2-1-1-1-1-2`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Finsupp groupCohomology groupHomology

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

attribute [local instance] Fintype.ofFinite in
-- blueprint.tex foundations:tate-def (Def. 1.11): target-column transport for the
-- `-2 → -1` seam. `Ĥ⁻¹` value of the concrete `ker N_G` model on a native cycle.
/-- **Target-column compatibility for the `-2 → -1` seam bridge.** On a native
degree-`(-1)` Tate homology class packaged (as in `tateNegOneToH0_moduleCatHomologyClass`)
via `homologyIsoSc' (-2) (-1) 0` and `ShortComplex.moduleCatHomologyIso` from the
quotient class of the degree-`0` chain `(chainsIso₀ A).inv a` (a cycle because
`N_G a = 0`), the concrete degree-`(-1)` identification
`tateCohomologyNegOneIsoKerNorm A : Ĥ⁻¹(G, A) ≅ ker (N_G : A_G → Aᴳ)` sends it to the
concrete `ker N_G` class `⟨[a], _⟩` (`[a] = Coinvariants.mk` of `a`).

This is the concrete-object analogue, one degree lower, of the cokernel-side
target column used at the `-1 → 0` seam. Proof: postcomposing
`tateCohomologyNegOneIsoKerNorm` with the `ker N_G` subtype is
`tateNegOneToH0 A ≫ (groupHomology.H0Iso A).hom`
(`tateCohomologyNegOneIsoKerNorm_hom_subtype`), whose value on this class is
computed by `tateNegOneToH0_moduleCatHomologyClass` as `(H0Iso).inv [a]`; the
`H0Iso` round-trip leaves `[a]`. Independent of the source-column child
`finrec-3-3-2-1-1-1-2-1-1-1-1`. -/
lemma tateCohomologyNegOneIsoKerNorm_hom_moduleCatHomologyClass (A : Rep k G) (a : A.V)
    (ha : Representation.norm A.ρ a = 0) :
    (tateCohomologyNegOneIsoKerNorm A).hom.hom
        (((tateComplex A).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)).inv.hom
          (((tateComplex A).sc' (-2) (-1) 0).moduleCatHomologyIso.inv.hom
            (Submodule.Quotient.mk
              ⟨(chainsIso₀ A).inv.hom a, by
                have h : (Rep.tateNorm A).hom ((chainsIso₀ A).inv.hom a) = 0 := by
                  rw [tateNorm_eq', ModuleCat.hom_comp, ModuleCat.hom_comp,
                    ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.comp_apply,
                    ModuleCat.hom_inv_apply, ha, map_zero]
                exact LinearMap.mem_ker.mpr h⟩)))
      = ⟨((Rep.coinvariantsMk k G).app A).hom a,
          LinearMap.mem_ker.2 (by
            apply Subtype.ext
            rw [ZeroMemClass.coe_zero]
            exact ha)⟩ := by
  apply Subtype.ext
  set cls : tateCohomology A (-1) :=
    ((tateComplex A).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)).inv.hom
      (((tateComplex A).sc' (-2) (-1) 0).moduleCatHomologyIso.inv.hom
        (Submodule.Quotient.mk
          ⟨(chainsIso₀ A).inv.hom a, by
            have h : (Rep.tateNorm A).hom ((chainsIso₀ A).inv.hom a) = 0 := by
              rw [tateNorm_eq', ModuleCat.hom_comp, ModuleCat.hom_comp,
                ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.comp_apply,
                ModuleCat.hom_inv_apply, ha, map_zero]
            exact LinearMap.mem_ker.mpr h⟩)) with hcls
  have e := congrArg (fun m => m.hom cls) (tateCohomologyNegOneIsoKerNorm_hom_subtype A)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
  rw [hcls, tateNegOneToH0_moduleCatHomologyClass A a ha] at e
  rw [← ModuleCat.comp_apply (groupHomology.H0Iso A).inv (groupHomology.H0Iso A).hom,
    Iso.inv_hom_id, ModuleCat.id_apply] at e
  exact e

section NegTwoSeam

variable {S : ShortComplex (Rep k G)} (hS : S.ShortExact)

include hS

/-- **Termwise lift of a `1`-cycle to `S.X₂`.** For `z ∈ cycles₁ S.X₃`, lift each
coefficient of `z ∈ (G →₀ S.X₃)` along the chosen set-theoretic section of `S.g`
(`negSeamSection`), producing `c ∈ (G →₀ S.X₂)`. Step 1 of the `δ` recipe, one
degree lower than `negSeamLift`. -/
-- blueprint.tex thm:finrec-explicit (δ, deg -2 → -1); foundations:cochain-complex
noncomputable def negTwoSeamLift (z : cycles₁ S.X₃) : G →₀ S.X₂ :=
  z.1.sum fun g x => single g (negSeamSection hS x)

omit [Finite G] in
/-- Pushing `negTwoSeamLift` back down along `S.g` (termwise) recovers `z`, since
the section splits `S.g`. -/
lemma negTwoSeamLift_mapRange_g (z : cycles₁ S.X₃) :
    Finsupp.mapRange.linearMap S.g.hom.toLinearMap (negTwoSeamLift hS z) = z.1 := by
  rw [negTwoSeamLift, map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single z.1]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
  congr 1
  exact negSeamSection_spec hS _

omit [Finite G] hS in
/-- **`S.g` intertwines the chain differential `d₁₀` with its termwise pushout.**
For any `c ∈ (G →₀ S.X₂)`, `S.g (d₁₀ c) = d₁₀ (S.g ∘ c)`, the naturality of the
seam differential `∂` across the mono/epi at degree `-2 → -1`. -/
lemma negTwoSeam_g_d₁₀ (c : G →₀ S.X₂) :
    S.g.hom ((d₁₀ S.X₂).hom c)
      = (d₁₀ S.X₃).hom (Finsupp.mapRange.linearMap S.g.hom.toLinearMap c) := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add g x f _ _ ih =>
    simp only [map_add, ih, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
    congr 1
    rw [d₁₀_single, d₁₀_single, map_sub]
    congr 1
    exact (Rep.hom_comm_apply S.g g⁻¹ x)

/-- **Chain differential applied to the lift.** `d₁₀ c ∈ S.X₂` for `c` the lift of
`z`. This is the seam differential `∂` at the Tate seam `-2 → -1`. Step 2 of the
recipe. -/
-- blueprint.tex thm:finrec-explicit (δ, deg -2 → -1); foundations:cochain-complex
noncomputable def negTwoSeamDiff (z : cycles₁ S.X₃) : S.X₂ :=
  (d₁₀ S.X₂).hom (negTwoSeamLift hS z)

omit [Finite G] in
/-- The differential of the lift maps to `0` under `S.g`, i.e. `S.g (d₁₀ c) = 0`,
because `z` is a `1`-cycle (`d₁₀ z = 0`) and `S.g` commutes with `d₁₀`. This is the
fact that unlocks the pull-back along `S.f` in step 3. -/
lemma negTwoSeamDiff_g_eq_zero (z : cycles₁ S.X₃) :
    S.g.hom (negTwoSeamDiff hS z) = 0 := by
  rw [negTwoSeamDiff, negTwoSeam_g_d₁₀, negTwoSeamLift_mapRange_g hS z]
  exact (LinearMap.mem_ker.1 z.2)

/-- **Pull-back along `S.f`.** Since `d₁₀ c` is killed by `S.g` it lies in the
image of the mono `S.f` (`negSeam_exact`); a `Classical`-chosen preimage gives
`a ∈ S.X₁` with `S.f a = d₁₀ c`. Step 3 of the recipe. -/
-- blueprint.tex thm:finrec-explicit (δ, deg -2 → -1)
noncomputable def negTwoSeamPullback (z : cycles₁ S.X₃) : S.X₁ :=
  (negSeam_exact hS (negTwoSeamDiff_g_eq_zero hS z)).choose

omit [Finite G] in
@[simp]
lemma negTwoSeamPullback_spec (z : cycles₁ S.X₃) :
    S.f.hom (negTwoSeamPullback hS z) = negTwoSeamDiff hS z :=
  (negSeam_exact hS (negTwoSeamDiff_g_eq_zero hS z)).choose_spec

omit hS in
attribute [local instance] Fintype.ofFinite in
/-- **The norm kills every `d₁₀`-boundary.** For any `c ∈ (G →₀ A)`,
`N_G (d₁₀ c) = 0`, since `N_G (ρ g⁻¹ x - x) = N_G x - N_G x = 0` by
`Representation.norm_self_apply`. -/
lemma norm_d₁₀_eq_zero {A : Rep k G} (c : G →₀ A) :
    A.ρ.norm ((d₁₀ A).hom c) = 0 := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add g x f _ _ ih =>
    rw [map_add, map_add, ih, add_zero, d₁₀_single, map_sub,
      A.ρ.norm_self_apply g⁻¹ x, sub_self]

attribute [local instance] Fintype.ofFinite in
/-- The pull-back `a` has vanishing norm: `N_G a = 0`. Indeed `S.f (N_G a) =
N_G (S.f a) = N_G (d₁₀ c) = 0` and `S.f` is injective. Hence `mk a` lands in
`ker N_G`, the target model. Step 4 of the recipe (the "lands in `ker N_G`"
obligation), fully proved. -/
lemma negTwoSeamPullback_norm_eq_zero (z : cycles₁ S.X₃) :
    S.X₁.ρ.norm (negTwoSeamPullback hS z) = 0 := by
  have hinj : Function.Injective S.f.hom := (Rep.mono_iff_injective _).1 hS.mono_f
  apply hinj
  rw [map_zero]
  have hfnorm : S.f.hom (S.X₁.ρ.norm (negTwoSeamPullback hS z))
      = S.X₂.ρ.norm (S.f.hom (negTwoSeamPullback hS z)) := by
    simp only [Representation.norm, LinearMap.coe_sum, Finset.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun σ _ =>
      (Rep.hom_comm_apply S.f σ (negTwoSeamPullback hS z))
  rw [hfnorm, negTwoSeamPullback_spec hS z, negTwoSeamDiff, norm_d₁₀_eq_zero]

/-- The image `mk a ∈ (S.X₁)_G` lies in `ker (normCoinvariantsToInvariants S.X₁)`,
the concrete target model of `Ĥ⁻¹(S.X₁)`. -/
lemma negTwoSeamPullback_mk_mem_ker (z : cycles₁ S.X₃) :
    Representation.Coinvariants.mk S.X₁.ρ (negTwoSeamPullback hS z)
      ∈ LinearMap.ker (normCoinvariantsToInvariants S.X₁).hom := by
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  rw [normCoinvariantsToInvariants, ModuleCat.hom_ofHom, Representation.Coinvariants.lift_mk,
    LinearMap.codRestrict_apply, ZeroMemClass.coe_zero]
  exact negTwoSeamPullback_norm_eq_zero hS z

omit hS [Finite G] in
/-- **Naturality of the chain differential `d₁₀` under a `Rep` morphism.** For any
`φ : A ⟶ B` and `c ∈ (G →₀ A)`, `φ (d₁₀ c) = d₁₀ (φ ∘ c)`. Generalises
`negTwoSeam_g_d₁₀` to an arbitrary equivariant map. -/
lemma hom_d₁₀ {A B : Rep k G} (φ : A ⟶ B) (c : G →₀ A) :
    φ.hom ((d₁₀ A).hom c)
      = (d₁₀ B).hom (Finsupp.mapRange.linearMap φ.hom.toLinearMap c) := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add g x f _ _ ih =>
    simp only [map_add, ih, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
    congr 1
    rw [d₁₀_single, d₁₀_single, map_sub]
    congr 1
    exact (Rep.hom_comm_apply φ g⁻¹ x)

omit hS [Finite G] in
/-- **Naturality of the chain differential `d₂₁` under a `Rep` morphism.** For any
`φ : A ⟶ B` and `c ∈ (G × G →₀ A)`, applying `φ` termwise commutes with `d₂₁`. -/
lemma mapRange_d₂₁ {A B : Rep k G} (φ : A ⟶ B) (c : G × G →₀ A) :
    Finsupp.mapRange.linearMap φ.hom.toLinearMap ((d₂₁ A).hom c)
      = (d₂₁ B).hom (Finsupp.mapRange.linearMap φ.hom.toLinearMap c) := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add g x f _ _ ih =>
    simp only [map_add, ih]
    congr 1
    conv_rhs => rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, d₂₁_single]
    rw [d₂₁_single]
    simp only [map_add, map_sub, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
    rw [show (Rep.Hom.hom φ).toLinearMap ((A.ρ g.1⁻¹) x)
        = (B.ρ g.1⁻¹) ((Rep.Hom.hom φ).toLinearMap x) from Rep.hom_comm_apply φ g.1⁻¹ x]

omit hS [Finite G] in
/-- **The image of `d₁₀` is the augmentation submodule.** Every `d₁₀`-boundary
maps to `0` in the coinvariants `A_G`, since `d₁₀ (single g x) = ρ g⁻¹ x - x` is a
basic augmentation element. -/
lemma d₁₀_mk_eq_zero {A : Rep k G} (b : G →₀ A) :
    Representation.Coinvariants.mk A.ρ ((d₁₀ A).hom b) = 0 := by
  induction b using Finsupp.induction with
  | zero => simp
  | single_add g x f _ _ ih =>
    rw [map_add, map_add, ih, add_zero, d₁₀_single]
    exact (Representation.Coinvariants.mk_eq_zero _).2
      (Representation.Coinvariants.sub_mem_ker (ρ := A.ρ) g⁻¹ x)

/-- **Termwise section-lift of an arbitrary indexed family.** For any index type
`ι` and `c ∈ (ι →₀ S.X₃)`, lift each coefficient along the set-theoretic section
`negSeamSection hS` of `S.g`. Generalises `negTwoSeamLift` to arbitrary indices
(used for the `2`-chain lift in the boundary-vanishing chase). -/
noncomputable def seamSectionLift {ι : Type u} (c : ι →₀ S.X₃) : ι →₀ S.X₂ :=
  c.sum fun g x => single g (negSeamSection hS x)

omit [Finite G] in
lemma seamSectionLift_mapRange_g {ι : Type u} (c : ι →₀ S.X₃) :
    Finsupp.mapRange.linearMap S.g.hom.toLinearMap (seamSectionLift hS c) = c := by
  rw [seamSectionLift, map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single c]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
  congr 1
  exact negSeamSection_spec hS _

omit [Finite G] in
/-- **Core well-definedness diagram-chase.** If `d ∈ S.X₁` and `c ∈ (G →₀ S.X₂)`
satisfy `S.f d = d₁₀ c` and `S.g ∘ c = 0` (termwise), then `d` lies in the
augmentation submodule, i.e. `mk d = 0` in `(S.X₁)_G`.

This is the `\label{thm:finrec-explicit}` `δ` well-definedness chase at the seam
`-2 → -1`: since each coefficient of `c` is killed by `S.g`, it lifts along the
mono `S.f` to `b ∈ (G →₀ S.X₁)`; then `S.f d = d₁₀ c = d₁₀ (S.f ∘ b) = S.f (d₁₀ b)`,
so `d = d₁₀ b` by injectivity of `S.f`, and `mk (d₁₀ b) = 0`. -/
lemma negTwoSeam_diff_mem_coinvKer {d : S.X₁} {c : G →₀ S.X₂}
    (hf : S.f.hom d = (d₁₀ S.X₂).hom c)
    (hg : Finsupp.mapRange.linearMap S.g.hom.toLinearMap c = 0) :
    Representation.Coinvariants.mk S.X₁.ρ d = 0 := by
  classical
  -- Each coefficient of `c` is killed by `S.g`.
  have hcoef : ∀ g, S.g.hom (c g) = 0 := by
    intro g
    have h0 : (Finsupp.mapRange.linearMap S.g.hom.toLinearMap c) g = 0 := by rw [hg]; rfl
    rwa [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply] at h0
  -- A choice of `S.f`-preimage for elements killed by `S.g`.
  set P : S.X₂ → S.X₁ :=
    fun y => if h : S.g.hom y = 0 then (negSeam_exact hS h).choose else 0 with hP
  have hPspec : ∀ y, S.g.hom y = 0 → S.f.hom (P y) = y := by
    intro y hy
    simp only [hP, dite_eq_left hy]
    exact (negSeam_exact hS hy).choose_spec
  -- Termwise lift `b ∈ (G →₀ S.X₁)` with `S.f ∘ b = c`.
  set b : G →₀ S.X₁ := c.sum fun g x => single g (P x) with hb
  have hbspec : Finsupp.mapRange.linearMap S.f.hom.toLinearMap b = c := by
    rw [hb, map_finsuppSum]
    conv_rhs => rw [← Finsupp.sum_single c]
    refine Finsupp.sum_congr fun g hg' => ?_
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
    congr 1
    exact hPspec (c g) (hcoef g)
  -- `S.f d = S.f (d₁₀ b)`, hence `d = d₁₀ b` by injectivity.
  have hinj : Function.Injective S.f.hom := (Rep.mono_iff_injective _).1 hS.mono_f
  have hd : d = (d₁₀ S.X₁).hom b := by
    apply hinj
    rw [hf, hom_d₁₀ S.f b, hbspec]
  rw [hd]
  exact d₁₀_mk_eq_zero b

omit [Finite G] in
/-- **Value of the seam recipe depends only on the class data.** For a `1`-cycle
`z`, any `c ∈ (G →₀ S.X₂)` lifting `z` (`S.g ∘ c = z`) together with any pull-back
`d` (`S.f d = d₁₀ c`) computes the same coinvariant class as the canonical recipe.
This packages independence of the `Classical` choices and lift. -/
lemma negTwoSeamPullback_mk_eq (z : cycles₁ S.X₃) {c : G →₀ S.X₂} {d : S.X₁}
    (hcg : Finsupp.mapRange.linearMap S.g.hom.toLinearMap c = z.1)
    (hfd : S.f.hom d = (d₁₀ S.X₂).hom c) :
    Representation.Coinvariants.mk S.X₁.ρ d
      = Representation.Coinvariants.mk S.X₁.ρ (negTwoSeamPullback hS z) := by
  have key : Representation.Coinvariants.mk S.X₁.ρ (d - negTwoSeamPullback hS z) = 0 := by
    apply negTwoSeam_diff_mem_coinvKer hS (c := c - negTwoSeamLift hS z)
    · rw [map_sub, hfd, negTwoSeamPullback_spec hS z, negTwoSeamDiff, map_sub]
    · rw [map_sub, hcg, negTwoSeamLift_mapRange_g hS z, sub_self]
  rw [map_sub, sub_eq_zero] at key
  exact key

/-- **Concrete `-2 → -1` seam bottom map (linear-map form).**
`cycles₁ S.X₃ → ker (N_G : (S.X₁)_G → (S.X₁)ᴳ)`, `z ↦ mk a`, the genuine `δ`
diagram chase of `\label{thm:finrec-explicit}` one degree lower than
`negSeamBottomMap`.

The underlying set-map is the honest recipe (termwise section → lift →
`d₁₀` → pull-back → `mk`-class), and its values land in `ker N_G` by
`negTwoSeamPullback_mk_mem_ker` (fully proved). The `k`-linearity fields
(`map_add'`, `map_smul'`) — which package the independence of the map on the
`Classical` choices — are proved via the lift-independence lemma
`negTwoSeamPullback_mk_eq` (task `finrec-3-3-2-1-1-1-1-2`). -/
-- blueprint.tex thm:finrec-explicit (δ, deg -2 → -1); foundations:cochain-complex
noncomputable def negTwoSeamBottomMap :
    cycles₁ S.X₃ →ₗ[k]
      LinearMap.ker (normCoinvariantsToInvariants S.X₁).hom where
  toFun z := ⟨Representation.Coinvariants.mk S.X₁.ρ (negTwoSeamPullback hS z),
    negTwoSeamPullback_mk_mem_ker hS z⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    change Representation.Coinvariants.mk S.X₁.ρ (negTwoSeamPullback hS (x + y))
      = Representation.Coinvariants.mk S.X₁.ρ (negTwoSeamPullback hS x)
        + Representation.Coinvariants.mk S.X₁.ρ (negTwoSeamPullback hS y)
    rw [← map_add]
    refine (negTwoSeamPullback_mk_eq hS (x + y)
      (c := negTwoSeamLift hS x + negTwoSeamLift hS y)
      (d := negTwoSeamPullback hS x + negTwoSeamPullback hS y) ?_ ?_).symm
    · rw [map_add, negTwoSeamLift_mapRange_g hS x, negTwoSeamLift_mapRange_g hS y]
      exact (AddSubmonoid.coe_add _ _ _).symm
    · rw [map_add, map_add, negTwoSeamPullback_spec hS x, negTwoSeamPullback_spec hS y,
        negTwoSeamDiff, negTwoSeamDiff]
  map_smul' := by
    intro r x
    apply Subtype.ext
    change Representation.Coinvariants.mk S.X₁.ρ (negTwoSeamPullback hS (r • x))
      = r • Representation.Coinvariants.mk S.X₁.ρ (negTwoSeamPullback hS x)
    rw [← map_smul]
    refine (negTwoSeamPullback_mk_eq hS (r • x)
      (c := r • negTwoSeamLift hS x)
      (d := r • negTwoSeamPullback hS x) ?_ ?_).symm
    · rw [map_smul, negTwoSeamLift_mapRange_g hS x]
      rfl
    · rw [map_smul, map_smul, negTwoSeamPullback_spec hS x, negTwoSeamDiff]

/-- The underlying recipe of `negTwoSeamBottomMap`: `z ↦ ⟨mk (negTwoSeamPullback hS z), _⟩`.
The intended unfolding point of the definition; consumers rewrite with it instead of
unfolding the `LinearMap` structure literal. -/
lemma negTwoSeamBottomMap_apply (z : cycles₁ S.X₃) :
    negTwoSeamBottomMap hS z
      = ⟨Representation.Coinvariants.mk S.X₁.ρ (negTwoSeamPullback hS z),
          negTwoSeamPullback_mk_mem_ker hS z⟩ :=
  rfl

/-- **The bottom map kills `boundaries₁` (descent through `H1π`).** Every element
of `ker (groupHomology.H1π S.X₃)` — i.e. every `1`-boundary, `groupHomology.H1π_eq_zero_iff` —
is sent to `0` by `negTwoSeamBottomMap`. This is the well-definedness obligation
that lets the map descend from cycles to `H₁ = Ĥ⁻²`; it is the analogue of
`negSeam_pullback_diff_mem_norm_range` / `negSeam_cokernel_pi_norm_range` one
degree lower, and additionally the new `boundaries₁`-vanishing obligation (extra
versus the `-1 → 0` seam, whose source was already `H₀`). Proved via
`negTwoSeamPullback_mk_eq` with the canonical `d₂₁`-lift (task
`finrec-3-3-2-1-1-1-1-2`). -/
-- blueprint.tex thm:finrec-explicit (δ, deg -2 → -1); foundations:cochain-complex
lemma negTwoSeamBottomMap_ker_H1π_le :
    LinearMap.ker (groupHomology.H1π S.X₃).hom ≤ LinearMap.ker (negTwoSeamBottomMap hS) := by
  intro z hz
  rw [LinearMap.mem_ker] at hz ⊢
  -- `z` is a `1`-boundary: `z.1 = d₂₁ y`.
  have hb : z.1 ∈ groupHomology.boundaries₁ S.X₃ :=
    (groupHomology.H1π_eq_zero_iff z).1 hz
  obtain ⟨y, hy⟩ := hb
  -- Lift `y` termwise; then `d₂₁ (lift y)` is a lift of `z` with vanishing `d₁₀`.
  apply Subtype.ext
  rw [negTwoSeamBottomMap_apply, ZeroMemClass.coe_zero]
  have hval := negTwoSeamPullback_mk_eq hS z
    (c := (d₂₁ S.X₂).hom (seamSectionLift hS y)) (d := 0) ?_ ?_
  · -- `mk 0 = mk (pullback z)`, so `mk (pullback z) = 0`.
    rw [map_zero] at hval
    exact hval.symm
  · -- `S.g ∘ (d₂₁ (lift y)) = d₂₁ y = z.1`.
    rw [mapRange_d₂₁ S.g (seamSectionLift hS y), seamSectionLift_mapRange_g hS y, hy]
  · -- `S.f 0 = 0 = d₁₀ (d₂₁ (lift y))`.
    rw [map_zero, ← ModuleCat.comp_apply, d₂₁_comp_d₁₀ S.X₂]
    rfl

/-- **Concrete `-2 → -1` seam bottom map (`ModuleCat`-morphism form),** on the
concrete cycles object `ModuleCat.of k (cycles₁ S.X₃)`. Analogue of
`negSeamBottom`. -/
noncomputable def negTwoSeamBottom :
    ModuleCat.of k (cycles₁ S.X₃) ⟶
      ModuleCat.of k (LinearMap.ker (normCoinvariantsToInvariants S.X₁).hom) :=
  ModuleCat.ofHom (negTwoSeamBottomMap hS)

/-- **Concrete `-2 → -1` seam bottom map, on the abstract source object**
`groupHomology S.X₃ 1 = Ĥ⁻²(S.X₃)` (via `tateCohomologyIsoGroupHomology`), as the
interface needs: `groupHomology S.X₃ 1 ⟶ ModuleCat.of k (ker N_G)`. It is the
descent of `negTwoSeamBottomMap` through the epi `H1π S.X₃` — legitimate because
the map kills `ker (H1π)` (`negTwoSeamBottomMap_ker_H1π_le`) — mirroring how
`tateNegSeamBottom` is assembled from `negSeamBottom`. -/
-- blueprint.tex thm:finrec-explicit (δ, deg -2 → -1)
noncomputable def tateNegTwoSeamBottom :
    groupHomology S.X₃ 1 ⟶
      ModuleCat.of k (LinearMap.ker (normCoinvariantsToInvariants S.X₁).hom) :=
  ModuleCat.ofHom
    (((LinearMap.ker (groupHomology.H1π S.X₃).hom).liftQ (negTwoSeamBottomMap hS)
        (negTwoSeamBottomMap_ker_H1π_le hS)).comp
      (LinearMap.quotKerEquivOfSurjective (groupHomology.H1π S.X₃).hom
        ((ModuleCat.epi_iff_surjective (groupHomology.H1π S.X₃)).1 inferInstance)).symm.toLinearMap)

/-- The underlying recipe of `tateNegTwoSeamBottom`: transport a class back to
`cycles₁ S.X₃ ⧸ ker H1π` and apply the descended `negTwoSeamBottomMap`. The intended
unfolding point of the definition. -/
lemma tateNegTwoSeamBottom_hom_apply (x : groupHomology S.X₃ 1) :
    (tateNegTwoSeamBottom hS).hom x
      = (LinearMap.ker (groupHomology.H1π S.X₃).hom).liftQ (negTwoSeamBottomMap hS)
          (negTwoSeamBottomMap_ker_H1π_le hS)
          ((LinearMap.quotKerEquivOfSurjective (groupHomology.H1π S.X₃).hom
            ((ModuleCat.epi_iff_surjective (groupHomology.H1π S.X₃)).1 inferInstance)).symm x) :=
  rfl

attribute [local instance] Fintype.ofFinite in
/-- **Native-coordinate `δ_eq` formula for the Tate snake at the `-2 → -1` seam.**

Instantiates Mathlib's `ShortComplex.ShortExact.δ_eq`
(`Mathlib/Algebra/Homology/HomologySequence.lean`) for the Tate snake
`TateCohomology.map_tateComplexFunctor_shortExact hS` at the negative seam `i = -2`,
`j = -1`. Given a representative cochain `x₃` in degree `-2` of `tateComplex S.X₃` that is a
cocycle (`x₃ ≫ d (-2) (-1) = 0`), a lift `x₂` along `g` (`x₂ ≫ g⁻² = x₃`), and a pull-back
`x₁` along `f` (`x₁ ≫ f⁻¹ = x₂ ≫ d (-2) (-1)`), the abstract connecting map
`TateCohomology.δ hS (-2)`
sends the class of `x₃` to the class of `x₁` in the snake's *native* homology/cycles
coordinates — before any transport through `tateCohomologyIsoGroupHomology` /
`tateCohomologyNegOneIsoKerNorm`.

This is the one-degree-lower analogue of `tateδ_negOne_δ_eq`
(`CFT/Foundations/TateConnectingReprNeg.lean`). The intermediate lifts `x₂` and `x₁` and the
hypotheses `hx₂`, `hx₁` are exactly what the concrete `-2 → -1` seam recipe of this file
provides (`negTwoSeamLift`/`negTwoSeamLift_mapRange_g`, `negTwoSeamPullback_spec`,
`negTwoSeamDiff_g_eq_zero`); this lemma is the reusable bridge consumed by the packaging
task `finrec-3-3-2-1-1-1-2-1-1-1` to transport the identity through the representative isos
(respecting the `H1π` descent, `negTwoSeamBottomMap_ker_H1π_le`) and, in turn, by the
assembly `finrec-3-3-2-1-1-1-2-1-2`.

`hx₁'` is the (automatically satisfied) cocycle condition on the pull-back `x₁`, exposed as
an explicit argument only to name the cycle `liftCycles x₁ 0 …`. -/
-- blueprint.tex thm:finrec-explicit (δ, deg -2 → -1); foundations:tate-les (Thm. 1.12)
theorem tateδ_negTwo_δ_eq {A : ModuleCat k}
    (x₃ : A ⟶ (tateComplex S.X₃).X (-2))
    (hx₃ : x₃ ≫ (tateComplex S.X₃).d (-2) (-1) = 0)
    (x₂ : A ⟶ (tateComplex S.X₂).X (-2))
    (hx₂ : x₂ ≫ ((tateComplexFunctor k G).map S.g).f (-2) = x₃)
    (x₁ : A ⟶ (tateComplex S.X₁).X (-1))
    (hx₁ : x₁ ≫ ((tateComplexFunctor k G).map S.f).f (-1)
        = x₂ ≫ (tateComplex S.X₂).d (-2) (-1))
    (hx₁' : x₁ ≫ (tateComplex S.X₁).d (-1) 0 = 0) :
    (tateComplex S.X₃).liftCycles x₃ (-1) ((ComplexShape.up ℤ).next_eq' (by rfl)) hx₃
        ≫ (tateComplex S.X₃).homologyπ (-2) ≫ TateCohomology.δ hS (-2)
      = (tateComplex S.X₁).liftCycles x₁ 0 ((ComplexShape.up ℤ).next_eq' (by rfl)) hx₁'
          ≫ (tateComplex S.X₁).homologyπ (-1) :=
  (TateCohomology.map_tateComplexFunctor_shortExact hS).δ_eq (-2) (-1) (by rfl)
    x₃ hx₃ x₂ hx₂ x₁ hx₁ 0 ((ComplexShape.up ℤ).next_eq' (by rfl))

omit hS in
attribute [local instance] Fintype.ofFinite in
/-- **Native cycles ↔ `cycles₁` identification at the source seam degree `-2`.**

The degree `-2 = .negSucc 1` slot of `tateComplex A` is the degree-`1` slot of the
inhomogeneous *chains* of `A` (`tateComplex.evalNeg`); this iso carries the native
cycles object `(tateComplex A).cycles (-2)` onto the concrete low-degree cycles type
`cycles₁ A ⊆ (G →₀ A)`, threading Mathlib's `ConnectData` restriction data
(`CochainComplex.ConnectData.homologyIsoNeg`'s cycles-level analogue) and
`groupHomology.isoCycles₁`.

Concretely it is `restrictionCyclesIso.symm` (identifying `Ĥ`-native cycles at `-2`
with the cycles of the restricted complex at index `1`), followed by the cycles
functor applied to `restrictionLEIso` (identifying the restricted complex with
`inhomogeneousChains A`), followed by `isoCycles₁`. It is the source-column
cycles analogue of the homology iso `tateCohomologyIsoGroupHomology A (-2) 1`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11): `Ĥ⁻² ≅ H₁`, cycles level.
noncomputable def negTwoCyclesIsoCycles₁ (A : Rep k G) :
    (tateComplex A).cycles (-2) ≅ ModuleCat.of k (groupHomology.cycles₁ A) :=
  ((tateComplexConnectData A).cochainComplex.restrictionCyclesIso
      (ComplexShape.embeddingUpIntLE (-1)) 1 0 (by simp) (j' := -2) (k' := -1)
      (by simp) (by simp) (by simp)).symm ≪≫
    HomologicalComplex.cyclesMapIso (tateComplexConnectData A).restrictionLEIso 1 ≪≫
    groupHomology.isoCycles₁ A

-- PORT (PORT_STANDARD rule 3): a transparent wrapper — the `≪≫` composite of three known isos
-- (`restrictionCyclesIso.symm`, `cyclesMapIso restrictionLEIso`, `isoCycles₁`) — so consumers may
-- unfold it at `.implicit` transparency. Attribute form keeps the `sigdiff` signature text intact.
attribute [implicit_reducible] negTwoCyclesIsoCycles₁

omit hS in
attribute [local instance] Fintype.ofFinite in
set_option backward.isDefEq.respectTransparency false in
/-- **Source-column compatibility for the `-2 → -1` seam.**

The native homology projection at Tate degree `-2`, read through the source
representative iso `tateCohomologyIsoGroupHomology A (-2) 1`
(`Ĥ⁻²(A) ≅ H₁(A)`, a wrapper over `TateCohomology.isoGroupHomology`, whose
component is `ConnectData.homologyIsoNeg`), is `groupHomology.H1π A` composed with
the cycles identification `negTwoCyclesIsoCycles₁`:

    homologyπ (-2) ≫ (tateCohomologyIsoGroupHomology A (-2) 1 _).hom
      = (negTwoCyclesIsoCycles₁ A).hom ≫ groupHomology.H1π A.

This is the reusable source-side transport lemma consumed by the bridge assembly
`finrec-3-3-2-1-1-1-2-1-1-1-3` (and, downstream, the `δ₁` packaging
`finrec-3-3-2-1-1-1-2-1-2`): it lets a native cycles class at `-2` be rewritten as
`H1π` of the corresponding `1`-cycle in `cycles₁ A`, respecting the `H1π` descent.

Route (deferred to the grandchild): unwind `homologyIsoNeg` into
`restrictionHomologyIso.symm ≪≫ homologyMapIso restrictionLEIso`, then apply the
Mathlib compatibilities `homologyπ_restrictionHomologyIso_hom`/`_inv` and
`homologyπ_naturality`, and use `groupHomology.H1π = isoCycles₁.inv ≫ π A 1`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11): `Ĥ⁻² ≅ H₁` on cycles/homology.
theorem homologyπ_tateCohomologyIsoGroupHomology_negTwo (A : Rep k G) :
    (tateComplex A).homologyπ (-2) ≫
        (tateCohomologyIsoGroupHomology A (-2) 1 (by norm_num)).hom
      = (negTwoCyclesIsoCycles₁ A).hom ≫ groupHomology.H1π A := by
  rw [show (tateCohomologyIsoGroupHomology A (-2) 1 (by norm_num)).hom
      = ((tateComplexConnectData A).homologyIsoNeg 1 (-2)
          (by omega)).hom from rfl]
  rw [negTwoCyclesIsoCycles₁, groupHomology.H1π,
    CochainComplex.ConnectData.homologyIsoNeg]
  simp only [Iso.trans_hom, Iso.symm_hom, HomologicalComplex.homologyMapIso_hom,
    HomologicalComplex.cyclesMapIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [HomologicalComplex.homologyπ_restrictionHomologyIso_inv_assoc,
    HomologicalComplex.homologyπ_naturality]

omit hS in
attribute [local instance] Fintype.ofFinite in
/-- **Source-side cycles/`chainsIso₁` compatibility at Tate degree `-2`.**

The native cycles identification `negTwoCyclesIsoCycles₁ A` (`Ĥ⁻²`-cycles `≅ cycles₁ A`),
read back to the underlying degree-`(-2) = negSucc 1` chain vector via the mono
`(tateComplex A).iCycles (-2)`, recovers the concrete `1`-cycle `z.1 ∈ (G →₀ A)`
transported through `chainsIso₁ A` (recall `(tateComplex A).X (-2)` is *definitionally*
`(inhomogeneousChains A).X 1` via `tateComplex.evalNeg`).  Concretely:

    (tateComplex A).iCycles (-2) ((negTwoCyclesIsoCycles₁ A).inv z) = (chainsIso₁ A).inv z.1.

This is the cycles-level source bridge (the `-2` analogue of the degree-`(-1)`
`hcyc` step inside `tateCohomologyNegOneIso_kernelTateToKerNorm_liftCycles`): it lets
the abstract native cycle `negTwoCyclesIsoCycles₁.inv z` be replaced by the explicit
generator cochain `x₃` built from `z.1`, so that `tateδ_negTwo_δ_eq` can be applied.
Proof route: unfold `negTwoCyclesIsoCycles₁` and chase `restrictionCyclesIso_hom_iCycles`,
`HomologicalComplex.cyclesMap_i`, `isoCycles₁_inv_comp_iCycles`, then cancel the
mutually-inverse `restrictionXIso`/`restrictionLEIso` degree components. -/
-- blueprint.tex foundations:tate-def (Def. 1.11): `Ĥ⁻² ≅ H₁`, cycles/`chainsIso₁` level.
theorem negTwoCyclesIsoCycles₁_inv_iCycles (A : Rep k G) (z : groupHomology.cycles₁ A) :
    ((tateComplex A).iCycles (-2)).hom ((negTwoCyclesIsoCycles₁ A).inv.hom z)
      = (chainsIso₁ A).inv.hom z.1 := by
  have key : (negTwoCyclesIsoCycles₁ A).inv ≫ (tateComplex A).iCycles (-2)
      = (groupHomology.shortComplexH1 A).moduleCatLeftHomologyData.i ≫ (chainsIso₁ A).inv := by
    simp only [negTwoCyclesIsoCycles₁, Iso.trans_inv, Iso.symm_inv, Category.assoc,
      HomologicalComplex.cyclesMapIso_inv,
      HomologicalComplex.restrictionCyclesIso_hom_iCycles]
    simp only [HomologicalComplex.cyclesMap_i_assoc,
      groupHomology.isoCycles₁_inv_comp_iCycles_assoc,
      CochainComplex.ConnectData.restrictionLEIso_inv_f,
      HomologicalComplex.restrictionXIso, eqToIso.inv, eqToIso.hom]
    -- Mathlib v4.36 no longer folds the trailing `eqToHom ≫ eqToHom` degree composite to the
    -- identity during the simp chain (the fold is type-incorrect at `implicit` transparency);
    -- the composite is defeq to the identity, so close by `rfl` at default transparency.
    rfl
  rw [← ModuleCat.comp_apply, key]
  rfl

attribute [local instance] Fintype.ofFinite in
set_option backward.isDefEq.respectTransparency false in
/-- **The reusable `-2 → -1` seam bridge lemma.**

On a representative `1`-cycle `z ∈ groupHomology.cycles₁ S.X₃` of a source class
`Ĥ⁻²(S.X₃) ≅ H₁(S.X₃)`, the abstract Tate connecting map `TateCohomology.δ hS (-2)`, read
*into* the source representative iso `tateCohomologyIsoGroupHomology S.X₃ (-2) 1`
(`Ĥ⁻² ≅ H₁`) on the domain and *out through* the target representative iso
`tateCohomologyNegOneIsoKerNorm S.X₁` (`Ĥ⁻¹ ≅ ker N_G`) on the codomain, equals the
concrete negative-seam bottom-map value `negTwoSeamBottomMap hS z`
(`z ↦ [pull-back of `d₁₀` of a `g`-lift of `z`]`).

This packages the three inputs into the single identity consumed by the assembly
`finrec-3-3-2-1-1-1-2-1-2`:

* the native-coordinate `δ_eq` formula `tateδ_negTwo_δ_eq` (with representatives
  `x₃`/`x₂`/`x₁` induced by `negTwoSeamLift`/`negTwoSeamPullback`, whose hypotheses
  are discharged by `negTwoSeamLift_mapRange_g`, `negTwoSeamPullback_spec`,
  `negTwoSeamDiff_g_eq_zero`);
* the source-column transport `homologyπ_tateCohomologyIsoGroupHomology_negTwo`
  (via `negTwoCyclesIsoCycles₁`), which rewrites `(isoGH).inv (H1π z)` as the native
  homology class `homologyπ (-2)` of the corresponding `-2`-cycle; and
* the target-column transport `tateCohomologyNegOneIsoKerNorm_hom_moduleCatHomologyClass`,
  which reads the resulting native `Ĥ⁻¹` class as the concrete `ker N_G` class
  `⟨mk (negTwoSeamPullback hS z), _⟩`.

The descent through `H1π` (this lemma's independence of the `boundaries₁` part of
`z`) is exactly `negTwoSeamBottomMap_ker_H1π_le` / `groupHomology.H1π_eq_zero_iff`,
as already encoded in `negTwoSeamBottomMap`.

The substantive assembly of the three transports is deferred to
`sorry -- proof: finrec-3-3-2-1-1-1-2-1-1-1-3-1`. -/
-- blueprint.tex thm:finrec-explicit (δ, deg -2 → -1); foundations:tate-les (Thm. 1.12)
-- Length (~135 lines). Necessary as written: three element-level transports (source column,
-- the `δ_eq` cochains `x₃`/`x₂`/`x₁` with their four hypotheses, target column) spliced together;
-- not circular. Extractable: the `hx₂`/`hx₁` blocks are one-degree-lower copies of the sibling
-- `tateCohomologyNegOneIso_comp_tateNegSeamBottom`; a general "`δ_eq` at a concrete chain" lemma
-- stated at the `inhomogeneousChains` spelling would absorb both, but stating it needs Mathlib
-- component lemmas for `tateComplex.evalNeg` (the upstream `ConnectData.X` seam that also keeps
-- this declaration's flag), so the extraction waits for that upstream change.
theorem tateδ_negTwo_bridge (z : groupHomology.cycles₁ S.X₃) :
    (tateCohomologyNegOneIsoKerNorm S.X₁).hom.hom
        ((TateCohomology.δ hS (-2)).hom
          ((tateCohomologyIsoGroupHomology S.X₃ (-2) 1 (by norm_num)).inv.hom
            ((groupHomology.H1π S.X₃).hom z)))
      = negTwoSeamBottomMap hS z := by
  -- === Source rewrite: `(isoGH).inv (H1π z) = homologyπ(-2) c` for `c` the native cycle. ===
  set c : (tateComplex S.X₃).cycles (-2) := (negTwoCyclesIsoCycles₁ S.X₃).inv.hom z with hc
  have key2 : (negTwoCyclesIsoCycles₁ S.X₃).inv ≫ (tateComplex S.X₃).homologyπ (-2)
      = groupHomology.H1π S.X₃
          ≫ (tateCohomologyIsoGroupHomology S.X₃ (-2) 1 (by norm_num)).inv := by
    rw [Iso.eq_comp_inv, Category.assoc,
      homologyπ_tateCohomologyIsoGroupHomology_negTwo S.X₃, Iso.inv_hom_id_assoc]
  have hsrc : (tateCohomologyIsoGroupHomology S.X₃ (-2) 1 (by norm_num)).inv.hom
        ((groupHomology.H1π S.X₃).hom z)
      = ((tateComplex S.X₃).homologyπ (-2)).hom c := by
    have happ := congrArg (fun m => (ModuleCat.Hom.hom m) z) key2
    rw [hc]; exact happ.symm
  rw [hsrc]
  -- goal: NegOneKerNorm.hom (TateCohomology.δ(-2) (homologyπ(-2) c)) = negTwoSeamBottomMap hS z
  -- === The explicit generator cochain `x₃` from the cycle `c`. ===
  set v : (tateComplex S.X₃).X (-2) := ((tateComplex S.X₃).iCycles (-2)).hom c with hv
  have hviso : v = (chainsIso₁ S.X₃).inv.hom z.1 := by
    rw [hv, hc]; exact negTwoCyclesIsoCycles₁_inv_iCycles S.X₃ z
  have hvd : ((tateComplex S.X₃).d (-2) (-1)).hom v = 0 := by
    rw [hv, ← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]; simp
  set x₃ : ModuleCat.of k k ⟶ (tateComplex S.X₃).X (-2) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _ v) with hx₃def
  have hx₃1 : x₃.hom (1 : k) = v := by
    rw [hx₃def]; exact LinearMap.toSpanSingleton_apply_one k _ v
  have hx₃ : x₃ ≫ (tateComplex S.X₃).d (-2) (-1) = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext_ring
    rw [ModuleCat.hom_comp, LinearMap.comp_apply]
    change ((tateComplex S.X₃).d (-2) (-1)).hom (x₃.hom (1 : k)) = 0
    rw [hx₃1, hvd]
  -- `c` equals the `liftCycles ≫ homologyπ` representative at `1`.
  have hlc1 : ((tateComplex S.X₃).liftCycles x₃ (-1)
        ((ComplexShape.up ℤ).next_eq' (by rfl)) hx₃).hom (1 : k) = c := by
    apply (ModuleCat.mono_iff_injective ((tateComplex S.X₃).iCycles (-2))).1 inferInstance
    rw [← ModuleCat.comp_apply, HomologicalComplex.liftCycles_i, hx₃1, hv]
  -- === The lift `x₂` and pull-back `x₁` cochains. ===
  set x₂ : ModuleCat.of k k ⟶ (tateComplex S.X₂).X (-2) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _
      ((chainsIso₁ S.X₂).inv.hom (negTwoSeamLift hS z))) with hx₂def
  have hx₂1 : x₂.hom (1 : k) = (chainsIso₁ S.X₂).inv.hom (negTwoSeamLift hS z) := by
    rw [hx₂def]; exact LinearMap.toSpanSingleton_apply_one k _ _
  have hchain₂ : (chainsIso₁ S.X₂).hom.hom (x₂.hom (1 : k)) = negTwoSeamLift hS z :=
    (congrArg (chainsIso₁ S.X₂).hom.hom hx₂1).trans (by
      rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply])
  set x₁ : ModuleCat.of k k ⟶ (tateComplex S.X₁).X (-1) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _
      ((chainsIso₀ S.X₁).inv.hom (negTwoSeamPullback hS z))) with hx₁def
  have hx₁1 : x₁.hom (1 : k) = (chainsIso₀ S.X₁).inv.hom (negTwoSeamPullback hS z) := by
    rw [hx₁def]; exact LinearMap.toSpanSingleton_apply_one k _ _
  have hchain₁ : (chainsIso₀ S.X₁).hom.hom (x₁.hom (1 : k)) = negTwoSeamPullback hS z :=
    (congrArg (chainsIso₀ S.X₁).hom.hom hx₁1).trans (by
      rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply])
  -- `hx₂ : x₂ ≫ g⁻² = x₃`, checked through the mono `chainsIso₁ S.X₃`.
  have hnatg : ((tateComplexFunctor k G).map S.g).f (-2) ≫ (chainsIso₁ S.X₃).hom
      = (chainsIso₁ S.X₂).hom ≫ groupHomology.chainsMap₁ (MonoidHom.id G) S.g :=
    groupHomology.chainsMap_f_1_comp_chainsIso₁ (MonoidHom.id G) S.g
  have hx₂ : x₂ ≫ ((tateComplexFunctor k G).map S.g).f (-2) = x₃ := by
    apply ModuleCat.hom_ext; apply LinearMap.ext_ring
    apply (ModuleCat.mono_iff_injective (chainsIso₁ S.X₃).hom).1 inferInstance
    have hL : (chainsIso₁ S.X₃).hom.hom
          ((((tateComplexFunctor k G).map S.g).f (-2)).hom (x₂.hom (1 : k))) = z.1 := by
      have hh := congrArg (fun m => (ModuleCat.Hom.hom m) (x₂.hom (1 : k))) hnatg
      refine hh.trans ?_
      change (groupHomology.chainsMap₁ (MonoidHom.id G) S.g).hom
          ((chainsIso₁ S.X₂).hom.hom (x₂.hom (1 : k))) = z.1
      rw [hchain₂]
      change Finsupp.mapRange.linearMap S.g.hom.toLinearMap
          (Finsupp.lmapDomain S.X₂ k (MonoidHom.id G) (negTwoSeamLift hS z)) = z.1
      rw [MonoidHom.coe_id, Finsupp.lmapDomain_id, LinearMap.id_apply]
      exact negTwoSeamLift_mapRange_g hS z
    have hR : (chainsIso₁ S.X₃).hom.hom (x₃.hom (1 : k)) = z.1 := by
      rw [hx₃1, hviso, ← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
    erw [hL, hR]
  -- `hx₁' : x₁ ≫ d(-1) 0 = 0` (norm kills the pull-back class).
  have hnorm0 : (Rep.tateNorm S.X₁).hom
      ((chainsIso₀ S.X₁).inv.hom (negTwoSeamPullback hS z)) = 0 := by
    rw [tateNorm_eq', ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      LinearMap.comp_apply, LinearMap.comp_apply, ModuleCat.hom_inv_apply,
      negTwoSeamPullback_norm_eq_zero hS z, map_zero]
  have hx₁' : x₁ ≫ (tateComplex S.X₁).d (-1) 0 = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext_ring
    rw [ModuleCat.hom_comp, LinearMap.comp_apply]
    change ((tateComplex S.X₁).d (-1) 0).hom (x₁.hom (1 : k)) = 0
    rw [hx₁1]
    exact hnorm0
  -- `hx₁ : x₁ ≫ f⁻¹ = x₂ ≫ d(-2)(-1)`, checked through the mono `chainsIso₀ S.X₂`.
  have hnatf : ((tateComplexFunctor k G).map S.f).f (-1) ≫ (chainsIso₀ S.X₂).hom
      = (chainsIso₀ S.X₁).hom ≫ S.f.toModuleCatHom :=
    groupHomology.chainsMap_f_0_comp_chainsIso₀ (MonoidHom.id G) S.f
  have hcomp : (chainsIso₁ S.X₂).hom ≫ d₁₀ S.X₂
      = (inhomogeneousChains S.X₂).d 1 0 ≫ (chainsIso₀ S.X₂).hom :=
    comp_d₁₀_eq S.X₂
  have hx₁ : x₁ ≫ ((tateComplexFunctor k G).map S.f).f (-1)
      = x₂ ≫ (tateComplex S.X₂).d (-2) (-1) := by
    apply ModuleCat.hom_ext; apply LinearMap.ext_ring
    apply (ModuleCat.mono_iff_injective (chainsIso₀ S.X₂).hom).1 inferInstance
    have hL : (chainsIso₀ S.X₂).hom.hom
          ((((tateComplexFunctor k G).map S.f).f (-1)).hom (x₁.hom (1 : k)))
        = negTwoSeamDiff hS z := by
      have hh := congrArg (fun m => (ModuleCat.Hom.hom m) (x₁.hom (1 : k))) hnatf
      refine hh.trans ?_
      change S.f.toModuleCatHom.hom ((chainsIso₀ S.X₁).hom.hom (x₁.hom (1 : k)))
          = negTwoSeamDiff hS z
      rw [hchain₁]
      exact negTwoSeamPullback_spec hS z
    have hR : (chainsIso₀ S.X₂).hom.hom
          (((tateComplex S.X₂).d (-2) (-1)).hom (x₂.hom (1 : k)))
        = negTwoSeamDiff hS z := by
      have hh := congrArg (fun m => (ModuleCat.Hom.hom m) (x₂.hom (1 : k))) hcomp
      refine hh.symm.trans ?_
      change (d₁₀ S.X₂).hom ((chainsIso₁ S.X₂).hom.hom (x₂.hom (1 : k))) = negTwoSeamDiff hS z
      rw [hchain₂, negTwoSeamDiff]
    erw [hL, hR]
  -- === Rewrite the source class through `δ_eq`. ===
  have hz : ((tateComplex S.X₃).homologyπ (-2)).hom c
      = ((tateComplex S.X₃).liftCycles x₃ (-1) ((ComplexShape.up ℤ).next_eq' (by rfl)) hx₃
          ≫ (tateComplex S.X₃).homologyπ (-2)).hom (1 : k) := by
    rw [ModuleCat.comp_apply, hlc1]
  rw [hz]
  -- Native connecting-map identity at the representative `1`.
  have hδapp := congrArg (fun m => (ModuleCat.Hom.hom m) (1 : k))
    (tateδ_negTwo_δ_eq hS x₃ hx₃ x₂ hx₂ x₁ hx₁ hx₁')
  have hcomb := congrArg
    (fun w => (tateCohomologyNegOneIsoKerNorm S.X₁).hom.hom w) hδapp
  refine hcomb.trans ?_
  -- === Target read. ===
  have htgt := tateCohomologyNegOneIso_kernelTateToKerNorm_liftCycles S.X₁
    (negTwoSeamPullback hS z) (negTwoSeamPullback_norm_eq_zero hS z) x₁ (1 : k) hx₁1 hx₁'
  refine htgt.trans ?_
  apply Subtype.ext
  rw [negTwoSeamBottomMap_apply]
  simp only [Rep.coinvariantsMk_app_hom]
  rfl

/-- **`H1π` descent identity for `tateNegTwoSeamBottom`.**

By construction `tateNegTwoSeamBottom hS` is the descent of the concrete recipe
`negTwoSeamBottomMap hS` through the epi `groupHomology.H1π S.X₃`; this records the
computational content of that descent, namely that pre-composing with `H1π`
recovers `negTwoSeamBottomMap` on representative cycles. -/
-- blueprint.tex thm:finrec-explicit (δ, deg -2 → -1)
theorem tateNegTwoSeamBottom_H1π (z : groupHomology.cycles₁ S.X₃) :
    (tateNegTwoSeamBottom hS).hom ((groupHomology.H1π S.X₃).hom z)
      = negTwoSeamBottomMap hS z := by
  rw [tateNegTwoSeamBottom_hom_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
    Submodule.liftQ_apply]

attribute [local instance] Fintype.ofFinite in
/-- **Commuting-square lemma for `TateCohomology.δ (-2)` at the negative seam.**

The Tate connecting map `TateCohomology.δ hS (-2) : Ĥ⁻²(S.X₃) ⟶ Ĥ⁻¹(S.X₁)`, read through the
representative isomorphisms `tateCohomologyIsoGroupHomology S.X₃ (-2) 1`
(`Ĥ⁻² ≅ H₁(S.X₃)`) on the source and `tateCohomologyNegOneIsoKerNorm S.X₁`
(`Ĥ⁻¹ ≅ ker (N_G : (S.X₁)_G → (S.X₁)ᴳ)`) on the target, is the concrete
negative-seam bottom map `tateNegTwoSeamBottom hS` built directly from the `δ`
diagram chase (termwise section of `S.g` → lift → `d₁₀` → pull back along `S.f`
→ class in `ker N_G`).

This is the one-degree-lower analogue of
`tateCohomologyNegOneIso_comp_tateNegSeamBottom`: it intertwines the abstract
snake connecting map (the definition of `TateCohomology.δ`, coming from
`TateCohomology.map_tateComplexFunctor_shortExact hS`) with the concrete recipe
of `finrec-3-3-2-1-1-1-1`, and unblocks the `δ₁` cochain formula
`finrec-3-3-2-1-1`.

The proof is the short assembly promised by the notes: cancel the source
representative iso against its inverse (writing an arbitrary class as
`isoGH.inv (H1π z)` for a representative cycle `z`), unfold `tateNegTwoSeamBottom`
as the `H1π` descent of `negTwoSeamBottomMap` (`tateNegTwoSeamBottom_H1π`), and
rewrite the resulting concrete value with the packaged bridge lemma
`tateδ_negTwo_bridge`. -/
-- blueprint.tex thm:finrec-explicit (δ, deg -2 → -1); foundations:tate-les (Thm. 1.12)
theorem tateCohomologyIsoGroupHomology_comp_tateNegTwoSeamBottom :
    (tateCohomologyIsoGroupHomology S.X₃ (-2) 1 (by norm_num)).hom
        ≫ tateNegTwoSeamBottom hS
      = TateCohomology.δ hS (-2) ≫ (tateCohomologyNegOneIsoKerNorm S.X₁).hom := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun w => ?_
  set y := (tateCohomologyIsoGroupHomology S.X₃ (-2) 1 (by norm_num)).hom.hom w with hy
  obtain ⟨z, hz⟩ :=
    (ModuleCat.epi_iff_surjective (groupHomology.H1π S.X₃)).1 inferInstance y
  have hw : (tateCohomologyIsoGroupHomology S.X₃ (-2) 1 (by norm_num)).inv.hom
        ((groupHomology.H1π S.X₃).hom z) = w := by
    rw [hz, hy, ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    ← hy, ← hz, tateNegTwoSeamBottom_H1π, ← hw]
  exact (tateδ_negTwo_bridge hS z).symm

end NegTwoSeam

end TateCohomology
