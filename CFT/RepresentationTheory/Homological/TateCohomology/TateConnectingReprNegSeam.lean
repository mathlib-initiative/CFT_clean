/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.TateConnectingReprNeg

public import CFT.RepresentationTheory.Homological.TateCohomology.DimensionShift


/-!
# Negative-seam δ-iso transport onto the norm-kernel / norm-quotient descriptions

This module specialises the general negative-seam commuting square
`TateCohomology.tateCohomologyNegOneIso_comp_tateNegSeamBottom`
(the `-1 → 0` companion of `cokernelπ_comp_tateδ_zero`) to the canonical
down-shift short exact sequence

    SB = TateCohomology.shiftDownShortComplex A
       = (0 → A₋₁ = ker ν_A → Ind_G(A) → A → 0)

(`shiftDownShortComplex_shortExact`), whose `X₃` is `A` and whose `X₁` is
`A₋₁ = ker ν_A`.

For this SES the Tate connecting map at degree `-1`,

    TateCohomology.δ (shiftDownShortComplex_shortExact A) (-1)
      : Ĥ⁻¹(G, A) ⟶ Ĥ⁰(G, A₋₁),

read through the representative isomorphisms

  - `tateCohomologyNegOneIso A`  (`Ĥ⁻¹(G, A) ≅ ker (tateH0Norm A) = ₙA / I_G A`),
  - `tateCohomologyIsoNormQuotient (shiftDownShortComplex A).X₁`
    (`Ĥ⁰(G, A₋₁) ≅ coker (tateH0Norm A₋₁) = (A₋₁)ᴳ / N_G A₋₁`),

is the concrete negative-seam bottom map `tateNegSeamBottom` built from the `δ₃`
diagram chase (section of `ν` → lift → seam `∂⁰ = N_G` → pull back along the mono
`A₋₁ ↪ Ind_G(A)` → class). This is the `(-1) → 0` analogue of the degree-`0`
seam square `tateH0ToTateZero_comp_tateδ`.

We provide the same specialisation for the target module `ℚ/ℤ = QZMod`
(the down-shift SES `shiftDownShortComplex QZMod`), needed for the target side of
the evaluation-cup transport (blueprint.tex `tn:duality-QZ` Case `i = 0`).

Blueprint references: `foundations:dim-shift`, `foundations:tate-def`,
`foundations:tate-les`, `tn:duality-QZ` (Case `i = 0`, ~L3494–3533).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits groupCohomology

namespace TateCohomology

universe u

section General

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

attribute [local instance] Fintype.ofFinite in
/-- **Reformulation of the negative-seam square as a description of `tateNegSeamBottom`.**
Prepending `(tateCohomologyNegOneIso S.X₃).inv` to
`tateCohomologyNegOneIso_comp_tateNegSeamBottom` exhibits the composite

    (tateCohomologyNegOneIso S.X₃).inv ≫ TateCohomology.δ hS (-1)
      ≫ (tateCohomologyIsoNormQuotient S.X₁).hom

— i.e. the abstract Tate connecting map `TateCohomology.δ hS (-1)` read through the
norm-kernel description of `Ĥ⁻¹(S.X₃)` (source) and the norm-quotient description
of `Ĥ⁰(S.X₁)` (target) — as the concrete `δ₃` recipe `tateNegSeamBottom hS`. -/
-- blueprint.tex thm:finrec-explicit (δ₃, deg -1 → 0); foundations:tate-les (Thm. 1.12)
theorem tateNegSeamBottom_eq {S : ShortComplex (Rep k G)} (hS : S.ShortExact) :
    (tateCohomologyNegOneIso S.X₃).inv ≫ TateCohomology.δ hS (-1)
        ≫ (tateCohomologyIsoNormQuotient S.X₁).hom
      = tateNegSeamBottom hS := by
  rw [← tateCohomologyNegOneIso_comp_tateNegSeamBottom hS,
    Iso.inv_hom_id_assoc]

end General

section ShiftDown

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

attribute [local instance] Fintype.ofFinite in
/-- **Negative-seam δ-iso transport for the down-shift SES.**
The `(-1) → 0` seam identifies the Tate connecting isomorphism of
`shiftDownShortComplex A` (`0 → A₋₁ → Ind_G(A) → A → 0`), read through the
norm-kernel/norm-quotient descriptions, with the concrete `δ₃` recipe
`tateNegSeamBottom (shiftDownShortComplex_shortExact A)`:

    (tateCohomologyNegOneIso A).inv
      ≫ TateCohomology.δ (shiftDownShortComplex_shortExact A) (-1)
      ≫ (tateCohomologyIsoNormQuotient (shiftDownShortComplex A).X₁).hom
    = tateNegSeamBottom (shiftDownShortComplex_shortExact A).

This is the degree `(-1) → 0` analogue of the degree-`0` seam square
`tateH0ToTateZero_comp_tateδ`, and the map the Tate cup uses to move between the
abstract `Ĥ⁰(A₋₁)` factor produced by the dimension shift and the norm-kernel
description `ₙA / I_G A` of `Ĥ⁻¹(G, A)`. -/
-- blueprint.tex foundations:dim-shift (Prop.); foundations:tate-def (Def. 1.11);
-- foundations:tate-les (Thm. 1.12); tn:duality-QZ Case i = 0
theorem tateNegOneIso_tateδ_shiftDown (A : Rep k G) :
    (tateCohomologyNegOneIso (shiftDownShortComplex A).X₃).inv
        ≫ TateCohomology.δ (shiftDownShortComplex_shortExact A) (-1)
        ≫ (tateCohomologyIsoNormQuotient (shiftDownShortComplex A).X₁).hom
      = tateNegSeamBottom (shiftDownShortComplex_shortExact A) :=
  tateNegSeamBottom_eq (shiftDownShortComplex_shortExact A)

end ShiftDown

section QZMod

variable {G : Type} [Group G] [Finite G]

attribute [local instance] Fintype.ofFinite in
/-- **Negative-seam δ-iso transport for the down-shift SES of `ℚ/ℤ = QZMod`.**
The target-module specialisation of `tateNegOneIso_tateδ_shiftDown` at
`A = QZMod`, needed for the target side of the evaluation-cup transport
(blueprint.tex `tn:duality-QZ` Case `i = 0`). -/
-- blueprint.tex foundations:dim-shift (Prop., dual clause); tn:duality-QZ Case i = 0
theorem tateNegOneIso_tateδ_shiftDown_QZMod :
    (tateCohomologyNegOneIso (shiftDownShortComplex (QZMod (G := G))).X₃).inv
        ≫ TateCohomology.δ (shiftDownShortComplex_shortExact (QZMod (G := G))) (-1)
        ≫ (tateCohomologyIsoNormQuotient (shiftDownShortComplex (QZMod (G := G))).X₁).hom
      = tateNegSeamBottom (shiftDownShortComplex_shortExact (QZMod (G := G))) :=
  tateNegSeamBottom_eq (shiftDownShortComplex_shortExact (QZMod (G := G)))

end QZMod

section SeamInversion

variable {k : Type} [CommRing k] {G : Type} [Group G] [Finite G]

attribute [local instance] Fintype.ofFinite in
/-- **Explicit degree-`(-1)` Tate class of an element `a : A.V` with `N_G a = 0`.**
Packages the concrete degree-`(-1)` homology class of the Tate complex represented
by the `0`-chain `(chainsIso₀ A).inv a` (a cycle exactly because `N_G a = 0`,
i.e. `Rep.tateNorm A` kills it). This is the same class term consumed on the
phi0 side by `phi0KerCompare_hom_negOneClass` and computed by the reference
value lemma `tateCohomologyNegOneIsoKerNorm_moduleCatHomologyClass`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11); tn:duality-QZ Case i = 0
noncomputable def tateNegOneClass (A : Rep k G) (a : A.V)
    (ha : Representation.norm A.ρ a = 0) : tateCohomology A (-1) :=
  ((tateComplex A).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)).inv.hom
    (((tateComplex A).sc' (-2) (-1) 0).moduleCatHomologyIso.inv.hom
      (Submodule.Quotient.mk
        ⟨(groupHomology.chainsIso₀ A).inv.hom a, by
          have h : (Rep.tateNorm A).hom ((groupHomology.chainsIso₀ A).inv.hom a) = 0 := by
            rw [tateNorm_eq', ModuleCat.hom_comp, ModuleCat.hom_comp,
              ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.comp_apply,
              ModuleCat.hom_inv_apply, ha, map_zero]
          exact LinearMap.mem_ker.mpr h⟩))

attribute [local instance] Fintype.ofFinite in
/-- Unfolding lemma for `tateNegOneClass`: the explicit homology class it packages (the API
consumers use instead of unfolding the definition). -/
lemma tateNegOneClass_eq (A : Rep k G) (a : A.V) (ha : Representation.norm A.ρ a = 0) :
    tateNegOneClass A a ha =
      ((tateComplex A).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)).inv.hom
        (((tateComplex A).sc' (-2) (-1) 0).moduleCatHomologyIso.inv.hom
          (Submodule.Quotient.mk
            ⟨(groupHomology.chainsIso₀ A).inv.hom a, by
              have h : (Rep.tateNorm A).hom ((groupHomology.chainsIso₀ A).inv.hom a) = 0 := by
                rw [tateNorm_eq', ModuleCat.hom_comp, ModuleCat.hom_comp,
                  ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.comp_apply,
                  ModuleCat.hom_inv_apply, ha, map_zero]
              exact LinearMap.mem_ker.mpr h⟩)) :=
  rfl

attribute [local instance] Fintype.ofFinite in
/-- **Seam-inversion for the down-shift SES at degree `-1`** (cup/`ā` half of the
second-slot transport, `tate-nakayama-…-2-1-1`).

For `A : Rep k G` and any target class `ā ∈ Ĥ⁰(G, A₋₁) = tateCohomology
(shiftDownShortComplex A).X₁ 0`, there is an element `a : A.V` with `N_G a = 0`
whose explicit degree-`(-1)` Tate class `tateNegOneClass A a ha` is sent by the
down-shift Tate connecting map `TateCohomology.δ (shiftDownShortComplex_shortExact A) (-1) :
Ĥ⁻¹(G, A) ⟶ Ĥ⁰(G, A₋₁)` exactly to `ā`.

The connecting map is an isomorphism because the middle term `Ind_G(A)` is
Tate-acyclic (`isZero_tateCohomology_ind_full`), so it is both mono and epi
(`TateCohomology.exact₃`/`TateCohomology.exact₁`); this is the same acyclic-middle argument as
`tateShiftDownStepIso'`. We take `a` to be a lift of the coinvariant class
underlying the norm-kernel image of the preimage `x = δ⁻¹ ā`, and identify
`tateNegOneClass A a ha = x` through the injective representative iso
`tateCohomologyNegOneIsoKerNorm A`, using the source value lemma
`tateCohomologyNegOneIsoKerNorm_moduleCatHomologyClass`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533); foundations:dim-shift (Prop.)
theorem shiftDown_tateδ_negOne_seam_inversion (A : Rep k G)
    (ā : tateCohomology (shiftDownShortComplex A).X₁ 0) :
    ∃ (a : A.V) (ha : Representation.norm A.ρ a = 0),
      (TateCohomology.δ (shiftDownShortComplex_shortExact A) (-1)).hom (tateNegOneClass A a ha) =
        ā := by
  set hSE := shiftDownShortComplex_shortExact A with hSE_def
  -- The seam connecting map is an iso: the middle term `Ind_G(A)` is Tate-acyclic.
  have hmidn : IsZero (tateCohomology (ind A) (-1)) := isZero_tateCohomology_ind_full A (-1)
  have hmidn1 : IsZero (tateCohomology (ind A) 0) := isZero_tateCohomology_ind_full A 0
  have hmono : Mono (TateCohomology.δ hSE (-1)) :=
    (TateCohomology.exact₃ hSE (-1)).mono_g (hmidn.eq_zero_of_src _)
  have hepi : Epi (TateCohomology.δ hSE (-1)) :=
    (TateCohomology.exact₁ hSE (-1)).epi_f (hmidn1.eq_zero_of_tgt _)
  have hiso : IsIso (TateCohomology.δ hSE (-1)) :=
    @isIso_of_mono_of_epi (ModuleCat k) _ _ _ _ (TateCohomology.δ hSE (-1)) hmono hepi
  -- The preimage `x = δ⁻¹ ā ∈ Ĥ⁻¹(G, A)`.
  set x := (inv (TateCohomology.δ hSE (-1))).hom ā with hx
  -- Its concrete norm-kernel image and a lift of the underlying coinvariant class.
  set κ := (tateCohomologyNegOneIsoKerNorm A).hom.hom x with hκ
  obtain ⟨a, ha_mk⟩ := Representation.Coinvariants.mk_surjective A.ρ κ.val
  -- `N_G a = 0` because `κ.1 = [a]` lies in `ker (N_G : A_G → Aᴳ)`.
  have ha : Representation.norm A.ρ a = 0 := by
    have h : (normCoinvariantsToInvariants A).hom κ.val = 0 := LinearMap.mem_ker.1 κ.property
    have h2 : ((normCoinvariantsToInvariants A).hom κ.val).val = 0 := by rw [h]; rfl
    rw [← ha_mk] at h2
    exact h2
  refine ⟨a, ha, ?_⟩
  -- The explicit class of `a` maps to `κ` under the representative iso.
  have hval := tateCohomologyNegOneIsoKerNorm_moduleCatHomologyClass A a ha
  rw [tateCohomologyNegOneIso_trans_kernelTateToKerNorm] at hval
  have hclsκ : (tateCohomologyNegOneIsoKerNorm A).hom.hom (tateNegOneClass A a ha) = κ :=
    hval.trans (Subtype.ext ha_mk)
  -- Injectivity of the iso forces `tateNegOneClass A a ha = x`.
  have hcls : tateNegOneClass A a ha = x := by
    have hinj : Function.Injective (tateCohomologyNegOneIsoKerNorm A).hom.hom :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    exact hinj (hclsκ.trans hκ)
  -- Conclude: `δ` on `x = δ⁻¹ ā` returns `ā`.
  rw [hcls, hx, ← ModuleCat.comp_apply, IsIso.inv_hom_id, ModuleCat.id_apply]

end SeamInversion

end TateCohomology
