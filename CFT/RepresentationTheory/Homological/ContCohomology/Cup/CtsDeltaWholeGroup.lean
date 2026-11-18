/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TatePositiveExact

public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Whole-group continuous-cochain representative of `tateProfiniteδPosDisc`
(task `dual-5-2-2-4-3-compat-lc-3-3-1-1`)

For a short exact sequence `S : 0 → A' → A → A'' → 0` of **discrete** `G`-modules
(`G` profinite) and degree `1 ≤ m`, the UD-free positive-degree Tate connecting
map `tateProfiniteδPosDisc` (`TatePositiveExact.lean`) is computed on continuous
inhomogeneous cochain representatives: if `ahat` is the class of a continuous
cocycle `z''`, `z` a continuous lift with `g ∘ z = z''` and `x` a continuous
`(m+1)`-cochain with `f ∘ x = ∂z`, then `δ ahat = [i⁻¹ ∂z] = [x]`.

Faithful to blueprint `profinite-cup:cts-delta` and the positive range of
`cf:tate-les-lc` (ii)/(iii). **No `U`-invariant / layer SES is used** — the whole
point, since the motivating instance `groupCohomology.dualSC SA C` has no exact layer SES.

## Route

`tateProfiniteδPosDisc` is `ContinuousCohomology.δ` (the snake `δ` of the SES of
*forgotten homogeneous* continuous cochain complexes) conjugated by the endpoint
bridges `tateProfiniteForgottenContIso`.  We compute it on inhomogeneous
representatives by:

1. Transporting the forgotten-homogeneous SES `S.map forgottenContCochainComplex`
   along the whole-group natural iso `homogInhomogCochainIso`
   (`ColimitBridge.lean`) onto the **inhomogeneous** continuous cochain SES
   `inhomogCtsSES S` with maps `contCochainComplexMap (id) S.f`, `… S.g`.
2. `HomologicalComplex.HomologySequence.δ_naturality` then identifies the two
   snake connecting maps up to `contCohomologyForgottenIso`, so
   `ContinuousCohomology.δ` conjugated to `contCohomology` equals the snake `δ` of
   `inhomogCtsSES S`.
3. Mathlib's `ShortComplex.ShortExact.δ_apply`
   (`Mathlib/Algebra/Homology/ConcreteCategory.lean`) computes that snake `δ` on
   the inhomogeneous representatives `z''`, `z`, `x` directly (`δ [z''] = [x]`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep
open ContinuousCohomology

namespace ContinuousCohomology

universe u

variable {k : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (S : ShortComplex (Rep k G))

/-- The **inhomogeneous continuous cochain short complex** of `S`: the maps are
the whole-group continuous inhomogeneous cochain pushforwards
`contCochainComplexMap (id) S.f`, `contCochainComplexMap (id) S.g`.  It is the
image of `S.map forgottenContCochainComplex` under the natural iso
`homogInhomogCochainIso`. -/
-- blueprint.tex profinite-cohom:colim (inhomogeneous continuous cochain SES)
@[implicit_reducible]
noncomputable def inhomogCtsSES : ShortComplex (CochainComplex (ModuleCat k) ℕ) :=
  ShortComplex.mk (contCochainComplexMap (MonoidHom.id G) continuous_id S.f)
    (contCochainComplexMap (MonoidHom.id G) continuous_id S.g)
    (by
      apply HomologicalComplex.hom_ext; intro n
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro c
      apply Subtype.ext; funext g
      have hz : S.g.hom.comp S.f.hom = 0 := by rw [← Rep.hom_comp, S.zero]; simp
      rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f]
      simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
        contCochainsMap_f_hom_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
        MonoidHom.id_apply,
        ← Representation.IntertwiningMap.comp_apply, hz,
        Representation.IntertwiningMap.coe_zero]
      rfl)

/-- The natural-iso identification of the forgotten-homogeneous cts cochain SES
`S.map forgottenContCochainComplex` with the inhomogeneous cts cochain SES
`inhomogCtsSES S`, degreewise the whole-group iso `homogInhomogCochainIso`. -/
-- blueprint.tex profinite-cohom:colim (homogeneous ↔ inhomogeneous SES iso)
@[implicit_reducible]
noncomputable def inhomogCtsSESIso (hd₁ : IsDiscrete S.X₁) (hd₂ : IsDiscrete S.X₂)
    (hd₃ : IsDiscrete S.X₃) :
    S.map (forgottenContCochainComplex (k := k) (H := G)) ≅ inhomogCtsSES S :=
  ShortComplex.isoMk (homogInhomogCochainIso S.X₁ hd₁) (homogInhomogCochainIso S.X₂ hd₂)
    (homogInhomogCochainIso S.X₃ hd₃)
    (((Iso.inv_comp_eq (homogInhomogCochainIso S.X₁ hd₁)).mp
        (homogInhomog_forgotten_naturality S.X₁ S.X₂ hd₁ hd₂ S.f)).symm)
    (((Iso.inv_comp_eq (homogInhomogCochainIso S.X₂ hd₂)).mp
        (homogInhomog_forgotten_naturality S.X₂ S.X₃ hd₂ hd₃ S.g)).symm)

/-- The inhomogeneous cts cochain SES is short exact (transported along
`inhomogCtsSESIso` from `map_forgottenContCochainComplex_shortExact`). -/
-- blueprint.tex foundations:les (inhomogeneous cts cochain SES is short exact)
theorem inhomogCtsSES_shortExact (hSE : S.ShortExact) (hd₁ : IsDiscrete S.X₁)
    (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃) :
    (inhomogCtsSES S).ShortExact :=
  ShortComplex.shortExact_of_iso (inhomogCtsSESIso S hd₁ hd₂ hd₃)
    (map_forgottenContCochainComplex_shortExact hSE hd₂)

/-- Abbreviation for the concrete-category forgetful functor `ModuleCat k ⥤ Ab`
used to build/compare continuous cohomology classes on representatives. -/
noncomputable abbrev toAbWholeGroup := forget₂ (ModuleCat k) AddCommGrpCat

/-- **The continuous cohomology class of a continuous inhomogeneous cocycle.**
For a continuous `i`-cochain `z ∈ Cⁱ(G,M)` that is a cocycle (`∂z = 0`), its class
in `contCohomology M i` (viewed in `Ab` via the concrete-category forgetful
functor), built as `homologyπ` of the concrete-category `cyclesMk`. -/
-- blueprint.tex profinite-cohom:colim (class of a continuous cocycle)
noncomputable def contClass (M : Rep k G) (i j : ℕ) (hij : i + 1 = j)
    (z : contCochainSubmodule M i)
    (hz : (toAbWholeGroup (k := k)).map ((contCochainComplex M).d i j) z = 0) :
    (toAbWholeGroup (k := k)).obj (contCohomology M i) :=
  (toAbWholeGroup (k := k)).map ((contCochainComplex M).homologyπ i)
    ((contCochainComplex M).cyclesMk z j ((ComplexShape.up ℕ).next_eq' hij) hz)

open HomologicalComplex.HomologySequence in
/-- **The δ-naturality bridge.** The forgotten-continuous-cochain connecting map
`ContinuousCohomology.δ`, conjugated by the model-comparison isos
`contCohomologyForgottenIso`, equals the snake connecting map of the
inhomogeneous cts cochain SES `inhomogCtsSES`. -/
-- blueprint.tex profinite-cohom:colim / foundations:les (δ naturality under the model iso)
theorem contCohForgotten_δ_eq (hSE : S.ShortExact) (hd₁ : IsDiscrete S.X₁)
    (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃) (i j : ℕ) (hij : i + 1 = j) :
    (contCohomologyForgottenIso S.X₃ hd₃ i).inv ≫
        ContinuousCohomology.δ hSE hd₂ i j hij ≫
        (contCohomologyForgottenIso S.X₁ hd₁ j).hom
      = (inhomogCtsSES_shortExact S hSE hd₁ hd₂ hd₃).δ i j hij := by
  have nat := HomologicalComplex.HomologySequence.δ_naturality
    (inhomogCtsSESIso S hd₁ hd₂ hd₃).hom
    (map_forgottenContCochainComplex_shortExact hSE hd₂)
    (inhomogCtsSES_shortExact S hSE hd₁ hd₂ hd₃) i j hij
  rw [Iso.inv_comp_eq]
  exact nat

/-- **Snake `δ` on inhomogeneous cts cochain representatives** (`profinite-cup:cts-delta`).
Mathlib's concrete-category `δ_apply` for the SES `inhomogCtsSES S`: if `z''` is a
continuous `i`-cocycle, `z` a continuous lift (`g ∘ z = z''`) and `x` a continuous
`j`-cochain with `f ∘ x = ∂z`, then the snake `δ` sends `[z'']` to `[x]`. -/
-- blueprint.tex profinite-cup:cts-delta (b) (δ[z''] = [i⁻¹∂z] on cts cochains)
theorem inhomogCtsSES_δ_contClass (hSE : S.ShortExact) (hd₁ : IsDiscrete S.X₁)
    (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃) (i j : ℕ) (hij : i + 1 = j)
    (z'' : contCochainSubmodule S.X₃ i)
    (hz'' : (toAbWholeGroup (k := k)).map ((contCochainComplex S.X₃).d i j) z'' = 0)
    (z : contCochainSubmodule S.X₂ i)
    (hlift : ∀ g, S.g.hom (z.val g) = z''.val g)
    (x : contCochainSubmodule S.X₁ j)
    (hx : ∀ g, S.f.hom (x.val g) =
      (((contCochainComplex S.X₂).d i j).hom z).val g)
    (hxv : (toAbWholeGroup (k := k)).map ((contCochainComplex S.X₁).d j (j + 1)) x = 0) :
    (toAbWholeGroup (k := k)).map ((inhomogCtsSES_shortExact S hSE hd₁ hd₂ hd₃).δ i j hij)
        (contClass S.X₃ i j hij z'' hz'')
      = contClass S.X₁ j (j + 1) rfl x hxv := by
  have hij' : (ComplexShape.up ℕ).Rel i j := hij
  -- hx₂ : `g`-pushforward of `z` is `z''`.
  have hx₂ : (toAbWholeGroup (k := k)).map ((inhomogCtsSES S).g.f i) z = z'' := by
    apply Subtype.ext; funext g
    change (((contCochainComplexMap (MonoidHom.id G) continuous_id S.g).f i).hom z).val g
        = z''.val g
    rw [contCochainComplexMap_f_apply]
    simpa using hlift g
  -- hx₁ : `f`-pushforward of `x` equals `∂z`.
  have hx₁ : (toAbWholeGroup (k := k)).map ((inhomogCtsSES S).f.f j) x
      = (toAbWholeGroup (k := k)).map ((inhomogCtsSES S).X₂.d i j) z := by
    apply Subtype.ext; funext g
    change (((contCochainComplexMap (MonoidHom.id G) continuous_id S.f).f j).hom x).val g
        = (((contCochainComplex S.X₂).d i j).hom z).val g
    rw [contCochainComplexMap_f_apply]
    simpa using hx g
  exact CategoryTheory.ShortComplex.ShortExact.δ_apply
    (inhomogCtsSES_shortExact S hSE hd₁ hd₂ hd₃) i j hij' z'' hz'' z hx₂ x hx₁ (j + 1)
    ((ComplexShape.up ℕ).next_eq' (rfl : (ComplexShape.up ℕ).Rel j (j + 1)))

/-- **`tateProfiniteδPosDisc` as the inhomogeneous cts snake `δ`, conjugated by the
colimit bridges `tateProfiniteContCohomologyIso`.** -/
-- blueprint.tex profinite-cohom:tate-les (i ≥ 1) (δ on the continuous cohomology model)
theorem tateProfiniteδPosDisc_eq_conj (hSE : S.ShortExact) (hd₁ : IsDiscrete S.X₁)
    (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃) (m : ℤ) (hm : 1 ≤ m)
    (hmn : m.toNat + 1 = (m + 1).toNat) :
    tateProfiniteδPosDisc S hSE hd₁ hd₂ hd₃ m hm
      = (tateProfiniteContCohomologyIso S.X₃ hd₃ m hm).hom ≫
          (inhomogCtsSES_shortExact S hSE hd₁ hd₂ hd₃).δ m.toNat (m + 1).toNat hmn ≫
          (tateProfiniteContCohomologyIso S.X₁ hd₁ (m + 1) (by omega)).inv := by
  rw [tateProfiniteδPosDisc, tateProfiniteForgottenContIso, tateProfiniteForgottenContIso]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  rw [reassoc_of% (contCohForgotten_δ_eq S hSE hd₁ hd₂ hd₃ m.toNat (m + 1).toNat hmn)]

/-- **Whole-group (colimit-level) cochain representative of `tateProfiniteδPosDisc`.**
For a short exact sequence `S` of discrete `G`-modules and degree `1 ≤ m`, the
UD-free positive-degree Tate connecting map, applied to the `tateProfinite`
class of a continuous cocycle `z''` (transported from `contCohomology` by
`tateProfiniteContCohomologyIso.inv`), returns the `tateProfinite` class of any
continuous `x` with `f ∘ x = ∂z`, where `z` is a continuous lift of `z''`
(`g ∘ z = z''`).  Established with **no `U`-invariant short exact sequence** —
only discreteness of the three modules and the continuous cochain snake `δ`. -/
-- blueprint.tex profinite-cup:cts-delta / profinite-cohom:tate-les (i ≥ 1)
theorem tateProfiniteδPosDisc_contClass (hSE : S.ShortExact) (hd₁ : IsDiscrete S.X₁)
    (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃) (m : ℤ) (hm : 1 ≤ m)
    (hmn : m.toNat + 1 = (m + 1).toNat)
    (z'' : contCochainSubmodule S.X₃ m.toNat)
    (hz'' : (toAbWholeGroup (k := k)).map
      ((contCochainComplex S.X₃).d m.toNat (m + 1).toNat) z'' = 0)
    (z : contCochainSubmodule S.X₂ m.toNat)
    (hlift : ∀ g, S.g.hom (z.val g) = z''.val g)
    (x : contCochainSubmodule S.X₁ (m + 1).toNat)
    (hx : ∀ g, S.f.hom (x.val g) =
      (((contCochainComplex S.X₂).d m.toNat (m + 1).toNat).hom z).val g)
    (hxv : (toAbWholeGroup (k := k)).map
      ((contCochainComplex S.X₁).d (m + 1).toNat ((m + 1).toNat + 1)) x = 0) :
    (tateProfiniteδPosDisc S hSE hd₁ hd₂ hd₃ m hm).hom
        ((tateProfiniteContCohomologyIso S.X₃ hd₃ m hm).inv.hom
          (contClass S.X₃ m.toNat (m + 1).toNat hmn z'' hz''))
      = (tateProfiniteContCohomologyIso S.X₁ hd₁ (m + 1) (by omega)).inv.hom
          (contClass S.X₁ (m + 1).toNat ((m + 1).toNat + 1) rfl x hxv) := by
  have hrep := inhomogCtsSES_δ_contClass S hSE hd₁ hd₂ hd₃ m.toNat (m + 1).toNat hmn
    z'' hz'' z hlift x hx hxv
  rw [ModuleCat.forget₂_map] at hrep
  have hcancel : (tateProfiniteContCohomologyIso S.X₃ hd₃ m hm).hom.hom
      ((tateProfiniteContCohomologyIso S.X₃ hd₃ m hm).inv.hom
        (contClass S.X₃ m.toNat (m + 1).toNat hmn z'' hz''))
      = contClass S.X₃ m.toNat (m + 1).toNat hmn z'' hz'' := by
    simp
  rw [tateProfiniteδPosDisc_eq_conj S hSE hd₁ hd₂ hd₃ m hm hmn]
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    hcancel]
  exact congr_arg _ hrep

end ContinuousCohomology
